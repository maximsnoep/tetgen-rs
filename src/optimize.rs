//! Mesh optimization (tetgen.cxx, `optimize_cxx`) and node jettisoning.
//!
//! Port of TetGen 1.6.1 by Hang Si (WIAS Berlin): `lawsonflip3d`, `recoverdelaunay`, `smoothpoint`, `jettisonnodes`,
//! `highorder` (the mesh improvement is in `improve.rs`). AGPL-3.0-or-later.

use crate::mesh::*;

impl TetgenMesh {
    /// tetgen.cxx:30927 (1.6.1). Unflippable faces are queued in `flippool` (`unflip_queue_front`), and left in
    /// `later_unflip_queue` at the end.
    pub fn lawsonflip3d(&mut self, fc: &mut FlipConstraints) -> i64 {
        let mut fliptets = [TriFace::default(); 5];
        let mut neightet;
        let mut hulltet;
        let mut checksh;
        let mut casingout;
        let mut popface;
        let mut pd: Point;
        let mut pe: Point;
        let mut sign: Real;
        let mut ori: Real;
        let mut vol: Real;
        let mut len3: Real;
        let mut flipcount: i64;
        let mut totalcount: i64 = 0;
        let mut sliver_peels: i64 = 0;
        let mut i: i32;

        while self.flippool.items() != 0 {
            if self.b.verbose > 2 {
                eprintln!("      Lawson flip {} faces.", self.flippool.items());
            }
            flipcount = 0;

            while self.flipstack != NULL {
                // Pop a face from the stack.
                popface = self.flipstack;
                fliptets[0] = self.flippool[popface].tt;
                self.flipstack = self.flippool[popface].nextitem; // The next top item in stack.
                self.flippool.dealloc(popface);

                // Skip it if it is a dead tet (destroyed by previous flips).
                if self.isdeadtet(fliptets[0]) {
                    continue;
                }
                // Skip it if it is not the same tet as we saved.
                if !self.facemarked(fliptets[0]) {
                    continue;
                }

                self.unmarkface(fliptets[0]);

                if self.ishulltet(fliptets[0]) {
                    continue;
                }

                fliptets[1] = self.fsym(fliptets[0]);
                if self.ishulltet(fliptets[1]) {
                    if self.nonconvex != 0 {
                        // Check if 'fliptets[0]' it is a hull sliver.
                        checksh = self.tspivot(fliptets[0]);
                        i = 0;
                        while i < 3 {
                            if !self.isshsubseg(checksh) {
                                casingout = self.spivot(checksh);
                                if self.sorg(checksh) != self.sdest(casingout) {
                                    sesymself(&mut casingout);
                                }
                                neightet = self.stpivot(casingout);
                                if neightet.tet == fliptets[0].tet {
                                    // Found a hull sliver 'neightet'. Let it be [e,d,a,b], where
                                    //   [e,d,a] and [d,e,b] are hull faces.
                                    hulltet = edestoppo(neightet); // [a,b,e,d]
                                    self.fsymself(&mut hulltet); // [b,a,e,#]
                                    if self.oppo(hulltet) == DUMMYPOINT {
                                        pe = self.org(neightet);
                                        if (self.pointtype(pe) == FREEFACETVERTEX) || (self.pointtype(pe) == FREESEGVERTEX) {
                                            let mut fc1 = FlipConstraints::default();
                                            self.removevertexbyflips(pe, &mut fc1);
                                        }
                                    } else {
                                        hulltet = eorgoppo(neightet); // [b,a,d,e]
                                        self.fsymself(&mut hulltet); // [a,b,d,#]
                                        if self.oppo(hulltet) == DUMMYPOINT {
                                            pd = self.dest(neightet);
                                            if (self.pointtype(pd) == FREEFACETVERTEX) || (self.pointtype(pd) == FREESEGVERTEX) {
                                                let mut fc1 = FlipConstraints::default();
                                                self.removevertexbyflips(pd, &mut fc1);
                                            }
                                        } else {
                                            // Perform a 3-to-2 flip to remove the sliver.
                                            // To avoid creating an "inverted" subface in the surface
                                            //   Check the normals of the two new subfaces, they must
                                            //   not be opposite.
                                            let chk_pe = self.org(neightet);
                                            let chk_pd = self.dest(neightet);
                                            let chk_pa = self.apex(neightet);
                                            let chk_pb = self.oppo(neightet);
                                            let mut n1 = [0.0; 3];
                                            let mut n2 = [0.0; 3];
                                            self.facenormal(chk_pa, chk_pb, chk_pe, &mut n1, 1, None);
                                            self.facenormal(chk_pb, chk_pa, chk_pd, &mut n2, 1, None);
                                            let dot = n1[0] * n2[0] + n1[1] * n2[1] + n1[2] * n2[2];
                                            if dot > 0. {
                                                fliptets[0] = neightet; // [e,d,a,b]
                                                fliptets[1] = self.fnext(fliptets[0]); // [e,d,b,c]
                                                fliptets[2] = self.fnext(fliptets[1]); // [e,d,c,a]
                                                self.flip32(&mut fliptets, 1, fc);
                                                // Update counters.
                                                self.flip32count -= 1;
                                                self.flip22count -= 1;
                                                sliver_peels += 1;
                                                if fc.remove_ndelaunay_edge != 0 {
                                                    // Update the volume (must be decreased).
                                                    self.tetprism_vol_sum += fc.tetprism_vol_sum;
                                                    fc.tetprism_vol_sum = 0.0; // Clear it.
                                                }
                                            } // if (dot. > 0)
                                        }
                                    }
                                    break;
                                } // if (neightet.tet == fliptets[0].tet)
                            } // if (!isshsubseg(checksh))
                            senextself(&mut checksh);
                            i += 1;
                        } // i
                    } // if (nonconvex)
                    continue;
                }

                if self.checksubfaceflag != 0 {
                    // Do not flip if it is a subface.
                    if self.issubface(fliptets[0]) {
                        continue;
                    }
                }

                // Test whether the face is locally Delaunay or not.
                let pts = self.t(fliptets[1].tet).v;
                sign = self.insphere_s(pts[0], pts[1], pts[2], pts[3], self.oppo(fliptets[0]));

                if sign < 0.0 {
                    // A non-Delaunay face. Try to flip it.
                    pd = self.oppo(fliptets[0]);
                    pe = self.oppo(fliptets[1]);

                    // Use the length of the edge [d,e] as a reference to determine
                    //   a nearly degenerated new tet.
                    len3 = distance(&self.pt(pd), &self.pt(pe));
                    len3 = len3 * len3 * len3;
                    let mut round_flag = 0; // [2017-10-20]
                    // Check the convexity of its three edges. Stop checking either a
                    //   locally non-convex edge (ori < 0) or a flat edge (ori = 0) is
                    //   encountered, and 'fliptet' represents that edge.
                    ori = 0.0;
                    i = 0;
                    while i < 3 {
                        ori = self.orient3d(self.org(fliptets[0]), self.dest(fliptets[0]), pd, pe);
                        if ori > 0.0 {
                            // Avoid creating a nearly degenerated new tet at boundary.
                            //   Re-use fliptets[2], fliptets[3];
                            fliptets[2] = esym(fliptets[0]);
                            fliptets[3] = esym(fliptets[1]);
                            if self.issubface(fliptets[2]) || self.issubface(fliptets[3]) {
                                vol = self.orient3dfast(&self.pt(self.org(fliptets[0])), &self.pt(self.dest(fliptets[0])), &self.pt(pd), &self.pt(pe));
                                if (vol.abs() / len3) < self.b.epsilon {
                                    ori = 0.0; // Do rounding.
                                    round_flag = 1; // [2017-10-20]
                                }
                            }
                        } // Rounding check
                        if ori <= 0.0 {
                            break;
                        }
                        enextself(&mut fliptets[0]);
                        eprevself(&mut fliptets[1]);
                        i += 1;
                    }

                    if ori > 0.0 {
                        // A 2-to-3 flip is found.
                        //   [0] [a,b,c,d],
                        //   [1] [b,a,c,e]. no dummypoint.
                        self.flip23(&mut fliptets, 0, fc);
                        flipcount += 1;
                        if fc.remove_ndelaunay_edge != 0 {
                            // Update the volume (must be decreased).
                            self.tetprism_vol_sum += fc.tetprism_vol_sum;
                            fc.tetprism_vol_sum = 0.0; // Clear it.
                        }
                        continue;
                    } else {
                        // ori <= 0
                        // The edge ('fliptets[0]' = [a',b',c',d]) is non-convex or flat,
                        //   where the edge [a',b'] is one of [a,b], [b,c], and [c,a].
                        if self.checksubsegflag != 0 {
                            // Do not flip if it is a segment.
                            if self.issubseg(fliptets[0]) {
                                continue;
                            }
                        }
                        // Count the number of interior subfaces for a valid 2-2 flip.
                        let mut scount = 0;
                        // Check if there are three or four tets sharing at this edge.
                        esymself(&mut fliptets[0]); // [b,a,d,c]
                        for i in 0..3 {
                            if self.issubface(fliptets[i]) {
                                scount += 1;
                            }
                            fliptets[i + 1] = self.fnext(fliptets[i]);
                        }
                        if fliptets[3].tet == fliptets[0].tet {
                            // A 3-2 flip is found. "scount" must be either 0 or 2.
                            if scount == 1 {
                                // This can happen during the boundary recovery. The adjacent
                                //   subface is either missing or not recovered yet.
                                continue;
                            } else if scount == 2 {
                                // Valid if a 2-2 flip is possible.
                                let mut i = 0;
                                while i < 3 {
                                    if !self.issubface(fliptets[i]) {
                                        break;
                                    }
                                    i += 1;
                                }
                                // Assume fliptets[i] is the tet (b,a,c,e). The two subfaces are
                                //  fliptets[(i+1)%3] (b,a,e,d) and fliptets[(i+2)%3] (b,a,d,c).
                                //  A 2-2 flip is possible if the two faces (d,e,a) and (e,d,b)
                                //  are not subfaces.
                                neightet = fliptets[(i + 1) % 3]; // (b,a,e,d)
                                let mut face1 = enext(neightet);
                                esymself(&mut face1); // (e,a,d)
                                let mut face2 = eprev(neightet);
                                esymself(&mut face2); // (b,e,d)
                                if self.issubface(face1) || self.issubface(face2) {
                                    continue;
                                }
                            }
                            // A 3-to-2 flip is found. (No hull tet.)
                            self.flip32(&mut fliptets, 0, fc);
                            flipcount += 1;
                            if fc.remove_ndelaunay_edge != 0 {
                                // Update the volume (must be decreased).
                                self.tetprism_vol_sum += fc.tetprism_vol_sum;
                                fc.tetprism_vol_sum = 0.0; // Clear it.
                            }
                            continue;
                        } else {
                            // There are more than 3 tets at this edge.
                            fliptets[4] = self.fnext(fliptets[3]);
                            if fliptets[4].tet == fliptets[0].tet {
                                if ori != 0. {
                                    if self.nonconvex != 0 {
                                        if self.apex(fliptets[3]) == DUMMYPOINT {
                                            // This edge is locally non-convex on the hull.
                                            // It can be removed by a 4-to-4 flip.
                                            ori = 0.0;
                                            round_flag = 1;
                                        }
                                    } // if (nonconvex)
                                }
                                if ori == 0.0 {
                                    // A 4-to-4 flip is found. (Two hull tets may be involved.)
                                    // Current tets in 'fliptets':
                                    //   [0] [b,a,d,c] (d may be newpt)
                                    //   [1] [b,a,c,e]
                                    //   [2] [b,a,e,f] (f may be dummypoint)
                                    //   [3] [b,a,f,d]
                                    // There are exactly 4 tets at this edge.
                                    // Moreover, a,b,e,d are coplanar. This 4-4 flip will replace
                                    //   edge (a,b) to edge (d,e).

                                    // A valid 2-2 flip is when both faces (a,b,d) and (a,b,e) are
                                    //   subfaces, and (a,b,c) and (a,b,f) are not subfaces.
                                    if self.issubface(fliptets[0]) {
                                        // (a,b,d)
                                        if !self.issubface(fliptets[2]) {
                                            // (a,b,e)
                                            continue; // not valid 2-2 flip.
                                        }
                                        if self.issubface(fliptets[1]) || self.issubface(fliptets[3]) {
                                            continue; // The surface mesh is degnerated.
                                        }
                                    } else {
                                        if self.issubface(fliptets[1]) || self.issubface(fliptets[2]) || self.issubface(fliptets[3]) {
                                            continue; // not valid 2-2 flip.
                                        }
                                    }

                                    if round_flag == 1 {
                                        //continue; // [2017-10-20]
                                        // We want to flip (nearly coplanar) edges [a,b] to [d,e].
                                        // Only allow this flip if all new faces are locally Delaunay.
                                        // Otherwise, this routine may not terminate.
                                        let pb = self.org(fliptets[0]);
                                        let pa = self.dest(fliptets[0]);
                                        let pc = self.apex(fliptets[1]);
                                        let pf = self.apex(fliptets[3]); // pf may be dummypoint

                                        if self.is_collinear_at(pa, pd, pe) || self.is_collinear_at(pb, pd, pe) {
                                            continue; // avoid creating a degenerated (sub)face.
                                        }

                                        // Validate the four new tets (not inverted)
                                        let o1 = self.orient3d(pe, pd, pc, pa);
                                        let o2 = self.orient3d(pe, pd, pb, pc);
                                        if (o1 >= 0.) || (o2 >= 0.) {
                                            //assert(0); // to debug...
                                            continue; // inverted new tets
                                        }
                                        if pf != DUMMYPOINT {
                                            let o3 = self.orient3d(pe, pd, pa, pf);
                                            let o4 = self.orient3d(pe, pd, pf, pb);
                                            if (o3 >= 0.) || (o4 >= 0.) {
                                                continue; // inverted new tets
                                            }
                                        }
                                        // Validate locally Delaunay properties of new faces.
                                        let mut test_sign = self.insphere_s(pe, pd, pc, pa, pb);
                                        if test_sign < 0.0 {
                                            // Locally non-Delaunay. Do not perform the 4-4 flip.
                                            continue;
                                        }
                                        if pf != DUMMYPOINT {
                                            test_sign = self.insphere_s(pe, pd, pf, pb, pa);
                                            if test_sign < 0.0 {
                                                // Locally non-Delaunay. Do not perform the 4-4 flip.
                                                continue;
                                            }
                                        }
                                    } // if (round_flag == 1)
                                    esymself(&mut fliptets[0]); // [a,b,c,d]
                                    // A 2-to-3 flip replaces face [a,b,c] by edge [e,d].
                                    //   This creates a degenerate tet [e,d,a,b] (tmpfliptets[0]).
                                    //   It will be removed by the followed 3-to-2 flip.
                                    self.flip23(&mut fliptets, 0, fc); // No hull tet.
                                    fliptets[1] = self.fnext(fliptets[3]);
                                    fliptets[2] = self.fnext(fliptets[1]);
                                    // Current tets in 'fliptets':
                                    //   [0] [...]
                                    //   [1] [b,a,d,e] (degenerated, d may be new point).
                                    //   [2] [b,a,e,f] (f may be dummypoint)
                                    //   [3] [b,a,f,d]
                                    // A 3-to-2 flip replaces edge [b,a] by face [d,e,f].
                                    //   Hull tets may be involved (f may be dummypoint).
                                    let hullflag = (self.apex(fliptets[3]) == DUMMYPOINT) as i32;
                                    self.flip32(&mut fliptets[1..], hullflag, fc);
                                    flipcount += 1;
                                    self.flip23count -= 1;
                                    self.flip32count -= 1;
                                    self.flip44count += 1;
                                    if fc.remove_ndelaunay_edge != 0 {
                                        // Update the volume (must be decreased).
                                        self.tetprism_vol_sum += fc.tetprism_vol_sum;
                                        fc.tetprism_vol_sum = 0.0; // Clear it.
                                    }
                                    continue;
                                } // if (ori == 0)
                            }
                        }
                        // This non-Delaunay face is unflippable. Save it.
                        // unflipqueue->newindex((void **) &bface);
                        let bface = self.flippool.alloc();
                        esymself(&mut fliptets[0]); // *** The original non-Delaunay face ****
                        let bf = BadFace { tt: fliptets[0], forg: self.org(fliptets[0]), fdest: self.dest(fliptets[0]), fapex: self.apex(fliptets[0]), ..BadFace::default() };
                        self.flippool[bface] = bf;
                        // Add it into the unflip queue.
                        if self.unflip_queue_front == NULL {
                            self.unflip_queue_front = bface;
                        } else {
                            let tail = self.unflip_queue_tail;
                            self.flippool[tail].nextitem = bface;
                        }
                        self.unflip_queue_tail = bface;
                    } // if (ori <= 0)
                } // if (sign < 0)
            } // while (flipstack)

            if self.b.verbose > 2 {
                if flipcount > 0 {
                    eprintln!("      Performed {} flips.", flipcount);
                }
                if self.flippool.items() > 0 {
                    eprintln!("      Saved {} unflippbale faces.", self.flippool.items());
                }
            }
            // Accumulate the counter of flips.
            totalcount += flipcount;

            // Return if no unflippable faces left.
            if self.flippool.items() == 0 {
                break;
            }
            // Return if no flip has been performed.
            if flipcount == 0 {
                break;
            }

            // Try to flip the unflippable faces.
            while self.unflip_queue_front != NULL {
                let bface = self.unflip_queue_front;
                let bf = self.flippool[bface];
                if !self.isdeadtet(bf.tt) && (self.org(bf.tt) == bf.forg) && (self.dest(bf.tt) == bf.fdest) && (self.apex(bf.tt) == bf.fapex) {
                    self.flippush(&bf.tt);
                }
                self.unflip_queue_front = self.flippool[bface].nextitem;
                self.flippool.dealloc(bface);
            }
            self.unflip_queue_tail = NULL;
        } // while (flippool->items != 0l)

        if self.flippool.items() > 0 {
            // Save the unflippable faces to flip them later.
            while self.unflip_queue_front != NULL {
                let bface = self.unflip_queue_front;
                let bf = self.flippool[bface];
                if !self.isdeadtet(bf.tt) && (self.org(bf.tt) == bf.forg) && (self.dest(bf.tt) == bf.fdest) && (self.apex(bf.tt) == bf.fapex) {
                    //flippush(flipstack, &(bface->tt));
                    self.bl[LATER_UNFLIP_QUEUE].push(bf);
                }
                self.unflip_queue_front = bf.nextitem;
            }
            //unflip_queue_tail = NULL;
            self.flippool.restart(); // Clear the pool.
        }

        if self.b.verbose > 2 {
            if totalcount > 0 {
                eprintln!("      Performed {} flips.", totalcount);
            }
            if sliver_peels > 0 {
                eprintln!("      Removed {} hull slivers.", sliver_peels);
            }
        }

        totalcount + sliver_peels
    }

    /// tetgen.cxx:31353 (1.6.1)
    pub fn recoverdelaunay(&mut self, fc: &mut FlipConstraints) {
        let mut tetloop = TriFace::default();
        let mut neightet: TriFace;

        if self.b.verbose > 2 {
            eprintln!("    Recovering Delaunayness...");
        }
        self.tetprism_vol_sum = 0.0; // Initialize it.

        if !self.bl[LATER_UNFLIP_QUEUE].is_empty() {
            // Flip the saved unflippable faces.
            for i in 0..self.bl[LATER_UNFLIP_QUEUE].len() {
                let bface = self.bl[LATER_UNFLIP_QUEUE][i];
                if !self.isdeadtet(bface.tt) && (self.org(bface.tt) == bface.forg) && (self.dest(bface.tt) == bface.fdest) && (self.apex(bface.tt) == bface.fapex) {
                    self.flippush(&bface.tt);
                }
            }
            self.bl[LATER_UNFLIP_QUEUE].clear(); // clean it.
            if self.flippool.items() == 0 {
                return;
            }
        } else {
            if self.flippool.items() == 0 {
                // Flip all locally non-Delaunay faces of the tetrahedralisation.
                self.tetrahedrons.traversalinit();
                tetloop.tet = self.tetrahedrontraverse();
                while tetloop.tet != NULL {
                    tetloop.ver = 0;
                    while tetloop.ver < 4 {
                        neightet = decode(self.t(tetloop.tet).nb[tetloop.ver]);
                        if !self.facemarked(neightet) {
                            self.flippush(&tetloop);
                        }
                        tetloop.ver += 1;
                    }
                    let ppt = self.t(tetloop.tet).v;
                    self.tetprism_vol_sum += self.tetprismvol(&self.pt(ppt[0]), &self.pt(ppt[1]), &self.pt(ppt[2]), &self.pt(ppt[3]));
                    tetloop.tet = self.tetrahedrontraverse();
                }
            }
        }

        self.recover_delaunay_count += 1;

        // Calulate a relatively lower bound for small improvement.
        //   Used to avoid rounding error in volume calculation.
        fc.bak_tetprism_vol = self.tetprism_vol_sum * self.b.epsilon * 1e-3;

        if self.b.verbose > 2 {
            eprintln!("    Initial obj = {}", fmt_g(self.tetprism_vol_sum, 17));
        }

        if self.b.verbose > 2 {
            eprintln!("    Recover Delaunay [Lawson] : {}", self.flippool.items());
        }

        // First only use the basic Lawson's flip.
        fc.remove_ndelaunay_edge = 1;
        fc.enqflag = 2;

        self.lawsonflip3d(fc);

        if self.b.verbose > 2 {
            eprintln!("    obj (after Lawson) = {}", fmt_g(self.tetprism_vol_sum, 17));
        }

        if self.bl[LATER_UNFLIP_QUEUE].is_empty() {
            return;
        }

        fc.unflip = 0; // fc.unflip = 1; // Unflip if the edge is not flipped.
        fc.collectnewtets = 1; // new tets are returned in 'cavetetlist'.
        fc.enqflag = 0;

        let bak_autofliplinklevel = self.autofliplinklevel;
        let bak_fliplinklevel = self.b.fliplinklevel;
        self.autofliplinklevel = 1; // Init level.
        self.b.fliplinklevel = -1; // No fixed level.

        // Avoid creating too bad angles
        self.b.flip_valid_angles = 1;

        let mut bfarray: Vec<BadFace>;

        while !self.bl[LATER_UNFLIP_QUEUE].is_empty() && (self.autofliplinklevel < 4) {
            // level = 1,2,3 //< 10

            let nbf = self.bl[LATER_UNFLIP_QUEUE].len();
            bfarray = std::mem::take(&mut self.bl[LATER_UNFLIP_QUEUE]);
            // (later_unflip_queue->restart(): it is empty now.)

            if self.b.verbose > 2 {
                eprintln!("    Recover Delaunay [level = {:2}] #:  {}.", self.autofliplinklevel, nbf);
            }

            for i in 0..nbf {
                let (forg, fdest) = (bfarray[i].forg, bfarray[i].fdest);
                let mut tt = bfarray[i].tt;
                let r = self.getedge(forg, fdest, &mut tt);
                bfarray[i].tt = tt;
                if r != 0 {
                    let r2 = self.removeedgebyflips(&mut tt, fc);
                    bfarray[i].tt = tt;
                    if r2 == 2 {
                        self.tetprism_vol_sum += fc.tetprism_vol_sum;
                    } else {
                        // This edge is not removed. Save it in later_flip_queue.
                        let bf = bfarray[i]; // *bface;
                        self.bl[LATER_UNFLIP_QUEUE].push(bf);
                    }
                    fc.tetprism_vol_sum = 0.0; // Clear it.
                    if !self.tl[CAVETETLIST].is_empty() {
                        // Queue new faces for flips.
                        for j in 0..self.tl[CAVETETLIST].len() {
                            let mut parytet = self.tl[CAVETETLIST][j];
                            // A queued new tet may be dead.
                            if !self.isdeadtet(parytet) {
                                parytet.ver = 0;
                                while parytet.ver < 4 {
                                    // Avoid queue a face twice.
                                    neightet = decode(self.t(parytet.tet).nb[parytet.ver]);
                                    if !self.facemarked(neightet) {
                                        self.flippush(&parytet);
                                    }
                                    parytet.ver += 1;
                                } // parytet->ver
                                self.tl[CAVETETLIST][j] = parytet;
                            }
                        } // j
                        self.tl[CAVETETLIST].clear();
                    } // if (cavetetlist->objects > 0)
                }
            } // i

            self.autofliplinklevel += 1; // =b->fliplinklevelinc;
        } // while (later_unflip_queue->objects > 0)

        self.b.flip_valid_angles = 0;

        if self.b.verbose > 2 {
            if !self.bl[LATER_UNFLIP_QUEUE].is_empty() {
                eprintln!("    {} non-Delaunay edges remained.", self.bl[LATER_UNFLIP_QUEUE].len());
            }
        }

        if self.flippool.items() > 0 {
            // Flip locally non-Delaunay faces. Unflippable faces are queued
            //   in later_flip_queue.
            fc.remove_ndelaunay_edge = 1;
            fc.enqflag = 2; // queue exteior faces of a flip.
            self.lawsonflip3d(fc);
            //fc.enqflag = 0; // for removedgebyflips().
        }

        if self.b.verbose > 2 {
            eprintln!("  Final obj  = {}", fmt_g(self.tetprism_vol_sum, 17));
        }

        if !self.bl[LATER_UNFLIP_QUEUE].is_empty() {
            if self.b.verbose > 2 {
                eprintln!("    {} non-Delaunay edges remained.", self.bl[LATER_UNFLIP_QUEUE].len());
            }
            self.bl[LATER_UNFLIP_QUEUE].clear();
        }

        self.autofliplinklevel = bak_autofliplinklevel; // Restore this value.
        self.b.fliplinklevel = bak_fliplinklevel;
    }

    /// tetgen.cxx:22828 (1.6.1)
    pub fn smoothpoint(&mut self, smtpt: Point, linkfacelist: TL, ccw: i32, opm: &mut OptParameters) -> i32 {
        // TetGen's 'smtpt' is a REAL* (a point or a local REAL[3], see splitsliver()). The work is
        // done on a copy of its coordinates, which is written back (unchanged if not smoothed).
        let mut xyz = self.pt(smtpt);
        let iter = self.smoothpoint_xyz(&mut xyz, linkfacelist, ccw, opm);
        *self.pt_mut(smtpt) = xyz;
        iter
    }

    /// The body of `smoothpoint()` (tetgen.cxx:22828, 1.6.1) on raw coordinates.
    pub(crate) fn smoothpoint_xyz(&mut self, smtpt: &mut [Real; 3], linkfacelist: TL, ccw: i32, opm: &mut OptParameters) -> i32 {
        let mut pa: Point;
        let mut pb: Point;
        let mut pc: Point;
        let mut fcent = [0.0 as Real; 3];
        let mut startpt = [0.0 as Real; 3];
        let mut nextpt = [0.0 as Real; 3];
        let mut bestpt = [0.0 as Real; 3];
        let mut oldval: Real;
        let mut minval: Real = 0.0;
        let mut val: Real;
        let mut maxcosd: Real;
        let mut ori: Real;
        let mut diff: Real;
        let mut numdirs: i32;
        let mut iter: i32;
        let mut k: i32;

        // Decide the number of moving directions.
        numdirs = self.tl[linkfacelist].len() as i32;
        if numdirs > opm.numofsearchdirs {
            numdirs = opm.numofsearchdirs; // Maximum search directions.
        }

        // Set the initial value.
        opm.imprval = opm.initval;
        iter = 0;

        for i in 0..3 {
            startpt[i] = smtpt[i];
            bestpt[i] = startpt[i];
        }

        // Iterate until the obj function is not improved.
        loop {
            // Find the best next location.
            oldval = opm.imprval;

            for i in 0..numdirs {
                let objects = self.tl[linkfacelist].len() as i32;
                // Randomly pick a link face (0 <= k <= objects - i - 1).
                k = self.randomnation((objects - i) as u32) as i32;
                let parytet = self.tl[linkfacelist][k as usize];
                // Calculate a new position from 'p' to the center of this face.
                pa = self.org(parytet);
                pb = self.dest(parytet);
                pc = self.apex(parytet);
                let (xa, xb, xc) = (self.pt(pa), self.pt(pb), self.pt(pc));
                for j in 0..3 {
                    fcent[j] = (xa[j] + xb[j] + xc[j]) / 3.0;
                }
                for j in 0..3 {
                    nextpt[j] = startpt[j] + opm.searchstep * (fcent[j] - startpt[j]);
                }
                // Calculate the largest minimum function value for the new location.
                let mut j: i32 = 0;
                while j < objects {
                    let parytet = self.tl[linkfacelist][j as usize];
                    if ccw != 0 {
                        pa = self.org(parytet);
                        pb = self.dest(parytet);
                    } else {
                        pb = self.org(parytet);
                        pa = self.dest(parytet);
                    }
                    pc = self.apex(parytet);
                    ori = self.orient3d_c(&self.pt(pa), &self.pt(pb), &self.pt(pc), &nextpt);
                    if ori < 0.0 {
                        // Calcuate the objective function value.
                        if opm.max_min_volume != 0 {
                            val = -self.orient3dfast(&self.pt(pa), &self.pt(pb), &self.pt(pc), &nextpt);
                        } else if opm.min_max_aspectratio != 0 {
                            let mut bf = BadFace::default();
                            self.get_tetqual4_c(pa, pb, pc, &nextpt, &mut bf);
                            val = 1.0 / bf.key;
                        } else if opm.min_max_dihedangle != 0 {
                            let mut bf = BadFace::default();
                            self.get_tetqual4_c(pa, pb, pc, &nextpt, &mut bf);
                            maxcosd = bf.cent[0];
                            if maxcosd < -1.0 {
                                maxcosd = -1.0; // Rounding.
                            }
                            val = maxcosd + 1.0; // Make it be positive.
                        } else {
                            // Unknown objective function.
                            val = 0.0;
                        }
                    } else {
                        // ori >= 0.0;
                        // An invalid new tet.
                        // This may happen if the mesh contains inverted elements.
                        if opm.max_min_volume != 0 {
                            val = -self.orient3dfast(&self.pt(pa), &self.pt(pb), &self.pt(pc), &nextpt);
                        } else {
                            // Discard this point.
                            break; // j
                        }
                    } // if (ori >= 0.0)
                    // Stop looping when the object value is not improved.
                    if val <= opm.imprval {
                        break; // j
                    } else {
                        // Remember the smallest improved value.
                        if j == 0 {
                            minval = val;
                        } else {
                            minval = if val < minval { val } else { minval };
                        }
                    }
                    j += 1;
                } // j
                if j == objects {
                    // The function value has been improved.
                    opm.imprval = minval;
                    // Save the new location of the point.
                    for j in 0..3 {
                        bestpt[j] = nextpt[j];
                    }
                }
                // Swap k-th and (object-i-1)-th entries.
                let j = (objects - i - 1) as usize;
                let list = &mut self.tl[linkfacelist];
                let swaptet = list[j];
                list[j] = list[k as usize];
                list[k as usize] = swaptet;
            } // i

            diff = opm.imprval - oldval;
            if diff > 0.0 {
                // Is the function value improved effectively?
                if opm.max_min_volume != 0 {
                    //if ((diff / oldval) < b->epsilon) diff = 0.0;
                } else if opm.min_max_aspectratio != 0 {
                    if (diff / oldval) < 1e-3 {
                        diff = 0.0;
                    }
                } else if opm.min_max_dihedangle != 0 {
                    // (angle-based test disabled in TetGen)
                } else {
                    // Unknown objective function.
                    terminatetetgen(2);
                }
            }

            if diff > 0.0 {
                // Yes, move p to the new location and continue.
                for j in 0..3 {
                    startpt[j] = bestpt[j];
                }
                iter += 1;
                if (opm.maxiter > 0) && (iter >= opm.maxiter) {
                    // Maximum smoothing iterations reached.
                    break;
                }
            } else {
                break;
            }
        } // while (1)

        if iter > 0 {
            // The point has been smoothed.
            opm.smthiter = iter; // Remember the number of iterations.
            // The point has been smoothed. Update it to its new position.
            for i in 0..3 {
                smtpt[i] = startpt[i];
            }
        }

        iter
    }

    /// tetgen.cxx:35584 (1.6.1)
    pub fn jettisonnodes(&mut self) {
        let mut pointloop: Point;
        let mut jetflag: bool;
        let mut oldidx: i32;
        let mut newidx: i32;
        let mut remcount: i32;

        if self.b.quiet == 0 {
            eprintln!("Jettisoning redundant points.");
        }

        self.points.traversalinit();
        pointloop = self.pointtraverse();
        oldidx = 0;
        newidx = 0; // in->firstnumber;
        remcount = 0;
        while pointloop != NULL {
            jetflag = (self.pointtype(pointloop) == DUPLICATEDVERTEX) || (self.pointtype(pointloop) == UNUSEDVERTEX);
            if jetflag {
                // It is a duplicated or unused point, delete it.
                self.pointdealloc(pointloop);
                remcount += 1;
            } else {
                // Re-index it.
                self.setpointmark(pointloop, newidx + self.inp.firstnumber);
                if let Some(list) = self.inp.pointmarkerlist.as_mut() {
                    if oldidx < self.inp.numberofpoints {
                        // Re-index the point marker as well.
                        list[newidx as usize] = list[oldidx as usize];
                    }
                }
                newidx += 1;
            }
            oldidx += 1;
            pointloop = self.pointtraverse();
        }
        let _ = (oldidx, remcount);
        if self.b.verbose != 0 {
            eprintln!("  {} duplicated vertices are removed.", self.dupverts);
            eprintln!("  {} unused vertices are removed.", self.unuverts);
        }
        self.dupverts = 0;
        self.unuverts = 0;

        // The following line ensures that dead items in the pool of nodes cannot
        //   be allocated for the new created nodes. This ensures that the input
        //   nodes will occur earlier in the output files, and have lower indices.
        self.points.dead.clear();
    }

    /// tetgen.cxx:35643 (1.6.1). `highorder()` (`-o2`): a new point at the midpoint of every edge of the mesh (after all
    /// other points), recorded per tet in `highordertable` in the order of `ver2edge` (for a tet `[a, b, c, d]`: the
    /// edges `dc`, `da`, `ba`, `bc`, `bd`, `ac`, as `org`/`dest` of the versions `edge2ver`).
    pub fn highorder(&mut self) {
        if self.b.quiet == 0 {
            eprintln!("Adding vertices for second-order tetrahedra.");
        }

        // Initialize the 'highordertable'. (Every tet gets six NULL points; TetGen overwrites the slot of the
        //   element markers with a pointer to them.)
        self.highordertable = vec![[NULL; 6]; self.tets.len()];

        // The following line ensures that dead items in the pool of nodes cannot
        //   be allocated for the extra nodes associated with high order elements.
        //   This ensures that the primary nodes (at the corners of elements) will
        //   occur earlier in the output files, and have lower indices, than the
        //   extra nodes.
        self.points.dead.clear();

        // To create a unique node on each edge. Loop over all tetrahedra, and
        //   look at the six edges of each tetrahedron.  If the extra node in
        //   the tetrahedron corresponding to this edge is NULL, create a node
        //   for this edge, at the same time, set the new node into the extra
        //   node lists of all other tetrahedra sharing this edge.
        self.tetrahedrons.traversalinit();
        let mut tetloop = TriFace { tet: self.tetrahedrontraverse(), ver: 0 };
        while tetloop.tet != NULL {
            let mut worktet = TriFace { tet: tetloop.tet, ver: 0 };
            for i in 0..6 {
                if self.highordertable[tetloop.tet as usize][i] == NULL {
                    // Go to the ith-edge.
                    worktet.ver = EDGE2VER[i];
                    // Create a new point in the middle of this edge.
                    let torg = self.pt(self.org(worktet));
                    let tdest = self.pt(self.dest(worktet));
                    let newpoint = self.makepoint(FREEVOLVERTEX);
                    for j in 0..3 {
                        self.pt_mut(newpoint)[j] = 0.5 * (torg[j] + tdest[j]);
                    }
                    let (porg, pdest) = (self.org(worktet), self.dest(worktet));
                    for j in 0..self.numpointattrib {
                        let v = 0.5 * (self.pointattr(porg, j) + self.pointattr(pdest, j));
                        self.setpointattr(newpoint, j, v);
                    }
                    // Interpolate its metrics. (The slots after pointmtrindex: the metric, then the insertion radius;
                    //   see transfernodes().)
                    for j in 0..self.inp.numberofpointmtrs {
                        let nmtr = self.sizeoftensor - self.useinsertradius;
                        if j < nmtr {
                            self.pts[newpoint as usize].mtr = 0.5 * (self.pts[porg as usize].mtr + self.pts[pdest as usize].mtr);
                        } else if j < self.sizeoftensor {
                            let v = 0.5 * (self.getpointinsradius(porg) + self.getpointinsradius(pdest));
                            self.setpointinsradius(newpoint, v);
                        }
                    }
                    // Set this point into all extra node lists at this edge.
                    let mut spintet = worktet;
                    loop {
                        if !self.ishulltet(spintet) {
                            self.highordertable[spintet.tet as usize][VER2EDGE[spintet.ver]] = newpoint;
                        }
                        self.fnextself(&mut spintet);
                        if spintet.tet == worktet.tet {
                            break;
                        }
                    }
                } // if (!extralist[i])
            } // i
            tetloop.tet = self.tetrahedrontraverse();
        }
    }
}
