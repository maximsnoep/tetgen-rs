//! Point insertion (tetgen.cxx, `flip_cxx`: `insertpoint`, `insertpoint_abort`).
//!
//! Port of TetGen 1.6.1 by Hang Si (WIAS Berlin). AGPL-3.0-or-later.

use crate::mesh::*;
use crate::refine::{BADSUBFACS, BADSUBSEGS};

/// `splitsh != NULL && splitsh->sh != NULL`.
#[inline]
fn nonnull(f: &Option<&mut Face>) -> bool {
    match f {
        Some(s) => s.sh != NULL,
        None => false,
    }
}

impl TetgenMesh {
    /// The lifted height `pt[3]` of a weighted point (`-w`).
    // Not ported: -w (PointRec has no 4th coordinate).
    fn insert_pheight(&self, _p: Point) -> Real {
        terminatetetgen(2)
    }

    /// `insphere_s` or, for `-w`, `orient4d_s` on the four vertices of a tet and `insertpt`.
    fn insert_delaunaytest(&self, tet: u32, insertpt: Point) -> Real {
        let pts = self.t(tet).v;
        if self.b.weighted != 0 { self.orient4d_s(pts[0], pts[1], pts[2], pts[3], insertpt, self.insert_pheight(pts[0]), self.insert_pheight(pts[1]), self.insert_pheight(pts[2]), self.insert_pheight(pts[3]), self.insert_pheight(insertpt)) } else { self.insphere_s(pts[0], pts[1], pts[2], pts[3], insertpt) }
    }

    /// tetgen.cxx:9219 (1.6.1)
    ///
    /// Insert a point into the current tetrahedralization (Bowyer-Watson). It first finds a
    /// cavity C(p) of tets conflicting with p, validates it (star-shaped), then deletes the tets
    /// in C(p) and fills it with new tets connecting p to the boundary faces of C(p).
    pub fn insertpoint(&mut self, insertpt: Point, searchtet: &mut TriFace, mut splitsh: Option<&mut Face>, mut splitseg: Option<&mut Face>, ivf: &mut InsertVertexFlags) -> i32 {
        let mut spintet: TriFace;
        let mut neightet: TriFace;
        let mut neineitet = TriFace::default();
        let mut oldtet: TriFace;
        let mut newtet = TriFace::default();
        let mut newneitet: TriFace;
        let mut checksh = Face::default();
        let mut neighsh: Face;
        let mut checkseg: Face;
        let (mut pa, mut pb, mut pc): (Point, Point, Point);
        let mut loc: LocateResult = OUTSIDE;
        let mut sign: Real;
        let mut ori: Real;
        let mut attrib: Real;
        let mut volume: Real;
        let mut enqflag: bool;
        let mut i: i64;
        let mut j: i64;
        let mut k: i64;
        let mut s: i64;

        if self.b.verbose > 2 {
            eprintln!("      Insert point {}", self.pointmark(insertpt));
        }

        // Locate the point.
        if searchtet.tet != NULL {
            loc = ivf.iloc;
        }

        if loc == OUTSIDE {
            if searchtet.tet == NULL {
                if self.b.weighted == 0 {
                    self.randomsample(insertpt, searchtet);
                } else {
                    // Weighted DT. There may exist dangling vertex.
                    *searchtet = self.recenttet;
                }
            }
            // Locate the point.
            loc = self.locate(insertpt, searchtet, 0);
        }

        ivf.iloc = loc; // The return value.

        if self.b.weighted != 0 {
            if loc != OUTSIDE {
                // Check if this vertex is regular.
                sign = self.insert_delaunaytest(searchtet.tet, insertpt);
                if sign > 0.0 {
                    // This new vertex lies above the lower hull. Do not insert it.
                    ivf.iloc = NONREGULAR;
                    return 0;
                }
            }
        }

        // Create the initial cavity C(p) which contains all tetrahedra that
        //   intersect p. It may include 1, 2, or n tetrahedra.
        // If p lies on a segment or subface, also create the initial sub-cavity
        //   sC(p) which contains all subfaces (and segment) which intersect p.

        if loc == OUTSIDE {
            self.flip14count += 1;
            // The current hull will be enlarged.
            // Add four adjacent boundary tets into list.
            for i in 0..4 {
                neightet = decode(self.t(searchtet.tet).nb[i]);
                neightet.ver = EPIVOT[neightet.ver];
                self.tl[CAVEBDRYLIST].push(neightet);
            }
            self.infect(*searchtet);
            self.tl[CAVEOLDTETLIST].push(*searchtet);
        } else if loc == INTETRAHEDRON {
            self.flip14count += 1;
            // Add four adjacent boundary tets into list.
            for i in 0..4 {
                neightet = decode(self.t(searchtet.tet).nb[i]);
                neightet.ver = EPIVOT[neightet.ver];
                self.tl[CAVEBDRYLIST].push(neightet);
            }
            self.infect(*searchtet);
            self.tl[CAVEOLDTETLIST].push(*searchtet);
        } else if loc == ONFACE {
            self.flip26count += 1;
            // Add six adjacent boundary tets into list.
            let jj = searchtet.ver & 3; // The current face number.
            for i in 1..4 {
                neightet = decode(self.t(searchtet.tet).nb[(jj + i) % 4]);
                neightet.ver = EPIVOT[neightet.ver];
                self.tl[CAVEBDRYLIST].push(neightet);
            }
            spintet = decode(self.t(searchtet.tet).nb[jj]);
            let jj = spintet.ver & 3; // The current face number.
            for i in 1..4 {
                neightet = decode(self.t(spintet.tet).nb[(jj + i) % 4]);
                neightet.ver = EPIVOT[neightet.ver];
                self.tl[CAVEBDRYLIST].push(neightet);
            }
            self.infect(spintet);
            self.tl[CAVEOLDTETLIST].push(spintet);
            self.infect(*searchtet);
            self.tl[CAVEOLDTETLIST].push(*searchtet);

            if ivf.splitbdflag != 0 {
                if nonnull(&splitsh) {
                    // Create the initial sub-cavity sC(p).
                    let sh = **splitsh.as_ref().unwrap();
                    self.smarktest(sh);
                    self.fl[CAVESHLIST].push(sh);
                }
            } // if (splitbdflag)
        } else if loc == ONEDGE {
            self.flipn2ncount += 1;
            // Add all adjacent boundary tets into list.
            spintet = *searchtet;
            loop {
                neightet = eorgoppo(spintet);
                neightet = decode(self.t(neightet.tet).nb[neightet.ver & 3]);
                neightet.ver = EPIVOT[neightet.ver];
                self.tl[CAVEBDRYLIST].push(neightet);
                neightet = edestoppo(spintet);
                neightet = decode(self.t(neightet.tet).nb[neightet.ver & 3]);
                neightet.ver = EPIVOT[neightet.ver];
                self.tl[CAVEBDRYLIST].push(neightet);
                self.infect(spintet);
                self.tl[CAVEOLDTETLIST].push(spintet);
                self.fnextself(&mut spintet);
                if spintet.tet == searchtet.tet {
                    break;
                }
            } // while (1)

            if ivf.splitbdflag != 0 {
                // Create the initial sub-cavity sC(p).
                if nonnull(&splitseg) {
                    let seg = splitseg.as_deref_mut().unwrap();
                    self.smarktest(*seg);
                    seg.shver = 0;
                    let sh = self.spivot(*seg);
                    // C++ writes through `splitsh` here (NULL would crash in C++).
                    **splitsh.as_mut().expect("insertpoint: splitsh is NULL") = sh;
                }
                if let Some(ssh) = splitsh.as_deref() {
                    if ssh.sh != NULL {
                        let ssh = *ssh;
                        // Collect all subfaces share at this edge.
                        pa = self.sorg(ssh);
                        neighsh = ssh;
                        loop {
                            // Adjust the origin of its edge to be 'pa'.
                            if self.sorg(neighsh) != pa {
                                sesymself(&mut neighsh);
                            }
                            // Add this face into list (in B-W cavity).
                            self.smarktest(neighsh);
                            self.fl[CAVESHLIST].push(neighsh);
                            // Add this face into face-at-splitedge list.
                            self.fl[CAVESEGSHLIST].push(neighsh);
                            // Go to the next face at the edge.
                            self.spivotself(&mut neighsh);
                            // Stop if all faces at the edge have been visited.
                            if neighsh.sh == ssh.sh {
                                break;
                            }
                            if neighsh.sh == NULL {
                                break;
                            }
                        } // while (1)
                    } // if (not a dangling segment)
                }
            } // if (splitbdflag)
        } else if loc == INSTAR {
            // We assume that all tets in the star are given in 'caveoldtetlist',
            //   and they are all infected.
            if self.tl[CAVEBDRYLIST].is_empty() {
                // Collect the boundary faces of the star.
                i = 0;
                while i < self.tl[CAVEOLDTETLIST].len() as i64 {
                    let cavetet = self.tl[CAVEOLDTETLIST][i as usize];
                    // Check its 4 neighbor tets.
                    for j in 0..4 {
                        neightet = decode(self.t(cavetet.tet).nb[j]);
                        if !self.infected(neightet) {
                            // It's a boundary face.
                            neightet.ver = EPIVOT[neightet.ver];
                            self.tl[CAVEBDRYLIST].push(neightet);
                        }
                    }
                    i += 1;
                }
            } // if (cavebdrylist->objects == 0)
        } else if loc == ONVERTEX {
            // The point already exist. Do nothing and return.
            return 0;
        } else if loc == ENCSUBFACE {
            ivf.iloc = ENCSUBFACE;
            return 0;
        } else {
            // Unknown case
            terminatetetgen(2);
        }

        if ivf.collect_inial_cavity_flag != 0 {
            for i in 0..self.tl[CAVEOLDTETLIST].len() {
                let cavetet = self.tl[CAVEOLDTETLIST][i];
                self.cave_oldtet_list.push(cavetet.tet);
            }
            // Do not insert this point.
            self.insertpoint_abort(splitseg.as_deref_mut(), ivf);
            //  ivf->iloc = NULLCAVITY;
            return 0;
        } // if (ivf->collect_inial_cavity_flag)

        if (self.b.plc != 0 || self.b.quality != 0) && (loc != INSTAR) {
            // Reject the new point if it lies too close to an existing point (b->plc),
            // or it lies inside a protecting ball of near vertex (ivf->rejflag & 4).
            // Collect the list of vertices of the initial cavity.
            if loc == OUTSIDE {
                let pts = self.t(searchtet.tet).v;
                for i in 0..3 {
                    self.pl[CAVETETVERTLIST].push(pts[i]);
                }
            } else if loc == INTETRAHEDRON {
                let pts = self.t(searchtet.tet).v;
                for i in 0..4 {
                    self.pl[CAVETETVERTLIST].push(pts[i]);
                }
            } else if loc == ONFACE {
                let pts = self.t(searchtet.tet).v;
                for i in 0..3 {
                    self.pl[CAVETETVERTLIST].push(pts[i]);
                }
                if pts[3] != DUMMYPOINT {
                    self.pl[CAVETETVERTLIST].push(pts[3]);
                }
                spintet = self.fsym(*searchtet);
                if self.oppo(spintet) != DUMMYPOINT {
                    let p = self.oppo(spintet);
                    self.pl[CAVETETVERTLIST].push(p);
                }
            } else if loc == ONEDGE {
                spintet = *searchtet;
                let (o, d) = (self.org(spintet), self.dest(spintet));
                self.pl[CAVETETVERTLIST].push(o);
                self.pl[CAVETETVERTLIST].push(d);
                loop {
                    if self.apex(spintet) != DUMMYPOINT {
                        let a = self.apex(spintet);
                        self.pl[CAVETETVERTLIST].push(a);
                    }
                    self.fnextself(&mut spintet);
                    if spintet.tet == searchtet.tet {
                        break;
                    }
                }
            }

            let rejptflag = ivf.rejflag & 4;
            let mut rd: Real;
            let mut ins_radius: Real;
            let mut pts: Point = NULL;

            for i in 0..self.pl[CAVETETVERTLIST].len() {
                let parypt = self.pl[CAVETETVERTLIST][i];
                rd = distance(&self.pt(parypt), &self.pt(insertpt));
                // Is the point very close to an existing point?
                if rd < self.minedgelength {
                    if !self.create_a_shorter_edge(insertpt, parypt) && ivf.ignore_near_vertex == 0 {
                        pts = parypt;
                        loc = NEARVERTEX;
                        break;
                    }
                }
                if self.b.refine != 0 && (self.b.min_edge_length > 0.) {
                    if rd < self.b.min_edge_length {
                        pts = parypt;
                        loc = MINEDGELENGTH;
                        break;
                    }
                }
                if ivf.check_insert_radius != 0 {
                    //if (useinsertradius) {
                    ins_radius = self.getpointinsradius(parypt);
                    if ins_radius > 0.0 {
                        if rd < ins_radius {
                            if !self.create_a_shorter_edge(insertpt, parypt) {
                                // Reject the isnertion of this vertex.
                                pts = parypt;
                                loc = ENCVERTEX;
                                break;
                            }
                        }
                    }
                }
                if rejptflag != 0 {
                    // Is the point encroaches upon an existing point?
                    if rd < (0.5 * self.p(parypt).mtr) {
                        pts = parypt;
                        loc = ENCVERTEX;
                        break;
                    }
                }
            }
            self.pl[CAVETETVERTLIST].clear(); // Clear the work list.

            if pts != NULL {
                // The point is either too close to an existing vertex (NEARVERTEX)
                //   or encroaches upon (inside the protecting ball) of that vertex.
                // (NEARVERTEX, ENCVERTEX or MINEDGELENGTH: the same.)
                *searchtet = self.point2tetorg(pts);
                self.insertpoint_abort(splitseg.as_deref_mut(), ivf);
                ivf.iloc = loc;
                return 0;
            }
        } // if ((b->plc || b->quality) && (loc != INSTAR))

        if ivf.assignmeshsize != 0 {
            // Assign mesh size for the new point.
            // Not ported: -m (bgm is always NULL; the background-mesh branch is omitted).
            let v = self.getpointmeshsize(insertpt, searchtet, loc);
            self.pm(insertpt).mtr = v;
        } // if (assignmeshsize)

        if ivf.bowywat != 0 {
            // Update the cavity C(p) using the Bowyer-Watson algorithm.
            // Swap 'cavetetlist' and 'cavebdrylist'.
            self.tl.v.swap(CAVETETLIST.0, CAVEBDRYLIST.0);
            i = 0;
            while i < self.tl[CAVETETLIST].len() as i64 {
                // 'cavetet' is an adjacent tet at outside of the cavity.
                let mut cavetet = self.tl[CAVETETLIST][i as usize];
                // The tet may be tested and included in the (enlarged) cavity.
                if !self.infected(cavetet) {
                    // Check for two possible cases for this tet:
                    //   (1) It is a cavity tet, or
                    //   (2) it is a cavity boundary face.
                    enqflag = false;
                    if !self.marktested(cavetet) {
                        // Do Delaunay (in-sphere) test.
                        let pts = self.t(cavetet.tet).v;
                        if pts[3] != DUMMYPOINT {
                            // A volume tet. Operate on it.
                            sign = self.insert_delaunaytest(cavetet.tet, insertpt);
                            enqflag = sign < 0.0;
                        } else {
                            if self.nonconvex == 0 {
                                // Test if this hull face is visible by the new point.
                                ori = self.orient3d(pts[0], pts[1], pts[2], insertpt);
                                if ori < 0.0 {
                                    // A visible hull face.
                                    // Include it in the cavity. The convex hull will be enlarged.
                                    enqflag = true;
                                } else if ori == 0.0 {
                                    // A coplanar hull face. We need to test if this hull face is
                                    //   Delaunay or not. We test if the adjacent tet (not faked)
                                    //   of this hull face is Delaunay or not.
                                    neineitet = decode(self.t(cavetet.tet).nb[3]);
                                    if !self.infected(neineitet) {
                                        if !self.marktested(neineitet) {
                                            // Do Delaunay test on this tet.
                                            sign = self.insert_delaunaytest(neineitet.tet, insertpt);
                                            enqflag = sign < 0.0;
                                        }
                                    } else {
                                        // The adjacent tet is non-Delaunay. The hull face is non-
                                        //   Delaunay as well. Include it in the cavity.
                                        enqflag = true;
                                    } // if (!infected(neineitet))
                                } // if (ori == 0.0)
                            } else {
                                // A hull face (must be a subface).
                                // We FIRST include it in the initial cavity if the adjacent tet
                                //   (not faked) of this hull face is not Delaunay wrt p.
                                //   Whether it belongs to the final cavity will be determined
                                //   during the validation process. 'validflag'.
                                neineitet = decode(self.t(cavetet.tet).nb[3]);
                                if !self.infected(neineitet) {
                                    if !self.marktested(neineitet) {
                                        // Do Delaunay test on this tet.
                                        sign = self.insert_delaunaytest(neineitet.tet, insertpt);
                                        enqflag = sign < 0.0;
                                    }
                                } else {
                                    // The adjacent tet is non-Delaunay. The hull face is non-
                                    //   Delaunay as well. Include it in the cavity.
                                    enqflag = true;
                                } // if (infected(neineitet))
                            } // if (nonconvex)
                        } // if (pts[7] != dummypoint)
                        self.marktest(cavetet); // Only test it once.
                    } // if (!marktested(*cavetet))

                    if enqflag {
                        // Found a tet in the cavity. Put other three faces in check list.
                        let kk = cavetet.ver & 3; // The current face number
                        for j in 1..4 {
                            neightet = decode(self.t(cavetet.tet).nb[(j + kk) % 4]);
                            self.prefetch_tet(neightet.tet);
                            self.tl[CAVETETLIST].push(neightet);
                        }
                        self.infect(cavetet);
                        self.tl[CAVEOLDTETLIST].push(cavetet);
                    } else {
                        // Found a boundary face of the cavity.
                        cavetet.ver = EPIVOT[cavetet.ver];
                        self.tl[CAVETETLIST][i as usize] = cavetet;
                        self.tl[CAVEBDRYLIST].push(cavetet);
                    }
                } // if (!infected(*cavetet))
                i += 1;
            } // i

            self.tl[CAVETETLIST].clear(); // Clear the working list.
        } // if (ivf->bowywat)

        if ivf.refineflag > 0 {
            // The new point is inserted by Delaunay refinement, i.e., it is the
            //   circumcenter of a tetrahedron, or a subface, or a segment.
            //   Do not insert this point if the tetrahedron, or subface, or segment
            //   is not inside the final cavity.
            if (ivf.refineflag == 1) && !self.infected(ivf.refinetet) {
                self.insertpoint_abort(splitseg.as_deref_mut(), ivf);
                ivf.iloc = BADELEMENT;
                return 0;
            }
        } // if (ivf->refineflag)

        if self.checksubsegflag != 0 {
            // Collect all segments of C(p).
            for i in 0..self.tl[CAVEOLDTETLIST].len() {
                let cavetet = self.tl[CAVEOLDTETLIST][i];
                let ssptr = self.tseg[cavetet.tet as usize];
                for j in 0..6 {
                    if ssptr[j] != NULL {
                        checkseg = sdecode(ssptr[j]);
                        if !self.sinfected(checkseg) {
                            self.sinfect(checkseg);
                            self.fl[CAVETETSEGLIST].push(checkseg);
                        }
                    }
                } // j
            } // i
            // Uninfect collected segments.
            for i in 0..self.fl[CAVETETSEGLIST].len() {
                let paryseg = self.fl[CAVETETSEGLIST][i];
                self.suninfect(paryseg);
            }

            if (ivf.rejflag & 1) != 0 {
                // Reject this point if it encroaches upon any segment.
                for i in 0..self.fl[CAVETETSEGLIST].len() {
                    let paryseg1 = self.fl[CAVETETSEGLIST][i];
                    let mut encpt = insertpt;
                    if self.check_enc_segment(&paryseg1, &mut encpt) {
                        let bf = BadFace { ss: paryseg1, forg: self.sorg(paryseg1), fdest: self.sdest(paryseg1), ..BadFace::default() };
                        self.bl[ENCSEGLIST].push(bf);
                    }
                } // i
                if (ivf.rejflag & 1) != 0 && !self.bl[ENCSEGLIST].is_empty() {
                    self.insertpoint_abort(splitseg.as_deref_mut(), ivf);
                    ivf.iloc = ENCSEGMENT;
                    return 0;
                }
            }
        } // if (checksubsegflag)

        if self.checksubfaceflag != 0 {
            // Collect all subfaces of C(p).
            for i in 0..self.tl[CAVEOLDTETLIST].len() {
                let cavetet = self.tl[CAVEOLDTETLIST][i];
                let sptr = self.t(cavetet.tet).sub;
                for j in 0..4 {
                    if sptr[j] != NULL {
                        checksh = sdecode(sptr[j]);
                        if !self.sinfected(checksh) {
                            self.sinfect(checksh);
                            self.fl[CAVETETSHLIST].push(checksh);
                        }
                    }
                } // j
            } // i
            // Uninfect collected subfaces.
            for i in 0..self.fl[CAVETETSHLIST].len() {
                let parysh = self.fl[CAVETETSHLIST][i];
                self.suninfect(parysh);
            }

            if (ivf.rejflag & 2) != 0 {
                let mut ccent: [Real; 3] = [0.0; 3];
                let mut radius: Real = 0.0;
                // Reject this point if it encroaches upon any subface.
                for i in 0..self.fl[CAVETETSHLIST].len() {
                    let parysh = self.fl[CAVETETSHLIST][i];
                    if self.get_subface_ccent(&parysh, &mut ccent) {
                        let mut encpt = insertpt;
                        if self.check_enc_subface(&parysh, &mut encpt, &ccent, &mut radius) {
                            // This new vertex encroaches this subface.
                            // Check if this subface contains the projection of this vertex.
                            let mut prjpt = [0.0; 3];
                            let mut abovept = [0.0; 3];
                            let pa1 = self.sorg(parysh);
                            let pb1 = self.sdest(parysh);
                            let pc1 = self.sapex(parysh);
                            self.projpt2face(&self.pt(insertpt), pa1, pb1, pc1, &mut prjpt);
                            self.parallel_shift(pa1, pb1, pc1, pa1, &mut abovept);
                            let (ca1, cb1, cc1) = (self.pt(pa1), self.pt(pb1), self.pt(pc1));
                            let mut ori = self.orient3d_c(&ca1, &cb1, &abovept, &prjpt);
                            if ori >= 0. {
                                ori = self.orient3d_c(&cb1, &cc1, &abovept, &prjpt);
                                if ori >= 0. {
                                    ori = self.orient3d_c(&cc1, &ca1, &abovept, &prjpt);
                                }
                            }
                            if ori >= 0. {
                                let mut bface = BadFace { ss: parysh, forg: pa1, fdest: pb1, fapex: pc1, noppo: NULL, key: radius, ..BadFace::default() };
                                for j in 0..3 {
                                    bface.cent[j] = ccent[j];
                                }
                                for j in 3..6 {
                                    bface.cent[j] = 0.;
                                }
                                self.bl[ENCSHLIST].push(bface);
                            }
                        }
                    }
                }
                if !self.bl[ENCSHLIST].is_empty() {
                    self.insertpoint_abort(splitseg.as_deref_mut(), ivf);
                    ivf.iloc = ENCSUBFACE;
                    return 0;
                }
            }
        } // if (checksubfaceflag)

        if (ivf.iloc == OUTSIDE) && ivf.refineflag != 0 {
            // The vertex lies outside of the domain. And it does not encroach
            //   upon any boundary segment or subface. Do not insert it.
            self.insertpoint_abort(splitseg.as_deref_mut(), ivf);
            return 0;
        }

        if ivf.splitbdflag != 0 {
            // The new point locates in surface mesh. Update the sC(p).
            // We have already 'smarktested' the subfaces which directly intersect
            //   with p in 'caveshlist'. From them, we 'smarktest' their neighboring
            //   subfaces which are included in C(p). Do not across a segment.
            i = 0;
            while i < self.fl[CAVESHLIST].len() as i64 {
                checksh = self.fl[CAVESHLIST][i as usize];
                for _j in 0..3 {
                    if !self.isshsubseg(checksh) {
                        neighsh = self.spivot(checksh);
                        if !self.smarktested(neighsh) {
                            neightet = self.stpivot(neighsh);
                            if self.infected(neightet) {
                                self.fsymself(&mut neightet);
                                if self.infected(neightet) {
                                    // This subface is inside C(p).
                                    // Check if its diametrical circumsphere encloses 'p'.
                                    //   The purpose of this check is to avoid forming invalid
                                    //   subcavity in surface mesh.
                                    sign = self.incircle3d(self.sorg(neighsh), self.sdest(neighsh), self.sapex(neighsh), insertpt);
                                    if sign < 0.0 {
                                        self.smarktest(neighsh);
                                        self.fl[CAVESHLIST].push(neighsh);
                                    }
                                }
                            }
                        }
                    }
                    senextself(&mut checksh);
                } // j
                i += 1;
            } // i
        } // if (ivf->splitbdflag)

        if ivf.validflag != 0 {
            // Validate C(p) and update it if it is not star-shaped.
            let mut cutcount: i32 = 0;

            if ivf.respectbdflag != 0 {
                // The initial cavity may include subfaces which are not on the facets
                //   being splitting. Find them and make them as boundary of C(p).
                // Comment: We have already 'smarktested' the subfaces in sC(p). They
                //   are completely inside C(p).
                for i in 0..self.fl[CAVETETSHLIST].len() {
                    let parysh = self.fl[CAVETETSHLIST][i];
                    neightet = self.stpivot(parysh);
                    if self.infected(neightet) {
                        self.fsymself(&mut neightet);
                        if self.infected(neightet) {
                            // Found a subface inside C(p).
                            if !self.smarktested(parysh) {
                                // It is possible that this face is a boundary subface.
                                // Check if it is a hull face.
                                if self.oppo(neightet) != DUMMYPOINT {
                                    self.fsymself(&mut neightet);
                                }
                                if self.oppo(neightet) != DUMMYPOINT {
                                    ori = self.orient3d(self.org(neightet), self.dest(neightet), self.apex(neightet), insertpt);
                                    if ori < 0.0 {
                                        // A visible face, get its neighbor face.
                                        self.fsymself(&mut neightet);
                                        ori = -ori; // It must be invisible by p.
                                    }
                                } else {
                                    // A hull tet. It needs to be cut.
                                    ori = 1.0;
                                }
                                // Cut this tet if it is either invisible by or coplanar with p.
                                if ori >= 0.0 {
                                    self.uninfect(neightet);
                                    self.unmarktest(neightet);
                                    cutcount += 1;
                                    neightet.ver = EPIVOT[neightet.ver];
                                    self.tl[CAVEBDRYLIST].push(neightet);
                                    // Add three new faces to find new boundaries.
                                    for _j in 0..3 {
                                        neineitet = esym(neightet);
                                        neineitet.ver = EPIVOT[neineitet.ver];
                                        self.tl[CAVEBDRYLIST].push(neineitet);
                                        enextself(&mut neightet);
                                    }
                                } // if (ori >= 0)
                            }
                        }
                    }
                } // i

                // The initial cavity may include segments in its interior. We need to
                //   Update the cavity so that these segments are on the boundary of
                //   the cavity.
                for i in 0..self.fl[CAVETETSEGLIST].len() {
                    let paryseg = self.fl[CAVETETSEGLIST][i];
                    // Check this segment if it is not a splitting segment.
                    if !self.smarktested(paryseg) {
                        neightet = self.sstpivot1(paryseg);
                        spintet = neightet;
                        loop {
                            if !self.infected(spintet) {
                                break;
                            }
                            self.fnextself(&mut spintet);
                            if spintet.tet == neightet.tet {
                                break;
                            }
                        }
                        if self.infected(spintet) {
                            // Find an adjacent tet at this segment such that both faces
                            //   at this segment are not visible by p.
                            pa = self.org(neightet);
                            pb = self.dest(neightet);
                            spintet = neightet;
                            j = 0;
                            loop {
                                // Check if this face is visible by p.
                                pc = self.apex(spintet);
                                if pc != DUMMYPOINT {
                                    ori = self.orient3d(pa, pb, pc, insertpt);
                                    if ori >= 0.0 {
                                        // Not visible. Check another face in this tet.
                                        neineitet = esym(spintet);
                                        pc = self.apex(neineitet);
                                        if pc != DUMMYPOINT {
                                            ori = self.orient3d(pb, pa, pc, insertpt);
                                            if ori >= 0.0 {
                                                // Not visible. Found this face.
                                                j = 1; // Flag that it is found.
                                                break;
                                            }
                                        }
                                    }
                                }
                                self.fnextself(&mut spintet);
                                if spintet.tet == neightet.tet {
                                    break;
                                }
                            }
                            if j == 0 {
                                // Not found such a face.
                                terminatetetgen(2);
                            }
                            neightet = spintet;
                            if self.b.verbose > 4 {
                                eprintln!("        Cut tet ({}, {}, {}, {})", self.pointmark(self.org(neightet)), self.pointmark(self.dest(neightet)), self.pointmark(self.apex(neightet)), self.pointmark(self.oppo(neightet)));
                            }
                            self.uninfect(neightet);
                            self.unmarktest(neightet);
                            cutcount += 1;
                            neightet.ver = EPIVOT[neightet.ver];
                            self.tl[CAVEBDRYLIST].push(neightet);
                            // Add three new faces to find new boundaries.
                            for _j in 0..3 {
                                neineitet = esym(neightet);
                                neineitet.ver = EPIVOT[neineitet.ver];
                                self.tl[CAVEBDRYLIST].push(neineitet);
                                enextself(&mut neightet);
                            }
                        }
                    }
                } // i
            } // if (ivf->respectbdflag)

            // Update the cavity by removing invisible faces until it is star-shaped.
            i = 0;
            while i < self.tl[CAVEBDRYLIST].len() as i64 {
                let cavetet = self.tl[CAVEBDRYLIST][i as usize];
                // 'cavetet' is an exterior tet adjacent to the cavity.
                // Check if its neighbor is inside C(p).
                neightet = self.fsym(cavetet);
                if self.infected(neightet) {
                    if self.apex(cavetet) != DUMMYPOINT {
                        // It is a cavity boundary face. Check its visibility.
                        if self.oppo(neightet) != DUMMYPOINT {
                            // Check if this face is visible by the new point.
                            if self.issubface(neightet) {
                                // We should only create a new tet that has a reasonable volume.
                                // Re-use 'volume' and 'attrib'.
                                pa = self.org(cavetet);
                                pb = self.dest(cavetet);
                                pc = self.apex(cavetet);
                                volume = self.orient3dfast(&self.pt(pa), &self.pt(pb), &self.pt(pc), &self.pt(insertpt));
                                attrib = distance(&self.pt(pa), &self.pt(pb)) * distance(&self.pt(pb), &self.pt(pc)) * distance(&self.pt(pc), &self.pt(pa));
                                if (volume.abs() / attrib) < self.b.epsilon {
                                    ori = 0.0;
                                } else {
                                    ori = self.orient3d(pa, pb, pc, insertpt);
                                }
                            } else {
                                ori = self.orient3d(self.org(cavetet), self.dest(cavetet), self.apex(cavetet), insertpt);
                            }
                            enqflag = ori > 0.0;
                            // Comment: if ori == 0 (coplanar case), we also cut the tet.
                        } else {
                            // It is a hull face. And its adjacent tet (at inside of the
                            //   domain) has been cut from the cavity. Cut it as well.
                            enqflag = false;
                        }
                    } else {
                        enqflag = true; // A hull edge.
                    }
                    if enqflag {
                        // This face is valid, save it.
                        self.tl[CAVETETLIST].push(cavetet);
                    } else {
                        self.uninfect(neightet);
                        self.unmarktest(neightet);
                        cutcount += 1;
                        // Add three new faces to find new boundaries.
                        for _j in 0..3 {
                            neineitet = esym(neightet);
                            neineitet.ver = EPIVOT[neineitet.ver];
                            self.tl[CAVEBDRYLIST].push(neineitet);
                            enextself(&mut neightet);
                        }
                        // 'cavetet' is not on the cavity boundary anymore.
                        self.unmarktest(cavetet);
                    }
                } else {
                    // 'cavetet' is not on the cavity boundary anymore.
                    self.unmarktest(cavetet);
                }
                i += 1;
            } // i

            if cutcount > 0 {
                // The cavity has been updated.
                // Update the cavity boundary faces.
                self.tl[CAVEBDRYLIST].clear();
                for i in 0..self.tl[CAVETETLIST].len() {
                    let cavetet = self.tl[CAVETETLIST][i];
                    // 'cavetet' was an exterior tet adjacent to the cavity.
                    neightet = self.fsym(cavetet);
                    if self.infected(neightet) {
                        // It is a cavity boundary face.
                        self.tl[CAVEBDRYLIST].push(cavetet);
                    } else {
                        // Not a cavity boundary face.
                        self.unmarktest(cavetet);
                    }
                }

                // Update the list of old tets.
                self.tl[CAVETETLIST].clear();
                for i in 0..self.tl[CAVEOLDTETLIST].len() {
                    let cavetet = self.tl[CAVEOLDTETLIST][i];
                    if self.infected(cavetet) {
                        self.tl[CAVETETLIST].push(cavetet);
                    }
                }
                // Swap 'cavetetlist' and 'caveoldtetlist'.
                self.tl.v.swap(CAVEOLDTETLIST.0, CAVETETLIST.0);

                // The cavity should contain at least one tet.
                if self.tl[CAVEOLDTETLIST].is_empty() {
                    self.insertpoint_abort(splitseg.as_deref_mut(), ivf);
                    ivf.iloc = NULLCAVITY; // BADELEMENT;
                    return 0;
                }

                if ivf.splitbdflag != 0 {
                    let mut cutshcount: i32 = 0;
                    // Update the sub-cavity sC(p).
                    i = 0;
                    while i < self.fl[CAVESHLIST].len() as i64 {
                        let parysh = self.fl[CAVESHLIST][i as usize];
                        if self.smarktested(parysh) {
                            enqflag = false;
                            neightet = self.stpivot(parysh);
                            if self.infected(neightet) {
                                self.fsymself(&mut neightet);
                                if self.infected(neightet) {
                                    enqflag = true;
                                }
                            }
                            if !enqflag {
                                self.sunmarktest(parysh);
                                // Use the last entry of this array to fill this entry.
                                j = self.fl[CAVESHLIST].len() as i64 - 1;
                                checksh = self.fl[CAVESHLIST][j as usize];
                                self.fl[CAVESHLIST][i as usize] = checksh;
                                cutshcount += 1;
                                self.fl[CAVESHLIST].pop(); // The list is shrinked.
                                i -= 1;
                            }
                        }
                        i += 1;
                    }

                    if cutshcount > 0 {
                        let mut ii: i32 = 0; // Count the number of invalid subfaces/segments.
                        // Valid the updated sub-cavity sC(p).
                        if loc == ONFACE {
                            if nonnull(&splitsh) {
                                // The to-be split subface should be in sC(p).
                                if !self.smarktested(**splitsh.as_ref().unwrap()) {
                                    ii += 1;
                                }
                            }
                        } else if loc == ONEDGE {
                            if nonnull(&splitseg) {
                                // The to-be split segment should be in sC(p).
                                if !self.smarktested(**splitseg.as_ref().unwrap()) {
                                    ii += 1;
                                }
                            }
                            if nonnull(&splitsh) {
                                let ssh = **splitsh.as_ref().unwrap();
                                // All subfaces at this edge should be in sC(p).
                                pa = self.sorg(ssh);
                                neighsh = ssh;
                                loop {
                                    // Adjust the origin of its edge to be 'pa'.
                                    if self.sorg(neighsh) != pa {
                                        sesymself(&mut neighsh);
                                    }
                                    // Add this face into list (in B-W cavity).
                                    if !self.smarktested(neighsh) {
                                        ii += 1;
                                    }
                                    // Go to the next face at the edge.
                                    self.spivotself(&mut neighsh);
                                    // Stop if all faces at the edge have been visited.
                                    if neighsh.sh == ssh.sh {
                                        break;
                                    }
                                    if neighsh.sh == NULL {
                                        break;
                                    }
                                } // while (1)
                            }
                        }

                        if ii > 0 {
                            // The updated sC(p) is invalid. Do not insert this vertex.
                            self.insertpoint_abort(splitseg.as_deref_mut(), ivf);
                            ivf.iloc = NULLCAVITY; // BADELEMENT;
                            return 0;
                        }
                    } // if (cutshcount > 0)
                } // if (ivf->splitbdflag)
            } // if (cutcount > 0)
        } // if (ivf->validflag)

        if ivf.refineflag != 0 {
            // The new point is inserted by Delaunay refinement, i.e., it is the
            //   circumcenter of a tetrahedron, or a subface, or a segment.
            //   Do not insert this point if the tetrahedron, or subface, or segment
            //   is not inside the final cavity.
            if ((ivf.refineflag == 1) && !self.infected(ivf.refinetet)) || ((ivf.refineflag == 2) && !self.smarktested(ivf.refinesh)) {
                self.insertpoint_abort(splitseg.as_deref_mut(), ivf);
                ivf.iloc = BADELEMENT;
                return 0;
            } else {
                // The following options are used in boundary recovery when we try to
                //   remove a crossing face (ivf->refineflag == 4) or a crossing edge
                //   (ivf->refineflag == 8). Reject this point if the face(or edge)
                //   survives after inserting this vertex.
                let mut bflag = false;
                if ivf.refineflag == 4 {
                    // Check if the face (ivf.refinetet) is removed.
                    // Both tets at this face should be in the cavity.
                    let adjtet = self.fsym(ivf.refinetet);
                    if !self.infected(ivf.refinetet) || !self.infected(adjtet) {
                        bflag = true;
                    }
                } else if ivf.refineflag == 8 {
                    // Check if the edge (ivf.refinetet) is removed.
                    // All tets at this edge should be in the cavity.
                    let mut spintet = ivf.refinetet;
                    loop {
                        if !self.infected(spintet) {
                            bflag = true;
                            break;
                        }
                        self.fnextself(&mut spintet);
                        if spintet.tet == ivf.refinetet.tet {
                            break;
                        }
                    }
                }
                if bflag {
                    // Reject this new point.
                    self.insertpoint_abort(splitseg.as_deref_mut(), ivf);
                    ivf.iloc = BADELEMENT;
                    return 0;
                }
            }
        } // if (ivf->refineflag)

        if nonnull(&splitseg) {
            // A segment will be split. It muts lie inside of the cavity.
            neightet = self.sstpivot1(**splitseg.as_ref().unwrap());
            if neightet.tet != NULL {
                // This is an existing segment.
                let mut bflag = false;
                spintet = neightet;
                loop {
                    if !self.infected(spintet) {
                        bflag = true;
                        break;
                    }
                    self.fnextself(&mut spintet);
                    if spintet.tet == neightet.tet {
                        break;
                    }
                }
                if bflag {
                    // Reject this new point.
                    self.insertpoint_abort(splitseg.as_deref_mut(), ivf);
                    ivf.iloc = BADELEMENT;
                    return 0;
                }
            } // if (neightet.tet != NULL)
        }

        if self.b.weighted != 0 || ivf.cdtflag != 0 || ivf.smlenflag != 0 || ivf.validflag != 0 || (self.b.min_edge_length > 0.) || (ivf.check_gr_ratio != 0) {
            // There may be other vertices inside C(p). We need to find them.
            // Collect all vertices of C(p).
            for i in 0..self.tl[CAVEOLDTETLIST].len() {
                let cavetet = self.tl[CAVEOLDTETLIST][i];
                let pts = self.t(cavetet.tet).v;
                for j in 0..4 {
                    if pts[j] != DUMMYPOINT {
                        if !self.pinfected(pts[j]) {
                            self.pinfect(pts[j]);
                            self.pl[CAVETETVERTLIST].push(pts[j]);
                        }
                    }
                } // j
            } // i
            // Uninfect all collected (cavity) vertices.
            for i in 0..self.pl[CAVETETVERTLIST].len() {
                let parypt = self.pl[CAVETETVERTLIST][i];
                self.puninfect(parypt);
            }
            if ivf.smlenflag != 0 || (self.b.min_edge_length > 0.) || (ivf.check_gr_ratio != 0) {
                // -L#
                let mut len: Real;
                // Get the length of the shortest edge connecting to 'newpt'.
                let parypt = self.pl[CAVETETVERTLIST][0];
                ivf.smlen = distance(&self.pt(parypt), &self.pt(insertpt));
                ivf.parentpt = parypt;
                for i in 1..self.pl[CAVETETVERTLIST].len() {
                    let parypt = self.pl[CAVETETVERTLIST][i];
                    len = distance(&self.pt(parypt), &self.pt(insertpt));
                    if len < ivf.smlen {
                        ivf.smlen = len;
                        ivf.parentpt = parypt;
                    }
                }
                if self.b.min_edge_length > 0. {
                    if ivf.smlen < self.b.min_edge_length {
                        // Do not insert this vertex. It will create a shorter edge.
                        // Reject this new point.
                        self.insertpoint_abort(splitseg.as_deref_mut(), ivf);
                        ivf.iloc = MINEDGELENGTH;
                        return 0;
                    }
                }
                if ivf.check_gr_ratio != 0 {
                    if ivf.smlen < ivf.gr_len {
                        // Reject this new point.
                        self.insertpoint_abort(splitseg.as_deref_mut(), ivf);
                        ivf.iloc = MINEDGELENGTH;
                        return 0;
                    }
                }
            }
        }

        if ivf.cdtflag != 0 {
            // Unmark tets.
            for i in 0..self.tl[CAVEOLDTETLIST].len() {
                let cavetet = self.tl[CAVEOLDTETLIST][i];
                self.unmarktest(cavetet);
            }
            for i in 0..self.tl[CAVEBDRYLIST].len() {
                let cavetet = self.tl[CAVEBDRYLIST][i];
                self.unmarktest(cavetet);
            }
            // Clean up arrays which are not needed.
            self.tl[CAVETETLIST].clear();
            if self.checksubsegflag != 0 {
                self.fl[CAVETETSEGLIST].clear();
            }
            if self.checksubfaceflag != 0 {
                self.fl[CAVETETSHLIST].clear();
            }
            ivf.iloc = INSTAR;
            return 1;
        }

        // Before re-mesh C(p). Process the segments and subfaces which are on the
        //   boundary of C(p). Make sure that each such segment or subface is
        //   connecting to a tet outside C(p). So we can re-connect them to the
        //   new tets inside the C(p) later.

        if self.checksubsegflag != 0 {
            i = 0;
            while i < self.fl[CAVETETSEGLIST].len() as i64 {
                let paryseg = self.fl[CAVETETSEGLIST][i as usize];
                // Operate on it if it is not the splitting segment, i.e., in sC(p).
                if !self.smarktested(paryseg) {
                    // Check if the segment is inside the cavity.
                    //   'j' counts the num of adjacent tets of this seg.
                    //   'k' counts the num of adjacent tets which are 'sinfected'.
                    j = 0;
                    k = 0;
                    neightet = self.sstpivot1(paryseg);
                    spintet = neightet;
                    loop {
                        j += 1;
                        if !self.infected(spintet) {
                            neineitet = spintet; // An outer tet. Remember it.
                        } else {
                            k += 1; // An in tet.
                        }
                        self.fnextself(&mut spintet);
                        if spintet.tet == neightet.tet {
                            break;
                        }
                    }
                    if k == 0 {
                        // The segment is not connect to C(p) anymore. Remove it by
                        //   Replacing it by the last entry of this list.
                        s = self.fl[CAVETETSEGLIST].len() as i64 - 1;
                        checkseg = self.fl[CAVETETSEGLIST][s as usize];
                        self.fl[CAVETETSEGLIST][i as usize] = checkseg;
                        self.fl[CAVETETSEGLIST].pop();
                        i -= 1;
                    } else if k < j {
                        // The segment is on the boundary of C(p).
                        self.sstbond1(paryseg, neineitet);
                    } else {
                        // k == j
                        // The segment is inside C(p).
                        if ivf.splitbdflag == 0 {
                            checkseg = paryseg;
                            self.sinfect(checkseg); // Flag it as an interior segment.
                            self.fl[CAVEENCSEGLIST].push(checkseg);
                        } else {
                            // Not possible.
                            terminatetetgen(2);
                        }
                    }
                } else {
                    // Flag it as an interior segment. Do not queue it, since it will
                    //   be deleted after the segment splitting.
                    self.sinfect(paryseg);
                }
                i += 1;
            } // i
        } // if (checksubsegflag)

        if self.checksubfaceflag != 0 {
            i = 0;
            while i < self.fl[CAVETETSHLIST].len() as i64 {
                let mut parysh = self.fl[CAVETETSHLIST][i as usize];
                // Operate on it if it is not inside the sub-cavity sC(p).
                if !self.smarktested(parysh) {
                    // Check if this subface is inside the cavity.
                    k = 0;
                    for _j in 0..2 {
                        neightet = self.stpivot(parysh);
                        if !self.infected(neightet) {
                            checksh = parysh; // Remember this side.
                        } else {
                            k += 1;
                        }
                        sesymself(&mut parysh);
                    }
                    self.fl[CAVETETSHLIST][i as usize] = parysh;
                    if k == 0 {
                        // The subface is not connected to C(p). Remove it.
                        s = self.fl[CAVETETSHLIST].len() as i64 - 1;
                        checksh = self.fl[CAVETETSHLIST][s as usize];
                        self.fl[CAVETETSHLIST][i as usize] = checksh;
                        self.fl[CAVETETSHLIST].pop();
                        i -= 1;
                    } else if k == 1 {
                        // This side is the outer boundary of C(p).
                        self.fl[CAVETETSHLIST][i as usize] = checksh;
                    } else {
                        // k == 2
                        if ivf.splitbdflag == 0 {
                            checksh = parysh;
                            self.sinfect(checksh); // Flag it.
                            self.fl[CAVEENCSHLIST].push(checksh);
                        } else {
                            // Not possible.
                            terminatetetgen(2);
                        }
                    }
                } else {
                    // Flag it as an interior subface. Do not queue it. It will be
                    //   deleted after the facet point insertion.
                    self.sinfect(parysh);
                }
                i += 1;
            } // i
        } // if (checksubfaceflag)

        // Create new tetrahedra to fill the cavity.

        for i in 0..self.tl[CAVEBDRYLIST].len() {
            neightet = self.tl[CAVEBDRYLIST][i];
            self.unmarktest(neightet); // Unmark it.
            // Get the oldtet (inside the cavity).
            oldtet = self.fsym(neightet);
            if self.apex(neightet) != DUMMYPOINT {
                // Create a new tet in the cavity.
                newtet = self.maketetrahedron();
                let (d, o, a) = (self.dest(neightet), self.org(neightet), self.apex(neightet));
                self.setorg(newtet, d);
                self.setdest(newtet, o);
                self.setapex(newtet, a);
                self.setoppo(newtet, insertpt);
            } else {
                // Create a new hull tet.
                self.hullsize += 1;
                newtet = self.maketetrahedron();
                let (o, d) = (self.org(neightet), self.dest(neightet));
                self.setorg(newtet, o);
                self.setdest(newtet, d);
                self.setapex(newtet, insertpt);
                self.setoppo(newtet, DUMMYPOINT); // It must opposite to face 3.
                // Adjust back to the cavity bounday face.
                esymself(&mut newtet);
            }
            // The new tet inherits attribtes from the old tet.
            for j in 0..self.numelemattrib {
                let attrib = self.elemattribute(oldtet.tet, j);
                self.setelemattribute(newtet.tet, j, attrib);
            }
            if self.b.varvolume != 0 {
                volume = self.volumebound(oldtet.tet);
                self.setvolumebound(newtet.tet, volume);
            }
            // Connect newtet <==> neightet, this also disconnect the old bond.
            self.bond(newtet, neightet);
            // oldtet still connects to neightet.
            self.tl[CAVEBDRYLIST][i] = oldtet; // *cavetet = newtet;
        } // i

        // Set a handle for speeding point location.
        self.recenttet = newtet;
        self.setpoint2tet(insertpt, encode2(newtet.tet, 0));

        // Re-use this list to save new interior cavity faces.
        self.tl[CAVETETLIST].clear();

        // Connect adjacent new tetrahedra together.
        for i in 0..self.tl[CAVEBDRYLIST].len() {
            // cavtet is an oldtet, get the newtet at this face.
            oldtet = self.tl[CAVEBDRYLIST][i];
            neightet = self.fsym(oldtet);
            newtet = self.fsym(neightet);
            // Comment: oldtet and newtet must be at the same directed edge.
            // Connect the three other faces of this newtet.
            for _j in 0..3 {
                neightet = esym(newtet); // Go to the face.
                if self.t(neightet.tet).nb[neightet.ver & 3] == NULL {
                    // Find the adjacent face of this newtet.
                    spintet = oldtet;
                    loop {
                        self.fnextself(&mut spintet);
                        if !self.infected(spintet) {
                            break;
                        }
                    }
                    newneitet = self.fsym(spintet);
                    esymself(&mut newneitet);
                    self.bond(neightet, newneitet);
                    if ivf.lawson > 1 {
                        self.tl[CAVETETLIST].push(neightet);
                    }
                }
                let o = self.org(newtet);
                self.setpoint2tet(o, encode2(newtet.tet, 0));
                enextself(&mut newtet);
                enextself(&mut oldtet);
            }
            self.tl[CAVEBDRYLIST][i] = newtet; // Save the new tet.
        } // i

        if self.checksubfaceflag != 0 {
            // Connect subfaces on the boundary of the cavity to the new tets.
            for i in 0..self.fl[CAVETETSHLIST].len() {
                let mut parysh = self.fl[CAVETETSHLIST][i];
                // Connect it if it is not a missing subface.
                if !self.sinfected(parysh) {
                    neightet = self.stpivot(parysh);
                    spintet = self.fsym(neightet);
                    sesymself(&mut parysh);
                    self.fl[CAVETETSHLIST][i] = parysh;
                    self.tsbond(spintet, parysh);
                }
            }
        }

        if self.checksubsegflag != 0 {
            // Connect segments on the boundary of the cavity to the new tets.
            for i in 0..self.fl[CAVETETSEGLIST].len() {
                let paryseg = self.fl[CAVETETSEGLIST][i];
                // Connect it if it is not a missing segment.
                if !self.sinfected(paryseg) {
                    neightet = self.sstpivot1(paryseg);
                    spintet = neightet;
                    loop {
                        self.tssbond1(spintet, paryseg);
                        self.fnextself(&mut spintet);
                        if spintet.tet == neightet.tet {
                            break;
                        }
                    }
                }
            }
        }

        if nonnull(&splitsh) || nonnull(&splitseg) {
            // Split a subface or a segment.
            // (C++ passes `splitsh` as is; a NULL `splitsh` here would crash there.)
            let mut nullsh = Face::default();
            let sh: &mut Face = match splitsh.as_deref_mut() {
                Some(s) => s,
                None => &mut nullsh,
            };
            self.sinsertvertex(insertpt, sh, splitseg.as_deref_mut(), ivf.sloc, ivf.sbowywat, 0);
        }

        if self.checksubfaceflag != 0 {
            if ivf.splitbdflag != 0 {
                // Recover new subfaces in C(p).
                for i in 0..self.fl[CAVESHBDLIST].len() {
                    // Get an old subface at edge [a, b].
                    let parysh = self.fl[CAVESHBDLIST][i];
                    checksh = self.spivot(parysh); // The new subface [a, b, p].
                    // Do not recover a deleted new face (degenerated).
                    if self.s(checksh.sh).v[0] != NULL {
                        // Note that the old subface still connects to adjacent old tets
                        //   of C(p), which still connect to the tets outside C(p).
                        neightet = self.stpivot(parysh);
                        // Find the adjacent tet containing the edge [a,b] outside C(p).
                        spintet = neightet;
                        loop {
                            self.fnextself(&mut spintet);
                            if !self.infected(spintet) {
                                break;
                            }
                            if spintet.tet == neightet.tet {
                                terminatetetgen(2);
                            }
                        }
                        // The adjacent tet connects to a new tet in C(p).
                        neightet = self.fsym(spintet);
                        // Find the tet containing the face [a, b, p].
                        spintet = neightet;
                        loop {
                            self.fnextself(&mut spintet);
                            if self.apex(spintet) == insertpt {
                                break;
                            }
                        }
                        // Adjust the edge direction in spintet and checksh.
                        if self.sorg(checksh) != self.org(spintet) {
                            sesymself(&mut checksh);
                        }
                        // Connect the subface to two adjacent tets.
                        self.tsbond(spintet, checksh);
                        self.fsymself(&mut spintet);
                        sesymself(&mut checksh);
                        self.tsbond(spintet, checksh);
                    } // if (checksh.sh[3] != NULL)
                }
            } else {
                // The Boundary recovery phase.
                // Put all new subfaces into stack for recovery.
                for i in 0..self.fl[CAVESHBDLIST].len() {
                    // Get an old subface at edge [a, b].
                    let parysh = self.fl[CAVESHBDLIST][i];
                    checksh = self.spivot(parysh); // The new subface [a, b, p].
                    // Do not recover a deleted new face (degenerated).
                    if self.s(checksh.sh).v[0] != NULL {
                        self.fl[SUBFACSTACK].push(checksh);
                    }
                }
                // Put all interior subfaces into stack for recovery.
                for i in 0..self.fl[CAVEENCSHLIST].len() {
                    let parysh = self.fl[CAVEENCSHLIST][i];
                    // Some subfaces inside C(p) might be split in sinsertvertex().
                    //   Only queue those faces which are not split.
                    if !self.smarktested(parysh) {
                        checksh = parysh;
                        self.suninfect(checksh);
                        self.stdissolve(checksh); // Detach connections to old tets.
                        self.fl[SUBFACSTACK].push(checksh);
                    }
                }
            }
        } // if (checksubfaceflag)

        if self.checksubsegflag != 0 {
            if ivf.splitbdflag != 0 {
                if splitseg.is_some() {
                    // Recover the two new subsegments in C(p).
                    for i in 0..self.fl[CAVESEGSHLIST].len() {
                        let paryseg = self.fl[CAVESEGSHLIST][i];
                        // Insert this subsegment into C(p).
                        checkseg = paryseg;
                        // Get the adjacent new subface.
                        checkseg.shver = 0;
                        checksh = self.spivot(checkseg);
                        if checksh.sh != NULL {
                            // Get the adjacent new tetrahedron.
                            neightet = self.stpivot(checksh);
                        } else {
                            // It's a dangling segment.
                            neightet = self.point2tetorg(self.sorg(checkseg));
                            let d = self.sdest(checkseg);
                            self.finddirection(&mut neightet, d);
                        }
                        if self.isdeadtet(neightet) {
                            terminatetetgen(2);
                        }
                        self.sstbond1(checkseg, neightet);
                        spintet = neightet;
                        loop {
                            self.tssbond1(spintet, checkseg);
                            self.fnextself(&mut spintet);
                            if spintet.tet == neightet.tet {
                                break;
                            }
                        }
                    }
                } // if (splitseg != NULL)
            } else {
                // The Boundary Recovery Phase.
                // Queue missing segments in C(p) for recovery.
                if splitseg.is_some() {
                    // Queue two new subsegments in C(p) for recovery.
                    for i in 0..self.fl[CAVESEGSHLIST].len() {
                        checkseg = self.fl[CAVESEGSHLIST][i];
                        //sstdissolve1(checkseg); // It has not been connected yet.
                        self.fl[SUBSEGSTACK].push(checkseg);
                    }
                } // if (splitseg != NULL)
                for i in 0..self.fl[CAVEENCSEGLIST].len() {
                    let paryseg = self.fl[CAVEENCSEGLIST][i];
                    if !self.smarktested(paryseg) {
                        // It may be split.
                        checkseg = paryseg;
                        self.suninfect(checkseg);
                        self.sstdissolve1(checkseg); // Detach connections to old tets.
                        self.insert_randompush_subseg(checkseg);
                    }
                }
            }
        } // if (checksubsegflag)

        if self.b.weighted != 0 || ivf.validflag != 0 {
            // Some vertices may be completed inside the cavity. They must be
            //   detected and added to recovering list.
            for i in 0..self.pl[CAVETETVERTLIST].len() {
                let pts = self.pl[CAVETETVERTLIST][i];
                *searchtet = decode(self.point2tet(pts));
                if self.infected(*searchtet) {
                    if self.b.weighted != 0 {
                        if self.b.verbose > 4 {
                            eprintln!("    Point #{} is non-regular after the insertion of #{}.", self.pointmark(pts), self.pointmark(insertpt));
                        }
                        self.setpointtype(pts, NREGULARVERTEX);
                        self.nonregularcount += 1;
                    } else {
                        if self.b.verbose > 4 {
                            eprintln!("        Deleting an interior vertex {}.", self.pointmark(pts));
                        }
                        // The cavity is updated such that no constrained segments and
                        //   subfaces are in its interior. Interior vertices must be
                        //   inside volume or on a boundary facet.
                        // The point has been removed.
                        let steinerpt = pts;
                        let vt = self.pointtype(steinerpt);
                        if vt != UNUSEDVERTEX {
                            self.setpointtype(steinerpt, UNUSEDVERTEX);
                            self.unuverts += 1;
                        }
                        if vt != VOLVERTEX {
                            // Update the correspinding counters.
                            if vt == FREESEGVERTEX {
                                self.st_segref_count -= 1;
                            } else if vt == FREEFACETVERTEX {
                                self.st_facref_count -= 1;
                            } else if vt == FREEVOLVERTEX {
                                self.st_volref_count -= 1;
                            }
                            if self.steinerleft > 0 {
                                self.steinerleft += 1;
                            }
                        }
                    }
                }
            }
        }

        if (ivf.chkencflag & 1) != 0 {
            // Queue all segment outside C(p).
            for i in 0..self.fl[CAVETETSEGLIST].len() {
                let paryseg = self.fl[CAVETETSEGLIST][i];
                // Skip if it is the split segment.
                if !self.sinfected(paryseg) {
                    self.enqueuesubface(BADSUBSEGS, &paryseg);
                }
            }
            if splitseg.is_some() {
                // Queue the two new subsegments inside C(p).
                for i in 0..self.fl[CAVESEGSHLIST].len() {
                    let paryseg = self.fl[CAVESEGSHLIST][i];
                    self.enqueuesubface(BADSUBSEGS, &paryseg);
                }
            }
        } // if (chkencflag & 1)

        if (ivf.chkencflag & 2) != 0 {
            // Queue all subfaces outside C(p).
            for i in 0..self.fl[CAVETETSHLIST].len() {
                let parysh = self.fl[CAVETETSHLIST][i];
                // Skip if it is a split subface.
                if !self.sinfected(parysh) {
                    self.enqueuesubface(BADSUBFACS, &parysh);
                }
            }
            // Queue all new subfaces inside C(p).
            for i in 0..self.fl[CAVESHBDLIST].len() {
                // Get an old subface at edge [a, b].
                let parysh = self.fl[CAVESHBDLIST][i];
                checksh = self.spivot(parysh); // checksh is a new subface [a, b, p].
                // Do not recover a deleted new face (degenerated).
                if self.s(checksh.sh).v[0] != NULL {
                    self.enqueuesubface(BADSUBFACS, &checksh);
                }
            }
        } // if (chkencflag & 2)

        if (ivf.chkencflag & 4) != 0 {
            // Queue all new tetrahedra in C(p).
            for i in 0..self.tl[CAVEBDRYLIST].len() {
                let cavetet = self.tl[CAVEBDRYLIST][i];
                self.enqueuetetrahedron(&cavetet);
            }
        }

        // C(p) is re-meshed successfully.

        // Delete the old tets in C(p).
        // (C++ re-points the local pointer `searchtet` into the list; the caller's handle is
        //  not changed.)
        for i in 0..self.tl[CAVEOLDTETLIST].len() {
            let st = self.tl[CAVEOLDTETLIST][i];
            if self.ishulltet(st) {
                self.hullsize -= 1;
            }
            self.tetrahedrondealloc(st.tet);
        }

        if nonnull(&splitsh) || nonnull(&splitseg) {
            // Delete the old subfaces in sC(p).
            for i in 0..self.fl[CAVESHLIST].len() {
                let parysh = self.fl[CAVESHLIST][i];
                if self.checksubfaceflag != 0 {
                    //if (bowywat == 2) {
                    // It is possible that this subface still connects to adjacent
                    //   tets which are not in C(p). If so, clear connections in the
                    //   adjacent tets at this subface.
                    neightet = self.stpivot(parysh);
                    if neightet.tet != NULL {
                        if self.t(neightet.tet).v[0] != NULL {
                            // Found an adjacent tet. It must be not in C(p).
                            self.tsdissolve(neightet);
                            self.fsymself(&mut neightet);
                            self.tsdissolve(neightet);
                        }
                    }
                }
                self.shellfacedealloc(SUBFACES, parysh.sh);
            }
            if nonnull(&splitseg) {
                // Delete the old segment in sC(p).
                let sg = splitseg.as_deref().unwrap().sh;
                self.shellfacedealloc(SUBSEGS, sg);
            }
        }

        if ivf.lawson != 0 {
            for i in 0..self.tl[CAVEBDRYLIST].len() {
                let st = self.tl[CAVEBDRYLIST][i];
                self.flippush(&st);
            }
            if ivf.lawson > 1 {
                for i in 0..self.tl[CAVETETLIST].len() {
                    let st = self.tl[CAVETETLIST][i];
                    self.flippush(&st);
                }
            }
        }

        // Clean the working lists.

        self.tl[CAVEOLDTETLIST].clear();
        self.tl[CAVEBDRYLIST].clear();
        self.tl[CAVETETLIST].clear();
        self.pl[CAVETETVERTLIST].clear();

        if self.checksubsegflag != 0 {
            self.fl[CAVETETSEGLIST].clear();
            self.fl[CAVEENCSEGLIST].clear();
        }

        if self.checksubfaceflag != 0 {
            self.fl[CAVETETSHLIST].clear();
            self.fl[CAVEENCSHLIST].clear();
        }

        if nonnull(&splitsh) || nonnull(&splitseg) {
            self.fl[CAVESHLIST].clear();
            self.fl[CAVESHBDLIST].clear();
            self.fl[CAVESEGSHLIST].clear();
        }

        1 // Point is inserted.
    }

    /// Insert `checkseg` at a random position of `subsegstack` (the old entry at that position
    /// moves to the end), as TetGen does in insertpoint().
    fn insert_randompush_subseg(&mut self, checkseg: Face) {
        let n = self.fl[SUBSEGSTACK].len();
        let s = self.randomnation((n + 1) as u32) as usize;
        self.fl[SUBSEGSTACK].push(Face::default());
        let v = self.fl[SUBSEGSTACK][s];
        self.fl[SUBSEGSTACK][n] = v;
        self.fl[SUBSEGSTACK][s] = checkseg;
    }

    /// tetgen.cxx:10836 (1.6.1)
    ///
    /// Abort the insertion of a new vertex. The cavity is restored. All working lists are
    /// cleared.
    pub fn insertpoint_abort(&mut self, splitseg: Option<&mut Face>, ivf: &mut InsertVertexFlags) {
        for i in 0..self.tl[CAVEOLDTETLIST].len() {
            let cavetet = self.tl[CAVEOLDTETLIST][i];
            self.uninfect(cavetet);
            self.unmarktest(cavetet);
        }
        for i in 0..self.tl[CAVEBDRYLIST].len() {
            let cavetet = self.tl[CAVEBDRYLIST][i];
            self.unmarktest(cavetet);
        }
        self.tl[CAVETETLIST].clear();
        self.tl[CAVEBDRYLIST].clear();
        self.tl[CAVEOLDTETLIST].clear();
        self.pl[CAVETETVERTLIST].clear();

        self.fl[CAVETETSEGLIST].clear();
        self.fl[CAVETETSHLIST].clear();
        if ivf.splitbdflag != 0 {
            if let Some(seg) = splitseg.as_deref() {
                if seg.sh != NULL {
                    self.sunmarktest(*seg);
                }
            }
            for i in 0..self.fl[CAVESHLIST].len() {
                let parysh = self.fl[CAVESHLIST][i];
                self.sunmarktest(parysh);
            }
            self.fl[CAVESHLIST].clear();
            self.fl[CAVESEGSHLIST].clear();
        }
    }
}
