//! Elementary flips and the generalized edge flip (tetgen.cxx, `flip_cxx`).
//!
//! Port of TetGen 1.6.1 by Hang Si (WIAS Berlin). AGPL-3.0-or-later.

use crate::mesh::*;
use crate::refine::{BADSUBFACS, BADSUBSEGS};

impl TetgenMesh {
    /// tetgen.cxx:7294 (1.6.1). `fliptets` has (at least) 3 entries.
    ///
    /// Perform a 2-to-3 flip (face-to-edge flip). `fliptets[0]`, `[1]` are `[a,b,c,d]` and
    /// `[b,a,c,e]`. The three new tets `[e,d,a,b]`, `[e,d,b,c]`, `[e,d,c,a]` are returned in
    /// `fliptets[0..3]`. Face `[a,b,c]` is removed, edge `[d,e]` is created.
    ///
    /// If `hullflag > 0`, one of the five vertices may be `dummypoint`: (1) d is dummypoint (if e
    /// is, the configuration is turned upside down); (2) c is dummypoint (if a or b is, the three
    /// tets are rotated until it is in c's position).
    ///
    /// If `fc.enqflag` is set, faces are queued for flipping (1: only link faces of d).
    pub fn flip23(&mut self, fliptets: &mut [TriFace], hullflag: i32, fc: &mut FlipConstraints) {
        let mut topcastets = [TriFace::default(); 3];
        let mut botcastets = [TriFace::default(); 3];
        let mut newface;
        let mut casface;
        let mut dummyflag = 0; // range = {-1, 0, 1, 2}.

        if hullflag > 0 {
            // Check if e is dummypoint.
            if self.oppo(fliptets[1]) == DUMMYPOINT {
                // Swap the two old tets.
                newface = fliptets[0];
                fliptets[0] = fliptets[1];
                fliptets[1] = newface;
                dummyflag = -1; // d is dummypoint.
            } else {
                // Check if either a or b is dummypoint.
                if self.org(fliptets[0]) == DUMMYPOINT {
                    dummyflag = 1; // a is dummypoint.
                    enextself(&mut fliptets[0]);
                    eprevself(&mut fliptets[1]);
                } else if self.dest(fliptets[0]) == DUMMYPOINT {
                    dummyflag = 2; // b is dummypoint.
                    eprevself(&mut fliptets[0]);
                    enextself(&mut fliptets[1]);
                } else {
                    dummyflag = 0; // either c or d may be dummypoint.
                }
            }
        }

        let pa = self.org(fliptets[0]);
        let pb = self.dest(fliptets[0]);
        let pc = self.apex(fliptets[0]);
        let pd = self.oppo(fliptets[0]);
        let pe = self.oppo(fliptets[1]);

        self.flip23count += 1;

        // Get the outer boundary faces.
        for i in 0..3 {
            topcastets[i] = self.fnext(fliptets[0]);
            enextself(&mut fliptets[0]);
        }
        for i in 0..3 {
            botcastets[i] = self.fnext(fliptets[1]);
            eprevself(&mut fliptets[1]);
        }

        // Re-use fliptets[0] and fliptets[1].
        fliptets[0].ver = 11;
        fliptets[1].ver = 11;
        self.setelemmarker(fliptets[0].tet, 0); // Clear all flags.
        self.setelemmarker(fliptets[1].tet, 0);
        // NOTE: the element attributes and volume constraint remain unchanged.
        if self.checksubsegflag != 0 {
            // Dealloc the space to subsegments.
            self.tseg[fliptets[0].tet as usize] = [NULL; 6];
            self.tseg[fliptets[1].tet as usize] = [NULL; 6];
        }
        if self.checksubfaceflag != 0 {
            // Dealloc the space to subfaces.
            self.tm(fliptets[0].tet).sub = [NULL; 4];
            self.tm(fliptets[1].tet).sub = [NULL; 4];
        }
        // Create a new tet.
        fliptets[2] = self.maketetrahedron();
        // The new tet have the same attributes from the old tet.
        for i in 0..self.numelemattrib {
            let attrib = self.elemattribute(fliptets[0].tet, i);
            self.setelemattribute(fliptets[2].tet, i, attrib);
        }
        if self.b.varvolume != 0 {
            let volume = self.volumebound(fliptets[0].tet);
            self.setvolumebound(fliptets[2].tet, volume);
        }

        if hullflag > 0 {
            // Check if d is dummytet.
            if pd != DUMMYPOINT {
                self.setvertices(fliptets[0], pe, pd, pa, pb); // [e,d,a,b] *
                self.setvertices(fliptets[1], pe, pd, pb, pc); // [e,d,b,c] *
                // Check if c is dummypoint.
                if pc != DUMMYPOINT {
                    self.setvertices(fliptets[2], pe, pd, pc, pa); // [e,d,c,a] *
                } else {
                    self.setvertices(fliptets[2], pd, pe, pa, pc); // [d,e,a,c]
                    esymself(&mut fliptets[2]); // [e,d,c,a] *
                }
                // The hullsize does not change.
            } else {
                // d is dummypoint.
                self.setvertices(fliptets[0], pa, pb, pe, pd); // [a,b,e,d]
                self.setvertices(fliptets[1], pb, pc, pe, pd); // [b,c,e,d]
                self.setvertices(fliptets[2], pc, pa, pe, pd); // [c,a,e,d]
                // Adjust the faces to [e,d,a,b], [e,d,b,c], [e,d,c,a] *
                for i in 0..3 {
                    eprevesymself(&mut fliptets[i]);
                    enextself(&mut fliptets[i]);
                }
                // We deleted one hull tet, and created three hull tets.
                self.hullsize += 2;
            }
        } else {
            self.setvertices(fliptets[0], pe, pd, pa, pb); // [e,d,a,b] *
            self.setvertices(fliptets[1], pe, pd, pb, pc); // [e,d,b,c] *
            self.setvertices(fliptets[2], pe, pd, pc, pa); // [e,d,c,a] *
        }

        if fc.remove_ndelaunay_edge != 0 {
            // calc_tetprism_vol
            let mut volneg = [0.0 as Real; 2];
            let mut volpos = [0.0 as Real; 3];
            if pd != DUMMYPOINT {
                if pc != DUMMYPOINT {
                    volpos[0] = self.tetprismvol(&self.pt(pe), &self.pt(pd), &self.pt(pa), &self.pt(pb));
                    volpos[1] = self.tetprismvol(&self.pt(pe), &self.pt(pd), &self.pt(pb), &self.pt(pc));
                    volpos[2] = self.tetprismvol(&self.pt(pe), &self.pt(pd), &self.pt(pc), &self.pt(pa));
                    volneg[0] = self.tetprismvol(&self.pt(pa), &self.pt(pb), &self.pt(pc), &self.pt(pd));
                    volneg[1] = self.tetprismvol(&self.pt(pb), &self.pt(pa), &self.pt(pc), &self.pt(pe));
                } else {
                    // pc == dummypoint
                    volpos[0] = self.tetprismvol(&self.pt(pe), &self.pt(pd), &self.pt(pa), &self.pt(pb));
                    volpos[1] = 0.;
                    volpos[2] = 0.;
                    volneg[0] = 0.;
                    volneg[1] = 0.;
                }
            } else {
                // pd == dummypoint.
                volpos[0] = 0.;
                volpos[1] = 0.;
                volpos[2] = 0.;
                volneg[0] = 0.;
                volneg[1] = self.tetprismvol(&self.pt(pb), &self.pt(pa), &self.pt(pc), &self.pt(pe));
            }
            let vol_diff = volpos[0] + volpos[1] + volpos[2] - volneg[0] - volneg[1];
            fc.tetprism_vol_sum += vol_diff; // Update the total sum.
        }

        // Bond three new tets together.
        for i in 0..3 {
            newface = esym(fliptets[i]);
            self.bond(newface, fliptets[(i + 1) % 3]);
        }
        // Bond to top outer boundary faces (at [a,b,c,d]).
        for i in 0..3 {
            newface = eorgoppo(fliptets[i]); // At edges [b,a], [c,b], [a,c].
            self.bond(newface, topcastets[i]);
        }
        // Bond bottom outer boundary faces (at [b,a,c,e]).
        for i in 0..3 {
            newface = edestoppo(fliptets[i]); // At edges [a,b], [b,c], [c,a].
            self.bond(newface, botcastets[i]);
        }

        if self.checksubsegflag != 0 {
            // Bond subsegments if there are.
            // Each new tet has 5 edges to be checked (except the edge [e,d]).
            let mut checkseg;
            // The middle three: [a,b], [b,c], [c,a].
            for i in 0..3 {
                if self.issubseg(topcastets[i]) {
                    checkseg = self.tsspivot1(topcastets[i]);
                    newface = eorgoppo(fliptets[i]);
                    self.tssbond1(newface, checkseg);
                    self.sstbond1(checkseg, newface);
                    if fc.chkencflag & 1 != 0 {
                        self.enqueuesubface(BADSUBSEGS, &checkseg);
                    }
                }
            }
            // The top three: [d,a], [d,b], [d,c]. Two tets per edge.
            for i in 0..3 {
                casface = eprev(topcastets[i]);
                if self.issubseg(casface) {
                    checkseg = self.tsspivot1(casface);
                    newface = enext(fliptets[i]);
                    self.tssbond1(newface, checkseg);
                    self.sstbond1(checkseg, newface);
                    newface = esym(fliptets[(i + 2) % 3]);
                    eprevself(&mut newface);
                    self.tssbond1(newface, checkseg);
                    self.sstbond1(checkseg, newface);
                    if fc.chkencflag & 1 != 0 {
                        self.enqueuesubface(BADSUBSEGS, &checkseg);
                    }
                }
            }
            // The bot three: [a,e], [b,e], [c,e]. Two tets per edge.
            for i in 0..3 {
                casface = enext(botcastets[i]);
                if self.issubseg(casface) {
                    checkseg = self.tsspivot1(casface);
                    newface = eprev(fliptets[i]);
                    self.tssbond1(newface, checkseg);
                    self.sstbond1(checkseg, newface);
                    newface = esym(fliptets[(i + 2) % 3]);
                    enextself(&mut newface);
                    self.tssbond1(newface, checkseg);
                    self.sstbond1(checkseg, newface);
                    if fc.chkencflag & 1 != 0 {
                        self.enqueuesubface(BADSUBSEGS, &checkseg);
                    }
                }
            }
        } // if (checksubsegflag)

        if self.checksubfaceflag != 0 {
            // Bond 6 subfaces if there are.
            let mut checksh;
            for i in 0..3 {
                if self.issubface(topcastets[i]) {
                    checksh = self.tspivot(topcastets[i]);
                    newface = eorgoppo(fliptets[i]);
                    sesymself(&mut checksh);
                    self.tsbond(newface, checksh);
                    if fc.chkencflag & 2 != 0 {
                        self.enqueuesubface(BADSUBFACS, &checksh);
                    }
                }
            }
            for i in 0..3 {
                if self.issubface(botcastets[i]) {
                    checksh = self.tspivot(botcastets[i]);
                    newface = edestoppo(fliptets[i]);
                    sesymself(&mut checksh);
                    self.tsbond(newface, checksh);
                    if fc.chkencflag & 2 != 0 {
                        self.enqueuesubface(BADSUBFACS, &checksh);
                    }
                }
            }
        } // if (checksubfaceflag)

        if fc.chkencflag & 4 != 0 {
            // Put three new tets into check list.
            for i in 0..3 {
                self.enqueuetetrahedron(&fliptets[i]);
            }
        }

        // Update the point-to-tet map.
        self.setpoint2tet(pa, encode2(fliptets[0].tet, 0));
        self.setpoint2tet(pb, encode2(fliptets[0].tet, 0));
        self.setpoint2tet(pc, encode2(fliptets[1].tet, 0));
        self.setpoint2tet(pd, encode2(fliptets[0].tet, 0));
        self.setpoint2tet(pe, encode2(fliptets[0].tet, 0));

        if hullflag > 0 {
            if dummyflag != 0 {
                // Restore the original position of the points (for flipnm()).
                if dummyflag == -1 {
                    // Reverse the edge.
                    for i in 0..3 {
                        esymself(&mut fliptets[i]);
                    }
                    // Swap the last two new tets.
                    newface = fliptets[1];
                    fliptets[1] = fliptets[2];
                    fliptets[2] = newface;
                } else {
                    // either a or b were swapped.
                    if dummyflag == 1 {
                        // a is dummypoint.
                        newface = fliptets[0];
                        fliptets[0] = fliptets[2];
                        fliptets[2] = fliptets[1];
                        fliptets[1] = newface;
                    } else {
                        // dummyflag == 2
                        // b is dummypoint.
                        newface = fliptets[0];
                        fliptets[0] = fliptets[1];
                        fliptets[1] = fliptets[2];
                        fliptets[2] = newface;
                    }
                }
            }
        }

        if fc.enqflag > 0 {
            // Queue faces which may be locally non-Delaunay.
            for i in 0..3 {
                newface = eprevesym(fliptets[i]);
                self.flippush(&newface);
            }
            if fc.enqflag > 1 {
                for i in 0..3 {
                    newface = enextesym(fliptets[i]);
                    self.flippush(&newface);
                }
            }
        }

        self.recenttet = fliptets[0];
    }

    /// tetgen.cxx:7633 (1.6.1). `fliptets` has (at least) 3 entries.
    ///
    /// Perform a 3-to-2 flip (edge-to-face flip). `fliptets` are `[e,d,a,b]`, `[e,d,b,c]`,
    /// `[e,d,c,a]`. The two new tets `[a,b,c,d]` and `[b,a,c,e]` are returned in `fliptets[0..2]`.
    /// Edge `[e,d]` is replaced by face `[a,b,c]`.
    ///
    /// If `hullflag > 0`, one vertex may be `dummypoint`: (1) d is dummypoint (if e is, turn it
    /// over); (2) c is dummypoint (if a or b is, rotate the three tets).
    ///
    /// If `checksubfaceflag` is on and there are two interior subfaces `[e,d,p]`, `[e,d,q]` at `[e,d]`,
    /// a 2-to-2 flip is done on them and the new subfaces `[p,q,e]`, `[p,q,d]` are inserted back.
    pub fn flip32(&mut self, fliptets: &mut [TriFace], hullflag: i32, fc: &mut FlipConstraints) {
        let mut topcastets = [TriFace::default(); 3];
        let mut botcastets = [TriFace::default(); 3];
        let mut newface;
        let mut casface;
        let mut flipshs = [Face::default(); 3];
        let mut checkseg;
        let mut dummyflag = 0; // Rangle = {-1, 0, 1, 2}
        let mut spivot: i32 = -1;
        let mut scount = 0; // for flip22()

        if hullflag > 0 {
            // Check if e is 'dummypoint'.
            if self.org(fliptets[0]) == DUMMYPOINT {
                // Reverse the edge.
                for i in 0..3 {
                    esymself(&mut fliptets[i]);
                }
                // Swap the last two tets.
                newface = fliptets[1];
                fliptets[1] = fliptets[2];
                fliptets[2] = newface;
                dummyflag = -1; // e is dummypoint.
            } else {
                // Check if a or b is the 'dummypoint'.
                if self.apex(fliptets[0]) == DUMMYPOINT {
                    dummyflag = 1; // a is dummypoint.
                    newface = fliptets[0];
                    fliptets[0] = fliptets[1];
                    fliptets[1] = fliptets[2];
                    fliptets[2] = newface;
                } else if self.apex(fliptets[1]) == DUMMYPOINT {
                    dummyflag = 2; // b is dummypoint.
                    newface = fliptets[0];
                    fliptets[0] = fliptets[2];
                    fliptets[2] = fliptets[1];
                    fliptets[1] = newface;
                } else {
                    dummyflag = 0; // either c or d may be dummypoint.
                }
            }
        }

        let pa = self.apex(fliptets[0]);
        let pb = self.apex(fliptets[1]);
        let pc = self.apex(fliptets[2]);
        let pd = self.dest(fliptets[0]);
        let pe = self.org(fliptets[0]);

        self.flip32count += 1;

        // Get the outer boundary faces.
        for i in 0..3 {
            casface = eorgoppo(fliptets[i]);
            topcastets[i] = self.fsym(casface);
        }
        for i in 0..3 {
            casface = edestoppo(fliptets[i]);
            botcastets[i] = self.fsym(casface);
        }

        if self.checksubfaceflag != 0 {
            // Check if there are interior subfaces at the edge [e,d].
            for i in 0..3 {
                flipshs[i] = self.tspivot(fliptets[i]);
                if flipshs[i].sh != NULL {
                    // Found an interior subface.
                    self.stdissolve(flipshs[i]); // Disconnect the sub-tet bond.
                    scount += 1;
                } else {
                    spivot = i as i32;
                }
            }
        }

        // Re-use fliptets[0] and fliptets[1].
        fliptets[0].ver = 11;
        fliptets[1].ver = 11;
        self.setelemmarker(fliptets[0].tet, 0); // Clear all flags.
        self.setelemmarker(fliptets[1].tet, 0);
        if self.checksubsegflag != 0 {
            // Dealloc the space to subsegments.
            self.tseg[fliptets[0].tet as usize] = [NULL; 6];
            self.tseg[fliptets[1].tet as usize] = [NULL; 6];
        }
        if self.checksubfaceflag != 0 {
            // Dealloc the space to subfaces.
            self.tm(fliptets[0].tet).sub = [NULL; 4];
            self.tm(fliptets[1].tet).sub = [NULL; 4];
        }
        if self.checksubfaceflag != 0 {
            if scount > 0 {
                // There are two subfaces involved in this flip. The three tets are separated into
                //   two different regions, one may be exterior. The first region has two tets,
                //   and the second region has only one. The two created tets must be in the same
                //   region as the first region; the element attributes and volume constraint
                //   must be set correctly. The tet fliptets[spivot] is in the first region.
                for j in 0..2 {
                    for i in 0..self.numelemattrib {
                        let attrib = self.elemattribute(fliptets[spivot as usize].tet, i);
                        self.setelemattribute(fliptets[j].tet, i, attrib);
                    }
                    if self.b.varvolume != 0 {
                        let volume = self.volumebound(fliptets[spivot as usize].tet);
                        self.setvolumebound(fliptets[j].tet, volume);
                    }
                }
            }
        }
        // Delete an old tet.
        self.tetrahedrondealloc(fliptets[2].tet);

        if hullflag > 0 {
            // Check if c is dummypointc.
            if pc != DUMMYPOINT {
                // Check if d is dummypoint.
                if pd != DUMMYPOINT {
                    // No hull tet is involved.
                } else {
                    // We deleted three hull tets, and created one hull tet.
                    self.hullsize -= 2;
                }
                self.setvertices(fliptets[0], pa, pb, pc, pd);
                self.setvertices(fliptets[1], pb, pa, pc, pe);
            } else {
                // c is dummypoint. The two new tets are hull tets.
                self.setvertices(fliptets[0], pb, pa, pd, pc);
                self.setvertices(fliptets[1], pa, pb, pe, pc);
                // Adjust badc -> abcd.
                esymself(&mut fliptets[0]);
                // Adjust abec -> bace.
                esymself(&mut fliptets[1]);
                // The hullsize does not change.
            }
        } else {
            self.setvertices(fliptets[0], pa, pb, pc, pd);
            self.setvertices(fliptets[1], pb, pa, pc, pe);
        }

        if fc.remove_ndelaunay_edge != 0 {
            // calc_tetprism_vol
            let mut volneg = [0.0 as Real; 3];
            let mut volpos = [0.0 as Real; 2];
            if pc != DUMMYPOINT {
                if pd != DUMMYPOINT {
                    volneg[0] = self.tetprismvol(&self.pt(pe), &self.pt(pd), &self.pt(pa), &self.pt(pb));
                    volneg[1] = self.tetprismvol(&self.pt(pe), &self.pt(pd), &self.pt(pb), &self.pt(pc));
                    volneg[2] = self.tetprismvol(&self.pt(pe), &self.pt(pd), &self.pt(pc), &self.pt(pa));
                    volpos[0] = self.tetprismvol(&self.pt(pa), &self.pt(pb), &self.pt(pc), &self.pt(pd));
                    volpos[1] = self.tetprismvol(&self.pt(pb), &self.pt(pa), &self.pt(pc), &self.pt(pe));
                } else {
                    // pd == dummypoint
                    volneg[0] = 0.;
                    volneg[1] = 0.;
                    volneg[2] = 0.;
                    volpos[0] = 0.;
                    volpos[1] = self.tetprismvol(&self.pt(pb), &self.pt(pa), &self.pt(pc), &self.pt(pe));
                }
            } else {
                // pc == dummypoint.
                volneg[0] = self.tetprismvol(&self.pt(pe), &self.pt(pd), &self.pt(pa), &self.pt(pb));
                volneg[1] = 0.;
                volneg[2] = 0.;
                volpos[0] = 0.;
                volpos[1] = 0.;
            }
            let vol_diff = volpos[0] + volpos[1] - volneg[0] - volneg[1] - volneg[2];
            fc.tetprism_vol_sum += vol_diff; // Update the total sum.
        }

        // Bond abcd <==> bace.
        self.bond(fliptets[0], fliptets[1]);
        // Bond new faces to top outer boundary faces (at abcd).
        for i in 0..3 {
            newface = esym(fliptets[0]);
            self.bond(newface, topcastets[i]);
            enextself(&mut fliptets[0]);
        }
        // Bond new faces to bottom outer boundary faces (at bace).
        for i in 0..3 {
            newface = esym(fliptets[1]);
            self.bond(newface, botcastets[i]);
            eprevself(&mut fliptets[1]);
        }

        if self.checksubsegflag != 0 {
            // Bond 9 segments to new (flipped) tets.
            for i in 0..3 {
                // edges a->b, b->c, c->a.
                if self.issubseg(topcastets[i]) {
                    checkseg = self.tsspivot1(topcastets[i]);
                    self.tssbond1(fliptets[0], checkseg);
                    self.sstbond1(checkseg, fliptets[0]);
                    self.tssbond1(fliptets[1], checkseg);
                    self.sstbond1(checkseg, fliptets[1]);
                    if fc.chkencflag & 1 != 0 {
                        self.enqueuesubface(BADSUBSEGS, &checkseg);
                    }
                }
                enextself(&mut fliptets[0]);
                eprevself(&mut fliptets[1]);
            }
            // The three top edges.
            for i in 0..3 {
                // edges b->d, c->d, a->d.
                newface = esym(fliptets[0]);
                eprevself(&mut newface);
                casface = enext(topcastets[i]);
                if self.issubseg(casface) {
                    checkseg = self.tsspivot1(casface);
                    self.tssbond1(newface, checkseg);
                    self.sstbond1(checkseg, newface);
                    if fc.chkencflag & 1 != 0 {
                        self.enqueuesubface(BADSUBSEGS, &checkseg);
                    }
                }
                enextself(&mut fliptets[0]);
            }
            // The three bot edges.
            for i in 0..3 {
                // edges b<-e, c<-e, a<-e.
                newface = esym(fliptets[1]);
                enextself(&mut newface);
                casface = eprev(botcastets[i]);
                if self.issubseg(casface) {
                    checkseg = self.tsspivot1(casface);
                    self.tssbond1(newface, checkseg);
                    self.sstbond1(checkseg, newface);
                    if fc.chkencflag & 1 != 0 {
                        self.enqueuesubface(BADSUBSEGS, &checkseg);
                    }
                }
                eprevself(&mut fliptets[1]);
            }
        } // if (checksubsegflag)

        if self.checksubfaceflag != 0 {
            let mut checksh;
            // Bond the top three casing subfaces.
            for i in 0..3 {
                // At edges [b,a], [c,b], [a,c]
                if self.issubface(topcastets[i]) {
                    checksh = self.tspivot(topcastets[i]);
                    newface = esym(fliptets[0]);
                    sesymself(&mut checksh);
                    self.tsbond(newface, checksh);
                    if fc.chkencflag & 2 != 0 {
                        self.enqueuesubface(BADSUBFACS, &checksh);
                    }
                }
                enextself(&mut fliptets[0]);
            }
            // Bond the bottom three casing subfaces.
            for i in 0..3 {
                // At edges [a,b], [b,c], [c,a]
                if self.issubface(botcastets[i]) {
                    checksh = self.tspivot(botcastets[i]);
                    newface = esym(fliptets[1]);
                    sesymself(&mut checksh);
                    self.tsbond(newface, checksh);
                    if fc.chkencflag & 2 != 0 {
                        self.enqueuesubface(BADSUBFACS, &checksh);
                    }
                }
                eprevself(&mut fliptets[1]);
            }

            if scount > 0 {
                let mut flipfaces = [Face::default(); 2];
                // Perform a 2-to-2 flip in subfaces.
                flipfaces[0] = flipshs[((spivot + 1) % 3) as usize];
                flipfaces[1] = flipshs[((spivot + 2) % 3) as usize];
                sesymself(&mut flipfaces[1]);
                self.flip22(&mut flipfaces, 0, fc.chkencflag);
                // Connect the flipped subfaces to flipped tets.
                // First go to the corresponding flipping edge.
                //   Re-use top- and botcastets[0].
                topcastets[0] = fliptets[0];
                botcastets[0] = fliptets[1];
                for _ in 0..((spivot + 1) % 3) {
                    enextself(&mut topcastets[0]);
                    eprevself(&mut botcastets[0]);
                }
                // Connect the top subface to the top tets.
                esymself(&mut topcastets[0]);
                sesymself(&mut flipfaces[0]);
                // Check if there already exists a subface.
                checksh = self.tspivot(topcastets[0]);
                if checksh.sh == NULL {
                    self.tsbond(topcastets[0], flipfaces[0]);
                    self.fsymself(&mut topcastets[0]);
                    sesymself(&mut flipfaces[0]);
                    self.tsbond(topcastets[0], flipfaces[0]);
                } else {
                    // An invalid 2-to-2 flip. Report a bug.
                    terminatetetgen(2);
                }
                // Connect the bot subface to the bottom tets.
                esymself(&mut botcastets[0]);
                sesymself(&mut flipfaces[1]);
                // Check if there already exists a subface.
                checksh = self.tspivot(botcastets[0]);
                if checksh.sh == NULL {
                    self.tsbond(botcastets[0], flipfaces[1]);
                    self.fsymself(&mut botcastets[0]);
                    sesymself(&mut flipfaces[1]);
                    self.tsbond(botcastets[0], flipfaces[1]);
                } else {
                    // An invalid 2-to-2 flip. Report a bug.
                    terminatetetgen(2);
                }
            } // if (scount > 0)
        } // if (checksubfaceflag)

        if fc.chkencflag & 4 != 0 {
            // Put two new tets into check list.
            for i in 0..2 {
                self.enqueuetetrahedron(&fliptets[i]);
            }
        }

        self.setpoint2tet(pa, encode2(fliptets[0].tet, 0));
        self.setpoint2tet(pb, encode2(fliptets[0].tet, 0));
        self.setpoint2tet(pc, encode2(fliptets[0].tet, 0));
        self.setpoint2tet(pd, encode2(fliptets[0].tet, 0));
        self.setpoint2tet(pe, encode2(fliptets[1].tet, 0));

        if hullflag > 0 {
            if dummyflag != 0 {
                // Restore the original position of the points (for flipnm()).
                if dummyflag == -1 {
                    // e were dummypoint. Swap the two new tets.
                    newface = fliptets[0];
                    fliptets[0] = fliptets[1];
                    fliptets[1] = newface;
                } else {
                    // a or b was dummypoint.
                    if dummyflag == 1 {
                        eprevself(&mut fliptets[0]);
                        enextself(&mut fliptets[1]);
                    } else {
                        // dummyflag == 2
                        enextself(&mut fliptets[0]);
                        eprevself(&mut fliptets[1]);
                    }
                }
            }
        }

        if fc.enqflag > 0 {
            // Queue faces which may be locally non-Delaunay.
            // pa = org(fliptets[0]); // 'a' may be a new vertex.
            newface = enextesym(fliptets[0]);
            self.flippush(&newface);
            newface = eprevesym(fliptets[1]);
            self.flippush(&newface);
            if fc.enqflag > 1 {
                //pb = dest(fliptets[0]);
                newface = eprevesym(fliptets[0]);
                self.flippush(&newface);
                newface = enextesym(fliptets[1]);
                self.flippush(&newface);
                //pc = apex(fliptets[0]);
                newface = esym(fliptets[0]);
                self.flippush(&newface);
                newface = esym(fliptets[1]);
                self.flippush(&newface);
            }
        }

        self.recenttet = fliptets[0];
    }

    /// tetgen.cxx:8035 (1.6.1). `fliptets` has (at least) 4 entries.
    ///
    /// Perform a 4-to-1 flip (remove a vertex p). `fliptets` are `[p,d,a,b]`, `[p,d,b,c]`,
    /// `[p,d,c,a]`, `[a,b,c,p]`. On return, `fliptets[0]` is the new tet `[a,b,c,d]`.
    ///
    /// If `hullflag > 0`, one of the five vertices may be `dummypoint` (p too: then four hull
    /// tets are replaced by one real tet). If `checksubfaceflag` is set and there are three
    /// interior subfaces at p, a 3-to-1 flip removes p from the surface triangulation.
    pub fn flip41(&mut self, fliptets: &mut [TriFace], hullflag: i32, fc: &mut FlipConstraints) {
        let mut topcastets = [TriFace::default(); 3];
        let botcastet;
        let mut newface;
        let mut neightet;
        let mut flipshs = [Face::default(); 4];
        let mut dummyflag = 0; // in {0, 1, 2, 3, 4}
        let mut spivot: i32 = -1;
        let mut scount = 0;

        let pa = self.org(fliptets[3]);
        let pb = self.dest(fliptets[3]);
        let pc = self.apex(fliptets[3]);
        let pd = self.dest(fliptets[0]);
        let pp = self.org(fliptets[0]); // The removing vertex.

        self.flip41count += 1;

        // Get the outer boundary faces.
        for i in 0..3 {
            topcastets[i] = enext(fliptets[i]);
            self.fnextself(&mut topcastets[i]); // [d,a,b,#], [d,b,c,#], [d,c,a,#]
            enextself(&mut topcastets[i]); // [a,b,d,#], [b,c,d,#], [c,a,d,#]
        }
        botcastet = self.fsym(fliptets[3]); // [b,a,c,#]

        if self.checksubfaceflag != 0 {
            // Check if there are three subfaces at 'p'.
            //   Re-use 'newface'.
            for i in 0..3 {
                newface = self.fnext(fliptets[3]); // [a,b,p,d],[b,c,p,d],[c,a,p,d].
                flipshs[i] = self.tspivot(newface);
                if flipshs[i].sh != NULL {
                    spivot = i as i32; // Remember this subface.
                    scount += 1;
                }
                enextself(&mut fliptets[3]);
            }
            if scount > 0 {
                // There are three subfaces connecting at p.
                if scount < 3 {
                    // The new subface is one of {[a,b,d], [b,c,d], [c,a,d]}.
                    // Go to the tet containing the three subfaces.
                    neightet = self.fsym(topcastets[spivot as usize]);
                    // Get the three subfaces connecting at p.
                    for i in 0..3 {
                        newface = esym(neightet);
                        flipshs[i] = self.tspivot(newface);
                        eprevself(&mut neightet);
                    }
                } else {
                    spivot = 3; // The new subface is [a,b,c].
                }
            }
        } // if (checksubfaceflag)

        // Re-use fliptets[0] for [a,b,c,d].
        fliptets[0].ver = 11;
        self.setelemmarker(fliptets[0].tet, 0); // Clean all flags.
        // NOTE: the element attributes and volume constraint remain unchanged.
        if self.checksubsegflag != 0 {
            // Dealloc the space to subsegments.
            self.tseg[fliptets[0].tet as usize] = [NULL; 6];
        }
        if self.checksubfaceflag != 0 {
            // Dealloc the space to subfaces.
            self.tm(fliptets[0].tet).sub = [NULL; 4];
        }
        // Delete the other three tets.
        for i in 1..4 {
            self.tetrahedrondealloc(fliptets[i].tet);
        }

        if pp != DUMMYPOINT {
            // Mark the point pp as unused.
            self.setpointtype(pp, UNUSEDVERTEX);
            self.unuverts += 1;
        }

        // Create the new tet [a,b,c,d].
        if hullflag > 0 {
            // One of the five vertices may be 'dummypoint'.
            if pa == DUMMYPOINT {
                // pa is dummypoint.
                self.setvertices(fliptets[0], pc, pb, pd, pa);
                esymself(&mut fliptets[0]); // [b,c,a,d]
                eprevself(&mut fliptets[0]); // [a,b,c,d]
                dummyflag = 1;
            } else if pb == DUMMYPOINT {
                self.setvertices(fliptets[0], pa, pc, pd, pb);
                esymself(&mut fliptets[0]); // [c,a,b,d]
                enextself(&mut fliptets[0]); // [a,b,c,d]
                dummyflag = 2;
            } else if pc == DUMMYPOINT {
                self.setvertices(fliptets[0], pb, pa, pd, pc);
                esymself(&mut fliptets[0]); // [a,b,c,d]
                dummyflag = 3;
            } else if pd == DUMMYPOINT {
                self.setvertices(fliptets[0], pa, pb, pc, pd);
                dummyflag = 4;
            } else {
                self.setvertices(fliptets[0], pa, pb, pc, pd);
                if pp == DUMMYPOINT {
                    dummyflag = -1;
                } else {
                    dummyflag = 0;
                }
            }
            if dummyflag > 0 {
                // We deleted 3 hull tets, and create 1 hull tet.
                self.hullsize -= 2;
            } else if dummyflag < 0 {
                // We deleted 4 hull tets.
                self.hullsize -= 4;
                // meshedges does not change.
            }
        } else {
            self.setvertices(fliptets[0], pa, pb, pc, pd);
        }

        if fc.remove_ndelaunay_edge != 0 {
            // calc_tetprism_vol
            let mut volneg = [0.0 as Real; 4];
            let mut volpos = [0.0 as Real; 1];
            if dummyflag > 0 {
                if pa == DUMMYPOINT {
                    volneg[0] = 0.;
                    volneg[1] = self.tetprismvol(&self.pt(pp), &self.pt(pd), &self.pt(pb), &self.pt(pc));
                    volneg[2] = 0.;
                    volneg[3] = 0.;
                } else if pb == DUMMYPOINT {
                    volneg[0] = 0.;
                    volneg[1] = 0.;
                    volneg[2] = self.tetprismvol(&self.pt(pp), &self.pt(pd), &self.pt(pc), &self.pt(pa));
                    volneg[3] = 0.;
                } else if pc == DUMMYPOINT {
                    volneg[0] = self.tetprismvol(&self.pt(pp), &self.pt(pd), &self.pt(pa), &self.pt(pb));
                    volneg[1] = 0.;
                    volneg[2] = 0.;
                    volneg[3] = 0.;
                } else {
                    // pd == dummypoint
                    volneg[0] = 0.;
                    volneg[1] = 0.;
                    volneg[2] = 0.;
                    volneg[3] = self.tetprismvol(&self.pt(pa), &self.pt(pb), &self.pt(pc), &self.pt(pp));
                }
                volpos[0] = 0.;
            } else if dummyflag < 0 {
                volneg[0] = 0.;
                volneg[1] = 0.;
                volneg[2] = 0.;
                volneg[3] = 0.;
                volpos[0] = self.tetprismvol(&self.pt(pa), &self.pt(pb), &self.pt(pc), &self.pt(pd));
            } else {
                volneg[0] = self.tetprismvol(&self.pt(pp), &self.pt(pd), &self.pt(pa), &self.pt(pb));
                volneg[1] = self.tetprismvol(&self.pt(pp), &self.pt(pd), &self.pt(pb), &self.pt(pc));
                volneg[2] = self.tetprismvol(&self.pt(pp), &self.pt(pd), &self.pt(pc), &self.pt(pa));
                volneg[3] = self.tetprismvol(&self.pt(pa), &self.pt(pb), &self.pt(pc), &self.pt(pp));
                volpos[0] = self.tetprismvol(&self.pt(pa), &self.pt(pb), &self.pt(pc), &self.pt(pd));
            }
            let vol_diff = volpos[0] - volneg[0] - volneg[1] - volneg[2] - volneg[3];
            fc.tetprism_vol_sum += vol_diff; // Update the total sum.
        }

        // Bond the new tet to adjacent tets.
        for i in 0..3 {
            newface = esym(fliptets[0]); // At faces [b,a,d], [c,b,d], [a,c,d].
            self.bond(newface, topcastets[i]);
            enextself(&mut fliptets[0]);
        }
        self.bond(fliptets[0], botcastet);

        if self.checksubsegflag != 0 {
            let mut checkseg;
            // Bond 6 segments (at edges of [a,b,c,d]) if there there are.
            for i in 0..3 {
                newface = eprev(topcastets[i]); // At edges [d,a],[d,b],[d,c].
                if self.issubseg(newface) {
                    checkseg = self.tsspivot1(newface);
                    newface = esym(fliptets[0]);
                    enextself(&mut newface); // At edges [a,d], [b,d], [c,d].
                    self.tssbond1(newface, checkseg);
                    self.sstbond1(checkseg, newface);
                    if fc.chkencflag & 1 != 0 {
                        self.enqueuesubface(BADSUBSEGS, &checkseg);
                    }
                }
                enextself(&mut fliptets[0]);
            }
            for i in 0..3 {
                if self.issubseg(topcastets[i]) {
                    checkseg = self.tsspivot1(topcastets[i]); // At edges [a,b],[b,c],[c,a].
                    self.tssbond1(fliptets[0], checkseg);
                    self.sstbond1(checkseg, fliptets[0]);
                    if fc.chkencflag & 1 != 0 {
                        self.enqueuesubface(BADSUBSEGS, &checkseg);
                    }
                }
                enextself(&mut fliptets[0]);
            }
        }

        if self.checksubfaceflag != 0 {
            let mut checksh;
            // Bond 4 subfaces (at faces of [a,b,c,d]) if there are.
            for i in 0..3 {
                if self.issubface(topcastets[i]) {
                    checksh = self.tspivot(topcastets[i]); // At faces [a,b,d],[b,c,d],[c,a,d]
                    newface = esym(fliptets[0]); // At faces [b,a,d],[c,b,d],[a,c,d]
                    sesymself(&mut checksh);
                    self.tsbond(newface, checksh);
                    if fc.chkencflag & 2 != 0 {
                        self.enqueuesubface(BADSUBFACS, &checksh);
                    }
                }
                enextself(&mut fliptets[0]);
            }
            if self.issubface(botcastet) {
                checksh = self.tspivot(botcastet); // At face [b,a,c]
                sesymself(&mut checksh);
                self.tsbond(fliptets[0], checksh);
                if fc.chkencflag & 2 != 0 {
                    self.enqueuesubface(BADSUBFACS, &checksh);
                }
            }

            if spivot >= 0 {
                // Perform a 3-to-1 flip in surface triangulation.
                // Depending on the value of 'spivot', the three subfaces are:
                //   - 0: [a,b,p], [b,d,p], [d,a,p]
                //   - 1: [b,c,p], [c,d,p], [d,b,p]
                //   - 2: [c,a,p], [a,d,p], [d,c,p]
                //   - 3: [a,b,p], [b,c,p], [c,a,p]
                // Adjust the three subfaces such that their origins are p, i.e.,
                //   - 3: [p,a,b], [p,b,c], [p,c,a]. (Required by the flip31()).
                for i in 0..3 {
                    senext2self(&mut flipshs[i]);
                }
                self.flip31(&mut flipshs, 0);
                // Delete the three old subfaces.
                for i in 0..3 {
                    self.shellfacedealloc(SUBFACES, flipshs[i].sh);
                }
                if spivot < 3 {
                    // // Bond the new subface to the new tet [a,b,c,d].
                    self.tsbond(topcastets[spivot as usize], flipshs[3]);
                    newface = self.fsym(topcastets[spivot as usize]);
                    checksh = sesym(flipshs[3]);
                    self.tsbond(newface, checksh);
                } else {
                    // Bound the new subface [a,b,c] to the new tet [a,b,c,d].
                    self.tsbond(fliptets[0], flipshs[3]);
                    newface = self.fsym(fliptets[0]);
                    checksh = sesym(flipshs[3]);
                    self.tsbond(newface, checksh);
                }
            } // if (spivot > 0)
        } // if (checksubfaceflag)

        if fc.chkencflag & 4 != 0 {
            self.enqueuetetrahedron(&fliptets[0]);
        }

        // Update the point-to-tet map.
        self.setpoint2tet(pa, encode2(fliptets[0].tet, 0));
        self.setpoint2tet(pb, encode2(fliptets[0].tet, 0));
        self.setpoint2tet(pc, encode2(fliptets[0].tet, 0));
        self.setpoint2tet(pd, encode2(fliptets[0].tet, 0));

        if fc.enqflag > 0 {
            // Queue faces which may be locally non-Delaunay.
            self.flippush(&fliptets[0]); // [a,b,c] (opposite to new point).
            if fc.enqflag > 1 {
                for _ in 0..3 {
                    newface = esym(fliptets[0]);
                    self.flippush(&newface);
                    enextself(&mut fliptets[0]);
                }
            }
        }

        self.recenttet = fliptets[0];
    }

    /// tetgen.cxx:8354 (1.6.1). `abtets` has `n` entries. Nested arrays (TetGen's `triface *` stored in
    /// `abtets[i].tet`) live in `self.tmptets` (`new_tmp_tets` / `free_tmp_tets`).
    ///
    /// Flip an edge `[a,b]` through a sequence of elementary flips. `abtets` are the `n` tets in
    /// Star(ab), ordered counterclockwise w.r.t. a->b. `level` (>= 0) is the current link level;
    /// if `level > 0`, `[a,b]` is the link edge `[c',b']` (`abedgepivot` 1) or `[a',c']` (2) of an
    /// edge `[a',b']`. If `fc.unflip` is set, the flips are undone. Returns nn <= n: if 2, the edge
    /// is flipped and `abtets[0..2]` are new tets; otherwise nn is the size of the current star.
    /// Assumes neither a nor b is `dummypoint` and `[a,b]` is not a segment.
    pub fn flipnm(&mut self, abtets: &mut [TriFace], n: i32, level: i32, abedgepivot: i32, fc: &mut FlipConstraints) -> i32 {
        let mut fliptets = [TriFace::default(); 3];
        let mut spintet = TriFace::default();
        let mut flipedge = TriFace::default();
        let mut pc: Point;
        let mut pd: Point;
        let mut pe: Point;
        let mut pf: Point;
        let mut ori: Real = 0.0;
        let mut hullflag: i32;
        let mut hulledgeflag: i32;
        let mut reducflag: i32;
        let mut rejflag: i32;
        let mut reflexlinkedgecount: i32;
        let mut edgepivot: i32;
        let mut n1: i32;
        let mut nn: i32;
        let mut j: i32;

        let pa = self.org(abtets[0]);
        let pb = self.dest(abtets[0]);

        // Index helper for C's int array indexing.
        #[inline]
        fn ix(k: i32) -> usize {
            k as usize
        }

        if n > 3 {
            // Try to reduce the size of the Star(ab) by flipping a face in it.
            reflexlinkedgecount = 0;

            let mut i: i32 = 0;
            while i < n {
                // Let the face of 'abtets[i]' be [a,b,c].
                if self.checksubfaceflag != 0 {
                    if self.issubface(abtets[ix(i)]) {
                        i += 1;
                        continue; // Skip a subface.
                    }
                }
                // Do not flip this face if it is involved in two Stars.
                if (self.elemcounter(abtets[ix(i)]) > 1) || (self.elemcounter(abtets[ix((i - 1 + n) % n)]) > 1) {
                    i += 1;
                    continue;
                }

                pc = self.apex(abtets[ix(i)]);
                pd = self.apex(abtets[ix((i + 1) % n)]);
                pe = self.apex(abtets[ix((i - 1 + n) % n)]);
                if (pd == DUMMYPOINT) || (pe == DUMMYPOINT) {
                    i += 1;
                    continue; // [a,b,c] is a hull face.
                }

                // Decide whether [a,b,c] is flippable or not.
                reducflag = 0;

                hullflag = (pc == DUMMYPOINT) as i32; // pc may be dummypoint.
                hulledgeflag = 0;
                if hullflag == 0 {
                    ori = self.orient3d(pb, pc, pd, pe); // Is [b,c] locally convex?
                    if ori > 0.0 {
                        ori = self.orient3d(pc, pa, pd, pe); // Is [c,a] locally convex?
                        if ori > 0.0 {
                            // Test if [a,b] is locally convex OR flat.
                            ori = self.orient3d(pa, pb, pd, pe);
                            if ori > 0.0 {
                                // Found a 2-to-3 flip: [a,b,c] => [e,d]
                                reducflag = 1;
                            } else if ori == 0.0 {
                                // [a,b] is flat.
                                if n == 4 {
                                    // The "flat" tet can be removed immediately by a 3-to-2 flip.
                                    reducflag = 1;
                                    // Check if [e,d] is a hull edge.
                                    pf = self.apex(abtets[ix((i + 2) % n)]);
                                    hulledgeflag = (pf == DUMMYPOINT) as i32;
                                }
                            }
                        }
                    }
                    if reducflag == 0 {
                        reflexlinkedgecount += 1;
                    }
                } else {
                    // 'c' is dummypoint.
                    if n == 4 {
                        // Let the vertex opposite to 'c' is 'f'.
                        // A 4-to-4 flip is possible if the two tets [d,e,f,a] and [e,d,f,b]
                        //   are valid tets.
                        // Note: When the mesh is not convex, it is possible that [a,b] is
                        //   locally non-convex (at hull faces [a,b,e] and [b,a,d]).
                        //   In this case, an edge flip [a,b] to [e,d] is still possible.
                        pf = self.apex(abtets[ix((i + 2) % n)]);
                        ori = self.orient3d(pd, pe, pf, pa);
                        if ori < 0.0 {
                            ori = self.orient3d(pe, pd, pf, pb);
                            if ori < 0.0 {
                                // Found a 4-to-4 flip: [a,b] => [e,d]
                                reducflag = 1;
                                ori = 0.0; // Signal as a 4-to-4 flip (like a co-planar case).
                                hulledgeflag = 1; // [e,d] is a hull edge.
                            }
                        }
                    }
                } // if (hullflag)

                if reducflag != 0 {
                    if self.nonconvex != 0 && hulledgeflag != 0 {
                        // We will create a hull edge [e,d]. Make sure it does not exist.
                        if self.getedge(pe, pd, &mut spintet) != 0 {
                            // The 2-to-3 flip is not a topological valid flip.
                            reducflag = 0;
                        }
                    }
                }

                if reducflag != 0 {
                    let checktet = abtets[ix(i)];
                    let f44 = if ori == 0.0 { 1 } else { 0 }; // a 4-4 flip or not.
                    if !self.valid_constrained_f23(checktet, pd, pe, f44) {
                        reducflag = 0;
                    }
                }

                if reducflag != 0 {
                    // [a,b,c] could be removed by a 2-to-3 flip.
                    rejflag = 0;
                    if fc.checkflipeligibility != 0 {
                        // Check if the flip can be performed.
                        rejflag = self.checkflipeligibility(1, pa, pb, pc, pd, pe, level, abedgepivot, fc);
                    }
                    if rejflag == 0 {
                        // Do flip: [a,b,c] => [e,d].
                        fliptets[0] = abtets[ix(i)];
                        fliptets[1] = self.fsym(fliptets[0]); // abtets[i-1].
                        self.flip23(&mut fliptets, hullflag, fc);

                        // Shrink the array 'abtets', maintain the original order.
                        //   Two tets 'abtets[i-1] ([a,b,e,c])' and 'abtets[i] ([a,b,c,d])'
                        //   are flipped, i.e., they do not in Star(ab) anymore.
                        //   'fliptets[0]' ([e,d,a,b]) is in Star(ab), it is saved in
                        //   'abtets[i-1]' (adjust it to be [a,b,e,d]), see below:
                        //
                        //            before                   after
                        //     [0] |___________|        [0] |___________|
                        //     ... |___________|        ... |___________|
                        //   [i-1] |_[a,b,e,c]_|      [i-1] |_[a,b,e,d]_|
                        //     [i] |_[a,b,c,d]_| -->    [i] |_[a,b,d,#]_|
                        //   [i+1] |_[a,b,d,#]_|      [i+1] |_[a,b,#,*]_|
                        //     ... |___________|        ... |___________|
                        //   [n-2] |___________|      [n-2] |___________|
                        //   [n-1] |___________|      [n-1] |_[i]_2-t-3_|
                        //
                        edestoppoself(&mut fliptets[0]); // [a,b,e,d]
                        // Increase the counter of this new tet (it is in Star(ab)).
                        self.increaseelemcounter(fliptets[0]);
                        abtets[ix((i - 1 + n) % n)] = fliptets[0];
                        j = i;
                        while j < n - 1 {
                            abtets[ix(j)] = abtets[ix(j + 1)]; // Upshift
                            j += 1;
                        }
                        // The last entry 'abtets[n-1]' is empty. It is used in two ways:
                        //   (i) it remembers the vertex 'c' (in 'abtets[n-1].tet'), and
                        //  (ii) it remembers the position [i] where this flip took place.
                        // These information let us to either undo this flip or recover
                        //   the original edge link (for collecting new created tets).
                        abtets[ix(n - 1)].tet = pc;
                        abtets[ix(n - 1)].ver = 0; // Clear it.
                        // 'abtets[n - 1].ver' is in range [0,11] -- only uses 4 bits.
                        // Use the 5th bit in 'abtets[n - 1].ver' to signal a 2-to-3 flip.
                        abtets[ix(n - 1)].ver |= 1 << 4;
                        // The poisition [i] of this flip is saved above the 7th bit.
                        abtets[ix(n - 1)].ver |= (i as usize) << 6;

                        if fc.collectnewtets != 0 {
                            // Push the two new tets [e,d,b,c] and [e,d,c,a] into a stack.
                            //   Re-use the global array 'cavetetlist'.
                            for k in 1..3 {
                                self.tl[CAVETETLIST].push(fliptets[k]); // fliptets[1], fliptets[2].
                            }
                        }

                        // Star(ab) is reduced. Try to flip the edge [a,b].
                        nn = self.flipnm(abtets, n - 1, level, abedgepivot, fc);

                        if nn == 2 {
                            // The edge has been flipped.
                            return nn;
                        } else {
                            // if (nn > 2)
                            // The edge is not flipped.
                            if fc.unflip != 0 || (ori == 0.0) {
                                // Undo the previous 2-to-3 flip, i.e., do a 3-to-2 flip to
                                //   transform [e,d] => [a,b,c].
                                // 'ori == 0' means that the previous flip created a degenerated
                                //   tet. It must be removed.
                                // Remember that 'abtets[i-1]' is [a,b,e,d]. We can use it to
                                //   find another two tets [e,d,b,c] and [e,d,c,a].
                                fliptets[0] = abtets[ix((i - 1 + (n - 1)) % (n - 1))]; // [a,b,e,d]
                                edestoppoself(&mut fliptets[0]); // [e,d,a,b]
                                fliptets[1] = self.fnext(fliptets[0]); // [1] is [e,d,b,c]
                                fliptets[2] = self.fnext(fliptets[1]); // [2] is [e,d,c,a]
                                // Restore the two original tets in Star(ab).
                                self.flip32(&mut fliptets, hullflag, fc);
                                // Marktest the two restored tets in Star(ab).
                                for k in 0..2 {
                                    self.increaseelemcounter(fliptets[k]);
                                }
                                // Expand the array 'abtets', maintain the original order.
                                j = n - 2;
                                while j >= i {
                                    abtets[ix(j + 1)] = abtets[ix(j)]; // Downshift
                                    j -= 1;
                                }
                                // Insert the two new tets 'fliptets[0]' [a,b,c,d] and
                                //  'fliptets[1]' [b,a,c,e] into the (i-1)-th and i-th entries,
                                //  respectively.
                                abtets[ix((i - 1 + n) % n)] = esym(fliptets[1]); // [a,b,e,c]
                                abtets[ix(i)] = fliptets[0]; // [a,b,c,d]
                                nn += 1;
                                if fc.collectnewtets != 0 {
                                    // Pop two (flipped) tets from the stack.
                                    let len = self.tl[CAVETETLIST].len();
                                    self.tl[CAVETETLIST].truncate(len - 2);
                                }
                            } // if (unflip || (ori == 0))
                        } // if (nn > 2)

                        if fc.unflip == 0 {
                            // The flips are not reversed. The current Star(ab) can not be
                            //   further reduced. Return its current size (# of tets).
                            return nn;
                        }
                        // unflip is set.
                        // Continue the search for flips.
                    }
                } // if (reducflag)
                i += 1;
            } // i

            // The Star(ab) is not reduced.
            if reflexlinkedgecount > 0 {
                // There are reflex edges in the Link(ab).
                if ((self.b.fliplinklevel < 0) && (level < self.autofliplinklevel)) || ((self.b.fliplinklevel >= 0) && (level < self.b.fliplinklevel)) {
                    // Try to reduce the Star(ab) by flipping a reflex edge in Link(ab).
                    let mut i: i32 = 0;
                    while i < n {
                        // Do not flip this face [a,b,c] if there are two Stars involved.
                        if (self.elemcounter(abtets[ix(i)]) > 1) || (self.elemcounter(abtets[ix((i - 1 + n) % n)]) > 1) {
                            i += 1;
                            continue;
                        }
                        pc = self.apex(abtets[ix(i)]);
                        if pc == DUMMYPOINT {
                            i += 1;
                            continue; // [a,b] is a hull edge.
                        }
                        pd = self.apex(abtets[ix((i + 1) % n)]);
                        pe = self.apex(abtets[ix((i - 1 + n) % n)]);
                        if (pd == DUMMYPOINT) || (pe == DUMMYPOINT) {
                            i += 1;
                            continue; // [a,b,c] is a hull face.
                        }

                        edgepivot = 0; // No edge is selected yet.

                        // Test if [b,c] is locally convex or flat.
                        ori = self.orient3d(pb, pc, pd, pe);
                        if ori <= 0.0 {
                            // Select the edge [c,b].
                            flipedge = enext(abtets[ix(i)]); // [b,c,a,d]
                            edgepivot = 1;
                        }
                        if edgepivot == 0 {
                            // Test if [c,a] is locally convex or flat.
                            ori = self.orient3d(pc, pa, pd, pe);
                            if ori <= 0.0 {
                                // Select the edge [a,c].
                                flipedge = eprev(abtets[ix(i)]); // [c,a,b,d].
                                edgepivot = 2;
                            }
                        }

                        if edgepivot == 0 {
                            i += 1;
                            continue;
                        }

                        // An edge is selected.
                        if self.checksubsegflag != 0 {
                            // Do not flip it if it is a segment.
                            if self.issubseg(flipedge) {
                                if fc.collectencsegflag != 0 {
                                    let checkseg = self.tsspivot1(flipedge);
                                    if !self.sinfected(checkseg) {
                                        // Queue this segment in list.
                                        self.sinfect(checkseg);
                                        self.fl[CAVEENCSEGLIST].push(checkseg);
                                    }
                                }
                                i += 1;
                                continue;
                            }
                        }

                        // Try to flip the selected edge ([c,b] or [a,c]).
                        esymself(&mut flipedge);
                        // Count the number of tets at the edge.
                        let mut subface_count = 0;
                        n1 = 0;
                        j = 0; // Sum of the star counters.
                        spintet = flipedge;
                        loop {
                            if self.issubface(spintet) {
                                subface_count += 1;
                            }
                            n1 += 1;
                            j += self.elemcounter(spintet);
                            self.fnextself(&mut spintet);
                            if spintet.tet == flipedge.tet {
                                break;
                            }
                        }
                        if n1 < 3 {
                            // This is only possible when the mesh contains inverted
                            //   elements.  Reprot a bug.
                            terminatetetgen(2);
                        }
                        if j > 2 {
                            // The Star(flipedge) overlaps other Stars.
                            i += 1;
                            continue; // Do not flip this edge.
                        }

                        if fc.noflip_in_surface != 0 {
                            if subface_count > 0 {
                                i += 1;
                                continue;
                            }
                        }

                        if (self.b.flipstarsize > 0) && (n1 > self.b.flipstarsize) {
                            // The star size exceeds the given limit.
                            i += 1;
                            continue; // Do not flip it.
                        }

                        // Allocate spaces for Star(flipedge).
                        let tmpabtets = self.new_tmp_tets(n1 as usize);
                        // Form the Star(flipedge).
                        spintet = flipedge;
                        j = 0;
                        while j < n1 {
                            self.tmp_tets(tmpabtets)[ix(j)] = spintet;
                            // Increase the star counter of this tet.
                            self.increaseelemcounter(spintet);
                            self.fnextself(&mut spintet);
                            j += 1;
                        }

                        // Try to flip the selected edge away.
                        {
                            let mut a = std::mem::take(self.tmp_tets(tmpabtets));
                            nn = self.flipnm(&mut a, n1, level + 1, edgepivot, fc);
                            *self.tmp_tets(tmpabtets) = a;
                        }

                        if nn == 2 {
                            // The edge is flipped. Star(ab) is reduced.
                            // Shrink the array 'abtets', maintain the original order.
                            if edgepivot == 1 {
                                // 'tmpabtets[0]' is [d,a,e,b] => contains [a,b].
                                spintet = self.tmp_tets(tmpabtets)[0]; // [d,a,e,b]
                                enextself(&mut spintet);
                                esymself(&mut spintet);
                                enextself(&mut spintet); // [a,b,e,d]
                            } else {
                                // 'tmpabtets[1]' is [b,d,e,a] => contains [a,b].
                                spintet = self.tmp_tets(tmpabtets)[1]; // [b,d,e,a]
                                eprevself(&mut spintet);
                                esymself(&mut spintet);
                                eprevself(&mut spintet); // [a,b,e,d]
                            } // edgepivot == 2
                            self.increaseelemcounter(spintet); // It is in Star(ab).
                            // Put the new tet at [i-1]-th entry.
                            abtets[ix((i - 1 + n) % n)] = spintet;
                            j = i;
                            while j < n - 1 {
                                abtets[ix(j)] = abtets[ix(j + 1)]; // Upshift
                                j += 1;
                            }
                            // Remember the flips in the last entry of the array 'abtets'.
                            // They can be used to recover the flipped edge.
                            abtets[ix(n - 1)].tet = tmpabtets; // The star(fedge).
                            abtets[ix(n - 1)].ver = 0; // Clear it.
                            // Use the 1st and 2nd bit to save 'edgepivot' (1 or 2).
                            abtets[ix(n - 1)].ver |= edgepivot as usize;
                            // Use the 6th bit to signal this n1-to-m1 flip.
                            abtets[ix(n - 1)].ver |= 1 << 5;
                            // The poisition [i] of this flip is saved from 7th to 19th bit.
                            abtets[ix(n - 1)].ver |= (i as usize) << 6;
                            // The size of the star 'n1' is saved from 20th bit.
                            abtets[ix(n - 1)].ver |= (n1 as usize) << 19;

                            // Remember the flipped link vertex 'c'. It can be used to recover
                            //   the original edge link of [a,b], and to collect new tets.
                            self.tmp_tets(tmpabtets)[0].tet = pc;
                            self.tmp_tets(tmpabtets)[0].ver = 1 << 5; // Flag it as a vertex handle.

                            // Continue to flip the edge [a,b].
                            nn = self.flipnm(abtets, n - 1, level, abedgepivot, fc);

                            if nn == 2 {
                                // The edge has been flipped.
                                return nn;
                            } else {
                                // if (nn > 2) {
                                // The edge is not flipped.
                                if fc.unflip != 0 {
                                    // Recover the flipped edge ([c,b] or [a,c]).
                                    // The sequence of flips are saved in 'tmpabtets'.
                                    // abtets[(i-1) % (n-1)] is [a,b,e,d], i.e., the tet created by
                                    //   the flipping of edge [c,b] or [a,c].It must still exist in
                                    //   Star(ab). It is the start tet to recover the flipped edge.
                                    if edgepivot == 1 {
                                        // The flip edge is [c,b].
                                        let mut t0 = abtets[ix(((i - 1) + (n - 1)) % (n - 1))]; // [a,b,e,d]
                                        eprevself(&mut t0);
                                        esymself(&mut t0);
                                        eprevself(&mut t0); // [d,a,e,b]
                                        let t1 = self.fsym(t0); // [a,d,e,c]
                                        self.tmp_tets(tmpabtets)[0] = t0;
                                        self.tmp_tets(tmpabtets)[1] = t1;
                                    } else {
                                        // The flip edge is [a,c].
                                        let mut t1 = abtets[ix(((i - 1) + (n - 1)) % (n - 1))]; // [a,b,e,d]
                                        enextself(&mut t1);
                                        esymself(&mut t1);
                                        enextself(&mut t1); // [b,d,e,a]
                                        let t0 = self.fsym(t1); // [d,b,e,c]
                                        self.tmp_tets(tmpabtets)[1] = t1;
                                        self.tmp_tets(tmpabtets)[0] = t0;
                                    } // if (edgepivot == 2)

                                    // Recover the flipped edge ([c,b] or [a,c]).
                                    {
                                        let mut a = std::mem::take(self.tmp_tets(tmpabtets));
                                        self.flipnm_post(&mut a, n1, 2, edgepivot, fc);
                                        *self.tmp_tets(tmpabtets) = a;
                                    }

                                    // Insert the two recovered tets into Star(ab).
                                    j = n - 2;
                                    while j >= i {
                                        abtets[ix(j + 1)] = abtets[ix(j)]; // Downshift
                                        j -= 1;
                                    }
                                    if edgepivot == 1 {
                                        // tmpabtets[0] is [c,b,d,a] ==> contains [a,b]
                                        // tmpabtets[1] is [c,b,a,e] ==> contains [a,b]
                                        // tmpabtets[2] is [c,b,e,d]
                                        fliptets[0] = self.tmp_tets(tmpabtets)[1];
                                        enextself(&mut fliptets[0]);
                                        esymself(&mut fliptets[0]); // [a,b,e,c]
                                        fliptets[1] = self.tmp_tets(tmpabtets)[0];
                                        esymself(&mut fliptets[1]);
                                        eprevself(&mut fliptets[1]); // [a,b,c,d]
                                    } else {
                                        // tmpabtets[0] is [a,c,d,b] ==> contains [a,b]
                                        // tmpabtets[1] is [a,c,b,e] ==> contains [a,b]
                                        // tmpabtets[2] is [a,c,e,d]
                                        fliptets[0] = self.tmp_tets(tmpabtets)[1];
                                        eprevself(&mut fliptets[0]);
                                        esymself(&mut fliptets[0]); // [a,b,e,c]
                                        fliptets[1] = self.tmp_tets(tmpabtets)[0];
                                        esymself(&mut fliptets[1]);
                                        enextself(&mut fliptets[1]); // [a,b,c,d]
                                    } // edgepivot == 2
                                    for k in 0..2 {
                                        self.increaseelemcounter(fliptets[k]);
                                    }
                                    // Insert the two recovered tets into Star(ab).
                                    abtets[ix((i - 1 + n) % n)] = fliptets[0];
                                    abtets[ix(i)] = fliptets[1];
                                    nn += 1;
                                    // Release the allocated spaces.
                                    self.free_tmp_tets(tmpabtets);
                                } // if (unflip)
                            } // if (nn > 2)

                            if fc.unflip == 0 {
                                // The flips are not reversed. The current Star(ab) can not be
                                //   further reduced. Return its size (# of tets).
                                return nn;
                            }
                            // unflip is set.
                            // Continue the search for flips.
                        } else {
                            // The selected edge is not flipped.
                            if fc.unflip == 0 {
                                // Release the memory used in this attempted flip.
                                let mut a = std::mem::take(self.tmp_tets(tmpabtets));
                                self.flipnm_post(&mut a, n1, nn, edgepivot, fc);
                                *self.tmp_tets(tmpabtets) = a;
                            }
                            // Decrease the star counters of tets in Star(flipedge).
                            j = 0;
                            while j < nn {
                                let t = self.tmp_tets(tmpabtets)[ix(j)];
                                self.decreaseelemcounter(t);
                                j += 1;
                            }
                            // Release the allocated spaces.
                            self.free_tmp_tets(tmpabtets);
                        }
                        i += 1;
                    } // i
                } // if (level...)
            } // if (reflexlinkedgecount > 0)
        } else {
            // Check if a 3-to-2 flip is possible.
            // Let the three apexes be c, d,and e. Hull tets may be involved. If so,
            //   we rearrange them such that the vertex e is dummypoint.
            hullflag = 0;

            if self.apex(abtets[0]) == DUMMYPOINT {
                pc = self.apex(abtets[1]);
                pd = self.apex(abtets[2]);
                pe = self.apex(abtets[0]);
                hullflag = 1;
            } else if self.apex(abtets[1]) == DUMMYPOINT {
                pc = self.apex(abtets[2]);
                pd = self.apex(abtets[0]);
                pe = self.apex(abtets[1]);
                hullflag = 2;
            } else {
                pc = self.apex(abtets[0]);
                pd = self.apex(abtets[1]);
                pe = self.apex(abtets[2]);
                hullflag = if pe == DUMMYPOINT { 3 } else { 0 };
            }

            reducflag = 0;
            rejflag = 0;

            if hullflag == 0 {
                // Make sure that no inverted tet will be created, i.e. the new tets
                //   [d,c,e,a] and [c,d,e,b] must be valid tets.
                ori = self.orient3d(pd, pc, pe, pa);
                if ori < 0.0 {
                    ori = self.orient3d(pc, pd, pe, pb);
                    if ori < 0.0 {
                        reducflag = 1;
                    }
                }
            } else {
                // [a,b] is a hull edge.
                //   Note: This can happen when it is in the middle of a 4-to-4 flip.
                //   Note: [a,b] may even be a non-convex hull edge.
                if self.nonconvex == 0 {
                    //  The mesh is convex, only do flip if it is a coplanar hull edge.
                    ori = self.orient3d(pa, pb, pc, pd);
                    if ori == 0.0 {
                        reducflag = 1;
                    }
                } else {
                    // nonconvex
                    reducflag = 1;
                }
                if reducflag == 1 {
                    // [a,b], [a,b,c] and [a,b,d] are on the convex hull.
                    // Make sure that no inverted tet will be created.
                    let mut searchpt: Point = NULL;
                    let mut chkpt: Point;
                    let mut bigvol: Real = 0.0;
                    let mut ori1: Real;
                    let mut ori2: Real;
                    // Search an interior vertex which is an apex of edge [c,d].
                    //   In principle, it can be arbitrary interior vertex.  To avoid
                    //   numerical issue, we choose the vertex which belongs to a tet
                    //   't' at edge [c,d] and 't' has the biggest volume.
                    fliptets[0] = abtets[ix(hullflag % 3)]; // [a,b,c,d].
                    eorgoppoself(&mut fliptets[0]); // [d,c,b,a]
                    spintet = fliptets[0];
                    loop {
                        self.fnextself(&mut spintet);
                        chkpt = self.oppo(spintet);
                        if chkpt == pb {
                            break;
                        }
                        if (chkpt != DUMMYPOINT) && (self.apex(spintet) != DUMMYPOINT) {
                            ori = -self.orient3d(pd, pc, self.apex(spintet), chkpt);
                            if ori > bigvol {
                                bigvol = ori;
                                searchpt = chkpt;
                            }
                        }
                    }
                    if searchpt != NULL {
                        // Now valid the configuration.
                        ori1 = self.orient3d(pd, pc, searchpt, pa);
                        ori2 = self.orient3d(pd, pc, searchpt, pb);
                        if ori1 * ori2 >= 0.0 {
                            reducflag = 0; // Not valid.
                        } else {
                            ori1 = self.orient3d(pa, pb, searchpt, pc);
                            ori2 = self.orient3d(pa, pb, searchpt, pd);
                            if ori1 * ori2 >= 0.0 {
                                reducflag = 0; // Not valid.
                            }
                        }
                    } else {
                        // No valid searchpt is found.
                        reducflag = 0; // Do not flip it.
                    }
                } // if (reducflag == 1)
            } // if (hullflag == 1)

            if reducflag != 0 {
                // A 3-to-2 flip is possible.
                if self.checksubfaceflag != 0 {
                    // This edge (must not be a segment) can be flipped ONLY IF it belongs
                    //   to either 0 or 2 subfaces.  In the latter case, a 2-to-2 flip in
                    //   the surface mesh will be automatically performed within the
                    //   3-to-2 flip.
                    nn = 0;
                    edgepivot = -1; // Re-use it.
                    for k in 0..3 {
                        if self.issubface(abtets[k]) {
                            nn += 1; // Found a subface.
                        } else {
                            edgepivot = k as i32;
                        }
                    }
                    if nn == 1 {
                        // Found only 1 subface containing this edge. This can happen in
                        //   the boundary recovery phase. The neighbor subface is not yet
                        //   recovered. This edge should not be flipped at this moment.
                        rejflag = 1;
                    } else if nn == 2 {
                        // Found two subfaces. A 2-to-2 flip is possible. Validate it.
                        // Below we check if the two faces [p,q,a] and [p,q,b] are subfaces.
                        spintet = eorgoppo(abtets[ix((edgepivot + 1) % 3)]); // [q,p,b,a]
                        if self.issubface(spintet) {
                            rejflag = 1; // Conflict to a 2-to-2 flip.
                        } else {
                            esymself(&mut spintet);
                            if self.issubface(spintet) {
                                rejflag = 1; // Conflict to a 2-to-2 flip.
                            }
                        }
                    } else if nn == 3 {
                        // Report a bug.
                        terminatetetgen(2);
                    }
                }

                if rejflag == 0 {
                    if !self.valid_constrained_f32(abtets, pa, pb) {
                        rejflag = 1;
                    }
                }

                if rejflag == 0 && fc.checkflipeligibility != 0 {
                    // Here we must exchange 'a' and 'b'. Since in the check... function,
                    //   we assume the following point sequence, 'a,b,c,d,e', where
                    //   the face [a,b,c] will be flipped and the edge [e,d] will be
                    //   created. The two new tets are [a,b,c,d] and [b,a,c,e].
                    rejflag = self.checkflipeligibility(2, pc, pd, pe, pb, pa, level, abedgepivot, fc);
                }
                if rejflag == 0 {
                    // Do flip: [a,b] => [c,d,e]
                    self.flip32(abtets, hullflag, fc);
                    if fc.remove_ndelaunay_edge != 0 {
                        if level == 0 {
                            // It is the desired removing edge. Check if we have improved
                            //   the objective function.
                            if (fc.tetprism_vol_sum >= 0.0) || (fc.tetprism_vol_sum.abs() < fc.bak_tetprism_vol) {
                                // No improvement! flip back: [c,d,e] => [a,b].
                                self.flip23(abtets, hullflag, fc);
                                // Increase the element counter -- They are in cavity.
                                for k in 0..3 {
                                    self.increaseelemcounter(abtets[k]);
                                }
                                return 3;
                            }
                        } // if (level == 0)
                    }
                    if fc.collectnewtets != 0 {
                        // Collect new tets.
                        if level == 0 {
                            // Push the two new tets into stack.
                            for k in 0..2 {
                                self.tl[CAVETETLIST].push(abtets[k]);
                            }
                        } else {
                            // Only one of the new tets is collected. The other one is inside
                            //   the reduced edge star. 'abedgepivot' is either '1' or '2'.
                            if abedgepivot == 1 {
                                // [c,b]
                                self.tl[CAVETETLIST].push(abtets[1]);
                            } else {
                                self.tl[CAVETETLIST].push(abtets[0]);
                            }
                        }
                    } // if (fc->collectnewtets)
                    return 2;
                }
            } // if (reducflag)
        } // if (n == 3)

        // The current (reduced) Star size.
        n
    }

    /// tetgen.cxx:9056 (1.6.1)
    ///
    /// Post process a n-to-m flip. Only valid if no other flip was done after flipnm(`[a,b]`).
    /// `abtets` are the `n` (>= 3) tets of the original Star(`[a,b]`); `nn` (< n) is the value
    /// flipnm returned (2: `[a,b]` was flipped; `abtets[0]`, `[1]` are `[c,d,e,b]` and `[d,c,e,a]`).
    /// Each `abtets[i]`, nn <= i < n, saves either a 2-to-3 flip or a flipnm(`[p1,p2]`) that
    /// created `abtets[t-1]`. By default this only walks through the flips and frees the nested
    /// arrays; if `fc.unflip` is set, it undoes the flips.
    pub fn flipnm_post(&mut self, abtets: &mut [TriFace], n: i32, nn: i32, abedgepivot: i32, fc: &mut FlipConstraints) -> i32 {
        let mut fliptets = [TriFace::default(); 3];
        let mut fliptype: i32;
        let mut edgepivot: i32;
        let mut t: i32;
        let mut n1: i32;
        let mut j: i32;
        let mut nn = nn;

        #[inline]
        fn ix(k: i32) -> usize {
            k as usize
        }

        if nn == 2 {
            // The edge [a,b] has been flipped.
            // 'abtets[0]' is [c,d,e,b] or [#,#,#,b].
            // 'abtets[1]' is [d,c,e,a] or [#,#,#,a].
            if fc.unflip != 0 {
                // Do a 2-to-3 flip to recover the edge [a,b]. There may be hull tets.
                self.flip23(abtets, 1, fc);
                if fc.collectnewtets != 0 {
                    // Pop up new (flipped) tets from the stack.
                    let len = self.tl[CAVETETLIST].len();
                    if abedgepivot == 0 {
                        // Two new tets were collected.
                        self.tl[CAVETETLIST].truncate(len - 2);
                    } else {
                        // Only one of the two new tets was collected.
                        self.tl[CAVETETLIST].truncate(len - 1);
                    }
                }
            }
            // The initial size of Star(ab) is 3.
            nn += 1;
        }

        // Walk through the performed flips.
        let mut i = nn;
        while i < n {
            // At the beginning of each step 'i', the size of the Star([a,b]) is 'i'.
            // At the end of this step, the size of the Star([a,b]) is 'i+1'.
            // The sizes of the Link([a,b]) are the same.
            fliptype = ((abtets[ix(i)].ver >> 4) & 3) as i32; // 0, 1, or 2.
            if fliptype == 1 {
                // It was a 2-to-3 flip: [a,b,c]->[e,d].
                t = (abtets[ix(i)].ver >> 6) as i32;
                if fc.unflip != 0 {
                    if self.b.verbose > 3 {
                        eprintln!("      Recover a 2-to-3 flip at f[{}].", t);
                    }
                    // 'abtets[(t-1)%i]' is the tet [a,b,e,d] in current Star(ab), i.e.,
                    //   it is created by a 2-to-3 flip [a,b,c] => [e,d].
                    fliptets[0] = abtets[ix(((t - 1) + i) % i)]; // [a,b,e,d]
                    eprevself(&mut fliptets[0]);
                    esymself(&mut fliptets[0]);
                    enextself(&mut fliptets[0]); // [e,d,a,b]
                    fliptets[1] = self.fnext(fliptets[0]); // [e,d,b,c]
                    fliptets[2] = self.fnext(fliptets[1]); // [e,d,c,a]
                    // Do a 3-to-2 flip: [e,d] => [a,b,c].
                    // NOTE: hull tets may be invloved.
                    self.flip32(&mut fliptets, 1, fc);
                    // Expand the array 'abtets', maintain the original order.
                    // The new array length is (i+1).
                    j = i - 1;
                    while j >= t {
                        abtets[ix(j + 1)] = abtets[ix(j)]; // Downshift
                        j -= 1;
                    }
                    // The tet abtets[(t-1)%i] is deleted. Insert the two new tets
                    //   'fliptets[0]' [a,b,c,d] and 'fliptets[1]' [b,a,c,e] into
                    //   the (t-1)-th and t-th entries, respectively.
                    abtets[ix(((t - 1) + (i + 1)) % (i + 1))] = esym(fliptets[1]); // [a,b,e,c]
                    abtets[ix(t)] = fliptets[0]; // [a,b,c,d]
                    if fc.collectnewtets != 0 {
                        // Pop up two (flipped) tets from the stack.
                        let len = self.tl[CAVETETLIST].len();
                        self.tl[CAVETETLIST].truncate(len - 2);
                    }
                }
            } else if fliptype == 2 {
                let tmpabtets = abtets[ix(i)].tet;
                n1 = ((abtets[ix(i)].ver >> 19) & 8191) as i32; // \sum_{i=0^12}{2^i} = 8191
                edgepivot = (abtets[ix(i)].ver & 3) as i32;
                t = ((abtets[ix(i)].ver >> 6) & 8191) as i32;
                if fc.unflip != 0 {
                    if self.b.verbose > 3 {
                        eprintln!("      Recover a {}-to-m flip at e[{}] of f[{}].", n1, edgepivot, t);
                    }
                    // Recover the flipped edge ([c,b] or [a,c]).
                    // abtets[(t - 1 + i) % i] is [a,b,e,d], i.e., the tet created by
                    //   the flipping of edge [c,b] or [a,c]. It must still exist in
                    //   Star(ab). Use it to recover the flipped edge.
                    if edgepivot == 1 {
                        // The flip edge is [c,b].
                        let mut t0 = abtets[ix((t - 1 + i) % i)]; // [a,b,e,d]
                        eprevself(&mut t0);
                        esymself(&mut t0);
                        eprevself(&mut t0); // [d,a,e,b]
                        let t1 = self.fsym(t0); // [a,d,e,c]
                        self.tmp_tets(tmpabtets)[0] = t0;
                        self.tmp_tets(tmpabtets)[1] = t1;
                    } else {
                        // The flip edge is [a,c].
                        let mut t1 = abtets[ix((t - 1 + i) % i)]; // [a,b,e,d]
                        enextself(&mut t1);
                        esymself(&mut t1);
                        enextself(&mut t1); // [b,d,e,a]
                        let t0 = self.fsym(t1); // [d,b,e,c]
                        self.tmp_tets(tmpabtets)[1] = t1;
                        self.tmp_tets(tmpabtets)[0] = t0;
                    } // if (edgepivot == 2)

                    // Do a n1-to-m1 flip to recover the flipped edge ([c,b] or [a,c]).
                    {
                        let mut a = std::mem::take(self.tmp_tets(tmpabtets));
                        self.flipnm_post(&mut a, n1, 2, edgepivot, fc);
                        *self.tmp_tets(tmpabtets) = a;
                    }

                    // Insert the two recovered tets into the original Star(ab).
                    j = i - 1;
                    while j >= t {
                        abtets[ix(j + 1)] = abtets[ix(j)]; // Downshift
                        j -= 1;
                    }
                    if edgepivot == 1 {
                        // tmpabtets[0] is [c,b,d,a] ==> contains [a,b]
                        // tmpabtets[1] is [c,b,a,e] ==> contains [a,b]
                        // tmpabtets[2] is [c,b,e,d]
                        fliptets[0] = self.tmp_tets(tmpabtets)[1];
                        enextself(&mut fliptets[0]);
                        esymself(&mut fliptets[0]); // [a,b,e,c]
                        fliptets[1] = self.tmp_tets(tmpabtets)[0];
                        esymself(&mut fliptets[1]);
                        eprevself(&mut fliptets[1]); // [a,b,c,d]
                    } else {
                        // tmpabtets[0] is [a,c,d,b] ==> contains [a,b]
                        // tmpabtets[1] is [a,c,b,e] ==> contains [a,b]
                        // tmpabtets[2] is [a,c,e,d]
                        fliptets[0] = self.tmp_tets(tmpabtets)[1];
                        eprevself(&mut fliptets[0]);
                        esymself(&mut fliptets[0]); // [a,b,e,c]
                        fliptets[1] = self.tmp_tets(tmpabtets)[0];
                        esymself(&mut fliptets[1]);
                        enextself(&mut fliptets[1]); // [a,b,c,d]
                    } // edgepivot == 2
                    // Insert the two recovered tets into Star(ab).
                    abtets[ix(((t - 1) + (i + 1)) % (i + 1))] = fliptets[0];
                    abtets[ix(t)] = fliptets[1];
                } else {
                    // Only free the spaces.
                    let mut a = std::mem::take(self.tmp_tets(tmpabtets));
                    self.flipnm_post(&mut a, n1, 2, edgepivot, fc);
                    *self.tmp_tets(tmpabtets) = a;
                } // if (!unflip)
                if self.b.verbose > 3 {
                    eprintln!("      Release {} spaces at f[{}].", n1, i);
                }
                self.free_tmp_tets(tmpabtets);
            }
            i += 1;
        } // i

        1
    }
}
