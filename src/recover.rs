//! Boundary recovery by flips and Steiner points (tetgen.cxx, `steiner_cxx`, first part).
//!
//! Port of TetGen 1.6.1 by Hang Si (WIAS Berlin). AGPL-3.0-or-later.

use crate::mesh::*;

/// The `arraypool *` value NULL for `recoversegments()` / `recoversubfaces()` (TetGen calls
/// `recoversubfaces(NULL, 1)`). Any other id is a real list.
pub const NULL_FL: FL = FL(usize::MAX);

// `enum {HMOVE, RMOVE, LMOVE} nextmove` in finddirection().
const HMOVE: i32 = 0;
const RMOVE: i32 = 1;
const LMOVE: i32 = 2;

impl TetgenMesh {
    /// tetgen.cxx:15075 (1.6.1)
    ///
    /// Find the tet on the path from one point to another. The path starts from
    /// 'searchtet''s origin and ends at 'endpt'. On finish, 'searchtet' contains a tet on the
    /// path, its origin does not change. Returns ACROSSVERT (edge ab is collinear with the
    /// path), ACROSSEDGE (edge bc intersects the path), or ACROSSFACE (face bcd intersects it).
    pub fn finddirection(&mut self, searchtet: &mut TriFace, endpt: Point) -> InterResult {
        let pa: Point;
        let mut pb: Point;
        let mut pc: Point;
        let mut pd: Point;
        let mut nextmove: i32;
        let mut hori: Real;
        let mut rori: Real;
        let mut lori: Real;
        let mut s: i32;

        // The origin is fixed.
        pa = self.org(*searchtet);
        if self.t(searchtet.tet).v[3] == DUMMYPOINT {
            // A hull tet. Choose the neighbor of its base face.
            *searchtet = decode(self.t(searchtet.tet).nb[3]);
            // Reset the origin to be pa.
            let v = self.t(searchtet.tet).v;
            if v[0] == pa {
                searchtet.ver = 11;
            } else if v[1] == pa {
                searchtet.ver = 3;
            } else if v[2] == pa {
                searchtet.ver = 7;
            } else {
                searchtet.ver = 0;
            }
        }

        pb = self.dest(*searchtet);
        // Check whether the destination or apex is 'endpt'.
        if pb == endpt {
            // pa->pb is the search edge.
            return ACROSSVERT;
        }

        pc = self.apex(*searchtet);
        if pc == endpt {
            // pa->pc is the search edge.
            eprevesymself(searchtet);
            return ACROSSVERT;
        }

        // Walk through tets around pa until the right one is found.
        loop {
            pd = self.oppo(*searchtet);
            // Check whether the opposite vertex is 'endpt'.
            if pd == endpt {
                // pa->pd is the search edge.
                esymself(searchtet);
                enextself(searchtet);
                return ACROSSVERT;
            }
            // Check if we have entered outside of the domain.
            if pd == DUMMYPOINT {
                // This is possible when the mesh is non-convex.
                if self.nonconvex != 0 {
                    return ACROSSFACE; // return ACROSSSUB; // Hit a bounday.
                } else {
                    terminatetetgen(2);
                }
            }

            // Now assume that the base face abc coincides with the horizon plane,
            //   and d lies above the horizon.  The search point 'endpt' may lie
            //   above or below the horizon.  We test the orientations of 'endpt'
            //   with respect to three planes: abc (horizon), bad (right plane),
            //   and acd (left plane).
            hori = self.orient3d(pa, pb, pc, endpt);
            rori = self.orient3d(pb, pa, pd, endpt);
            lori = self.orient3d(pa, pc, pd, endpt);

            // Now decide the tet to move.  It is possible there are more than one
            //   tets are viable moves. Is so, randomly choose one.
            if hori > 0.0 {
                if rori > 0.0 {
                    if lori > 0.0 {
                        // Any of the three neighbors is a viable move.
                        s = self.randomnation(3) as i32;
                        if s == 0 {
                            nextmove = HMOVE;
                        } else if s == 1 {
                            nextmove = RMOVE;
                        } else {
                            nextmove = LMOVE;
                        }
                    } else {
                        // Two tets, below horizon and below right, are viable.
                        if self.randomnation(2) != 0 {
                            nextmove = HMOVE;
                        } else {
                            nextmove = RMOVE;
                        }
                    }
                } else {
                    if lori > 0.0 {
                        // Two tets, below horizon and below left, are viable.
                        if self.randomnation(2) != 0 {
                            nextmove = HMOVE;
                        } else {
                            nextmove = LMOVE;
                        }
                    } else {
                        // The tet below horizon is chosen.
                        nextmove = HMOVE;
                    }
                }
            } else {
                if rori > 0.0 {
                    if lori > 0.0 {
                        // Two tets, below right and below left, are viable.
                        if self.randomnation(2) != 0 {
                            nextmove = RMOVE;
                        } else {
                            nextmove = LMOVE;
                        }
                    } else {
                        // The tet below right is chosen.
                        nextmove = RMOVE;
                    }
                } else {
                    if lori > 0.0 {
                        // The tet below left is chosen.
                        nextmove = LMOVE;
                    } else {
                        // 'endpt' lies either on the plane(s) or across face bcd.
                        if hori == 0.0 {
                            if rori == 0.0 {
                                // pa->'endpt' is COLLINEAR with pa->pb.
                                return ACROSSVERT;
                            }
                            if lori == 0.0 {
                                // pa->'endpt' is COLLINEAR with pa->pc.
                                eprevesymself(searchtet); // [a,c,d]
                                return ACROSSVERT;
                            }
                            // pa->'endpt' crosses the edge pb->pc.
                            return ACROSSEDGE;
                        }
                        if rori == 0.0 {
                            if lori == 0.0 {
                                // pa->'endpt' is COLLINEAR with pa->pd.
                                esymself(searchtet); // face bad.
                                enextself(searchtet); // face [a,d,b]
                                return ACROSSVERT;
                            }
                            // pa->'endpt' crosses the edge pb->pd.
                            esymself(searchtet); // face bad.
                            enextself(searchtet); // face adb
                            return ACROSSEDGE;
                        }
                        if lori == 0.0 {
                            // pa->'endpt' crosses the edge pc->pd.
                            eprevesymself(searchtet); // [a,c,d]
                            return ACROSSEDGE;
                        }
                        // pa->'endpt' crosses the face bcd.
                        return ACROSSFACE;
                    }
                }
            }

            // Move to the next tet, fix pa as its origin.
            if nextmove == RMOVE {
                self.fnextself(searchtet);
            } else if nextmove == LMOVE {
                eprevself(searchtet);
                self.fnextself(searchtet);
                enextself(searchtet);
            } else {
                // HMOVE
                self.fsymself(searchtet);
                enextself(searchtet);
            }
            if self.org(*searchtet) != pa {
                terminatetetgen(2);
            }
            pb = self.dest(*searchtet);
            pc = self.apex(*searchtet);
        } // while (1)
    }

    /// tetgen.cxx:18429 (1.6.1). `p1`, `p2` sorted by their point marks.
    pub fn sort_2pts(&self, p1: Point, p2: Point, ppt: &mut [Point; 2]) {
        if self.pointmark(p1) < self.pointmark(p2) {
            ppt[0] = p1;
            ppt[1] = p2;
        } else {
            ppt[0] = p2;
            ppt[1] = p1;
        }
    }

    /// tetgen.cxx:18440 (1.6.1). `p1`, `p2`, `p3` sorted by their point marks.
    pub fn sort_3pts(&self, p1: Point, p2: Point, p3: Point, ppt: &mut [Point; 3]) {
        let i1 = self.pointmark(p1);
        let i2 = self.pointmark(p2);
        let i3 = self.pointmark(p3);

        if i1 < i2 {
            if i1 < i3 {
                ppt[0] = p1;
                if i2 < i3 {
                    ppt[1] = p2;
                    ppt[2] = p3;
                } else {
                    ppt[1] = p3;
                    ppt[2] = p2;
                }
            } else {
                ppt[0] = p3;
                ppt[1] = p1;
                ppt[2] = p2;
            }
        } else {
            // i1 > i2
            if i2 < i3 {
                ppt[0] = p2;
                if i1 < i3 {
                    ppt[1] = p1;
                    ppt[2] = p3;
                } else {
                    ppt[1] = p3;
                    ppt[2] = p1;
                }
            } else {
                ppt[0] = p3;
                ppt[1] = p2;
                ppt[2] = p1;
            }
        }
    }

    /// tetgen.cxx:18487 (1.6.1). Are `left`, `mid`, `right` nearly collinear (the angle at `mid` above
    /// `collinear_ang_tol`)?
    pub fn is_collinear_at(&self, mid: Point, left: Point, right: Point) -> bool {
        let (m, l, r) = (self.pt(mid), self.pt(left), self.pt(right));
        let v1 = [l[0] - m[0], l[1] - m[1], l[2] - m[2]];
        let v2 = [r[0] - m[0], r[1] - m[1], r[2] - m[2]];

        let l1 = (v1[0] * v1[0] + v1[1] * v1[1] + v1[2] * v1[2]).sqrt();
        let l2 = (v2[0] * v2[0] + v2[1] * v2[1] + v2[2] * v2[2]).sqrt();
        let d = v1[0] * v2[0] + v1[1] * v2[1] + v1[2] * v2[2];

        let cos_ang = d / (l1 * l2);
        cos_ang < self.cos_collinear_ang_tol
    }

    /// tetgen.cxx:18513 (1.6.1). Are `p1` and `p2` on one (input) segment?
    pub fn is_segment(&self, p1: Point, p2: Point) -> bool {
        if self.pointtype(p1) == RIDGEVERTEX {
            if self.pointtype(p2) == RIDGEVERTEX {
                // Check if p2 is connect to p1.
                let idx = self.pointmark(p1) as usize;
                for i in self.idx_segment_ridge_vertex_list[idx]..self.idx_segment_ridge_vertex_list[idx + 1] {
                    if self.segment_ridge_vertex_list[i as usize] == p2 {
                        return true;
                    }
                }
            } else if self.pointtype(p2) == FREESEGVERTEX {
                // Check if the segment contains p2 has one if its endpoints be p1.
                let parsentseg = sdecode(self.point2sh(p2));
                let segidx = self.getfacetindex(parsentseg) as usize;
                if (self.segmentendpointslist[segidx * 2] == p1) || (self.segmentendpointslist[segidx * 2 + 1] == p1) {
                    return true;
                }
            }
        } else {
            if self.pointtype(p1) == FREESEGVERTEX {
                if self.pointtype(p2) == RIDGEVERTEX {
                    let parsentseg = sdecode(self.point2sh(p1));
                    let segidx = self.getfacetindex(parsentseg) as usize;
                    if (self.segmentendpointslist[segidx * 2] == p2) || (self.segmentendpointslist[segidx * 2 + 1] == p2) {
                        return true;
                    }
                } else if self.pointtype(p2) == FREESEGVERTEX {
                    let parsentseg1 = sdecode(self.point2sh(p1));
                    let parsentseg2 = sdecode(self.point2sh(p2));
                    let segidx1 = self.getfacetindex(parsentseg1);
                    let segidx2 = self.getfacetindex(parsentseg2);
                    if segidx1 == segidx2 {
                        return true;
                    }
                }
            }
        }

        false
    }

    /// tetgen.cxx:18580 (1.6.1). Validate a 2-3 flip of the face `checktet` = (a,b,c) with the new edge (d,e): it
    /// must not create a (nearly) degenerate face on one segment or on two nearly collinear segments. `f44 > 0`: the
    /// first 2-3 flip of a 4-4 flip.
    pub fn valid_constrained_f23(&mut self, mut checktet: TriFace, pd: Point, pe: Point, f44: i32) -> bool {
        if self.b.flip_valid_angles != 0 {
            if (pd != DUMMYPOINT) && (pe != DUMMYPOINT) {
                let mut costheta: Real;
                for _k in 0..3 {
                    let checkpt = self.org(checktet);
                    if checkpt != DUMMYPOINT {
                        costheta = self.cos_interiorangle(&self.pt(checkpt), &self.pt(pe), &self.pt(pd));
                        if costheta < self.cos_flip_valid_ang_tol {
                            // > 179.97
                            return false;
                        }
                    }
                    enextself(&mut checktet);
                } // k

                for k in 0..3 {
                    if (f44 > 0) && (k == 0) {
                        // It is the first 2-3 flip of a 4-4 flip, skip the edge [a,b].
                        enextself(&mut checktet);
                        continue;
                    }
                    let pa = self.org(checktet);
                    let pb = self.dest(checktet);
                    if (pa != DUMMYPOINT) && (pb != DUMMYPOINT) {
                        // Calculate the interior dihedral angle at edge [a,b].
                        costheta = self.cos_facedihedral(pa, pb, pe, pd);
                        if costheta < self.cos_flip_valid_dihed_ang_tol {
                            // > 179.97 degree
                            return false;
                        }
                    }
                    enextself(&mut checktet);
                }
            } // if ((pd != dummypoint) && (pe != dummypoint))
        } // if (b->flip_valid_angles)

        let mut validflag = true;
        let mut spintet: TriFace;
        let mut checkseg1: Face;
        let mut checkseg2: Face;
        let mut checkpt: Point;

        for _k in 0..3 {
            checkpt = self.org(checktet);
            spintet = esym(checktet);
            enextself(&mut spintet); // [x, d], x = a,b,c
            checkseg1 = self.tsspivot1(spintet);
            let mut isseg = checkseg1.sh != NULL;
            if !isseg && self.boundary_recovery_flag != 0 {
                isseg = self.is_segment(checkpt, pd);
            }
            if isseg {
                spintet = self.fsym(checktet);
                esymself(&mut spintet);
                eprevself(&mut spintet);
                checkseg2 = self.tsspivot1(spintet);
                isseg = checkseg2.sh != NULL;
                if !isseg && self.boundary_recovery_flag != 0 {
                    isseg = self.is_segment(checkpt, pe);
                }
                if isseg {
                    if self.pointtype(checkpt) == FREESEGVERTEX {
                        // In this case, the two subsegments (checkseg1, checkseg2)
                        //   must belong to the same segment, do not flip.
                        validflag = false;
                        break;
                    } else {
                        // Check if three vertices are nearly collinear. The middle
                        //   vertex is checkpt.
                        if (checkpt != DUMMYPOINT) && (pe != DUMMYPOINT) && (pd != DUMMYPOINT) {
                            if self.is_collinear_at(checkpt, pe, pd) {
                                validflag = false;
                                break;
                            }
                        }
                    }
                } // if (isseg)
            } // if (isseg)
            enextself(&mut checktet);
        } // k

        validflag
    }

    /// tetgen.cxx:18688 (1.6.1). Validate a 3-2 flip at the edge (a,b) of `abtets[0..3]`: the new face (c,d,e) must
    /// not be a (nearly) degenerate face on one segment.
    pub fn valid_constrained_f32(&mut self, abtets: &[TriFace], _pa: Point, _pb: Point) -> bool {
        if self.b.flip_valid_angles != 0 {
            // Make sure that the new face (c,d,e) is not nearly a line.
            let pc = self.apex(abtets[0]);
            let pd = self.apex(abtets[1]);
            let pe = self.apex(abtets[2]);
            let costheta = self.cos_interiorangle(&self.pt(pc), &self.pt(pd), &self.pt(pe));
            if costheta < self.cos_flip_valid_ang_tol {
                // > 179.97
                return false;
            }
        } // if (b->flip_valid_angles)

        let mut validflag = true; // default.

        let mut spintet: TriFace;
        let mut checksegs = [Face::default(); 3]; // edges: [c,d], [d,e], and [e,c]
        let mut chkpt: Point;
        let mut leftpt: Point;
        let mut rightpt: Point;

        // Check edges [c,d], [d,e], and [e,c]
        for k in 0..3 {
            // [a,b,c], [a,b,d], [a,b,e]
            spintet = enext(abtets[k]);
            esymself(&mut spintet);
            eprevself(&mut spintet); // [c,d], [d,e], and [e,c]
            checksegs[k] = self.tsspivot1(spintet);
            // Ignore a temporaray segment (used in recoversubfaces()).
            if checksegs[k].sh != NULL {
                if self.smarktest2ed(checksegs[k]) {
                    checksegs[k].sh = NULL;
                }
            }
        } // k

        for k in 0..3 {
            chkpt = self.apex(abtets[k]); // pc
            leftpt = self.apex(abtets[(k + 2) % 3]); // pe
            rightpt = self.apex(abtets[(k + 1) % 3]); // pd
            let mut isseg = checksegs[k].sh != NULL; // [c,d]
            if !isseg && self.boundary_recovery_flag != 0 {
                isseg = self.is_segment(chkpt, rightpt);
            }
            if isseg {
                isseg = checksegs[(k + 2) % 3].sh != NULL; // [e,c]
                if !isseg && self.boundary_recovery_flag != 0 {
                    isseg = self.is_segment(chkpt, leftpt);
                }
                if isseg {
                    if self.pointtype(chkpt) == FREESEGVERTEX {
                        validflag = false;
                        break;
                    } else {
                        if (chkpt != DUMMYPOINT) && (leftpt != DUMMYPOINT) && (rightpt != DUMMYPOINT) {
                            if self.is_collinear_at(chkpt, leftpt, rightpt) {
                                validflag = false;
                                break;
                            }
                        }
                    }
                }
            }
        } // k

        validflag
    }

    /// tetgen.cxx:18768 (1.6.1)
    ///
    /// A call back function for boundary recovery. 'fliptype' indicates which elementary flip
    /// will be performed: 1 : 2-to-3, and 2 : 3-to-2. 'pa, ..., pe' are the vertices involved
    /// in this flip, where `[a,b,c]` is the flip face, and `[d,e]` is the flip edge. NOTE: 'pc' may
    /// be 'dummypoint', other points must not be 'dummypoint'.
    #[allow(clippy::too_many_arguments)]
    pub fn checkflipeligibility(&mut self, fliptype: i32, pa: Point, pb: Point, pc: Point, pd: Point, pe: Point, level: i32, edgepivot: i32, fc: &mut FlipConstraints) -> i32 {
        let mut tmppts: [Point; 3] = [NULL; 3];
        let mut dir: InterResult;
        let mut types: [i32; 2] = [0; 2];
        let mut poss: [i32; 4] = [0; 4];
        let mut intflag: i32;
        let mut rejflag: i32 = 0;
        let mut i: i32;

        if fc.seg[0] != NULL {
            // A constraining edge is given (e.g., for edge recovery).
            if fliptype == 1 {
                // A 2-to-3 flip: [a,b,c] => [e,d,a], [e,d,b], [e,d,c].
                tmppts[0] = pa;
                tmppts[1] = pb;
                tmppts[2] = pc;
                i = 0;
                while i < 3 && rejflag == 0 {
                    if tmppts[i as usize] != DUMMYPOINT {
                        // Test if the face [e,d,#] intersects the edge.
                        intflag = self.tri_edge_test(pe, pd, tmppts[i as usize], fc.seg[0], fc.seg[1], NULL, 1, &mut types, &mut poss);
                        if intflag == 2 {
                            // They intersect at a single point.
                            dir = types[0];
                            if dir == ACROSSFACE {
                                // The interior of [e,d,#] intersect the segment.
                                rejflag = 1;
                            } else if dir == ACROSSEDGE {
                                if poss[0] == 0 {
                                    // The interior of [e,d] intersect the segment.
                                    // Since [e,d] is the newly created edge. Reject this flip.
                                    rejflag = 1;
                                }
                            } else {
                                if (dir == ACROSSVERT) || (dir == TOUCHEDGE) || (dir == TOUCHFACE) {
                                    // should be a self-intersection.
                                    rejflag = 1;
                                }
                            } // dir
                        } else if intflag == 4 {
                            // They may intersect at either a point or a line segment.
                            dir = types[0];
                            if dir == ACROSSEDGE {
                                if poss[0] == 0 {
                                    // The interior of [e,d] intersect the segment.
                                    // Since [e,d] is the newly created edge. Reject this flip.
                                    rejflag = 1;
                                }
                            } else if dir == ACROSSFACE {
                                //assert(0); // This should be not possible.
                                terminatetetgen(2);
                            } else {
                                if (dir == ACROSSVERT) || (dir == TOUCHEDGE) || (dir == TOUCHFACE) {
                                    // This should be caused by a self-intersection.
                                    rejflag = 1; // Do not flip.
                                }
                            }
                        }
                    } // if (tmppts[0] != dummypoint)
                    i += 1;
                } // i
            } else if fliptype == 2 {
                // A 3-to-2 flip: [e,d,a], [e,d,b], [e,d,c] => [a,b,c]
                if pc != DUMMYPOINT {
                    // Check if the new face [a,b,c] intersect the edge in its interior.
                    intflag = self.tri_edge_test(pa, pb, pc, fc.seg[0], fc.seg[1], NULL, 1, &mut types, &mut poss);
                    if intflag == 2 {
                        // They intersect at a single point.
                        dir = types[0];
                        if dir == ACROSSFACE {
                            // The interior of [a,b,c] intersect the segment.
                            rejflag = 1; // Do not flip.
                        }
                    } else if intflag == 4 {
                        // [a,b,c] is coplanar with the edge.
                        dir = types[0];
                        if dir == ACROSSEDGE {
                            // The boundary of [a,b,c] intersect the segment.
                            rejflag = 1; // Do not flip.
                        }
                    }
                } // if (pc != dummypoint)
            }
        } // if (fc->seg[0] != NULL)

        if (fc.fac[0] != NULL) && rejflag == 0 {
            // A constraining face is given (e.g., for face recovery).
            if fliptype == 1 {
                // A 2-to-3 flip.
                // Test if the new edge [e,d] intersects the face.
                intflag = self.tri_edge_test(fc.fac[0], fc.fac[1], fc.fac[2], pe, pd, NULL, 1, &mut types, &mut poss);
                if intflag == 2 {
                    // They intersect at a single point.
                    dir = types[0];
                    if dir == ACROSSFACE {
                        rejflag = 1;
                    } else if dir == ACROSSEDGE {
                        rejflag = 1;
                    }
                } else if intflag == 4 {
                    // The edge [e,d] is coplanar with the face.
                    // There may be two intersections.
                    i = 0;
                    while i < 2 && rejflag == 0 {
                        dir = types[i as usize];
                        if dir == ACROSSFACE {
                            rejflag = 1;
                        } else if dir == ACROSSEDGE {
                            rejflag = 1;
                        }
                        i += 1;
                    }
                }
            } // if (fliptype == 1)
        } // if (fc->fac[0] != NULL)

        if (fc.remvert != NULL) && rejflag == 0 {
            // The vertex is going to be removed. Do not create a new edge which
            //   contains this vertex.
            if fliptype == 1 {
                // A 2-to-3 flip.
                if (pd == fc.remvert) || (pe == fc.remvert) {
                    rejflag = 1;
                }
            }
        }

        if fc.remove_large_angle != 0 && rejflag == 0 {
            // Remove a large dihedral angle. Do not create a new small angle.
            let mut bf = BadFace::default(); // used by get_tetqual(...)
            let mut cosmaxd: Real;
            let mut diff: Real;
            // `get_tetqual(...)`, then the change of the largest dihedral angle (0.0: no improvement).
            macro_rules! qual_diff {
                ($p1:expr, $p2:expr, $p3:expr, $p4:expr) => {{
                    // (Cached: `qual_memo`. Only `cent[0]` and `key` of `bf` are read below.)
                    let k = [$p1, $p2, $p3, $p4];
                    let ok = match self.qual_memo.get(&k) {
                        Some((ok, c, a)) => {
                            bf.cent[0] = c;
                            bf.key = a;
                            ok
                        }
                        None => {
                            let ok = self.get_tetqual4($p1, $p2, $p3, $p4, &mut bf);
                            self.qual_memo.put(k, ok, bf.cent[0], bf.key);
                            ok
                        }
                    };
                    if ok {
                        cosmaxd = bf.cent[0];
                        diff = cosmaxd - fc.cosdihed_in;
                        if (diff / fc.cosdihed_in).abs() < self.b.epsilon {
                            diff = 0.0; // Rounding.
                        }
                    } else {
                        cosmaxd = 0.0;
                        diff = 0.0; // no improve.
                    }
                }};
            }
            if fliptype == 1 {
                // We assume that neither 'a' nor 'b' is dummypoint.
                // A 2-to-3 flip: [a,b,c] => [e,d,a], [e,d,b], [e,d,c].
                // The new tet [e,d,a,b] will be flipped later. Only two new tets:
                //   [e,d,b,c] and [e,d,c,a] need to be checked.
                if (pc != DUMMYPOINT) && (pe != DUMMYPOINT) && (pd != DUMMYPOINT) {
                    let mut min_cosmaxd: Real = 1.0;
                    let mut max_asp: Real = 0.0; // record the worst quality.
                    // Get the largest dihedral angle of [e,d,b,c].
                    qual_diff!(pe, pd, pb, pc);
                    if diff <= 0.0 {
                        //if (cosmaxd <= fc->cosdihed_in) {
                        rejflag = 1;
                    } else {
                        // Record the largest new angle.
                        min_cosmaxd = if min_cosmaxd < cosmaxd { min_cosmaxd } else { cosmaxd };
                        max_asp = if max_asp > bf.key { max_asp } else { bf.key };
                        // Get the largest dihedral angle of [e,d,c,a].
                        qual_diff!(pe, pd, pc, pa);
                        if diff <= 0.0 {
                            //if (cosmaxd <= fc->cosdihed_in) {
                            rejflag = 1;
                        } else {
                            // Record the largest new angle.
                            min_cosmaxd = if min_cosmaxd < cosmaxd { min_cosmaxd } else { cosmaxd };
                            max_asp = if max_asp > bf.key { max_asp } else { bf.key };
                            // save the worst quality.
                            fc.cosdihed_out = if fc.cosdihed_out < min_cosmaxd { fc.cosdihed_out } else { min_cosmaxd };
                            fc.max_asp_out = if fc.max_asp_out > max_asp { fc.max_asp_out } else { max_asp };
                        }
                    }
                } // if (pc != dummypoint && ...)
            } else if fliptype == 2 {
                // A 3-to-2 flip: [e,d,a], [e,d,b], [e,d,c] => [a,b,c]
                // We assume that neither 'e' nor 'd' is dummypoint.
                if level == 0 {
                    // Both new tets [a,b,c,d] and [b,a,c,e] are new tets.
                    if (pa != DUMMYPOINT) && (pb != DUMMYPOINT) && (pc != DUMMYPOINT) {
                        let mut min_cosmaxd: Real = 1.0;
                        let mut max_asp: Real = 0.0; // record the worst quality.
                        // Get the largest dihedral angle of [a,b,c,d].
                        qual_diff!(pa, pb, pc, pd);
                        if diff <= 0.0 {
                            //if (cosmaxd <= fc->cosdihed_in) {
                            rejflag = 1;
                        } else {
                            // Record the largest new angle.
                            min_cosmaxd = if min_cosmaxd < cosmaxd { min_cosmaxd } else { cosmaxd };
                            max_asp = if max_asp > bf.key { max_asp } else { bf.key };
                            // Get the largest dihedral angle of [b,a,c,e].
                            qual_diff!(pb, pa, pc, pe);
                            if diff <= 0.0 {
                                //if (cosmaxd <= fc->cosdihed_in) {
                                rejflag = 1;
                            } else {
                                // Record the largest new angle.
                                min_cosmaxd = if min_cosmaxd < cosmaxd { min_cosmaxd } else { cosmaxd };
                                max_asp = if max_asp > bf.key { max_asp } else { bf.key };
                                // save the worst quality.
                                fc.cosdihed_out = if fc.cosdihed_out < min_cosmaxd { fc.cosdihed_out } else { min_cosmaxd };
                                fc.max_asp_out = if fc.max_asp_out > max_asp { fc.max_asp_out } else { max_asp };
                            }
                        }
                    }
                } else {
                    // level > 0
                    if edgepivot == 1 {
                        // The new tet [a,b,c,d] will be flipped. Only check [b,a,c,e].
                        if (pa != DUMMYPOINT) && (pb != DUMMYPOINT) && (pc != DUMMYPOINT) {
                            // Get the largest dihedral angle of [b,a,c,e].
                            qual_diff!(pb, pa, pc, pe);
                            if diff <= 0.0 {
                                //if (cosmaxd <= fc->cosdihed_in) {
                                rejflag = 1;
                            } else {
                                // Record the largest new angle.
                                // save the worst quality.
                                fc.cosdihed_out = if fc.cosdihed_out < cosmaxd { fc.cosdihed_out } else { cosmaxd };
                                fc.max_asp_out = if fc.max_asp_out > bf.key { fc.max_asp_out } else { bf.key };
                            }
                        }
                    } else {
                        // The new tet [b,a,c,e] will be flipped. Only check [a,b,c,d].
                        if (pa != DUMMYPOINT) && (pb != DUMMYPOINT) && (pc != DUMMYPOINT) {
                            // Get the largest dihedral angle of [b,a,c,e].
                            qual_diff!(pa, pb, pc, pd);
                            if diff <= 0.0 {
                                //if (cosmaxd <= fc->cosdihed_in) {
                                rejflag = 1;
                            } else {
                                // Record the largest new angle.
                                // save the worst quality.
                                fc.cosdihed_out = if fc.cosdihed_out < cosmaxd { fc.cosdihed_out } else { cosmaxd };
                                fc.max_asp_out = if fc.max_asp_out > bf.key { fc.max_asp_out } else { bf.key };
                            }
                        }
                    } // edgepivot
                } // level
            }
        } // if (fc->remove_large_angle && !rejflag)

        rejflag
    }

    /// tetgen.cxx:19050 (1.6.1)
    ///
    /// Attempt to remove an edge by flips. 'flipedge' is a non-convex or flat edge `[a,b,#,#]`.
    /// Returns 2 if the edge is removed, otherwise the current number (>= 3) of tets in the
    /// edge star (or 0 if the edge is a segment / the star is too large).
    pub fn removeedgebyflips(&mut self, flipedge: &mut TriFace, fc: &mut FlipConstraints) -> i32 {
        let mut spintet: TriFace;
        let mut n: i32;
        let nn: i32;
        let mut i: i32;

        if self.checksubsegflag != 0 {
            // Do not flip a segment.
            if self.issubseg(*flipedge) {
                if fc.collectencsegflag != 0 {
                    let checkseg = self.tsspivot1(*flipedge);
                    if !self.sinfected(checkseg) {
                        // Queue this segment in list.
                        self.sinfect(checkseg);
                        self.fl[CAVEENCSEGLIST].push(checkseg);
                    }
                }
                return 0;
            }
        }

        // Count the number of tets at edge [a,b].
        let mut subface_count = 0; // count the # of subfaces at this edge.
        n = 0;
        spintet = *flipedge;
        loop {
            if self.issubface(spintet) {
                subface_count += 1;
            }
            n += 1;
            self.fnextself(&mut spintet);
            if spintet.tet == flipedge.tet {
                break;
            }
        }
        if n < 3 {
            // It is only possible when the mesh contains inverted tetrahedra.
            terminatetetgen(2); // Report a bug
        }

        if fc.noflip_in_surface != 0 {
            if subface_count > 0 {
                return 0;
            }
        }

        if (self.b.flipstarsize > 0) && (n > self.b.flipstarsize) {
            // The star size exceeds the limit.
            return 0; // Do not flip it.
        }

        // Allocate spaces.
        let mut abtets = vec![TriFace::default(); n as usize];
        // Collect the tets at edge [a,b].
        spintet = *flipedge;
        i = 0;
        while i < n {
            abtets[i as usize] = spintet;
            self.setelemcounter(abtets[i as usize], 1);
            self.fnextself(&mut spintet);
            i += 1;
        }

        // Try to flip the edge (level = 0, edgepivot = 0).
        nn = self.flipnm(&mut abtets, n, 0, 0, fc);

        if nn > 2 {
            // Edge is not flipped. Unmarktest the remaining tets in Star(ab).
            i = 0;
            while i < nn {
                self.setelemcounter(abtets[i as usize], 0);
                i += 1;
            }
            // Restore the input edge (needed by Lawson's flip).
            *flipedge = abtets[0];
        }

        // Release the temporary allocated spaces.
        // NOTE: fc->unflip must be 0.
        let bakunflip = fc.unflip;
        fc.unflip = 0;
        self.flipnm_post(&mut abtets, n, nn, 0, fc);
        fc.unflip = bakunflip;

        drop(abtets);

        nn
    }

    /// tetgen.cxx:19147 (1.6.1)
    ///
    /// Remove a face by flips. Return 1 if the face is removed. Otherwise, return 0.
    /// ASSUMPTIONS: 'flipface' must not be a subface, nor a hull face.
    pub fn removefacebyflips(&mut self, flipface: &mut TriFace, fc: &mut FlipConstraints) -> i32 {
        let mut fliptets: [TriFace; 3] = [TriFace::default(); 3];
        let mut flipedge = TriFace::default();
        let pa: Point;
        let pb: Point;
        let pc: Point;
        let pd: Point;
        let pe: Point;
        let mut ori: Real;
        let mut reducflag: i32 = 0;

        fliptets[0] = *flipface;
        fliptets[1] = self.fsym(*flipface);
        pa = self.org(fliptets[0]);
        pb = self.dest(fliptets[0]);
        pc = self.apex(fliptets[0]);
        pd = self.oppo(fliptets[0]);
        pe = self.oppo(fliptets[1]);

        ori = self.orient3d(pa, pb, pd, pe);
        if ori > 0.0 {
            ori = self.orient3d(pb, pc, pd, pe);
            if ori > 0.0 {
                ori = self.orient3d(pc, pa, pd, pe);
                if ori > 0.0 {
                    // Found a 2-to-3 flip.
                    reducflag = 1;
                } else {
                    flipedge = eprev(*flipface); // [c,a]
                }
            } else {
                flipedge = enext(*flipface); // [b,c]
            }
        } else {
            flipedge = *flipface; // [a,b]
        }

        if reducflag != 0 {
            let checkface = fliptets[0];
            let f44 = 0; // not a 4-4 flip.
            if !self.valid_constrained_f23(checkface, pd, pe, f44) {
                return 0; //reducflag = 0;
            }
        }

        if reducflag != 0 {
            // A 2-to-3 flip is found.
            self.flip23(&mut fliptets, 0, fc);
            return 1;
        } else {
            // Try to flip the selected edge of this face.
            if self.removeedgebyflips(&mut flipedge, fc) == 2 {
                if self.b.verbose > 3 {
                    eprintln!("      Face is removed by removing an edge.");
                }
                return 1;
            }
        }

        // Face is not removed.
        0
    }

    /// tetgen.cxx:19223 (1.6.1)
    ///
    /// Recover an edge in current tetrahedralization. If the edge is recovered, 'searchtet'
    /// returns a tet containing the edge. If 'fullsearch' is set, it tries to flip any face or
    /// edge that intersects the recovering edge. Otherwise, only the face or edge which is
    /// visible by 'startpt' is tried. 'sedge' (EITHER a segment OR a subface that contains this
    /// edge) is used to report self-intersections (all TetGen callers pass a non-NULL 'sedge'); `idir` returns
    /// `SELF_INTERSECT` if one is found.
    #[allow(clippy::too_many_arguments)]
    pub fn recoveredgebyflips(&mut self, startpt: Point, endpt: Point, sedge: &mut Face, searchtet: &mut TriFace, fullsearch: i32, fc: &mut FlipConstraints, idir: &mut i32) -> i32 {
        let mut dir: InterResult;

        *idir = DISJOINT; // init.

        fc.seg[0] = startpt;
        fc.seg[1] = endpt;
        fc.checkflipeligibility = 1;

        // The mainloop of the edge reocvery.
        loop {
            // Loop I

            // Search the edge from 'startpt'.
            *searchtet = self.point2tetorg(startpt);
            dir = self.finddirection(searchtet, endpt);

            if dir == ACROSSVERT {
                if self.dest(*searchtet) == endpt {
                    return 1; // Edge is recovered.
                } else {
                    // if (sedge != NULL)
                    // It is a segment or a subedge (an edge of a facet).
                    // Check and report if there exists a self-intersection.
                    let intersect_flag;
                    let nearpt = self.dest(*searchtet);
                    let warn = self.b.quiet == 0 && self.b.nowarning == 0;
                    // (ivf.iloc == ONVERTEX: "exactly".)

                    if self.s(sedge.sh).v[2] == NULL {
                        // It is a segment.
                        if !self.issteinerpoint(nearpt) {
                            // It is an input point.
                            if warn {
                                let segidx = self.getfacetindex(*sedge) as usize;
                                let p1 = self.segmentendpointslist[segidx * 2];
                                let p2 = self.segmentendpointslist[segidx * 2 + 1];
                                let mut tmppt = NULL;
                                if self.is_segment(p1, nearpt) {
                                    tmppt = p1;
                                } else if self.is_segment(p2, nearpt) {
                                    tmppt = p2;
                                }
                                if tmppt != NULL {
                                    eprintln!("Warning:  Two line segments are exactly overlapping.");
                                    eprintln!("  1st: [{},{}].", self.pointmark(p1), self.pointmark(p2));
                                    eprintln!("  2nd: [{},{}].", self.pointmark(tmppt), self.pointmark(nearpt));
                                } else {
                                    eprintln!("Warning:  A vertex lies exactly on a line segment.");
                                    eprintln!("  1st: [{},{}].", self.pointmark(p1), self.pointmark(p2));
                                    eprintln!("  2nd: [{}].", self.pointmark(nearpt));
                                }
                            }
                            intersect_flag = true;
                        } else {
                            if self.pointtype(nearpt) == FREESEGVERTEX {
                                // Check if two segments are (nearly) intersecting.
                                let segidx = self.getfacetindex(*sedge);
                                let parsentseg = sdecode(self.point2sh(nearpt));
                                let segidx2 = self.getfacetindex(parsentseg);
                                if segidx2 != segidx {
                                    if warn {
                                        // -no -Q no -W
                                        let p1 = self.segmentendpointslist[segidx as usize * 2];
                                        let p2 = self.segmentendpointslist[segidx as usize * 2 + 1];
                                        let p3 = self.segmentendpointslist[segidx2 as usize * 2];
                                        let p4 = self.segmentendpointslist[segidx2 as usize * 2 + 1];
                                        eprintln!("Warning:  Two line segments are exactly crossing.");
                                        eprintln!("  1st: [{},{}].", self.pointmark(p1), self.pointmark(p2));
                                        eprintln!("  2nd: [{},{}].", self.pointmark(p3), self.pointmark(p4));
                                    }
                                    intersect_flag = true;
                                } else {
                                    terminatetetgen(2); // This should not be possible.
                                }
                            } else if self.pointtype(nearpt) == FREEFACETVERTEX {
                                // This case is very unlikely.
                                terminatetetgen(2); // to debug...
                            } else {
                                // other cases...
                                terminatetetgen(2); // to be checked.
                            }
                        }
                    } else {
                        // It is an edge of a facet.
                        if !self.issteinerpoint(nearpt) {
                            if warn {
                                // no "-Q -W"
                                let p1 = self.sorg(*sedge);
                                let p2 = self.sdest(*sedge);
                                let p3 = self.sapex(*sedge);
                                eprintln!("Warning:  A vertex lies on a facet.");
                                eprintln!("  vertex: [{}]", self.pointmark(nearpt));
                                eprintln!("  facet triangle: [{},{},{}], tag({}).", self.pointmark(p1), self.pointmark(p2), self.pointmark(p3), self.shellmark(*sedge));
                            }
                            intersect_flag = true;
                        } else {
                            // A Steiner point.
                            if self.pointtype(nearpt) == FREESEGVERTEX {
                                // A facet and a segment is intersecting.
                                if warn {
                                    eprintln!("Warning:  A facet and a segment intersect.");
                                    eprintln!("  ...");
                                }
                                intersect_flag = true;
                            } else if self.pointtype(nearpt) == FREEFACETVERTEX {
                                // Check if two facets are intersecting.
                                if warn {
                                    eprintln!("Warning:  Two facets intersect.");
                                    eprintln!("  ...");
                                }
                                intersect_flag = true;
                            } else {
                                // A FREEVOLVERTEX.
                                // This is not a real self-intersection.
                                terminatetetgen(2); // check this case.
                            }
                        }
                    }

                    if intersect_flag {
                        *idir = SELF_INTERSECT;
                    }
                    return 0;
                }
            } // if (dir == ACROSSVERT)

            // The edge is missing.

            // Try to remove the first intersecting face/edge.
            enextesymself(searchtet); // Go to the opposite face.

            if dir == ACROSSFACE {
                if self.checksubfaceflag != 0 {
                    if self.issubface(*searchtet) {
                        // if (sedge)
                        // A self-intersection is detected.
                        if self.b.quiet == 0 && self.b.nowarning == 0 {
                            let is_seg = self.s(sedge.sh).v[2] == NULL;
                            if is_seg {
                                let fac = self.tspivot(*searchtet);
                                let segidx = self.getfacetindex(*sedge) as usize;
                                let p1 = self.segmentendpointslist[segidx * 2];
                                let p2 = self.segmentendpointslist[segidx * 2 + 1];
                                eprintln!("Warning:  A segment and a facet exactly intersect.");
                                eprintln!("  seg  : [{},{}].", self.pointmark(p1), self.pointmark(p2));
                                eprintln!("  facet triangle: [{},{},{}] tag({}).", self.pointmark(self.sorg(fac)), self.pointmark(self.sdest(fac)), self.pointmark(self.sapex(fac)), self.shellmark(fac));
                            } else {
                                // It is a subedge of a facet.
                                let ppt = self.s(sedge.sh).v;
                                eprintln!("Warning:  Two facets exactly intersect.");
                                eprintln!("  1st facet triangle: [{},{},{}] tag({}).", self.pointmark(ppt[0]), self.pointmark(ppt[1]), self.pointmark(ppt[2]), self.shellmark(*sedge));
                                let fac = self.tspivot(*searchtet);
                                let ppt = self.s(fac.sh).v;
                                eprintln!("  2nd facet triangle: [{},{},{}] tag({}).", self.pointmark(ppt[0]), self.pointmark(ppt[1]), self.pointmark(ppt[2]), self.shellmark(fac));
                            }
                        }
                        *idir = SELF_INTERSECT;
                        return 0;
                    } // if (issubface(*searchtet))
                }
                // Try to flip a crossing face.
                if self.removefacebyflips(searchtet, fc) != 0 {
                    continue;
                }
            } else if dir == ACROSSEDGE {
                if self.checksubsegflag != 0 {
                    if self.issubseg(*searchtet) {
                        // if (sedge)
                        // A self-intersection is detected.
                        if self.b.quiet == 0 && self.b.nowarning == 0 {
                            // no -Q, -W
                            let is_seg = self.s(sedge.sh).v[2] == NULL;
                            if is_seg {
                                let seg = self.tsspivot1(*searchtet);
                                let segidx = self.getfacetindex(*sedge);
                                let segidx2 = self.getfacetindex(seg);
                                if segidx != segidx2 {
                                    let p1 = self.segmentendpointslist[segidx as usize * 2];
                                    let p2 = self.segmentendpointslist[segidx as usize * 2 + 1];
                                    let p3 = self.segmentendpointslist[segidx2 as usize * 2];
                                    let p4 = self.segmentendpointslist[segidx2 as usize * 2 + 1];
                                    eprintln!("Warning:  Two segments exactly intersect.");
                                    eprintln!("  1st seg  [{},{}] tag({}).", self.pointmark(p1), self.pointmark(p2), self.shellmark(*sedge));
                                    eprintln!("  2nd seg: [{},{}] tag({}).", self.pointmark(p3), self.pointmark(p4), self.shellmark(seg));
                                } else {
                                    terminatetetgen(2);
                                }
                            } else {
                                // It is a subedge of a facet.
                                let ppt = self.s(sedge.sh).v;
                                eprintln!("Warning:  A facet and a segment exactly intersect.");
                                eprintln!("  facet triangle: [{},{},{}] tag({}).", self.pointmark(ppt[0]), self.pointmark(ppt[1]), self.pointmark(ppt[2]), self.shellmark(*sedge));
                                let seg = self.tsspivot1(*searchtet);
                                let ppt = self.s(seg.sh).v;
                                eprintln!("  seg: [{},{}] tag({}).", self.pointmark(ppt[0]), self.pointmark(ppt[1]), self.shellmark(seg));
                            }
                        }
                        *idir = SELF_INTERSECT;
                        return 0;
                    }
                }
                // Try to flip an intersecting edge.
                if self.removeedgebyflips(searchtet, fc) == 2 {
                    continue;
                }
            } else {
                terminatetetgen(2); // report a bug
            }

            // The edge is missing.

            if fullsearch != 0 {
                // Try to flip one of the faces/edges which intersects the edge.
                let mut neightet = TriFace::default();
                let mut spintet: TriFace;
                let mut pa: Point;
                let mut pb: Point;
                let mut pc: Point;
                let mut pd: Point;
                let mut bakface = BadFace::default();
                let mut dir1: InterResult;
                let mut types: [i32; 2] = [0; 2];
                let mut poss: [i32; 4] = [0; 4];
                let mut pos: i32 = 0;
                let mut success: i32 = 0;
                let mut i: i32;
                let mut j: i32;

                // Loop through the sequence of intersecting faces/edges from
                //   'startpt' to 'endpt'.
                *searchtet = self.point2tetorg(startpt);
                dir = self.finddirection(searchtet, endpt);

                // Go to the face/edge intersecting the searching edge.
                enextesymself(searchtet); // Go to the opposite face.
                // This face/edge has been tried in previous step.

                'loop_ii: loop {
                    // Loop I-I

                    // Find the next intersecting face/edge.
                    self.fsymself(searchtet);
                    if dir == ACROSSFACE {
                        neightet = *searchtet;
                        j = (neightet.ver & 3) as i32; // j is the current face number.
                        i = j + 1;
                        while i < j + 4 {
                            neightet.ver = (i % 4) as usize;
                            pa = self.org(neightet);
                            pb = self.dest(neightet);
                            pc = self.apex(neightet);
                            pd = self.oppo(neightet); // The above point.
                            if self.tri_edge_test(pa, pb, pc, startpt, endpt, pd, 1, &mut types, &mut poss) != 0 {
                                dir = types[0];
                                pos = poss[0];
                                break;
                            } else {
                                dir = DISJOINT;
                                pos = 0;
                            }
                            i += 1;
                        } // i
                        // There must be an intersection face/edge.
                        if dir == DISJOINT {
                            terminatetetgen(2);
                        }
                    } else if dir == ACROSSEDGE {
                        loop {
                            // Loop I-I-I
                            // Check the two opposite faces (of the edge) in 'searchtet'.
                            i = 0;
                            while i < 2 {
                                if i == 0 {
                                    neightet = enextesym(*searchtet);
                                } else {
                                    neightet = eprevesym(*searchtet);
                                }
                                pa = self.org(neightet);
                                pb = self.dest(neightet);
                                pc = self.apex(neightet);
                                pd = self.oppo(neightet); // The above point.
                                if self.tri_edge_test(pa, pb, pc, startpt, endpt, pd, 1, &mut types, &mut poss) != 0 {
                                    dir = types[0];
                                    pos = poss[0];
                                    break; // for loop
                                } else {
                                    dir = DISJOINT;
                                    pos = 0;
                                }
                                i += 1;
                            } // i
                            if dir != DISJOINT {
                                // Find an intersection face/edge.
                                break; // Loop I-I-I
                            }
                            // No intersection. Rotate to the next tet at the edge.
                            self.fnextself(searchtet);
                        } // while (1) // Loop I-I-I
                    } else {
                        terminatetetgen(2); // Report a bug
                    }

                    // Adjust to the intersecting edge/vertex.
                    i = 0;
                    while i < pos {
                        enextself(&mut neightet);
                        i += 1;
                    }

                    if dir == SHAREVERT {
                        // Check if we have reached the 'endpt'.
                        pd = self.org(neightet);
                        if pd == endpt {
                            // Failed to recover the edge.
                            break 'loop_ii; // Loop I-I
                        } else {
                            return 0;
                        }
                    }

                    // The next to be flipped face/edge.
                    *searchtet = neightet;

                    // Bakup this face (tetrahedron).
                    bakface.forg = self.org(*searchtet);
                    bakface.fdest = self.dest(*searchtet);
                    bakface.fapex = self.apex(*searchtet);
                    bakface.foppo = self.oppo(*searchtet);

                    // Try to flip this intersecting face/edge.
                    if dir == ACROSSFACE {
                        if self.checksubfaceflag != 0 {
                            if self.issubface(*searchtet) {
                                return 0;
                            }
                        }
                        if self.removefacebyflips(searchtet, fc) != 0 {
                            success = 1;
                            break 'loop_ii; // Loop I-I
                        }
                    } else if dir == ACROSSEDGE {
                        if self.checksubsegflag != 0 {
                            if self.issubseg(*searchtet) {
                                return 0;
                            }
                        }
                        if self.removeedgebyflips(searchtet, fc) == 2 {
                            success = 1;
                            break 'loop_ii; // Loop I-I
                        }
                    } else if dir == ACROSSVERT {
                        return 0;
                    } else {
                        terminatetetgen(2);
                    }

                    // The face/edge is not flipped.
                    if (searchtet.tet == NULL) || (self.org(*searchtet) != bakface.forg) || (self.dest(*searchtet) != bakface.fdest) || (self.apex(*searchtet) != bakface.fapex) || (self.oppo(*searchtet) != bakface.foppo) {
                        // 'searchtet' was flipped. We must restore it.
                        *searchtet = self.point2tetorg(bakface.forg);
                        dir1 = self.finddirection(searchtet, bakface.fdest);
                        if dir1 == ACROSSVERT {
                            if self.dest(*searchtet) == bakface.fdest {
                                spintet = *searchtet;
                                loop {
                                    if self.apex(spintet) == bakface.fapex {
                                        // Found the face.
                                        *searchtet = spintet;
                                        break;
                                    }
                                    self.fnextself(&mut spintet);
                                    if spintet.tet == searchtet.tet {
                                        searchtet.tet = NULL;
                                        break; // Not find.
                                    }
                                } // while (1)
                                if searchtet.tet != NULL {
                                    if self.oppo(*searchtet) != bakface.foppo {
                                        self.fsymself(searchtet);
                                        if self.oppo(*searchtet) != bakface.foppo {
                                            // The original (intersecting) tet has been flipped.
                                            searchtet.tet = NULL;
                                            break 'loop_ii; // Not find.
                                        }
                                    }
                                }
                            } else {
                                searchtet.tet = NULL; // Not find.
                            }
                        } else {
                            searchtet.tet = NULL; // Not find.
                        }
                        if searchtet.tet == NULL {
                            success = 0; // This face/edge has been destroyed.
                            break 'loop_ii; // Loop I-I
                        }
                    }
                } // while (1) // Loop I-I

                if success != 0 {
                    // One of intersecting faces/edges is flipped.
                    continue;
                }
            } // if (fullsearch)

            // The edge is missing.
            break; // Loop I
        } // while (1) // Loop I

        0
    }

    /// tetgen.cxx:19667 (1.6.1). `abtets` has `n` entries.
    ///
    /// Insert a Steiner point in a Schoenhardt polyhedron. 'abtets' is an array of n tets which
    /// all share at the edge `[a,b]`: `[a,b,p0,p1]`, `[a,b,p1,p2]`, ..., `[a,b,p_(n-2),p_(n-1)]`, and
    /// the edge `[p0,p_(n-1)]` intersects all of the tets in 'abtets'.
    /// With `splitsliverflag` (1.6.1), the barycentre of a randomly picked tet of `abtets` is inserted instead.
    pub fn add_steinerpt_in_schoenhardtpoly(&mut self, abtets: &mut [TriFace], n: i32, splitsliverflag: i32, chkencflag: i32) -> i32 {
        let mut worktet: TriFace;
        let faketet1: TriFace;
        let faketet2: TriFace;
        let pc: Point;
        let pd: Point;
        let steinerpt: Point;
        let mut ivf = InsertVertexFlags::default();
        let mut opm = OptParameters::default();
        let mut vcd: [Real; 3] = [0.0; 3];
        let mut sampt: [Real; 3] = [0.0; 3];
        let mut smtpt: [Real; 3] = [0.0; 3];
        let mut maxminvol: Real = 0.0;
        let mut minvol: Real = 0.0;
        let mut ori: Real;
        let success: i32;
        let mut maxidx: i32 = 0;
        let mut it: i32;
        let mut i: i32;

        if splitsliverflag != 0 {
            // randomly pick a tet.
            let idx = (self.rand() % n) as usize;

            // Calulcate the barycenter of this tet.
            let pa = self.pt(self.org(abtets[idx]));
            let pb = self.pt(self.dest(abtets[idx]));
            let pc = self.pt(self.apex(abtets[idx]));
            let pd = self.pt(self.oppo(abtets[idx]));

            let steinerpt = self.makepoint(FREEVOLVERTEX);
            for i in 0..3 {
                self.pt_mut(steinerpt)[i] = (pa[i] + pb[i] + pc[i] + pd[i]) / 4.;
            }

            worktet = abtets[idx];
            ivf.iloc = OUTSIDE; // need point location.
            ivf.bowywat = 1;
            //ivf.lawson = 0;
            ivf.lawson = 2; // Do flips to recover Delaunayness.
            ivf.rejflag = 0;
            ivf.chkencflag = chkencflag;
            ivf.sloc = 0;
            ivf.sbowywat = 0;
            ivf.splitbdflag = 0;
            ivf.validflag = 1;
            ivf.respectbdflag = 1;
            ivf.assignmeshsize = self.b.metric;

            if self.insertpoint(steinerpt, &mut worktet, None, None, &mut ivf) != 0 {
                // The vertex has been inserted.
                if self.flipstack != 0 {
                    let mut fc = FlipConstraints::default();
                    self.recoverdelaunay(&mut fc);
                }
                self.st_volref_count += 1;
                if self.steinerleft > 0 {
                    self.steinerleft -= 1;
                }
                return 1;
            } else {
                // Not inserted.
                self.pointdealloc(steinerpt);
                return 0;
            }
        } // if (splitsliverflag)

        pc = self.apex(abtets[0]); // pc = p0
        pd = self.oppo(abtets[(n - 1) as usize]); // pd = p_(n-1)

        // Find an optimial point in edge [c,d]. It is visible by all outer faces
        //   of 'abtets', and it maxmizes the min volume.

        // initialize the list of 2n boundary faces.
        i = 0;
        while i < n {
            worktet = edestoppo(abtets[i as usize]); // [p_i,p_i+1,a]
            self.tl[CAVETETLIST].push(worktet);
            worktet = eorgoppo(abtets[i as usize]); // [p_i+1,p_i,b]
            self.tl[CAVETETLIST].push(worktet);
            i += 1;
        }

        let nsamp: i32 = 100; // `int N = 100;`
        let stepi: Real = 0.01;

        // Search the point along the edge [c,d].
        let pcc = self.pt(pc);
        let pdc = self.pt(pd);
        for i in 0..3 {
            vcd[i] = pdc[i] - pcc[i];
        }

        // Sample N points in edge [c,d].
        it = 1;
        while it < nsamp {
            for i in 0..3 {
                sampt[i] = pcc[i] + (stepi * (it as f64)) * vcd[i];
            }
            i = 0;
            while (i as usize) < self.tl[CAVETETLIST].len() {
                let parytet = self.tl[CAVETETLIST][i as usize];
                ori = self.orient3d_c(&self.pt(self.dest(parytet)), &self.pt(self.org(parytet)), &self.pt(self.apex(parytet)), &sampt);
                if i == 0 {
                    minvol = ori;
                } else {
                    if minvol > ori {
                        minvol = ori;
                    }
                }
                i += 1;
            } // i
            if it == 1 {
                maxminvol = minvol;
                maxidx = it;
            } else {
                if maxminvol < minvol {
                    maxminvol = minvol;
                    maxidx = it;
                }
            }
            it += 1;
        } // it

        if maxminvol <= 0.0 {
            self.tl[CAVETETLIST].clear();
            return 0;
        }

        for i in 0..3 {
            smtpt[i] = pcc[i] + (stepi * (maxidx as f64)) * vcd[i];
        }

        // Create two faked tets to hold the two non-existing boundary faces:
        //   [d,c,a] and [c,d,b].
        faketet1 = self.maketetrahedron();
        let a0 = self.org(abtets[0]);
        self.setvertices(faketet1, pd, pc, a0, DUMMYPOINT);
        self.tl[CAVETETLIST].push(faketet1);
        faketet2 = self.maketetrahedron();
        let b0 = self.dest(abtets[0]);
        self.setvertices(faketet2, pc, pd, b0, DUMMYPOINT);
        self.tl[CAVETETLIST].push(faketet2);

        // Point smooth options.
        opm.max_min_volume = 1;
        opm.numofsearchdirs = 20;
        opm.searchstep = 0.001;
        opm.maxiter = 100; // Limit the maximum iterations.
        opm.initval = 0.0; // Initial volume is zero.

        // Try to relocate the point into the inside of the polyhedron.
        success = self.smoothpoint_xyz(&mut smtpt, CAVETETLIST, 1, &mut opm);

        if success != 0 {
            while opm.smthiter == 100 {
                // It was relocated and the prescribed maximum iteration reached.
                // Try to increase the search stepsize.
                opm.searchstep *= 10.0;
                //opm.maxiter = 100; // Limit the maximum iterations.
                opm.initval = opm.imprval;
                opm.smthiter = 0; // Init.
                self.smoothpoint_xyz(&mut smtpt, CAVETETLIST, 1, &mut opm);
            }
        } // if (success)

        // Delete the two faked tets.
        self.tetrahedrondealloc(faketet1.tet);
        self.tetrahedrondealloc(faketet2.tet);

        self.tl[CAVETETLIST].clear();

        if success == 0 {
            return 0;
        }

        // Insert the Steiner point.
        steinerpt = self.makepoint(FREEVOLVERTEX);
        *self.pt_mut(steinerpt) = smtpt;

        // Insert the created Steiner point.
        i = 0;
        while i < n {
            self.infect(abtets[i as usize]);
            self.tl[CAVEOLDTETLIST].push(abtets[i as usize]);
            i += 1;
        }
        worktet = abtets[0]; // No need point location.
        ivf.iloc = INSTAR;
        ivf.chkencflag = chkencflag;
        ivf.assignmeshsize = self.b.metric;
        if ivf.assignmeshsize != 0 {
            // Search the tet containing 'steinerpt' for size interpolation.
            // locate(steinerpt, &(abtets[0])); worktet = abtets[0];
            // Not ported: -m
            terminatetetgen(2);
        }

        // Insert the new point into the tetrahedralization T.
        // Note that T is convex (nonconvex = 0).
        if self.insertpoint(steinerpt, &mut worktet, None, None, &mut ivf) != 0 {
            // The vertex has been inserted.
            self.st_volref_count += 1;
            if self.steinerleft > 0 {
                self.steinerleft -= 1;
            }
            1
        } else {
            // Not inserted.
            self.pointdealloc(steinerpt);
            0
        }
    }

    /// tetgen.cxx:19869 (1.6.1)
    ///
    /// Add a Steiner point inside a segment. `idir` returns `SELF_INTERSECT` if the segment nearly crosses another
    /// one and the collinear tolerance cannot be reduced.
    pub fn add_steinerpt_in_segment(&mut self, misseg: &mut Face, searchlevel: i32, idir: &mut i32) -> i32 {
        let mut searchtet: TriFace;
        let mut candseg = Face::default();
        let startpt: Point;
        let endpt: Point;
        let mut pc: Point;
        let mut pd: Point;
        let mut fc = FlipConstraints::default();
        let dir: InterResult;
        let mut p_: [Real; 3] = [0.0; 3]; // P
        let mut q_: [Real; 3] = [0.0; 3]; // Q
        let mut tp: Real;
        let mut tq: Real;
        let mut len: Real;
        let mut smlen: Real = 0.0;
        let mut split: Real;
        let mut split_q: Real = 0.0;
        let mut _success: i32;
        let mut i: i32;

        startpt = self.sorg(*misseg);
        endpt = self.sdest(*misseg);

        *idir = DISJOINT; // init.

        fc.seg[0] = startpt;
        fc.seg[1] = endpt;
        fc.checkflipeligibility = 1;
        fc.collectencsegflag = 1;

        searchtet = self.point2tetorg(startpt);
        dir = self.finddirection(&mut searchtet, endpt);
        if dir == ACROSSVERT {
            return 0;
        }

        // Try to flip the first intersecting face/edge.
        enextesymself(&mut searchtet); // Go to the opposite face.

        let bak_fliplinklevel = self.b.fliplinklevel;
        self.b.fliplinklevel = searchlevel;

        if dir == ACROSSFACE {
            // A face is intersected with the segment. Try to flip it.
            _success = self.removefacebyflips(&mut searchtet, &mut fc);
        } else if dir == ACROSSEDGE {
            // An edge is intersected with the segment. Try to flip it.
            _success = self.removeedgebyflips(&mut searchtet, &mut fc);
        }

        split = 0.0;
        i = 0;
        while (i as usize) < self.fl[CAVEENCSEGLIST].len() {
            let paryseg = self.fl[CAVEENCSEGLIST][i as usize];
            i += 1; // (the `i++` of the for loop; `continue` below goes to the next item)
            self.suninfect(paryseg);
            // Calculate the shortest edge between the two lines.
            pc = self.sorg(paryseg);
            pd = self.sdest(paryseg);
            tp = 0.0;
            tq = 0.0;
            if self.linelineint(&self.pt(startpt), &self.pt(endpt), &self.pt(pc), &self.pt(pd), &mut p_, &mut q_, &mut tp, &mut tq) != 0 {
                // Does the shortest edge lie between the two segments?
                // Round tp and tq.
                if (tp > 0.0) && (tq < 1.0) {
                    if tp < 0.5 {
                        if tp < (self.b.epsilon * 1e+3) {
                            tp = 0.0;
                        }
                    } else {
                        if (1.0 - tp) < (self.b.epsilon * 1e+3) {
                            tp = 1.0;
                        }
                    }
                }
                if (tp <= 0.0) || (tp >= 1.0) {
                    continue;
                }
                if (tq > 0.0) && (tq < 1.0) {
                    if tq < 0.5 {
                        if tq < (self.b.epsilon * 1e+3) {
                            tq = 0.0;
                        }
                    } else {
                        if (1.0 - tq) < (self.b.epsilon * 1e+3) {
                            tq = 1.0;
                        }
                    }
                }
                if (tq <= 0.0) || (tq >= 1.0) {
                    continue;
                }
                // It is a valid shortest edge. Calculate its length.
                len = distance(&p_, &q_);
                if split == 0.0 {
                    smlen = len;
                    split = tp;
                    split_q = tq;
                    candseg = paryseg;
                } else {
                    if len < smlen {
                        smlen = len;
                        split = tp;
                        split_q = tq;
                        candseg = paryseg;
                    }
                }
            }
        }

        self.fl[CAVEENCSEGLIST].clear();
        self.b.fliplinklevel = bak_fliplinklevel;

        if split == 0.0 {
            // Found no crossing segment.
            return 0;
        }

        let mut splitsh = Face::default();
        let mut splitseg = Face::default();
        let steinerpt: Point;
        let mut ivf = InsertVertexFlags::default();

        let sp = self.pt(startpt);
        let ep = self.pt(endpt);
        if self.b.addsteiner_algo == 1 {
            // Split the segment at the closest point to a near segment.
            steinerpt = self.makepoint(FREESEGVERTEX);
            for i in 0..3 {
                self.pt_mut(steinerpt)[i] = sp[i] + split * (ep[i] - sp[i]);
            }
        } else {
            // b->addsteiner_algo == 2
            for i in 0..3 {
                p_[i] = sp[i] + split * (ep[i] - sp[i]);
            }
            pc = self.sorg(candseg);
            pd = self.sdest(candseg);
            let pcc = self.pt(pc);
            let pdc = self.pt(pd);
            for i in 0..3 {
                q_[i] = pcc[i] + split_q * (pdc[i] - pcc[i]);
            }
            steinerpt = self.makepoint(FREEVOLVERTEX);
            for i in 0..3 {
                self.pt_mut(steinerpt)[i] = 0.5 * (p_[i] + q_[i]);
            }
        }

        // Check if the two segments are nearly crossing each other.
        pc = self.sorg(candseg);
        pd = self.sdest(candseg);
        if self.is_collinear_at(steinerpt, pc, pd) {
            // -p///#, default 179.9 degree
            if self.b.quiet == 0 && self.b.nowarning == 0 {
                // no -Q, -W
                let segidx = self.getfacetindex(*misseg) as usize;
                let p1 = self.segmentendpointslist[segidx * 2];
                let p2 = self.segmentendpointslist[segidx * 2 + 1];
                let segidx2 = self.getfacetindex(candseg) as usize;
                let p3 = self.segmentendpointslist[segidx2 * 2];
                let p4 = self.segmentendpointslist[segidx2 * 2 + 1];
                eprintln!("Warning:  Two line segments are almost crossing.");
                eprintln!("  1st: [{},{}].", self.pointmark(p1), self.pointmark(p2));
                eprintln!("  2nd: [{},{}].", self.pointmark(p3), self.pointmark(p4));
            }

            // calculate a new angle tolerance.
            let collinear_ang = self.interiorangle(&self.pt(steinerpt), &self.pt(pc), &self.pt(pd), None) / PI * 180.;
            let ang_diff = collinear_ang - self.b.collinear_ang_tol;
            let new_ang_tol = collinear_ang + ang_diff / 180.;

            if new_ang_tol < 180.0 {
                // no -Q, -W
                // Reduce the angle tolerance to detect collinear event.
                if self.b.quiet == 0 && self.b.nowarning == 0 {
                    eprintln!("  Reducing collinear tolerance from {} to {} degree.", fmt_g(self.b.collinear_ang_tol, 6), fmt_g(new_ang_tol, 6));
                }
                self.b.collinear_ang_tol = new_ang_tol;
                self.cos_collinear_ang_tol = (self.b.collinear_ang_tol / 180.0 * PI).cos();
            } else {
                // Report a self-intersection event due to epsilon.
                if self.b.quiet == 0 && self.b.nowarning == 0 {
                    // no -Q, -W
                    eprintln!("  Cannot reduce the current collinear tolerance (={} degree).", fmt_g(self.b.collinear_ang_tol, 6));
                }
                *idir = SELF_INTERSECT;
                self.pointdealloc(steinerpt);
                return 0;
            }
        }

        // We need to locate the point. Start searching from 'searchtet'.
        if split < 0.5 {
            searchtet = self.point2tetorg(startpt);
        } else {
            searchtet = self.point2tetorg(endpt);
        }
        if self.b.addsteiner_algo == 1 {
            splitseg = *misseg;
            splitsh = self.spivot(*misseg);
            // for create_a_shorter_edge().
            self.setpoint2sh(steinerpt, sencode(*misseg));
        } else {
            splitsh.sh = NULL;
            splitseg.sh = NULL;
        }
        ivf.iloc = OUTSIDE;
        ivf.bowywat = 1;
        //ivf.lawson = 0;
        ivf.lawson = 2; // Do flips to recover Delaunayness.
        ivf.rejflag = 0;
        ivf.chkencflag = 0;
        ivf.sloc = ONEDGE;
        ivf.sbowywat = 1; // split surface mesh separately, new subsegments are
        //   pushed into "subsegstack".
        ivf.splitbdflag = 0;
        ivf.validflag = 1;
        ivf.respectbdflag = 1;
        ivf.assignmeshsize = self.b.metric;

        if self.insertpoint(steinerpt, &mut searchtet, Some(&mut splitsh), Some(&mut splitseg), &mut ivf) != 0 {
            if self.flipstack != 0 {
                let mut fc = FlipConstraints::default();
                self.recoverdelaunay(&mut fc);
            }
        } else {
            self.pointdealloc(steinerpt);
            return 0;
        }

        if self.b.addsteiner_algo == 1 {
            // Save this Steiner point (for removal).
            //   Re-use the array 'subvertstack'.
            self.pl[SUBVERTSTACK].push(steinerpt);
            self.st_segref_count += 1;
        } else {
            // b->addsteiner_algo == 2
            // Queue the segment for recovery.
            self.fl[SUBSEGSTACK].push(*misseg);
            self.st_volref_count += 1;
        }
        if self.steinerleft > 0 {
            self.steinerleft -= 1;
        }

        1
    }

    /// Prints the warning of a segment `[p1, p2]` that (nearly, `iloc == NEARVERTEX`) contains the input vertex
    /// `nearpt` (one of the reports of `add_steinerpt_to_recover_edge()`).
    fn report_seg_vertex(&self, p1: Point, p2: Point, nearpt: Point, iloc: i32) {
        let how = if iloc == NEARVERTEX { "nearly" } else { "exactly" };
        let mut tmppt = NULL;
        if self.is_segment(p1, nearpt) {
            tmppt = p1;
        } else if self.is_segment(p2, nearpt) {
            tmppt = p2;
        }
        if tmppt != NULL {
            eprintln!("Warning:  Two line segments are {how} overlapping.");
            eprintln!("  1st: [{},{}].", self.pointmark(p1), self.pointmark(p2));
            eprintln!("  2nd: [{},{}].", self.pointmark(tmppt), self.pointmark(nearpt));
        } else {
            eprintln!("Warning:  A vertex lies {how} on a line segment.");
            eprintln!("  segment: [{},{}].", self.pointmark(p1), self.pointmark(p2));
            eprintln!("  vertex : [{}].", self.pointmark(nearpt));
        }
    }

    /// tetgen.cxx:20113 (1.6.1)
    ///
    /// Add a Steiner point for recovering the edge `[startpt, endpt]` (the segment `misseg` if given). Without
    /// `splitsegflag` the Steiner point goes in the volume near the edge (`splitsliverflag`: see
    /// `add_steinerpt_in_schoenhardtpoly`); with it the segment is split. `idir` returns `SELF_INTERSECT` if a
    /// self-intersection is detected.
    #[allow(clippy::too_many_arguments)]
    pub fn add_steinerpt_to_recover_edge(&mut self, mut startpt: Point, mut endpt: Point, mut misseg: Option<&mut Face>, splitsegflag: i32, splitsliverflag: i32, idir: &mut i32) -> bool {
        let mut searchtet: TriFace;
        let mut spintet: TriFace;
        let mut splitsh: Face;
        let mut pa: Point;
        let mut pb: Point;
        let pd: Point;
        let steinerpt: Point;
        let mut dir: InterResult;
        let mut ivf = InsertVertexFlags::default();
        let mut types: [i32; 2] = [0; 2];
        let mut poss: [i32; 4] = [0; 4];
        let mut n: i32;
        let mut endi: i32;
        let mut success: i32;
        let mut i: i32;

        *idir = DISJOINT;

        if let Some(ms) = misseg.as_deref_mut() {
            startpt = self.sorg(*ms);
            if self.pointtype(startpt) == FREESEGVERTEX {
                sesymself(ms);
                startpt = self.sorg(*ms);
            }
            endpt = self.sdest(*ms);
        }

        searchtet = self.point2tetorg(startpt);
        dir = self.finddirection(&mut searchtet, endpt);

        if dir == ACROSSVERT {
            if self.dest(searchtet) == endpt {
                // This edge exists.
                if let Some(ms) = misseg.as_deref() {
                    // Add the missing segment back to the recovering list.
                    self.fl[SUBSEGSTACK].push(*ms);
                }
                return true;
            } else {
                // This edge crosses a vertex (not endpt).
                let mut intersect_flag = false; // return
                if let Some(ms) = misseg.as_deref() {
                    // Check whether there exists a self-intersection.
                    let nearpt = self.dest(searchtet);
                    ivf.iloc = ONVERTEX;
                    let segidx = self.getfacetindex(*ms);
                    let p1 = self.segmentendpointslist[segidx as usize * 2];
                    let p2 = self.segmentendpointslist[segidx as usize * 2 + 1];

                    if !self.issteinerpoint(nearpt) {
                        // It is an input point.
                        if self.b.quiet == 0 && self.b.nowarning == 0 {
                            self.report_seg_vertex(p1, p2, nearpt, ivf.iloc);
                        }
                        intersect_flag = true;
                    } else {
                        if self.pointtype(nearpt) == FREESEGVERTEX {
                            // Check if two segments are exactly intersecting.
                            let parsentseg = sdecode(self.point2sh(nearpt));
                            let segidx2 = self.getfacetindex(parsentseg);
                            if segidx2 != segidx {
                                if self.b.quiet == 0 && self.b.nowarning == 0 {
                                    let p3 = self.segmentendpointslist[segidx2 as usize * 2];
                                    let p4 = self.segmentendpointslist[segidx2 as usize * 2 + 1];
                                    eprintln!("Warning:  Two line segments are exactly crossing.");
                                    eprintln!("  1st: [{},{}].", self.pointmark(p1), self.pointmark(p2));
                                    eprintln!("  2nd: [{},{}].", self.pointmark(p3), self.pointmark(p4));
                                }
                                intersect_flag = true;
                            } else {
                                if ivf.iloc == ONVERTEX {
                                    terminatetetgen(2); // This should not be possible.
                                }
                            }
                        } else {
                            // other cases...
                            terminatetetgen(2);
                        }
                    }
                } // if (misseg != NULL)
                if intersect_flag {
                    *idir = SELF_INTERSECT;
                }
                return false;
            }
        } // if (dir == ACROSSVERT) {

        enextself(&mut searchtet);

        if dir == ACROSSFACE {
            // The segment is crossing at least 3 faces. Find the common edge of
            //   the first 3 crossing faces.
            esymself(&mut searchtet);
            spintet = self.fsym(searchtet);
            pd = self.oppo(spintet);

            if pd == endpt {
                if let Some(ms) = misseg.as_deref() {
                    // Calclate the smallest angle between (a,b,c) and (startpt, endpt).
                    let mut tmptet = TriFace::default();
                    let mut ang: Real;
                    let mut collinear_ang: Real = 0.;
                    for _k in 0..3 {
                        ang = self.interiorangle(&self.pt(self.org(searchtet)), &self.pt(startpt), &self.pt(endpt), None); // in [0, PI]
                        if ang > collinear_ang {
                            collinear_ang = ang;
                            tmptet = searchtet; // org(tmptet)
                        }
                        enextself(&mut searchtet);
                    }
                    collinear_ang = collinear_ang / PI * 180.; // in degree

                    if collinear_ang > self.b.collinear_ang_tol {
                        // -p///#, default 179.9 degree
                        // Report a self-intersection event due to epsilon.
                        if self.b.quiet == 0 && self.b.nowarning == 0 {
                            // no -Q, -W
                            let nearpt = self.org(tmptet);
                            ivf.iloc = NEARVERTEX;
                            let segidx = self.getfacetindex(*ms);
                            let p1 = self.segmentendpointslist[segidx as usize * 2];
                            let p2 = self.segmentendpointslist[segidx as usize * 2 + 1];

                            if !self.issteinerpoint(nearpt) {
                                self.report_seg_vertex(p1, p2, nearpt, ivf.iloc);
                            } else {
                                if self.pointtype(nearpt) == FREESEGVERTEX {
                                    // Check if two segments are nearly intersecting.
                                    let parsentseg = sdecode(self.point2sh(nearpt));
                                    let segidx2 = self.getfacetindex(parsentseg);
                                    if segidx2 != segidx {
                                        let p3 = self.segmentendpointslist[segidx2 as usize * 2];
                                        let p4 = self.segmentendpointslist[segidx2 as usize * 2 + 1];
                                        eprintln!("Warning:  Two line segments are nearly crossing.");
                                        eprintln!("  1st: [{},{}].", self.pointmark(p1), self.pointmark(p2));
                                        eprintln!("  2nd: [{},{}].", self.pointmark(p3), self.pointmark(p4));
                                    } else {
                                        terminatetetgen(2); // This should not be possible.
                                    }
                                } else {
                                    // Other case to report.
                                    terminatetetgen(2);
                                }
                            }
                        }

                        // calculate a new angle tolerance.
                        let ang_diff = collinear_ang - self.b.collinear_ang_tol;
                        let new_ang_tol = collinear_ang + ang_diff / 180.;

                        if new_ang_tol < 180. {
                            // Reduce the angle tolerance to detect collinear event.
                            if self.b.quiet == 0 && self.b.nowarning == 0 {
                                eprintln!("  Reducing collinear tolerance from {} to {} degree.", fmt_g(self.b.collinear_ang_tol, 6), fmt_g(new_ang_tol, 6));
                            }
                            self.b.collinear_ang_tol = new_ang_tol;
                            self.cos_collinear_ang_tol = (self.b.collinear_ang_tol / 180. * PI).cos();

                            // This segment can be recovered by a 2-3 flip.
                            // Add the missing segment back to the recovering list.
                            self.fl[SUBSEGSTACK].push(*ms);
                            return true;
                        } else {
                            if self.b.quiet == 0 && self.b.nowarning == 0 {
                                eprintln!("  Cannot reduce the current collinear tolerance (={} degree).", fmt_g(self.b.collinear_ang_tol, 6));
                            }
                            *idir = SELF_INTERSECT;
                            return false;
                        }
                    } else {
                        // This segment can be recovered by a 2-3 flip.
                        // Add the missing segment back to the recovering list.
                        self.fl[SUBSEGSTACK].push(*ms);
                        return true;
                    }
                } else {
                    // This edge (not a segment) can be recovered by a 2-3 flip.
                    return true;
                }
            } // if (pd == endpt)

            if self.issubface(searchtet) {
                if misseg.is_some() {
                    terminatetetgen(2);
                }
                return false;
            } // if (issubface(searchtet))

            i = 0;
            while i < 3 {
                pa = self.org(spintet);
                pb = self.dest(spintet);
                if self.tri_edge_test(pa, pb, pd, startpt, endpt, NULL, 1, &mut types, &mut poss) != 0 {
                    break; // Found the edge.
                }
                enextself(&mut spintet);
                eprevself(&mut searchtet);
                i += 1;
            }
            esymself(&mut searchtet);
        } else {
            // dir == ACROSSEDGE;
            if self.issubseg(searchtet) {
                terminatetetgen(2);
            }
        }

        if splitsegflag == 0 {
            // Try to recover this segment by adding Steiner points near it.

            spintet = searchtet;
            n = 0;
            endi = -1;
            loop {
                // Check if the endpt appears in the star.
                if self.apex(spintet) == endpt {
                    endi = n; // Remember the position of endpt.
                }
                n += 1; // Count a tet in the star.
                self.fnextself(&mut spintet);
                if spintet.tet == searchtet.tet {
                    break;
                }
            }

            if endi > 0 {
                // endpt is also in the edge star
                // Get all tets in the edge star.
                let mut abtets = vec![TriFace::default(); n as usize];
                spintet = searchtet;
                i = 0;
                while i < n {
                    abtets[i as usize] = spintet;
                    self.fnextself(&mut spintet);
                    i += 1;
                }

                success = 0;

                if dir == ACROSSFACE {
                    // Find a Steiner points inside the polyhedron.
                    if self.add_steinerpt_in_schoenhardtpoly(&mut abtets, endi, splitsliverflag, 0) != 0 {
                        success = 1;
                    }
                } else if dir == ACROSSEDGE {
                    // PLC check.
                    if self.issubseg(searchtet) {
                        terminatetetgen(2);
                    }
                    if n > 4 {
                        // In this case, 'abtets' is separated by the plane (containing the
                        //   two intersecting edges) into two parts, P1 and P2, where P1
                        //   consists of 'endi' tets: abtets[0], abtets[1], ...,
                        //   abtets[endi-1], and P2 consists of 'n - endi' tets:
                        //   abtets[endi], abtets[endi+1], abtets[n-1].
                        if endi > 2 {
                            // P1
                            // There are at least 3 tets in the first part.
                            if self.add_steinerpt_in_schoenhardtpoly(&mut abtets, endi, splitsliverflag, 0) != 0 {
                                success += 1;
                            }
                        }
                        if (n - endi) > 2 {
                            // P2
                            // There are at least 3 tets in the first part.
                            if self.add_steinerpt_in_schoenhardtpoly(&mut abtets[endi as usize..], n - endi, splitsliverflag, 0) != 0 {
                                success += 1;
                            }
                        }
                    } else {
                        // In this case, a 4-to-4 flip should be re-cover the edge [c,d].
                        //   However, there will be invalid tets (either zero or negtive
                        //   volume). Otherwise, [c,d] should already be recovered by the
                        //   recoveredge() function.
                    }
                } else {
                    terminatetetgen(2);
                }

                drop(abtets);

                if success != 0 {
                    if let Some(ms) = misseg.as_deref() {
                        // Add the missing segment back to the recovering list.
                        self.fl[SUBSEGSTACK].push(*ms);
                    }
                }

                if success != 0 {
                    return true;
                }
            } // if (endi > 0)

            return false;
        } // if (!splitsegflag)

        // (misseg is not NULL here: the caller splits a segment.)
        let misseg: &mut Face = misseg.expect("add_steinerpt_to_recover_edge: splitting needs a segment");

        if self.b.verbose > 3 {
            eprintln!("      Recover segment ({}, {}) by splitting it.", self.pointmark(startpt), self.pointmark(endpt));
        }

        if self.b.addsteiner_algo > 0 {
            // -Y/1 or -Y/2
            if self.add_steinerpt_in_segment(misseg, 3, idir) != 0 {
                return true;
            }
            if *idir == SELF_INTERSECT {
                return false;
            }
            sesymself(misseg);
            if self.add_steinerpt_in_segment(misseg, 3, idir) != 0 {
                return true;
            }
            sesymself(misseg);
            if *idir == SELF_INTERSECT {
                return false;
            }
        }

        // Let the face [a,b,d] be the first intersecting face of the segment
        //   [startpt, endpt]. We add the interseting point.
        let mut ip = [0.0; 3];
        let mut u: Real = 0.0;
        searchtet = self.point2tetorg(startpt);
        dir = self.finddirection(&mut searchtet, endpt);
        if dir == ACROSSVERT {
            if self.dest(searchtet) == endpt {
                // This edge exists.
                // Add the missing segment back to the recovering list.
                self.fl[SUBSEGSTACK].push(*misseg);
                return true;
            } else {
                // This should be a self-intersection.
                terminatetetgen(2);
            }
        }

        enextself(&mut searchtet);
        pa = self.org(searchtet);
        pb = self.dest(searchtet);
        let pd = self.oppo(searchtet);

        // Calculate the intersection of the face [a,b,d] and the segment.
        //planelineint(pa, pb, pd, startpt, endpt, ip, &u);

        let mut fpt = [NULL; 3];
        let mut ept = [NULL; 2];
        self.sort_3pts(pa, pb, pd, &mut fpt);
        self.sort_2pts(startpt, endpt, &mut ept);
        self.planelineint(&self.pt(fpt[0]), &self.pt(fpt[1]), &self.pt(fpt[2]), &self.pt(ept[0]), &self.pt(ept[1]), &mut ip, &mut u);

        if (u > 0.0) && (u < 1.0) {
            // Create a Steiner point.
            steinerpt = self.makepoint(FREESEGVERTEX);
            *self.pt_mut(steinerpt) = ip;

            // for create_a_shorter_edge().
            self.setpoint2sh(steinerpt, sencode(*misseg));

            esymself(&mut searchtet); // The crossing face/edge.
            splitsh = self.spivot(*misseg);
            if dir == ACROSSFACE {
                //ivf.iloc = (int) ONFACE;
                ivf.refineflag = 4; // Check if the crossing face is removed.
            } else {
                //ivf.iloc = (int) ONEDGE;
                ivf.refineflag = 8; // Check if the crossing edge is removed.
            }
            ivf.iloc = OUTSIDE; // do point location.
            ivf.refinetet = searchtet; // The crossing face/edge.
            ivf.bowywat = 1;
            // ivf.lawson = 0;
            ivf.lawson = 2; // Recover Delaunay after inserting this vertex.
            ivf.rejflag = 0;
            ivf.chkencflag = 0;
            ivf.sloc = ONEDGE;
            ivf.sbowywat = 1; // split surface mesh separately, new subsegments are
            //   pushed into "subsegstack".
            ivf.splitbdflag = 0;
            ivf.validflag = 1;
            ivf.respectbdflag = 1;
            ivf.assignmeshsize = self.b.metric;

            if self.insertpoint(steinerpt, &mut searchtet, Some(&mut splitsh), Some(&mut *misseg), &mut ivf) != 0 {
                if self.flipstack != 0 {
                    let mut fc = FlipConstraints::default();
                    self.recoverdelaunay(&mut fc);
                }

                // Save this Steiner point (for removal).
                //   Re-use the array 'subvertstack'.
                self.pl[SUBVERTSTACK].push(steinerpt);

                self.st_segref_count += 1;
                if self.steinerleft > 0 {
                    self.steinerleft -= 1;
                }

                return true;
            } else {
                // Check if this failure is due to a self-intersection.
                if (ivf.iloc == ONVERTEX) || (ivf.iloc == NEARVERTEX) {
                    let segidx = self.getfacetindex(*misseg);
                    let p1 = self.segmentendpointslist[segidx as usize * 2];
                    let p2 = self.segmentendpointslist[segidx as usize * 2 + 1];
                    let mut intersect_flag = false;
                    let nearpt = self.org(searchtet);
                    if !self.issteinerpoint(nearpt) {
                        // 'nearpt' is an input vertex.
                        if self.b.quiet == 0 && self.b.nowarning == 0 {
                            self.report_seg_vertex(p1, p2, nearpt, ivf.iloc);
                        } // if (!b->quiet && !b->nowarning)
                        intersect_flag = true;
                    } else {
                        if self.pointtype(nearpt) == FREESEGVERTEX {
                            // Check if two segments are nearly intersecting.
                            let parsentseg = sdecode(self.point2sh(nearpt));
                            let segidx2 = self.getfacetindex(parsentseg);
                            if segidx2 != segidx {
                                let p3 = self.segmentendpointslist[segidx2 as usize * 2];
                                let p4 = self.segmentendpointslist[segidx2 as usize * 2 + 1];
                                let how = if ivf.iloc == NEARVERTEX { "nearly" } else { "exactly" };
                                eprintln!("Warning:  Two line segments are {how} crossing.");
                                eprintln!("  1st: [{},{}].", self.pointmark(p1), self.pointmark(p2));
                                eprintln!("  2nd: [{},{}].", self.pointmark(p3), self.pointmark(p4));
                                intersect_flag = true;
                            }
                        } else {
                            // report other cases.
                            // to do...
                            terminatetetgen(2);
                        }
                    }
                    if intersect_flag {
                        if self.b.quiet == 0 && self.b.nowarning == 0 {
                            if ivf.iloc == NEARVERTEX {
                                let dd = distance(&self.pt(steinerpt), &self.pt(nearpt));
                                let new_dd = self.minedgelength - dd / self.longest;
                                let new_eps = new_dd / self.longest;
                                eprintln!("You can ignore this warning by using -T{} (default is {}) option.", fmt_e(new_eps), fmt_e(self.b.epsilon));
                                eprintln!("  This will allow a short edge (len = {}) (default limit is {}).", fmt_g(dd, 17), fmt_g(self.minedgelength, 6));
                            }
                        }
                        // A self-intersection is detected.
                        *idir = SELF_INTERSECT;
                    } // if (intersect_flag)
                } // if ((ivf.iloc == ONVERTEX) || (ivf.iloc == NEARVERTEX))

                // The vertex is not inserted.
                self.pointdealloc(steinerpt);
            }
        } // if ((u > 0) && (u < 1))

        // Not in TetGen 1.6.1: see `midpoint_splits`.
        if *idir != SELF_INTERSECT {
            self.segment_split_failed = true;
            if self.midpoint_splits && self.split_segment_at_midpoint(startpt, endpt, misseg) {
                return true;
            }
        }

        false // Failed to reocver this segment.
    }

    /// Not in TetGen 1.6.1: TetGen 1.5.1's `addsteiner4recoversegment()` splits a missing segment at its midpoint,
    /// with point location (and no check that the point removes a crossing face or edge). 1.6.1 instead inserts the
    /// segment's crossing point with the first face or edge it crosses, and rejects it if that face or edge survives,
    /// or (rounded) the point lies outside the convex hull: on a missing segment of a flat, cocircular quad on the
    /// hull, it fails there, leaves the segment missing and aborts later. The insertion as in 1.6.1's own splits.
    fn split_segment_at_midpoint(&mut self, startpt: Point, endpt: Point, misseg: &mut Face) -> bool {
        let steinerpt = self.makepoint(FREESEGVERTEX);
        let (a, b) = (self.pt(startpt), self.pt(endpt));
        *self.pt_mut(steinerpt) = [0.5 * (a[0] + b[0]), 0.5 * (a[1] + b[1]), 0.5 * (a[2] + b[2])];
        // for create_a_shorter_edge().
        self.setpoint2sh(steinerpt, sencode(*misseg));

        let mut searchtet = self.point2tetorg(startpt);
        let mut splitsh = self.spivot(*misseg);
        let mut ivf = InsertVertexFlags { iloc: OUTSIDE, bowywat: 1, lawson: 2, sloc: ONEDGE, sbowywat: 1, validflag: 1, respectbdflag: 1, assignmeshsize: self.b.metric, ..InsertVertexFlags::default() };
        if self.insertpoint(steinerpt, &mut searchtet, Some(&mut splitsh), Some(misseg), &mut ivf) == 0 {
            self.pointdealloc(steinerpt);
            return false;
        }
        if self.flipstack != 0 {
            let mut fc = FlipConstraints::default();
            self.recoverdelaunay(&mut fc);
        }
        // Save this Steiner point (for removal).
        self.pl[SUBVERTSTACK].push(steinerpt);
        self.st_segref_count += 1;
        if self.steinerleft > 0 {
            self.steinerleft -= 1;
        }
        true
    }

    /// tetgen.cxx:20729 (1.6.1)
    ///
    /// Recover all segments in 'subsegstack'. First tries flips only; if no flip is possible
    /// and 'steinerflag' is set, it then inserts Steiner points near or in the segment.
    /// `misseglist` may be `NULL_FL` (TetGen's NULL).
    pub fn recoversegments(&mut self, misseglist: FL, fullsearch: i32, steinerflag: i32) -> i32 {
        let mut searchtet = TriFace::default();
        let mut spintet: TriFace;
        let mut sseg: Face;
        let mut startpt: Point;
        let mut endpt: Point;
        let mut success: i32;

        let bak_inpoly_count = self.st_volref_count;
        let bak_segref_count = self.st_segref_count;

        if self.b.verbose > 1 {
            eprintln!("    Recover segments [{} level = {:2}] #:  {}.", if self.b.fliplinklevel > 0 { "fixed" } else { "auto" }, if self.b.fliplinklevel > 0 { self.b.fliplinklevel } else { self.autofliplinklevel }, self.fl[SUBSEGSTACK].len());
        }

        // Loop until 'subsegstack' is empty.
        while !self.fl[SUBSEGSTACK].is_empty() {
            // seglist is used as a stack.
            sseg = self.fl[SUBSEGSTACK].pop().unwrap();

            // Check if this segment has been recovered.
            searchtet = self.sstpivot1(sseg);
            if searchtet.tet != NULL {
                continue; // Not a missing segment.
            }

            startpt = self.sorg(sseg);
            endpt = self.sdest(sseg);

            if self.b.verbose > 2 {
                eprintln!("      Recover segment ({}, {}).", self.pointmark(startpt), self.pointmark(endpt));
            }

            let mut fc = FlipConstraints::default();
            let mut idir: i32 = DISJOINT;
            success = 0;

            if self.recoveredgebyflips(startpt, endpt, &mut sseg, &mut searchtet, 0, &mut fc, &mut idir) != 0 {
                success = 1;
            } else {
                // Try to recover it from the other direction.
                if (idir != SELF_INTERSECT) && self.recoveredgebyflips(endpt, startpt, &mut sseg, &mut searchtet, 0, &mut fc, &mut idir) != 0 {
                    success = 1;
                }
            }

            if success == 0 && fullsearch != 0 {
                if (idir != SELF_INTERSECT) && self.recoveredgebyflips(startpt, endpt, &mut sseg, &mut searchtet, fullsearch, &mut fc, &mut idir) != 0 {
                    success = 1;
                }
            }

            if success != 0 {
                // Segment is recovered. Insert it.
                // Let the segment remember an adjacent tet.
                self.sstbond1(sseg, searchtet);
                // Bond the segment to all tets containing it.
                spintet = searchtet;
                loop {
                    self.tssbond1(spintet, sseg);
                    self.fnextself(&mut spintet);
                    if spintet.tet == searchtet.tet {
                        break;
                    }
                }
            } else {
                if (idir != SELF_INTERSECT) && (steinerflag > 0) {
                    // Try to recover the segment but do not split it.
                    if self.add_steinerpt_to_recover_edge(startpt, endpt, Some(&mut sseg), 0, 0, &mut idir) {
                        success = 1;
                    }
                    if success == 0 && (idir != SELF_INTERSECT) && (steinerflag > 1) {
                        // Split the segment.
                        if self.add_steinerpt_to_recover_edge(startpt, endpt, Some(&mut sseg), 1, 0, &mut idir) {
                            success = 1;
                        }
                    }
                }

                if success == 0 {
                    if idir != SELF_INTERSECT {
                        if misseglist != NULL_FL {
                            // Save this segment (recover it later).
                            self.fl[misseglist].push(sseg);
                        }
                    } else {
                        // Save this segment (do not recover it again).
                        let mut bf = BadFace { ss: sseg, forg: self.sorg(sseg), fdest: self.sdest(sseg), key: self.shellmark(sseg) as Real, ..BadFace::default() };
                        self.smarktest3(sseg);
                        // Save all subfaces at this segment, do not recover them later.
                        if self.skipped_facet_list.is_none() {
                            self.skipped_facet_list = Some(Vec::new());
                        }
                        bf.ss.shver = 0;
                        self.skipped_segment_list.get_or_insert_with(Vec::new).push(bf);
                        let neighsh = self.spivot(bf.ss);
                        let mut spinsh = neighsh;
                        while spinsh.sh != NULL {
                            let v = self.s(spinsh.sh).v;
                            let fbf = BadFace { ss: spinsh, forg: v[0], fdest: v[1], fapex: v[2], key: self.shellmark(spinsh) as Real, ..BadFace::default() };
                            self.skipped_facet_list.as_mut().unwrap().push(fbf);
                            self.smarktest3(spinsh); // do not recover it.
                            self.spivotself(&mut spinsh);
                            if spinsh.sh == neighsh.sh {
                                break;
                            }
                        }
                    }
                } // if (!success)
            }
        } // while (subsegstack->objects > 0l)

        if steinerflag != 0 {
            if self.b.verbose > 1 {
                // Report the number of added Steiner points.
                if self.st_volref_count > bak_inpoly_count {
                    eprintln!("    Add {} Steiner points in volume.", self.st_volref_count - bak_inpoly_count);
                }
                if self.st_segref_count > bak_segref_count {
                    eprintln!("    Add {} Steiner points in segments.", self.st_segref_count - bak_segref_count);
                }
            }
        }

        0
    }

    /// Prints the two facet triangles of a "two facets intersect" warning.
    fn report_two_facets(&self, first: &Face, second: &Face) {
        eprintln!("Warning:  Found two facets intersect.");
        let ppt = self.s(first.sh).v;
        eprintln!("  1st facet triangle: [{},{},{}] tag({})", self.pointmark(ppt[0]), self.pointmark(ppt[1]), self.pointmark(ppt[2]), self.shellmark(*first));
        let ppt = self.s(second.sh).v;
        eprintln!("  2nd facet triangle: [{},{},{}] tag({})", self.pointmark(ppt[0]), self.pointmark(ppt[1]), self.pointmark(ppt[2]), self.shellmark(*second));
    }

    /// Prints a "segment and facet intersect" warning.
    fn report_seg_facet(&self, sseg: &Face, fac: &Face) {
        eprintln!("Warning:  A segment and a facet intersect.");
        let segidx = self.getfacetindex(*sseg) as usize;
        let p1 = self.segmentendpointslist[segidx * 2];
        let p2 = self.segmentendpointslist[segidx * 2 + 1];
        eprintln!("  segment: [{},{}] tag({}).", self.pointmark(p1), self.pointmark(p2), self.shellmark(*sseg));
        let ppt = self.s(fac.sh).v;
        eprintln!("  facet triangle: [{},{},{}] tag({})", self.pointmark(ppt[0]), self.pointmark(ppt[1]), self.pointmark(ppt[2]), self.shellmark(*fac));
    }

    /// tetgen.cxx:20894 (1.6.1)
    ///
    /// Recover a face `[pa,pb,pc]` by flips (its three edges must exist). If the face is
    /// recovered, it is returned by 'searchtet'. 'searchsh' is the subface to be recovered
    /// (used to check self-intersections, and split when a Steiner point lies in it; all
    /// TetGen callers pass a non-NULL 'searchsh'). `dir` returns `SELF_INTERSECT` if a self-intersection is found;
    /// `p1`, `p2` return the last crossing edge that was tried.
    #[allow(clippy::too_many_arguments)]
    pub fn recoverfacebyflips(&mut self, pa: Point, pb: Point, pc: Point, searchsh: &mut Face, searchtet: &mut TriFace, fc: &mut FlipConstraints, dir: &mut i32, p1: &mut Point, p2: &mut Point) -> i32 {
        let mut spintet: TriFace;
        let mut flipedge = TriFace::default();
        let mut pd: Point;
        let mut pe: Point;
        let mut types: [i32; 2] = [0; 2];
        let mut poss: [i32; 4] = [0; 4];
        let mut intflag: i32;
        let mut success: i32;
        let mut i: i32;
        let mut j: i32;
        let warn = self.b.quiet == 0 && self.b.nowarning == 0;

        fc.fac[0] = pa;
        fc.fac[1] = pb;
        fc.fac[2] = pc;
        fc.checkflipeligibility = 1;

        *dir = DISJOINT;
        success = 0;

        i = 0;
        while i < 3 && success == 0 {
            loop {
                // Get a tet containing the edge [a,b].
                *searchtet = self.point2tetorg(fc.fac[i as usize]);
                self.finddirection(searchtet, fc.fac[((i + 1) % 3) as usize]);
                // Search the face [a,b,c]
                spintet = *searchtet;
                loop {
                    if self.apex(spintet) == fc.fac[((i + 2) % 3) as usize] {
                        // Found the face.
                        *searchtet = spintet;
                        // Return the face [a,b,c].
                        j = i;
                        while j > 0 {
                            eprevself(searchtet);
                            j -= 1;
                        }
                        *dir = SHAREFACE;
                        success = 1;
                        break;
                    }
                    self.fnextself(&mut spintet);
                    if spintet.tet == searchtet.tet {
                        break;
                    }
                } // while (1)

                if success != 0 {
                    break;
                }

                // The face is missing. Try to recover it.
                flipedge.tet = NULL;
                // Find a crossing edge of this face.
                spintet = *searchtet;
                loop {
                    pd = self.apex(spintet);
                    pe = self.oppo(spintet);
                    if (pd != DUMMYPOINT) && (pe != DUMMYPOINT) {
                        // Check if [d,e] intersects [a,b,c]
                        intflag = self.tri_edge_test(pa, pb, pc, pd, pe, NULL, 1, &mut types, &mut poss);
                        if intflag > 0 {
                            // By the assumption that all edges of the face exist, they can
                            //   only intersect at a single point.
                            if intflag == 2 {
                                // Go to the edge [d,e].
                                flipedge = edestoppo(spintet); // [d,e,a,b]
                                // if (searchsh != NULL)
                                {
                                    // Check the intersection type.
                                    *dir = types[0]; // return this value.
                                    if (types[0] == ACROSSFACE) || (types[0] == ACROSSEDGE) {
                                        // Check if [e,d] is a segment.
                                        if self.issubseg(flipedge) {
                                            // This subface intersects with a segment.
                                            if warn {
                                                let sseg = self.tsspivot1(flipedge);
                                                self.report_seg_facet(&sseg, searchsh);
                                            }
                                            *dir = SELF_INTERSECT;
                                            return 0; // Found a self-intersection.
                                        } else {
                                            // Check if [e,d] is an edge of a subface.
                                            let mut chkface = flipedge;
                                            loop {
                                                if self.issubface(chkface) {
                                                    break;
                                                }
                                                self.fsymself(&mut chkface);
                                                if chkface.tet == flipedge.tet {
                                                    break;
                                                }
                                            }
                                            if self.issubface(chkface) {
                                                // Two subfaces are intersecting.
                                                if warn {
                                                    let fa = self.tspivot(chkface);
                                                    self.report_two_facets(searchsh, &fa);
                                                }
                                                *dir = SELF_INTERSECT;
                                                return 0; // Found a self-intersection.
                                            }
                                        }
                                    } else if types[0] == TOUCHFACE {
                                        // This is possible when a Steiner point was added on it.
                                        let touchpt: Point = if poss[1] == 0 {
                                            pd // pd is a coplanar vertex.
                                        } else {
                                            pe // pe is a coplanar vertex.
                                        };
                                        if !self.issteinerpoint(touchpt) {
                                            if warn {
                                                eprintln!("Warning:  A vertex lies on a facet.");
                                                eprintln!("  vertex : [{}]", self.pointmark(touchpt));
                                                let ppt = self.s(searchsh.sh).v;
                                                eprintln!("  facet triangle: [{},{},{}] tag({})", self.pointmark(ppt[0]), self.pointmark(ppt[1]), self.pointmark(ppt[2]), self.shellmark(*searchsh));
                                            }
                                            *dir = SELF_INTERSECT;
                                            return 0;
                                        } else if self.pointtype(touchpt) == FREESEGVERTEX {
                                            if warn {
                                                let sseg = sdecode(self.point2sh(touchpt));
                                                self.report_seg_facet(&sseg, searchsh);
                                            }
                                            *dir = SELF_INTERSECT;
                                            return 0;
                                        } else if self.pointtype(touchpt) == FREEFACETVERTEX {
                                            if warn {
                                                let fa = sdecode(self.point2sh(touchpt));
                                                self.report_two_facets(searchsh, &fa);
                                            }
                                            *dir = SELF_INTERSECT;
                                            return 0;
                                        } else if self.pointtype(touchpt) == FREEVOLVERTEX {
                                            // A volume Steiner point was added in this subface.
                                            // Split this subface by this point.
                                            let mut checksh: Face;
                                            let siloc: i32 = ONFACE;
                                            let sbowat: i32 = 0; // Only split this subface. A 1-to-3 flip.
                                            self.setpointtype(touchpt, FREEFACETVERTEX);
                                            self.sinsertvertex(touchpt, searchsh, None, siloc, sbowat, 0);
                                            self.st_volref_count -= 1;
                                            self.st_facref_count += 1;
                                            // Queue this vertex for removal.
                                            self.pl[SUBVERTSTACK].push(touchpt);
                                            // Queue new subfaces for recovery.
                                            // Put all new subfaces into stack for recovery.
                                            for k in 0..self.fl[CAVESHBDLIST].len() {
                                                // Get an old subface at edge [a, b].
                                                let parysh = self.fl[CAVESHBDLIST][k];
                                                checksh = self.spivot(parysh); // The new subface [a, b, p].
                                                // Do not recover a deleted new face (degenerated).
                                                if self.s(checksh.sh).v[0] != NULL {
                                                    self.fl[SUBFACSTACK].push(checksh);
                                                }
                                            }
                                            // Delete the old subfaces in sC(p).
                                            for k in 0..self.fl[CAVESHLIST].len() {
                                                let parysh = self.fl[CAVESHLIST][k];
                                                self.shellfacedealloc(SUBFACES, parysh.sh);
                                            }
                                            // Clear working lists.
                                            self.fl[CAVESHLIST].clear();
                                            self.fl[CAVESHBDLIST].clear();
                                            self.fl[CAVESEGSHLIST].clear();
                                            // We can return this function.
                                            searchsh.sh = NULL; // It has been split.
                                            return 1;
                                        } else {
                                            // Other cases may be due to a bug or a PLC error.
                                            terminatetetgen(2); // to debug...
                                        }
                                    } else {
                                        // The other intersection types: ACROSSVERT, TOUCHEDGE,
                                        // SHAREVERTEX should not be possible or due to a PLC error.
                                        terminatetetgen(2); // to report
                                    }
                                } // if (searchsh != NULL)
                            } else {
                                // intflag == 4. Coplanar case.
                                // Found a mesh edge is coplanar with this subface.
                                // It migh be caused by a self-intersection.
                                terminatetetgen(2); // report this bug
                            }
                            break;
                        } // if (intflag > 0)
                    }
                    self.fnextself(&mut spintet);
                    if spintet.tet == searchtet.tet {
                        terminatetetgen(2);
                    }
                } // while (1)
                // Try to flip the edge [d,e].
                // Remember a crossing edge.
                *p1 = self.org(flipedge);
                *p2 = self.dest(flipedge);

                if self.removeedgebyflips(&mut flipedge, fc) == 2 {
                    // A crossing edge is removed.
                    continue;
                }

                // Unable to remove a crossing edge of this face.
                break;
            } // while (1)
            i += 1;
        } // i

        success
    }

    /// Deletes the temporary segments `bdsegs[j]` (marked `smarktest2`) for `j` in `js`: the
    /// "Delete any temporary segment that has been created." loops of `recoversubfaces()`.
    fn delete_temp_segments(&mut self, bdsegs: &[Face; 3], js: impl Iterator<Item = usize>) {
        for j in js {
            if self.smarktest2ed(bdsegs[j]) {
                let neineish = self.spivot(bdsegs[j]);
                self.ssdissolve(neineish);
                let neighsh = self.spivot(neineish);
                if neighsh.sh != NULL {
                    self.ssdissolve(neighsh);
                }
                let searchtet = self.sstpivot1(bdsegs[j]);
                let mut spintet = searchtet;
                loop {
                    self.tssdissolve1(spintet);
                    self.fnextself(&mut spintet);
                    if spintet.tet == searchtet.tet {
                        break;
                    }
                }
                self.shellfacedealloc(SUBSEGS, bdsegs[j].sh);
            }
        }
    }

    /// Prints the "You can ignore this warning by using -T..." hint after a near-vertex warning (`dd`: the
    /// distance of the vertex).
    fn report_short_edge_hint(&self, dd: Real) {
        let new_dd = self.minedgelength - dd / self.longest;
        let new_eps = new_dd / self.longest;
        eprintln!("You can ignore this warning by using -T{} (default is {}) option.", fmt_e(new_eps), fmt_e(self.b.epsilon));
        eprintln!("  This will allow a short edge (len = {}) (default limit is {}).", fmt_g(dd, 17), fmt_g(self.minedgelength, 6));
    }

    /// tetgen.cxx:21155 (1.6.1)
    ///
    /// Recover all subfaces in 'subfacstack'. Subfaces that cannot be recovered because of a
    /// self-intersection go to `skipped_facet_list`; the others that are not recovered to `misshlist`.
    pub fn recoversubfaces(&mut self, misshlist: FL, steinerflag: i32) -> i32 {
        let mut searchtet = TriFace::default();
        let mut neightet: TriFace;
        let mut spintet: TriFace;
        let mut searchsh: Face;
        let mut neighsh: Face;
        let mut bdsegs: [Face; 3] = [Face::default(); 3];
        let mut startpt: Point;
        let mut endpt: Point;
        let mut apexpt: Point;
        let mut cross_e1: Point = NULL; // endpoints of a crossing edge.
        let mut cross_e2: Point = NULL;
        let mut steinerpt: Point;
        let mut ivf: InsertVertexFlags;
        let mut success: i32;
        let mut dir: i32;
        let mut i: usize;
        let warn = self.b.quiet == 0 && self.b.nowarning == 0;

        if self.b.verbose > 1 {
            eprintln!("    Recover subfaces [{} level = {:2}] #:  {}.", if self.b.fliplinklevel > 0 { "fixed" } else { "auto" }, if self.b.fliplinklevel > 0 { self.b.fliplinklevel } else { self.autofliplinklevel }, self.fl[SUBFACSTACK].len());
        }

        // Loop until 'subfacstack' is empty.
        while !self.fl[SUBFACSTACK].is_empty() {
            searchsh = self.fl[SUBFACSTACK].pop().unwrap();

            if self.s(searchsh.sh).v[0] == NULL {
                continue; // Skip a dead subface.
            }
            if self.smarktest3ed(searchsh) {
                continue; // Skip a self-intersected subface.
            }

            neightet = self.stpivot(searchsh);
            if neightet.tet != NULL {
                continue; // Skip a recovered subface.
            }

            if self.b.verbose > 2 {
                eprintln!("      Recover subface ({}, {}, {}).", self.pointmark(self.sorg(searchsh)), self.pointmark(self.sdest(searchsh)), self.pointmark(self.sapex(searchsh)));
            }
            dir = DISJOINT; // No self intersection is detected.
            success = 0;

            // The three edges of the face need to be existed first.
            i = 0;
            while i < 3 {
                bdsegs[i] = self.sspivot(searchsh);
                if bdsegs[i].sh != NULL {
                    // Check if this segment exist.
                    searchtet = self.sstpivot1(bdsegs[i]);
                    if searchtet.tet == NULL {
                        // This segment is not recovered yet. Try to recover it.
                        success = 0;
                        startpt = self.sorg(searchsh);
                        endpt = self.sdest(searchsh);
                        let mut fc = FlipConstraints::default();
                        let mut seg = bdsegs[i];
                        if self.recoveredgebyflips(startpt, endpt, &mut seg, &mut searchtet, 0, &mut fc, &mut dir) != 0 {
                            success = 1;
                        } else {
                            if (dir != SELF_INTERSECT) && self.recoveredgebyflips(endpt, startpt, &mut seg, &mut searchtet, 0, &mut fc, &mut dir) != 0 {
                                success = 1;
                            }
                        }
                        bdsegs[i] = seg;
                        if success != 0 {
                            // Segment is recovered. Insert it.
                            // Let the segment remember an adjacent tet.
                            self.sstbond1(bdsegs[i], searchtet);
                            // Bond the segment to all tets containing it.
                            spintet = searchtet;
                            loop {
                                self.tssbond1(spintet, bdsegs[i]);
                                self.fnextself(&mut spintet);
                                if spintet.tet == searchtet.tet {
                                    break;
                                }
                            }
                        } else {
                            // An edge of this subface is missing. Can't recover this subface.
                            // Delete any temporary segment that has been created.
                            self.delete_temp_segments(&bdsegs, (0..i).rev());
                            break; // i
                        } // if (success) else
                    } // if (searchtet.tet == NULL)
                } else {
                    // This edge is not a segment.
                    // Check whether it exists or not.
                    success = 0;
                    startpt = self.sorg(searchsh);
                    endpt = self.sdest(searchsh);
                    searchtet = self.point2tetorg(startpt);
                    self.finddirection(&mut searchtet, endpt);
                    if self.dest(searchtet) == endpt {
                        success = 1; // Found this edge.
                    } else {
                        // The edge is missing. Try to recover it.
                        let mut fc = FlipConstraints::default();
                        if self.recoveredgebyflips(startpt, endpt, &mut searchsh, &mut searchtet, 0, &mut fc, &mut dir) != 0 {
                            success = 1;
                        } else {
                            if (dir != SELF_INTERSECT) && self.recoveredgebyflips(endpt, startpt, &mut searchsh, &mut searchtet, 0, &mut fc, &mut dir) != 0 {
                                success = 1;
                            }
                        }
                    }

                    // (If a segment already exists at this edge, the subface is still recovered: eventually a
                    // "duplicated triangle" is found.)

                    if success != 0 && (dir != SELF_INTERSECT) {
                        // This edge exists.
                        // Insert a temporary segment to protect this edge.
                        bdsegs[i] = self.makeshellface(SUBSEGS);
                        self.setshvertices(bdsegs[i], startpt, endpt, NULL);
                        self.smarktest2(bdsegs[i]); // It's a temporary segment.
                        // Insert this segment into surface mesh.
                        self.ssbond(searchsh, bdsegs[i]);
                        neighsh = self.spivot(searchsh);
                        if neighsh.sh != NULL {
                            self.ssbond(neighsh, bdsegs[i]);
                        }
                        // Insert this segment into tetrahedralization.
                        self.sstbond1(bdsegs[i], searchtet);
                        // Bond the segment to all tets containing it.
                        spintet = searchtet;
                        loop {
                            self.tssbond1(spintet, bdsegs[i]);
                            self.fnextself(&mut spintet);
                            if spintet.tet == searchtet.tet {
                                break;
                            }
                        }
                    } else {
                        // An edge of this subface is missing. Can't recover this subface.
                        // Delete any temporary segment that has been created.
                        self.delete_temp_segments(&bdsegs, (0..i).rev());
                        break;
                    }
                }
                senextself(&mut searchsh);
                i += 1;
            } // i

            if i == 3 {
                // All edges of this subface exist (or have been recovered).
                // Recover the subface.
                startpt = self.sorg(searchsh);
                endpt = self.sdest(searchsh);
                apexpt = self.sapex(searchsh);

                let mut fc = FlipConstraints::default();
                success = self.recoverfacebyflips(startpt, endpt, apexpt, &mut searchsh, &mut searchtet, &mut fc, &mut dir, &mut cross_e1, &mut cross_e2);

                // Delete any temporary segment that has been created.
                self.delete_temp_segments(&bdsegs, 0..3);

                if success != 0 {
                    if searchsh.sh != NULL {
                        // Face is recovered. Insert it.
                        let chkface = self.tspivot(searchtet);
                        if chkface.sh == NULL {
                            self.tsbond(searchtet, searchsh);
                            self.fsymself(&mut searchtet);
                            sesymself(&mut searchsh);
                            self.tsbond(searchtet, searchsh);
                        } else {
                            // A duplicated facet is found.
                            if self.shellmark(chkface) == self.shellmark(searchsh) {
                                if warn {
                                    let ppt = self.s(searchsh.sh).v;
                                    eprintln!("Warning:  A duplicated triangle ({},{},{}) tag({}) is ignored.", self.pointmark(ppt[0]), self.pointmark(ppt[1]), self.pointmark(ppt[2]), self.shellmark(searchsh));
                                }
                                self.duplicated_facets_count += 1;
                                self.smarktest3(searchsh); // do not recover it.
                                self.sinfect(searchsh); // it is an igonred duplicated facet.
                            } else {
                                if warn {
                                    let ppt = self.s(chkface.sh).v;
                                    eprintln!("Warning:  Two facets are overlapping at triangle ({},{},{}).", self.pointmark(ppt[0]), self.pointmark(ppt[1]), self.pointmark(ppt[2]));
                                    eprintln!("  1st facet tag({}).", self.shellmark(chkface));
                                    eprintln!("  2nd facet tag({}).", self.shellmark(searchsh));
                                }
                                dir = SELF_INTERSECT;
                                success = 0;
                            }
                        }
                    }
                } else {
                    if (dir != SELF_INTERSECT) && steinerflag != 0 {
                        // Add a Steiner point at the barycenter of this subface.
                        let mut ip = [0.0; 3];
                        let mut u: Real = 0.0;

                        //planelineint(startpt, endpt, apexpt, cross_e1, cross_e2, ip, &u);

                        let mut fpt = [NULL; 3];
                        let mut ept = [NULL; 2];
                        self.sort_3pts(startpt, endpt, apexpt, &mut fpt);
                        self.sort_2pts(cross_e1, cross_e2, &mut ept);
                        self.planelineint(&self.pt(fpt[0]), &self.pt(fpt[1]), &self.pt(fpt[2]), &self.pt(ept[0]), &self.pt(ept[1]), &mut ip, &mut u);

                        steinerpt = self.makepoint(FREEFACETVERTEX);
                        let (sp, ep, ap) = (self.pt(startpt), self.pt(endpt), self.pt(apexpt));
                        let collinear = |m: &Self, q: Point| m.is_collinear_at(q, startpt, endpt) || m.is_collinear_at(q, endpt, apexpt) || m.is_collinear_at(q, apexpt, startpt);
                        if (u > 0.) && (u < 1.) {
                            *self.pt_mut(steinerpt) = ip;
                            // Make sure that this Steiner point is inside the subface.
                            if collinear(self, steinerpt) {
                                // Add the barycenter of this missing subface.
                                for j in 0..3 {
                                    self.pt_mut(steinerpt)[j] = (sp[j] + ep[j] + ap[j]) / 3.0;
                                }
                                // Avoid creating a very skinny triangle
                                if collinear(self, steinerpt) {
                                    terminatetetgen(2);
                                }
                            }
                        } else {
                            // Add the barycenter of this missing subface.
                            for j in 0..3 {
                                self.pt_mut(steinerpt)[j] = (sp[j] + ep[j] + ap[j]) / 3.0;
                            }
                            // Avoid creating a very skinny triangle
                            if collinear(self, steinerpt) {
                                //assert(0); // to debug...
                                terminatetetgen(2);
                            }
                        }

                        // for create_a_shorter_edge().
                        self.setpoint2sh(steinerpt, sencode(searchsh));

                        ivf = InsertVertexFlags::default(); // ivf.init()
                        searchtet = self.point2tetorg(startpt); // Start from 'searchtet'.
                        ivf.iloc = OUTSIDE; // Need point location.
                        ivf.bowywat = 1;
                        ivf.lawson = 2; // do recover delaunay.
                        ivf.rejflag = 0;
                        ivf.chkencflag = 0;
                        ivf.sloc = ONFACE; // "searchsh" must be the subface.
                        ivf.sbowywat = 1; // split subface mesh separately, new subfaces
                        // are pushed into "subfacestack".
                        ivf.splitbdflag = 0;
                        ivf.validflag = 1;
                        ivf.respectbdflag = 1;
                        ivf.assignmeshsize = self.b.metric;

                        if self.insertpoint(steinerpt, &mut searchtet, Some(&mut searchsh), None, &mut ivf) != 0 {
                            if self.flipstack != 0 {
                                let mut fc = FlipConstraints::default();
                                self.recoverdelaunay(&mut fc);
                            }

                            // Save this Steiner point (for removal).
                            //   Re-use the array 'subvertstack'.
                            self.pl[SUBVERTSTACK].push(steinerpt);

                            self.st_facref_count += 1;
                            if self.steinerleft > 0 {
                                self.steinerleft -= 1;
                            }

                            success = 1; // This subface has been split.
                        } else {
                            // Failed to insert this point.
                            if ivf.iloc == NEARVERTEX {
                                // Check if this subface is nearly "touched" by an existing
                                //   vertex. If so, report an event.
                                let chkpt = self.org(searchtet);
                                let dist = distance(&self.pt(steinerpt), &self.pt(chkpt));
                                if dist < self.minedgelength {
                                    if !self.issteinerpoint(chkpt) {
                                        if warn {
                                            // -no -Q -W
                                            eprintln!("Warning:  A facet ({},{},{}) and a vertex {} are very close.", self.pointmark(self.sorg(searchsh)), self.pointmark(self.sdest(searchsh)), self.pointmark(self.sapex(searchsh)), self.pointmark(chkpt));
                                            self.report_short_edge_hint(dist);
                                        }
                                        dir = SELF_INTERSECT;
                                    }
                                } else {
                                    // Report other types of possible (nearly) self-intersection.
                                    terminatetetgen(2);
                                }
                            }

                            if (dir != SELF_INTERSECT) && (steinerflag >= 2) {
                                // (NULLCAVITY: collect the bad tets; both cases end in an error.)
                                terminatetetgen(2); // report a bug.
                            } // if (steinerflag >= 2)

                            self.pointdealloc(steinerpt);
                            success = 0; // queue this subface.
                        }
                    } // if (steinerflag)
                }
            } else {
                // when i < 3
                // An edge (startpt, endpt) of this subface is missing.
                startpt = self.sorg(searchsh);
                endpt = self.sdest(searchsh);
                if (dir != SELF_INTERSECT) && (steinerflag > 0) {
                    // Split this edge by adding a Steiner point.
                    // Find the first face/edge crossed by the edge (startpt, endpt).
                    searchtet = self.point2tetorg(startpt);
                    dir = self.finddirection(&mut searchtet, endpt);

                    if dir != SELF_INTERSECT {
                        // Insert a Steiner point.
                        let mut ip = [0.0; 3];
                        let mut u: Real = 0.0;

                        enextself(&mut searchtet);
                        let pa = self.org(searchtet);
                        let pb = self.dest(searchtet);
                        let pd = self.oppo(searchtet);

                        //planelineint(pa, pb, pd, startpt, endpt, ip, &u);

                        let mut fpt = [NULL; 3];
                        let mut ept = [NULL; 2];
                        self.sort_3pts(pa, pb, pd, &mut fpt);
                        self.sort_2pts(startpt, endpt, &mut ept);
                        self.planelineint(&self.pt(fpt[0]), &self.pt(fpt[1]), &self.pt(fpt[2]), &self.pt(ept[0]), &self.pt(ept[1]), &mut ip, &mut u);

                        steinerpt = self.makepoint(FREEFACETVERTEX);
                        *self.pt_mut(steinerpt) = ip;

                        ivf = InsertVertexFlags::default(); // ivf.init()

                        ivf.refinetet = searchtet; // bakup the crossing face/edge.

                        let mut tmptet = searchtet;
                        ivf.iloc = self.locate(steinerpt, &mut tmptet, 0);

                        if ivf.iloc == ONVERTEX {
                            // the origin of tmptet is co-incident with this Steiner point.
                            searchtet = tmptet;
                        } else {
                            // Make sure that we can split the crossing edge/face (a,b,d).
                            if dir == ACROSSFACE {
                                ivf.iloc = ONFACE;
                            } else if dir == ACROSSEDGE {
                                ivf.iloc = ONEDGE;
                            } else {
                                terminatetetgen(2);
                            }
                        }

                        ivf.bowywat = 1;
                        ivf.lawson = 2; // do recover delaunay.
                        ivf.rejflag = 0;
                        ivf.chkencflag = 0;
                        ivf.sloc = ONEDGE; // "searchsh" must be the subedge.
                        ivf.sbowywat = 1; // split subface mesh separately, new subfaces
                        // are pushed into "subfacestack".
                        ivf.splitbdflag = 0;
                        ivf.validflag = 1;
                        ivf.respectbdflag = 1;
                        ivf.assignmeshsize = self.b.metric;

                        // searchsh may contain a missing segment.
                        // After splitting this subface, this segment must also be split.
                        //   the two missing subsegments are stored in "subsegstack".
                        let mut misseg = self.sspivot(searchsh);
                        let splitseg_flag = misseg.sh != NULL;
                        if splitseg_flag {
                            self.setpointtype(steinerpt, FREESEGVERTEX); // default is FREEFACETVERTEX.
                            // for create_a_shorter_edge()
                            self.setpoint2sh(steinerpt, sencode(misseg));
                        } else {
                            // for create_a_shorter_edge()
                            self.setpoint2sh(steinerpt, sencode(searchsh));
                        }

                        let inserted = if splitseg_flag { self.insertpoint(steinerpt, &mut searchtet, Some(&mut searchsh), Some(&mut misseg), &mut ivf) } else { self.insertpoint(steinerpt, &mut searchtet, Some(&mut searchsh), None, &mut ivf) };
                        if inserted != 0 {
                            if self.flipstack != 0 {
                                let mut fc = FlipConstraints::default();
                                self.recoverdelaunay(&mut fc);
                            }

                            // Save this Steiner point (for removal).
                            //   Re-use the array 'subvertstack'.
                            self.pl[SUBVERTSTACK].push(steinerpt);

                            if splitseg_flag {
                                self.st_segref_count += 1;
                            } else {
                                self.st_facref_count += 1;
                            }
                            if self.steinerleft > 0 {
                                self.steinerleft -= 1;
                            }

                            success = 1; // This subface has been split.
                        } else {
                            // Failed to insert this point.
                            if ivf.iloc == NEARVERTEX {
                                // Check if this subface is nearly "touched" by an existing
                                //   vertex. If so, report an event.
                                let chkpt = self.org(searchtet);
                                let dist = distance(&self.pt(steinerpt), &self.pt(chkpt)); // for reporting.
                                if !self.issteinerpoint(chkpt) {
                                    if warn {
                                        if splitseg_flag {
                                            eprintln!("Warning:  A segment ({},{}) and a vertex {} are very close.", self.pointmark(self.sorg(searchsh)), self.pointmark(self.sdest(searchsh)), self.pointmark(chkpt));
                                        } else {
                                            eprintln!("Warning:  A facet ({},{},{}) and a vertex {} are very close.", self.pointmark(self.sorg(searchsh)), self.pointmark(self.sdest(searchsh)), self.pointmark(self.sapex(searchsh)), self.pointmark(chkpt));
                                        }
                                        self.report_short_edge_hint(dist);
                                    }
                                    dir = SELF_INTERSECT;
                                }
                            }

                            if (dir != SELF_INTERSECT) && (steinerflag >= 2) {
                                success = 0; // queue this subface.
                                // Failed to split a crossing edge/face.
                                if (ivf.iloc == ONVERTEX) || (ivf.iloc == NEARVERTEX) {
                                    // Get the existing vertex (must be a Steiner point).
                                    if dir == ACROSSEDGE {
                                        let mut idir = DISJOINT;
                                        if self.add_steinerpt_to_recover_edge(startpt, endpt, None, 0, 1, &mut idir) {
                                            // A Steiner point is inserted.
                                            // Push this subface back to stack, to recover it again.
                                            self.fl[SUBFACSTACK].push(searchsh);
                                            success = 1;
                                        }
                                    } else {
                                        // ACROSSFACE: to do...; others: not possible.
                                        terminatetetgen(2);
                                    }
                                } else {
                                    // NULLCAVITY (collect the bad tets) or a bug.
                                    terminatetetgen(2);
                                }
                            } // if (steinerflag >= 2)

                            self.pointdealloc(steinerpt);
                            //success = 0; // queue this subface.
                        }
                    } // if (dir != SELF_INTERSECT)
                } // if ((dir != SELF_INTERSECT) && steinerflag > 0)
            } // if (i == 2) else

            if success != 0 {
                continue; // recover the next subface.
            }

            if dir == SELF_INTERSECT {
                // Found a self-intersection. This subface cannot be recovered.
                // Save it in a separate list, and remove it from the subface pool.
                let v = self.s(searchsh.sh).v;
                let bf = BadFace { ss: searchsh, forg: v[0], fdest: v[1], fapex: v[2], key: self.shellmark(searchsh) as Real, ..BadFace::default() };
                self.skipped_facet_list.get_or_insert_with(Vec::new).push(bf);
                self.smarktest3(searchsh); // do not recover it later.
                continue; // recover the next subface.
            }

            // This subface is missing.
            if steinerflag >= 2 {
                terminatetetgen(2);
            } // if (steinerflag >= 2)

            // Save this subface to recover it later.
            if misshlist != NULL_FL {
                self.fl[misshlist].push(searchsh);
            }
        } // while (subfacstack->objects > 0l)

        0
    }
}
