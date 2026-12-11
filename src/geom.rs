//! Geometric predicates and calculations (tetgen.cxx, `geom_cxx`).
//!
//! Port of TetGen 1.6.1 by Hang Si (WIAS Berlin). AGPL-3.0-or-later.

use crate::mesh::*;

/// `dot()` on the first three entries of a row of a `REAL[4][4]` matrix.
#[inline]
fn dot4(v1: &[Real; 4], v2: &[Real; 4]) -> Real {
    v1[0] * v2[0] + v1[1] * v2[1] + v1[2] * v2[2]
}

/// `cross()` on the first three entries of rows of a `REAL[4][4]` matrix.
#[inline]
fn cross4(v1: &[Real; 4], v2: &[Real; 4]) -> [Real; 3] {
    let a = [v1[0], v1[1], v1[2]];
    let b = [v2[0], v2[1], v2[2]];
    let mut n = [0.0; 3];
    cross(&a, &b, &mut n);
    n
}

/// predicates.cxx:4708 (1.6.1). `det3x3()`.
#[allow(clippy::too_many_arguments)]
#[inline]
fn det3x3(adx: Real, ady: Real, adz: Real, bdx: Real, bdy: Real, bdz: Real, cdx: Real, cdy: Real, cdz: Real) -> Real {
    adx * (bdy * cdz - bdz * cdy) + bdx * (cdy * adz - cdz * ady) + cdx * (ady * bdz - adz * bdy)
}

impl TetgenMesh {
    /// predicates.cxx:4717 (1.6.1). The sub-determinants of the insphere determinant of tet `[pa, pb, pc, pd]` (or,
    /// for a hull tet, `pd` = dummypoint, the normal of `[pa, pb, pc]` and its squared length), for
    /// `insphere_use_subdets()`.
    ///
    /// TetGen uses these only when built with `USE_SUBDETS` (then `maketetrahedron2()` stores them in each tet and
    /// `insert_vertex_bw()` calls `insphere_use_subdets()` instead of `insphere_s()`/`orient3d()`). Nothing in TetGen
    /// 1.6.1 defines it (`tetgen -V` reports 96-byte tets, without the 4 REALs), so the port follows the build without
    /// it, and these are not called.
    #[allow(dead_code)]
    pub fn pre_calculate_insphere(&self, pa: Point, pb: Point, pc: Point, pd: Point, dets: &mut [Real; 4]) {
        let (pa, pb, pc) = (self.pt(pa), self.pt(pb), self.pt(pc));
        if pd != DUMMYPOINT {
            let pd = self.pt(pd);
            let ba_x = pb[0] - pa[0];
            let ba_y = pb[1] - pa[1];
            let ba_z = pb[2] - pa[2];
            let ba_norm = ba_x * ba_x + ba_y * ba_y + ba_z * ba_z;

            let ca_x = pc[0] - pa[0];
            let ca_y = pc[1] - pa[1];
            let ca_z = pc[2] - pa[2];
            let ca_norm = ca_x * ca_x + ca_y * ca_y + ca_z * ca_z;

            let da_x = pd[0] - pa[0];
            let da_y = pd[1] - pa[1];
            let da_z = pd[2] - pa[2];
            let da_norm = da_x * da_x + da_y * da_y + da_z * da_z;

            dets[0] = det3x3(ba_y, ba_z, ba_norm, ca_y, ca_z, ca_norm, da_y, da_z, da_norm);

            dets[1] = det3x3(ba_x, ba_z, ba_norm, ca_x, ca_z, ca_norm, da_x, da_z, da_norm);

            dets[2] = det3x3(ba_x, ba_y, ba_norm, ca_x, ca_y, ca_norm, da_x, da_y, da_norm);

            dets[3] = det3x3(ba_x, ba_y, ba_z, ca_x, ca_y, ca_z, da_x, da_y, da_z);
        } else {
            let mut ab = [0.0; 4];
            let mut ac = [0.0; 4];
            for i in 0..3 {
                ab[i] = pb[i] - pa[i]; //AB
                ac[i] = pc[i] - pa[i]; //AC
            }
            dets[0] = ac[1] * ab[2] - ac[2] * ab[1];
            dets[1] = ac[2] * ab[0] - ac[0] * ab[2];
            dets[2] = ac[0] * ab[1] - ac[1] * ab[0];
            dets[3] = dets[0] * dets[0] + dets[1] * dets[1] + dets[2] * dets[2];
        }
    }

    /// predicates.cxx:4769 (1.6.1). The insphere test (or, for a hull tet, the orientation test) of `pe` against
    /// tet `tet` from its sub-determinants `dets` (TetGen's per-tet `get_polar(tet)`; computed on first use, when
    /// `dets[3] == 0`), falling back to the exact predicates when the result is below the static filter bound.
    ///
    /// Only in TetGen builds with `USE_SUBDETS` (see `pre_calculate_insphere`); not called. Two problems that the
    /// port would have to keep if it used this: the filter bounds are those of the direct formulas, not of these, so
    /// the signs are not guaranteed exact; and the hull-tet fallback calls `orient3d(pts[4], pts[4], pts[6], pe)`
    /// (`pts[4]` twice, so it is always 0) instead of `orient3d(pts[4], pts[5], pts[6], pe)`.
    #[allow(dead_code)]
    pub fn insphere_use_subdets(&self, tet: u32, pe: Point, dets: &mut [Real; 4]) -> Real {
        let pts = self.t(tet).v;
        if dets[3] == 0.0 {
            // Only calculate once.
            self.pre_calculate_insphere(pts[0], pts[1], pts[2], pts[3], dets);
        }

        let pa = self.pt(pts[0]);
        let pe_ = self.pt(pe);

        if pts[3] == DUMMYPOINT {
            let aex = pe_[0] - pa[0];
            let aey = pe_[1] - pa[1];
            let aez = pe_[2] - pa[2];
            let mut det = aex * dets[0] + aey * dets[1] + aez * dets[2];
            if det.abs() > self.pred.o3dstaticfilter {
                return det;
            }
            det = self.orient3d(pts[0], pts[0], pts[2], pe);
            return det;
        }

        let ea_x = pe_[0] - pa[0];
        let ea_y = pe_[1] - pa[1];
        let ea_z = pe_[2] - pa[2];
        let ea_norm = ea_x * ea_x + ea_y * ea_y + ea_z * ea_z;

        let mut det = -ea_x * dets[0] + ea_y * dets[1] - ea_z * dets[2] + ea_norm * dets[3];

        if det.abs() < self.pred.ispstaticfilter {
            det = self.insphere_s(pts[0], pts[1], pts[2], pts[3], pe);
        }
        det
    }

    /// tetgen.cxx:5346 (1.6.1). Insphere test with symbolic perturbation.
    ///
    /// Assumes orient3d(pa, pb, pc, pd) > 0. Returns > 0 if pe lies inside, < 0 if outside the
    /// circumsphere; never zero.
    pub fn insphere_s(&self, pa: Point, pb: Point, pc: Point, pd: Point, pe: Point) -> Real {
        let sign = self.insphere(pa, pb, pc, pd, pe);
        if sign != 0.0 {
            return sign;
        }

        // Symbolic perturbation.
        let mut pt: [Point; 5] = [pa, pb, pc, pd, pe];
        let mut swappt: Point;
        let mut ori_a: Real;
        let mut ori_b: Real;
        let mut swaps: i32;
        let mut count: i32;
        let mut n: i32;

        // Sort the five points such that their indices are in the increasing order (bubble sort).
        swaps = 0; // Record the total number of swaps.
        n = 5;
        loop {
            count = 0;
            n = n - 1;
            for i in 0..n as usize {
                if self.pointmark(pt[i]) > self.pointmark(pt[i + 1]) {
                    swappt = pt[i];
                    pt[i] = pt[i + 1];
                    pt[i + 1] = swappt;
                    count += 1;
                }
            }
            swaps += count;
            if !(count > 0) {
                break;
            } // Continue if some points are swapped.
        }

        ori_a = self.orient3d(pt[1], pt[2], pt[3], pt[4]);
        if ori_a != 0.0 {
            // Flip the sign if there are odd number of swaps.
            if (swaps % 2) != 0 {
                ori_a = -ori_a;
            }
            return ori_a;
        }

        ori_b = -self.orient3d(pt[0], pt[2], pt[3], pt[4]);
        if ori_b == 0.0 {
            terminatetetgen(2);
        }
        // Flip the sign if there are odd number of swaps.
        if (swaps % 2) != 0 {
            ori_b = -ori_b;
        }
        ori_b
    }

    /// tetgen.cxx:5474 (1.6.1). set_above_point3()    Choose a point (`_above_point`) not coplanar with `A`, `B`,
    /// `C`: dummypoint (the bounding box centre) if possible, else one of the three `_above_points`. Returns 0 if
    /// none is.
    pub fn set_above_point3(&mut self, a: Point, b: Point, c: Point) -> i32 {
        let sign = self.orient3d(a, b, c, DUMMYPOINT); // Check dummypoint first.

        if sign != 0.0 {
            self.above_point = DUMMYPOINT;
            return 1;
        }

        for i in 0..3 {
            let sign = self.orient3d(a, b, c, self.above_points[i]);
            if sign != 0.0 {
                self.above_point = self.above_points[i];
                return 1;
            }
        }

        0
    }

    /// tetgen.cxx:5494 (1.6.1). set_above_point4()    `set_above_point3()` on the larger of the faces `[pa, pb, pc]`
    /// and `[pa, pb, pd]`.
    pub fn set_above_point4(&mut self, pa: Point, pb: Point, pc: Point, pd: Point) -> i32 {
        // Select a base.
        let mut n1 = [0.0; 3];
        let mut n2 = [0.0; 3];
        self.facenormal(pa, pb, pc, &mut n1, 1, None);
        let len1 = dot(&n1, &n1); //sqrt(dot(n1, n1));
        self.facenormal(pa, pb, pd, &mut n2, 1, None);
        let len2 = dot(&n2, &n2); //sqrt(dot(n2, n2));
        if len1 > len2 { self.set_above_point3(pa, pb, pc) } else { self.set_above_point3(pa, pb, pd) }
    }

    /// tetgen.cxx:5417 (1.6.1). 4d orientation test with symbolic perturbation.
    ///
    /// Assumes orient3d(pa, pb, pc, pd) > 0. Returns > 0 if pe' lies below, < 0 if above the
    /// hyperplane through the lifted points; never zero.
    #[allow(clippy::too_many_arguments)]
    pub fn orient4d_s(&self, pa: Point, pb: Point, pc: Point, pd: Point, pe: Point, aheight: Real, bheight: Real, cheight: Real, dheight: Real, eheight: Real) -> Real {
        let sign = self.orient4d(pa, pb, pc, pd, pe, aheight, bheight, cheight, dheight, eheight);
        if sign != 0.0 {
            return sign;
        }

        // Symbolic perturbation.
        let mut pt: [Point; 5] = [pa, pb, pc, pd, pe];
        let mut swappt: Point;
        let mut ori_a: Real;
        let mut ori_b: Real;
        let mut swaps: i32;
        let mut count: i32;
        let mut n: i32;

        swaps = 0; // Record the total number of swaps.
        n = 5;
        loop {
            count = 0;
            n = n - 1;
            for i in 0..n as usize {
                if self.pointmark(pt[i]) > self.pointmark(pt[i + 1]) {
                    swappt = pt[i];
                    pt[i] = pt[i + 1];
                    pt[i + 1] = swappt;
                    count += 1;
                }
            }
            swaps += count;
            if !(count > 0) {
                break;
            } // Continue if some points are swapped.
        }

        ori_a = self.orient3d(pt[1], pt[2], pt[3], pt[4]);
        if ori_a != 0.0 {
            // Flip the sign if there are odd number of swaps.
            if (swaps % 2) != 0 {
                ori_a = -ori_a;
            }
            return ori_a;
        }

        ori_b = -self.orient3d(pt[0], pt[2], pt[3], pt[4]);
        if ori_b == 0.0 {
            terminatetetgen(2);
        }
        // Flip the sign if there are odd number of swaps.
        if (swaps % 2) != 0 {
            ori_b = -ori_b;
        }
        ori_b
    }

    /// tetgen.cxx:5535 (1.6.1). `types` has 2 entries, `pos` has 4.
    ///
    /// Triangle-edge intersection test when T = `[A,B,C]` and E = `[P,Q]` are coplanar. If `r` is
    /// NULL, `_above_point` (`set_above_point3`) is the lift point. `R`'s coordinates are kept in `rc`
    /// (`V[2]` is never read).
    #[allow(clippy::too_many_arguments)]
    pub fn tri_edge_2d(&mut self, a: Point, b: Point, c: Point, p: Point, q: Point, r: Point, level: i32, types: &mut [i32], pos: &mut [i32]) -> i32 {
        let u: [Point; 3]; // The permuted vectors of points.
        let v: [Point; 3];
        let pu: [i32; 3]; // The original positions of points.
        let pv: [i32; 3];
        let s_a: Real;
        let s_b: Real;
        let s_c: Real;
        let s1: Real;
        let s2: Real;
        let s3: Real;
        let s4: Real;
        let z1: i32;

        let mut rr = r;
        if rr == NULL {
            // Calculate a lift point.
            if self.set_above_point3(a, b, c) != 0 {
                rr = self.above_point;
            } else {
                terminatetetgen(2); //assert(0); // to do...
            }
        }
        let rc: [Real; 3] = self.pt(rr);

        let (ca, cb, cc, cp, cq) = (self.pt(a), self.pt(b), self.pt(c), self.pt(p), self.pt(q));

        // Test A's, B's, and C's orientations wrt plane PQR.
        s_a = self.orient3d_c(&cp, &cq, &rc, &ca);
        s_b = self.orient3d_c(&cp, &cq, &rc, &cb);
        s_c = self.orient3d_c(&cp, &cq, &rc, &cc);

        // SETVECTOR3(U, ..); SETVECTOR3(V, ..); SETVECTOR3(pu, ..); SETVECTOR3(pv, ..); z1 = ..;
        macro_rules! set {
            ($u0:expr, $u1:expr, $u2:expr; $v0:expr, $v1:expr, $v2:expr;
             $pu0:expr, $pu1:expr, $pu2:expr; $pv0:expr, $pv1:expr, $pv2:expr; $z:expr) => {{
                u = [$u0, $u1, $u2];
                v = [$v0, $v1, $v2];
                pu = [$pu0, $pu1, $pu2];
                pv = [$pv0, $pv1, $pv2];
                z1 = $z;
            }};
        }

        let r = rr;
        if s_a < 0.0 {
            if s_b < 0.0 {
                if s_c < 0.0 {
                    // (---).
                    return 0;
                } else {
                    if s_c > 0.0 {
                        // (--+).
                        // All points are in the right positions.
                        set!(a, b, c; p, q, r; 0, 1, 2; 0, 1, 2; 0); // I3, I2
                    } else {
                        // (--0).
                        set!(a, b, c; p, q, r; 0, 1, 2; 0, 1, 2; 1); // I3, I2
                    }
                }
            } else {
                if s_b > 0.0 {
                    if s_c < 0.0 {
                        // (-+-).
                        set!(c, a, b; p, q, r; 2, 0, 1; 0, 1, 2; 0); // PT = ST, I2
                    } else {
                        if s_c > 0.0 {
                            // (-++).
                            set!(b, c, a; q, p, r; 1, 2, 0; 1, 0, 2; 0); // PT = ST x ST, PL = SL
                        } else {
                            // (-+0).
                            set!(c, a, b; p, q, r; 2, 0, 1; 0, 1, 2; 2); // PT = ST, I2
                        }
                    }
                } else {
                    if s_c < 0.0 {
                        // (-0-).
                        set!(c, a, b; p, q, r; 2, 0, 1; 0, 1, 2; 1); // PT = ST, I2
                    } else {
                        if s_c > 0.0 {
                            // (-0+).
                            set!(b, c, a; q, p, r; 1, 2, 0; 1, 0, 2; 2); // PT = ST x ST, PL = SL
                        } else {
                            // (-00).
                            set!(b, c, a; q, p, r; 1, 2, 0; 1, 0, 2; 3); // PT = ST x ST, PL = SL
                        }
                    }
                }
            }
        } else {
            if s_a > 0.0 {
                if s_b < 0.0 {
                    if s_c < 0.0 {
                        // (+--).
                        set!(b, c, a; p, q, r; 1, 2, 0; 0, 1, 2; 0); // PT = ST x ST, I2
                    } else {
                        if s_c > 0.0 {
                            // (+-+).
                            set!(c, a, b; q, p, r; 2, 0, 1; 1, 0, 2; 0); // PT = ST, PL = SL
                        } else {
                            // (+-0).
                            set!(c, a, b; q, p, r; 2, 0, 1; 1, 0, 2; 2); // PT = ST, PL = SL
                        }
                    }
                } else {
                    if s_b > 0.0 {
                        if s_c < 0.0 {
                            // (++-).
                            set!(a, b, c; q, p, r; 0, 1, 2; 1, 0, 2; 0); // I3, PL = SL
                        } else {
                            if s_c > 0.0 {
                                // (+++).
                                return 0;
                            } else {
                                // (++0).
                                set!(a, b, c; q, p, r; 0, 1, 2; 1, 0, 2; 1); // I3, PL = SL
                            }
                        }
                    } else {
                        // (+0#)
                        if s_c < 0.0 {
                            // (+0-).
                            set!(b, c, a; p, q, r; 1, 2, 0; 0, 1, 2; 2); // PT = ST x ST, I2
                        } else {
                            if s_c > 0.0 {
                                // (+0+).
                                set!(c, a, b; q, p, r; 2, 0, 1; 1, 0, 2; 1); // PT = ST, PL = SL
                            } else {
                                // (+00).
                                set!(b, c, a; p, q, r; 1, 2, 0; 0, 1, 2; 3); // PT = ST x ST, I2
                            }
                        }
                    }
                }
            } else {
                if s_b < 0.0 {
                    if s_c < 0.0 {
                        // (0--).
                        set!(b, c, a; p, q, r; 1, 2, 0; 0, 1, 2; 1); // PT = ST x ST, I2
                    } else {
                        if s_c > 0.0 {
                            // (0-+).
                            set!(a, b, c; p, q, r; 0, 1, 2; 0, 1, 2; 2); // I3, I2
                        } else {
                            // (0-0).
                            set!(c, a, b; q, p, r; 2, 0, 1; 1, 0, 2; 3); // PT = ST, PL = SL
                        }
                    }
                } else {
                    if s_b > 0.0 {
                        if s_c < 0.0 {
                            // (0+-).
                            set!(a, b, c; q, p, r; 0, 1, 2; 1, 0, 2; 2); // I3, PL = SL
                        } else {
                            if s_c > 0.0 {
                                // (0++).
                                set!(b, c, a; q, p, r; 1, 2, 0; 1, 0, 2; 1); // PT = ST x ST, PL = SL
                            } else {
                                // (0+0).
                                set!(c, a, b; p, q, r; 2, 0, 1; 0, 1, 2; 3); // PT = ST, I2
                            }
                        }
                    } else {
                        // (00#)
                        if s_c < 0.0 {
                            // (00-).
                            set!(a, b, c; q, p, r; 0, 1, 2; 1, 0, 2; 3); // I3, PL = SL
                        } else {
                            if s_c > 0.0 {
                                // (00+).
                                set!(a, b, c; p, q, r; 0, 1, 2; 0, 1, 2; 3); // I3, I2
                            } else {
                                // (000)
                                // Not possible unless ABC is degenerate.
                                set!(a, b, c; p, q, r; 0, 1, 2; 0, 1, 2; 4); // I3, I2
                            }
                        }
                    }
                }
            }
        }

        let (u0, u1, u2) = (self.pt(u[0]), self.pt(u[1]), self.pt(u[2]));
        let (v0, v1) = (self.pt(v[0]), self.pt(v[1]));

        s1 = self.orient3d_c(&u0, &u2, &rc, &v1); // A, C, R, Q
        s2 = self.orient3d_c(&u1, &u2, &rc, &v0); // B, C, R, P

        if s1 > 0.0 {
            return 0;
        }
        if s2 < 0.0 {
            return 0;
        }

        if level == 0 {
            return 1; // They are intersected.
        }

        if z1 == 1 {
            if s1 == 0.0 {
                // (0###)
                // C = Q.
                types[0] = SHAREVERT;
                pos[0] = pu[2]; // C
                pos[1] = pv[1]; // Q
                types[1] = DISJOINT;
            } else {
                if s2 == 0.0 {
                    // (#0##)
                    // C = P.
                    types[0] = SHAREVERT;
                    pos[0] = pu[2]; // C
                    pos[1] = pv[0]; // P
                    types[1] = DISJOINT;
                } else {
                    // (-+##)
                    // C in [P, Q].
                    types[0] = ACROSSVERT;
                    pos[0] = pu[2]; // C
                    pos[1] = pv[0]; // [P, Q]
                    types[1] = DISJOINT;
                }
            }
            return 4;
        }

        s3 = self.orient3d_c(&u0, &u2, &rc, &v0); // A, C, R, P
        s4 = self.orient3d_c(&u1, &u2, &rc, &v1); // B, C, R, Q

        if z1 == 0 {
            // (tritri-03)
            if s1 < 0.0 {
                if s3 > 0.0 {
                    if s4 > 0.0 {
                        // [P, Q] overlaps [k, l] (-+++).
                        types[0] = ACROSSEDGE;
                        pos[0] = pu[2]; // [C, A]
                        pos[1] = pv[0]; // [P, Q]
                        types[1] = TOUCHFACE;
                        pos[2] = 3; // [A, B, C]
                        pos[3] = pv[1]; // Q
                    } else {
                        if s4 == 0.0 {
                            // Q = l, [P, Q] contains [k, l] (-++0).
                            types[0] = ACROSSEDGE;
                            pos[0] = pu[2]; // [C, A]
                            pos[1] = pv[0]; // [P, Q]
                            types[1] = TOUCHEDGE;
                            pos[2] = pu[1]; // [B, C]
                            pos[3] = pv[1]; // Q
                        } else {
                            // s4 < 0
                            // [P, Q] contains [k, l] (-++-).
                            types[0] = ACROSSEDGE;
                            pos[0] = pu[2]; // [C, A]
                            pos[1] = pv[0]; // [P, Q]
                            types[1] = ACROSSEDGE;
                            pos[2] = pu[1]; // [B, C]
                            pos[3] = pv[0]; // [P, Q]
                        }
                    }
                } else {
                    if s3 == 0.0 {
                        if s4 > 0.0 {
                            // P = k, [P, Q] in [k, l] (-+0+).
                            types[0] = TOUCHEDGE;
                            pos[0] = pu[2]; // [C, A]
                            pos[1] = pv[0]; // P
                            types[1] = TOUCHFACE;
                            pos[2] = 3; // [A, B, C]
                            pos[3] = pv[1]; // Q
                        } else {
                            if s4 == 0.0 {
                                // [P, Q] = [k, l] (-+00).
                                types[0] = TOUCHEDGE;
                                pos[0] = pu[2]; // [C, A]
                                pos[1] = pv[0]; // P
                                types[1] = TOUCHEDGE;
                                pos[2] = pu[1]; // [B, C]
                                pos[3] = pv[1]; // Q
                            } else {
                                // P = k, [P, Q] contains [k, l] (-+0-).
                                types[0] = TOUCHEDGE;
                                pos[0] = pu[2]; // [C, A]
                                pos[1] = pv[0]; // P
                                types[1] = ACROSSEDGE;
                                pos[2] = pu[1]; // [B, C]
                                pos[3] = pv[0]; // [P, Q]
                            }
                        }
                    } else {
                        // s3 < 0
                        if s2 > 0.0 {
                            if s4 > 0.0 {
                                // [P, Q] in [k, l] (-+-+).
                                types[0] = TOUCHFACE;
                                pos[0] = 3; // [A, B, C]
                                pos[1] = pv[0]; // P
                                types[1] = TOUCHFACE;
                                pos[2] = 3; // [A, B, C]
                                pos[3] = pv[1]; // Q
                            } else {
                                if s4 == 0.0 {
                                    // Q = l, [P, Q] in [k, l] (-+-0).
                                    types[0] = TOUCHFACE;
                                    pos[0] = 3; // [A, B, C]
                                    pos[1] = pv[0]; // P
                                    types[1] = TOUCHEDGE;
                                    pos[2] = pu[1]; // [B, C]
                                    pos[3] = pv[1]; // Q
                                } else {
                                    // s4 < 0
                                    // [P, Q] overlaps [k, l] (-+--).
                                    types[0] = TOUCHFACE;
                                    pos[0] = 3; // [A, B, C]
                                    pos[1] = pv[0]; // P
                                    types[1] = ACROSSEDGE;
                                    pos[2] = pu[1]; // [B, C]
                                    pos[3] = pv[0]; // [P, Q]
                                }
                            }
                        } else {
                            // s2 == 0
                            // P = l (#0##).
                            types[0] = TOUCHEDGE;
                            pos[0] = pu[1]; // [B, C]
                            pos[1] = pv[0]; // P
                            types[1] = DISJOINT;
                        }
                    }
                }
            } else {
                // s1 == 0
                // Q = k (0####)
                types[0] = TOUCHEDGE;
                pos[0] = pu[2]; // [C, A]
                pos[1] = pv[1]; // Q
                types[1] = DISJOINT;
            }
        } else if z1 == 2 {
            // (tritri-23)
            if s1 < 0.0 {
                if s3 > 0.0 {
                    if s4 > 0.0 {
                        // [P, Q] overlaps [A, l] (-+++).
                        types[0] = ACROSSVERT;
                        pos[0] = pu[0]; // A
                        pos[1] = pv[0]; // [P, Q]
                        types[1] = TOUCHFACE;
                        pos[2] = 3; // [A, B, C]
                        pos[3] = pv[1]; // Q
                    } else {
                        if s4 == 0.0 {
                            // Q = l, [P, Q] contains [A, l] (-++0).
                            types[0] = ACROSSVERT;
                            pos[0] = pu[0]; // A
                            pos[1] = pv[0]; // [P, Q]
                            types[1] = TOUCHEDGE;
                            pos[2] = pu[1]; // [B, C]
                            pos[3] = pv[1]; // Q
                        } else {
                            // s4 < 0
                            // [P, Q] contains [A, l] (-++-).
                            types[0] = ACROSSVERT;
                            pos[0] = pu[0]; // A
                            pos[1] = pv[0]; // [P, Q]
                            types[1] = ACROSSEDGE;
                            pos[2] = pu[1]; // [B, C]
                            pos[3] = pv[0]; // [P, Q]
                        }
                    }
                } else {
                    if s3 == 0.0 {
                        if s4 > 0.0 {
                            // P = A, [P, Q] in [A, l] (-+0+).
                            types[0] = SHAREVERT;
                            pos[0] = pu[0]; // A
                            pos[1] = pv[0]; // P
                            types[1] = TOUCHFACE;
                            pos[2] = 3; // [A, B, C]
                            pos[3] = pv[1]; // Q
                        } else {
                            if s4 == 0.0 {
                                // [P, Q] = [A, l] (-+00).
                                types[0] = SHAREVERT;
                                pos[0] = pu[0]; // A
                                pos[1] = pv[0]; // P
                                types[1] = TOUCHEDGE;
                                pos[2] = pu[1]; // [B, C]
                                pos[3] = pv[1]; // Q
                            } else {
                                // s4 < 0
                                // Q = l, [P, Q] in [A, l] (-+0-).
                                types[0] = SHAREVERT;
                                pos[0] = pu[0]; // A
                                pos[1] = pv[0]; // P
                                types[1] = ACROSSEDGE;
                                pos[2] = pu[1]; // [B, C]
                                pos[3] = pv[0]; // [P, Q]
                            }
                        }
                    } else {
                        // s3 < 0
                        // Note: TetGen writes types[0]/pos[0..1] twice in these three
                        //   cases (and leaves types[1] untouched); kept as is.
                        if s2 > 0.0 {
                            if s4 > 0.0 {
                                // [P, Q] in [A, l] (-+-+).
                                types[0] = TOUCHFACE;
                                pos[0] = 3; // [A, B, C]
                                pos[1] = pv[0]; // P
                                types[0] = TOUCHFACE;
                                pos[0] = 3; // [A, B, C]
                                pos[1] = pv[1]; // Q
                            } else {
                                if s4 == 0.0 {
                                    // Q = l, [P, Q] in [A, l] (-+-0).
                                    types[0] = TOUCHFACE;
                                    pos[0] = 3; // [A, B, C]
                                    pos[1] = pv[0]; // P
                                    types[0] = TOUCHEDGE;
                                    pos[0] = pu[1]; // [B, C]
                                    pos[1] = pv[1]; // Q
                                } else {
                                    // s4 < 0
                                    // [P, Q] overlaps [A, l] (-+--).
                                    types[0] = TOUCHFACE;
                                    pos[0] = 3; // [A, B, C]
                                    pos[1] = pv[0]; // P
                                    types[0] = ACROSSEDGE;
                                    pos[0] = pu[1]; // [B, C]
                                    pos[1] = pv[0]; // [P, Q]
                                }
                            }
                        } else {
                            // s2 == 0
                            // P = l (#0##).
                            types[0] = TOUCHEDGE;
                            pos[0] = pu[1]; // [B, C]
                            pos[1] = pv[0]; // P
                            types[1] = DISJOINT;
                        }
                    }
                }
            } else {
                // s1 == 0
                // Q = A (0###).
                types[0] = SHAREVERT;
                pos[0] = pu[0]; // A
                pos[1] = pv[1]; // Q
                types[1] = DISJOINT;
            }
        } else if z1 == 3 {
            // (tritri-33)
            if s1 < 0.0 {
                if s3 > 0.0 {
                    if s4 > 0.0 {
                        // [P, Q] overlaps [A, B] (-+++).
                        types[0] = ACROSSVERT;
                        pos[0] = pu[0]; // A
                        pos[1] = pv[0]; // [P, Q]
                        types[1] = TOUCHEDGE;
                        pos[2] = pu[0]; // [A, B]
                        pos[3] = pv[1]; // Q
                    } else {
                        if s4 == 0.0 {
                            // Q = B, [P, Q] contains [A, B] (-++0).
                            types[0] = ACROSSVERT;
                            pos[0] = pu[0]; // A
                            pos[1] = pv[0]; // [P, Q]
                            types[1] = SHAREVERT;
                            pos[2] = pu[1]; // B
                            pos[3] = pv[1]; // Q
                        } else {
                            // s4 < 0
                            // [P, Q] contains [A, B] (-++-).
                            types[0] = ACROSSVERT;
                            pos[0] = pu[0]; // A
                            pos[1] = pv[0]; // [P, Q]
                            types[1] = ACROSSVERT;
                            pos[2] = pu[1]; // B
                            pos[3] = pv[0]; // [P, Q]
                        }
                    }
                } else {
                    if s3 == 0.0 {
                        if s4 > 0.0 {
                            // P = A, [P, Q] in [A, B] (-+0+).
                            types[0] = SHAREVERT;
                            pos[0] = pu[0]; // A
                            pos[1] = pv[0]; // P
                            types[1] = TOUCHEDGE;
                            pos[2] = pu[0]; // [A, B]
                            pos[3] = pv[1]; // Q
                        } else {
                            if s4 == 0.0 {
                                // [P, Q] = [A, B] (-+00).
                                types[0] = SHAREEDGE;
                                pos[0] = pu[0]; // [A, B]
                                pos[1] = pv[0]; // [P, Q]
                                types[1] = DISJOINT;
                            } else {
                                // s4 < 0
                                // P= A, [P, Q] in [A, B] (-+0-).
                                types[0] = SHAREVERT;
                                pos[0] = pu[0]; // A
                                pos[1] = pv[0]; // P
                                types[1] = ACROSSVERT;
                                pos[2] = pu[1]; // B
                                pos[3] = pv[0]; // [P, Q]
                            }
                        }
                    } else {
                        // s3 < 0
                        if s2 > 0.0 {
                            if s4 > 0.0 {
                                // [P, Q] in [A, B] (-+-+).
                                types[0] = TOUCHEDGE;
                                pos[0] = pu[0]; // [A, B]
                                pos[1] = pv[0]; // P
                                types[1] = TOUCHEDGE;
                                pos[2] = pu[0]; // [A, B]
                                pos[3] = pv[1]; // Q
                            } else {
                                if s4 == 0.0 {
                                    // Q = B, [P, Q] in [A, B] (-+-0).
                                    types[0] = TOUCHEDGE;
                                    pos[0] = pu[0]; // [A, B]
                                    pos[1] = pv[0]; // P
                                    types[1] = SHAREVERT;
                                    pos[2] = pu[1]; // B
                                    pos[3] = pv[1]; // Q
                                } else {
                                    // s4 < 0
                                    // [P, Q] overlaps [A, B] (-+--).
                                    types[0] = TOUCHEDGE;
                                    pos[0] = pu[0]; // [A, B]
                                    pos[1] = pv[0]; // P
                                    types[1] = ACROSSVERT;
                                    pos[2] = pu[1]; // B
                                    pos[3] = pv[0]; // [P, Q]
                                }
                            }
                        } else {
                            // s2 == 0
                            // P = B (#0##).
                            types[0] = SHAREVERT;
                            pos[0] = pu[1]; // B
                            pos[1] = pv[0]; // P
                            types[1] = DISJOINT;
                        }
                    }
                }
            } else {
                // s1 == 0
                // Q = A (0###).
                types[0] = SHAREVERT;
                pos[0] = pu[0]; // A
                pos[1] = pv[1]; // Q
                types[1] = DISJOINT;
            }
        }

        4
    }

    /// tetgen.cxx:6133 (1.6.1). `r` may be NULL.
    #[allow(clippy::too_many_arguments)]
    pub fn tri_edge_tail(&mut self, a: Point, b: Point, c: Point, p: Point, q: Point, r: Point, sp: Real, sq: Real, level: i32, types: &mut [i32], pos: &mut [i32]) -> i32 {
        let mut u: [Point; 3] = [NULL; 3];
        let mut v: [Point; 3] = [NULL; 3];
        let mut pu: [i32; 3] = [0; 3];
        let mut pv: [i32; 3] = [0; 3];
        let s1: Real;
        let s2: Real;
        let s3: Real;
        let z1: i32;

        if sp < 0.0 {
            if sq < 0.0 {
                // (--) disjoint
                return 0;
            } else {
                if sq > 0.0 {
                    // (-+)
                    u = [a, b, c];
                    v = [p, q, r];
                    pu = [0, 1, 2];
                    pv = [0, 1, 2];
                    z1 = 0;
                } else {
                    // (-0)
                    u = [a, b, c];
                    v = [p, q, r];
                    pu = [0, 1, 2];
                    pv = [0, 1, 2];
                    z1 = 1;
                }
            }
        } else {
            if sp > 0.0 {
                // (+-)
                if sq < 0.0 {
                    u = [a, b, c];
                    v = [q, p, r]; // P and Q are flipped.
                    pu = [0, 1, 2];
                    pv = [1, 0, 2];
                    z1 = 0;
                } else {
                    if sq > 0.0 {
                        // (++) disjoint
                        return 0;
                    } else {
                        // (+0)
                        u = [b, a, c]; // A and B are flipped.
                        v = [p, q, r];
                        pu = [1, 0, 2];
                        pv = [0, 1, 2];
                        z1 = 1;
                    }
                }
            } else {
                // sP == 0
                if sq < 0.0 {
                    // (0-)
                    u = [a, b, c];
                    v = [q, p, r]; // P and Q are flipped.
                    pu = [0, 1, 2];
                    pv = [1, 0, 2];
                    z1 = 1;
                } else {
                    if sq > 0.0 {
                        // (0+)
                        u = [b, a, c]; // A and B are flipped.
                        v = [q, p, r]; // P and Q are flipped.
                        pu = [1, 0, 2];
                        pv = [1, 0, 2];
                        z1 = 1;
                    } else {
                        // (00)
                        // A, B, C, P, and Q are coplanar.
                        z1 = 2;
                    }
                }
            }
        }

        if z1 == 2 {
            // The triangle and the edge are coplanar.
            return self.tri_edge_2d(a, b, c, p, q, r, level, types, pos);
        }

        s1 = self.orient3d(u[0], u[1], v[0], v[1]);
        if s1 < 0.0 {
            return 0;
        }

        s2 = self.orient3d(u[1], u[2], v[0], v[1]);
        if s2 < 0.0 {
            return 0;
        }

        s3 = self.orient3d(u[2], u[0], v[0], v[1]);
        if s3 < 0.0 {
            return 0;
        }

        if level == 0 {
            return 1; // The are intersected.
        }

        types[0] = DISJOINT;
        types[1] = DISJOINT; // No second intersection point.
        pos[0] = 0;
        pos[1] = 0;
        pos[2] = 0;
        pos[3] = 0;

        if z1 == 0 {
            if s1 > 0.0 {
                if s2 > 0.0 {
                    if s3 > 0.0 {
                        // (+++)
                        // [P, Q] passes interior of [A, B, C].
                        types[0] = ACROSSFACE;
                        pos[0] = 3; // interior of [A, B, C]
                        pos[1] = 0; // [P, Q]
                    } else {
                        // s3 == 0 (++0)
                        // [P, Q] intersects [C, A].
                        types[0] = ACROSSEDGE;
                        pos[0] = pu[2]; // [C, A]
                        pos[1] = 0; // [P, Q]
                    }
                } else {
                    // s2 == 0
                    if s3 > 0.0 {
                        // (+0+)
                        // [P, Q] intersects [B, C].
                        types[0] = ACROSSEDGE;
                        pos[0] = pu[1]; // [B, C]
                        pos[1] = 0; // [P, Q]
                    } else {
                        // s3 == 0 (+00)
                        // [P, Q] passes C.
                        types[0] = ACROSSVERT;
                        pos[0] = pu[2]; // C
                        pos[1] = 0; // [P, Q]
                    }
                }
            } else {
                // s1 == 0
                if s2 > 0.0 {
                    if s3 > 0.0 {
                        // (0++)
                        // [P, Q] intersects [A, B].
                        types[0] = ACROSSEDGE;
                        pos[0] = pu[0]; // [A, B]
                        pos[1] = 0; // [P, Q]
                    } else {
                        // s3 == 0 (0+0)
                        // [P, Q] passes A.
                        types[0] = ACROSSVERT;
                        pos[0] = pu[0]; // A
                        pos[1] = 0; // [P, Q]
                    }
                } else {
                    // s2 == 0
                    if s3 > 0.0 {
                        // (00+)
                        // [P, Q] passes B.
                        types[0] = ACROSSVERT;
                        pos[0] = pu[1]; // B
                        pos[1] = 0; // [P, Q]
                    }
                }
            }
        } else {
            // z1 == 1
            if s1 > 0.0 {
                if s2 > 0.0 {
                    if s3 > 0.0 {
                        // (+++)
                        // Q lies in [A, B, C].
                        types[0] = TOUCHFACE;
                        pos[0] = 0; // [A, B, C]
                        pos[1] = pv[1]; // Q
                    } else {
                        // s3 == 0 (++0)
                        // Q lies on [C, A].
                        types[0] = TOUCHEDGE;
                        pos[0] = pu[2]; // [C, A]
                        pos[1] = pv[1]; // Q
                    }
                } else {
                    // s2 == 0
                    if s3 > 0.0 {
                        // (+0+)
                        // Q lies on [B, C].
                        types[0] = TOUCHEDGE;
                        pos[0] = pu[1]; // [B, C]
                        pos[1] = pv[1]; // Q
                    } else {
                        // s3 == 0 (+00)
                        // Q = C.
                        types[0] = SHAREVERT;
                        pos[0] = pu[2]; // C
                        pos[1] = pv[1]; // Q
                    }
                }
            } else {
                // s1 == 0
                if s2 > 0.0 {
                    if s3 > 0.0 {
                        // (0++)
                        // Q lies on [A, B].
                        types[0] = TOUCHEDGE;
                        pos[0] = pu[0]; // [A, B]
                        pos[1] = pv[1]; // Q
                    } else {
                        // s3 == 0 (0+0)
                        // Q = A.
                        types[0] = SHAREVERT;
                        pos[0] = pu[0]; // A
                        pos[1] = pv[1]; // Q
                    }
                } else {
                    // s2 == 0
                    if s3 > 0.0 {
                        // (00+)
                        // Q = B.
                        types[0] = SHAREVERT;
                        pos[0] = pu[1]; // B
                        pos[1] = pv[1]; // Q
                    }
                }
            }
        }

        // T and E intersect in a single point.
        2
    }

    /// tetgen.cxx:6333 (1.6.1). `r` may be NULL.
    ///
    /// Triangle-edge intersection test. Returns 0 (disjoint), 1 (intersect, level 0),
    /// 2 (not coplanar, single point), 4 (coplanar).
    #[allow(clippy::too_many_arguments)]
    pub fn tri_edge_test(&mut self, a: Point, b: Point, c: Point, p: Point, q: Point, r: Point, level: i32, types: &mut [i32], pos: &mut [i32]) -> i32 {
        // Test the locations of P and Q with respect to ABC.
        let sp = self.orient3d(a, b, c, p);
        let sq = self.orient3d(a, b, c, q);

        self.tri_edge_tail(a, b, c, p, q, r, sp, sq, level, types, pos)
    }

    /// tetgen.cxx:6507 (1.6.1). LU decomposition with partial pivoting and implicit row exchanges.
    ///
    /// `lu[N..n+N-1][N..n+N-1]` is replaced by the LU decomposition of a row permutation of
    /// itself; `ps` records the permutation; `d` is +1/-1 (parity of row interchanges).
    /// Returns false if the matrix is singular.
    #[inline(always)]
    pub fn lu_decmp(&self, lu: &mut [[Real; 4]; 4], n: i32, ps: &mut [i32; 4], d: &mut Real, nn: i32) -> bool {
        let mut scales: [Real; 4] = [0.0; 4];
        let mut pivot: Real;
        let mut biggest: Real;
        let mut mult: Real;
        let mut tempf: Real;
        let mut pivotindex: i32 = 0;
        let mut j: i32;

        *d = 1.0; // No row interchanges yet.

        let mut i = nn;
        while i < n + nn {
            // For each row.
            // Find the largest element in each row for row equilibration
            biggest = 0.0;
            j = nn;
            while j < n + nn {
                tempf = lu[i as usize][j as usize].abs();
                if biggest < tempf {
                    biggest = tempf;
                }
                j += 1;
            }
            if biggest != 0.0 {
                scales[i as usize] = 1.0 / biggest;
            } else {
                scales[i as usize] = 0.0;
                return false; // Zero row: singular matrix.
            }
            ps[i as usize] = i; // Initialize pivot sequence.
            i += 1;
        }

        let mut k = nn;
        while k < n + nn - 1 {
            // For each column.
            // Find the largest element in each column to pivot around.
            biggest = 0.0;
            i = k;
            while i < n + nn {
                tempf = lu[ps[i as usize] as usize][k as usize].abs() * scales[ps[i as usize] as usize];
                if biggest < tempf {
                    biggest = tempf;
                    pivotindex = i;
                }
                i += 1;
            }
            if biggest == 0.0 {
                return false; // Zero column: singular matrix.
            }
            if pivotindex != k {
                // Update pivot sequence.
                j = ps[k as usize];
                ps[k as usize] = ps[pivotindex as usize];
                ps[pivotindex as usize] = j;
                *d = -(*d); // ...and change the parity of d.
            }

            // Pivot, eliminating an extra variable  each time
            pivot = lu[ps[k as usize] as usize][k as usize];
            i = k + 1;
            while i < n + nn {
                let pi = ps[i as usize] as usize;
                mult = lu[pi][k as usize] / pivot;
                lu[pi][k as usize] = mult;
                if mult != 0.0 {
                    let pk = ps[k as usize] as usize;
                    j = k + 1;
                    while j < n + nn {
                        lu[pi][j as usize] -= mult * lu[pk][j as usize];
                        j += 1;
                    }
                }
                i += 1;
            }
            k += 1;
        }

        // (lu[ps[n + N - 1]][n + N - 1] == 0.0) ==> A is singular.
        lu[ps[(n + nn - 1) as usize] as usize][(n + nn - 1) as usize] != 0.0
    }

    /// tetgen.cxx:6580 (1.6.1). `b` has at least `n` entries.
    ///
    /// Solves Ax = b with the LU decomposition from `lu_decmp`; `b` returns the solution.
    #[inline(always)]
    pub fn lu_solve(&self, lu: &[[Real; 4]; 4], n: i32, ps: &[i32; 4], b: &mut [Real], nn: i32) {
        let mut i: i32;
        let mut j: i32;
        let mut x: [Real; 4] = [0.0; 4];
        let mut dot: Real;

        i = nn;
        while i < n + nn {
            x[i as usize] = 0.0;
            i += 1;
        }

        // Vector reduction using U triangular matrix.
        i = nn;
        while i < n + nn {
            dot = 0.0;
            j = nn;
            while j < i + nn {
                dot += lu[ps[i as usize] as usize][j as usize] * x[j as usize];
                j += 1;
            }
            x[i as usize] = b[ps[i as usize] as usize] - dot;
            i += 1;
        }

        // Back substitution, in L triangular matrix.
        i = n + nn - 1;
        while i >= nn {
            dot = 0.0;
            j = i + 1;
            while j < n + nn {
                dot += lu[ps[i as usize] as usize][j as usize] * x[j as usize];
                j += 1;
            }
            x[i as usize] = (x[i as usize] - dot) / lu[ps[i as usize] as usize][i as usize];
            i -= 1;
        }

        i = nn;
        while i < n + nn {
            b[i as usize] = x[i as usize];
            i += 1;
        }
    }

    /// tetgen.cxx:6618 (1.6.1). 3D in-circle test.
    ///
    /// Negative if pd is inside the circumcircle of `[pa, pb, pc]`. Assumes `[a,b]` is the common
    /// edge of the triangles `[a,b,c]` and `[b,a,d]`.
    pub fn incircle3d(&self, pa: Point, pb: Point, pc: Point, pd: Point) -> Real {
        let mut area2: [Real; 2] = [0.0; 2];
        let mut n1 = [0.0; 3];
        let mut n2 = [0.0; 3];
        let mut c = [0.0; 3];
        let mut sign: Real;
        let mut r: Real = 0.0;
        let d: Real;

        // Calculate the areas of the two triangles [a, b, c] and [b, a, d].
        self.facenormal(pa, pb, pc, &mut n1, 1, None);
        area2[0] = dot(&n1, &n1);
        self.facenormal(pb, pa, pd, &mut n2, 1, None);
        area2[1] = dot(&n2, &n2);

        if area2[0] > area2[1] {
            // Choose [a, b, c] as the base triangle.
            self.circumsphere(&self.pt(pa), &self.pt(pb), &self.pt(pc), None, &mut c, Some(&mut r));
            d = distance(&c, &self.pt(pd));
        } else {
            // Choose [b, a, d] as the base triangle.
            if area2[1] > 0.0 {
                self.circumsphere(&self.pt(pb), &self.pt(pa), &self.pt(pd), None, &mut c, Some(&mut r));
                d = distance(&c, &self.pt(pc));
            } else {
                // The four points are collinear. This case only happens on the boundary.
                return 0.0; // Return "not inside".
            }
        }

        sign = d - r;
        if sign.abs() / r < self.b.epsilon {
            sign = 0.0;
        }

        sign
    }

    /// tetgen.cxx:6669 (1.6.1). Normal of face abc (Burdakov's choice of the two shortest edges if
    /// `pivot > 0`); `lav` returns the average edge length if `pivot` is set.
    pub fn facenormal(&self, pa: Point, pb: Point, pc: Point, n: &mut [Real; 3], pivot: i32, lav: Option<&mut Real>) {
        self.facenormal_c(&self.pt(pa), &self.pt(pb), &self.pt(pc), n, pivot, lav);
    }

    /// `facenormal()` on raw coordinates (TetGen calls it with `REAL *` too, e.g. in
    /// `planelineint`).
    fn facenormal_c(&self, pa: &[Real; 3], pb: &[Real; 3], pc: &[Real; 3], n: &mut [Real; 3], pivot: i32, lav: Option<&mut Real>) {
        let mut v1 = [0.0; 3];
        let mut v2 = [0.0; 3];
        let mut v3 = [0.0; 3];
        let pv1: &[Real; 3];
        let pv2: &[Real; 3];
        let l1: Real;
        let l2: Real;
        let l3: Real;

        v1[0] = pb[0] - pa[0]; // edge vector v1: a->b
        v1[1] = pb[1] - pa[1];
        v1[2] = pb[2] - pa[2];
        v2[0] = pa[0] - pc[0]; // edge vector v2: c->a
        v2[1] = pa[1] - pc[1];
        v2[2] = pa[2] - pc[2];

        // Default, normal is calculated by: v1 x (-v2) (see Fig. fnormal).
        if pivot > 0 {
            // Choose edge vectors by Burdakov's algorithm.
            v3[0] = pc[0] - pb[0]; // edge vector v3: b->c
            v3[1] = pc[1] - pb[1];
            v3[2] = pc[2] - pb[2];
            l1 = dot(&v1, &v1);
            l2 = dot(&v2, &v2);
            l3 = dot(&v3, &v3);
            // Sort the three edge lengths.
            if l1 < l2 {
                if l2 < l3 {
                    pv1 = &v1;
                    pv2 = &v2; // n = v1 x (-v2).
                } else {
                    pv1 = &v3;
                    pv2 = &v1; // n = v3 x (-v1).
                }
            } else {
                if l1 < l3 {
                    pv1 = &v1;
                    pv2 = &v2; // n = v1 x (-v2).
                } else {
                    pv1 = &v2;
                    pv2 = &v3; // n = v2 x (-v3).
                }
            }
            if let Some(lav) = lav {
                // return the average edge length.
                *lav = (l1.sqrt() + l2.sqrt() + l3.sqrt()) / 3.0;
            }
        } else {
            pv1 = &v1;
            pv2 = &v2; // n = v1 x (-v2).
        }

        // Calculate the face normal.
        cross(pv1, pv2, n);
        // Inverse the direction;
        n[0] = -n[0];
        n[1] = -n[1];
        n[2] = -n[2];
    }

    /// tetgen.cxx:6732 (1.6.1). The dihedral angle (0 to 2 PI) between the faces (pa, pb, pc1) and (pa, pb, pc2).
    pub fn facedihedral(&self, pa: Point, pb: Point, pc1: Point, pc2: Point) -> Real {
        let mut n1 = [0.0; 3];
        let mut n2 = [0.0; 3];

        self.facenormal(pa, pb, pc1, &mut n1, 1, None);
        self.facenormal(pa, pb, pc2, &mut n2, 1, None);
        let n1len = dot(&n1, &n1).sqrt();
        let n2len = dot(&n2, &n2).sqrt();
        let mut costheta = dot(&n1, &n2) / (n1len * n2len);
        // Be careful rounding error!
        if costheta > 1.0 {
            costheta = 1.0;
        } else if costheta < -1.0 {
            costheta = -1.0;
        }
        let mut theta = costheta.acos();
        let ori = self.orient3d(pa, pb, pc1, pc2);
        if ori > 0.0 {
            theta = 2.0 * PI - theta;
        }

        theta
    }

    /// tetgen.cxx:6759 (1.6.1). The cosine of the dihedral angle between the faces (pa, pb, pc1) and (pa, pb, pc2).
    pub fn cos_facedihedral(&self, pa: Point, pb: Point, pc1: Point, pc2: Point) -> Real {
        let mut n1 = [0.0; 3];
        let mut n2 = [0.0; 3];

        self.facenormal(pa, pb, pc1, &mut n1, 1, None);
        self.facenormal(pa, pb, pc2, &mut n2, 1, None);
        let n1len = dot(&n1, &n1).sqrt();
        let n2len = dot(&n2, &n2).sqrt();
        let mut costheta = dot(&n1, &n2) / (n1len * n2len);
        // Be careful rounding error!
        if costheta > 1.0 {
            costheta = 1.0;
        } else if costheta < -1.0 {
            costheta = -1.0;
        }

        costheta
    }

    /// tetgen.cxx:6837 (1.6.1). The interior angle (0 to PI) between o->p1 and o->p2; with `n`, (0 to 2 PI) seen from
    /// `o + n`.
    pub fn interiorangle(&self, o: &[Real; 3], p1: &[Real; 3], p2: &[Real; 3], n: Option<&[Real; 3]>) -> Real {
        let v1 = [p1[0] - o[0], p1[1] - o[1], p1[2] - o[2]];
        let v2 = [p2[0] - o[0], p2[1] - o[1], p2[2] - o[2]];
        let len1 = dot(&v1, &v1).sqrt();
        let len2 = dot(&v2, &v2).sqrt();
        let lenlen = len1 * len2;

        let mut costheta = dot(&v1, &v2) / lenlen;
        if costheta > 1.0 {
            costheta = 1.0; // Roundoff.
        } else if costheta < -1.0 {
            costheta = -1.0; // Roundoff.
        }
        let mut theta = costheta.acos();
        if let Some(n) = n {
            // Get a point above the face (o, p1, p2);
            let np = [o[0] + n[0], o[1] + n[1], o[2] + n[2]];
            // Adjust theta (0 - 2 * PI).
            let ori = self.orient3d_c(p1, o, &np, p2);
            if ori > 0.0 {
                theta = 2.0 * PI - theta;
            }
        }

        theta
    }

    /// tetgen.cxx:6876 (1.6.1). The cosine of the interior angle between o->p1 and o->p2.
    pub fn cos_interiorangle(&self, o: &[Real; 3], p1: &[Real; 3], p2: &[Real; 3]) -> Real {
        let v1 = [p1[0] - o[0], p1[1] - o[1], p1[2] - o[2]];
        let v2 = [p2[0] - o[0], p2[1] - o[1], p2[2] - o[2]];
        let len1 = dot(&v1, &v1).sqrt();
        let len2 = dot(&v2, &v2).sqrt();
        let lenlen = len1 * len2;

        let mut costheta = dot(&v1, &v2) / lenlen;

        if costheta > 1.0 {
            costheta = 1.0; // Roundoff.
        } else if costheta < -1.0 {
            costheta = -1.0; // Roundoff.
        }

        costheta
    }

    /// tetgen.cxx:32010 (1.6.1). The quality of a tet, into `bf`: `key` the aspect ratio (1e30 if flat), `cent[0]` /
    /// `cent[1]` the cosines of the largest / smallest dihedral angles, `cent[2]` the longest/shortest edge ratio,
    /// `cent[3]` the shortest edge, `cent[4]` the volume, `ss.shver` the number of large dihedral angles, `tt.ver` the
    /// edge with the largest one. The tet is `chktet` (its vertices, or its face with `oppo_pt`), or with `chktet`
    /// NULL the points already in `bf`. Returns false if the tet is degenerate or inverted.
    pub fn get_tetqual(&self, chktet: Option<&TriFace>, oppo_pt: Point, bf: &mut BadFace) -> bool {
        if let Some(chktet) = chktet {
            *bf = BadFace::default(); // bf->init()
            if oppo_pt == NULL {
                let ppt = self.t(chktet.tet).v;
                bf.forg = ppt[0]; // pa
                bf.fdest = ppt[1]; // pb
                bf.fapex = ppt[2]; // pc
                bf.foppo = ppt[3]; // pd
            } else {
                bf.forg = self.org(*chktet);
                bf.fdest = self.dest(*chktet);
                bf.fapex = self.apex(*chktet);
                bf.foppo = oppo_pt;
            }
        }

        let x = [self.pt(bf.forg), self.pt(bf.fdest), self.pt(bf.fapex), self.pt(bf.foppo)];
        self.get_tetqual_core(chktet, x, bf)
    }

    /// `get_tetqual(chktet, oppo_pt, bf)` where TetGen passes a coordinate array (`REAL[3]`) as `oppo_pt`
    /// (`collapse_edge_to_improve()`). `bf.foppo` is left NULL.
    pub fn get_tetqual_c(&self, chktet: &TriFace, oppo_pt: &[Real; 3], bf: &mut BadFace) -> bool {
        *bf = BadFace::default(); // bf->init()
        bf.forg = self.org(*chktet);
        bf.fdest = self.dest(*chktet);
        bf.fapex = self.apex(*chktet);
        let x = [self.pt(bf.forg), self.pt(bf.fdest), self.pt(bf.fapex), *oppo_pt];
        self.get_tetqual_core(Some(chktet), x, bf)
    }

    /// `get_tetqual(pa, pb, pc, pd, bf)` (tetgen.cxx:32173, 1.6.1) where TetGen passes a coordinate array as `pd`
    /// (`move_vertex_to_improve()`). `bf.foppo` is left NULL.
    pub fn get_tetqual4_c(&self, pa: Point, pb: Point, pc: Point, pd: &[Real; 3], bf: &mut BadFace) -> bool {
        *bf = BadFace::default(); // bf->init()
        bf.forg = pa;
        bf.fdest = pb;
        bf.fapex = pc;
        let x = [self.pt(pa), self.pt(pb), self.pt(pc), *pd];
        self.get_tetqual_core(None, x, bf)
    }

    /// The body of `get_tetqual()` on the coordinates `x` of `forg`, `fdest`, `fapex`, `foppo`.
    fn get_tetqual_core(&self, chktet: Option<&TriFace>, x: [[Real; 3]; 4], bf: &mut BadFace) -> bool {
        // Used later for classifying tet shape.
        bf.cent[4] = 0.0;
        bf.cent[5] = 0.0;
        bf.ss.shver = 0;

        let mut a = [[0.0; 4]; 4];
        let mut rhs = [0.0; 4];
        let mut d: Real = 0.0;
        let mut indx = [0i32; 4];
        let [forg, fdest, fapex, foppo] = x;

        // get the entries of A[3][3].
        for i in 0..3 {
            a[0][i] = forg[i] - foppo[i]; // d->a vec
        }
        for i in 0..3 {
            a[1][i] = fdest[i] - foppo[i]; // d->b vec
        }
        for i in 0..3 {
            a[2][i] = fapex[i] - foppo[i]; // d->c vec
        }

        // Get the max-min edge length
        let mut l = [0.0; 6];
        let mut vab = [0.0; 3];
        let mut vbc = [0.0; 3];
        let mut vca = [0.0; 3];
        for i in 0..3 {
            vab[i] = fdest[i] - forg[i]; // a->b vec
        }
        for i in 0..3 {
            vbc[i] = fapex[i] - fdest[i]; // b->c vec
        }
        for i in 0..3 {
            vca[i] = forg[i] - fapex[i]; // c->a vec
        }

        // Use the idx2edge
        let a0 = [a[0][0], a[0][1], a[0][2]];
        let a1 = [a[1][0], a[1][1], a[1][2]];
        let a2 = [a[2][0], a[2][1], a[2][2]];
        l[0] = dot(&a2, &a2); // edge c,d
        l[1] = dot(&a0, &a0); // edge a,d
        l[2] = dot(&vab, &vab); // edge a,b
        l[3] = dot(&vbc, &vbc); // edge b,c
        l[4] = dot(&a1, &a1); // edge b,d
        l[5] = dot(&vca, &vca); // edge a,c

        let mut lmax = l[0];
        let mut lmin = l[0];
        for i in 1..6 {
            lmax = if lmax < l[i] { l[i] } else { lmax };
            lmin = if lmin > l[i] { l[i] } else { lmin };
        }

        lmax = lmax.sqrt();
        lmin = lmin.sqrt();

        // Caluclate the Lmax / Lmin edge ratio (to detect very short edge).
        bf.cent[2] = lmax / lmin;
        bf.cent[3] = lmin;

        // Calculate the normals and heights.
        let mut n = [[0.0; 3]; 4]; // The normals of the four faces.
        let mut h = [0.0; 4]; // H[i] is the inverse of the height of its corresponding face.
        let mut flat_flag = false;

        if self.lu_decmp(&mut a, 3, &mut indx, &mut d, 0) {
            // Get the volume of this tet.
            bf.cent[4] = (a[indx[0] as usize][0] * a[indx[1] as usize][1] * a[indx[2] as usize][2]).abs();
            if bf.cent[4] > 0.0 {
                // Compute the inverse of matrix A, to get 3 normals of the 4 faces.
                for j in 0..3 {
                    for i in 0..3 {
                        rhs[i] = 0.0;
                    }
                    rhs[j] = 1.0; // Positive means the inside direction
                    self.lu_solve(&a, 3, &indx, &mut rhs, 0);
                    for i in 0..3 {
                        n[j][i] = rhs[i];
                    }
                }
                // Get the fourth normal by summing up the first three.
                for i in 0..3 {
                    n[3][i] = -n[0][i] - n[1][i] - n[2][i];
                }
            } else {
                // This is a very flat tet.
                flat_flag = true;
            }
        } else {
            flat_flag = true;
        }

        if flat_flag {
            // This tet is nearly degenerate.
            bf.cent[4] = self.pred.orient3dexact(&fdest, &forg, &fapex, &foppo);
            if bf.cent[4] <= 0.0 {
                return false; // degenerated or inverted.
            }
            // Calculate the normals of the four faces.
            self.facenormal_c(&fapex, &fdest, &foppo, &mut n[0], 1, None); // face [c,b,d]
            self.facenormal_c(&forg, &fapex, &foppo, &mut n[1], 1, None); // face [a,c,d]
            self.facenormal_c(&fdest, &forg, &foppo, &mut n[2], 1, None); // face [b,a,d]
            self.facenormal_c(&forg, &fdest, &fapex, &mut n[3], 1, None); // face [a,b,c]
        } // if (!success)

        // Normalized the normals.
        for i in 0..4 {
            h[i] = dot(&n[i], &n[i]).sqrt();
            if h[i] > 0.0 {
                for j in 0..3 {
                    n[i][j] /= h[i];
                }
            } else {
                return false; // H[i] == 0.0;
            }
        }

        if !flat_flag {
            // Get the biggest H[i] (corresponding to the smallest height).
            let mut minheightinv = h[0];
            for i in 1..4 {
                if h[i] > minheightinv {
                    minheightinv = h[i];
                }
            }
            // Calulcate the aspect ratio = L_max / h_min.
            bf.key = lmax * minheightinv;
        } else {
            // A very flat tet.
            bf.key = 1.0e+30; // infinity.
        }

        // Calculate the cosine of the dihedral angles of the edges.
        let mut cosmaxd: Real = 1.0;
        let mut cosmind: Real = -1.0;
        let mut idx = 0usize;
        bf.ss.shver = 0; // // Count the number of large dihedrals.

        for i in 0..6 {
            let (f1, f2) = match i {
                0 => (0, 1), // [c,d].
                1 => (1, 2), // [a,d].
                2 => (2, 3), // [a,b].
                3 => (0, 3), // [b,c].
                4 => (2, 0), // [b,d].
                _ => (1, 3), // [a,c].
            };
            let mut cosd = -dot(&n[f1], &n[f2]);
            if cosd < -1.0 {
                cosd = -1.0; // Rounding.
            }
            if cosd > 1.0 {
                cosd = 1.0; // Rounding.
            }
            if cosd < cosmaxd {
                cosmaxd = cosd;
                idx = i;
            }
            cosmind = if cosd > cosmind { cosd } else { cosmind };
            // Count the number of large dihedrals.
            if cosd < self.cos_large_dihed {
                bf.ss.shver += 1;
            }
        } // i

        bf.cent[0] = cosmaxd;
        bf.cent[1] = cosmind;

        // Remember the edge with largest dihedral angle.
        if let Some(chktet) = chktet {
            bf.tt.tet = chktet.tet;
        }
        bf.tt.ver = EDGE2VER[idx];

        true
    }

    /// tetgen.cxx:32173 (1.6.1). `get_tetqual()` of the tet `[pa, pb, pc, pd]`.
    pub fn get_tetqual4(&self, pa: Point, pb: Point, pc: Point, pd: Point, bf: &mut BadFace) -> bool {
        *bf = BadFace::default(); // bf->init()

        bf.forg = pa;
        bf.fdest = pb;
        bf.fapex = pc;
        bf.foppo = pd;

        self.get_tetqual(None, NULL, bf)
    }

    /// tetgen.cxx:6786 (1.6.1). Area of a triangle.
    pub fn triarea(&self, pa: &[Real; 3], pb: &[Real; 3], pc: &[Real; 3]) -> Real {
        let mut a: [[Real; 3]; 3] = [[0.0; 3]; 3];

        // Compute the coefficient matrix A (3x3).
        a[0][0] = pb[0] - pa[0];
        a[0][1] = pb[1] - pa[1];
        a[0][2] = pb[2] - pa[2]; // vector V1 (pa->pb)
        a[1][0] = pc[0] - pa[0];
        a[1][1] = pc[1] - pa[1];
        a[1][2] = pc[2] - pa[2]; // vector V2 (pa->pc)

        let (a01, a2) = a.split_at_mut(2);
        cross(&a01[0], &a01[1], &mut a2[0]); // vector V3 (V1 X V2)

        0.5 * dot(&a[2], &a[2]).sqrt() // The area of [a,b,c].
    }

    /// tetgen.cxx:6803 (1.6.1). Non-robust orient3d.
    pub fn orient3dfast(&self, pa: &[Real; 3], pb: &[Real; 3], pc: &[Real; 3], pd: &[Real; 3]) -> Real {
        let adx = pa[0] - pd[0];
        let bdx = pb[0] - pd[0];
        let cdx = pc[0] - pd[0];
        let ady = pa[1] - pd[1];
        let bdy = pb[1] - pd[1];
        let cdy = pc[1] - pd[1];
        let adz = pa[2] - pd[2];
        let bdz = pb[2] - pd[2];
        let cdz = pc[2] - pd[2];

        adx * (bdy * cdz - bdz * cdy) + bdx * (cdy * adz - cdz * ady) + cdx * (ady * bdz - adz * bdy)
    }

    /// tetgen.cxx:6979 (1.6.1). `pd` is NULL for the circumcircle of a triangle.
    ///
    /// Returns false if the points are degenerate (radius set to 0 then).
    pub fn circumsphere(&self, pa: &[Real; 3], pb: &[Real; 3], pc: &[Real; 3], pd: Option<&[Real; 3]>, cent: &mut [Real; 3], radius: Option<&mut Real>) -> bool {
        let mut a: [[Real; 4]; 4] = [[0.0; 4]; 4];
        let mut rhs: [Real; 4] = [0.0; 4];
        let mut d: Real = 0.0;
        let mut indx: [i32; 4] = [0; 4];

        // Compute the coefficient matrix A (3x3).
        a[0][0] = pb[0] - pa[0];
        a[0][1] = pb[1] - pa[1];
        a[0][2] = pb[2] - pa[2];
        a[1][0] = pc[0] - pa[0];
        a[1][1] = pc[1] - pa[1];
        a[1][2] = pc[2] - pa[2];
        if let Some(pd) = pd {
            a[2][0] = pd[0] - pa[0];
            a[2][1] = pd[1] - pa[1];
            a[2][2] = pd[2] - pa[2];
        } else {
            let n = cross4(&a[0], &a[1]);
            a[2][0] = n[0];
            a[2][1] = n[1];
            a[2][2] = n[2];
        }

        // Compute the right hand side vector b (3x1).
        rhs[0] = 0.5 * dot4(&a[0], &a[0]);
        rhs[1] = 0.5 * dot4(&a[1], &a[1]);
        if pd.is_some() {
            rhs[2] = 0.5 * dot4(&a[2], &a[2]);
        } else {
            rhs[2] = 0.0;
        }

        // Solve the 3 by 3 equations use LU decomposition with partial pivoting
        //   and backward and forward substitute..
        if !self.lu_decmp(&mut a, 3, &mut indx, &mut d, 0) {
            if let Some(radius) = radius {
                *radius = 0.0;
            }
            return false;
        }
        self.lu_solve(&a, 3, &indx, &mut rhs, 0);
        // (cent != NULL)
        cent[0] = pa[0] + rhs[0];
        cent[1] = pa[1] + rhs[1];
        cent[2] = pa[2] + rhs[2];
        if let Some(radius) = radius {
            *radius = (rhs[0] * rhs[0] + rhs[1] * rhs[1] + rhs[2] * rhs[2]).sqrt();
        }
        true
    }

    /// tetgen.cxx:7104 (1.6.1). The intersection `ip` of the plane through pa, pb, pc and the line e1->e2, at
    /// `e1 + u (e2 - e1)` (`u` is 0 if they are parallel). 1.6.1 computes `u` from the exact determinants
    /// (`orient4dexact`, `orient3dexact`).
    pub fn planelineint(&self, pa: &[Real; 3], pb: &[Real; 3], pc: &[Real; 3], e1: &[Real; 3], e2: &[Real; 3], ip: &mut [Real; 3], u: &mut Real) {
        let uu = e1;
        let vv = e2;
        let vuv = [vv[0] - uu[0], vv[1] - uu[1], vv[2] - uu[2]]; // vector U->V

        let a = [pa[0], pb[0], pc[0], -vuv[0]];
        let b = [pa[1], pb[1], pc[1], -vuv[1]];
        let c = [pa[2], pb[2], pc[2], -vuv[2]];
        let d = [1., 1., 1., 0.];
        let o = [0., 0., 0., 0.];
        let p3 = |x: &[Real; 4]| [x[0], x[1], x[2]];

        let det = self.pred.orient4dexact(&p3(&a), &p3(&b), &p3(&c), &p3(&d), &p3(&o), a[3], b[3], c[3], d[3], o[3]);

        if det != 0.0 {
            let det1 = self.pred.orient3dexact(pa, pb, pc, uu);

            *u = det1 / det;

            ip[0] = uu[0] + *u * vuv[0]; // (V[0] - U[0]);
            ip[1] = uu[1] + *u * vuv[1]; // (V[1] - U[1]);
            ip[2] = uu[2] + *u * vuv[2]; // (V[2] - U[2]);
        } else {
            *u = 0.0;
            ip[0] = 0.;
            ip[1] = 0.;
            ip[2] = 0.;
        }
    }

    /// tetgen.cxx:7153 (1.6.1). Shortest segment `[P, Q]` between lines AB and CD, P = A + tp (B - A),
    /// Q = C + tq (D - C). Returns 1 if it exists, 0 otherwise.
    #[allow(clippy::too_many_arguments)]
    pub fn linelineint(&self, a: &[Real; 3], b: &[Real; 3], c: &[Real; 3], d: &[Real; 3], p: &mut [Real; 3], q: &mut [Real; 3], tp: &mut Real, tq: &mut Real) -> i32 {
        let mut vab = [0.0; 3];
        let mut vcd = [0.0; 3];
        let mut vca = [0.0; 3];

        for i in 0..3 {
            vab[i] = b[i] - a[i];
            vcd[i] = d[i] - c[i];
            vca[i] = a[i] - c[i];
        }

        let vab_vab = dot(&vab, &vab);
        let vcd_vcd = dot(&vcd, &vcd);
        let vab_vcd = dot(&vab, &vcd);

        let det = vab_vab * vcd_vcd - vab_vcd * vab_vcd;
        // Round the result.
        let eps = det / ((vab_vab * vcd_vcd).abs() + (vab_vcd * vab_vcd).abs());
        if eps < self.b.epsilon {
            return 0;
        }

        let vca_vab = dot(&vca, &vab);
        let vca_vcd = dot(&vca, &vcd);

        *tp = (vcd_vcd * (-vca_vab) + vab_vcd * vca_vcd) / det;
        *tq = (vab_vcd * (-vca_vab) + vab_vab * vca_vcd) / det;

        for i in 0..3 {
            p[i] = a[i] + (*tp) * vab[i];
        }
        for i in 0..3 {
            q[i] = c[i] + (*tq) * vcd[i];
        }

        1
    }

    /// tetgen.cxx:7212 (1.6.1). 24 times the volume of the 4D tetrahedral prism over p0..p3 (lifted by
    /// their squared norms).
    pub fn tetprismvol(&self, pa: &[Real; 3], pb: &[Real; 3], pc: &[Real; 3], pd: &[Real; 3]) -> Real {
        let (p0, p1, p2, p3) = (pa, pb, pc, pd);
        let mut vol: [Real; 4] = [0.0; 4];

        let p4 = p0;
        let p5 = p1;
        let p6 = p2;
        let p7 = p3;

        // TO DO: these weights can be pre-calculated!
        let w4 = dot(p0, p0);
        let w5 = dot(p1, p1);
        let w6 = dot(p2, p2);
        let w7 = dot(p3, p3);

        // Calculate the volume of the tet-prism.
        vol[0] = self.pred.orient4d(p5, p6, p4, p3, p7, w5, w6, w4, 0.0, w7);
        vol[1] = self.pred.orient4d(p3, p6, p2, p0, p1, 0.0, w6, 0.0, 0.0, 0.0);
        vol[2] = self.pred.orient4d(p4, p6, p3, p0, p1, w4, w6, 0.0, 0.0, 0.0);
        vol[3] = self.pred.orient4d(p6, p5, p4, p3, p1, w6, w5, w4, 0.0, 0.0);

        vol[0].abs() + vol[1].abs() + vol[2].abs() + vol[3].abs()
    }
}
