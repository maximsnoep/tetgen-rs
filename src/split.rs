//! Delaunay refinement without `-Y` (tetgen.cxx, `refine_cxx`): splitting encroached and bad-quality segments and
//! subfaces (`split_segment`, `repairencsegs`, `split_subface`, `repairencfacs` and their helpers).
//!
//! Port of TetGen 1.6.1 by Hang Si (WIAS Berlin). AGPL-3.0-or-later.

use crate::mesh::*;
use crate::refine::{BADSUBFACS, BADSUBSEGS};
use std::f64::consts::PI;

impl TetgenMesh {
    /// tetgen.cxx:26950 (1.6.1). `set_ridge_vertex_protecting_ball()`: the insertion radius of a ridge vertex; if it
    /// has none yet, 0.95 times the distance to its nearest ridge vertex along a segment.
    pub fn set_ridge_vertex_protecting_ball(&mut self, ridge_pt: Point) -> Real {
        let mut rv = self.getpointinsradius(ridge_pt);
        if rv == 0. {
            let mut mindist: Real = 1.0e+30;
            let mut dist: Real;
            let idx = self.pointmark(ridge_pt) as usize;
            for i in self.idx_segment_ridge_vertex_list[idx]..self.idx_segment_ridge_vertex_list[idx + 1] {
                dist = distance(&self.pt(ridge_pt), &self.pt(self.segment_ridge_vertex_list[i as usize]));
                if mindist > dist {
                    mindist = dist;
                }
            }
            rv = mindist * 0.95; // mindist / 3.0; // refer to J. Shewchuk
            self.setpointinsradius(ridge_pt, rv);
        }
        rv
    }

    /// tetgen.cxx:26974 (1.6.1). `get_min_diahedral_angle()`: the smallest (interior) dihedral angle at a segment,
    /// in degrees (360 for a segment inside the volume, 0 for one not recovered yet).
    pub fn get_min_diahedral_angle(&mut self, seg: &Face) -> Real {
        let adjtet: TriFace;
        let mut spintet: TriFace;
        let mut startsh: Face;
        let mut neighsh: Face;
        let (pa, pb): (Point, Point);
        let (mut pc1, mut pc2): (Point, Point);
        let mut n1 = [0.0; 3];
        let mut n2 = [0.0; 3];
        let (mut n1len, mut n2len): (Real, Real);
        let mut costheta: Real;
        let mut theta: Real;
        let mut sum_theta: Real;
        let mut minang: Real = 2.0 * PI;

        pa = self.sorg(*seg);
        pb = self.sdest(*seg);
        startsh = self.spivot(*seg);
        if startsh.sh == NULL {
            // This segment is not connected by any facet.
            adjtet = self.sstpivot1(*seg);
            if adjtet.tet != NULL {
                // This segment is completely inside the volume.
                return 360.; // 2*pi.
            }
        } else {
            if self.sorg(startsh) != pa {
                sesymself(&mut startsh);
            }
            adjtet = self.stpivot(startsh);
        }
        if adjtet.tet == NULL {
            // This segment is not inserted (recovered) yet.
            return 0.;
        }

        sum_theta = 0.;
        spintet = adjtet;
        loop {
            if !self.ishulltet(spintet) {
                // Increase the interior dihedral angle (sum_theta).
                pc1 = self.apex(spintet);
                pc2 = self.oppo(spintet);
                self.facenormal(pa, pb, pc1, &mut n1, 1, None);
                self.facenormal(pa, pb, pc2, &mut n2, 1, None);
                n1len = dot(&n1, &n1).sqrt();
                n2len = dot(&n2, &n2).sqrt();
                costheta = dot(&n1, &n2) / (n1len * n2len);
                // Be careful rounding error!
                if costheta > 1.0 {
                    costheta = 1.0;
                } else if costheta < -1.0 {
                    costheta = -1.0;
                }
                theta = costheta.acos();
                sum_theta += theta;
            }
            // Go to the next adjacent tetrahedron at this segment.
            self.fnextself(&mut spintet);
            // Check if we meet a subface.
            neighsh = self.tspivot(spintet);
            if (neighsh.sh != NULL) && (sum_theta > 0.) {
                // Update the smallest dihedral angle.
                if sum_theta < minang {
                    minang = sum_theta;
                }
                sum_theta = 0.; // clear it
            }
            if spintet.tet == adjtet.tet {
                break;
            }
        }

        minang / PI * 180.
    }

    /// tetgen.cxx:27049 (1.6.1). `get_min_angle_at_ridge_vertex()`: the smallest face angle at the origin of a
    /// segment, over the facets at the segment (the sum of the angles of the subfaces of a facet there), in degrees.
    pub fn get_min_angle_at_ridge_vertex(&mut self, seg: &Face) -> Real {
        let mut startsh: Face;
        let mut spinsh: Face;
        let mut neighsh: Face;
        let pa: Point;
        let (mut pb, mut pc): (Point, Point);
        let mut theta: Real;
        let mut sum_theta: Real;
        let mut minang: Real = 2.0 * PI;

        pa = self.sorg(*seg);
        startsh = self.spivot(*seg);
        if startsh.sh == NULL {
            // This segment does not belong to any facet.
            return 360.; // 2*pi.
        } else {
            if self.sorg(startsh) != pa {
                sesymself(&mut startsh);
            }
        }

        spinsh = startsh;
        while spinsh.sh != NULL {
            sum_theta = 0.;
            neighsh = spinsh;
            loop {
                pb = self.sdest(neighsh);
                pc = self.sapex(neighsh);
                theta = self.interiorangle(&self.pt(pa), &self.pt(pb), &self.pt(pc), None);
                sum_theta += theta;
                senext2self(&mut neighsh);
                if self.isshsubseg(neighsh) {
                    break;
                }
                self.spivotself(&mut neighsh);
                if self.sorg(neighsh) != pa {
                    sesymself(&mut neighsh);
                }
            }
            if sum_theta < minang {
                minang = sum_theta;
            }
            // Go to the next facet at this segment.
            self.spivotself(&mut spinsh);
            if spinsh.sh == startsh.sh {
                break;
            }
            if spinsh.sh == NULL {
                break; // A single facet may happen.
            }
            if self.sorg(spinsh) != pa {
                sesymself(&mut spinsh);
            }
        }

        minang / PI * 180.
    }

    /// tetgen.cxx:27107 (1.6.1). `create_segment_info_list()`: per segment (by its facet index) the smallest
    /// dihedral angle and the smallest face angles at its two end vertices; slot 1 (the smallest protecting radius)
    /// is filled by `split_segment()`. Must be called after `makesegmentendpointsmap()`.
    pub fn create_segment_info_list(&mut self) {
        let mut min_dihedral_ang_seg = Face::default();
        let mut min_face_ang_vertex: Point = NULL;
        let mut min_dihedral_ang: Real = 360.;
        let mut min_face_ang: Real = 360.;

        if self.b.verbose > 0 {
            eprintln!("  Creating the segment_info_list.");
        }
        self.segment_info_list.clear();

        if self.subsegs.items == 0 {
            return; // There is no segments.
        }

        let count = ((self.segmentendpointslist_length + 1) * 4) as usize;
        self.segment_info_list = vec![0.; count];

        // Loop through the list of segments.
        let mut segloop = Face::default();
        self.subsegs.traversalinit();
        segloop.sh = self.shellfacetraverse(SUBSEGS);
        while segloop.sh != NULL {
            let segidx = self.getfacetindex(segloop) as usize;
            // Check if this segment has been already calulcated.

            // The min_diahedral_angle at this segment is in (0, 2pi].
            if self.segment_info_list[segidx * 4] == 0. {
                // Get the smallest dihedral angle at this segment.
                let v = self.get_min_diahedral_angle(&segloop);
                self.segment_info_list[segidx * 4] = v;
                if v < min_dihedral_ang {
                    min_dihedral_ang = v;
                    min_dihedral_ang_seg = segloop;
                }
            }

            let endpts = [self.segmentendpointslist[segidx * 2], self.segmentendpointslist[segidx * 2 + 1]];

            for k in 0..2 {
                segloop.shver = 0;
                if self.segment_info_list[segidx * 4 + 2 + k] == 0. {
                    if self.sorg(segloop) != endpts[k] {
                        sesymself(&mut segloop);
                    }
                    if self.sorg(segloop) == endpts[k] {
                        // Get the min face angle at vertex endpts[0].
                        let v = self.get_min_angle_at_ridge_vertex(&segloop);
                        self.segment_info_list[segidx * 4 + 2 + k] = v;
                        if v < min_face_ang {
                            min_face_ang = v;
                            min_face_ang_vertex = endpts[k];
                        }
                    }
                }
            }

            segloop.sh = self.shellfacetraverse(SUBSEGS);
        }

        if self.b.verbose != 0 {
            // (TetGen reads an uninitialized face here if no segment has an angle below 360 degrees.)
            let (a, b) = if min_dihedral_ang_seg.sh != NULL { (self.pointmark(self.sorg(min_dihedral_ang_seg)), self.pointmark(self.sdest(min_dihedral_ang_seg))) } else { (0, 0) };
            eprintln!("  min_dihedral angle = {} degree, at segment [{},{}]", fmt_g(min_dihedral_ang, 6), a, b);
            eprintln!("  min face angle = {} degree, at vertex {}", fmt_g(min_face_ang, 6), if min_face_ang_vertex != NULL { self.pointmark(min_face_ang_vertex) } else { 0 });
        }
    }

    /// tetgen.cxx:27569 (1.6.1). `is_sharp_segment()`: the smallest dihedral angle at the segment is below 72 degrees.
    pub fn is_sharp_segment(&self, seg: &Face) -> bool {
        let segidx = self.getfacetindex(*seg) as usize;
        let mindihedang = self.segment_info_list[segidx * 4];
        mindihedang < 72. // (in theory) < 72 degree is sufficient.
    }

    /// tetgen.cxx:27583 (1.6.1). `does_seg_contain_acute_vertex()`: an end vertex of the segment (one of the ends of
    /// its input segment) has a face angle below 60 degrees.
    pub fn does_seg_contain_acute_vertex(&self, seg: &Face) -> bool {
        let segidx = self.getfacetindex(*seg) as usize;
        let ppt = [self.segmentendpointslist[segidx * 2], self.segmentendpointslist[segidx * 2 + 1]];
        let mut ang: Real = 180.;
        // Get the smallest angle at its endpoints.
        for i in 0..2 {
            if (ppt[i] == self.sorg(*seg)) || (ppt[i] == self.sdest(*seg)) {
                if self.segment_info_list[segidx * 4 + 2 + i] < ang {
                    ang = self.segment_info_list[segidx * 4 + 2 + i];
                }
            }
        }
        ang < 60.
    }

    /// The midpoint of the segment `[ei, ej]` into `steinpt` (`steinpt[i] = ei[i] + 0.5 * (ej[i] - ei[i])`).
    fn seg_midpoint(&mut self, ei: Point, ej: Point, steinpt: Point) {
        let (a, b) = (self.pt(ei), self.pt(ej));
        *self.pt_mut(steinpt) = [a[0] + 0.5 * (b[0] - a[0]), a[1] + 0.5 * (b[1] - a[1]), a[2] + 0.5 * (b[2] - a[2])];
    }

    /// The part of `get_steiner_on_segment()` for two segments adjacent at `far_e`: the point on `[far_e, far_o]` at
    /// the distance of `refpt` from `far_e`, or the midpoint of `[ei, ej]` if it is closer to `near` than to `refpt`.
    #[allow(clippy::too_many_arguments)]
    fn steiner_at_adjacent(&mut self, far_e: Point, far_o: Point, refpt: Point, steinpt: Point, ei: Point, ej: Point, near: Point) {
        let l = distance(&self.pt(far_e), &self.pt(far_o));
        let l1 = distance(&self.pt(far_e), &self.pt(refpt));
        let t = l1 / l;
        let (e, o) = (self.pt(far_e), self.pt(far_o));
        *self.pt_mut(steinpt) = [e[0] + t * (o[0] - e[0]), e[1] + t * (o[1] - e[1]), e[2] + t * (o[2] - e[2])];
        let lfs_at_steiner = distance(&self.pt(refpt), &self.pt(steinpt));
        let dist_to_near = distance(&self.pt(steinpt), &self.pt(near));
        if dist_to_near < lfs_at_steiner {
            // Split the point at the middle.
            self.seg_midpoint(ei, ej, steinpt);
        }
        self.set_ridge_vertex_protecting_ball(far_e);
    }

    /// The part of `get_steiner_on_segment()` that cuts the segment at the projection of `refpt`, or at its midpoint
    /// if the projection is closer to an end than to `refpt`.
    fn steiner_at_projection(&mut self, refpt: Point, steinpt: Point, ei: Point, ej: Point) {
        let mut prj = [0.0; 3];
        self.projpt2edge(&self.pt(refpt), &self.pt(ei), &self.pt(ej), &mut prj);
        *self.pt_mut(steinpt) = prj;
        let lfs_at_steiner = distance(&self.pt(refpt), &self.pt(steinpt));
        let dist_to_ei = distance(&self.pt(steinpt), &self.pt(ei));
        let dist_to_ej = distance(&self.pt(steinpt), &self.pt(ej));
        if (dist_to_ei < lfs_at_steiner) || (dist_to_ej < lfs_at_steiner) {
            // Split the point at the middle.
            self.seg_midpoint(ei, ej, steinpt);
        }
    }

    /// tetgen.cxx:27794 (1.6.1). `get_steiner_on_segment()`: the position of a new point on the segment `seg`
    /// encroached by `refpt` (or its midpoint if `refpt` is NULL), written into `steinpt`. Returns whether the segment
    /// meets another one at an acute angle (the new point is then on the sphere around the common vertex through
    /// `refpt`).
    pub fn get_steiner_on_segment(&mut self, seg: &Face, refpt: Point, steinpt: Point) -> bool {
        let ei = self.sorg(*seg);
        let ej = self.sdest(*seg);
        // Is this segment contains an acute seg-seg angle?
        let mut acute_flag = false;

        if refpt != NULL {
            // This segment is encroched by an existing vertex.
            if self.pointtype(refpt) == FREESEGVERTEX {
                let parentseg = sdecode(self.point2sh(refpt));
                let sidx1 = self.getfacetindex(parentseg) as usize;
                let far_pi = self.segmentendpointslist[sidx1 * 2];
                let far_pj = self.segmentendpointslist[sidx1 * 2 + 1];
                let sidx2 = self.getfacetindex(*seg) as usize;
                let far_ei = self.segmentendpointslist[sidx2 * 2];
                let far_ej = self.segmentendpointslist[sidx2 * 2 + 1];
                if (far_pi == far_ei) || (far_pj == far_ei) {
                    // Two segments are adjacent at far_ei!
                    // Create a Steiner point at the intersection of the segment
                    //   [far_ei, far_ej] and the sphere centered at far_ei with
                    //   radius |far_ei - refpt|.
                    self.steiner_at_adjacent(far_ei, far_ej, refpt, steinpt, ei, ej, ej);
                    acute_flag = true;
                } else if (far_pi == far_ej) || (far_pj == far_ej) {
                    // Two segments are adjacent at far_ej!
                    self.steiner_at_adjacent(far_ej, far_ei, refpt, steinpt, ei, ej, ei);
                    acute_flag = true;
                } else {
                    // Cut the segment by the projection point of refpt.
                    self.steiner_at_projection(refpt, steinpt, ei, ej);
                }
            } else if self.pointtype(refpt) == RIDGEVERTEX {
                let sidx2 = self.getfacetindex(*seg) as usize;
                let far_ei = self.segmentendpointslist[sidx2 * 2];
                let far_ej = self.segmentendpointslist[sidx2 * 2 + 1];
                if self.ridge_vertices_adjacent(far_ei, refpt) != 0 {
                    // Thjey are adjacent at far_ei.
                    // Create a Steiner point at the intersection of the segment
                    //   [far_ei, far_ej] and the sphere centered at far_ei with
                    //   radius |far_ei - refpt|.
                    self.steiner_at_adjacent(far_ei, far_ej, refpt, steinpt, ei, ej, ej);
                    acute_flag = true;
                } else if self.ridge_vertices_adjacent(far_ej, refpt) != 0 {
                    // Calulate a new point.
                    self.steiner_at_adjacent(far_ej, far_ei, refpt, steinpt, ei, ej, ei);
                    acute_flag = true;
                } else {
                    // Cut the segment by the projection point of refpt.
                    self.steiner_at_projection(refpt, steinpt, ei, ej);
                }
            } else {
                // FREEFACETVERTEX, or any other vertex: cut the segment by the projection point of refpt.
                // Make sure that steinpt is not too close to ei and ej.
                self.steiner_at_projection(refpt, steinpt, ei, ej);
            }

            // Make sure that steinpt is not too close to ei and ej.
        } else {
            // Split the point at the middle.
            self.seg_midpoint(ei, ej, steinpt);
        }

        acute_flag
    }

    /// The progress report of the refinement (`-r/#`, printed without `-V` too) at the start of `split_segment()`,
    /// `split_subface()` (`segments`: whether the last alternative names the segments' queue).
    fn report_progress_bd(&mut self, segments: bool) {
        self.insert_point_count += 1;
        if self.b.quiet == 0 && (self.b.refine_progress_ratio > 0.) {
            if self.insert_point_count >= self.report_refine_progress {
                let mut s = format!("  {} insertions, added {} points", self.insert_point_count - self.last_insertion_count, self.points.items - self.last_point_count);
                self.last_point_count = self.points.items; // update it.
                self.last_insertion_count = self.insert_point_count;
                if !self.tl[CHECK_TETS_LIST].is_empty() {
                    s += &format!(", {} tetrahedra in queue.", self.tl[CHECK_TETS_LIST].len());
                } else if !segments || self.split_subfaces_pool.items() > 0 {
                    s += &format!(", {} subfaces in queue.", self.split_subfaces_pool.items());
                } else {
                    s += &format!(", {} segments in queue.", self.split_segments_pool.items());
                }
                eprintln!("{s}");
                // The next report event
                self.report_refine_progress = (self.report_refine_progress as Real * (1. + self.b.refine_progress_ratio)) as i64;
            }
        }
    }

    /// tetgen.cxx:27988 (1.6.1). `split_segment()`: split the segment `splitseg` encroached by `encpt` (or for a
    /// rejected circumcentre, `encpt` NULL) by Bowyer-Watson insertion of a point from `get_steiner_on_segment()`.
    /// `param[3]` is the insertion radius of the rejected circumcentre. Returns whether a point was inserted; `iloc`
    /// the location result (`SHARPCORNER` for a sharp segment that is not split).
    pub fn split_segment(&mut self, splitseg: &mut Face, encpt: Point, param: &[Real; 6], qflag: i32, chkencflag: i32, iloc: &mut i32) -> bool {
        let mut searchtet: TriFace;
        let mut searchsh = Face::default();
        let newpt: Point;
        let mut ivf = InsertVertexFlags::default();

        self.report_progress_bd(true);
        // Is this segment shared by two facets form an acute dihedral angle?
        let segidx = self.getfacetindex(*splitseg) as usize;
        let is_sharp = self.is_sharp_segment(splitseg);

        if qflag == 0 && (encpt == NULL) {
            // The split of this segment is due to a rejected ccent of a bad quality
            //   subface or a tetrahedron.
            if is_sharp {
                // Do not split a sharp segment.
                *iloc = SHARPCORNER;
                return false;
            }
            // Do not split this segment if one of its endpoints is a sharp corner.
            if self.does_seg_contain_acute_vertex(splitseg) {
                *iloc = SHARPCORNER;
                return false;
            }
        }

        // We need to know whether the segment of the new point is adjacent
        //   to another segment which contains the encroached point (encpt).
        newpt = self.makepoint(FREESEGVERTEX);
        self.get_steiner_on_segment(splitseg, encpt, newpt);

        // For create_a_shorter_edge() called in insertpoint().
        self.setpoint2sh(newpt, sencode(*splitseg));

        // Split the segment by the Bowyer-Watson algorithm.
        searchtet = self.sstpivot1(*splitseg);
        ivf.iloc = ONEDGE;
        ivf.bowywat = 3; // Use Bowyer-Watson, preserve subsegments and subfaces;
        ivf.validflag = 1; // Validate the B-W cavity.
        ivf.lawson = 2; // Do flips to recover Delaunayness.
        ivf.rejflag = 0; // Do not check encroachment of new segments/facets.
        if self.b.metric != 0 {
            ivf.rejflag |= 4; // Do check encroachment of protecting balls.
        }
        ivf.chkencflag = chkencflag;
        ivf.sloc = INSTAR; // ivf.iloc;
        ivf.sbowywat = 3; // ivf.bowywat;  // Surface mesh options.
        ivf.splitbdflag = 1;
        ivf.respectbdflag = 1;
        ivf.assignmeshsize = self.b.metric;

        ivf.smlenflag = self.useinsertradius; // Return the distance to its nearest vertex.
        // Reject a near Steiner point on this segment when:
        //  - it is only encroached by a rejected circumcenter, or
        //  - the insertion of the reject ccent is not due to mesh size (qflag).
        if qflag == 0 {
            //if (!is_adjacent || !qflag) {
            ivf.check_insert_radius = self.useinsertradius;
        }
        ivf.parentpt = NULL;

        if self.insertpoint(newpt, &mut searchtet, Some(&mut searchsh), Some(splitseg), &mut ivf) != 0 {
            self.st_segref_count += 1;
            if self.steinerleft > 0 {
                self.steinerleft -= 1;
            }
            if self.useinsertradius != 0 {
                let mut rv: Real = 0.0; // param[3]; // emin, maybe zero.

                if is_sharp {
                    // A Steiner point on a sharp segment needs insertion radius.
                    // Default use the distance to its neartest vertex.
                    let l = ivf.smlen * 0.95; // (ivf.smlen / 3.);
                    // Choose the larger one between param[3] and L
                    rv = if param[3] > l { param[3] } else { l };
                    // Record the minimum insertion radius for this segment.
                    let mut minradius = self.segment_info_list[segidx * 4 + 1];
                    if minradius == 0. {
                        minradius = rv;
                    } else {
                        if rv < minradius {
                            minradius = rv;
                        }
                    }
                    self.segment_info_list[segidx * 4 + 1] = minradius;
                }

                self.setpointinsradius(newpt, rv); // ivf.smlen
                self.setpoint2ppt(newpt, ivf.parentpt);
                if ivf.smlen < self.smallest_insradius {
                    // rv?
                    self.smallest_insradius = ivf.smlen;
                }
            }
            if self.flipstack != NULL {
                let mut fc = FlipConstraints { chkencflag, enqflag: 2, ..FlipConstraints::default() };
                self.lawsonflip3d(&mut fc);
                //unflipqueue->restart();
            }

            if !self.bl[LATER_UNFLIP_QUEUE].is_empty() {
                self.bl[LATER_UNFLIP_QUEUE].clear();
            }

            *iloc = ivf.iloc;
            true
        } else {
            // Point is not inserted.
            if ivf.iloc == NEARVERTEX {
                terminatetetgen(2); // report a bug.
            }

            self.pointdealloc(newpt);

            *iloc = ivf.iloc;
            false
        }
    }

    /// The badfaces of the stack `stack_enc_segments` (`split_segments_pool`) for a segment encroached by `encpt`.
    fn push_enc_segment(&mut self, seg: Face, encpt: Point) {
        let bf = self.split_segments_pool.alloc();
        let (forg, fdest) = (self.sorg(seg), self.sdest(seg));
        let next = self.stack_enc_segments;
        let b = &mut self.split_segments_pool[bf];
        *b = BadFace::default();
        b.ss = seg;
        b.forg = forg;
        b.fdest = fdest;
        b.noppo = encpt;
        // Push it onto stack.
        b.nextitem = next;
        self.stack_enc_segments = bf;
    }

    /// Whether the face of a queue item is alive (`(bface->sh != NULL) && (bface->sh[3] != NULL)`).
    fn shalive(&self, f: Face) -> bool {
        f.sh != NULL && self.s(f.sh).v[0] != NULL
    }

    /// tetgen.cxx:28136 (1.6.1). `repairencsegs()`: split the segments queued in `badsubsegs` (when encroached) and
    /// in the stack `stack_enc_segments`, until none is left.
    pub fn repairencsegs(&mut self, param: &mut [Real; 6], qflag: i32, chkencflag: i32) {
        let mut split_count = 0;
        let mut rej_count = 0;
        let ref_segment = (self.b.cdtrefine & 1) > 0; // -D1, -D3, -D5, -D7
        let qrefinelist = self.b.refine != 0; // || in->refine_elem_list != NULL (not ported)

        while (ref_segment || qrefinelist) && ((self.badsubsegs.items() > 0) || (self.split_segments_pool.items() > 0)) {
            if self.badsubsegs.items() > 0 {
                self.badsubsegs.traversalinit();
                let mut q = self.badsubsegs.traverse();
                while q != NULL {
                    let bface = self.badsubsegs[q];
                    // A queued segment may have been deleted (split).
                    if self.shalive(bface) {
                        // A queued segment may have been processed.
                        if self.smarktest2ed(bface) {
                            self.sunmarktest2(bface);
                            let mut encpt: Point = NULL;
                            if self.check_enc_segment(&bface, &mut encpt) {
                                self.push_enc_segment(bface, encpt);
                            }
                        }
                    }
                    q = self.badsubsegs.traverse();
                } // while (bface != NULL)
                self.badsubsegs.restart();
            } // if (badsubsegs->items > 0)

            if self.split_segments_pool.items() == 0 {
                break;
            }

            // Stop if we have used the desried number of Steiner points.
            if self.steinerleft == 0 {
                break;
            }
            // Stop if the desried number of tetrahedra is reached.
            if (self.elem_limit > 0) && ((self.tetrahedrons.items - self.hullsize) > self.elem_limit) {
                break;
            }

            // Pop up an encroached segment.
            let bf = self.stack_enc_segments;
            self.stack_enc_segments = self.split_segments_pool[bf].nextitem;
            let mut b = self.split_segments_pool[bf];
            if (b.ss.sh != NULL) && (self.sorg(b.ss) == b.forg) && (self.sdest(b.ss) == b.fdest) {
                let mut iloc: i32 = UNKNOWN;
                split_count += 1;
                if !self.split_segment(&mut b.ss, b.noppo, param, qflag, chkencflag, &mut iloc) {
                    rej_count += 1;
                }
                self.split_segments_pool[bf].ss = b.ss;
            }
            // Return this badface to the pool.
            self.split_segments_pool.dealloc(bf);
        }

        if self.b.verbose > 2 {
            eprintln!("    Trying to split {} segments, {} were rejected.", split_count, rej_count);
        }

        if self.badsubsegs.items() > 0 {
            // Clean this list (due to ref_segment).
            self.clean_badsh_pool(BADSUBSEGS);
        } // if (badsubsegs->items > 0)

        if self.split_segments_pool.items() > 0 {
            if self.steinerleft == 0 {
                if self.b.verbose != 0 {
                    eprintln!("The desired number of Steiner points is reached.");
                }
            } else if self.elem_limit > 0 {
                if self.b.verbose != 0 {
                    eprintln!("The desired number {} of elements is reached.", self.elem_limit);
                }
            }
            self.split_segments_pool.restart();
            self.stack_enc_segments = NULL;
        }
    }

    /// Unmarks the live faces queued in `badsubsegs` or `badsubfacs` and clears the pool.
    pub fn clean_badsh_pool(&mut self, pool: crate::refine::BadShPool) {
        let p = if pool == BADSUBFACS { &mut self.badsubfacs } else { &mut self.badsubsegs };
        p.traversalinit();
        let mut items = Vec::new();
        let mut q = p.traverse();
        while q != NULL {
            items.push(p[q]);
            q = p.traverse();
        }
        for bface in items {
            // A queued face may have been deleted (split).
            if self.shalive(bface) {
                // A queued face may have been processed.
                if self.smarktest2ed(bface) {
                    self.sunmarktest2(bface);
                }
            }
        }
        let p = if pool == BADSUBFACS { &mut self.badsubfacs } else { &mut self.badsubsegs };
        p.restart();
    }

    /// tetgen.cxx:28494 (1.6.1). `check_subface()`: whether the subface has a radius-edge ratio (`radius` over its
    /// shortest edge) above `-q`; `chkfac` is turned to its shortest edge; `param[3]` gets the insertion radius
    /// (the shortest edge, or the larger insertion radius of its ends), `param[4]` the ratio.
    pub fn check_subface(&mut self, chkfac: &mut Face, _ccent: &[Real; 3], radius: Real, param: &mut [Real; 6]) -> bool {
        param[3] = 0.0;
        param[4] = 0.0;
        param[5] = 0.0;

        // Get the shortest edge length.
        let mut emin: Real = 1.0e+30;
        let mut dist: Real;
        let mut shver = 0;
        chkfac.shver = 0;
        while chkfac.shver < 3 {
            dist = distance(&self.pt(self.sorg(*chkfac)), &self.pt(self.sdest(*chkfac)));
            if dist < emin {
                emin = dist;
                shver = chkfac.shver;
            }
            chkfac.shver += 1;
        }
        chkfac.shver = shver;

        let ratio = radius / emin;
        if ratio > self.b.minratio {
            // Set a small value to protect this vertex (refer to J. Shewchuk).
            // Enlarge the insertion radius (due to small angle)
            let pa = self.sorg(*chkfac);
            let pb = self.sdest(*chkfac);
            let ra = self.getpointinsradius(pa);
            let rb = self.getpointinsradius(pb);
            if ra > 0. {
                if ra > emin {
                    emin = ra;
                }
            }
            if rb > 0. {
                if rb > emin {
                    emin = rb;
                }
            }

            param[3] = emin; // emin / 3.; // (emin * b->minratio);
            param[4] = ratio;
            param[5] = 0.; // not used.
            return true; // need to split it.
        }

        false
    }

    /// tetgen.cxx:28544 (1.6.1). `enqueue_subface()`: queue a subface to split: on the stack `stack_enc_subfaces` if
    /// it is encroached by `encpt`, else in the priority queue of its radius-edge ratio `param[4]`.
    pub fn enqueue_subface(&mut self, bface: &Face, encpt: Point, ccent: &[Real; 3], param: &[Real; 6]) {
        let bf = self.split_subfaces_pool.alloc();
        let (forg, fdest, fapex) = (self.sorg(*bface), self.sdest(*bface), self.sapex(*bface));
        {
            let b = &mut self.split_subfaces_pool[bf];
            *b = BadFace::default();
            b.ss = *bface;
            b.forg = forg;
            b.fdest = fdest;
            b.fapex = fapex;
            b.noppo = encpt;
            b.cent[..3].copy_from_slice(ccent);
            b.cent[3..6].copy_from_slice(&param[3..6]);
        }

        if encpt != NULL {
            // Push it into the encroaching stack.
            self.split_subfaces_pool[bf].nextitem = self.stack_enc_subfaces;
            self.stack_enc_subfaces = bf;
        } else {
            // Push it into the priority queue.
            let mut qual: Real = 1.0;
            if param[4] > 1. {
                qual = 1.0 / param[4]; // 1 / radius_edge_ratio.
            }
            // Determine the appropriate queue to put the bad subface into.
            let queuenumber: usize;
            if qual < 1. {
                let q = (64.0 * (1. - qual)) as i32;
                queuenumber = if q > 63 { 63 } else { q as usize };
            } else {
                // It's not a bad shape; put the subface in the lowest-priority queue.
                queuenumber = 0;
            }

            // Are we inserting into an empty queue?
            if self.queuefront[queuenumber] == NULL {
                // Yes, we are inserting into an empty queue.
                //   Will this become the highest-priority queue?
                if queuenumber as i32 > self.firstnonemptyq {
                    // Yes, this is the highest-priority queue.
                    self.nextnonemptyq[queuenumber] = self.firstnonemptyq;
                    self.firstnonemptyq = queuenumber as i32;
                } else {
                    // No, this is not the highest-priority queue.
                    //   Find the queue with next higher priority.
                    let mut i = queuenumber + 1;
                    while self.queuefront[i] == NULL {
                        i += 1;
                    }
                    // Mark the newly nonempty queue as following a higher-priority queue.
                    self.nextnonemptyq[queuenumber] = self.nextnonemptyq[i];
                    self.nextnonemptyq[i] = queuenumber as i32;
                }
                // Put the bad subface at the beginning of the (empty) queue.
                self.queuefront[queuenumber] = bf;
            } else {
                // Add the bad tetrahedron to the end of an already nonempty queue.
                let tail = self.queuetail[queuenumber];
                self.split_subfaces_pool[tail].nextitem = bf;
            }
            // Maintain a pointer to the last subface of the queue.
            self.queuetail[queuenumber] = bf;
        }
    }

    /// tetgen.cxx:28610 (1.6.1). `top_subface()`: the subface to split next (its index in `split_subfaces_pool`,
    /// NULL if none): the top of the encroached stack, else the front of the highest-priority queue.
    pub fn top_subface(&mut self) -> u32 {
        if self.stack_enc_subfaces != NULL {
            self.stack_enc_subfaces
        } else {
            // Keep a record of which queue was accessed in case dequeuebadtetra()
            //   is called later.
            self.recentq = self.firstnonemptyq;
            // If no queues are nonempty, return NULL.
            if self.firstnonemptyq < 0 {
                NULL
            } else {
                // Return the first tetrahedron of the highest-priority queue.
                self.queuefront[self.firstnonemptyq as usize]
            }
        }
    }

    /// tetgen.cxx:28634 (1.6.1). `dequeue_subface()`: remove the subface `top_subface()` returned.
    pub fn dequeue_subface(&mut self) {
        let bf: u32;

        if self.stack_enc_subfaces != NULL {
            bf = self.stack_enc_subfaces;
            self.stack_enc_subfaces = self.split_subfaces_pool[bf].nextitem;
            // Return the bad subface to the pool.
            self.split_subfaces_pool.dealloc(bf);
        } else {
            // If queues were empty last time topbadtetra() was called, do nothing.
            if self.recentq >= 0 {
                let recentq = self.recentq as usize;
                // Find the tetrahedron last returned by topbadtetra().
                bf = self.queuefront[recentq];
                // Remove the tetrahedron from the queue.
                self.queuefront[recentq] = self.split_subfaces_pool[bf].nextitem;
                // If this queue is now empty, update the list of nonempty queues.
                if bf == self.queuetail[recentq] {
                    // Was this the highest-priority queue?
                    if self.firstnonemptyq == self.recentq {
                        // Yes; find the queue with next lower priority.
                        self.firstnonemptyq = self.nextnonemptyq[self.firstnonemptyq as usize];
                    } else {
                        // No; find the queue with next higher priority.
                        let mut i = recentq + 1;
                        while self.queuefront[i] == NULL {
                            i += 1;
                        }
                        self.nextnonemptyq[i] = self.nextnonemptyq[recentq];
                    }
                }
                // Return the bad subface to the pool.
                self.split_subfaces_pool.dealloc(bf);
            }
        }
    }

    /// tetgen.cxx:28709 (1.6.1). `locate_on_surface()`: walk on the facet from the subface `searchsh` to the point
    /// (through the tets at its edges); returns `ONFACE`, `ONEDGE`, `ONVERTEX`, `ENCSEGMENT` (the walk would cross a
    /// segment) or `NONCOPLANAR`, with `searchsh` the subface reached. Ties are broken by C `rand()`.
    pub fn locate_on_surface(&mut self, searchpt: Point, searchsh: &mut Face) -> LocateResult {
        let loc: LocateResult;

        let mut searchtet = self.stpivot(*searchsh);
        if self.ishulltet(searchtet) {
            sesymself(searchsh);
            searchtet = self.stpivot(*searchsh);
        }

        // Select an edge such that pt lies to CCW of it.
        let (mut pa, mut pb, mut pc): (Point, Point, Point) = (NULL, NULL, NULL);
        let mut toppo = [0.0; 3]; // a parallel-shifted point
        let mut n1 = [0.0; 3];
        let mut n2 = [0.0; 3];
        let mut cosang: Real;
        let sp = self.pt(searchpt);

        let mut i = 0;
        while i < 3 {
            pa = self.org(searchtet);
            pb = self.dest(searchtet);
            pc = self.apex(searchtet);
            self.parallel_shift(pa, pb, pc, pa, &mut toppo);
            if self.orient3d_c(&self.pt(pa), &self.pt(pb), &toppo, &sp) > 0. {
                break;
            }
            enextself(&mut searchtet);
            i += 1;
        }
        if i == 3 {
            terminatetetgen(2);
        }

        loop {
            // Let E = [a,b,c] and p lies to the CCW of [a->b].
            // Make sure that the searching vertex and the current subface (a,b,c) are
            //   (nearly) coplanar. We check the dihedral angle between (a,b,c) and
            //   (a,b,searchpt). If it is within the tolerance of co-planar facets,
            //   then we continue the search, otherwise, the search is stopped.
            self.facenormal(pa, pb, pc, &mut n1, 1, None);
            self.facenormal(pb, pa, searchpt, &mut n2, 1, None);
            cosang = dot(&n1, &n2) / (dot(&n1, &n1).sqrt() * dot(&n2, &n2).sqrt());
            if cosang > self.cos_facet_separate_ang_tol {
                // The searching vertex is not coplanar with this subface.
                loc = NONCOPLANAR;
                break;
            }

            self.parallel_shift(pa, pb, pc, pc, &mut toppo);
            let ori1 = self.orient3d_c(&self.pt(pb), &self.pt(pc), &toppo, &sp);
            let ori2 = self.orient3d_c(&self.pt(pc), &self.pt(pa), &toppo, &sp);

            if ori1 > 0. {
                if ori2 > 0. {
                    //break; // Found.
                    loc = ONFACE;
                    break;
                } else if ori2 < 0. {
                    eprevself(&mut searchtet);
                } else {
                    // ori2 == 0
                    eprevself(&mut searchtet);
                    loc = ONEDGE;
                    break;
                }
            } else if ori1 < 0. {
                if ori2 > 0. {
                    enextself(&mut searchtet);
                } else if ori2 < 0. {
                    // Randomly choose one.
                    if self.rand() % 2 != 0 {
                        // flipping a coin.
                        enextself(&mut searchtet);
                    } else {
                        eprevself(&mut searchtet);
                    }
                } else {
                    // ori2 == 0
                    enextself(&mut searchtet);
                }
            } else {
                // ori1 == 0
                if ori2 > 0. {
                    enextself(&mut searchtet); // p lies on edge [b,c].
                    loc = ONEDGE;
                    break;
                } else if ori2 < 0. {
                    eprevself(&mut searchtet);
                } else {
                    // ori2 == 0
                    eprevself(&mut searchtet); // p is coincident with apex.
                    loc = ONVERTEX;
                    break;
                }
            }

            // Check if we want to cross a segment.
            if self.issubseg(searchtet) {
                loc = ENCSEGMENT;
                break;
            }

            // Goto the adjacent subface at this subedge.
            let mut fcount = 0;
            while fcount < 100000 {
                esymself(&mut searchtet);
                if self.issubface(searchtet) {
                    break;
                }
                self.fsymself(&mut searchtet);
                fcount += 1;
            }
            if !self.issubface(searchtet) {
                terminatetetgen(2); // report a bug
            }

            // Update the vertices.
            pa = self.org(searchtet);
            pb = self.dest(searchtet);
            pc = self.apex(searchtet);
        } // while (true)

        *searchsh = self.tspivot(searchtet);

        loc
    }

    /// Whether the subface `f` still exists with the vertices `bak` (TetGen: `(f.sh == NULL) || (f.sh[3] == NULL)`
    /// or other vertices means it was split).
    fn subface_split(&self, f: Face, bak: &[Point; 3]) -> bool {
        if f.sh == NULL || self.s(f.sh).v[0] == NULL {
            true
        } else {
            let ppt = self.s(f.sh).v;
            (ppt[0] != bak[0]) || (ppt[1] != bak[1]) || (ppt[2] != bak[2])
        }
    }

    /// tetgen.cxx:28854 (1.6.1). `split_subface()`: split the subface `splitfac`, encroached by `encpt` (at the
    /// projection of `encpt`, or its circumcentre `ccent` if that is closer to a corner) or of bad quality (at
    /// `ccent`). If the point encroaches upon segments, those are split instead. `param[3]` is the insertion radius,
    /// `param[4]` the radius-edge ratio (0 for an encroached subface). Returns whether a point was inserted (on the
    /// subface or on an encroached segment that split it).
    #[allow(clippy::too_many_arguments)]
    pub fn split_subface(&mut self, splitfac: &mut Face, encpt: Point, ccent: &[Real; 3], param: &mut [Real; 6], qflag: i32, chkencflag: i32, iloc: &mut i32) -> bool {
        let mut searchtet: TriFace;
        let mut searchsh: Face;
        let mut ivf = InsertVertexFlags::default();
        let newpt: Point;
        let bak_pts: [Point; 3];
        let mut is_adjacent_to_sharp_seg = false;
        let mut splitflag = false; // Indicate if any Steiner point is added.

        self.report_progress_bd(false);

        // Check if this subface is adjacent to a sharp segment, i.e., it is incident
        //   by two facets which form an acute dihedral angle.
        let mut checkface = *splitfac;
        let mut checkseg: Face;
        for _i in 0..3 {
            checkseg = self.sspivot(checkface);
            if checkseg.sh != NULL {
                if self.is_sharp_segment(&checkseg) {
                    is_adjacent_to_sharp_seg = true;
                    break;
                }
            }
            senext2self(&mut checkface);
        }

        if is_adjacent_to_sharp_seg {
            // Only split it either it is a bad quality triangle, or due to the
            //   qflag, i.e., mesh size requirement.
            if qflag == 0 {
                if encpt != NULL {
                    *iloc = SHARPCORNER;
                    return false; // reject splitting this subface.
                } else {
                    if param[4] == 0.0 {
                        // It is not a bad quality subface.
                        *iloc = SHARPCORNER;
                        return false; // reject splitting this subface.
                    }
                }
            }
        } // if (is_adjacent)

        // Deciding the inserting point.
        if encpt != NULL {
            // Insert at the projection of the encpt on the facet.
            let mut pos = [0.0; 3];
            let ppt = self.s(splitfac.sh).v;
            self.projpt2face(&self.pt(encpt), ppt[0], ppt[1], ppt[2], &mut pos);
            newpt = self.makepoint(FREEFACETVERTEX);
            *self.pt_mut(newpt) = pos;

            //if (is_adjacent) {
            // Check whether this new position is too close to an existing vertex.
            let prjdist = distance(&self.pt(encpt), &self.pt(newpt));
            let mut dist: Real;
            let mut mindist: Real = 1.0e+30;
            for i in 0..3 {
                dist = distance(&self.pt(ppt[i]), &self.pt(newpt));
                if dist < mindist {
                    mindist = dist;
                }
            }
            if mindist < prjdist {
                // Use the circumcenter of this triange instead of the proj of encpt.
                *self.pt_mut(newpt) = *ccent;
            }
            //}
        } else {
            newpt = self.makepoint(FREEFACETVERTEX);
            // Split the subface at its circumcenter.
            *self.pt_mut(newpt) = *ccent;
        }

        // This info is needed by create_a_shorter_edge() (called in insertpoint()).
        self.setpoint2sh(newpt, sencode(*splitfac));

        searchsh = *splitfac;
        ivf.iloc = self.locate_on_surface(newpt, &mut searchsh);

        if ivf.iloc == ENCSEGMENT {
            // Point lies in the outside of the facet.
            self.pointdealloc(newpt);
            *iloc = FENSEDIN; // it is a fested in vertex.
            return splitflag;
        } else if ivf.iloc == ONVERTEX {
            self.pointdealloc(newpt);
            *iloc = ONVERTEX;
            return splitflag;
        } else if ivf.iloc == NONCOPLANAR {
            self.pointdealloc(newpt);
            *iloc = NONCOPLANAR;
            return splitflag;
        }

        if (ivf.iloc != ONFACE) && (ivf.iloc != ONEDGE) {
            terminatetetgen(2); // report a bug
        }

        // Insert the point.
        searchtet = self.stpivot(searchsh);
        ivf.bowywat = 3; // Use Bowyer-Watson. Preserve subsegments and subfaces;
        ivf.lawson = 2;
        ivf.rejflag = 1; // Do check the encroachment of segments.
        if self.b.metric != 0 {
            ivf.rejflag |= 4; // Do check encroachment of protecting balls.
        }
        ivf.chkencflag = chkencflag & !1;
        ivf.sloc = INSTAR; // ivf.iloc;
        ivf.sbowywat = 3; // ivf.bowywat;
        ivf.splitbdflag = 1;
        ivf.validflag = 1;
        ivf.respectbdflag = 1;
        ivf.assignmeshsize = self.b.metric;

        ivf.refineflag = 2;
        ivf.refinesh = *splitfac;

        ivf.smlenflag = self.useinsertradius; // Update the insertion radius.

        // Reject a near Steiner point on this subface when:
        //  - the insertion of the reject ccent is not due to mesh size (qflag).
        if qflag == 0 {
            ivf.check_insert_radius = self.useinsertradius;
        }
        ivf.parentpt = NULL; // init

        if self.insertpoint(newpt, &mut searchtet, Some(&mut searchsh), None, &mut ivf) != 0 {
            self.st_facref_count += 1;
            if self.steinerleft > 0 {
                self.steinerleft -= 1;
            }
            if self.useinsertradius != 0 {
                let mut rv: Real = 0.0; // param[3]; // emin, maybe zero.

                if is_adjacent_to_sharp_seg {
                    // if (encpt != NULL) {
                    // A sharp (dihedral) angle is involved.
                    // Insertion radius must be > 0.
                    let l = ivf.smlen / 3.;
                    // Choose the larger one between param[3] and L
                    rv = if param[3] > l { param[3] } else { l };
                }

                self.setpointinsradius(newpt, rv);
                self.setpoint2ppt(newpt, ivf.parentpt);
                if self.smallest_insradius > ivf.smlen {
                    self.smallest_insradius = ivf.smlen;
                }
            }
            if self.flipstack != NULL {
                let mut fc = FlipConstraints { chkencflag: chkencflag & !1, enqflag: 2, ..FlipConstraints::default() };
                self.lawsonflip3d(&mut fc);
                //unflipqueue->restart();
            }

            if !self.bl[LATER_UNFLIP_QUEUE].is_empty() {
                self.bl[LATER_UNFLIP_QUEUE].clear();
            }

            *iloc = ivf.iloc;
            return true;
        }

        // Point is not inserted.
        self.pointdealloc(newpt);

        if ivf.iloc == ENCSEGMENT {
            // Bakup the split subface.
            bak_pts = self.s(splitfac.sh).v;

            let ref_segment = (self.b.cdtrefine & 1) > 0; // -D1, -D3, -D5, or -D7

            if ref_segment || qflag != 0 {
                // Select an encroached segment and split it.
                let mut i = 0;
                while i < self.bl[ENCSEGLIST].len() {
                    let mut bf = self.bl[ENCSEGLIST][i];
                    if (bf.ss.sh == NULL) || (self.sorg(bf.ss) != bf.forg) || (self.sdest(bf.ss) != bf.fdest) {
                        i += 1;
                        continue; // Skip this segment.
                    }
                    let mut tmp_iloc: i32 = 0;
                    let split = self.split_segment(&mut bf.ss, NULL, param, qflag, chkencflag | 1, &mut tmp_iloc);
                    if i < self.bl[ENCSEGLIST].len() {
                        self.bl[ENCSEGLIST][i].ss = bf.ss;
                    }
                    if split {
                        // A Steiner point is inserted on an encroached segment.
                        // Check if this subface is split as well.
                        if self.subface_split(*splitfac, &bak_pts) {
                            splitflag = true;
                            break;
                        }
                    }
                    i += 1;
                }
            } // if (ref_segment)
            self.bl[ENCSEGLIST].clear();
            // Some segments may be encroached.
            if self.badsubsegs.items() > 0 {
                //repairencsegs(param, qflag, (chkencflag | 1));
                self.repairencsegs(param, 0, chkencflag | 1); // qflag = 0
            }
            // Check if this subface is split as well.
            if self.subface_split(*splitfac, &bak_pts) {
                splitflag = true;
            }
        } else if ivf.iloc == NEARVERTEX {
            //terminatetetgen(this, 2); // report a bug
        }

        *iloc = ivf.iloc;
        splitflag
    }

    /// tetgen.cxx:29110 (1.6.1). `repairencfacs()`: split the subfaces queued in `badsubfacs` (when encroached or of
    /// bad quality) and in `split_subfaces_pool`, until none is left; unsplit ones go to `unsplit_subfaces`.
    /// `param[3]` may hold the insertion radius of a rejected tet circumcentre (restored at the end).
    pub fn repairencfacs(&mut self, param: &mut [Real; 6], qflag: i32, chkencflag: i32) {
        let mut encpt: Point;
        let mut ccent = [0.0; 3];
        let mut radius: Real = 0.0;
        let mut split_count = 0;
        let mut rej_count = 0;

        let ref_subface = (self.b.cdtrefine & 2) > 0; // -D2, -D3, -D6, -D7

        let bak_minratio = self.b.minratio;
        let qrefinelist = self.b.refine != 0; // || (in->refine_elem_list != NULL) (not ported)
        if qrefinelist {
            //ref_subface = true;
            if self.b.minratio > 2.5 {
                self.b.minratio = 2.5;
                self.minratio_ang = (1. / (2. * self.b.minratio)).asin();
            }
        }

        // This function may be called from split_tetrahedron(). In this case, the
        //   insertion radius of the rejected circumcenter is stored in param[3].
        //   The check_subface() will return the insertion radius of the circumcenter
        //   of a bad quality subface also in param[3].
        let tet_emin = param[3];

        while (ref_subface || qrefinelist) && ((self.badsubfacs.items() > 0) || (self.split_subfaces_pool.items() > 0)) {
            if self.badsubfacs.items() > 0 {
                self.badsubfacs.traversalinit();
                let mut q = self.badsubfacs.traverse();
                while q != NULL {
                    let mut bface = self.badsubfacs[q];
                    // A queued subface may have been deleted (split).
                    if self.shalive(bface) {
                        // A queued subface may have been processed.
                        if self.smarktest2ed(bface) {
                            self.sunmarktest2(bface);
                            for i in 3..6 {
                                param[i] = 0.; // Clear previous values.
                            }
                            if self.get_subface_ccent(&bface, &mut ccent) {
                                encpt = NULL;
                                if qrefinelist {
                                    // Only check quality, ignore encroachment.
                                    radius = distance(&self.pt(self.sorg(bface)), &ccent);
                                    if self.check_subface(&mut bface, &ccent, radius, param) {
                                        if tet_emin > 0. {
                                            // Use the larger one.
                                            param[3] = if param[3] > tet_emin { param[3] } else { tet_emin };
                                        }
                                        self.enqueue_subface(&bface, NULL, &ccent, param);
                                    }
                                } else {
                                    if self.check_enc_subface(&bface, &mut encpt, &ccent, &mut radius) {
                                        param[3] = tet_emin; // maybe zero.
                                        self.enqueue_subface(&bface, encpt, &ccent, param);
                                    } else {
                                        if self.check_subface(&mut bface, &ccent, radius, param) {
                                            if tet_emin > 0. {
                                                // Use the larger one.
                                                param[3] = if param[3] > tet_emin { param[3] } else { tet_emin };
                                            }
                                            self.enqueue_subface(&bface, NULL, &ccent, param);
                                        }
                                    }
                                }
                                self.badsubfacs[q] = bface;
                            } else {
                                // report a bug.
                                terminatetetgen(2);
                            }
                        }
                    }
                    q = self.badsubfacs.traverse();
                } // while (bface != NULL)

                self.badsubfacs.restart(); // clear this pool

                // check_enc_subface() may find some non-Delaunay subfaces.
                if self.flippool.items() > 0 {
                    let mut fc = FlipConstraints { chkencflag, enqflag: 2, ..FlipConstraints::default() };
                    self.lawsonflip3d(&mut fc);
                }
            } // if (badsubfacs->items > 0)

            if self.split_subfaces_pool.items() == 0 {
                break;
            }

            // Stop if we have used the desried number of Steiner points.
            if self.steinerleft == 0 {
                break;
            }
            // Stop if the desried number of tetrahedra is reached.
            if (self.elem_limit > 0) && ((self.tetrahedrons.items - self.hullsize) > self.elem_limit) {
                break;
            }

            let bf = self.top_subface();
            let mut b = self.split_subfaces_pool[bf];

            if (b.ss.sh != NULL) && (self.sorg(b.ss) == b.forg) && (self.sdest(b.ss) == b.fdest) && (self.sapex(b.ss) == b.fapex) {
                // Try to split this subface.
                encpt = b.noppo; // The encroaching vertex.
                ccent.copy_from_slice(&b.cent[..3]);
                param[3..6].copy_from_slice(&b.cent[3..6]);
                split_count += 1;

                let mut iloc: i32 = UNKNOWN;
                let split = self.split_subface(&mut b.ss, encpt, &ccent, param, qflag, chkencflag, &mut iloc);
                self.split_subfaces_pool[bf].ss = b.ss;
                if !split {
                    rej_count += 1;
                    if qflag != 0 || (iloc != SHARPCORNER) {
                        // Queue a unsplit (bad quality) subface.
                        let bt = self.split_subfaces_pool[bf];
                        self.unsplit_subfaces.push(bt);
                    }
                }
            }
            self.dequeue_subface();
        } // while ((badsubfacs->items > 0) || (split_subfaces_pool->items > 0))

        if self.b.verbose > 3 {
            eprintln!("      Tried to split {} subfaces, {} were rejected.", split_count, rej_count);
        }
        param[3] = tet_emin; // Restore this value.

        if self.badsubfacs.items() > 0 {
            // Clean this list (due to the ref_subface flag)
            self.clean_badsh_pool(BADSUBFACS);
        } // if (badsubfacs->items > 0)

        if self.split_subfaces_pool.items() > 0 {
            if self.steinerleft == 0 {
                if self.b.verbose != 0 {
                    eprintln!("The desired number of Steiner points is reached.");
                }
            } else if self.elem_limit > 0 {
                if self.b.verbose != 0 {
                    eprintln!("The desired number {} of elements is reached.", self.elem_limit);
                }
            }
            self.split_subfaces_pool.restart(); // Clear this pool.
            self.unsplit_subfaces.clear();
            self.stack_enc_subfaces = NULL;
        }

        self.b.minratio = bak_minratio;
        self.minratio_ang = (1. / (2. * self.b.minratio)).asin();
    }
}
