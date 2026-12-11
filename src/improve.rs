//! Mesh smoothing and improvement of TetGen 1.6.1 (tetgen.cxx, `optimize_cxx`): `smooth_vertices`, `improve_mesh`
//! and what they call.
//!
//! Port of TetGen 1.6.1 by Hang Si (WIAS Berlin). AGPL-3.0-or-later.

use crate::mesh::*;

impl TetgenMesh {
    /// tetgen.cxx:31532 (1.6.1). The midpoint of the two neighbours of a Steiner point in a segment.
    pub fn get_seg_laplacian_center(&mut self, mesh_vert: Point, target: &mut [Real; 3]) -> i32 {
        if self.pointtype(mesh_vert) == UNUSEDVERTEX {
            return 0;
        }

        let mut leftseg;
        let mut rightseg;

        leftseg = sdecode(self.point2sh(mesh_vert));
        leftseg.shver = 0;
        if self.sdest(leftseg) == mesh_vert {
            rightseg = senext(leftseg);
            self.spivotself(&mut rightseg);
            rightseg.shver = 0;
            if self.sorg(rightseg) != mesh_vert {
                sesymself(&mut rightseg);
            }
            if self.sorg(rightseg) != mesh_vert {
                terminatetetgen(2);
            }
        } else {
            rightseg = leftseg;
            leftseg = senext2(rightseg);
            self.spivotself(&mut leftseg);
            leftseg.shver = 0;
            if self.sdest(leftseg) != mesh_vert {
                sesymself(&mut leftseg);
            }
            if self.sdest(leftseg) != mesh_vert {
                terminatetetgen(2);
            }
        }
        let lpt = self.pt(self.sorg(leftseg));
        let rpt = self.pt(self.sdest(rightseg));

        for j in 0..3 {
            target[j] = 0.5 * (lpt[j] + rpt[j]);
        }

        1
    }

    /// tetgen.cxx:31584 (1.6.1). The Laplacian centre of a Steiner point in a facet (the average of its link
    /// vertices in the facet, each counted twice).
    pub fn get_surf_laplacian_center(&mut self, mesh_vert: Point, target: &mut [Real; 3]) -> i32 {
        if self.pointtype(mesh_vert) == UNUSEDVERTEX {
            return 0;
        }

        self.getvertexstar(1, mesh_vert, CAVEOLDTETLIST, None, Some(CAVESHLIST));

        // The number of vertices is the same as the number of edges.
        let npt = self.fl[CAVESHLIST].len();

        for j in 0..3 {
            target[j] = 0.;
        }

        for i in 0..npt {
            let cavesh = self.fl[CAVESHLIST][i];
            let e1 = self.pt(self.sorg(cavesh));
            let e2 = self.pt(self.sdest(cavesh));
            for j in 0..3 {
                target[j] += e1[j];
            }
            for j in 0..3 {
                target[j] += e2[j];
            }
        }

        // We added every link vertex twice.
        let npt2 = npt * 2;

        for j in 0..3 {
            target[j] /= npt2 as Real;
        }

        self.tl[CAVEOLDTETLIST].clear();
        self.fl[CAVESHLIST].clear();
        1
    }

    /// tetgen.cxx:31632 (1.6.1). The Laplacian centre of a Steiner point in the volume (the average of its link
    /// vertices). Leaves its star in `caveoldtetlist`.
    pub fn get_laplacian_center(&mut self, mesh_vert: Point, target: &mut [Real; 3]) -> i32 {
        if self.pointtype(mesh_vert) == UNUSEDVERTEX {
            return 0;
        }
        self.getvertexstar(1, mesh_vert, CAVEOLDTETLIST, Some(CAVETETVERTLIST), None);

        // Calculate the laplacian center.
        let npt = self.pl[CAVETETVERTLIST].len();

        for j in 0..3 {
            target[j] = 0.;
        }

        for i in 0..npt {
            let pt = self.pt(self.pl[CAVETETVERTLIST][i]);
            for j in 0..3 {
                target[j] += pt[j];
            }
        }

        for j in 0..3 {
            target[j] /= npt as Real;
        }

        self.pl[CAVETETVERTLIST].clear();
        1
    }

    /// tetgen.cxx:31668 (1.6.1). Moves a vertex by `smooth_alpha` towards `target` if no tet of its star inverts.
    ///
    /// (TetGen halves `alpha` and retries up to three times, but never resets `moveflag`, so a first failure is
    /// final; this is reproduced.)
    pub fn move_vertex(&mut self, mesh_vert: Point, target: &[Real; 3]) -> bool {
        if self.pointtype(mesh_vert) == UNUSEDVERTEX {
            if !self.tl[CAVEOLDTETLIST].is_empty() {
                self.tl[CAVEOLDTETLIST].clear();
            }
            return false;
        }
        // Do not move if the target is already very close the vertex.
        if distance(&self.pt(mesh_vert), target) < self.minedgelength {
            if !self.tl[CAVEOLDTETLIST].is_empty() {
                self.tl[CAVEOLDTETLIST].clear();
            }
            return false;
        }
        let mut ori: Real;

        let mut dir = [0.0; 3];
        let mut newpos = [0.0; 3];
        let mut alpha = self.b.smooth_alpha; // 0.3;

        let mv = self.pt(mesh_vert);
        for j in 0..3 {
            dir[j] = target[j] - mv[j];
            newpos[j] = mv[j] + alpha * dir[j];
        }

        if self.tl[CAVEOLDTETLIST].is_empty() {
            self.getvertexstar(1, mesh_vert, CAVEOLDTETLIST, None, None);
        }

        let mut moveflag = true;
        let mut iter = 0;

        while iter < 3 {
            for i in 0..self.tl[CAVEOLDTETLIST].len() {
                let cavetet = self.tl[CAVEOLDTETLIST][i];
                if self.ishulltet(cavetet) {
                    continue; // Skip a hull face.
                }

                let pa = self.org(cavetet);
                let pb = self.dest(cavetet);
                let pc = self.apex(cavetet);
                ori = self.orient3d_c(&self.pt(pa), &self.pt(pb), &self.pt(pc), &newpos);
                if ori >= 0. {
                    moveflag = false;
                    break; // This tet becomes invalid.
                }
            }
            if moveflag {
                break;
            } else {
                alpha /= 2.;
                for j in 0..3 {
                    newpos[j] = mv[j] + alpha * dir[j];
                }
                iter += 1;
            }
        } // while (iter < 3)

        if moveflag {
            *self.pt_mut(mesh_vert) = newpos;

            // Push all faces of this vertex star and link into queue.
            for i in 0..self.tl[CAVEOLDTETLIST].len() {
                let mut cavetet = self.tl[CAVEOLDTETLIST][i];
                if self.ishulltet(cavetet) {
                    continue; // Skip a hull face.
                }
                self.flippush(&cavetet);
                for _j in 0..3 {
                    let checkface = esym(cavetet);
                    let neightet = self.fsym(checkface);
                    if !self.facemarked(neightet) {
                        self.flippush(&checkface);
                    }
                    enextself(&mut cavetet);
                }
                self.tl[CAVEOLDTETLIST][i] = cavetet;
            }

            if self.badtetrahedrons_on {
                // queue all cavity tets for quality check.
                for i in 0..self.tl[CAVEOLDTETLIST].len() {
                    let cavetet = self.tl[CAVEOLDTETLIST][i];
                    if self.ishulltet(cavetet) {
                        continue; // Skip a hull face.
                    }
                    self.enqueuetetrahedron(&cavetet);
                }
            }

            let mut fc = FlipConstraints { enqflag: 2, ..FlipConstraints::default() }; // queue all exterior faces of a flip.
            if self.badtetrahedrons_on {
                fc.chkencflag = 4; // queue new tets for quality check.
            }
            self.lawsonflip3d(&mut fc);
        } // if (moveflag)

        self.tl[CAVEOLDTETLIST].clear();
        moveflag
    }

    /// tetgen.cxx:31780 (1.6.1). Laplacian smoothing of the Steiner points (in segments, facets, then the volume,
    /// as `smooth_cirterion` says), `smooth_maxiter` rounds.
    pub fn smooth_vertices(&mut self) {
        if self.b.quiet == 0 {
            eprintln!("Smoothing vertices...");
        }

        if self.b.verbose != 0 {
            eprintln!("  Smooth criterion   = {}", self.b.smooth_cirterion);
            eprintln!("  Smooth iterations  = {}", self.b.smooth_maxiter);
            eprintln!("  Smooth relax-alpha = {}", fmt_g(self.b.smooth_alpha, 6));
        }

        let mut smpt_list: Vec<Point> = Vec::new();
        let mut surf_smpt_list: Vec<Point> = Vec::new();
        let mut seg_smpt_list: Vec<Point> = Vec::new();

        self.points.traversalinit();
        let mut ptloop = self.pointtraverse();
        while ptloop != NULL {
            let vt = self.pointtype(ptloop);
            if vt == FREEVOLVERTEX {
                smpt_list.push(ptloop);
            } else if vt == FREEFACETVERTEX {
                surf_smpt_list.push(ptloop);
            } else if vt == FREESEGVERTEX {
                seg_smpt_list.push(ptloop);
            }
            ptloop = self.pointtraverse();
        }

        if (smpt_list.len() as i64 != self.st_volref_count) || (surf_smpt_list.len() as i64 != self.st_facref_count) || (seg_smpt_list.len() as i64 != self.st_segref_count) {
            terminatetetgen(2);
        }

        if self.b.verbose > 1 {
            eprintln!("  Smoothing ({}, {}) {} vertices.", self.st_segref_count, self.st_facref_count, self.st_volref_count);
        }

        // Allocate a list of target points.
        let mut target_list = vec![[0.0 as Real; 3]; smpt_list.len()];
        let mut surf_target_list = vec![[0.0 as Real; 3]; surf_smpt_list.len()];
        let mut seg_target_list = vec![[0.0 as Real; 3]; seg_smpt_list.len()];

        let bak_flipcount = self.flip23count + self.flip32count + self.flip44count;
        let mut movedcount;
        let mut total_movecount = 0;
        let mut unmovedcount;
        let mut total_unmovedcount = 0;
        let maxiter = self.b.smooth_maxiter;

        for iter in 0..maxiter {
            movedcount = 0;
            unmovedcount = 0;

            if (self.b.smooth_cirterion & 4) > 0 {
                // -s4, -s5, -s6, -s7, default -s3
                for i in 0..seg_smpt_list.len() {
                    self.get_seg_laplacian_center(seg_smpt_list[i], &mut seg_target_list[i]);
                }
                for i in 0..seg_smpt_list.len() {
                    if self.move_vertex(seg_smpt_list[i], &seg_target_list[i]) {
                        if self.bl[LATER_UNFLIP_QUEUE].len() as i64 > self.b.unflip_queue_limit as i64 {
                            self.recoverdelaunay(&mut FlipConstraints::default());
                        }
                        movedcount += 1;
                    } else {
                        unmovedcount += 1;
                    }
                }
            }

            if (self.b.smooth_cirterion & 2) > 0 {
                // default -s3
                for i in 0..surf_smpt_list.len() {
                    self.get_surf_laplacian_center(surf_smpt_list[i], &mut surf_target_list[i]);
                }
                for i in 0..surf_smpt_list.len() {
                    if self.move_vertex(surf_smpt_list[i], &surf_target_list[i]) {
                        if self.bl[LATER_UNFLIP_QUEUE].len() as i64 > self.b.unflip_queue_limit as i64 {
                            self.recoverdelaunay(&mut FlipConstraints::default());
                        }
                        movedcount += 1;
                    } else {
                        unmovedcount += 1;
                    }
                }
            }

            if (self.b.smooth_cirterion & 1) > 0 {
                // default -s3
                for i in 0..smpt_list.len() {
                    self.get_laplacian_center(smpt_list[i], &mut target_list[i]);
                    self.tl[CAVEOLDTETLIST].clear();
                }
                for i in 0..smpt_list.len() {
                    if self.move_vertex(smpt_list[i], &target_list[i]) {
                        if self.bl[LATER_UNFLIP_QUEUE].len() as i64 > self.b.unflip_queue_limit as i64 {
                            self.recoverdelaunay(&mut FlipConstraints::default());
                        }
                        movedcount += 1;
                    } else {
                        unmovedcount += 1;
                    }
                }
            }

            if movedcount == 0 {
                break;
            }

            if self.b.verbose > 1 {
                eprintln!("  iter={}, smoothed {} vertices, {} unsmoothed", iter, movedcount, unmovedcount);
            }

            total_movecount += movedcount;
            total_unmovedcount += unmovedcount;

            if !self.bl[LATER_UNFLIP_QUEUE].is_empty() {
                self.recoverdelaunay(&mut FlipConstraints::default());
            }
        } // iter

        if self.b.verbose > 1 {
            eprintln!("  Smoothed {} ({}) times, flipped {} faces.", total_movecount, total_unmovedcount, self.flip23count + self.flip32count + self.flip44count - bak_flipcount);
        }
    }

    /// tetgen.cxx:31959 (1.6.1). Finds the tet `[pa, pb, pc, pd]` (into `searchtet`).
    pub fn get_tet(&mut self, pa: Point, pb: Point, pc: Point, pd: Point, searchtet: &mut TriFace) -> bool {
        if self.getedge(pa, pb, searchtet) != 0 {
            let mut spintet = *searchtet;
            loop {
                if self.apex(spintet) == pc {
                    *searchtet = spintet;
                    break;
                }
                self.fnextself(&mut spintet);
                if spintet.tet == searchtet.tet {
                    break;
                }
            }
            if self.apex(*searchtet) == pc {
                if self.oppo(*searchtet) == pd {
                    return true;
                } else {
                    self.fsymself(searchtet);
                    if self.oppo(*searchtet) == pd {
                        return true;
                    }
                }
            }
        }

        false
    }

    /// tetgen.cxx:32178 (1.6.1). Pushes a bad-quality tet into the priority queue (64 queues by `1 / log(key)`).
    pub fn enqueue_badtet(&mut self, bf: &BadFace) {
        let bt = self.badqual_tets_pool.alloc();

        self.badqual_tets_pool[bt] = *bf;
        self.badqual_tets_pool[bt].nextitem = NULL; // important, this pointer is used to recongise the last
        //   item in each priority queue.

        // Push it into the priority queue.
        let qual = 1.0 / bf.key.ln();

        // Determine the appropriate queue to put the bad subface into.
        let mut queuenumber: usize = 0;
        if qual < 1.0 {
            let q = (64.0 * (1.0 - qual)) as i32;
            queuenumber = if q > 63 { 63 } else { q as usize };
        }

        // Are we inserting into an empty queue?
        if self.bt_queuefront[queuenumber] == NULL {
            // Yes, we are inserting into an empty queue.
            //   Will this become the highest-priority queue?
            if queuenumber as i32 > self.bt_firstnonemptyq {
                // Yes, this is the highest-priority queue.
                self.bt_nextnonemptyq[queuenumber] = self.bt_firstnonemptyq;
                self.bt_firstnonemptyq = queuenumber as i32;
            } else {
                // No, this is not the highest-priority queue.
                //   Find the queue with next higher priority.
                let mut i = queuenumber + 1;
                while self.bt_queuefront[i] == NULL {
                    i += 1;
                }
                // Mark the newly nonempty queue as following a higher-priority queue.
                self.bt_nextnonemptyq[queuenumber] = self.bt_nextnonemptyq[i];
                self.bt_nextnonemptyq[i] = queuenumber as i32;
            }
            // Put the bad subface at the beginning of the (empty) queue.
            self.bt_queuefront[queuenumber] = bt;
        } else {
            // Add the bad tetrahedron to the end of an already nonempty queue.
            let tail = self.bt_queuetail[queuenumber];
            self.badqual_tets_pool[tail].nextitem = bt;
        }
        // Maintain a pointer to the last subface of the queue.
        self.bt_queuetail[queuenumber] = bt;
    }

    /// tetgen.cxx:32249 (1.6.1). The bad-quality tet of highest priority (its index in `badqual_tets_pool`, NULL if
    /// none).
    pub fn top_badtet(&mut self) -> u32 {
        // Keep a record of which queue was accessed in case dequeuebadtetra()
        //   is called later.
        self.bt_recentq = self.bt_firstnonemptyq;
        // If no queues are nonempty, return NULL.
        if self.bt_firstnonemptyq < 0 {
            NULL
        } else {
            // Return the first tetrahedron of the highest-priority queue.
            self.bt_queuefront[self.bt_firstnonemptyq as usize]
        }
    }

    /// tetgen.cxx:32269 (1.6.1). Removes the tet returned by the last `top_badtet()` from the priority queue.
    pub fn dequeue_badtet(&mut self) {
        // If queues were empty last time topbadtetra() was called, do nothing.
        if self.bt_recentq >= 0 {
            let recentq = self.bt_recentq as usize;
            // Find the tetrahedron last returned by topbadtetra().
            let bt = self.bt_queuefront[recentq];
            // Remove the tetrahedron from the queue.
            self.bt_queuefront[recentq] = self.badqual_tets_pool[bt].nextitem;
            // If this queue is now empty, update the list of nonempty queues.
            if bt == self.bt_queuetail[recentq] {
                // Was this the highest-priority queue?
                if self.bt_firstnonemptyq == self.bt_recentq {
                    // Yes; find the queue with next lower priority.
                    self.bt_firstnonemptyq = self.bt_nextnonemptyq[self.bt_firstnonemptyq as usize];
                } else {
                    // No; find the queue with next higher priority.
                    let mut i = recentq + 1;
                    while self.bt_queuefront[i] == NULL {
                        i += 1;
                    }
                    self.bt_nextnonemptyq[i] = self.bt_nextnonemptyq[recentq];
                }
            }
            // Return the badface to the pool.
            self.badqual_tets_pool.dealloc(bt);
        }
    }

    /// tetgen.cxx:32314 (1.6.1). (Not called by TetGen 1.6.1.)
    #[allow(dead_code)]
    pub fn construct_point_from_edge(&self, e1: &[Real; 3], e2: &[Real; 3], mov_unit_vec: &[Real; 3], t: Real, angle_degree: Real, newpt: &mut [Real; 3]) -> bool {
        let mut costh2 = (angle_degree / 180. * PI).cos();
        costh2 *= costh2;

        let v = *mov_unit_vec;
        let b = [e2[0] - e1[0], e2[1] - e1[1], e2[2] - e1[2]];

        let a_ = dot(&v, &v) * dot(&v, &v) * (costh2 - 1.);
        let b_ = 2. * dot(&v, &v) * (0.25 * dot(&b, &b)) * (costh2 + 1.) - dot(&v, &b) * costh2;
        let c_ = 1. / 16. * (dot(&b, &b) * dot(&b, &b)) * (costh2 - 1.);

        let delta = b_ * b_ - 4. * a_ * c_;
        if delta < 0. {
            return false;
        }

        let x1 = (-b_ + delta.sqrt()) / (2. * a_);
        let x2 = (-b_ - delta.sqrt()) / (2. * a_);

        let h;
        if x1 > 0. {
            if x2 > 0. {
                h = if x1 < x2 { x1.sqrt() } else { x2.sqrt() };
            } else {
                h = x1.sqrt();
            }
        } else if x2 > 0. {
            h = x2.sqrt();
        } else {
            return false;
        }

        // Calculate the new point.
        let mut mid = [0.0; 3];
        for i in 0..3 {
            mid[i] = e1[i] + t * b[i];
        }
        for i in 0..3 {
            newpt[i] = mid[i] + h * v[i];
        }

        true
    }

    /// tetgen.cxx:32381 (1.6.1). Moves `mesh_vert` (coordinates; `mesh_pt` is the point if it is one, else NULL)
    /// along `move_dir`, or towards `target_vert`, to the sampled position of best quality of its star (in
    /// `cavebdrylist`; reversed faces if `insertpoint()` left them there).
    ///
    /// (TetGen calls `getvertexstar()` on `mesh_vert` when `cavebdrylist` is empty; its only caller passes a
    /// coordinate array with the list filled. The port stops with `terminatetetgen(2)` for an empty list and no point.)
    #[allow(clippy::too_many_arguments)]
    pub fn move_vertex_to_improve(&mut self, mesh_vert: &mut [Real; 3], mesh_pt: Point, target_vert: Option<&[Real; 3]>, move_dir: &[Real; 3], in_asp: Real, in_cosmaxd: Real) -> bool {
        // if cavebdrylist was created from insertoiubt(), we need to reverse its
        //   face orientation, do not clean it after this function.
        let mut reverse_ori_flag = false;
        let mut clean_list_flag = true;

        if self.tl[CAVEBDRYLIST].is_empty() {
            if mesh_pt == NULL {
                terminatetetgen(2);
            }
            self.getvertexstar(1, mesh_pt, CAVEBDRYLIST, None, None);
        } else {
            reverse_ori_flag = true;
            clean_list_flag = false;
        }
        let mut target = [0.0; 3];

        if let Some(tv) = target_vert {
            target = *tv;
        } else {
            // Calculate a target point.
            let mut far_pt = [0.0; 3];
            let mut ip = [0.0; 3];
            let mut u: Real = 0.0;
            let mut u1: Real = 1.0;

            // Construct a far enough point.
            for i in 0..3 {
                far_pt[i] = mesh_vert[i] + self.longest * move_dir[i];
            }

            // Find the face in the boundary the cavity which intersects by the line
            //   segment {startpt, farpt}.
            for i in 0..self.tl[CAVEBDRYLIST].len() {
                let cavetet = self.tl[CAVEBDRYLIST][i];
                let pa = self.org(cavetet);
                let pb = self.dest(cavetet);
                let pc = self.apex(cavetet);
                // Check if [startpt,farpt] intersects [a,b,c], level = 0.
                if (pa != DUMMYPOINT) && (pb != DUMMYPOINT) && (pc != DUMMYPOINT) {
                    // Is this oriented face visible by 'far_pt'?
                    let mut ori = self.orient3d_c(&self.pt(pa), &self.pt(pb), &self.pt(pc), &far_pt);
                    if reverse_ori_flag {
                        ori = -ori;
                    }
                    if ori >= 0. {
                        // Found, calculate the intersection point.
                        self.planelineint(&self.pt(pa), &self.pt(pb), &self.pt(pc), mesh_vert, &far_pt, &mut ip, &mut u);
                        if u1 > u {
                            u1 = u;
                        }
                    }
                }
            } // i

            if (u1 > 0.) && (u1 < 1.) {
                for i in 0..3 {
                    target[i] = mesh_vert[i] + u1 * (far_pt[i] - mesh_vert[i]);
                }
            } else {
                return false; // not smoothed.
            }
        }

        let dist = distance(mesh_vert, &target);
        if dist < 3. * self.minedgelength {
            return false; // The distance is too small.
        }

        // Sample 18 positions between mesh_vert and target.
        let mut bf = BadFace::default();
        let mut min_max_asp: Real = 1.0e+30;
        let mut max_min_cosmaxd: Real = -1.0;
        let mut candpt = [0.0; 3];
        let mut optpt = [0.0; 3];
        let mut opt_iter = -1;

        let mut vec = [0.0; 3];
        for j in 0..3 {
            vec[j] = target[j] - mesh_vert[j];
        }

        for iter in 0..18 {
            // Check the sample poisition.
            for j in 0..3 {
                candpt[j] = mesh_vert[j] + ((iter + 1) as Real) / 20. * vec[j];
            }

            let mut max_asp: Real = 0.;
            let mut min_cosmaxd: Real = 1.0;
            let n = self.tl[CAVEBDRYLIST].len();
            let mut i = 0;
            while i < n {
                let cavetet = self.tl[CAVEBDRYLIST][i];
                let (pa, pb, pc);
                if reverse_ori_flag {
                    pb = self.org(cavetet);
                    pa = self.dest(cavetet);
                    pc = self.apex(cavetet);
                } else {
                    pa = self.org(cavetet);
                    pb = self.dest(cavetet);
                    pc = self.apex(cavetet);
                }
                if (pa == DUMMYPOINT) || (pb == DUMMYPOINT) || (pc == DUMMYPOINT) {
                    i += 1;
                    continue;
                }

                let ori = self.orient3d_c(&self.pt(pa), &self.pt(pb), &self.pt(pc), &candpt);
                if ori >= 0. {
                    break;
                }
                if self.get_tetqual4_c(pa, pb, pc, &candpt, &mut bf) {
                    if in_asp > 0. {
                        if bf.key > in_asp {
                            break; // // quality is worse, not improved.
                        }
                        max_asp = if max_asp > bf.key { max_asp } else { bf.key };
                    } else if in_cosmaxd >= -1.0 {
                        if bf.cent[0] < in_cosmaxd {
                            break; // quality is worse, not improved.
                        }
                        min_cosmaxd = if min_cosmaxd < bf.cent[0] { min_cosmaxd } else { bf.cent[0] };
                    } else {
                        terminatetetgen(2);
                    }
                } else {
                    break;
                }
                i += 1;
            } // i

            if i == n {
                // Found an improved position. Update the optimal position
                if in_asp > 0. {
                    if min_max_asp < max_asp {
                        opt_iter = iter;
                        min_max_asp = max_asp;
                        optpt = candpt;
                    }
                } else if in_cosmaxd >= -1.0 {
                    if min_cosmaxd > max_min_cosmaxd {
                        opt_iter = iter;
                        max_min_cosmaxd = min_cosmaxd;
                        optpt = candpt;
                    }
                }
            } else {
                // There is an invisible face. Do not search further.
                break;
            }
        } // iter

        if clean_list_flag {
            self.tl[CAVEBDRYLIST].clear(); // clean
        }

        if opt_iter == -1 {
            return false; // Do not move.
        }

        // Yes, the quality is improved.
        // Update the mesh vertex.
        *mesh_vert = optpt;

        true
    }

    /// tetgen.cxx:32554 (1.6.1). Inserts a Steiner point near a flat tet so that its edge `sliver_edge` can be
    /// flipped away.
    ///
    /// Not reached in TetGen 1.6.1: `repair_badqual_tets()` passes `bSmooth` (always false) as `repair_tet()`'s
    /// `bSteiners`.
    pub fn add_steinerpt_to_remove_edge(&mut self, sliver_edge: &TriFace, short_edge: Option<&TriFace>, in_asp: Real, in_cosmaxd: Real) -> bool {
        if self.issubseg(*sliver_edge) {
            return false; // do not split a segment.
        }

        // Count the number of tets at edge [a,b].
        let mut subface_count = 0; // count the # of subfaces at this edge.

        let mut spintet = *sliver_edge;
        loop {
            if self.issubface(spintet) {
                subface_count += 1;
            }
            self.fnextself(&mut spintet);
            if spintet.tet == sliver_edge.tet {
                break;
            }
        }

        if subface_count > 0 {
            return false; // do not split a boundary edge.
        }

        // (e1, e2) is an interior edge. We construct one or more Steiner point(s),
        //   Such that this edge can be flipped away.
        let e1 = self.pt(self.org(*sliver_edge));
        let e2 = self.pt(self.dest(*sliver_edge));
        let pc = self.pt(self.apex(*sliver_edge));
        let pd = self.pt(self.oppo(*sliver_edge));

        let mut move_dir = [0.0; 3];
        let mut n1 = [0.0; 3];
        let mut n2 = [0.0; 3];

        self.facenormal(self.dest(*sliver_edge), self.org(*sliver_edge), self.apex(*sliver_edge), &mut n1, 1, None);
        self.facenormal(self.org(*sliver_edge), self.dest(*sliver_edge), self.oppo(*sliver_edge), &mut n2, 1, None);
        let l1 = dot(&n1, &n1).sqrt();
        let l2 = dot(&n2, &n2).sqrt();
        for i in 0..3 {
            n1[i] /= l1;
        }
        for i in 0..3 {
            n2[i] /= l2;
        }
        for i in 0..3 {
            move_dir[i] = 0.5 * (n1[i] + n2[i]);
        }
        let mut l = dot(&move_dir, &move_dir).sqrt();
        for i in 0..3 {
            move_dir[i] /= l;
        }

        // Calculate the circumcenter of this sliver.
        let mut ccent = [0.0; 3];
        let mut radius: Real = 0.0;
        self.circumsphere(&e1, &e2, &pc, Some(&pd), &mut ccent, Some(&mut radius));

        // Project the circumcenter to the "plane" containing this sliver.
        let mut prjpt = [0.0; 3];
        let mut v1 = [0.0; 3];
        for i in 0..3 {
            v1[i] = ccent[i] - move_dir[i];
        }
        let dist2 = dot(&move_dir, &v1);
        for i in 0..3 {
            prjpt[i] = ccent[i] - dist2 * move_dir[i];
        }

        let mut start_pt = [0.0; 3];

        if let Some(short_edge) = short_edge {
            // It is a flat + skinny tet.
            // Construct the off-center based on the short edge.
            let mut mid = [0.0; 3];
            let se1 = self.pt(self.org(*short_edge));
            let se2 = self.pt(self.dest(*short_edge));
            for i in 0..3 {
                mid[i] = 0.5 * (se1[i] + se2[i]);
            }
            // bf->cent[3]; shortest edge length
            l = distance(&se1, &se2);
            let len = distance(&mid, &prjpt);
            let split = l / len;
            for i in 0..3 {
                start_pt[i] = mid[i] + split * (prjpt[i] - mid[i]);
            }
        } else {
            // It is a flat (but not skinny) tet.
            start_pt = prjpt;
        }

        let mut ivf = InsertVertexFlags::default();

        let mut searchtet = *sliver_edge;
        ivf.iloc = OUTSIDE; // locate point.

        ivf.bowywat = 1; // Create the B-W cavity.
        ivf.lawson = 0;
        ivf.rejflag = 0; // Do not check for encroached segments and subfaces.
        ivf.chkencflag = 4; // queue new tetrahedra (no use when cdtflag = 1);
        ivf.sloc = 0;
        ivf.sbowywat = 0; // No use.
        ivf.splitbdflag = 0; // No use (its an interior vertex).
        ivf.validflag = 1;
        ivf.respectbdflag = 1;

        // Mesh refinement options.
        ivf.refineflag = 1;
        ivf.refinetet = *sliver_edge;

        // get the shortest edge length to the new point.
        ivf.smlenflag = 0; // useinsertradius;
        ivf.check_insert_radius = 0;
        ivf.parentpt = NULL; // init.

        ivf.cdtflag = 1; // Do not insert point and return the cavity.

        // (TetGen passes the coordinate array 'start_pt' as the point; here it goes into a temporary point, freed
        //   right after, so that the point pool is as in TetGen.)
        let tmppt = self.makepoint(UNUSEDVERTEX);
        *self.pt_mut(tmppt) = start_pt;
        let inserted = self.insertpoint(tmppt, &mut searchtet, None, None, &mut ivf);
        self.pointdealloc(tmppt);
        if inserted == 0 {
            // (If ivf.iloc == BADELEMENT TetGen computes the barycenter of this sliver into 'start_pt', then returns
            //   false either way.)
            return false;
        }

        let mut smtpt = start_pt;

        if !self.move_vertex_to_improve(&mut smtpt, NULL, None, &move_dir, in_asp, in_cosmaxd) {
            // Point is not inserted.
            for i in 0..self.tl[CAVEOLDTETLIST].len() {
                let cavetet = self.tl[CAVEOLDTETLIST][i];
                self.uninfect(cavetet);
            }
            self.tl[CAVEOLDTETLIST].clear();
            self.tl[CAVEBDRYLIST].clear();
            return false;
        }

        // Insert the Steiner point.
        let steinerpt = self.makepoint(FREEVOLVERTEX);
        *self.pt_mut(steinerpt) = smtpt;

        let mut ivf = InsertVertexFlags::default();

        ivf.iloc = INSTAR; // no point location.

        ivf.bowywat = 0; // Do not create the B-W cavity.
        ivf.lawson = 2; // do flips after the insertion.
        ivf.validflag = 0;
        ivf.cdtflag = 0;
        if self.badtetrahedrons_on {
            ivf.chkencflag = 4; // queue new tetrahedra;
        }

        if self.insertpoint(steinerpt, &mut searchtet, None, None, &mut ivf) != 0 {
            self.st_volref_count += 1;

            if self.flipstack != NULL {
                let mut fc = FlipConstraints { enqflag: 2, ..FlipConstraints::default() };
                if self.badtetrahedrons_on {
                    fc.chkencflag = 4;
                }
                self.lawsonflip3d(&mut fc);
            }

            if self.bl[LATER_UNFLIP_QUEUE].len() as i64 > self.b.unflip_queue_limit as i64 {
                self.bl[LATER_UNFLIP_QUEUE].clear(); // clean it.
            }
        } else {
            // Point is not inserted.
            self.pointdealloc(steinerpt);
            return false;
        }

        // A steiner point is inserted.
        true
    }

    /// tetgen.cxx:32744 (1.6.1). (Not implemented in TetGen: always false; only called from commented-out code.)
    #[allow(dead_code)]
    pub fn smooth_flat_s_tet(&mut self, sliver_edge: &TriFace, _in_asp: Real, _in_cosmaxd: Real) -> bool {
        let pa = self.org(*sliver_edge);
        let pb = self.dest(*sliver_edge);
        if !self.issteinerpoint(pa) && !self.issteinerpoint(pb) {
            return false;
        }
        false // not smoothed.
    }

    /// tetgen.cxx:32766 (1.6.1). Can `check_edge` be contracted? `lambda` says which endpoint stays: 0 (the origin
    /// is fixed), 1 (the destination is fixed) or 0.5 (both are free).
    pub fn is_edge_collapsible(&mut self, check_edge: &TriFace, lambda: &mut Real) -> bool {
        *lambda = 0.; // default
        let pa = self.org(*check_edge);
        let pb = self.dest(*check_edge);

        if !self.issteinerpoint(pa) {
            // pa is a fixed vertex.
            if !self.issteinerpoint(pb) {
                return false;
            } else {
                // pb is a Steiner point.
                if self.pointtype(pb) == FREESEGVERTEX {
                    // (a,b) can be contracted only if pa is an endpoint of this segment.
                    let parsentseg = sdecode(self.point2sh(pb));
                    let segidx = self.getfacetindex(parsentseg) as usize;
                    let e1 = self.segmentendpointslist[segidx * 2];
                    let e2 = self.segmentendpointslist[segidx * 2 + 1];
                    if (e1 != pa) && (e2 != pa) {
                        return false;
                    }
                } else if self.pointtype(pb) == FREEFACETVERTEX {
                    // (a,b) can be contracted only if pa is a vertex of this facet.
                    let parsentsh = sdecode(self.point2sh(pb));
                    if self.facet_ridge_vertex_adjacent(&parsentsh, pa) == 0 {
                        return false;
                    }
                }
                *lambda = 0.0; // pa is fixed.
            }
        } else if !self.issteinerpoint(pb) {
            // pb is a fixed vertex, and pa is a Steiner point.
            if self.pointtype(pa) == FREESEGVERTEX {
                // (a,b) can be contracted only if pa is an endpoint of this segment.
                let parsentseg = sdecode(self.point2sh(pa));
                let segidx = self.getfacetindex(parsentseg) as usize;
                let e1 = self.segmentendpointslist[segidx * 2];
                let e2 = self.segmentendpointslist[segidx * 2 + 1];
                if (e1 != pb) && (e2 != pb) {
                    return false;
                }
            } else if self.pointtype(pa) == FREEFACETVERTEX {
                // (a,b) can be contracted only if pa is b vertex of this facet.
                let parsentsh = sdecode(self.point2sh(pa));
                if self.facet_ridge_vertex_adjacent(&parsentsh, pb) == 0 {
                    return false;
                }
            }
            *lambda = 1.0; // pb is fixed.
        } else {
            // both endpoints are Steiner points.
            let tya = self.pointtype(pa);
            let tyb = self.pointtype(pb);
            if tya == FREESEGVERTEX {
                if tyb == FREESEGVERTEX {
                    // It can be contracted if both vertices are on the same segment.
                    let seg1 = sdecode(self.point2sh(pa));
                    let seg2 = sdecode(self.point2sh(pb));
                    let sidx1 = self.getfacetindex(seg1);
                    let sidx2 = self.getfacetindex(seg2);
                    if sidx1 != sidx2 {
                        return false;
                    }
                    *lambda = 0.5;
                } else if tyb == FREEFACETVERTEX {
                    // This edge can be contracted if they are adjacent.
                    let parsentseg = sdecode(self.point2sh(pa));
                    let parsentsh = sdecode(self.point2sh(pb));
                    if self.segfacetadjacent(&parsentseg, &parsentsh) == 0 {
                        return false;
                    }
                    *lambda = 0.0; // pa is fixed.
                } else if tyb == FREEVOLVERTEX {
                    *lambda = 0.0; // pa is fixed.
                } else {
                    terminatetetgen(2); // not possible
                }
            } else if tya == FREEFACETVERTEX {
                if tyb == FREESEGVERTEX {
                    // This edge can be contracted if they are adjacent.
                    let parsentsh = sdecode(self.point2sh(pa));
                    let parsentseg = sdecode(self.point2sh(pb));
                    if self.segfacetadjacent(&parsentseg, &parsentsh) == 0 {
                        return false;
                    }
                    *lambda = 1.0; // pb is fixed.
                } else if tyb == FREEFACETVERTEX {
                    let parsentsh1 = sdecode(self.point2sh(pa));
                    let parsentsh2 = sdecode(self.point2sh(pb));
                    let sidx1 = self.getfacetindex(parsentsh1);
                    let sidx2 = self.getfacetindex(parsentsh2);
                    if sidx1 != sidx2 {
                        return false;
                    }
                    *lambda = 0.5;
                } else if tyb == FREEVOLVERTEX {
                    *lambda = 0.0; // pa is fixed.
                } else {
                    terminatetetgen(2); // not possible
                }
            } else if tya == FREEVOLVERTEX {
                if tyb == FREESEGVERTEX {
                    *lambda = 1.0; // pb is fixed.
                } else if tyb == FREEFACETVERTEX {
                    *lambda = 1.0; // pb is fixed.
                } else if tyb == FREEVOLVERTEX {
                    *lambda = 0.5;
                } else {
                    terminatetetgen(2); // not possible
                }
            } else {
                terminatetetgen(2); // not possible
            }
        }

        true // This edge can be contracted.
    }

    /// tetgen.cxx:32899 (1.6.1). Contracts the (short) edge `short_edge` if that improves the quality.
    ///
    /// (TetGen samples `pb + (it * interval) * (pa - pb)` with `interval` a length, not a fraction: reproduced.)
    pub fn collapse_edge_to_improve(&mut self, short_edge: &mut TriFace, in_asp: Real, in_cosmaxd: Real) -> bool {
        let mut lambda: Real = 1.0; // default pb is fixed (do not move).

        if (in_asp > 0.) || (in_cosmaxd >= -1.) {
            if !self.is_edge_collapsible(short_edge, &mut lambda) {
                return false;
            }
            if lambda == 0.0 {
                // Swap a and b. So a is not fixed, and b is fixed.
                esymself(short_edge);
            }
        }

        let pa = self.org(*short_edge);
        let pb = self.dest(*short_edge);

        // Count the number of tets at edge [a,b].
        let mut subface_count = 0; // count the # of subfaces at this edge.
        let mut n = 0usize;

        let mut spintet = *short_edge;
        loop {
            if self.issubface(spintet) {
                subface_count += 1;
            }
            n += 1;
            self.fnextself(&mut spintet);
            if spintet.tet == short_edge.tet {
                break;
            }
        }
        if n < 3 {
            // It is only possible when the mesh contains inverted tetrahedra.
            terminatetetgen(2); // Report a bug
        }
        if subface_count > 0 {
            return false; // not implemented.
        }

        // We will remove pa.
        self.getvertexstar(1, pa, CAVEOLDTETLIST, None, None);
        if (lambda > 0.) && (lambda < 1.) {
            // We might choose a point between pa and pb.
            self.getvertexstar(1, pb, CAVETETLIST, None, None);
        }

        // Collect the tets at edge [a,b].
        let mut abtets = vec![TriFace::default(); n];

        spintet = *short_edge;
        for i in 0..n {
            abtets[i] = spintet;
            // Infect this tet to identify it.
            self.infect(abtets[i]);
            self.fnextself(&mut spintet);
        }

        if !self.tl[CAVETETLIST].is_empty() {
            for i in 0..self.tl[CAVETETLIST].len() {
                let cavetet = self.tl[CAVETETLIST][i];
                if self.infected(cavetet) {
                    continue; // skip it.
                }
                // Add it to caveoldtetlist.
                self.tl[CAVEOLDTETLIST].push(cavetet);
            }
            self.tl[CAVETETLIST].clear(); // clean it.
        }

        if (in_asp > 0.) || (in_cosmaxd >= -1.) {
            // to improve quality
            // Find an optimal location in the edge {pa, pb}.
            let mut samples = 7; // 7 samples including endpoints.
            let mut interval: Real = 0.0;

            if lambda == 1.0 {
                samples = 1; // only test pb.
            } else {
                let dist = distance(&self.pt(pa), &self.pt(pb));
                if dist < (3. * self.minedgelength) {
                    // A very short edge. No sample.
                    samples = 1; // only test pb.
                } else {
                    interval = dist / (samples - 1) as Real;
                }
            }

            let mut bf = BadFace::default();
            let mut min_max_asp: Real = 1.0e+30;
            let mut max_min_cosmaxd: Real = -1.0;
            let mut candpt = [0.0; 3];
            let mut optpt = [0.0; 3];
            let mut opt_it = -1;

            let (xa, xb) = (self.pt(pa), self.pt(pb));
            for it in 0..samples {
                for i in 0..3 {
                    candpt[i] = xb[i] + (it as Real * interval) * (xa[i] - xb[i]);
                }
                let mut max_asp: Real = 0.;
                let mut min_cosmaxd: Real = 1.0;
                let n_old = self.tl[CAVEOLDTETLIST].len();
                let mut i = 0;
                while i < n_old {
                    let checktet = self.tl[CAVEOLDTETLIST][i];
                    if self.infected(checktet) {
                        i += 1;
                        continue;
                    }
                    let ori = self.orient3d_c(&self.pt(self.org(checktet)), &self.pt(self.dest(checktet)), &self.pt(self.apex(checktet)), &candpt);
                    if ori >= 0. {
                        break;
                    }
                    if self.get_tetqual_c(&checktet, &candpt, &mut bf) {
                        if in_asp > 0. {
                            if bf.key > in_asp {
                                break; // // quality is worse, not improved.
                            }
                            max_asp = if max_asp > bf.key { max_asp } else { bf.key };
                        } else if in_cosmaxd >= -1.0 {
                            if bf.cent[0] < in_cosmaxd {
                                break; // quality is worse, not improved.
                            }
                            min_cosmaxd = if min_cosmaxd < bf.cent[0] { min_cosmaxd } else { bf.cent[0] };
                        }
                    } else {
                        break;
                    }
                    i += 1;
                } // i

                if i == n_old {
                    // Found an improved position.
                    if in_asp > 0. {
                        if min_max_asp < max_asp {
                            opt_it = it;
                            min_max_asp = max_asp;
                            optpt = candpt;
                        }
                    } else if in_cosmaxd >= -1.0 {
                        if min_cosmaxd > max_min_cosmaxd {
                            opt_it = it;
                            max_min_cosmaxd = min_cosmaxd;
                            optpt = candpt;
                        }
                    }
                }
            } // it

            if opt_it == -1 {
                self.tl[CAVEOLDTETLIST].clear(); // clean
                for i in 0..n {
                    self.uninfect(abtets[i]);
                }
                return false; // Do not collapse.
            }

            // We will update pb to the new position (maybe itself).
            *self.pt_mut(pb) = optpt;
        } // if (in_asp > 0 || in_cosmaxd >= -1.0)

        // Repalce pa by pb for all tets in the star of pa, execpt those tets
        //   containing the edge [a, b].
        for i in 0..self.tl[CAVEOLDTETLIST].len() {
            let cavetet = self.tl[CAVEOLDTETLIST][i];
            if self.infected(cavetet) {
                continue;
            }
            if self.oppo(cavetet) == pa {
                // Replace the vertex pa by pb in bottet.
                self.setoppo(cavetet, pb);
                // The vertx of this tet has being changed. Re-calculate its quality.
                if self.badtetrahedrons_on {
                    self.enqueuetetrahedron(&cavetet);
                }
            }
        }

        // The tets at [a,b] will be removed.
        // Glue the top and bottom tets at their common facet.
        let mut toptet = TriFace::default();
        let mut bottet;

        for i in 0..n {
            toptet = enext(abtets[i]);
            esymself(&mut toptet);
            self.fsymself(&mut toptet);
            bottet = eprev(abtets[i]);
            esymself(&mut bottet);
            self.fsymself(&mut bottet);

            // Connect the top and bottom tets, this removes abtets[i].
            self.bond(toptet, bottet);

            // Update tet-subface connect.
            if self.issubface(toptet) {
                let mut topsh = self.tspivot(toptet);
                sesymself(&mut topsh);
                self.tsbond(bottet, topsh);
            }

            // Update tet-segment connections
            for _j in 0..3 {
                if self.issubseg(toptet) {
                    let topseg = self.tsspivot1(toptet);
                    self.tssbond1(bottet, topseg);
                    self.sstbond1(topseg, toptet); // update it.
                }
                enextself(&mut toptet);
                eprevself(&mut bottet);
            }

            // Update the vertex-to-tetrahedron map.
            let pt = self.dest(toptet);
            self.setpoint2tet(pt, encode2(toptet.tet, 0));

            // Remove the tet [a,b,p_i,p_i+1].
            self.tetrahedrondealloc(abtets[i].tet);
        } // i

        // Update the vertex-to-tetrahedron map.
        self.setpoint2tet(pb, encode2(toptet.tet, 0));

        // The vertex pa does not belong to the mesh.
        // Update the correspinding counters.
        let vt = self.pointtype(pa);
        if vt == FREESEGVERTEX {
            self.st_segref_count -= 1;
        } else if vt == FREEFACETVERTEX {
            self.st_facref_count -= 1;
        } else if vt == FREEVOLVERTEX {
            self.st_volref_count -= 1;
        }
        self.setpointtype(pa, UNUSEDVERTEX);
        self.unuverts += 1;

        self.tl[CAVEOLDTETLIST].clear();

        true // contracted.
    }

    /// tetgen.cxx:33140 (1.6.1). Removes the edge `sliver_edge` of a bad tet by flips (not in the surface).
    pub fn flip_edge_to_improve(&mut self, sliver_edge: &mut TriFace, in_cosmaxd: Real) -> bool {
        if self.issubseg(*sliver_edge) {
            return false;
        }

        self.qual_memo.begin(); // (Not in TetGen: a new search, see `QualMemo`.)
        let mut fc = FlipConstraints::default();

        //fc.noflip_in_surface = 1; // do not flip in surface.
        fc.noflip_in_surface = ((self.b.nobisect > 0) || ((self.b.cdtrefine & 2) == 0)) as i32;
        fc.remove_large_angle = 1;
        fc.unflip = 1;
        fc.collectnewtets = 1;
        fc.checkflipeligibility = 1;
        fc.cosdihed_in = in_cosmaxd; // cosmaxd;
        fc.cosdihed_out = 0.0; // 90 degree.
        fc.max_asp_out = 0.0;

        if self.removeedgebyflips(sliver_edge, &mut fc) == 2 {
            // This sliver is removed by flips.
            if self.badtetrahedrons_on && ((fc.cosdihed_out < self.cosmaxdihed) || (fc.max_asp_out > self.b.opt_max_asp_ratio)) {
                // Queue new bad tets for further improvements.
                for j in 0..self.tl[CAVETETLIST].len() {
                    let parytet = self.tl[CAVETETLIST][j];
                    if !self.isdeadtet(parytet) && !self.ishulltet(parytet) {
                        self.enqueuetetrahedron(&parytet);
                    }
                } // j
            }
            self.tl[CAVETETLIST].clear();
            return true;
        }

        false
    }

    /// tetgen.cxx:33179 (1.6.1). Removes the face `flip_face` of a bad tet by a 2-3 flip if the three new tets are
    /// better, else its edge that blocks the flip by `flip_edge_to_improve()`.
    pub fn flip_face_to_improve(&mut self, flip_face: &TriFace, in_cosmaxd: Real) -> bool {
        if self.issubface(*flip_face) {
            return false;
        }

        let mut fliptets = [TriFace::default(); 3];
        let mut flipedge = TriFace::default();
        let mut reducflag = 0;

        fliptets[0] = *flip_face;
        fliptets[1] = self.fsym(*flip_face);

        let pa = self.org(fliptets[0]);
        let pb = self.dest(fliptets[0]);
        let pc = self.apex(fliptets[0]);
        let pd = self.oppo(fliptets[0]);
        let pe = self.oppo(fliptets[1]);

        let mut ori = self.orient3d(pa, pb, pd, pe);
        if ori > 0. {
            ori = self.orient3d(pb, pc, pd, pe);
            if ori > 0. {
                ori = self.orient3d(pc, pa, pd, pe);
                if ori > 0. {
                    // Found a 2-to-3 flip.
                    reducflag = 1;
                } else {
                    flipedge = eprev(*flip_face); // [c,a]
                }
            } else {
                flipedge = enext(*flip_face); // [b,c]
            }
        } else {
            flipedge = *flip_face; // [a,b]
        }

        if reducflag != 0 {
            let checkface = fliptets[0];
            let f44 = 0;
            if !self.valid_constrained_f23(checkface, pd, pe, f44) {
                return false; //reducflag = 0;
            }
        }

        if reducflag != 0 {
            // A 2-to-3 flip is found.
            // Check if the new tets improve the quality.
            let mut bf = BadFace::default(); // used by get_tetqual(...)
            let cosdihed_in = in_cosmaxd;
            let mut cosmaxd;
            let mut diff;
            if self.get_tetqual4(pe, pd, pb, pc, &mut bf) {
                cosmaxd = bf.cent[0];
                diff = cosmaxd - cosdihed_in;
                if (diff / cosdihed_in).abs() < self.b.epsilon {
                    diff = 0.0; // Rounding.
                }
            } else {
                diff = 0.0; // no improve.
            }
            if diff > 0. {
                if self.get_tetqual4(pe, pd, pc, pa, &mut bf) {
                    cosmaxd = bf.cent[0];
                    diff = cosmaxd - cosdihed_in;
                    if (diff / cosdihed_in).abs() < self.b.epsilon {
                        diff = 0.0; // Rounding.
                    }
                } else {
                    diff = 0.0; // no improve.
                }
            }
            if diff > 0. {
                if self.get_tetqual4(pe, pd, pa, pb, &mut bf) {
                    cosmaxd = bf.cent[0];
                    diff = cosmaxd - cosdihed_in;
                    if (diff / cosdihed_in).abs() < self.b.epsilon {
                        diff = 0.0; // Rounding.
                    }
                } else {
                    diff = 0.0; // no improve.
                }
            }

            if diff > 0. {
                let mut fc = FlipConstraints::default();
                if self.badtetrahedrons_on {
                    fc.chkencflag = 4; // queue new created tets.
                }
                self.flip23(&mut fliptets, 0, &mut fc);
                true
            } else {
                false
            }
        } else {
            self.flip_edge_to_improve(&mut flipedge, in_cosmaxd)
        }
    }

    /// tetgen.cxx:33288 (1.6.1). The shape of a flat tet `bf` whose largest dihedral angle is at `bf.tt`, from the
    /// parameters `tp`, `tq` of the closest points of its two opposite edges: a cap (`pff`), a cap with three nearly
    /// collinear vertices (`psf`), or a wedge with a short edge (`pse`).
    pub fn get_flat_t_tet_shape(&self, bf: &BadFace, tp: Real, tq: Real, pff: &mut TriFace, psf: &mut TriFace, pse: &mut TriFace) {
        let mut flip_face = TriFace::default();
        let mut skinny_face = TriFace::default();
        let mut short_edge = TriFace::default();

        if (tq > 0.) && (tq < 1.0) {
            if tp == 0. {
                skinny_face = eorgoppo(bf.tt);
                esymself(&mut skinny_face);
            } else if tp == 1.0 {
                skinny_face = edestoppo(bf.tt);
                esymself(&mut skinny_face);
            } else if tp < 0.0 {
                // bf->forg is in the triangle.
                flip_face = eorgoppo(bf.tt);
            } else if tp > 1.0 {
                // bf->dest in the triangle.
                flip_face = edestoppo(bf.tt);
            } else {
                // 0 < tp < 1
                // This should be shape = 'S'.
                terminatetetgen(2);
            }
        } else if tq == 0.0 {
            if tp == 0. {
                short_edge = eprev(bf.tt);
            } else if tp == 1.0 {
                short_edge = enext(bf.tt);
            } else if tp < 0. {
                skinny_face = enext(bf.tt);
            } else if tp > 1.0 {
                skinny_face = eprev(bf.tt);
            } else {
                // 0 < tp < 1
                skinny_face = bf.tt;
            }
        } else if tq == 1.0 {
            if tp == 0. {
                short_edge = esym(bf.tt);
                enextself(&mut short_edge);
            } else if tp == 1.0 {
                short_edge = esym(bf.tt);
                eprevself(&mut short_edge);
            } else if tp < 0. {
                skinny_face = esym(bf.tt);
                eprevself(&mut skinny_face);
            } else if tp > 1.0 {
                skinny_face = esym(bf.tt);
                enextself(&mut skinny_face);
            } else {
                // 0 < tp < 1
                skinny_face = esym(bf.tt);
            }
        } else {
            // Unknown cases.
            terminatetetgen(2);
        }

        *pff = flip_face;
        *psf = skinny_face;
        *pse = short_edge;
    }

    /// The shortest edge of the tet `bf.tt` (length `bf.cent[3]`), as `repair_tet()` searches it.
    fn shortest_edge_of(&self, bf: &BadFace) -> TriFace {
        let lmin = bf.cent[3];
        let mut short_edge = TriFace { tet: bf.tt.tet, ver: 0 };
        let mut i = 0;
        while i < 6 {
            short_edge.ver = EDGE2VER[i];
            let dd = distance(&self.pt(self.org(short_edge)), &self.pt(self.dest(short_edge)));
            if ((lmin - dd).abs() / lmin) < 1e-4 {
                break;
            }
            i += 1;
        }
        if i == 6 {
            terminatetetgen(2);
        }
        short_edge
    }

    /// tetgen.cxx:33365 (1.6.1). Repairs a bad-quality tet by flips (`b_flips`), an edge contraction (`b_collapse`),
    /// or a Steiner point (`b_steiners`; `b_smooth` only in TetGen's commented-out code).
    pub fn repair_tet(&mut self, bf: &mut BadFace, b_flips: bool, b_collapse: bool, b_steiners: bool, _b_smooth: bool) -> bool {
        let cosmaxd = bf.cent[0];
        let eta = bf.cent[2];
        let lcount = bf.ss.shver; // the number of large dihedrals.
        let mut ttp: Real = 0.;
        let mut ttq: Real = 0.;

        if lcount > 0 {
            // It is a sliver (flat) (it might contain a short edge -- skinny).
            // Determine the outer shape of this sliver, i.e., a square of a triangle?
            let shape: u8;
            let mut flip_face = TriFace::default();
            let mut skinny_face = TriFace::default();
            let mut short_edge = TriFace::default();

            if lcount == 2 {
                shape = b'S'; // It is a square.
            } else {
                let mut p = [0.0; 3];
                let mut q = [0.0; 3];
                let mut tp: Real = 0.0;
                let mut tq: Real = 0.0;
                self.linelineint(&self.pt(bf.forg), &self.pt(bf.fdest), &self.pt(bf.fapex), &self.pt(bf.foppo), &mut p, &mut q, &mut tp, &mut tq);
                // Save these values (no need to re-calculate them later).
                ttp = tp;
                ttq = tq;

                // Round tp and tq.
                if tp.abs() < 1.0e-2 {
                    tp = 0.0;
                } else if (tp - 1.0).abs() < 1.0e-2 {
                    tp = 1.0;
                }

                if tq.abs() < 1.0e-2 {
                    tq = 0.0;
                } else if (tq - 1.0).abs() < 1.0e-2 {
                    tq = 1.0;
                }

                if (tp > 0.) && (tp < 1.) && (tq > 0.) && (tq < 1.) {
                    // It is a square.
                    shape = b'S';
                } else {
                    // It is a triangle.
                    shape = b'T';
                    self.get_flat_t_tet_shape(bf, tp, tq, &mut flip_face, &mut skinny_face, &mut short_edge);
                }
            }

            if b_flips {
                if shape == b'S' {
                    let mut sliver_edge = bf.tt;
                    if self.flip_edge_to_improve(&mut sliver_edge, cosmaxd) {
                        self.opt_flips_count += 1;
                        return true;
                    }
                    // Due to 'unflip', the flip function may modify the sliver.
                    let mut tt = bf.tt;
                    let found = self.get_tet(bf.forg, bf.fdest, bf.fapex, bf.foppo, &mut tt);
                    bf.tt = tt;
                    if found {
                        // Try to flip the opposite edge of this sliver.
                        sliver_edge = edestoppo(bf.tt); // face [c,d,a]
                        if self.flip_edge_to_improve(&mut sliver_edge, cosmaxd) {
                            self.opt_flips_count += 1;
                            return true;
                        }
                    }
                } else if shape == b'T' {
                    if flip_face.tet != NULL {
                        if self.flip_face_to_improve(&flip_face, cosmaxd) {
                            self.opt_flips_count += 1;
                            return true;
                        }
                    } else if skinny_face.tet != NULL {
                        let mut sliver_edge = enext(skinny_face);
                        if self.flip_edge_to_improve(&mut sliver_edge, cosmaxd) {
                            self.opt_flips_count += 1;
                            return true;
                        }
                    } else if short_edge.tet != NULL {
                        // no flip operation.
                    }
                } else {
                    terminatetetgen(2);
                }
            } // if (bFlips)

            if b_collapse {
                // If this flat tet contains a relatively short edge?
                if eta > self.b.opt_max_edge_ratio {
                    // default is 100
                    if short_edge.tet == NULL {
                        // Get the shortest edge of this tet.
                        short_edge = self.shortest_edge_of(bf);
                    } // if (short_edge.tet == NULL)
                    // Try to collapse this edge to improve min dihedral angle only.
                    if self.collapse_edge_to_improve(&mut short_edge, 0., cosmaxd) {
                        self.opt_collapse_count += 1;
                        return true;
                    }
                } // if (eta > b->opt_max_edge_ratio)
            } // if (bCollapse)

        // (bSmooth: commented out in TetGen 1.6.1.)
        } else {
            // There is no large dihedral angle in this tet.
            // But it has a large aspect ratio.
            if eta > self.b.opt_max_edge_ratio {
                // It is a skinny tet.
                // This tet contains a relatively short edge. Check if it can be collapsed.
                let lmin = bf.cent[3];
                // Get the shortest edge of this tet.
                let mut short_edge = bf.tt;
                let mut i = 0;
                while i < 6 {
                    short_edge.ver = EDGE2VER[i];
                    let dd = distance(&self.pt(self.org(short_edge)), &self.pt(self.dest(short_edge)));
                    if ((lmin - dd).abs() / lmin) < 1e-4 {
                        break;
                    }
                    i += 1;
                }
                if i == 6 {
                    terminatetetgen(2);
                }

                if lmin <= self.minedgelength {
                    // A very short edge. Check if it was correctly created.
                    let e1 = self.org(short_edge);
                    let e2 = self.dest(short_edge);
                    if self.issteinerpoint(e1) {
                        if !self.create_a_shorter_edge(e1, e2) {
                            terminatetetgen(2);
                        }
                    } else if self.issteinerpoint(e2) {
                        if !self.create_a_shorter_edge(e2, e1) {
                            terminatetetgen(2);
                        }
                    }
                }

                // Try to collapse this edge to improve the aspect ratio only.
                if b_collapse {
                    if self.collapse_edge_to_improve(&mut short_edge, bf.key, -1.0) {
                        self.opt_collapse_count += 1;
                        return true;
                    }
                }
            } // if (eta > b->opt_max_edge_ratio)
        }

        if b_steiners {
            // Due to 'unflip', the flip function may modify the sliver.
            let mut tt = bf.tt;
            if !self.get_tet(bf.forg, bf.fdest, bf.fapex, bf.foppo, &mut tt) {
                terminatetetgen(2);
            }
            bf.tt = tt;

            if lcount > 0 {
                // It is a flat (may be skinny) tet.
                let shape: u8;
                let mut flip_face = TriFace::default();
                let mut skinny_face = TriFace::default();
                let mut short_edge = TriFace::default();

                if lcount == 2 {
                    shape = b'S'; // It is a square.
                } else {
                    let mut tp = ttp;
                    let mut tq = ttq;

                    // Round tp and tq.
                    if tp.abs() < 1.0e-1 {
                        tp = 0.0;
                    } else if (tp - 1.0).abs() < 1.0e-1 {
                        tp = 1.0;
                    }

                    if tq.abs() < 1.0e-1 {
                        tq = 0.0;
                    } else if (tq - 1.0).abs() < 1.0e-1 {
                        tq = 1.0;
                    }

                    if (tp > 0.) && (tp < 1.) && (tq > 0.) && (tq < 1.) {
                        // It is a square.
                        shape = b'S';
                    } else {
                        // It is a triangle.
                        shape = b'T';
                        self.get_flat_t_tet_shape(bf, tp, tq, &mut flip_face, &mut skinny_face, &mut short_edge);
                    }
                }

                let mut inserted = false;

                if shape == b'S' {
                    if eta > self.b.opt_max_edge_ratio {
                        // It is a flat + skinny tet.
                        if short_edge.tet == NULL {
                            // Get the shortest edge of this tet.
                            let _ = self.shortest_edge_of(bf);
                        } // if (short_edge.tet == NULL)
                    // split a sliver with a short edge.
                    } else {
                        // It is a flat tet.
                        let mut sliver_edge = bf.tt;
                        inserted = self.add_steinerpt_to_remove_edge(&sliver_edge, None, 0., cosmaxd);
                        if !inserted {
                            sliver_edge = edestoppo(bf.tt);
                            inserted = self.add_steinerpt_to_remove_edge(&sliver_edge, None, 0., cosmaxd);
                        }
                    }
                } else {
                    // (flip_face, skinny_face, short_edge: nothing is done in TetGen 1.6.1.)
                    let _ = (flip_face, skinny_face, short_edge);
                }

                if inserted {
                    // Check if the bad quality tet is removed or not.
                    let mut tt = bf.tt;
                    let found = self.get_tet(bf.forg, bf.fdest, bf.fapex, bf.foppo, &mut tt);
                    bf.tt = tt;
                    if found {
                        // Try to remove it.
                        if self.repair_tet(bf, true, false, false, false) {
                            return true;
                        }
                    } else {
                        // This tet is removed.
                        return true;
                    }
                }
            } // if (lcount > 0)
        } // if (bSteiners)

        false // not repaired
    }

    /// tetgen.cxx:33681 (1.6.1). Repairs the queued bad-quality tets, in priority order; the unrepaired ones are
    /// queued again.
    ///
    /// (TetGen passes `bSmooth` as `repair_tet()`'s `bSteiners` and `bSteiners` as its `bSmooth`: reproduced, so Steiner
    /// points are never added.)
    #[allow(clippy::too_many_arguments)]
    pub fn repair_badqual_tets(&mut self, b_flips: bool, b_collapse: bool, b_steiners: bool, b_smooth: bool, chkvol: bool, que_max_asp: Real, que_cosmaxd: Real) -> i64 {
        if self.b.verbose > 1 {
            eprintln!("  Repairing {} bad quality tets.", self.badqual_tets_pool.items());
        }
        let mut repaired_count: i64 = 0;

        while self.badqual_tets_pool.items() > 0 {
            // Get a badtet of highest priority.
            let btidx = self.top_badtet();
            let mut bt = self.badqual_tets_pool[btidx];

            let mut repair_flag = true;

            let mut tt = bt.tt;
            let found = self.get_tet(bt.forg, bt.fdest, bt.fapex, bt.foppo, &mut tt);
            bt.tt = tt;
            if found {
                if chkvol {
                    // The operations, edge collapse and vertex smoothing, will change
                    //   the position of the vertices. If so, re-calculate its quality.
                    //   Compare the saved volume to detect if this tet is changed or not.
                    let vol6 = self.orient3d(bt.fdest, bt.forg, bt.fapex, bt.foppo);
                    if (vol6 - bt.cent[4]).abs() > 1e-6 {
                        let checktet = bt.tt;
                        let bak_nextitem = bt.nextitem; // bakup this value.
                        self.get_tetqual(Some(&checktet), NULL, &mut bt); // Re-calculate its quality.
                        bt.nextitem = bak_nextitem;
                        bt.tt = checktet;
                        if (bt.key > que_max_asp) || (bt.cent[0] < que_cosmaxd) {
                            // It is still a bad quality tet.
                            bt.forg = self.org(bt.tt);
                            bt.fdest = self.dest(bt.tt);
                            bt.fapex = self.apex(bt.tt);
                            bt.foppo = self.oppo(bt.tt);
                        } else {
                            repair_flag = false; // no need to repair it.
                        }
                    }
                } // if (chkvol)
            } else {
                repair_flag = false; // this tet does not exist anymore.
            } // if (get_tet(...))

            if repair_flag {
                if self.repair_tet(&mut bt, b_flips, b_collapse, b_smooth, b_steiners) {
                    repaired_count += 1; // Repaired.
                } else {
                    // Failed to repair this tet. Save it.
                    self.unsplit_badtets.push(bt);
                }
            }
            // (The queue item is 'bt' itself in TetGen; write it back before the queue changes.)
            self.badqual_tets_pool[btidx] = bt;

            if repair_flag {
                if self.badtetrahedrons.items() > 0 {
                    // Push new bad quality tetrahedron into queue.
                    let mut bf = BadFace::default();
                    self.badtetrahedrons.traversalinit();
                    let mut bface = self.badtetrahedrons.traverse();
                    while bface != NULL {
                        let bt4 = self.badtetrahedrons[bface];
                        if !self.isdeadtet(bt4) {
                            // A queued tet may have been processed.
                            if self.marktest2ed(bt4) {
                                self.unmarktest2(bt4);
                                if !self.ishulltet(bt4) {
                                    self.get_tetqual(Some(&bt4), NULL, &mut bf);
                                    if (bf.key > que_max_asp) || (bf.cent[0] < que_cosmaxd) {
                                        bf.forg = self.org(bf.tt);
                                        bf.fdest = self.dest(bf.tt);
                                        bf.fapex = self.apex(bf.tt);
                                        bf.foppo = self.oppo(bf.tt);
                                        self.enqueue_badtet(&bf);
                                    }
                                } // if (!ishulltet(*bface))
                            }
                        }
                        bface = self.badtetrahedrons.traverse();
                    }
                    self.badtetrahedrons.restart();
                }
            } // if (repair_flag)

            // Return the badtet to the pool.
            self.dequeue_badtet();
        } // while (badqual_tets_pool->items > 0)

        // If there are unrepaired tets, push them into the priority queue again.
        if !self.unsplit_badtets.is_empty() {
            // Re-initialise the priority queue
            for i in 0..64 {
                self.bt_queuefront[i] = NULL;
                self.bt_queuetail[i] = NULL;
            }
            self.bt_firstnonemptyq = -1;
            self.bt_recentq = -1;

            let unsplit = std::mem::take(&mut self.unsplit_badtets);
            for bt in &unsplit {
                self.enqueue_badtet(bt);
            }
            self.unsplit_badtets = unsplit;
            self.unsplit_badtets.clear();
        } // if (unsplit_badtets->objects > 0l)

        repaired_count
    }

    /// tetgen.cxx:33796 (1.6.1). Mesh improvement: repairs the tets with an aspect ratio above `opt_max_asp_ratio` or
    /// a dihedral angle above `optmaxdihedral` by flips (flip levels up to `opt_max_flip_level`), then
    /// `opt_iterations` rounds of flips and edge contractions.
    pub fn improve_mesh(&mut self) {
        if self.b.quiet == 0 {
            eprintln!("Improving mesh...");
        }

        if self.b.verbose != 0 {
            eprintln!("  Target maximum aspect ratio = {}.", fmt_g(self.b.opt_max_asp_ratio, 6));
            eprintln!("  Target maximum dihedral angle = {}.", fmt_g(self.b.optmaxdihedral, 6));
            eprintln!("  Maximum flip level   = {}.", self.b.opt_max_flip_level); // -O#
            eprintln!("  Number of iterations = {}.", self.b.opt_iterations); // -O///#
        }

        self.badqual_tets_pool = ItemPool::default();
        self.badtetrahedrons = ItemPool::default();
        self.badtetrahedrons_on = true;
        self.unsplit_badtets = Vec::new();

        self.cos_large_dihed = (165. / 180. * PI).cos(); // used in get_tetqual

        self.cosmaxdihed = (self.b.optmaxdihedral / 180.0 * PI).cos(); // set by -o/#

        // The smallest dihedral angle to identify slivers.
        let mut sliver_ang_tol = self.b.optmaxdihedral - 5.0;
        if sliver_ang_tol < 172.0 {
            sliver_ang_tol = 172.;
        }
        self.cossmtdihed = (sliver_ang_tol / 180.0 * PI).cos();

        // The smallest dihedral angle to split slivers.
        let mut split_sliver_ang_tol = self.b.optmaxdihedral + 10.0;
        if split_sliver_ang_tol < 179.0 {
            split_sliver_ang_tol = 179.0;
        } else if split_sliver_ang_tol > 180.0 {
            split_sliver_ang_tol = 179.9;
        }
        self.cosslidihed = (split_sliver_ang_tol / 180.0 * PI).cos();

        self.opt_max_sliver_asp_ratio = self.b.opt_max_asp_ratio * 10.; // set by -o//#

        for i in 0..64 {
            self.bt_queuefront[i] = NULL;
        }
        self.bt_firstnonemptyq = -1;
        self.bt_recentq = -1;

        let mut checktet = TriFace::default();
        let mut bf = BadFace::default();

        // Put all bad tetrahedra into array.
        self.tetrahedrons.traversalinit();
        checktet.tet = self.tetrahedrontraverse();
        while checktet.tet != NULL {
            if self.b.convex != 0 {
                // -c (not ported: exterior tets carry the region marker -1).
                terminatetetgen(2);
            }
            if self.get_tetqual(Some(&checktet), NULL, &mut bf) {
                if (bf.key > self.b.opt_max_asp_ratio) || (bf.cent[0] < self.cosmaxdihed) {
                    bf.forg = self.org(bf.tt);
                    bf.fdest = self.dest(bf.tt);
                    bf.fapex = self.apex(bf.tt);
                    bf.foppo = self.oppo(bf.tt);
                    self.enqueue_badtet(&bf);
                }
            } else {
                terminatetetgen(2); // a degenerated tet.
            }
            checktet.tet = self.tetrahedrontraverse();
        }

        // Backup flip edge options.
        let bakautofliplinklevel = self.autofliplinklevel;
        let bakfliplinklevel = self.b.fliplinklevel;
        let bakmaxflipstarsize = self.b.flipstarsize;

        self.b.fliplinklevel = 1; // initial (<= b->opt_max_flip_level, -O#)
        self.b.flipstarsize = 10; // b->optmaxflipstarsize;

        let mut total_repaired_count: i64 = 0;
        let mut repaired_count: i64;

        // Only using flips.
        while self.badqual_tets_pool.items() > 0 {
            // Options: bFlips, bCollapse, bSteiners, bSmooth, chkvol
            repaired_count = self.repair_badqual_tets(true, false, false, false, false, self.b.opt_max_asp_ratio, self.cosmaxdihed);
            total_repaired_count += repaired_count;
            if self.b.fliplinklevel < self.b.opt_max_flip_level {
                // -O#, default b->opt_max_flip_level = 3
                self.b.fliplinklevel += 1;
            } else {
                break; // maximal flip level is reached.
            }
        } // while (badqual_tets_pool->items > 0)

        if self.b.verbose > 1 {
            eprintln!("  Repaired {} tetrahedra by flips.", total_repaired_count);
            eprintln!("  {} badqual tets remained.", self.badqual_tets_pool.items());
        }
        // Use  -O//# to set b->opt_iterations, default is 3.
        let bak_pt_count = self.points.items;
        let mut iter = 0;

        while (self.badqual_tets_pool.items() > 0) && (iter < self.b.opt_iterations) {
            self.b.fliplinklevel += 1;
            if self.b.fliplinklevel > 3 {
                self.b.fliplinklevel = 3;
            }
            let bak_repair_count = total_repaired_count;

            // Options: bFlips, bCollapse, bSteiners, bSmooth, chkvol
            repaired_count = self.repair_badqual_tets(true, true, false, false, true, self.opt_max_sliver_asp_ratio, self.cosslidihed);
            total_repaired_count += repaired_count;

            // Options: bFlips, bCollapse, bSteiners, bSmooth, chkvol
            repaired_count = self.repair_badqual_tets(true, false, true, false, true, self.opt_max_sliver_asp_ratio, self.cosslidihed);
            total_repaired_count += repaired_count;

            if self.b.verbose > 2 {
                eprintln!("    iter = {}: Repaired {} tets.", iter, total_repaired_count - bak_repair_count);
            }

            iter += 1;
        } // while (badqual_tets_pool->items > 0)

        // Do last flips.
        if self.badqual_tets_pool.items() > 0 {
            repaired_count = self.repair_badqual_tets(true, false, false, false, true, self.opt_max_sliver_asp_ratio, self.cosslidihed);
            total_repaired_count += repaired_count;
        }

        if self.b.verbose > 1 {
            eprintln!("  Repaired {} tetrahedra.", total_repaired_count);
            let added_st_count = self.points.items - bak_pt_count;
            if added_st_count > 0 {
                eprintln!("  Added {} Steiner points.", added_st_count);
            }
            if self.badqual_tets_pool.items() > 0 {
                eprintln!("  {} badqual tets remained.", self.badqual_tets_pool.items());
            }
        }

        if !self.bl[LATER_UNFLIP_QUEUE].is_empty() {
            self.bl[LATER_UNFLIP_QUEUE].clear(); // clean it.
        }

        if self.b.verbose != 0 {
            if self.opt_flips_count > 0 {
                eprintln!("  Removed {} edges/faces.", self.opt_flips_count);
            }
            if self.opt_collapse_count > 0 {
                eprintln!("  Collapsed {} edges/faces.", self.opt_collapse_count);
            }
            if self.opt_smooth_count > 0 {
                eprintln!("  Smoothed {} vertices.", self.opt_smooth_count);
            }
            if (self.points.items - bak_pt_count) > 0 {
                eprintln!("  Added {} Steiner points.", self.points.items - bak_pt_count);
            }
        }

        // Restore original flip edge options.
        self.autofliplinklevel = bakautofliplinklevel;
        self.b.fliplinklevel = bakfliplinklevel;
        self.b.flipstarsize = bakmaxflipstarsize;

        self.badtetrahedrons = ItemPool::default();
        self.badtetrahedrons_on = false;
        self.badqual_tets_pool = ItemPool::default();
        self.unsplit_badtets = Vec::new();
    }
}
