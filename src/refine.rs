//! Delaunay refinement (tetgen.cxx, `refine_cxx`): `-q`, `-a`, `-L/#`; and the segment and facet maps.
//!
//! Port of TetGen 1.6.1 by Hang Si (WIAS Berlin). Without `-Y` the refinement also splits segments and subfaces
//! (`split.rs`). AGPL-3.0-or-later.

use crate::mesh::*;

/// The pool argument of `enqueuesubface()`.
pub type BadShPool = usize;
pub const BADSUBFACS: BadShPool = 0;
pub const BADSUBSEGS: BadShPool = 1;

/// The first three entries of a row of a 4x4 matrix (TetGen passes `A[i]` as a `REAL *`).
#[inline]
fn r3(a: &[Real; 4]) -> [Real; 3] {
    [a[0], a[1], a[2]]
}

impl TetgenMesh {
    // -----------------------------------------------------------------------------------------
    // Geometric helpers (geom_cxx)
    // -----------------------------------------------------------------------------------------

    /// tetgen.cxx:6910 (1.6.1). `projpt2edge()`: the projection point from a point to an edge.
    pub fn projpt2edge(&self, p: &[Real; 3], e1: &[Real; 3], e2: &[Real; 3], prj: &mut [Real; 3]) {
        let mut v1 = [0.0; 3];
        let mut v2 = [0.0; 3];
        let len: Real;
        let l_p: Real;

        v1[0] = e2[0] - e1[0];
        v1[1] = e2[1] - e1[1];
        v1[2] = e2[2] - e1[2];
        v2[0] = p[0] - e1[0];
        v2[1] = p[1] - e1[1];
        v2[2] = p[2] - e1[2];

        len = dot(&v1, &v1).sqrt();
        v1[0] /= len;
        v1[1] /= len;
        v1[2] /= len;
        l_p = dot(&v1, &v2);

        prj[0] = e1[0] + l_p * v1[0];
        prj[1] = e1[1] + l_p * v1[1];
        prj[2] = e1[2] + l_p * v1[2];
    }

    /// tetgen.cxx:6939 (1.6.1). `projpt2face()`: the projection point from a point to a face.
    /// The face corners are points (`facenormal()` takes points; every ported caller passes
    /// mesh vertices).
    pub fn projpt2face(&self, p: &[Real; 3], f1: Point, f2: Point, f3: Point, prj: &mut [Real; 3]) {
        let mut fnormal = [0.0; 3];
        let mut v1 = [0.0; 3];
        let len: Real;
        let dist: Real;

        // Get the unit face normal.
        self.facenormal(f1, f2, f3, &mut fnormal, 1, None);
        len = (fnormal[0] * fnormal[0] + fnormal[1] * fnormal[1] + fnormal[2] * fnormal[2]).sqrt();
        fnormal[0] /= len;
        fnormal[1] /= len;
        fnormal[2] /= len;
        // Get the vector v1 = |p - f1|.
        let f1c = self.pt(f1);
        v1[0] = p[0] - f1c[0];
        v1[1] = p[1] - f1c[1];
        v1[2] = p[2] - f1c[2];
        // Get the project distance.
        dist = dot(&fnormal, &v1);

        // Get the project point.
        prj[0] = p[0] - dist * fnormal[0];
        prj[1] = p[1] - dist * fnormal[1];
        prj[2] = p[2] - dist * fnormal[2];
    }

    // -----------------------------------------------------------------------------------------
    // constrained_cxx
    // -----------------------------------------------------------------------------------------

    /// tetgen.cxx:26799 (1.6.1). `makesegmentendpointsmap()`: create a map from a segment to its endpoints, saved in
    /// `segmentendpointslist` (twice the number of segments), and the ridge-vertex-to-segment map
    /// (`idx_segment_ridge_vertex_list`, `segment_ridge_vertex_list`). Each segment (a chain of subsegments between
    /// two ridge vertices) gets a unique index (starting from 0).
    pub fn makesegmentendpointsmap(&mut self) {
        let mut segptlist: Vec<[Point; 2]> = Vec::new();
        let mut segloop = Face::default();
        let mut prevseg: Face;
        let mut nextseg: Face;
        let mut eorg: Point;
        let mut edest: Point;
        let mut segindex: i32 = 0;

        if self.b.verbose > 0 {
            eprintln!("  Creating the segment-endpoints map.");
        }

        // for creating ridge_vertex-to-segment map;
        // The index might start from 0 or 1.
        let n = self.points.items as usize;
        self.idx_segment_ridge_vertex_list = vec![0; n + 2];

        // A segment s may have been split into many subsegments. Operate the one
        //   which contains one of its endpoints. Then mark the rest of subsegments.
        self.subsegs.traversalinit();
        segloop.sh = self.shellfacetraverse(SUBSEGS);
        while segloop.sh != NULL {
            if !self.smarktested(segloop) {
                segloop.shver = 0;
                eorg = self.sorg(segloop);
                edest = self.sdest(segloop);
                if (self.pointtype(eorg) == RIDGEVERTEX) || (self.pointtype(edest) == RIDGEVERTEX) {
                    // Found a new segment.
                    self.setfacetindex(segloop, segindex);
                    self.smarktest(segloop);
                    if self.pointtype(eorg) == RIDGEVERTEX {
                        while self.pointtype(edest) != RIDGEVERTEX {
                            nextseg = senext(segloop);
                            self.spivotself(&mut nextseg);
                            if nextseg.sh == NULL {
                                terminatetetgen(2);
                            }
                            nextseg.shver = 0;
                            if self.sorg(nextseg) != edest {
                                sesymself(&mut nextseg);
                                if self.sorg(nextseg) != edest {
                                    terminatetetgen(2);
                                }
                            }
                            edest = self.sdest(nextseg);
                            self.setfacetindex(nextseg, segindex);
                            self.smarktest(nextseg);
                            segloop = nextseg; // update it.
                        } // while
                    } else {
                        // pointtype(edest) == RIDGEVERTEX,
                        // and eorg is not a ridge vertex.
                        loop {
                            prevseg = senext2(segloop);
                            self.spivotself(&mut prevseg);
                            if prevseg.sh == NULL {
                                terminatetetgen(2);
                            }
                            prevseg.shver = 0;
                            if self.sdest(prevseg) != eorg {
                                sesymself(&mut prevseg);
                                if self.sdest(prevseg) != eorg {
                                    terminatetetgen(2);
                                }
                            }
                            eorg = self.sorg(prevseg);
                            self.setfacetindex(prevseg, segindex);
                            self.smarktest(prevseg);
                            segloop = prevseg;
                            if self.pointtype(eorg) == RIDGEVERTEX {
                                break;
                            }
                        }
                    }
                    // Save a segment.
                    segptlist.push([eorg, edest]);
                    segindex += 1;
                    // for creating adj_ridge_vertex_list;
                    let (me, md) = (self.pointmark(eorg) as usize, self.pointmark(edest) as usize);
                    self.idx_segment_ridge_vertex_list[me] += 1;
                    self.idx_segment_ridge_vertex_list[md] += 1;
                } // Found a new segment.
            } // if (!smarktested(segloop))
            segloop.sh = self.shellfacetraverse(SUBSEGS);
        }

        if self.b.verbose != 0 {
            eprintln!("  Found {} segments.", segptlist.len());
        }

        // Unmark all segments.
        self.subsegs.traversalinit();
        segloop.sh = self.shellfacetraverse(SUBSEGS);
        while segloop.sh != NULL {
            self.sunmarktest(segloop);
            segloop.sh = self.shellfacetraverse(SUBSEGS);
        }

        self.segmentendpointslist_length = segptlist.len() as i32;
        self.segmentendpointslist = vec![NULL; segptlist.len() * 2];

        self.totalworkmemory += ((segptlist.len() * 2) * std::mem::size_of::<usize>()) as u64;

        let mut idx = 0usize;
        for parypt in &segptlist {
            self.segmentendpointslist[idx] = parypt[0];
            idx += 1;
            self.segmentendpointslist[idx] = parypt[1];
            idx += 1;
        }

        // Create the adj_ridge_vertex_list.
        let list = &mut self.idx_segment_ridge_vertex_list;
        let mut j = list[0];
        let mut k: i32;
        list[0] = 0;
        let mut i = 0usize;
        while i < n + 1 {
            k = list[i + 1];
            list[i + 1] = list[i] + j;
            j = k;
            i += 1;
        }

        //assert(i == points->items+1);
        let total_count = (list[i] + 1) as usize;
        self.segment_ridge_vertex_list = vec![NULL; total_count];
        for i in 0..segptlist.len() {
            eorg = self.segmentendpointslist[i * 2];
            edest = self.segmentendpointslist[i * 2 + 1];
            let j = self.pointmark(eorg) as usize;
            let k = self.pointmark(edest) as usize;
            self.segment_ridge_vertex_list[self.idx_segment_ridge_vertex_list[j] as usize] = edest; //eorg;
            self.segment_ridge_vertex_list[self.idx_segment_ridge_vertex_list[k] as usize] = eorg; //edest;
            self.idx_segment_ridge_vertex_list[j] += 1;
            self.idx_segment_ridge_vertex_list[k] += 1;
        }

        // Counters in idx_adj_ridge_vertex_list[] are shifted by 1.
        let mut i = n as i64;
        while i >= 0 {
            self.idx_segment_ridge_vertex_list[(i + 1) as usize] = self.idx_segment_ridge_vertex_list[i as usize];
            i -= 1;
        }
        self.idx_segment_ridge_vertex_list[0] = 0;
    }

    // -----------------------------------------------------------------------------------------
    // reconstruct_cxx
    // -----------------------------------------------------------------------------------------

    /// tetgen.cxx:25795 (1.6.1)
    pub fn getpointmeshsize(&mut self, searchpt: Point, searchtet: &mut TriFace, iloc: i32) -> Real {
        let pa: Point;
        let pb: Point;
        let pc: Point;
        let volume: Real;
        let mut vol = [0.0; 4];
        let mut wei = [0.0; 4];
        let mut size: Real;

        size = 0.0;
        let sp = self.pt(searchpt);

        if iloc == INTETRAHEDRON {
            let pts = self.t(searchtet.tet).v;
            // Only do interpolation if all vertices have non-zero sizes.
            if (self.p(pts[0]).mtr > 0.0) && (self.p(pts[1]).mtr > 0.0) && (self.p(pts[2]).mtr > 0.0) && (self.p(pts[3]).mtr > 0.0) {
                let c = [self.pt(pts[0]), self.pt(pts[1]), self.pt(pts[2]), self.pt(pts[3])];
                // P1 interpolation.
                volume = self.orient3dfast(&c[0], &c[1], &c[2], &c[3]);
                vol[0] = self.orient3dfast(&sp, &c[1], &c[2], &c[3]);
                vol[1] = self.orient3dfast(&c[0], &sp, &c[2], &c[3]);
                vol[2] = self.orient3dfast(&c[0], &c[1], &sp, &c[3]);
                vol[3] = self.orient3dfast(&c[0], &c[1], &c[2], &sp);
                for i in 0..4 {
                    wei[i] = (vol[i] / volume).abs();
                    size += wei[i] * self.p(pts[i]).mtr;
                }
            }
        } else if iloc == ONFACE {
            pa = self.org(*searchtet);
            pb = self.dest(*searchtet);
            pc = self.apex(*searchtet);
            if (self.p(pa).mtr > 0.0) && (self.p(pb).mtr > 0.0) && (self.p(pc).mtr > 0.0) {
                let (ca, cb, cc) = (self.pt(pa), self.pt(pb), self.pt(pc));
                volume = self.triarea(&ca, &cb, &cc);
                vol[0] = self.triarea(&sp, &cb, &cc);
                vol[1] = self.triarea(&ca, &sp, &cc);
                vol[2] = self.triarea(&ca, &cb, &sp);
                size = (vol[0] / volume) * self.p(pa).mtr + (vol[1] / volume) * self.p(pb).mtr + (vol[2] / volume) * self.p(pc).mtr;
            }
        } else if iloc == ONEDGE {
            pa = self.org(*searchtet);
            pb = self.dest(*searchtet);
            if (self.p(pa).mtr > 0.0) && (self.p(pb).mtr > 0.0) {
                let (ca, cb) = (self.pt(pa), self.pt(pb));
                volume = distance(&ca, &cb);
                vol[0] = distance(&sp, &cb);
                vol[1] = distance(&ca, &sp);
                size = (vol[0] / volume) * self.p(pa).mtr + (vol[1] / volume) * self.p(pb).mtr;
            }
        } else if iloc == ONVERTEX {
            pa = self.org(*searchtet);
            if self.p(pa).mtr > 0.0 {
                size = self.p(pa).mtr;
            }
        }

        size
    }

    // -----------------------------------------------------------------------------------------
    // 1.6.1: segment/facet maps and adjacency tests (refine_cxx)
    // -----------------------------------------------------------------------------------------

    /// tetgen.cxx:27191 (1.6.1). `makefacetverticesmap()`: create a map from facet to its (ridge) vertices
    /// (`idx2facetlist`, `facetverticeslist`) and the ridge-vertex-to-facet map (`idx_ridge_vertex_facet_list`,
    /// `ridge_vertex_facet_list`). All facets are indexed (starting from 0).
    pub fn makefacetverticesmap(&mut self) {
        let mut facetvertexlist: Vec<Vec<Point>> = Vec::new();
        let mut subloop = Face::default();
        let mut neighsh: Face;
        let mut pa: Point;
        let mut vt: VertType;
        let mut facetindex: i32;
        let mut totalvertices: i32;
        let mut max_facet_size: usize = 0;
        let mut max_facet_idx: i32 = 0;

        if self.b.verbose != 0 {
            eprintln!("  Creating the facet vertices map.");
        }

        facetindex = 0;
        totalvertices = 0;

        // The index might start from 0 or 1.
        let n = self.points.items as usize;
        self.idx_ridge_vertex_facet_list = vec![0; n + 2];

        self.subfaces.traversalinit();
        subloop.sh = self.shellfacetraverse(SUBFACES);
        while subloop.sh != NULL {
            if !self.sinfected(subloop) {
                // A new facet. Create its vertices list.
                let mut vertlist: Vec<Point> = Vec::new();
                let ppt = self.s(subloop.sh).v;
                for k in 0..3 {
                    vt = self.pointtype(ppt[k]);
                    if vt == RIDGEVERTEX {
                        self.pinfect(ppt[k]);
                        vertlist.push(ppt[k]);
                        // for creating ridge_vertex-to-facet map.
                        let m = self.pointmark(ppt[k]) as usize;
                        self.idx_ridge_vertex_facet_list[m] += 1;
                    }
                }
                self.sinfect(subloop);
                self.fl[CAVESHLIST].push(subloop);
                let mut i = 0usize;
                while i < self.fl[CAVESHLIST].len() {
                    let mut parysh = self.fl[CAVESHLIST][i];
                    self.setfacetindex(parysh, facetindex);
                    for _j in 0..3 {
                        if !self.isshsubseg(parysh) {
                            neighsh = self.spivot(parysh);
                            if !self.sinfected(neighsh) {
                                pa = self.sapex(neighsh);
                                if !self.pinfected(pa) {
                                    vt = self.pointtype(pa);
                                    if vt == RIDGEVERTEX {
                                        self.pinfect(pa);
                                        vertlist.push(pa);
                                        // for creating ridge_vertex-to-facet map.
                                        let m = self.pointmark(pa) as usize;
                                        self.idx_ridge_vertex_facet_list[m] += 1;
                                    }
                                }
                                self.sinfect(neighsh);
                                self.fl[CAVESHLIST].push(neighsh);
                            }
                        }
                        senextself(&mut parysh);
                    }
                    self.fl[CAVESHLIST][i] = parysh;
                    i += 1;
                } // i
                totalvertices += vertlist.len() as i32;
                if max_facet_size < vertlist.len() {
                    max_facet_size = vertlist.len();
                    max_facet_idx = facetindex;
                }
                // Uninfect facet vertices.
                for &p in &vertlist {
                    self.puninfect(p);
                }
                self.fl[CAVESHLIST].clear();
                // Save this vertex list.
                facetvertexlist.push(vertlist);
                facetindex += 1;
            }
            subloop.sh = self.shellfacetraverse(SUBFACES);
        }

        // All subfaces are infected. Uninfect them.
        self.subfaces.traversalinit();
        subloop.sh = self.shellfacetraverse(SUBFACES);
        while subloop.sh != NULL {
            self.suninfect(subloop);
            subloop.sh = self.shellfacetraverse(SUBFACES);
        }

        if self.b.verbose != 0 {
            eprintln!("  Found {} facets. Max facet idx({}), size({})", facetvertexlist.len(), max_facet_idx, max_facet_size);
        }

        self.number_of_facets = facetindex;
        self.idx2facetlist = vec![0; (facetindex + 1) as usize];
        self.facetverticeslist = vec![NULL; totalvertices as usize];

        // create ridge_vertex-to-facet map.
        let list = &mut self.idx_ridge_vertex_facet_list;
        let mut j = list[0]; //k;
        let mut k: i32;
        list[0] = 0;
        let mut i = 0usize;
        while i < n + 1 {
            k = list[i + 1];
            list[i + 1] = list[i] + j;
            j = k;
            i += 1;
        }

        let total_count = (list[i] + 1) as usize;
        self.ridge_vertex_facet_list = vec![0; total_count];

        // Bookkeeping
        self.totalworkmemory += ((facetindex + 1) as usize * std::mem::size_of::<i32>() + totalvertices as usize * std::mem::size_of::<usize>()) as u64;

        self.idx2facetlist[0] = 0;
        let mut k = 0usize;
        for i in 0..facetindex as usize {
            let vertlist = &facetvertexlist[i];
            self.idx2facetlist[i + 1] = self.idx2facetlist[i] + vertlist.len() as i32;
            for &p in vertlist {
                self.facetverticeslist[k] = p;
                k += 1;
                // create ridge_vertex-to-facet map.
                let ridge_idx = self.pointmark(p) as usize; // index of this ridge vertex
                // 'i' is the current facet index.
                let at = self.idx_ridge_vertex_facet_list[ridge_idx] as usize;
                self.ridge_vertex_facet_list[at] = i as i32;
                // for the next facet index of this ridge vertex.
                self.idx_ridge_vertex_facet_list[ridge_idx] += 1;
            }
        }

        // Counters in idx_ridge_vertex_facet_list[] are shifted by 1.
        let mut i = n as i64;
        while i >= 0 {
            self.idx_ridge_vertex_facet_list[(i + 1) as usize] = self.idx_ridge_vertex_facet_list[i as usize];
            i -= 1;
        }
        self.idx_ridge_vertex_facet_list[0] = 0;
    }

    /// tetgen.cxx:27356 (1.6.1). `create_segment_facet_map()`: the map from segments to their adjacent facets
    /// (`idx_segment_facet_list`, `segment_facet_list`).
    pub fn create_segment_facet_map(&mut self) {
        if self.b.verbose > 0 {
            eprintln!("  Creating the segment-to-facets map.");
        }

        let mut startsh: Face;
        let mut spinsh: Face;
        let mut segloop = Face::default();
        let mut segindex: usize;
        let mut totalcount: i32 = 0;
        let len = self.segmentendpointslist_length as usize;

        // both segment-index and facet-index start from zero.
        self.idx_segment_facet_list = vec![0; len + 1];

        self.subsegs.traversalinit();
        segloop.sh = self.shellfacetraverse(SUBSEGS);
        while segloop.sh != NULL {
            segindex = self.getfacetindex(segloop) as usize;
            if self.idx_segment_facet_list[segindex] == 0 {
                // Count the number of facets at this segment.
                startsh = self.spivot(segloop);
                spinsh = startsh;
                while spinsh.sh != NULL {
                    self.idx_segment_facet_list[segindex] += 1;
                    self.spivotself(&mut spinsh);
                    if spinsh.sh == startsh.sh {
                        break;
                    }
                }
                totalcount += self.idx_segment_facet_list[segindex];
            }
            segloop.sh = self.shellfacetraverse(SUBSEGS);
        }

        // A working list.
        let mut bflags = vec![false; len + 1];

        // Have got the totalcount, fill the starting indices into the list.
        let mut j = self.idx_segment_facet_list[0];
        let mut k: i32;
        self.idx_segment_facet_list[0] = 0;
        for i in 0..len {
            k = self.idx_segment_facet_list[i + 1];
            self.idx_segment_facet_list[i + 1] = self.idx_segment_facet_list[i] + j;
            j = k;
            bflags[i] = false;
        }

        self.segment_facet_list = vec![0; (totalcount + 1) as usize];
        self.subsegs.traversalinit();
        segloop.sh = self.shellfacetraverse(SUBSEGS);
        while segloop.sh != NULL {
            segindex = self.getfacetindex(segloop) as usize;
            if !bflags[segindex] {
                startsh = self.spivot(segloop);
                spinsh = startsh;
                while spinsh.sh != NULL {
                    let facetidx = self.getfacetindex(spinsh);
                    let at = self.idx_segment_facet_list[segindex] as usize;
                    self.segment_facet_list[at] = facetidx;
                    self.idx_segment_facet_list[segindex] += 1; // for the next one
                    self.spivotself(&mut spinsh);
                    if spinsh.sh == startsh.sh {
                        break;
                    }
                }
                bflags[segindex] = true;
            }
            segloop.sh = self.shellfacetraverse(SUBSEGS);
        }

        // Counters in idx_segment_facet_list[] are shifted by 1.
        let mut i = len as i64 - 1;
        while i >= 0 {
            self.idx_segment_facet_list[(i + 1) as usize] = self.idx_segment_facet_list[i as usize];
            i -= 1;
        }
        self.idx_segment_facet_list[0] = 0;
    }

    /// tetgen.cxx:27447 (1.6.1). Are two ridge vertices connected by an input segment?
    pub fn ridge_vertices_adjacent(&self, e1: Point, e2: Point) -> i32 {
        let idx = self.pointmark(e1) as usize;
        let acount = self.idx_segment_ridge_vertex_list[idx + 1] - self.idx_segment_ridge_vertex_list[idx];
        for i in 0..acount {
            if self.segment_ridge_vertex_list[(self.idx_segment_ridge_vertex_list[idx] + i) as usize] == e2 {
                return 1; // adjacent.
            }
        }
        0 // not adjacent.
    }

    /// tetgen.cxx:27466 (1.6.1). Is a facet adjacent to a ridge vertex (by an input segment)? Needs the
    /// ridge-vertex-to-facet map (`makefacetverticesmap()`); TetGen reads a NULL map (and crashes) without it, the
    /// port stops with `terminatetetgen(2)`.
    pub fn facet_ridge_vertex_adjacent(&self, chkfac: &Face, chkpt: Point) -> i32 {
        if self.idx_ridge_vertex_facet_list.is_empty() {
            terminatetetgen(2); // TetGen: NULL pointer read.
        }
        let ridge_idx = self.pointmark(chkpt) as usize;
        let facet_idx = self.getfacetindex(*chkfac);
        for i in self.idx_ridge_vertex_facet_list[ridge_idx]..self.idx_ridge_vertex_facet_list[ridge_idx + 1] {
            if self.ridge_vertex_facet_list[i as usize] == facet_idx {
                return 1; // They are adjacent.
            }
        }
        0
    }

    /// tetgen.cxx:27486 (1.6.1). Are two segments adjacent (1), the same (2), or not (0)?
    pub fn segsegadjacent(&self, seg1: &Face, seg2: &Face) -> i32 {
        let segidx1 = self.getfacetindex(*seg1);
        let segidx2 = self.getfacetindex(*seg2);

        if segidx1 == segidx2 {
            return 2; // Adjacent. They are the same segment.
        }

        let pa1 = self.segmentendpointslist[(segidx1 * 2) as usize];
        let pb1 = self.segmentendpointslist[(segidx1 * 2 + 1) as usize];
        let pa2 = self.segmentendpointslist[(segidx2 * 2) as usize];
        let pb2 = self.segmentendpointslist[(segidx2 * 2 + 1) as usize];

        if (pa1 == pa2) || (pa1 == pb2) || (pb1 == pa2) || (pb1 == pb2) {
            return 1; // Adjacent.
        }
        0 // not adjacent
    }

    /// tetgen.cxx:27513 (1.6.1). Are a segment and a facet adjacent? Needs the segment-to-facet map
    /// (`create_segment_facet_map()`); without it TetGen reads a NULL map, the port stops with `terminatetetgen(2)`.
    pub fn segfacetadjacent(&self, subseg: &Face, subsh: &Face) -> i32 {
        if self.idx_segment_facet_list.is_empty() {
            terminatetetgen(2); // TetGen: NULL pointer read.
        }
        let seg_idx = self.getfacetindex(*subseg) as usize;
        let facet_idx = self.getfacetindex(*subsh);
        for i in self.idx_segment_facet_list[seg_idx]..self.idx_segment_facet_list[seg_idx + 1] {
            if self.segment_facet_list[i as usize] == facet_idx {
                return 1; // They are adjacent.
            }
        }
        0
    }

    /// tetgen.cxx:27532 (1.6.1). Are two facets adjacent (1), the same (2), or not (0)?
    pub fn facetfacetadjacent(&mut self, subsh1: &Face, subsh2: &Face) -> i32 {
        let mut count = 0;

        let fidx1 = self.getfacetindex(*subsh1);
        let fidx2 = self.getfacetindex(*subsh2);

        if fidx1 == fidx2 {
            return 2; // Adjacent. They are the same facet.
        }
        let (fidx1, fidx2) = (fidx1 as usize, fidx2 as usize);

        for i in self.idx2facetlist[fidx1]..self.idx2facetlist[fidx1 + 1] {
            self.pinfect(self.facetverticeslist[i as usize]);
        }

        for i in self.idx2facetlist[fidx2]..self.idx2facetlist[fidx2 + 1] {
            if self.pinfected(self.facetverticeslist[i as usize]) {
                count += 1;
            }
        }

        // Uninfect the vertices.
        for i in self.idx2facetlist[fidx1]..self.idx2facetlist[fidx1 + 1] {
            self.puninfect(self.facetverticeslist[i as usize]);
        }

        if count > 0 { 1 } else { 0 }
    }

    /// tetgen.cxx:27606 (1.6.1). May a Steiner point `steinerpt` create an edge shorter than `minedgelength` to
    /// `nearpt`? Yes if they lie on different (non-adjacent) segments or facets.
    pub fn create_a_shorter_edge(&mut self, steinerpt: Point, nearpt: Point) -> bool {
        let mut createflag = false; // default, do not create a shorter edge.

        let nearpt_type = self.pointtype(nearpt);
        let steiner_type = self.pointtype(steinerpt);

        if nearpt_type == RIDGEVERTEX {
            if steiner_type == FREESEGVERTEX {
                // Create a shorter edge if the Steiner point does not on an adjacent
                //   segment of this ridge vertex.
                let parentseg = sdecode(self.point2sh(steinerpt));
                let segidx = self.getfacetindex(parentseg) as usize;
                let pa = self.segmentendpointslist[segidx * 2];
                let pb = self.segmentendpointslist[segidx * 2 + 1];
                if (pa != nearpt) && (pb != nearpt) {
                    createflag = true; // create a shorter edge.
                }
            } else if steiner_type == FREEFACETVERTEX {
                // Create a shorter edge if the Steiner point does not on an adjacent
                //   facet of this ridge vertex.
                let parentsh = sdecode(self.point2sh(steinerpt));
                if self.facet_ridge_vertex_adjacent(&parentsh, nearpt) == 0 {
                    createflag = true; // create a shorter edge.
                }
            }
        } else if nearpt_type == FREESEGVERTEX {
            if steiner_type == FREESEGVERTEX {
                // Check if they are on the same segment.
                let seg1 = sdecode(self.point2sh(steinerpt));
                let seg2 = sdecode(self.point2sh(nearpt));
                let sidx1 = self.getfacetindex(seg1);
                let sidx2 = self.getfacetindex(seg2);
                if sidx1 != sidx2 {
                    createflag = true; // create a shorter edge.
                }
            } else if steiner_type == FREEFACETVERTEX {
                let paresntsh = sdecode(self.point2sh(steinerpt));
                let parentseg = sdecode(self.point2sh(nearpt));
                if self.segfacetadjacent(&parentseg, &paresntsh) == 0 {
                    createflag = true; // create a shorter edge.
                }
            }
        } else if nearpt_type == FREEFACETVERTEX {
            if steiner_type == FREESEGVERTEX {
                //assert(0); // to debug...
                let paresntsh = sdecode(self.point2sh(nearpt));
                let parentseg = sdecode(self.point2sh(steinerpt));
                if self.segfacetadjacent(&parentseg, &paresntsh) == 0 {
                    createflag = true; // create a shorter edge.
                }
            } else if steiner_type == FREEFACETVERTEX {
                // Create a short edge if they are on two different facets.
                let paresntsh1 = sdecode(self.point2sh(nearpt));
                let paresntsh2 = sdecode(self.point2sh(steinerpt));
                let sidx1 = self.getfacetindex(paresntsh1);
                let sidx2 = self.getfacetindex(paresntsh2);
                if sidx1 != sidx2 {
                    createflag = true; // create a shorter edge.
                }
            }
        }

        createflag
    }

    /// tetgen.cxx:27684 (1.6.1)
    pub fn enqueuesubface(&mut self, pool: BadShPool, chkface: &Face) {
        if !self.smarktest2ed(*chkface) {
            self.smarktest2(*chkface); // Only queue it once.
            let p = if pool == BADSUBFACS { &mut self.badsubfacs } else { &mut self.badsubsegs };
            let q = p.alloc();
            p[q] = *chkface;
        }
    }

    /// tetgen.cxx:27699 (1.6.1)
    pub fn enqueuetetrahedron(&mut self, chktet: &TriFace) {
        if !self.marktest2ed(*chktet) {
            self.marktest2(*chktet); // Only queue it once.
            let q = self.badtetrahedrons.alloc();
            self.badtetrahedrons[q] = *chktet;
        }
    }

    // -----------------------------------------------------------------------------------------
    // refine_cxx (1.6.1): Delaunay refinement
    // -----------------------------------------------------------------------------------------

    /// tetgen.cxx:26450 (1.6.1). `compute_field_point()`: for a tet whose radius-edge ratio exceeds `-q#`, the point
    /// on the bisector of its shortest edge at which a tet on that edge would have radius-edge ratio `-q#` (an
    /// "off-centre", on the side of the circumcentre), in `param[0..3]`; `param[3]` is `Lmin * minratio` (the
    /// growth length), `param[4]` the ratio, `param[5]` the edge ratio. `chktet` becomes its shortest edge.
    pub fn compute_field_point(&mut self, chktet: &mut TriFace, param: &mut [Real; 6]) -> bool {
        let mut vda = [0.0; 3];
        let mut vdb = [0.0; 3];
        let mut vdc = [0.0; 3];
        let mut vab = [0.0; 3];
        let mut vbc = [0.0; 3];
        let mut vca = [0.0; 3];
        let mut elen = [0.0; 6];
        let rd: Real;
        let mut lmax: Real;
        let mut lmin: Real;
        let mut a = [[0.0; 4]; 4];
        let mut rhs = [0.0; 4];
        let mut d: Real = 0.0;
        let mut indx = [0i32; 4];

        if self.b.convex != 0 {
            // -c
            // Not ported: -c (skip a tet in the exterior, `elemattribute()`).
            terminatetetgen(2);
        }

        for i in 0..6 {
            param[i] = 0.;
        }

        let pd = self.t(chktet.tet).v[3];
        if pd == DUMMYPOINT {
            return false; // Do not split a hull tet.
        }

        let pa = self.t(chktet.tet).v[0];
        let pb = self.t(chktet.tet).v[1];
        let pc = self.t(chktet.tet).v[2];

        if self.b.verbose > 4 {
            eprintln!("      Check tet ({}, {}, {}, {})", self.pointmark(pa), self.pointmark(pb), self.pointmark(pc), self.pointmark(pd));
        }
        let (ca, cb, cc, cd) = (self.pt(pa), self.pt(pb), self.pt(pc), self.pt(pd));
        // Get the edge vectors vda: d->a, vdb: d->b, vdc: d->c.
        // Set the matrix A = [vda, vdb, vdc]^T.
        for i in 0..3 {
            vda[i] = ca[i] - cd[i];
            a[0][i] = vda[i];
        }
        for i in 0..3 {
            vdb[i] = cb[i] - cd[i];
            a[1][i] = vdb[i];
        }
        for i in 0..3 {
            vdc[i] = cc[i] - cd[i];
            a[2][i] = vdc[i];
        }

        // Get the other edge vectors.
        for i in 0..3 {
            vab[i] = cb[i] - ca[i];
        }
        for i in 0..3 {
            vbc[i] = cc[i] - cb[i];
        }
        for i in 0..3 {
            vca[i] = ca[i] - cc[i];
        }

        if !self.lu_decmp(&mut a, 3, &mut indx, &mut d, 0) {
            // Is it a degenerated tet (vol = 0).
            let d = self.pred.orient3dexact(&ca, &cb, &cc, &cd); // =6*vol
            if d >= 0.0 {
                // A degenerated tetrahedron.
                terminatetetgen(2);
            }
            // We temporarily leave this tet. It should be fixed by mesh improvement.
            return false;
        }

        // Calculate the circumcenter and radius of this tet.
        rhs[0] = 0.5 * dot(&vda, &vda);
        rhs[1] = 0.5 * dot(&vdb, &vdb);
        rhs[2] = 0.5 * dot(&vdc, &vdc);
        self.lu_solve(&a, 3, &indx, &mut rhs, 0);

        for i in 0..3 {
            param[i] = cd[i] + rhs[i];
        }

        rd = dot(&r3(&rhs), &r3(&rhs)).sqrt();

        // Check the radius-edge ratio. Set by -q#.
        // if ((b->minratio > 0) || (b->gr_ratio > 0.) || asp) {
        elen[0] = dot(&vdc, &vdc);
        elen[1] = dot(&vda, &vda);
        elen[2] = dot(&vab, &vab);
        elen[3] = dot(&vbc, &vbc);
        elen[4] = dot(&vdb, &vdb);
        elen[5] = dot(&vca, &vca);

        lmax = elen[0];
        lmin = elen[0];
        let mut eidx = 0;
        for i in 1..6 {
            lmax = if lmax < elen[i] { elen[i] } else { lmax };
            if lmin > elen[i] {
                lmin = elen[i];
                eidx = i;
            }
        }
        // Let chktet be the shortest edge in this tet.
        chktet.ver = EDGE2VER[eidx];

        lmin = lmin.sqrt();
        d = rd / lmin;

        if self.b.verbose > 4 {
            eprintln!("      Shortest edge [{},{}], length={}", self.pointmark(self.org(*chktet)), self.pointmark(self.dest(*chktet)), fmt_g(lmin, 6));
            eprintln!("      Radius-edge ratio: {}, edge ratio={}", fmt_g(d, 6), fmt_g(lmax.sqrt() / lmin, 6));
        }

        //if (b->gr_ratio > 0) {
        if d > self.b.minratio {
            //if (D > b->gr_ratio) {
            // Shift the cct to offcenter.
            let p1 = self.pt(self.org(*chktet));
            let p2 = self.pt(self.dest(*chktet));
            let mut mid = [0.0; 3];
            let mut dvec = [0.0; 3];
            for j in 0..3 {
                mid[j] = 0.5 * (p1[j] + p2[j]);
            }
            for j in 0..3 {
                dvec[j] = param[j] - mid[j];
            }
            let dlen = dot(&dvec, &dvec).sqrt();
            for j in 0..3 {
                dvec[j] /= dlen;
            }
            let lmin_gr = lmin * self.b.minratio; //b->gr_ratio;
            let dshift = (lmin_gr * lmin_gr - 0.25 * lmin * lmin).sqrt();
            let mut offct = [0.0; 3];
            for j in 0..3 {
                offct[j] = mid[j] + dshift * dvec[j];
            }
            param[0] = offct[0];
            param[1] = offct[1];
            param[2] = offct[2];
            // A bad radius-edge ratio.
            param[3] = lmin_gr; //Lmin * b->gr_ratio;
            param[4] = d;
            param[5] = lmax.sqrt() / lmin; // edge ratio.
            return true;
        }

        false
    }

    /// tetgen.cxx:26598 (1.6.1). `insert_field_points()` (`-L/#` with `-q`): before the refinement, inserts in rounds
    /// the off-centres (`compute_field_point()`) of all tets with a radius-edge ratio above `-q#`, in an order
    /// shuffled by C `rand()` (after `srand(the number of points)`); a point is rejected if it would make an edge
    /// shorter than 0.9 times its growth length, lies on the boundary, or encroaches upon it. Stops when a round
    /// inserts fewer than 0.7 % of its points, or after 20 rounds. (The value of `-L/#` itself is not used.)
    pub fn insert_field_points(&mut self) -> i32 {
        if self.b.quiet == 0 {
            //if (b->verbose) {
            eprintln!("Inserting field points, minratio = {}", fmt_g(self.b.minratio, 6));
        }

        let mut total_insert_count = 0;

        let baksmaples = self.samples;
        self.samples = 3; // Use at least 3 samples. Updated in randomsample().

        let mut newpoints: Vec<GrPoint> = Vec::new();
        let mut checktet = TriFace::default();
        let mut param = [0.0; 6];

        let inserted_ratio_tol: Real = 7.0e-3; // 7./1000.
        let maxiter = 20;
        let mut iter = 0;

        // [2025-05-03] Used by insertpoint()
        self.bl[ENCSEGLIST].clear();
        self.bl[ENCSHLIST].clear();

        loop {
            newpoints.clear();

            self.tetrahedrons.traversalinit();
            checktet.tet = self.tetrahedrontraverse();
            while checktet.tet != NULL {
                //if (checktet4split(&checktet, param, nullptr, qflag, false)) {
                if self.compute_field_point(&mut checktet, &mut param) {
                    newpoints.push(GrPoint { offct: [param[0], param[1], param[2]], gr_len: param[3], adjpt: self.org(checktet) });
                }
                checktet.tet = self.tetrahedrontraverse();
            }

            if newpoints.is_empty() {
                break;
            }

            if self.b.verbose > 1 {
                eprintln!("  Permuting {} vertices...", newpoints.len());
            }

            self.srand(newpoints.len() as i32 as u32);
            for i in 0..newpoints.len() {
                let randindex = (self.rand() % (i as i32 + 1)) as usize;
                newpoints.swap(i, randindex);
            }

            if self.b.verbose > 1 {
                eprintln!("  Inserting {} vertices...", newpoints.len());
            }

            if iter >= maxiter {
                break;
            }
            iter += 1;

            // Initialize the insertion parameters.
            let mut ivf = InsertVertexFlags::default();

            // Use Bowyer-Watson algorithm.
            ivf.bowywat = 1;
            ivf.lawson = 2; // do flip to recover Delaunay
            ivf.validflag = 1; // Validate the B-W cavity.
            //ivf.rejflag = 0;  // Do not check encroachment.
            ivf.rejflag = 3; // [2025-05-03] Check bdry encroachment.
            ivf.respectbdflag = 1;
            ivf.check_gr_ratio = 1;

            let mut insert_count = 0;

            for i in 0..newpoints.len() {
                let gp = newpoints[i];

                // [2025-05-03] clean these two lists.
                self.bl[ENCSEGLIST].clear();
                self.bl[ENCSHLIST].clear();

                let mut splitflag = true;

                let newpt = self.makepoint(FREEVOLVERTEX);
                *self.pt_mut(newpt) = gp.offct;
                ivf.gr_len = gp.gr_len * 0.9;

                let mut searchtet = self.point2tetorg(gp.adjpt); // start searchtet.

                ivf.iloc = OUTSIDE;
                ivf.iloc = self.scout_point(newpt, &mut searchtet, 1); // 'rndflag' = 1.

                if ivf.iloc == OUTSIDE {
                    splitflag = false;
                }
                if ivf.iloc == ONFACE {
                    if self.issubface(searchtet) {
                        splitflag = false;
                    }
                }
                if ivf.iloc == ONEDGE {
                    if self.issubseg(searchtet) {
                        splitflag = false;
                    }
                }

                if !splitflag {
                    self.pointdealloc(newpt);
                    continue;
                }

                // Now insert the point.
                if self.insertpoint(newpt, &mut searchtet, None, None, &mut ivf) != 0 {
                    if self.flipstack != NULL {
                        let mut fc = FlipConstraints { enqflag: 2, ..FlipConstraints::default() };
                        self.lawsonflip3d(&mut fc);
                    }

                    if self.bl[LATER_UNFLIP_QUEUE].len() as i64 > self.b.unflip_queue_limit as i64 {
                        let mut fc = FlipConstraints::default();
                        self.recoverdelaunay(&mut fc);
                    }

                    self.st_volref_count += 1;
                    insert_count += 1;
                } else {
                    self.pointdealloc(newpt);
                }
            } // i, newpoints

            if insert_count == 0 {
                break;
            }

            let inserted_ratio = insert_count as Real / newpoints.len() as Real;

            if self.b.verbose > 1 {
                eprintln!("  Inserted {} vertices, inserted ratio: {}", insert_count, fmt_g(inserted_ratio, 6));
            }

            if inserted_ratio < inserted_ratio_tol {
                break;
            }

            total_insert_count += insert_count;
        } // while (true)

        if self.b.verbose != 0 {
            eprintln!("  Total inserted {} vertices", total_insert_count);
        }

        if !self.bl[LATER_UNFLIP_QUEUE].is_empty() {
            let mut fc = FlipConstraints::default();
            self.recoverdelaunay(&mut fc);
        }

        self.bl[ENCSEGLIST].clear();
        self.bl[ENCSHLIST].clear();

        self.samples = baksmaples;
        total_insert_count
    }

    /// tetgen.cxx:25691 (1.6.1). `scout_point()`: locate `searchpt` by walking from `searchtet` (a hull tet is replaced
    /// by `recenttet` or its neighbour), then snap a location close to a subface, a segment or a vertex to it.
    /// (TetGen's retry loop with a random start always stops after the first walk: `if (iter < maxiter) break;`.)
    pub fn scout_point(&mut self, searchpt: Point, searchtet: &mut TriFace, _randflag: i32) -> i32 {
        if self.b.verbose > 3 {
            eprintln!("      Scout point {}.", self.pointmark(searchpt));
        }
        // randflag is not used.
        let mut loc: LocateResult;
        let maxiter = 100;
        let mut iter = 0;

        loop {
            // 'searchtet' must be a valid tetrahedron.
            if searchtet.tet == NULL {
                // Randomly select a good starting tet.
                self.randomsample(searchpt, searchtet);
            }

            if self.ishulltet(*searchtet) {
                if (self.recenttet.tet != NULL) && !self.ishulltet(self.recenttet) {
                    *searchtet = self.recenttet;
                }
            }

            if self.ishulltet(*searchtet) {
                searchtet.ver = 11;
                self.fsymself(searchtet);
            }

            loc = self.locate_point_walk(searchpt, searchtet, 0); // encflg = 0.

            if loc == OUTSIDE {
                //randomsample(searchpt, searchtet);
                searchtet.tet = NULL;
            }

            iter += 1;
            if iter < maxiter {
                break;
            }
            if loc == OUTSIDE {
                break;
            }
        }

        if loc == INTETRAHEDRON {
            // Check if this vertex is nearly on subfacet.
            let mut chktet = *searchtet;
            chktet.ver = 0;
            while chktet.ver < 4 {
                if self.issubface(chktet) {
                    let pa = self.org(chktet);
                    let pb = self.dest(chktet);
                    let pc = self.apex(chktet);
                    let ori = self.orient3d(pa, pb, pc, searchpt);
                    let (ca, cb, cc) = (self.pt(pa), self.pt(pb), self.pt(pc));
                    let averlen = (distance(&ca, &cb) + distance(&cb, &cc) + distance(&cc, &ca)) / 3.;
                    let len3 = averlen * averlen * averlen;
                    let ratio = (-ori) / len3;
                    if ratio < self.b.epsilon {
                        *searchtet = chktet;
                        loc = ONFACE;
                        break;
                    }
                }
                chktet.ver += 1;
            }
        } // if (loc == INTETRAHEDRON)

        if loc == ONFACE {
            // Check if this vertex is nearly on a subsegment.
            let mut chkface = *searchtet;
            for _i in 0..3 {
                if self.issubseg(chkface) {
                    let cosang = self.cos_interiorangle(&self.pt(searchpt), &self.pt(self.org(chkface)), &self.pt(self.dest(chkface)));
                    if cosang < self.cos_collinear_ang_tol {
                        // -p////179.9
                        *searchtet = chkface;
                        loc = ONEDGE;
                        break;
                    }
                }
                enextself(&mut chkface);
            }
        } // if (loc == ONFACE)

        if loc == ONEDGE {
            // Check if this vertex is nearly on a vertex.
            let mut chkedge = *searchtet;
            for _i in 0..2 {
                let dd = distance(&self.pt(searchpt), &self.pt(self.org(chkedge)));
                if dd < self.minedgelength {
                    *searchtet = chkedge;
                    loc = ONVERTEX;
                    break;
                }
                esymself(&mut chkedge);
            }
        }

        loc
    }

    /// tetgen.cxx:27714 (1.6.1). `check_enc_segment()`: is a segment encroached? If `*pencpt` is given (as
    /// `insertpoint()` does), whether that point lies inside the segment's diametral ball; otherwise the closest (by
    /// projection distance) encroaching segment vertex in the segment's star (within `-q//#` degrees) is returned in
    /// `*pencpt`.
    pub fn check_enc_segment(&mut self, chkseg: &Face, pencpt: &mut Point) -> bool {
        let ppt = self.s(chkseg.sh).v;
        let pa = self.pt(ppt[0]);
        let pb = self.pt(ppt[1]);

        if *pencpt != NULL {
            //return check_encroachment(ppt[0], ppt[1], *pencpt);
            // dot = (pa->checkpt) * (pb->checkpt)
            let checkpt = self.pt(*pencpt);
            let d = (pa[0] - checkpt[0]) * (pb[0] - checkpt[0]) + (pa[1] - checkpt[1]) * (pb[1] - checkpt[1]) + (pa[2] - checkpt[2]) * (pb[2] - checkpt[2]);
            //if (fabs(d) <= 1.e-6) d = 0.;
            return d < 0.; // cos\theta < 0. ==> 90 < theta <= 180 degree.
        }

        let mut encpt: Point = NULL;
        let mut prjpt = [0.0; 3]; // The projection point from encpt to segment.
        let mut minprjdist: Real = 0.;

        let searchtet = self.sstpivot1(*chkseg);
        let mut spintet = searchtet;
        loop {
            let tapex = self.apex(spintet);
            if tapex != DUMMYPOINT {
                if (self.pointtype(tapex) == RIDGEVERTEX) || (self.pointtype(tapex) == FREESEGVERTEX) {
                    let encflag: bool;
                    let checkpt = self.pt(tapex);
                    if self.b.segment_enc_angle <= 90. {
                        // dot = (pa->checkpt) * (pb->checkpt)
                        let d = (pa[0] - checkpt[0]) * (pb[0] - checkpt[0]) + (pa[1] - checkpt[1]) * (pb[1] - checkpt[1]) + (pa[2] - checkpt[2]) * (pb[2] - checkpt[2]);
                        encflag = d < 0.; // cos\theta < 0. ==> 90 < theta <= 180 degree.
                    } else {
                        let cosang = self.cos_interiorangle(&checkpt, &pa, &pb);
                        encflag = cosang < self.cos_segment_enc_angle;
                    }
                    if encflag {
                        // Find one encroaching vertex. Calculate its projection distance
                        self.projpt2edge(&checkpt, &pa, &pb, &mut prjpt);
                        let prjdist = distance(&checkpt, &prjpt);
                        if encpt == NULL {
                            encpt = tapex;
                            minprjdist = prjdist;
                        } else if prjdist < minprjdist {
                            encpt = tapex;
                            minprjdist = prjdist;
                        }
                    }
                }
            }
            self.fnextself(&mut spintet);
            if spintet.tet == searchtet.tet {
                break;
            }
        }

        if encpt != NULL {
            *pencpt = encpt; // Return this enc point.
            return true;
        }

        false // do not split it.
    }

    /// tetgen.cxx:28241 (1.6.1). `get_subface_ccent()`: the circumcentre of a subface (of its vertices `sh[3..6]`),
    /// by `circumsphere()`, or, if that fails, from exact determinants.
    pub fn get_subface_ccent(&mut self, chkfac: &Face, pos: &mut [Real; 3]) -> bool {
        let v = self.s(chkfac.sh).v;
        let p = self.pt(v[0]);
        let q = self.pt(v[1]);
        let r = self.pt(v[2]);

        if self.circumsphere(&p, &q, &r, None, pos, None) {
            return true;
        }

        // Using exact arithmetics, slow!
        // Calculate and return the circumcenter of this triangle.
        let dummy = [0.0; 3];
        // (TetGen's U, V, W are partly uninitialized for the first `orient2dexact`, which reads only [0] and [1].)
        let mut u = [0.0; 3];
        let mut vv = [0.0; 3];
        let mut w = [0.0; 3];
        let mut z = [0.0; 3];

        u[0] = p[1];
        u[1] = p[2]; // py, pz
        vv[0] = q[1];
        vv[1] = q[2];
        w[0] = r[1];
        w[1] = r[2];

        let x1 = -0.5 * self.pred.orient2dexact(&u, &vv, &w);

        u[0] = p[0]; //U[1] = P[2]; // px, pz
        vv[0] = q[0]; //V[1] = Q[2];
        w[0] = r[0]; //W[1] = R[2];

        let x2 = 0.5 * self.pred.orient2dexact(&u, &vv, &w);

        u[1] = p[1]; // px, py
        vv[1] = q[1];
        w[1] = r[1];

        let x3 = -0.5 * self.pred.orient2dexact(&u, &vv, &w);

        u[2] = p[2]; // px, py, pz
        vv[2] = q[2];
        w[2] = r[2];

        let x4 = -self.pred.orient3dexact(&u, &vv, &w, &dummy);

        z[0] = x1;
        z[1] = x2;
        z[2] = x3;

        let d = self.pred.orient4dexact(&u, &vv, &w, &z, &dummy, 1., 1., 1., 0., 0.);

        if d == 0.0 {
            // This triangle is degenerated. report a bug.
            terminatetetgen(2);
        }

        let hp = p[0] * p[0] + p[1] * p[1] + p[2] * p[2]; // - wp
        let hq = q[0] * q[0] + q[1] * q[1] + q[2] * q[2]; // - wq
        let hr = r[0] * r[0] + r[1] * r[1] + r[2] * r[2]; // - wr

        u[0] = hp;
        vv[0] = hq;
        w[0] = hr;
        z[0] = x4;

        let d1 = self.pred.orient4d(&u, &vv, &w, &z, &dummy, 1., 1., 1., 0., 0.);

        u[0] = p[0];
        vv[0] = q[0];
        w[0] = r[0];
        z[0] = x1;

        u[1] = hp;
        vv[1] = hq;
        w[1] = hr;
        z[1] = x4;

        let d2 = self.pred.orient4d(&u, &vv, &w, &z, &dummy, 1., 1., 1., 0., 0.);

        u[1] = p[1];
        vv[1] = q[1];
        w[1] = r[1];
        z[1] = x2;

        u[2] = hp;
        vv[2] = hq;
        w[2] = hr;
        z[2] = x4;

        let d3 = self.pred.orient4d(&u, &vv, &w, &z, &dummy, 1., 1., 1., 0., 0.);

        let dd = 2. * d;

        pos[0] = d1 / dd;
        pos[1] = d2 / dd;
        pos[2] = d3 / dd;

        true
    }

    /// tetgen.cxx:28347 (1.6.1). `check_enc_subface()`: is a subface encroached? `ccent` is its circumcentre,
    /// `*radius` returns its circumradius. If `*pencpt` is given (as `insertpoint()` does), whether that point lies
    /// inside the diametral ball (up to a relative 1e-3); otherwise the closest (by projection distance) encroaching
    /// segment vertex across the subface whose projection lies in it, not adjacent to its facet (adjacent ones are
    /// queued for flipping) and, with `-q///#` above 90, making a dihedral angle above it, in `*pencpt`.
    pub fn check_enc_subface(&mut self, chkfac: &Face, pencpt: &mut Point, ccent: &[Real; 3], radius: &mut Real) -> bool {
        let mut encpt: Point = NULL;
        let mut prjpt = [0.0; 3];
        let mut minprjdist: Real = 0.;

        //get_subface_ccent(chkfac, ccent);
        let rd = distance(ccent, &self.pt(self.sorg(*chkfac)));
        *radius = rd;

        if *pencpt != NULL {
            // This is only used during the insertion of a Steiner point.
            let mut len = distance(ccent, &self.pt(*pencpt));
            if ((len - rd).abs() / rd) < 1e-3 {
                len = rd; // Rounding.
            }
            if len < rd {
                return true;
            }
            return false;
        }

        let mut adjtet = self.stpivot(*chkfac);
        if adjtet.tet == NULL {
            // This subface is not attached to any tet.
            return false;
        }
        for _i in 0..2 {
            let toppo = self.oppo(adjtet);
            if toppo != DUMMYPOINT {
                if (self.pointtype(toppo) == RIDGEVERTEX) || (self.pointtype(toppo) == FREESEGVERTEX) {
                    let mut len = distance(ccent, &self.pt(toppo));
                    //if ((fabs(len - rd) / rd) < b->epsilon) len = rd; // Rounding.
                    if ((len - rd).abs() / rd) < 1e-3 {
                        len = rd; // Rounding.
                    }
                    if len < rd {
                        let mut adjacent = 0; // not adjacent
                        if self.pointtype(toppo) == RIDGEVERTEX {
                            adjacent = self.facet_ridge_vertex_adjacent(chkfac, toppo);
                        } else if self.pointtype(toppo) == FREESEGVERTEX {
                            let parentseg = sdecode(self.point2sh(toppo));
                            adjacent = self.segfacetadjacent(&parentseg, chkfac);
                        } else if self.pointtype(toppo) == FREEFACETVERTEX {
                            let parentsh = sdecode(self.point2sh(toppo));
                            let facidx1 = self.getfacetindex(parentsh);
                            let facidx2 = self.getfacetindex(*chkfac);
                            if facidx1 == facidx2 {
                                adjacent = 1; // They are on the same facet.
                            }
                        }
                        if adjacent != 0 {
                            // They are adjacent and they are on the same facet.
                            self.flippush(&adjtet);
                            return false;
                        }
                        let mut encflag = true;
                        if self.b.facet_enc_dihed_angle > 90. {
                            let mut na = [0.0; 3];
                            let mut nb = [0.0; 3];
                            let mut nc = [0.0; 3];
                            let mut na1 = [0.0; 3];
                            let mut nb1 = [0.0; 3];
                            let mut nc1 = [0.0; 3];

                            let pa = self.org(adjtet);
                            let pb = self.dest(adjtet);
                            let pc = self.apex(adjtet);
                            self.facenormal(pa, toppo, pb, &mut na, 1, None); // normal (pa,encpt,pb)
                            self.facenormal(pb, toppo, pc, &mut nb, 1, None); // normal (pb,encpt,pc)
                            self.facenormal(pc, toppo, pa, &mut nc, 1, None); // normal (pc,encpt,pa)
                            let la = dot(&na, &na).sqrt();
                            let lb = dot(&nb, &nb).sqrt();
                            let lc = dot(&nc, &nc).sqrt();
                            for i in 0..3 {
                                na[i] /= la;
                            }
                            for i in 0..3 {
                                nb[i] /= lb;
                            }
                            for i in 0..3 {
                                nc[i] /= lc;
                            }
                            for i in 0..3 {
                                na1[i] = -na[i];
                            }
                            for i in 0..3 {
                                nb1[i] = -nb[i];
                            }
                            for i in 0..3 {
                                nc1[i] = -nc[i];
                            }

                            let cos_a = dot(&na, &nc1); // cos dihedral at edge (pa, encpt)
                            let cos_b = dot(&nb, &na1); // cos dihedral at edge (pb, encpt)
                            let cos_c = dot(&nc, &nb1); // cos dihedral at edge (pc, encpt)

                            // Get the cosine of the largest dihedral angle.
                            let mut cosmaxd = cos_a;
                            if cosmaxd < cos_b {
                                cosmaxd = cos_b;
                            }
                            if cosmaxd < cos_c {
                                cosmaxd = cos_c;
                            }

                            if cosmaxd >= self.cos_facet_enc_dihed_angle {
                                encflag = false; // not encroached
                            }
                        }
                        if encflag {
                            let pa = self.org(adjtet);
                            let pb = self.dest(adjtet);
                            let pc = self.apex(adjtet);
                            let ctoppo = self.pt(toppo);
                            self.projpt2face(&ctoppo, pa, pb, pc, &mut prjpt);
                            let mut ori = self.orient3d_c(&self.pt(pa), &self.pt(pb), &ctoppo, &prjpt);
                            if ori >= 0. {
                                ori = self.orient3d_c(&self.pt(pb), &self.pt(pc), &ctoppo, &prjpt);
                                if ori >= 0. {
                                    ori = self.orient3d_c(&self.pt(pc), &self.pt(pa), &ctoppo, &prjpt);
                                    if ori >= 0. {
                                        let prjdist = distance(&ctoppo, &prjpt);
                                        if encpt == NULL {
                                            encpt = toppo;
                                            minprjdist = prjdist;
                                        } else if prjdist < minprjdist {
                                            encpt = toppo;
                                            minprjdist = prjdist;
                                        }
                                    } // if (ori >= 0)
                                } // if (ori >= 0)
                            } // if (ori >= 0)
                        } // if (encflag)
                    } // if (len < rd)
                } // if ((pointtype(toppo) == RIDGEVERTEX)
            }
            self.fsymself(&mut adjtet);
        }

        if encpt != NULL {
            *pencpt = encpt;
            return true;
        }

        false // this subface is not encroached.
    }

    /// tetgen.cxx:28681 (1.6.1). `parallel_shift()`: `pt` moved along the unit normal of triangle `pa, pb, pc` by its
    /// average edge length, in `ppt`.
    pub fn parallel_shift(&self, pa: Point, pb: Point, pc: Point, pt: Point, ppt: &mut [Real; 3]) {
        // Get the normal and the average edge length of this triangle.
        let mut n = [0.0; 3];
        let mut lav: Real = 0.0;
        self.facenormal(pa, pb, pc, &mut n, 1, Some(&mut lav));

        // Normalize the normal.
        let l = (n[0] * n[0] + n[1] * n[1] + n[2] * n[2]).sqrt();
        n[0] /= l;
        n[1] /= l;
        n[2] /= l;

        // Calculate the shifted vertices.
        let c = self.pt(pt);
        for _i in 0..3 {
            ppt[0] = c[0] + lav * n[0];
            ppt[1] = c[1] + lav * n[1];
            ppt[2] = c[2] + lav * n[2];
        }
    }

    /// tetgen.cxx:29287 (1.6.1). `checktet4split()`: does a tet need to be split (`-a#` volume: `qflag` = 1;
    /// `-q#` radius-edge ratio; `-q/#` minimum dihedral angle)? `param[0..3]` returns its circumcentre, `param[3]` its
    /// shortest edge length, `param[4]` its radius-edge ratio, `param[5]` its edge ratio (or the cosine of its
    /// smallest dihedral angle). With `-q#`, `chktet` becomes its shortest edge.
    ///
    /// (With `-q0/#`, TetGen reads `Lmin` and `D` uninitialized for a bad dihedral angle; the port uses 0 for both.)
    pub fn checktet4split(&mut self, chktet: &mut TriFace, param: &mut [Real; 6], qflag: &mut i32) -> bool {
        let mut vda = [0.0; 3];
        let mut vdb = [0.0; 3];
        let mut vdc = [0.0; 3];
        let mut vab = [0.0; 3];
        let mut vbc = [0.0; 3];
        let mut vca = [0.0; 3];
        let mut n = [[0.0; 3]; 4];
        let mut l = [0.0; 4];
        let mut cosd = [0.0; 6];
        let mut elen = [0.0; 6];
        let mut maxcosd: Real;
        let rd: Real;
        let mut lmax: Real;
        let mut lmin: Real = 0.0;
        let mut a = [[0.0; 4]; 4];
        let mut rhs = [0.0; 4];
        let mut d: Real = 0.0;
        let mut indx = [0i32; 4];

        if self.b.convex != 0 {
            // -c
            // Not ported: -c (skip a tet in the exterior, `elemattribute()`).
            terminatetetgen(2);
        }

        *qflag = 0;
        for i in 0..6 {
            param[i] = 0.;
        }

        let pd = self.t(chktet.tet).v[3];
        if pd == DUMMYPOINT {
            return false; // Do not split a hull tet.
        }

        let pa = self.t(chktet.tet).v[0];
        let pb = self.t(chktet.tet).v[1];
        let pc = self.t(chktet.tet).v[2];
        let (ca, cb, cc, cd) = (self.pt(pa), self.pt(pb), self.pt(pc), self.pt(pd));

        // Get the edge vectors vda: d->a, vdb: d->b, vdc: d->c.
        // Set the matrix A = [vda, vdb, vdc]^T.
        for i in 0..3 {
            vda[i] = ca[i] - cd[i];
            a[0][i] = vda[i];
        }
        for i in 0..3 {
            vdb[i] = cb[i] - cd[i];
            a[1][i] = vdb[i];
        }
        for i in 0..3 {
            vdc[i] = cc[i] - cd[i];
            a[2][i] = vdc[i];
        }

        // Get the other edge vectors.
        for i in 0..3 {
            vab[i] = cb[i] - ca[i];
        }
        for i in 0..3 {
            vbc[i] = cc[i] - cb[i];
        }
        for i in 0..3 {
            vca[i] = ca[i] - cc[i];
        }

        if !self.lu_decmp(&mut a, 3, &mut indx, &mut d, 0) {
            // Is it a degenerated tet (vol = 0).
            let d = self.pred.orient3dexact(&ca, &cb, &cc, &cd); // =6*vol
            if d >= 0.0 {
                // A degenerated tetrahedron.
                terminatetetgen(2);
            }
            // We temporarily leave this tet. It should be fixed by mesh improvement.
            return false;
        }

        // Calculate the circumcenter and radius of this tet.
        rhs[0] = 0.5 * dot(&vda, &vda);
        rhs[1] = 0.5 * dot(&vdb, &vdb);
        rhs[2] = 0.5 * dot(&vdc, &vdc);
        self.lu_solve(&a, 3, &indx, &mut rhs, 0);

        for i in 0..3 {
            param[i] = cd[i] + rhs[i];
        }
        rd = dot(&r3(&rhs), &r3(&rhs)).sqrt();

        // Check volume if '-a#' and '-a' options are used.
        if self.b.varvolume != 0 || self.b.fixedvolume != 0 {
            let vol = (a[indx[0] as usize][0] * a[indx[1] as usize][1] * a[indx[2] as usize][2]).abs() / 6.0;
            if self.b.fixedvolume != 0 {
                if vol > self.b.maxvolume {
                    *qflag = 1;
                }
            }
            if *qflag == 0 && self.b.varvolume != 0 {
                let volbnd = self.t(chktet.tet).volbound;
                if (volbnd > 0.0) && (vol > volbnd) {
                    *qflag = 1;
                }
            }
            if *qflag == 1 {
                return true;
            }
        }

        if self.b.metric != 0 {
            // -m option. Check mesh size.
            // Not ported: -m.
            terminatetetgen(2);
        }

        // (`in->tetunsuitable`, a user callback: not ported.)

        // Check the radius-edge ratio. Set by -q#.
        if self.b.minratio > 0. {
            elen[0] = dot(&vdc, &vdc);
            elen[1] = dot(&vda, &vda);
            elen[2] = dot(&vab, &vab);
            elen[3] = dot(&vbc, &vbc);
            elen[4] = dot(&vdb, &vdb);
            elen[5] = dot(&vca, &vca);

            lmax = elen[0];
            lmin = elen[0];
            let mut eidx = 0;
            for i in 1..6 {
                lmax = if lmax < elen[i] { elen[i] } else { lmax };
                //Lmin = (Lmin > elen[i] ? elen[i] : Lmin);
                if lmin > elen[i] {
                    lmin = elen[i];
                    eidx = i;
                }
            }
            // Let chktet be the shortest edge in this tet.
            chktet.ver = EDGE2VER[eidx];

            //Lmax = sqrt(Lmax);
            lmin = lmin.sqrt();
            d = rd / lmin;
            if d > self.b.minratio {
                // A bad radius-edge ratio.
                param[3] = lmin;
                param[4] = d;
                param[5] = lmax.sqrt() / lmin; // edge ratio.
                return true;
            }
        } else {
            // (Uninitialized in TetGen.)
            d = 0.0;
        } // if (b->minratio > 0)

        // Check the minimum dihedral angle. Set by -q/#.
        if self.b.mindihedral > 0. {
            // Compute the 4 face normals (N[0], ..., N[3]).
            for j in 0..3 {
                for i in 0..3 {
                    n[j][i] = 0.0;
                }
                n[j][j] = 1.0; // Positive means the inside direction
                let mut nj = [n[j][0], n[j][1], n[j][2], 0.0];
                self.lu_solve(&a, 3, &indx, &mut nj, 0);
                n[j] = [nj[0], nj[1], nj[2]];
            }
            for i in 0..3 {
                n[3][i] = -n[0][i] - n[1][i] - n[2][i];
            }
            // Normalize the normals.
            for i in 0..4 {
                l[i] = dot(&n[i], &n[i]).sqrt();
                if l[i] == 0. {
                    terminatetetgen(2);
                }
                for j in 0..3 {
                    n[i][j] /= l[i];
                }
            }
            // Calculate the six dihedral angles.
            cosd[0] = -dot(&n[0], &n[1]); // Edge cd, bd, bc.
            cosd[1] = -dot(&n[0], &n[2]);
            cosd[2] = -dot(&n[0], &n[3]);
            cosd[3] = -dot(&n[1], &n[2]); // Edge ad, ac
            cosd[4] = -dot(&n[1], &n[3]);
            cosd[5] = -dot(&n[2], &n[3]); // Edge ab
            // Get the smallest dihedral angle.
            maxcosd = cosd[0];
            for i in 1..6 {
                maxcosd = if cosd[i] > maxcosd { cosd[i] } else { maxcosd };
            }
            if maxcosd > self.cosmindihed {
                // A bad dihedral angle.
                param[3] = lmin;
                param[4] = d;
                param[5] = maxcosd; // cos min dihedral angle.
                return true;
            }
        } // if (b->mindihedral > 0)

        false
    }

    /// tetgen.cxx:29623 (1.6.1). `locate_point_walk()`: locate `searchpt` by walking along the line from the
    /// barycentre of `searchtet` to it; with `chkencflag`, stop (`ENCSUBFACE`) when crossing a subface. A walk
    /// longer than 10000 tets ends as `OUTSIDE`.
    pub fn locate_point_walk(&mut self, searchpt: Point, searchtet: &mut TriFace, chkencflag: i32) -> LocateResult {
        #[derive(PartialEq)]
        enum Move {
            Org,
            Dest,
            Apex,
        }
        // Construct the starting point to be the barycenter of 'searchtet'.
        let mut startpt = [0.0; 3];
        let ppt = self.t(searchtet.tet).v;
        let (p0, p1, p2, p3) = (self.pt(ppt[0]), self.pt(ppt[1]), self.pt(ppt[2]), self.pt(ppt[3]));
        for i in 0..3 {
            startpt[i] = (p0[i] + p1[i] + p2[i] + p3[i]) / 4.;
        }

        let mut torg: Point = NULL;
        let mut tdest: Point = NULL;
        let mut tapex: Point = NULL;
        let mut toppo: Point;
        let mut ori: Real;
        let mut oriorg: Real;
        let mut oridest: Real;
        let mut oriapex: Real;
        let mut loc = OUTSIDE;
        let mut nextmove: Move;

        searchtet.ver = 0;
        while searchtet.ver < 4 {
            torg = self.org(*searchtet);
            tdest = self.dest(*searchtet);
            tapex = self.apex(*searchtet);
            ori = self.orient3d(torg, tdest, tapex, searchpt);
            if ori < 0. {
                break;
            }
            searchtet.ver += 1;
        }

        if searchtet.ver == 4 {
            terminatetetgen(2);
        }
        let mut max_visited_tets = 10000; // tetrahedrons->items;

        // Walk through tetrahedra to locate the point.
        while max_visited_tets > 0 {
            toppo = self.oppo(*searchtet);

            // Check if the vertex is we seek.
            if toppo == searchpt {
                // Adjust the origin of searchtet to be searchpt.
                esymself(searchtet);
                eprevself(searchtet);
                loc = ONVERTEX; // return ONVERTEX;
                break;
            }

            // We enter from the crruent face of `serarchtet', which face do we exit?
            // Find the next face which is intersect with the line (startpt->searchpt).
            oriorg = self.orient3d(tdest, tapex, toppo, searchpt);
            oridest = self.orient3d(tapex, torg, toppo, searchpt);
            oriapex = self.orient3d(torg, tdest, toppo, searchpt);

            if oriorg < 0. {
                if oridest < 0. {
                    if oriapex < 0. {
                        // All three faces are possible.
                        if self.tri_edge_test_c(tdest, tapex, toppo, &startpt, searchpt) {
                            nextmove = Move::Org;
                        } else if self.tri_edge_test_c(tapex, torg, toppo, &startpt, searchpt) {
                            nextmove = Move::Dest;
                        } else if self.tri_edge_test_c(torg, tdest, toppo, &startpt, searchpt) {
                            nextmove = Move::Apex;
                        } else {
                            let s = self.randomnation(3) as i32; // 's' is in {0,1,2}.
                            if s == 0 {
                                nextmove = Move::Org;
                            } else if s == 1 {
                                nextmove = Move::Dest;
                            } else {
                                nextmove = Move::Apex;
                            }
                        }
                    } else {
                        // Two faces, opposite to origin and destination, are viable.
                        if self.tri_edge_test_c(tdest, tapex, toppo, &startpt, searchpt) {
                            nextmove = Move::Org;
                        } else if self.tri_edge_test_c(tapex, torg, toppo, &startpt, searchpt) {
                            nextmove = Move::Dest;
                        } else {
                            //s = randomnation(2); // 's' is in {0,1}.
                            if self.randomnation(2) != 0 {
                                nextmove = Move::Org;
                            } else {
                                nextmove = Move::Dest;
                            }
                        }
                    }
                } else {
                    if oriapex < 0. {
                        // Two faces, opposite to origin and apex, are viable.
                        if self.tri_edge_test_c(tdest, tapex, toppo, &startpt, searchpt) {
                            nextmove = Move::Org;
                        } else if self.tri_edge_test_c(torg, tdest, toppo, &startpt, searchpt) {
                            nextmove = Move::Apex;
                        } else {
                            //s = randomnation(2); // 's' is in {0,1}.
                            if self.randomnation(2) != 0 {
                                nextmove = Move::Org;
                            } else {
                                nextmove = Move::Apex;
                            }
                        }
                    } else {
                        // Only the face opposite to origin is viable.
                        nextmove = Move::Org;
                    }
                }
            } else {
                if oridest < 0. {
                    if oriapex < 0. {
                        // Two faces, opposite to destination and apex, are viable.
                        if self.tri_edge_test_c(tapex, torg, toppo, &startpt, searchpt) {
                            nextmove = Move::Dest;
                        } else if self.tri_edge_test_c(torg, tdest, toppo, &startpt, searchpt) {
                            nextmove = Move::Apex;
                        } else {
                            //s = randomnation(2); // 's' is in {0,1}.
                            if self.randomnation(2) != 0 {
                                nextmove = Move::Dest;
                            } else {
                                nextmove = Move::Apex;
                            }
                        }
                    } else {
                        // Only the face opposite to destination is viable.
                        nextmove = Move::Dest;
                    }
                } else {
                    if oriapex < 0. {
                        // Only the face opposite to apex is viable.
                        nextmove = Move::Apex;
                    } else {
                        // The point we seek must be on the boundary of or inside this
                        //   tetrahedron. Check for boundary cases.
                        if oriorg == 0. {
                            // Go to the face opposite to origin.
                            enextesymself(searchtet);
                            if oridest == 0. {
                                eprevself(searchtet); // edge oppo->apex
                                if oriapex == 0. {
                                    // oppo is duplicated with p.
                                    loc = ONVERTEX; // return ONVERTEX;
                                    break;
                                }
                                loc = ONEDGE; // return ONEDGE;
                                break;
                            }
                            if oriapex == 0. {
                                enextself(searchtet); // edge dest->oppo
                                loc = ONEDGE; // return ONEDGE;
                                break;
                            }
                            loc = ONFACE; // return ONFACE;
                            break;
                        }
                        if oridest == 0. {
                            // Go to the face opposite to destination.
                            eprevesymself(searchtet);
                            if oriapex == 0. {
                                eprevself(searchtet); // edge oppo->org
                                loc = ONEDGE; // return ONEDGE;
                                break;
                            }
                            loc = ONFACE; // return ONFACE;
                            break;
                        }
                        if oriapex == 0. {
                            // Go to the face opposite to apex
                            esymself(searchtet);
                            loc = ONFACE; // return ONFACE;
                            break;
                        }
                        loc = INTETRAHEDRON; // return INTETRAHEDRON;
                        break;
                    }
                }
            }

            // Move to the selected face.
            if nextmove == Move::Org {
                enextesymself(searchtet);
            } else if nextmove == Move::Dest {
                eprevesymself(searchtet);
            } else {
                esymself(searchtet);
            }
            if chkencflag != 0 {
                // Check if we are walking across a subface.
                if self.issubface(*searchtet) {
                    loc = ENCSUBFACE;
                    break;
                }
            }
            // Move to the adjacent tetrahedron (maybe a hull tetrahedron).
            *searchtet = decode(self.t(searchtet.tet).nb[searchtet.ver & 3]); // fsymself
            if self.ishulltet(*searchtet) {
                loc = OUTSIDE; // return OUTSIDE;
                break;
            }
            max_visited_tets -= 1;

            // Retreat the three vertices of the base face.
            torg = self.org(*searchtet);
            tdest = self.dest(*searchtet);
            tapex = self.apex(*searchtet);
        } // while (true)

        loc
    }

    /// `tri_edge_test(a, b, c, p, q, NULL, 0, NULL, NULL)` (tetgen.cxx:6333, 1.6.1) as `locate_point_walk()` calls it,
    /// with `p` a coordinate array (the walk's start point): does the edge `pq` intersect triangle `abc`? At level 0
    /// `tri_edge_tail()` answers from orientations alone. (`q` lies strictly on the negative side of `abc` in every
    /// call, so the coplanar case of `tri_edge_2d()` is not reached.)
    fn tri_edge_test_c(&mut self, a: Point, b: Point, c: Point, p: &[Real; 3], q: Point) -> bool {
        let (ca, cb, cc, cq) = (self.pt(a), self.pt(b), self.pt(c), self.pt(q));
        // Test the locations of P and Q with respect to ABC.
        let sp = self.orient3d_c(&ca, &cb, &cc, p);
        let sq = self.orient3d_c(&ca, &cb, &cc, &cq);

        // tri_edge_tail(A, B, C, P, Q, NULL, sP, sQ, 0, NULL, NULL):
        let (u, v): ([[Real; 3]; 3], [[Real; 3]; 2]);
        if sp < 0. {
            if sq < 0. {
                // (--) disjoint
                return false;
            } else {
                // (-+) and (-0)
                u = [ca, cb, cc];
                v = [*p, cq];
            }
        } else {
            if sp > 0. {
                // (+-)
                if sq < 0. {
                    u = [ca, cb, cc];
                    v = [cq, *p]; // P and Q are flipped.
                } else {
                    if sq > 0. {
                        // (++) disjoint
                        return false;
                    } else {
                        // (+0)
                        u = [cb, ca, cc]; // A and B are flipped.
                        v = [*p, cq];
                    }
                }
            } else {
                // sP == 0
                if sq < 0. {
                    // (0-)
                    u = [ca, cb, cc];
                    v = [cq, *p]; // P and Q are flipped.
                } else {
                    if sq > 0. {
                        // (0+)
                        u = [cb, ca, cc]; // A and B are flipped.
                        v = [cq, *p]; // P and Q are flipped.
                    } else {
                        // (00): A, B, C, P, and Q are coplanar (tri_edge_2d(): not reached, see above).
                        terminatetetgen(2);
                    }
                }
            }
        }

        let s1 = self.orient3d_c(&u[0], &u[1], &v[0], &v[1]);
        if s1 < 0. {
            return false;
        }

        let s2 = self.orient3d_c(&u[1], &u[2], &v[0], &v[1]);
        if s2 < 0. {
            return false;
        }

        let s3 = self.orient3d_c(&u[2], &u[0], &v[0], &v[1]);
        if s3 < 0. {
            return false;
        }

        true // (level == 0) They are intersected.
    }

    /// tetgen.cxx:29839 (1.6.1). `split_tetrahedron()`: insert `param[0..3]` (located by a walk from the tet's
    /// barycentre, which must not cross a subface) by Bowyer-Watson, rejecting it if it encroaches upon a segment or
    /// subface (`-Y`: the boundary is not split then), lies too close to a vertex (insertion radius, unless `qflag`),
    /// or the tet is not in its cavity. `param[3]` is the tet's shortest edge, for the new point's insertion radius.
    pub fn split_tetrahedron(&mut self, splittet: &mut TriFace, param: &mut [Real; 6], qflag: i32, chkencflag: i32, ivf: &mut InsertVertexFlags) -> bool {
        let mut splitflag = false;

        self.insert_point_count += 1;
        if self.b.quiet == 0 && (self.b.refine_progress_ratio > 0.) {
            if self.insert_point_count >= self.report_refine_progress {
                eprintln!("  {} insertions, added {} points, {} tetrahedra in queue.", self.insert_point_count - self.last_insertion_count, self.points.items - self.last_point_count, self.tl[CHECK_TETS_LIST].len());
                self.last_point_count = self.points.items; // update it.
                self.last_insertion_count = self.insert_point_count;
                // The next report event
                self.report_refine_progress = (self.report_refine_progress as Real * (1. + self.b.refine_progress_ratio)) as i64;
            }
        }

        let newpt = self.makepoint(FREEVOLVERTEX);
        *self.pt_mut(newpt) = [param[0], param[1], param[2]];

        // Locate the new point. Starting from an interior point 'q' of the
        //   splittet. We perform a walk from q to the 'newpt', stop walking
        //   either we hit a subface or enter OUTSIDE.
        let mut searchtet = *splittet;
        ivf.iloc = OUTSIDE;
        //ivf.iloc = locate(newpt, &searchtet, 1); // 'chkencflag' = 1.
        ivf.iloc = self.locate_point_walk(newpt, &mut searchtet, 1); // 'chkencflag' = 1.

        if (ivf.iloc == ENCSUBFACE) || (ivf.iloc == OUTSIDE) {
            // The circumcenter 'c' is not visible from 'q' (the interior of the tet).
            self.pointdealloc(newpt); // Do not insert this vertex.

            ivf.iloc = FENSEDIN;
            return splitflag;
        } // if (ivf.iloc == (int) ENCSUBFACE)

        // Use Bowyer-Watson algorithm. Preserve subsegments and subfaces;
        ivf.bowywat = 3;
        ivf.lawson = 2;
        ivf.rejflag = 3; // Do check for encroached segments and subfaces.
        if self.b.metric != 0 {
            ivf.rejflag |= 4; // Reject it if it lies in some protecting balls.
        }
        ivf.chkencflag = chkencflag & !3; // chkencflag;
        ivf.sloc = 0;
        ivf.sbowywat = 0; // No use.
        ivf.splitbdflag = 0; // No use (its an interior vertex).
        ivf.validflag = 1;
        ivf.respectbdflag = 1;
        ivf.assignmeshsize = self.b.metric;

        // Mesh refinement options.
        ivf.refineflag = 1;
        ivf.refinetet = *splittet;
        // get the shortest edge length to the new point.
        ivf.smlenflag = self.useinsertradius;
        if qflag == 0 {
            // Avoid creating an unnecessarily short edge.
            ivf.check_insert_radius = self.useinsertradius;
        } else {
            ivf.check_insert_radius = 0;
        }
        ivf.parentpt = NULL; // init.

        if self.insertpoint(newpt, &mut searchtet, None, None, ivf) != 0 {
            // Vertex is inserted.
            self.st_volref_count += 1;
            if self.steinerleft > 0 {
                self.steinerleft -= 1;
            }
            if self.useinsertradius != 0 {
                // Save the shortest edge between: emin and ivf.smlen
                let mut rv: Real = 0.0; // ivf.smlen;
                if param[3] > 0.0 {
                    // The smallest edge length of this tet.
                    rv = if param[3] < ivf.smlen { param[3] } else { ivf.smlen };
                }
                self.setpointinsradius(newpt, rv); // ivf.smlen
                self.setpoint2ppt(newpt, ivf.parentpt);
                if ivf.smlen < self.smallest_insradius {
                    // ivf.smlen
                    self.smallest_insradius = ivf.smlen;
                }
            }
            if self.flipstack != NULL {
                let mut fc = FlipConstraints { chkencflag: chkencflag & !3, enqflag: 2, ..FlipConstraints::default() };
                self.lawsonflip3d(&mut fc);
            }

            if !self.bl[LATER_UNFLIP_QUEUE].is_empty() {
                self.bl[LATER_UNFLIP_QUEUE].clear();
            }

            return true;
        }

        // Point is not inserted.
        self.pointdealloc(newpt);

        if ivf.iloc == ENCSEGMENT {
            if self.b.nobisect == 0 {
                //if (!b->nobisect && qflag) { // no -Y
                // bakup the vertices of this tet.
                let bak_pts = self.tets[splittet.tet as usize].v;

                let ref_segment = (self.b.cdtrefine & 1) > 0;

                if ref_segment || qflag != 0 {
                    let mut i = 0;
                    while i < self.bl[ENCSEGLIST].len() {
                        let mut bf = self.bl[ENCSEGLIST][i];
                        if (bf.ss.sh == NULL) || (self.sorg(bf.ss) != bf.forg) || (self.sdest(bf.ss) != bf.fdest) {
                            i += 1;
                            continue; // Skip this segment.
                        }
                        let mut tmp_iloc: i32 = 0;
                        let split = self.split_segment(&mut bf.ss, NULL, param, qflag, chkencflag | 3, &mut tmp_iloc);
                        if i < self.bl[ENCSEGLIST].len() {
                            self.bl[ENCSEGLIST][i].ss = bf.ss;
                        }
                        if split {
                            // A Steienr point is inserted on a segment.
                            // Check if this tet is split as well.
                            if self.tet_split(*splittet, &bak_pts) {
                                splitflag = true; // The tet is split as well.
                            }
                            if splitflag {
                                break; // This tetrahedron is split.
                            }
                        }
                        i += 1;
                    } // i
                } // if (ref_segment ||qflag)
                self.bl[ENCSEGLIST].clear();
                // Some segments may need to be repaired.
                if self.badsubsegs.items() > 0 {
                    //repairencsegs(param, qflag, (chkencflag | 3)); // Queue new enroached subsegments and subfaces.
                    self.repairencsegs(param, 0, chkencflag | 3); // qflag = 0
                }
                // Some subfaces may need to be repaired.
                if self.badsubfacs.items() > 0 {
                    //repairencfacs(param, qflag, (chkencflag | 2)); // Queue new encroached subfaces.
                    self.repairencfacs(param, 0, chkencflag | 2); // qflag = 0
                    if !self.unsplit_subfaces.is_empty() {
                        self.unsplit_subfaces.clear(); // clear this list;
                    }
                }
                // Check if this tet is split as well.
                if self.tet_split(*splittet, &bak_pts) {
                    splitflag = true; // The tet is split as well.
                }
            } else {
                // if (!b->nobisect) { // no -Y
                self.bl[ENCSEGLIST].clear();
            }
        } else if ivf.iloc == ENCSUBFACE {
            if self.b.nobisect == 0 {
                //if (!b->nobisect && qflag) { // no -Y
                // bakup the vertices of this tet.
                let bak_pts = self.tets[splittet.tet as usize].v;

                let ref_subface = (self.b.cdtrefine & 2) > 0;

                if ref_subface || qflag != 0 {
                    // This rejected Steiner point may encroach upon more than one subfaces.
                    //   We split the one which contains the projection of this rejected
                    //   Steiner point. Moreover, there may be many subfaces.
                    let scount = 0;

                    // Clean the bad radius-edge ratio, so split_subface() knows that
                    //   the split of this subface is due to a rejected tet ccenter.
                    param[4] = 0.0;
                    if scount == 0 {
                        // Not such subface is found! This can happen due to the existence
                        //   of small angles and non-Delaunay elements.
                        // Select an encroached subface and split it.
                        let mut i = 0;
                        while i < self.bl[ENCSHLIST].len() {
                            let mut bface = self.bl[ENCSHLIST][i];
                            if (bface.ss.sh == NULL) || (self.sorg(bface.ss) != bface.forg) || (self.sdest(bface.ss) != bface.fdest) || (self.sapex(bface.ss) != bface.fapex) {
                                i += 1;
                                continue;
                            }
                            //if (get_subface_ccent(&(bface->ss), ccent)) {
                            let mut tmp_iloc: i32 = 0;
                            let cent = [bface.cent[0], bface.cent[1], bface.cent[2]];
                            let _ = self.split_subface(&mut bface.ss, NULL, &cent, param, qflag, chkencflag | 2, &mut tmp_iloc);
                            if i < self.bl[ENCSHLIST].len() {
                                self.bl[ENCSHLIST][i].ss = bface.ss;
                            }
                            // (On failure with FENSEDIN and qflag TetGen does nothing; its retry at the barycentre is
                            //   commented out.)
                            // Check if this tet is split as well.
                            if self.tet_split(*splittet, &bak_pts) {
                                splitflag = true; // The tet is split as well.
                            }
                            if splitflag {
                                break; // This tetrahedron is split.
                            }
                            i += 1;
                        }
                    } // if (scount == 0)
                } // if (ref_subface)

                self.bl[ENCSHLIST].clear(); // Clear the list.
                // Some subfaces may need to be repaired.
                if self.badsubfacs.items() > 0 {
                    //repairencfacs(param, qflag, (chkencflag | 2)); // Queue new encroached subfaces.
                    self.repairencfacs(param, 0, chkencflag | 2); // qflag = 0
                    if !self.unsplit_subfaces.is_empty() {
                        self.unsplit_subfaces.clear(); // clear this list.
                    }
                }
                // Check if this tet is split as well.
                if self.tet_split(*splittet, &bak_pts) {
                    splitflag = true; // The tet is split as well.
                }
            } else {
                // if (!b->nobisect)
                self.bl[ENCSHLIST].clear();
            }
        }

        splitflag
    }

    /// Whether the tet `t` no longer exists with the vertices `bak` (TetGen: `(splittet->tet == NULL) ||
    /// (splittet->tet[4] == NULL)` or other vertices).
    fn tet_split(&self, t: TriFace, bak: &[Point; 4]) -> bool {
        if t.tet == NULL || self.tets[t.tet as usize].v[0] == NULL { true } else { self.tets[t.tet as usize].v != *bak }
    }

    /// tetgen.cxx:30129 (1.6.1). `repairbadtets()`: split the tets queued in `check_tets_list` (and those that new
    /// ones push into `badtetrahedrons`), picked at random with C `rand()`; a bad tet that cannot be split goes to
    /// `unsplit_badtets` if it is too large (`qflag`) or its radius-edge ratio exceeds `queratio`.
    pub fn repairbadtets(&mut self, queratio: Real, chkencflag: i32) {
        let mut param = [0.0; 6];
        let mut qflag: i32 = 0;

        while (self.badtetrahedrons.items() > 0) || !self.tl[CHECK_TETS_LIST].is_empty() {
            if self.badtetrahedrons.items() > 0 {
                self.badtetrahedrons.traversalinit();
                let mut bface = self.badtetrahedrons.traverse();
                while bface != 0 {
                    let t = self.badtetrahedrons[bface];
                    self.tl[CHECK_TETS_LIST].push(t);
                    bface = self.badtetrahedrons.traverse();
                }
                self.badtetrahedrons.restart();
            }

            // Stop if we have used the desried number of Steiner points.
            if self.steinerleft == 0 {
                break;
            }
            // Stop if the desried number of tetrahedra is reached.
            if (self.elem_limit > 0) && ((self.tetrahedrons.items - self.hullsize) > self.elem_limit) {
                break;
            }

            // Randomly select a tet to split.
            let n = self.tl[CHECK_TETS_LIST].len() as i64;
            let i = (self.rand() as i64 % n) as usize;
            // Fill the current position by the last tet in the list.
            let mut checktet = self.tl[CHECK_TETS_LIST].swap_remove(i);

            if !self.isdeadtet(checktet) {
                if self.marktest2ed(checktet) {
                    self.unmarktest2(checktet);
                    //if (check_tetrahedron(&checktet, param, qflag)) {
                    if self.checktet4split(&mut checktet, &mut param, &mut qflag) {
                        let mut ivf = InsertVertexFlags::default();
                        let splitflag = self.split_tetrahedron(&mut checktet, &mut param, qflag, chkencflag, &mut ivf);
                        if !splitflag {
                            if qflag != 0 || (param[4] > queratio) {
                                // radius-edge ratio
                                let mut bt = BadFace::default();
                                bt.tt = checktet;
                                bt.forg = self.org(checktet);
                                bt.fdest = self.dest(checktet);
                                bt.fapex = self.apex(checktet);
                                bt.foppo = self.oppo(checktet);
                                bt.cent = param;
                                bt.key = qflag as Real;
                                self.unsplit_badtets.push(bt);
                            }
                        }
                    }
                }
            } // if (!isdeadtet(checktet)) {
        } // while ((badtetrahedrons->items > 0) || (check_tets_list->objects > 0))

        if !self.tl[CHECK_TETS_LIST].is_empty() {
            if self.steinerleft == 0 {
                if self.b.verbose != 0 {
                    eprintln!("The desired number of Steiner points is reached.");
                }
            } else if self.elem_limit > 0 {
                if self.b.verbose != 0 {
                    eprintln!("The desired number {} of elements is reached.", self.elem_limit);
                }
            }
            // Unmark all unchecked tetrahedra.
            for i in 0..self.tl[CHECK_TETS_LIST].len() {
                let quetet = self.tl[CHECK_TETS_LIST][i];
                if !self.isdeadtet(quetet) {
                    self.unmarktest2(quetet);
                }
            }
            self.tl[CHECK_TETS_LIST].clear();
        }
    }

    /// tetgen.cxx:30224 (1.6.1). `delaunayrefinement()`: Delaunay refinement. The port always uses `-Y`, so the
    /// segments and subfaces are never split (TetGen skips their refinement and the segment and facet maps); only
    /// bad tets are, by `repairbadtets()` (up to three rounds, retrying the unsplit ones at their barycentres).
    pub fn delaunayrefinement(&mut self) {
        let mut checktet = TriFace::default();
        let mut steinercount: i64;
        let mut param = [0.0; 6];
        let mut qflag: i32;
        let chkencflag: i32;

        let mut bak_segref_count: i64;
        let mut bak_facref_count: i64;
        let mut bak_volref_count: i64;

        if self.b.quiet == 0 {
            eprintln!("Refining mesh...");
        }

        if self.b.minratio > 0. {
            self.minratio_ang = (1. / (2. * self.b.minratio)).asin();
        }

        if self.b.verbose != 0 {
            if self.b.minratio > 0. {
                eprintln!("  Min radius-edge ratio = {} ({} degree).", fmt_g(self.b.minratio, 6), fmt_g(self.minratio_ang / PI * 180.0, 6));
            }
            if self.b.mindihedral > 0. {
                eprintln!("  Min dihedral   angle  = {}.", fmt_g(self.b.mindihedral, 6));
            }
            if self.b.fixedvolume != 0 {
                eprintln!("  Max tet volume  = {}.", fmt_g(self.b.maxvolume, 6));
            }
        }

        // Used in locate_point_on_surface();
        self.cos_facet_separate_ang_tol = (self.b.facet_separate_ang_tol / 180. * PI).cos(); // -p/#
        // Used in function is_collinear_at(mid, left, right);
        self.cos_collinear_ang_tol = (self.b.collinear_ang_tol / 180. * PI).cos(); // -p///#

        // The cosine value of the min dihedral angle (-q/#) for tetrahedra.
        self.cosmindihed = (self.b.mindihedral / 180.0 * PI).cos(); // -q/#
        self.cos_segment_enc_angle = (self.b.segment_enc_angle / 180. * PI).cos(); // -q//#
        self.cos_facet_enc_dihed_angle = (self.b.facet_enc_dihed_angle / 180. * PI).cos(); // -q///#

        // (qrefinelist = b->refine || in->refine_elem_list != NULL: -r is not ported.)

        self.steinerleft = self.b.steinerleft as i64; // Upperbound of # Steiner points (by -S#).
        if self.steinerleft > 0 {
            // Check if we've already used up the given number of Steiner points.
            steinercount = self.st_segref_count + self.st_facref_count + self.st_volref_count;
            if steinercount < self.steinerleft {
                self.steinerleft -= steinercount;
            } else {
                if self.b.quiet == 0 {
                    eprintln!("\nWarning:  The desired number of Steiner points ({}) has reached.\n", self.b.steinerleft);
                }
                return; // No more Steiner points.
            }
        }

        // (-r#, elem_growth_ratio: not ported.)

        if self.b.refine_progress_ratio > 0. {
            // -r/# default is 0.333
            self.insert_point_count = 0;
            self.last_insertion_count = 0;
            self.last_point_count = self.points.items;
            self.report_refine_progress = (self.points.items as Real * (1. + self.b.refine_progress_ratio)) as i64;
        }

        if self.b.nobisect == 0 {
            // no -Y.
            if self.segmentendpointslist.is_empty() {
                self.makesegmentendpointsmap(); // create ridge_vertex-to-segment map.
            }
            self.create_segment_info_list();
            self.makefacetverticesmap(); // create ridge_vertex-to-facet map.
            self.create_segment_facet_map(); // vreate segment-to-facet map.
        }

        // Begin of memory allocation ===============================================
        // Initialize the pools and priority queues.
        self.badsubsegs = ItemPool::default();
        self.badsubfacs = ItemPool::default();
        self.badtetrahedrons = ItemPool::default();
        self.badtetrahedrons_on = true;
        self.tl[CHECK_TETS_LIST].clear();
        self.unsplit_badtets.clear();
        self.split_segments_pool = ItemPool::default();
        self.split_subfaces_pool = ItemPool::default();
        self.unsplit_segments.clear();
        self.unsplit_subfaces.clear();
        self.stack_enc_segments = NULL;
        self.stack_enc_subfaces = NULL;
        for i in 0..64 {
            self.queuefront[i] = NULL;
        }
        self.firstnonemptyq = -1;
        self.recentq = -1;
        self.bl[ENCSEGLIST].clear();
        self.bl[ENCSHLIST].clear();
        // End of memory allocation =================================================

        let mut force_quit_refinement = false;

        if self.steinerleft == 0 {
            force_quit_refinement = true;
        } else if self.elem_limit > 0 {
            if (self.tetrahedrons.items - self.hullsize) > self.elem_limit {
                force_quit_refinement = true;
            }
        }

        if self.b.nobisect == 0 {
            // no -Y
            let ref_segment = (self.b.cdtrefine & 1) > 0; // -D1, -D3, -D5, or -D7
            let qrefinelist = self.b.refine != 0; // (|| in->refine_elem_list != NULL: not ported)

            if (ref_segment || qrefinelist) && !force_quit_refinement {
                if self.b.verbose != 0 {
                    eprintln!("  Splitting encroached subsegments.");
                }

                let chkencflag = 1; // Only check encroaching subsegments.
                steinercount = self.points.items;

                // Add all segments into the pool.
                let mut checkseg = Face::default();
                self.subsegs.traversalinit();
                checkseg.sh = self.shellfacetraverse(SUBSEGS);
                while checkseg.sh != NULL {
                    //enqueuesubface(badsubsegs, &checkseg);
                    let mut encpt: Point = NULL;
                    if self.check_enc_segment(&checkseg, &mut encpt) {
                        let bf = self.split_segments_pool.alloc();
                        let (forg, fdest) = (self.sorg(checkseg), self.sdest(checkseg));
                        let next = self.stack_enc_segments;
                        let b = &mut self.split_segments_pool[bf];
                        b.ss = checkseg;
                        b.forg = forg;
                        b.fdest = fdest;
                        b.noppo = encpt;
                        // Push it into stack.
                        b.nextitem = next;
                        self.stack_enc_segments = bf;
                    }
                    checkseg.sh = self.shellfacetraverse(SUBSEGS);
                }

                // Split all encroached segments.
                for i in 0..6 {
                    param[i] = 0.0;
                }
                let qflag = 0;

                self.repairencsegs(&mut param, qflag, chkencflag);

                if self.b.verbose != 0 {
                    eprintln!("  Added {} Steiner points.", self.points.items - steinercount);
                }

                if !self.bl[LATER_UNFLIP_QUEUE].is_empty() {
                    self.bl[LATER_UNFLIP_QUEUE].clear();
                }
            } // if (ref_segment)

            if self.steinerleft == 0 {
                force_quit_refinement = true;
            } else if self.elem_limit > 0 {
                if (self.tetrahedrons.items - self.hullsize) > self.elem_limit {
                    force_quit_refinement = true;
                }
            }

            let ref_surface = (self.b.cdtrefine & 2) > 0; // -D2, -D3, -D6, or -D7

            let bak_minratio = self.b.minratio;

            if ref_surface && !force_quit_refinement {
                //if (ref_surface || qrefinelist) {
                if self.b.verbose != 0 {
                    eprintln!("  Splitting encroached and bad quality subfaces.");
                }

                let chkencflag = 2; // only check encroaching subfaces.
                steinercount = self.points.items;
                bak_segref_count = self.st_segref_count;
                bak_facref_count = self.st_facref_count;

                // Add all subfaces into the pool.
                let mut ccent = [0.0; 3];
                let mut radius: Real = 0.0;
                let mut encpt: Point;

                // (The face keeps the version check_subface() gives it from one subface to the next, as in TetGen.)
                let mut checksh = Face::default();
                self.subfaces.traversalinit();
                checksh.sh = self.shellfacetraverse(SUBFACES);
                while checksh.sh != NULL {
                    //enqueuesubface(badsubfacs, &checksh);
                    if self.get_subface_ccent(&checksh, &mut ccent) {
                        encpt = NULL;
                        for i in 3..6 {
                            param[i] = 0.0;
                        }
                        if qrefinelist {
                            // Refine an existing mesh, only check triangle quality.
                            radius = distance(&self.pt(self.sorg(checksh)), &ccent);
                            if self.check_subface(&mut checksh, &ccent, radius, &mut param) {
                                self.enqueue_subface(&checksh, NULL, &ccent, &param);
                            }
                        } else {
                            if self.check_enc_subface(&checksh, &mut encpt, &ccent, &mut radius) {
                                self.enqueue_subface(&checksh, encpt, &ccent, &param);
                            } else {
                                if self.check_subface(&mut checksh, &ccent, radius, &mut param) {
                                    self.enqueue_subface(&checksh, NULL, &ccent, &param);
                                }
                            }
                        }
                    } else {
                        // This is a degenerated input triangle.
                        terminatetetgen(2); // report a bug.
                    }
                    checksh.sh = self.shellfacetraverse(SUBFACES);
                }

                // check_enc_subface() may find some non-Delaunay faces.
                if self.flippool.items() > 0 {
                    let mut fc = FlipConstraints { chkencflag, enqflag: 2, ..FlipConstraints::default() };
                    self.lawsonflip3d(&mut fc);
                }

                for i in 0..6 {
                    param[i] = 0.0;
                }
                let qflag = 0;

                // Split all encroached subfaces.
                let maxiter = 1;

                for iter in 0..maxiter {
                    if self.b.verbose > 1 {
                        eprintln!("  iter = {}", iter + 1);
                    }
                    let iter_steinercount = self.points.items;
                    let iter_segref_count = self.st_segref_count;
                    let iter_facref_count = self.st_facref_count;

                    self.repairencfacs(&mut param, qflag, chkencflag);

                    if self.b.verbose > 1 {
                        eprintln!("  Added {} ({},{}) Steiner points.", self.points.items - iter_steinercount, self.st_segref_count - iter_segref_count, self.st_facref_count - iter_facref_count);
                    }

                    if !self.unsplit_subfaces.is_empty() {
                        self.unsplit_subfaces.clear();
                    } else {
                        break; // no unsplit subfaces.
                    } // if (unsplit_subfaces->objects > 0)
                } // iter

                if self.b.verbose != 0 {
                    eprintln!("  Added {} ({},{}) Steiner points.", self.points.items - steinercount, self.st_segref_count - bak_segref_count, self.st_facref_count - bak_facref_count);
                }

                if self.badsubfacs.items() > 0 {
                    // Clean this pool.
                    self.clean_badsh_pool(BADSUBFACS);
                }

                if !self.bl[LATER_UNFLIP_QUEUE].is_empty() {
                    self.bl[LATER_UNFLIP_QUEUE].clear();
                }
            } // if (ref_subface || qrefinelist)

            self.b.minratio = bak_minratio;
            self.minratio_ang = (1. / (2. * self.b.minratio)).asin();
        } // if (!b->nobisect)

        // (with -r and an .elem file: not ported.)

        if self.steinerleft == 0 {
            force_quit_refinement = true;
        } else if self.elem_limit > 0 {
            if (self.tetrahedrons.items - self.hullsize) > self.elem_limit {
                force_quit_refinement = true;
            }
        }

        if ((self.b.cdtrefine & 4) > 0) && !force_quit_refinement {
            // -D4, -D5, or -D7
            // Begin of adding Steiner points in volume ===============================

            // A Steiner point can be added only if it does not encroach upon any
            //   boundary segment or subface.
            if self.b.verbose != 0 {
                eprintln!("  Splitting bad quality tets.");
            }

            for i in 0..6 {
                param[i] = 0.0;
            }

            // Add all tetrahedra (no hull tets) into the pool.
            self.tetrahedrons.traversalinit();
            checktet.tet = self.tetrahedrontraverse();
            while checktet.tet != NULL {
                self.marktest2(checktet);
                self.tl[CHECK_TETS_LIST].push(checktet);
                checktet.tet = self.tetrahedrontraverse();
            }

            chkencflag = 4; // Check bad tetrahedra.

            let mut queratio = if self.b.minratio > 2. { self.b.minratio } else { 2.0 };
            queratio *= 2.0; // queratio; // increase this value.

            let maxiter = 3;

            for iter in 0..maxiter {
                steinercount = self.points.items;
                bak_segref_count = self.st_segref_count;
                bak_facref_count = self.st_facref_count;
                bak_volref_count = self.st_volref_count;

                if self.b.verbose > 1 {
                    eprintln!("    iter = {}: queratio = {}", iter + 1, fmt_g(queratio, 6));
                }

                // Split all bad quality tetrahedra.
                self.repairbadtets(queratio, chkencflag);

                if self.b.verbose != 0 {
                    eprintln!("  Added {} ({},{},{}) Steiner points.", self.points.items - steinercount, self.st_segref_count - bak_segref_count, self.st_facref_count - bak_facref_count, self.st_volref_count - bak_volref_count);
                }

                if !self.bl[LATER_UNFLIP_QUEUE].is_empty() {
                    self.bl[LATER_UNFLIP_QUEUE].clear();
                }

                if self.unsplit_badtets.is_empty() {
                    break;
                }

                // Split unsplit tetrahedra
                let mut splitcount: i64 = 0;

                for i in 0..self.unsplit_badtets.len() {
                    let bt = self.unsplit_badtets[i];
                    if (bt.tt.tet != NULL) && (self.org(bt.tt) == bt.forg) && (self.dest(bt.tt) == bt.fdest) && (self.apex(bt.tt) == bt.fapex) && (self.oppo(bt.tt) == bt.foppo) {
                        if self.steinerleft == 0 {
                            break;
                        }
                        if self.elem_limit > 0 {
                            if (self.tetrahedrons.items - self.hullsize) > self.elem_limit {
                                break;
                            }
                        }

                        // (Count a live tet: badtetcount, unused.)
                        let mut ivf = InsertVertexFlags::default();
                        qflag = bt.key as i32;
                        let ppt = self.t(bt.tt.tet).v;
                        let (p0, p1, p2, p3) = (self.pt(ppt[0]), self.pt(ppt[1]), self.pt(ppt[2]), self.pt(ppt[3]));
                        for j in 0..3 {
                            param[j] = (p0[j] + p1[j] + p2[j] + p3[j]) / 4.0;
                        }
                        for j in 3..6 {
                            param[j] = bt.cent[j];
                        }
                        let mut tt = bt.tt;
                        if self.split_tetrahedron(&mut tt, &mut param, qflag, chkencflag, &mut ivf) {
                            splitcount += 1;
                        }
                        if self.badtetrahedrons.items() > 0 {
                            // Push new bad quality tetrahedron into queue.
                            self.badtetrahedrons.traversalinit();
                            let mut bface = self.badtetrahedrons.traverse();
                            while bface != 0 {
                                let t = self.badtetrahedrons[bface];
                                self.tl[CHECK_TETS_LIST].push(t);
                                bface = self.badtetrahedrons.traverse();
                            }
                            self.badtetrahedrons.restart();
                        }
                    }
                } // i
                self.unsplit_badtets.clear();

                if splitcount == 0 {
                    break;
                }
            } // iter

            if !self.tl[CHECK_TETS_LIST].is_empty() {
                // Unmark all unchecked tetrahedra.
                for i in 0..self.tl[CHECK_TETS_LIST].len() {
                    let quetet = self.tl[CHECK_TETS_LIST][i];
                    if !self.isdeadtet(quetet) {
                        self.unmarktest2(quetet);
                    }
                }
                self.tl[CHECK_TETS_LIST].clear();
            }

            // End of adding Steiner points in volume =================================
        } // if ((b->cdtrefine & 4) > 0) {

        self.bl[ENCSEGLIST].clear();
        self.bl[ENCSHLIST].clear();

        self.badsubsegs = ItemPool::default();
        self.badsubfacs = ItemPool::default();
        self.badtetrahedrons = ItemPool::default();
        self.badtetrahedrons_on = false;
        self.tl[CHECK_TETS_LIST].clear();
        self.unsplit_badtets.clear();
    }
}

/// `gr_point` (tetgen.cxx:26579, 1.6.1): a field point of `insert_field_points()`.
#[derive(Clone, Copy, Debug)]
struct GrPoint {
    offct: [Real; 3],
    gr_len: Real,
    /// for point location
    adjpt: Point,
}
