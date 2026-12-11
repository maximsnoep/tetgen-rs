//! Surface triangulation (tetgen.cxx, `surface_cxx`).
//!
//! Port of TetGen 1.6.1 by Hang Si (WIAS Berlin). AGPL-3.0-or-later.

use crate::mesh::*;
use crate::refine::{BADSUBFACS, BADSUBSEGS};

impl TetgenMesh {
    /// tetgen.cxx:4598 (1.6.1). `idx2verlist` gets `points.items + 1` entries.
    ///
    /// Create a map from index to vertices. The first vertex is saved in
    /// `idx2verlist[in->firstnumber]`.
    pub fn makeindex2pointmap(&mut self, idx2verlist: &mut Vec<Point>) {
        if self.b.verbose > 1 {
            eprintln!("  Constructing mapping from indices to points.");
        }

        *idx2verlist = vec![NULL; (self.points.items + 1) as usize];

        self.points.traversalinit();
        let mut pointloop = self.pointtraverse();
        let mut idx = self.inp.firstnumber;
        while pointloop != NULL {
            idx2verlist[idx as usize] = pointloop;
            idx += 1;
            pointloop = self.pointtraverse();
        }
    }

    /// tetgen.cxx:4632 (1.6.1)
    ///
    /// Create a map from vertex to subfaces incident at it. All subfaces incident at the i-th
    /// vertex are `facperverlist[j]`, `idx2faclist[i] <= j < idx2faclist[i + 1]`; each has the
    /// vertex as its origin.
    pub fn makepoint2submap(&mut self, pool: ShPool, idx2faclist: &mut Vec<i32>, facperverlist: &mut Vec<Face>) {
        let mut shloop = Face::default();
        let mut i: i64;
        let mut j: i32;
        let mut k: i32;

        if self.b.verbose > 1 {
            eprintln!("  Making a map from points to subfaces.");
        }

        // Initialize 'idx2faclist'.
        *idx2faclist = vec![0; (self.points.items + 1) as usize];

        // Loop all subfaces, counter the number of subfaces incident at a vertex.
        self.shpool(pool).traversalinit();
        shloop.sh = self.shellfacetraverse(pool);
        while shloop.sh != NULL {
            // Increment the number of incident subfaces for each vertex.
            let v = self.s(shloop.sh).v;
            j = self.pointmark(v[0]) - self.inp.firstnumber;
            idx2faclist[j as usize] += 1;
            j = self.pointmark(v[1]) - self.inp.firstnumber;
            idx2faclist[j as usize] += 1;
            // Skip the third corner if it is a segment.
            if v[2] != NULL {
                j = self.pointmark(v[2]) - self.inp.firstnumber;
                idx2faclist[j as usize] += 1;
            }
            shloop.sh = self.shellfacetraverse(pool);
        }

        // Calculate the total length of array 'facperverlist'.
        j = idx2faclist[0];
        idx2faclist[0] = 0; // Array starts from 0 element.
        i = 0;
        while i < self.points.items {
            k = idx2faclist[(i + 1) as usize];
            idx2faclist[(i + 1) as usize] = idx2faclist[i as usize] + j;
            j = k;
            i += 1;
        }

        // The total length is in the last unit of idx2faclist.
        *facperverlist = vec![Face::default(); idx2faclist[i as usize] as usize];

        // Loop all subfaces again, remember the subfaces at each vertex.
        self.shpool(pool).traversalinit();
        shloop.sh = self.shellfacetraverse(pool);
        while shloop.sh != NULL {
            let v = self.s(shloop.sh).v;
            j = self.pointmark(v[0]) - self.inp.firstnumber;
            shloop.shver = 0; // save the origin.
            facperverlist[idx2faclist[j as usize] as usize] = shloop;
            idx2faclist[j as usize] += 1;
            // Is it a subface or a subsegment?
            if v[2] != NULL {
                j = self.pointmark(v[1]) - self.inp.firstnumber;
                shloop.shver = 2; // save the origin.
                facperverlist[idx2faclist[j as usize] as usize] = shloop;
                idx2faclist[j as usize] += 1;
                j = self.pointmark(v[2]) - self.inp.firstnumber;
                shloop.shver = 4; // save the origin.
                facperverlist[idx2faclist[j as usize] as usize] = shloop;
                idx2faclist[j as usize] += 1;
            } else {
                j = self.pointmark(v[1]) - self.inp.firstnumber;
                shloop.shver = 1; // save the origin.
                facperverlist[idx2faclist[j as usize] as usize] = shloop;
                idx2faclist[j as usize] += 1;
            }
            shloop.sh = self.shellfacetraverse(pool);
        }

        // Contents in 'idx2faclist' are shifted, now shift them back.
        i = self.points.items - 1;
        while i >= 0 {
            idx2faclist[(i + 1) as usize] = idx2faclist[i as usize];
            i -= 1;
        }
        idx2faclist[0] = 0;
    }

    /// tetgen.cxx:12384 (1.6.1). TetGen always pushes onto the member `flipstack`.
    pub fn flipshpush(&mut self, flipedge: &Face) {
        let newflipface = self.flippool.alloc();
        let forg = self.sorg(*flipedge);
        let fdest = self.sdest(*flipedge);
        let nextitem = self.flipstack;
        let f = &mut self.flippool[newflipface];
        f.ss = *flipedge;
        f.forg = forg;
        f.fdest = fdest;
        f.nextitem = nextitem;
        self.flipstack = newflipface;
    }

    /// tetgen.cxx:12406 (1.6.1). `flipfaces` has 2 entries.
    ///
    /// Perform a 2-to-2 flip in surface mesh. On input, `flipfaces` are `[a,b,c]` and `[b,a,d]`.
    /// On output, they are `[c,d,b]` and `[d,c,a]`: edge `[a,b]` is replaced by edge `[c,d]`.
    pub fn flip22(&mut self, flipfaces: &mut [Face], flipflag: i32, chkencflag: i32) {
        let mut bdedges = [Face::default(); 4];
        let mut outfaces = [Face::default(); 4];
        let mut infaces = [Face::default(); 4];
        let mut bdsegs = [Face::default(); 4];
        let mut checkface: Face;

        let pa = self.sorg(flipfaces[0]);
        let pb = self.sdest(flipfaces[0]);
        let pc = self.sapex(flipfaces[0]);
        let pd = self.sapex(flipfaces[1]);

        if self.sorg(flipfaces[1]) != pb {
            sesymself(&mut flipfaces[1]);
        }

        self.flip22count += 1;

        // Collect the four boundary edges.
        bdedges[0] = senext(flipfaces[0]);
        bdedges[1] = senext2(flipfaces[0]);
        bdedges[2] = senext(flipfaces[1]);
        bdedges[3] = senext2(flipfaces[1]);

        // Collect outer boundary faces.
        for i in 0..4 {
            outfaces[i] = self.spivot(bdedges[i]);
            infaces[i] = outfaces[i];
            bdsegs[i] = self.sspivot(bdedges[i]);
            if outfaces[i].sh != NULL {
                if self.isshsubseg(bdedges[i]) {
                    checkface = self.spivot(infaces[i]);
                    while checkface.sh != bdedges[i].sh {
                        infaces[i] = checkface;
                        checkface = self.spivot(infaces[i]);
                    }
                }
            }
        }

        // The flags set in these two subfaces do not change.
        // Shellmark does not change.
        // area constraint does not change.

        // Transform [a,b,c] -> [c,d,b].
        self.setshvertices(flipfaces[0], pc, pd, pb);
        // Transform [b,a,d] -> [d,c,a].
        self.setshvertices(flipfaces[1], pd, pc, pa);

        // Update the point-to-subface map.
        if self.pointtype(pa) == FREEFACETVERTEX {
            self.setpoint2sh(pa, sencode(flipfaces[1]));
        }
        if self.pointtype(pb) == FREEFACETVERTEX {
            self.setpoint2sh(pb, sencode(flipfaces[0]));
        }
        if self.pointtype(pc) == FREEFACETVERTEX {
            self.setpoint2sh(pc, sencode(flipfaces[0]));
        }
        if self.pointtype(pd) == FREEFACETVERTEX {
            self.setpoint2sh(pd, sencode(flipfaces[0]));
        }

        // Reconnect boundary edges to outer boundary faces.
        for i in 0..4 {
            let k = (3 + i) % 4;
            if outfaces[k].sh != NULL {
                // Make sure that the subface has the ori as the segment.
                if bdsegs[k].sh != NULL {
                    bdsegs[k].shver = 0;
                    if self.sorg(bdedges[i]) != self.sorg(bdsegs[k]) {
                        sesymself(&mut bdedges[i]);
                    }
                }
                self.sbond1(bdedges[i], outfaces[k]);
                self.sbond1(infaces[k], bdedges[i]);
            } else {
                self.sdissolve(bdedges[i]);
            }
            if bdsegs[k].sh != NULL {
                self.ssbond(bdedges[i], bdsegs[k]);
                if (chkencflag & 1) != 0 {
                    // Queue this segment for encroaching check.
                    self.enqueuesubface(BADSUBSEGS, &bdsegs[k]);
                }
            } else {
                self.ssdissolve(bdedges[i]);
            }
        }

        if (chkencflag & 2) != 0 {
            // Queue the flipped subfaces for quality/encroaching checks.
            for i in 0..2 {
                let f = flipfaces[i];
                self.enqueuesubface(BADSUBFACS, &f);
            }
        }

        self.recentsh = flipfaces[0];

        if flipflag != 0 {
            // Put the boundary edges into flip stack.
            for i in 0..4 {
                self.flipshpush(&bdedges[i]);
            }
        }
    }

    /// tetgen.cxx:12528 (1.6.1). `flipfaces` has 3 entries.
    ///
    /// Remove a vertex by transforming 3-to-1 subfaces. On input, the first three faces are
    /// `[p,a,b]`, `[p,b,c]`, `[p,c,a]`; the new face `[a,b,c]` is returned in `flipfaces[3]` (so the
    /// slice must have at least 4 entries). The old subfaces are not deleted here.
    pub fn flip31(&mut self, flipfaces: &mut [Face], flipflag: i32) {
        let mut bdedges = [Face::default(); 3];
        let mut outfaces = [Face::default(); 3];
        let mut infaces = [Face::default(); 3];
        let mut bdsegs = [Face::default(); 3];
        let mut checkface: Face;

        let pa = self.sdest(flipfaces[0]);
        let pb = self.sdest(flipfaces[1]);
        let pc = self.sdest(flipfaces[2]);

        self.flip31count += 1;

        // Collect all infos at the three boundary edges.
        for i in 0..3 {
            bdedges[i] = senext(flipfaces[i]);
            outfaces[i] = self.spivot(bdedges[i]);
            infaces[i] = outfaces[i];
            bdsegs[i] = self.sspivot(bdedges[i]);
            if outfaces[i].sh != NULL {
                if self.isshsubseg(bdedges[i]) {
                    checkface = self.spivot(infaces[i]);
                    while checkface.sh != bdedges[i].sh {
                        infaces[i] = checkface;
                        checkface = self.spivot(infaces[i]);
                    }
                }
            }
        } // i

        // Create a new subface.
        flipfaces[3] = self.makeshellface(SUBFACES);
        self.setshvertices(flipfaces[3], pa, pb, pc);
        let mark = self.shellmark(flipfaces[0]);
        self.setshellmark(flipfaces[3], mark);
        if self.checkconstraints != 0 {
            let area = self.areabound(flipfaces[0]);
            self.setareabound(flipfaces[3], area);
        }
        if self.useinsertradius != 0 {
            let idx = self.getfacetindex(flipfaces[0]);
            self.setfacetindex(flipfaces[3], idx);
        }

        // Update the point-to-subface map.
        if self.pointtype(pa) == FREEFACETVERTEX {
            self.setpoint2sh(pa, sencode(flipfaces[3]));
        }
        if self.pointtype(pb) == FREEFACETVERTEX {
            self.setpoint2sh(pb, sencode(flipfaces[3]));
        }
        if self.pointtype(pc) == FREEFACETVERTEX {
            self.setpoint2sh(pc, sencode(flipfaces[3]));
        }

        // Update the three new boundary edges.
        bdedges[0] = flipfaces[3]; // [a,b]
        bdedges[1] = senext(flipfaces[3]); // [b,c]
        bdedges[2] = senext2(flipfaces[3]); // [c,a]

        // Reconnect boundary edges to outer boundary faces.
        for i in 0..3 {
            if outfaces[i].sh != NULL {
                // Make sure that the subface has the ori as the segment.
                if bdsegs[i].sh != NULL {
                    bdsegs[i].shver = 0;
                    if self.sorg(bdedges[i]) != self.sorg(bdsegs[i]) {
                        sesymself(&mut bdedges[i]);
                    }
                }
                self.sbond1(bdedges[i], outfaces[i]);
                self.sbond1(infaces[i], bdedges[i]);
            }
            if bdsegs[i].sh != NULL {
                self.ssbond(bdedges[i], bdsegs[i]);
            }
        }

        self.recentsh = flipfaces[3];

        if flipflag != 0 {
            // Put the boundary edges into flip stack.
            for i in 0..3 {
                self.flipshpush(&bdedges[i]);
            }
        }
    }

    /// tetgen.cxx:12621 (1.6.1)
    ///
    /// Flip non-locally Delaunay edges.
    pub fn lawsonflip(&mut self) -> i64 {
        let mut flipfaces = [Face::default(); 2];
        let mut pa: Point;
        let mut pb: Point;
        let mut pc: Point;
        let mut pd: Point;
        let mut sign: Real;
        let mut flipcount: i64 = 0;

        if self.b.verbose > 2 {
            eprintln!("      Lawson flip {} edges.", self.flippool.items());
        }

        while self.flipstack != 0 {
            // Pop an edge from the stack.
            let popface = self.flipstack;
            flipfaces[0] = self.flippool[popface].ss;
            pa = self.flippool[popface].forg;
            pb = self.flippool[popface].fdest;
            self.flipstack = self.flippool[popface].nextitem; // The next top item in stack.
            self.flippool.dealloc(popface);

            // Skip it if it is dead.
            if self.s(flipfaces[0].sh).v[0] == NULL {
                continue;
            }
            // Skip it if it is not the same edge as we saved.
            if (self.sorg(flipfaces[0]) != pa) || (self.sdest(flipfaces[0]) != pb) {
                continue;
            }
            // Skip it if it is a subsegment.
            if self.isshsubseg(flipfaces[0]) {
                continue;
            }

            // Get the adjacent face.
            flipfaces[1] = self.spivot(flipfaces[0]);
            if flipfaces[1].sh == NULL {
                continue; // Skip a hull edge.
            }
            pc = self.sapex(flipfaces[0]);
            pd = self.sapex(flipfaces[1]);

            sign = self.incircle3d(pa, pb, pc, pd);

            if sign < 0.0 {
                // It is non-locally Delaunay. Flip it.
                self.flip22(&mut flipfaces, 1, 0);
                flipcount += 1;
            }
        }

        if self.b.verbose > 2 {
            eprintln!("      Performed {} flips.", flipcount);
        }

        flipcount
    }

    /// tetgen.cxx:12703 (1.6.1)
    ///
    /// Insert a vertex into a triangulation of a facet. On return, `caveshlist` contains the old
    /// subfaces in C(p), `caveshbdlist` the boundary edges of C(p) (bonded to the new subfaces).
    /// If the new point lies on a segment, `cavesegshlist` returns the two new subsegments.
    /// The old subfaces in C(p) are not deleted.
    pub fn sinsertvertex(&mut self, insertpt: Point, searchsh: &mut Face, splitseg: Option<&mut Face>, iloc: i32, bowywat: i32, rflag: i32) -> i32 {
        let mut cavesh: Face;
        let mut neighsh: Face;
        let mut newsh = Face::default();
        let mut casout: Face;
        let mut casin = Face::default();
        let mut checkseg: Face;
        let mut pa: Point;
        let mut pb: Point;
        let mut loc: LocateResult = OUTSIDE;
        let mut sign: Real;
        let mut ori: Real;

        // `splitseg` is copied into a local and written back at the end (only its `shver`
        // changes). `issplit` is `(splitseg != NULL) && (splitseg->sh != NULL)`.
        let mut sseg: Face = match splitseg.as_deref() {
            Some(s) => *s,
            None => Face::default(),
        };
        let issplit = sseg.sh != NULL;

        if self.b.verbose > 2 {
            eprintln!("      Insert facet point {}.", self.pointmark(insertpt));
        }

        if bowywat == 3 {
            loc = INSTAR;
        }

        if issplit {
            // A segment is going to be split, no point location.
            *searchsh = self.spivot(sseg);
            if loc != INSTAR {
                loc = ONEDGE;
            }
        } else {
            if loc != INSTAR {
                loc = iloc;
            }
            if loc == OUTSIDE {
                // Do point location in surface mesh.
                if searchsh.sh == NULL {
                    *searchsh = self.recentsh;
                }
                // Search the vertex. An above point must be provided ('aflag' = 1).
                loc = self.slocate(insertpt, searchsh, 1, 1, rflag);
            }
        }

        // Form the initial sC(p).
        if loc == ONFACE {
            // Add the face into list (in B-W cavity).
            self.smarktest(*searchsh);
            self.fl[CAVESHLIST].push(*searchsh);
        } else if loc == ONEDGE {
            if issplit {
                sseg.shver = 0;
                pa = self.sorg(sseg);
            } else {
                pa = self.sorg(*searchsh);
            }
            if searchsh.sh != NULL {
                // Collect all subfaces share at this edge.
                neighsh = *searchsh;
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
                    if neighsh.sh == searchsh.sh {
                        break;
                    }
                    if neighsh.sh == NULL {
                        break;
                    }
                }
            } // If (not a non-dangling segment).
        } else if loc == ONVERTEX {
            return loc;
        } else if loc == OUTSIDE {
            // Comment: This should only happen during the surface meshing step.
            // Enlarge the convex hull of the triangulation by including p.
            // An above point of the facet is set in 'dummypoint' to replace
            // orient2d tests by orient3d tests.
            // Imagine that the current edge a->b (in 'searchsh') is horizontal in a
            //   plane, and a->b is directed from left to right, p lies above a->b.
            //   Find the right-most edge of the triangulation which is visible by p.
            neighsh = *searchsh;
            loop {
                senext2self(&mut neighsh);
                casout = self.spivot(neighsh);
                if casout.sh == NULL {
                    // A convex hull edge. Is it visible by p.
                    ori = self.orient3d(self.sorg(neighsh), self.sdest(neighsh), self.above_point, insertpt);
                    if ori < 0.0 {
                        *searchsh = neighsh; // Visible, update 'searchsh'.
                    } else {
                        break; // 'searchsh' is the right-most visible edge.
                    }
                } else {
                    if self.sorg(casout) != self.sdest(neighsh) {
                        sesymself(&mut casout);
                    }
                    neighsh = casout;
                }
            }
            // Create new triangles for all visible edges of p (from right to left).
            casin.sh = NULL; // No adjacent face at right.
            pa = self.sorg(*searchsh);
            pb = self.sdest(*searchsh);
            loop {
                // Create a new subface on top of the (visible) edge.
                newsh = self.makeshellface(SUBFACES);
                self.setshvertices(newsh, pb, pa, insertpt);
                let mark = self.shellmark(*searchsh);
                self.setshellmark(newsh, mark);
                if self.checkconstraints != 0 {
                    let area = self.areabound(*searchsh);
                    self.setareabound(newsh, area);
                }
                if self.useinsertradius != 0 {
                    let idx = self.getfacetindex(*searchsh);
                    self.setfacetindex(newsh, idx);
                }
                // Connect the new subface to the bottom subfaces.
                self.sbond1(newsh, *searchsh);
                self.sbond1(*searchsh, newsh);
                // Connect the new subface to its right-adjacent subface.
                if casin.sh != NULL {
                    casout = senext(newsh);
                    self.sbond1(casout, casin);
                    self.sbond1(casin, casout);
                }
                // The left-adjacent subface has not been created yet.
                casin = senext2(newsh);
                // Add the new face into list (inside the B-W cavity).
                self.smarktest(newsh);
                self.fl[CAVESHLIST].push(newsh);
                // Move to the convex hull edge at the left of 'searchsh'.
                neighsh = *searchsh;
                loop {
                    senextself(&mut neighsh);
                    casout = self.spivot(neighsh);
                    if casout.sh == NULL {
                        *searchsh = neighsh;
                        break;
                    }
                    if self.sorg(casout) != self.sdest(neighsh) {
                        sesymself(&mut casout);
                    }
                    neighsh = casout;
                }
                // A convex hull edge. Is it visible by p.
                pa = self.sorg(*searchsh);
                pb = self.sdest(*searchsh);
                ori = self.orient3d(pa, pb, self.above_point, insertpt);
                // Finish the process if p is not visible by the hull edge.
                if ori >= 0.0 {
                    break;
                }
            }
        } else if loc == INSTAR {
            // Under this case, the sub-cavity sC(p) has already been formed in
            //   insertvertex().
        }

        // Form the Bowyer-Watson cavity sC(p).
        let mut i = 0usize;
        while i < self.fl[CAVESHLIST].len() {
            cavesh = self.fl[CAVESHLIST][i];
            for _j in 0..3 {
                if !self.isshsubseg(cavesh) {
                    neighsh = self.spivot(cavesh);
                    if neighsh.sh != NULL {
                        // The adjacent face exists.
                        if !self.smarktested(neighsh) {
                            if bowywat != 0 {
                                if loc == INSTAR {
                                    // if (bowywat > 2) {
                                    // It must be a boundary edge.
                                    sign = 1.0;
                                } else {
                                    // Check if this subface is connected to adjacent tet(s).
                                    if !self.isshtet(neighsh) {
                                        // Check if the subface is non-Delaunay wrt. the new pt.
                                        sign = self.incircle3d(self.sorg(neighsh), self.sdest(neighsh), self.sapex(neighsh), insertpt);
                                    } else {
                                        // It is connected to an adjacent tet. A boundary edge.
                                        sign = 1.0;
                                    }
                                }
                                if sign < 0.0 {
                                    // Add the adjacent face in list (in B-W cavity).
                                    self.smarktest(neighsh);
                                    self.fl[CAVESHLIST].push(neighsh);
                                }
                            } else {
                                sign = 1.0; // A boundary edge.
                            }
                        } else {
                            sign = -1.0; // Not a boundary edge.
                        }
                    } else {
                        // No adjacent face. It is a hull edge.
                        if loc == OUTSIDE {
                            // It is a boundary edge if it does not contain p.
                            if (self.sorg(cavesh) == insertpt) || (self.sdest(cavesh) == insertpt) {
                                sign = -1.0; // Not a boundary edge.
                            } else {
                                sign = 1.0; // A boundary edge.
                            }
                        } else {
                            sign = 1.0; // A boundary edge.
                        }
                    }
                } else {
                    // Do not across a segment. It is a boundary edge.
                    sign = 1.0;
                }
                if sign >= 0.0 {
                    // Add a boundary edge.
                    self.fl[CAVESHBDLIST].push(cavesh);
                }
                senextself(&mut cavesh);
            } // j
            i += 1;
        } // i

        // Creating new subfaces.
        for i in 0..self.fl[CAVESHBDLIST].len() {
            let mut parysh = self.fl[CAVESHBDLIST][i];
            checkseg = self.sspivot(parysh);
            if (parysh.shver & 1) != 0 {
                sesymself(&mut parysh);
            }
            pa = self.sorg(parysh);
            pb = self.sdest(parysh);
            // Create a new subface.
            newsh = self.makeshellface(SUBFACES);
            self.setshvertices(newsh, pa, pb, insertpt);
            let mark = self.shellmark(parysh);
            self.setshellmark(newsh, mark);
            if self.checkconstraints != 0 {
                let area = self.areabound(parysh);
                self.setareabound(newsh, area);
            }
            if self.useinsertradius != 0 {
                let idx = self.getfacetindex(parysh);
                self.setfacetindex(newsh, idx);
            }
            // Update the point-to-subface map.
            if self.pointtype(pa) == FREEFACETVERTEX {
                self.setpoint2sh(pa, sencode(newsh));
            }
            if self.pointtype(pb) == FREEFACETVERTEX {
                self.setpoint2sh(pb, sencode(newsh));
            }
            // Connect newsh to outer subfaces.
            casout = self.spivot(parysh);
            if casout.sh != NULL {
                casin = casout;
                if checkseg.sh != NULL {
                    // Make sure that newsh has the right ori at this segment.
                    checkseg.shver = 0;
                    if self.sorg(newsh) != self.sorg(checkseg) {
                        sesymself(&mut newsh);
                        sesymself(&mut parysh); // This side should also be inverse.
                    }
                    neighsh = self.spivot(casin);
                    while neighsh.sh != parysh.sh {
                        casin = neighsh;
                        neighsh = self.spivot(casin);
                    }
                }
                self.sbond1(newsh, casout);
                self.sbond1(casin, newsh);
            }
            if checkseg.sh != NULL {
                self.ssbond(newsh, checkseg);
            }
            // Connect oldsh <== newsh (for connecting adjacent new subfaces).
            //   *parysh and newsh point to the same edge and the same ori.
            self.sbond1(parysh, newsh);
            self.fl[CAVESHBDLIST][i] = parysh;
        }

        if newsh.sh != NULL {
            // Set a handle for searching.
            self.recentsh = newsh;
        }

        // Update the point-to-subface map.
        if self.pointtype(insertpt) == FREEFACETVERTEX {
            self.setpoint2sh(insertpt, sencode(newsh));
        }

        // Connect adjacent new subfaces together.
        for i in 0..self.fl[CAVESHBDLIST].len() {
            // Get an old subface at edge [a, b].
            let parysh = self.fl[CAVESHBDLIST][i];
            newsh = self.spivot(parysh); // The new subface [a, b, p].
            senextself(&mut newsh); // At edge [b, p].
            neighsh = self.spivot(newsh);
            if neighsh.sh == NULL {
                // Find the adjacent new subface at edge [b, p].
                pb = self.sdest(parysh);
                neighsh = parysh;
                loop {
                    senextself(&mut neighsh);
                    self.spivotself(&mut neighsh);
                    if neighsh.sh == NULL {
                        break;
                    }
                    if !self.smarktested(neighsh) {
                        break;
                    }
                    if self.sdest(neighsh) != pb {
                        sesymself(&mut neighsh);
                    }
                }
                if neighsh.sh != NULL {
                    // Now 'neighsh' is a new subface at edge [b, #].
                    if self.sorg(neighsh) != pb {
                        sesymself(&mut neighsh);
                    }
                    senext2self(&mut neighsh); // Go to the open edge [p, b].
                    self.sbond(newsh, neighsh);
                }
            }
            newsh = self.spivot(parysh); // The new subface [a, b, p].
            senext2self(&mut newsh); // At edge [p, a].
            neighsh = self.spivot(newsh);
            if neighsh.sh == NULL {
                // Find the adjacent new subface at edge [p, a].
                pa = self.sorg(parysh);
                neighsh = parysh;
                loop {
                    senext2self(&mut neighsh);
                    self.spivotself(&mut neighsh);
                    if neighsh.sh == NULL {
                        break;
                    }
                    if !self.smarktested(neighsh) {
                        break;
                    }
                    if self.sorg(neighsh) != pa {
                        sesymself(&mut neighsh);
                    }
                }
                if neighsh.sh != NULL {
                    // Now 'neighsh' is a new subface at edge [#, a].
                    if self.sdest(neighsh) != pa {
                        sesymself(&mut neighsh);
                    }
                    senextself(&mut neighsh); // Go to the open edge [a, p].
                    self.sbond(newsh, neighsh);
                }
            }
        }

        if (loc == ONEDGE) || issplit || (!self.fl[CAVESEGSHLIST].is_empty()) {
            // An edge is being split. We distinguish two cases:
            //   (1) the edge is not on the boundary of the cavity;
            //   (2) the edge is on the boundary of the cavity.
            // In case (2), the edge is either a segment or a hull edge. There are
            //   degenerated new faces in the cavity. They must be removed.
            let mut aseg = Face::default();
            let mut bseg = Face::default();
            let mut aoutseg: Face;
            let mut boutseg: Face;

            let n = self.fl[CAVESEGSHLIST].len();
            for i in 0..n {
                // Get the saved old subface.
                let parysh = self.fl[CAVESEGSHLIST][i];
                // Get a possible new degenerated subface.
                cavesh = self.spivot(parysh);
                if self.sapex(cavesh) == insertpt {
                    // Found a degenerated new subface, i.e., case (2).
                    if n > 1 {
                        // There are more than one subface share at this edge.
                        let j = (i + 1) % n;
                        let parysh = self.fl[CAVESEGSHLIST][j];
                        neighsh = self.spivot(parysh);
                        // Adjust cavesh and neighsh both at edge a->b, and has p as apex.
                        if self.sorg(neighsh) != self.sorg(cavesh) {
                            sesymself(&mut neighsh);
                        }
                        // Connect adjacent faces at two other edges of cavesh and neighsh.
                        //   As a result, the two degenerated new faces are squeezed from the
                        //   new triangulation of the cavity. Note that the squeezed faces
                        //   still hold the adjacent informations which will be used in
                        //   re-connecting subsegments (if they exist).
                        for _j in 0..2 {
                            senextself(&mut cavesh);
                            senextself(&mut neighsh);
                            newsh = self.spivot(cavesh);
                            casout = self.spivot(neighsh);
                            self.sbond1(newsh, casout); // newsh <- casout.
                        }
                    } else {
                        // There is only one subface containing this edge [a,b]. Squeeze the
                        //   degenerated new face [a,b,c] by disconnecting it from its two
                        //   adjacent subfaces at edges [b,c] and [c,a]. Note that the face
                        //   [a,b,c] still hold the connection to them.
                        for _j in 0..2 {
                            senextself(&mut cavesh);
                            newsh = self.spivot(cavesh);
                            self.sdissolve(newsh);
                        }
                    }
                    //recentsh = newsh;
                    // Update the point-to-subface map.
                    if self.pointtype(insertpt) == FREEFACETVERTEX {
                        self.setpoint2sh(insertpt, sencode(newsh));
                    }
                }
            }

            if issplit {
                if loc != INSTAR {
                    // if (bowywat < 3) {
                    self.smarktest(sseg); // Mark it as being processed.
                }

                pa = self.sorg(sseg);
                pb = self.sdest(sseg);

                // Insert the new point p.
                aseg = self.makeshellface(SUBSEGS);
                bseg = self.makeshellface(SUBSEGS);

                self.setshvertices(aseg, pa, insertpt, NULL);
                self.setshvertices(bseg, insertpt, pb, NULL);
                let mark = self.shellmark(sseg);
                self.setshellmark(aseg, mark);
                self.setshellmark(bseg, mark);
                if self.checkconstraints != 0 {
                    let area = self.areabound(sseg);
                    self.setareabound(aseg, area);
                    self.setareabound(bseg, area);
                }
                if self.useinsertradius != 0 {
                    let idx = self.getfacetindex(sseg);
                    self.setfacetindex(aseg, idx);
                    self.setfacetindex(bseg, idx);
                }

                // Connect [#, a]<->[a, p].
                boutseg = senext2(sseg); // Temporarily use boutseg.
                self.spivotself(&mut boutseg);
                if boutseg.sh != NULL {
                    aoutseg = senext2(aseg);
                    self.sbond(boutseg, aoutseg);
                }
                // Connect [p, b]<->[b, #].
                aoutseg = senext(sseg);
                self.spivotself(&mut aoutseg);
                if aoutseg.sh != NULL {
                    boutseg = senext(bseg);
                    self.sbond(boutseg, aoutseg);
                }
                // Connect [a, p] <-> [p, b].
                aoutseg = senext(aseg);
                boutseg = senext2(bseg);
                self.sbond(aoutseg, boutseg);

                // Connect subsegs [a, p] and [p, b] to adjacent new subfaces.
                // Although the degenerated new faces have been squeezed. They still
                //   hold the connections to the actual new faces.
                for i in 0..self.fl[CAVESEGSHLIST].len() {
                    let parysh = self.fl[CAVESEGSHLIST][i];
                    neighsh = self.spivot(parysh);
                    // neighsh is a degenerated new face.
                    if self.sorg(neighsh) != pa {
                        sesymself(&mut neighsh);
                    }
                    newsh = senext2(neighsh);
                    self.spivotself(&mut newsh); // The edge [p, a] in newsh
                    self.ssbond(newsh, aseg);
                    newsh = senext(neighsh);
                    self.spivotself(&mut newsh); // The edge [b, p] in newsh
                    self.ssbond(newsh, bseg);
                }

                // Let the point remember the segment it lies on.
                if self.pointtype(insertpt) == FREESEGVERTEX {
                    self.setpoint2sh(insertpt, sencode(aseg));
                }
                // Update the point-to-seg map.
                if self.pointtype(pa) == FREESEGVERTEX {
                    self.setpoint2sh(pa, sencode(aseg));
                }
                if self.pointtype(pb) == FREESEGVERTEX {
                    self.setpoint2sh(pb, sencode(bseg));
                }
            } // if ((splitseg != NULL) && (splitseg->sh != NULL))

            // Delete all degenerated new faces.
            for i in 0..self.fl[CAVESEGSHLIST].len() {
                let mut parysh = self.fl[CAVESEGSHLIST][i];
                self.spivotself(&mut parysh);
                self.fl[CAVESEGSHLIST][i] = parysh;
                if self.sapex(parysh) == insertpt {
                    self.shellfacedealloc(SUBFACES, parysh.sh);
                }
            }
            self.fl[CAVESEGSHLIST].clear();

            if issplit {
                // Return the two new subsegments (for further process).
                //   Re-use 'cavesegshlist'.
                self.fl[CAVESEGSHLIST].push(aseg);
                self.fl[CAVESEGSHLIST].push(bseg);
            }
        } // if (loc == ONEDGE)

        if let Some(s) = splitseg {
            *s = sseg;
        }

        loc
    }

    /// tetgen.cxx:13204 (1.6.1)
    ///
    /// Remove a vertex from the surface mesh. If `parentseg` is not NULL, p is a segment vertex
    /// and the origin of `parentseg` is p; otherwise p is a facet vertex and the origin of
    /// `parentsh` is p. All new subfaces are returned in `caveshbdlist`, the new segment (when p
    /// is on a segment) in `parentseg`.
    pub fn sremovevertex(&mut self, delpt: Point, parentsh: &mut Face, parentseg: Option<&mut Face>, lawson: i32) -> i32 {
        let mut flipfaces = [Face::default(); 4];
        let mut spinsh: Face;
        let mut pa: Point;
        let mut pb: Point;
        let mut pc: Point;
        let mut pd: Point;
        let mut ori1: Real;
        let mut ori2: Real;

        if let Some(parentseg) = parentseg {
            // 'delpt' (p) should be a Steiner point inserted in a segment [a,b],
            //   where 'parentseg' should be [p,b]. Find the segment [a,p].
            let mut startsh: Face;
            let mut neighsh: Face;
            let mut nextsh: Face;
            let abseg: Face;
            let mut prevseg: Face;
            let mut checkseg: Face;
            let mut adjseg1: Face;
            let mut adjseg2: Face;
            let mut fakesh: Face;
            parentseg.shver = 0;
            if self.sorg(*parentseg) != delpt {
                sesymself(parentseg);
            }
            if self.sorg(*parentseg) != delpt {
                terminatetetgen(2);
            }
            prevseg = senext2(*parentseg);
            self.spivotself(&mut prevseg);
            prevseg.shver = 0;
            if self.sdest(prevseg) != delpt {
                sesymself(&mut prevseg);
            }
            if self.sdest(prevseg) != delpt {
                terminatetetgen(2);
            }
            // Restore the original segment [a,b].
            pa = self.sorg(prevseg);
            pb = self.sdest(*parentseg);
            if self.b.verbose > 2 {
                eprintln!("      Remove vertex {} from segment [{}, {}].", self.pointmark(delpt), self.pointmark(pa), self.pointmark(pb));
            }
            abseg = self.makeshellface(SUBSEGS);
            self.setshvertices(abseg, pa, pb, NULL);
            let mark = self.shellmark(*parentseg);
            self.setshellmark(abseg, mark);
            if self.checkconstraints != 0 {
                let area = self.areabound(*parentseg);
                self.setareabound(abseg, area);
            }
            if self.useinsertradius != 0 {
                let idx = self.getfacetindex(*parentseg);
                self.setfacetindex(abseg, idx);
            }
            // Connect [#, a]<->[a, b].
            adjseg1 = senext2(prevseg);
            self.spivotself(&mut adjseg1);
            if adjseg1.sh != NULL {
                adjseg1.shver = 0;
                if self.sdest(adjseg1) == pa {
                    senextself(&mut adjseg1);
                } else if self.sorg(adjseg1) == pa {
                    senext2self(&mut adjseg1);
                }
                adjseg2 = senext2(abseg);
                self.sbond(adjseg1, adjseg2);
            }
            // Connect [a, b]<->[b, #].
            adjseg1 = senext(*parentseg);
            self.spivotself(&mut adjseg1);
            if adjseg1.sh != NULL {
                adjseg1.shver = 0;
                if self.sorg(adjseg1) == pb {
                    senext2self(&mut adjseg1);
                } else if self.sdest(adjseg1) == pb {
                    senextself(&mut adjseg1);
                } else {
                    terminatetetgen(2);
                }
                adjseg2 = senext(abseg);
                self.sbond(adjseg1, adjseg2);
            }
            // Update the point-to-segment map.
            self.setpoint2sh(pa, sencode(abseg));
            self.setpoint2sh(pb, sencode(abseg));

            // Get the faces in face ring at segment [p, b].
            //   Re-use array 'caveshlist'.
            *parentsh = self.spivot(*parentseg);
            if parentsh.sh != NULL {
                spinsh = *parentsh;
                loop {
                    // Save this face in list.
                    self.fl[CAVESHLIST].push(spinsh);
                    // Go to the next face in the ring.
                    self.spivotself(&mut spinsh);
                    if spinsh.sh == NULL {
                        break; // It is possible there is only one facet.
                    }
                    if spinsh.sh == parentsh.sh {
                        break;
                    }
                }
            }

            // Create the face ring of the new segment [a,b]. Each face in the ring
            //   is [a,b,p] (degenerated!). It will be removed (automatically).
            for i in 0..self.fl[CAVESHLIST].len() {
                let parysh = self.fl[CAVESHLIST][i];
                startsh = parysh;
                if self.sorg(startsh) != delpt {
                    sesymself(&mut startsh);
                }
                // startsh is [p, b, #1], find the subface [a, p, #2].
                neighsh = startsh;
                loop {
                    senext2self(&mut neighsh);
                    checkseg = self.sspivot(neighsh);
                    if checkseg.sh != NULL {
                        // It must be the segment [a, p].
                        break;
                    }
                    self.spivotself(&mut neighsh);
                    if self.sorg(neighsh) != delpt {
                        sesymself(&mut neighsh);
                    }
                }
                // Now neighsh is [a, p, #2].
                if neighsh.sh != startsh.sh {
                    // Detach the two subsegments [a,p] and [p,b] from subfaces.
                    self.ssdissolve(startsh);
                    self.ssdissolve(neighsh);
                    // Create a degenerated subface [a,b,p]. It is used to: (1) hold the
                    //   new segment [a,b]; (2) connect to the two adjacent subfaces
                    //   [p,b,#] and [a,p,#].
                    fakesh = self.makeshellface(SUBFACES);
                    self.setshvertices(fakesh, pa, pb, delpt);
                    let mark = self.shellmark(startsh);
                    self.setshellmark(fakesh, mark);
                    // Connect fakesh to the segment [a,b].
                    self.ssbond(fakesh, abseg);
                    // Connect fakesh to adjacent subfaces: [p,b,#1] and [a,p,#2].
                    nextsh = senext(fakesh);
                    self.sbond(nextsh, startsh);
                    nextsh = senext2(fakesh);
                    self.sbond(nextsh, neighsh);
                    self.smarktest(fakesh); // Mark it as faked.
                } else {
                    // Special case. There exists already a degenerated face [a,b,p]!
                    //   There is no need to create a faked subface here.
                    senext2self(&mut neighsh); // [a,b,p]
                    // Since we will re-connect the face ring using the faked subfaces.
                    //   We put the adjacent face of [a,b,p] to the list.
                    startsh = self.spivot(neighsh); // The original adjacent subface.
                    if self.sorg(startsh) != pa {
                        sesymself(&mut startsh);
                    }
                    self.sdissolve(startsh);
                    // Connect fakesh to the segment [a,b].
                    self.ssbond(startsh, abseg);
                    fakesh = startsh; // Do not mark it!
                    // Delete the degenerated subface.
                    self.shellfacedealloc(SUBFACES, neighsh.sh);
                }
                // Save the fakesh in list (for re-creating the face ring).
                self.fl[CAVESEGSHLIST].push(fakesh);
            } // i
            self.fl[CAVESHLIST].clear();

            // Re-create the face ring.
            let n = self.fl[CAVESEGSHLIST].len();
            if n > 1 {
                for i in 0..n {
                    fakesh = self.fl[CAVESEGSHLIST][i];
                    // Get the next face in the ring.
                    let j = (i + 1) % n;
                    nextsh = self.fl[CAVESEGSHLIST][j];
                    self.sbond1(fakesh, nextsh);
                }
            }

            // Delete the two subsegments containing p.
            self.shellfacedealloc(SUBSEGS, parentseg.sh);
            self.shellfacedealloc(SUBSEGS, prevseg.sh);
            // Return the new segment.
            *parentseg = abseg;
        } else {
            // p is inside the surface.
            if self.b.verbose > 2 {
                eprintln!("      Remove vertex {} from surface.", self.pointmark(delpt));
            }
            // Let 'delpt' be its apex.
            senextself(parentsh);
            // For unifying the code, we add parentsh to list.
            self.fl[CAVESEGSHLIST].push(*parentsh);
        }

        // Remove the point (p).

        // TetGen re-points `parentsh` into 'cavesegshlist' here; the caller's face is not
        // changed any more. `ps` is that list entry (nothing else reads it).
        let mut it = 0usize;
        while it < self.fl[CAVESEGSHLIST].len() {
            let mut ps = self.fl[CAVESEGSHLIST][it]; // [a,b,p]
            senextself(&mut ps); // [b,p,a].
            self.spivotself(&mut ps);
            if self.sorg(ps) != delpt {
                sesymself(&mut ps);
            }
            // now parentsh is [p,b,#].
            if self.sorg(ps) != delpt {
                // The vertex has already been removed in above special case.
                self.fl[CAVESEGSHLIST][it] = ps;
                it += 1;
                continue;
            }

            loop {
                // Initialize the flip edge list. Re-use 'caveshlist'.
                spinsh = ps; // [p, b, #]
                loop {
                    self.fl[CAVESHLIST].push(spinsh);
                    senext2self(&mut spinsh);
                    self.spivotself(&mut spinsh);
                    if spinsh.sh == ps.sh {
                        break;
                    }
                    if self.sorg(spinsh) != delpt {
                        sesymself(&mut spinsh);
                    }
                } // while (1)

                if self.fl[CAVESHLIST].len() == 3 {
                    // Delete the point by a 3-to-1 flip.
                    for i in 0..3 {
                        flipfaces[i] = self.fl[CAVESHLIST][i];
                    }
                    self.flip31(&mut flipfaces, lawson);
                    for i in 0..3 {
                        self.shellfacedealloc(SUBFACES, flipfaces[i].sh);
                    }
                    self.fl[CAVESHLIST].clear();
                    // Save the new subface.
                    self.fl[CAVESHBDLIST].push(flipfaces[3]);
                    // The vertex is removed.
                    break;
                }

                // Search an edge to flip.
                let mut i = 0usize;
                while i < self.fl[CAVESHLIST].len() {
                    flipfaces[0] = self.fl[CAVESHLIST][i];
                    flipfaces[1] = self.spivot(flipfaces[0]);
                    if self.sorg(flipfaces[0]) != self.sdest(flipfaces[1]) {
                        sesymself(&mut flipfaces[1]);
                    }
                    // Skip this edge if it belongs to a faked subface.
                    if !self.smarktested(flipfaces[0]) && !self.smarktested(flipfaces[1]) {
                        pa = self.sorg(flipfaces[0]);
                        pb = self.sdest(flipfaces[0]);
                        pc = self.sapex(flipfaces[0]);
                        pd = self.sapex(flipfaces[1]);
                        self.set_above_point4(pa, pb, pc, pd); // _above_point
                        // Check if a 2-to-2 flip is possible.
                        ori1 = self.orient3d(pc, pd, self.above_point, pa);
                        ori2 = self.orient3d(pc, pd, self.above_point, pb);
                        if ori1 * ori2 < 0.0 {
                            // A 2-to-2 flip is found.
                            self.flip22(&mut flipfaces, lawson, 0);
                            // The i-th edge is flipped. The i-th and (i-1)-th subfaces are
                            //   changed. The 'flipfaces[1]' contains p as its apex.
                            ps = senext2(flipfaces[1]);
                            // Save the new subface.
                            self.fl[CAVESHBDLIST].push(flipfaces[0]);
                            break;
                        }
                    } //
                    i += 1;
                } // i

                if i == self.fl[CAVESHLIST].len() {
                    // Do a flip22 and a flip31 to remove p.
                    flipfaces[0] = self.fl[CAVESHLIST][0];
                    flipfaces[1] = self.spivot(flipfaces[0]);
                    if self.sorg(flipfaces[0]) != self.sdest(flipfaces[1]) {
                        sesymself(&mut flipfaces[1]);
                    }
                    self.flip22(&mut flipfaces, lawson, 0);
                    ps = senext2(flipfaces[1]);
                    // Save the new subface.
                    self.fl[CAVESHBDLIST].push(flipfaces[0]);
                }

                // The edge list at p are changed.
                self.fl[CAVESHLIST].clear();
            } // while (1)

            self.fl[CAVESEGSHLIST][it] = ps;
            it += 1;
        } // it

        self.fl[CAVESEGSHLIST].clear();

        if self.b.verbose > 2 {
            eprintln!("      Created {} new subfaces.", self.fl[CAVESHBDLIST].len());
        }

        if lawson != 0 {
            self.lawsonflip();
        }

        0
    }

    /// tetgen.cxx:13526 (1.6.1)
    ///
    /// Locate a point in a surface triangulation, by a line walk from `searchsh`. If `aflag` is
    /// set, `dummypoint` already lies above `searchsh`. If `cflag` is not set, the triangulation
    /// may be non-convex: stop at a segment (ENCSEGMENT). If `rflag` is set, round the result
    /// (ONEDGE / ONFACE) with an epsilon.
    pub fn slocate(&mut self, searchpt: Point, searchsh: &mut Face, aflag: i32, cflag: i32, rflag: i32) -> LocateResult {
        let mut neighsh: Face;
        let mut pa: Point;
        let mut pb: Point;
        let mut pc: Point;
        let mut loc: LocateResult;
        // enum {MOVE_BC, MOVE_CA} nextmove; true is MOVE_BC.
        let mut nextmove_bc: bool;
        let mut ori: Real;
        let mut ori_bc: Real;
        let mut ori_ca: Real;

        pa = self.sorg(*searchsh);
        pb = self.sdest(*searchsh);
        pc = self.sapex(*searchsh);

        if aflag == 0 {
            // No above point is given. Calculate an above point for this facet.
            self.set_above_point4(pa, pb, pc, searchpt);
        }

        // 'dummypoint' is given. Make sure it is above [a,b,c]
        ori = self.orient3d(pa, pb, pc, self.above_point);
        if ori > 0.0 {
            sesymself(searchsh); // Reverse the face orientation.
        } else if ori == 0.0 {
            // This case should not happen theoretically. But...
            return UNKNOWN;
        }

        // Find an edge of the face s.t. p lies on its right-hand side (CCW).
        let mut i = 0;
        while i < 3 {
            pa = self.sorg(*searchsh);
            pb = self.sdest(*searchsh);
            ori = self.orient3d(pa, pb, self.above_point, searchpt);
            if ori > 0.0 {
                break;
            }
            senextself(searchsh);
            i += 1;
        }
        if i == 3 {
            return UNKNOWN;
        }

        pc = self.sapex(*searchsh);

        if pc == searchpt {
            senext2self(searchsh);
            return ONVERTEX;
        }

        loop {
            ori_bc = self.orient3d(pb, pc, self.above_point, searchpt);
            ori_ca = self.orient3d(pc, pa, self.above_point, searchpt);

            if ori_bc < 0.0 {
                if ori_ca < 0.0 {
                    // (--)
                    // Any of the edges is a viable move.
                    if self.randomnation(2) != 0 {
                        nextmove_bc = false; // MOVE_CA
                    } else {
                        nextmove_bc = true; // MOVE_BC
                    }
                } else {
                    // (-#)
                    // Edge [b, c] is viable.
                    nextmove_bc = true;
                }
            } else {
                if ori_ca < 0.0 {
                    // (#-)
                    // Edge [c, a] is viable.
                    nextmove_bc = false;
                } else {
                    if ori_bc > 0.0 {
                        if ori_ca > 0.0 {
                            // (++)
                            loc = ONFACE; // Inside [a, b, c].
                            break;
                        } else {
                            // (+0)
                            senext2self(searchsh); // On edge [c, a].
                            loc = ONEDGE;
                            break;
                        }
                    } else {
                        // ori_bc == 0
                        if ori_ca > 0.0 {
                            // (0+)
                            senextself(searchsh); // On edge [b, c].
                            loc = ONEDGE;
                            break;
                        } else {
                            // (00)
                            // p is coincident with vertex c.
                            senext2self(searchsh);
                            return ONVERTEX;
                        }
                    }
                }
            }

            // Move to the next face.
            if nextmove_bc {
                senextself(searchsh);
            } else {
                senext2self(searchsh);
            }
            if cflag == 0 {
                // NON-convex case. Check if we will cross a boundary.
                if self.isshsubseg(*searchsh) {
                    return ENCSEGMENT;
                }
            }
            neighsh = self.spivot(*searchsh);
            if neighsh.sh == NULL {
                return OUTSIDE; // A hull edge.
            }
            // Adjust the edge orientation.
            if self.sorg(neighsh) != self.sdest(*searchsh) {
                sesymself(&mut neighsh);
            }

            // Update the newly discovered face and its endpoints.
            *searchsh = neighsh;
            pa = self.sorg(*searchsh);
            pb = self.sdest(*searchsh);
            pc = self.sapex(*searchsh);

            if pc == searchpt {
                senext2self(searchsh);
                return ONVERTEX;
            }
        } // while (1)

        // assert(loc == ONFACE || loc == ONEDGE);

        if rflag != 0 {
            // Round the locate result before return.
            let mut n = [0.0; 3];
            let area_abc: Real;
            let mut area_abp: Real;
            let mut area_bcp: Real;
            let mut area_cap: Real;

            pa = self.sorg(*searchsh);
            pb = self.sdest(*searchsh);
            pc = self.sapex(*searchsh);

            self.facenormal(pa, pb, pc, &mut n, 1, None);
            area_abc = dot(&n, &n).sqrt();

            self.facenormal(pb, pc, searchpt, &mut n, 1, None);
            area_bcp = dot(&n, &n).sqrt();
            if (area_bcp / area_abc) < self.b.epsilon {
                area_bcp = 0.0; // Rounding.
            }

            self.facenormal(pc, pa, searchpt, &mut n, 1, None);
            area_cap = dot(&n, &n).sqrt();
            if (area_cap / area_abc) < self.b.epsilon {
                area_cap = 0.0; // Rounding
            }

            if (loc == ONFACE) || (loc == OUTSIDE) {
                self.facenormal(pa, pb, searchpt, &mut n, 1, None);
                area_abp = dot(&n, &n).sqrt();
                if (area_abp / area_abc) < self.b.epsilon {
                    area_abp = 0.0; // Rounding
                }
            } else {
                // loc == ONEDGE
                area_abp = 0.0;
            }

            if area_abp == 0.0 {
                if area_bcp == 0.0 {
                    senextself(searchsh);
                    loc = ONVERTEX; // p is close to b.
                } else {
                    if area_cap == 0.0 {
                        loc = ONVERTEX; // p is close to a.
                    } else {
                        loc = ONEDGE; // p is on edge [a,b].
                    }
                }
            } else if area_bcp == 0.0 {
                if area_cap == 0.0 {
                    senext2self(searchsh);
                    loc = ONVERTEX; // p is close to c.
                } else {
                    senextself(searchsh);
                    loc = ONEDGE; // p is on edge [b,c].
                }
            } else if area_cap == 0.0 {
                senext2self(searchsh);
                loc = ONEDGE; // p is on edge [c,a].
            } else {
                loc = ONFACE; // p is on face [a,b,c].
            }
        } // if (rflag)

        loc
    }

    /// tetgen.cxx:13737 (1.6.1)
    ///
    /// Look for the segment `[sorg(searchsh), endpt]` in the surface triangulation. If an edge
    /// matches, the segment is "locked" there (with `insertsegflag`). Otherwise flip the first
    /// edge that the segment crosses and continue from the flipped face. `dummypoint` must lie
    /// above `searchsh`.
    pub fn sscoutsegment(&mut self, searchsh: &mut Face, endpt: Point, insertsegflag: i32, reporterrorflag: i32, chkencflag: i32) -> InterResult {
        let mut flipshs = [Face::default(); 2];
        let mut neighsh: Face;
        let startpt: Point;
        let pa: Point;
        let mut pb: Point;
        let mut pc: Point = NULL; // Avoid warnings from MSVC
        let pd: Point;
        let dir: InterResult;
        // enum {MOVE_AB, MOVE_CA} nextmove; true is MOVE_AB.
        let mut nextmove_ab: bool;
        let mut ori_ab: Real;
        let mut ori_ca: Real;
        let len: Real;

        // The origin of 'searchsh' is fixed.
        startpt = self.sorg(*searchsh);
        nextmove_ab = true; // Avoid compiler warning.
        let _ = nextmove_ab;

        if self.b.verbose > 2 {
            eprintln!("      Scout segment ({}, {}).", self.pointmark(startpt), self.pointmark(endpt));
        }
        len = distance(&self.pt(startpt), &self.pt(endpt));

        // Search an edge in 'searchsh' on the path of this segment.
        loop {
            pb = self.sdest(*searchsh);
            if pb == endpt {
                dir = SHAREEDGE; // Found!
                break;
            }

            pc = self.sapex(*searchsh);
            if pc == endpt {
                senext2self(searchsh);
                sesymself(searchsh);
                dir = SHAREEDGE; // Found!
                break;
            }

            // Round the results.
            if (self.triarea(&self.pt(startpt), &self.pt(pb), &self.pt(endpt)).sqrt() / len) < self.b.epsilon {
                ori_ab = 0.0;
            } else {
                ori_ab = self.orient3d(startpt, pb, self.above_point, endpt);
            }
            if (self.triarea(&self.pt(pc), &self.pt(startpt), &self.pt(endpt)).sqrt() / len) < self.b.epsilon {
                ori_ca = 0.0;
            } else {
                ori_ca = self.orient3d(pc, startpt, self.above_point, endpt);
            }

            if ori_ab < 0.0 {
                if ori_ca < 0.0 {
                    // (--)
                    // Both sides are viable moves.
                    if self.randomnation(2) != 0 {
                        nextmove_ab = false; // MOVE_CA
                    } else {
                        nextmove_ab = true; // MOVE_AB
                    }
                } else {
                    // (-#)
                    nextmove_ab = true;
                }
            } else {
                if ori_ca < 0.0 {
                    // (#-)
                    nextmove_ab = false;
                } else {
                    if ori_ab > 0.0 {
                        if ori_ca > 0.0 {
                            // (++)
                            // The segment intersects with edge [b, c].
                            dir = ACROSSEDGE;
                            break;
                        } else {
                            // (+0)
                            // The segment collinear with edge [c, a].
                            senext2self(searchsh);
                            sesymself(searchsh);
                            dir = ACROSSVERT;
                            break;
                        }
                    } else {
                        if ori_ca > 0.0 {
                            // (0+)
                            // The segment is collinear with edge [a, b].
                            dir = ACROSSVERT;
                            break;
                        } else {
                            // (00)
                            // startpt == endpt. Not possible.
                            terminatetetgen(2);
                        }
                    }
                }
            }

            // Move 'searchsh' to the next face, keep the origin unchanged.
            if nextmove_ab {
                if chkencflag != 0 {
                    // Do not cross boundary.
                    if self.isshsubseg(*searchsh) {
                        return ACROSSEDGE; // ACROSS_SEG
                    }
                }
                neighsh = self.spivot(*searchsh);
                if neighsh.sh != NULL {
                    if self.sorg(neighsh) != pb {
                        sesymself(&mut neighsh);
                    }
                    *searchsh = senext(neighsh);
                } else {
                    // This side (startpt->pb) is outside. It is caused by rounding error.
                    // Try the next side, i.e., (pc->startpt).
                    neighsh = senext2(*searchsh);
                    if chkencflag != 0 {
                        // Do not cross boundary.
                        if self.isshsubseg(neighsh) {
                            *searchsh = neighsh;
                            return ACROSSEDGE; // ACROSS_SEG
                        }
                    }
                    self.spivotself(&mut neighsh);
                    if self.sdest(neighsh) != pc {
                        sesymself(&mut neighsh);
                    }
                    *searchsh = neighsh;
                }
            } else {
                // MOVE_CA
                neighsh = senext2(*searchsh);
                if chkencflag != 0 {
                    // Do not cross boundary.
                    if self.isshsubseg(neighsh) {
                        *searchsh = neighsh;
                        return ACROSSEDGE; // ACROSS_SEG
                    }
                }
                self.spivotself(&mut neighsh);
                if neighsh.sh != NULL {
                    if self.sdest(neighsh) != pc {
                        sesymself(&mut neighsh);
                    }
                    *searchsh = neighsh;
                } else {
                    // The same reason as above.
                    // Try the next side, i.e., (startpt->pb).
                    if chkencflag != 0 {
                        // Do not cross boundary.
                        if self.isshsubseg(*searchsh) {
                            return ACROSSEDGE; // ACROSS_SEG
                        }
                    }
                    neighsh = self.spivot(*searchsh);
                    if self.sorg(neighsh) != pb {
                        sesymself(&mut neighsh);
                    }
                    *searchsh = senext(neighsh);
                }
            }
        } // while

        if dir == SHAREEDGE {
            if insertsegflag != 0 {
                // Insert the segment into the triangulation.
                let newseg = self.makeshellface(SUBSEGS);
                self.setshvertices(newseg, startpt, endpt, NULL);
                // Set the default segment marker.
                self.setshellmark(newseg, -1);
                self.ssbond(*searchsh, newseg);
                neighsh = self.spivot(*searchsh);
                if neighsh.sh != NULL {
                    self.ssbond(neighsh, newseg);
                }
            }
            return dir;
        }

        if dir == ACROSSVERT {
            // A point is found collinear with this segment.
            if reporterrorflag != 0 {
                let pp = self.sdest(*searchsh);
                let x = self.pt(pp);
                eprintln!("PLC Error:  A vertex lies in a segment in facet #{}.", self.shellmark(*searchsh));
                eprintln!("  Vertex:  [{}] ({},{},{}).", self.pointmark(pp), x[0], x[1], x[2]);
                eprintln!("  Segment: [{}, {}]", self.pointmark(startpt), self.pointmark(endpt));
            }
            return dir;
        }

        if dir == ACROSSEDGE {
            // Edge [b, c] intersects with the segment.
            flipshs[0] = senext(*searchsh);
            if self.isshsubseg(flipshs[0]) {
                if reporterrorflag != 0 {
                    let mut pp = [0.0; 3];
                    let mut qq = [0.0; 3];
                    let mut tp: Real = 0.0;
                    let mut tq: Real = 0.0;
                    self.linelineint(&self.pt(startpt), &self.pt(endpt), &self.pt(pb), &self.pt(pc), &mut pp, &mut qq, &mut tp, &mut tq);
                    eprint!("PLC Error:  Two segments intersect at point ({},{},{}),", pp[0], pp[1], pp[2]);
                    eprintln!(" in facet #{}.", self.shellmark(*searchsh));
                    eprintln!("  Segment 1: [{}, {}]", self.pointmark(pb), self.pointmark(pc));
                    eprintln!("  Segment 2: [{}, {}]", self.pointmark(startpt), self.pointmark(endpt));
                }
                return dir; // ACROSS_SEG
            }
            // Flip edge [b, c], queue unflipped edges (for Delaunay checks).
            flipshs[1] = self.spivot(flipshs[0]);
            if self.sorg(flipshs[1]) != self.sdest(flipshs[0]) {
                sesymself(&mut flipshs[1]);
            }
            self.flip22(&mut flipshs, 1, 0);
            // The flip may create an inverted triangle, check it.
            pa = self.sapex(flipshs[1]);
            pb = self.sapex(flipshs[0]);
            pc = self.sorg(flipshs[0]);
            pd = self.sdest(flipshs[0]);
            // Check if pa and pb are on the different sides of [pc, pd].
            // Re-use ori_ab, ori_ca for the tests.
            ori_ab = self.orient3d(pc, pd, self.above_point, pb);
            ori_ca = self.orient3d(pd, pc, self.above_point, pa);
            if ori_ab <= 0.0 {
                self.flipshpush(&flipshs[0]);
            } else if ori_ca <= 0.0 {
                self.flipshpush(&flipshs[1]);
            }
            // Set 'searchsh' s.t. its origin is 'startpt'.
            *searchsh = flipshs[0];
        }

        self.sscoutsegment(searchsh, endpt, insertsegflag, reporterrorflag, chkencflag)
    }

    /// tetgen.cxx:13961 (1.6.1). Facet holes are not supported: `holes` is 0.
    ///
    /// Remove triangles not in the facet (exterior convex hull triangles not protected by
    /// segments, and hole triangles). Re-uses `caveshlist` and `caveshbdlist`.
    pub fn scarveholes(&mut self, holes: i32, holelist: &[Real]) {
        let mut searchsh: Face;
        let mut neighsh: Face;

        // Get all triangles. Infect unprotected convex hull triangles.
        self.smarktest(self.recentsh);
        self.fl[CAVESHLIST].push(self.recentsh);
        let mut i = 0usize;
        while i < self.fl[CAVESHLIST].len() {
            searchsh = self.fl[CAVESHLIST][i];
            searchsh.shver = 0;
            for _j in 0..3 {
                neighsh = self.spivot(searchsh);
                // Is this side on the convex hull?
                if neighsh.sh != NULL {
                    if !self.smarktested(neighsh) {
                        self.smarktest(neighsh);
                        self.fl[CAVESHLIST].push(neighsh);
                    }
                } else {
                    // A hull side. Check if it is protected by a segment.
                    if !self.isshsubseg(searchsh) {
                        // Not protected. Save this face.
                        if !self.sinfected(searchsh) {
                            self.sinfect(searchsh);
                            self.fl[CAVESHBDLIST].push(searchsh);
                        }
                    }
                }
                senextself(&mut searchsh);
            }
            i += 1;
        }

        // Infect the triangles in the holes. (slocate() takes a point here, where TetGen passes coordinates: the hole
        //   point is a temporary point, removed afterwards.)
        if holes > 0 {
            let holept = self.makepoint(UNUSEDVERTEX);
            for i in (0..3 * holes as usize).step_by(3) {
                *self.pt_mut(holept) = [holelist[i], holelist[i + 1], holelist[i + 2]];
                searchsh = self.recentsh;
                let loc = self.slocate(holept, &mut searchsh, 1, 1, 0);
                if loc != OUTSIDE {
                    self.sinfect(searchsh);
                    self.fl[CAVESHBDLIST].push(searchsh);
                }
            }
            self.pointdealloc(holept);
        }

        // Find and infect all exterior triangles.
        let mut i = 0usize;
        while i < self.fl[CAVESHBDLIST].len() {
            searchsh = self.fl[CAVESHBDLIST][i];
            searchsh.shver = 0;
            for _j in 0..3 {
                neighsh = self.spivot(searchsh);
                if neighsh.sh != NULL {
                    if !self.isshsubseg(searchsh) {
                        if !self.sinfected(neighsh) {
                            self.sinfect(neighsh);
                            self.fl[CAVESHBDLIST].push(neighsh);
                        }
                    } else {
                        self.sdissolve(neighsh); // Disconnect a protected face.
                    }
                }
                senextself(&mut searchsh);
            }
            i += 1;
        }

        // Delete exterior triangles, unmark interior triangles.
        for i in 0..self.fl[CAVESHLIST].len() {
            let parysh = self.fl[CAVESHLIST][i];
            if self.sinfected(parysh) {
                self.shellfacedealloc(SUBFACES, parysh.sh);
            } else {
                self.sunmarktest(parysh);
            }
        }

        self.fl[CAVESHLIST].clear();
        self.fl[CAVESHBDLIST].clear();
    }

    /// tetgen.cxx:14058 (1.6.1). Three points of the facet `facpoints` spanning a large triangle (a: the first point;
    /// b: the farthest from a; c: the one making the largest area), and `_above_point` set above it. Returns false if
    /// the points are coincident or collinear.
    pub fn get_first_triangle(&mut self, facpoints: PL, ppa: Option<(&mut Point, &mut Point, &mut Point)>) -> bool {
        let pa = self.pl[facpoints][0]; // a is the first point.
        let mut pb = NULL;
        let mut pc = NULL;
        let a = self.pt(pa);

        // Get a point b s.t. the length of [a, b] is maximal.
        let mut lab: Real = 0.0;
        for i in 1..self.pl[facpoints].len() {
            let ppt = self.pl[facpoints][i];
            let q = self.pt(ppt);
            let x = q[0] - a[0];
            let y = q[1] - a[1];
            let z = q[2] - a[2];
            let len = x * x + y * y + z * z;
            if len > lab {
                lab = len;
                pb = ppt;
            }
        }
        lab = lab.sqrt();
        if lab == 0.0 {
            // Warning:  All points of a facet are coincident (printed without -Q).
            return false;
        }

        // Get a point c s.t. the area of [a, b, c] is maximal.
        let bb = self.pt(pb);
        let v1 = [bb[0] - a[0], bb[1] - a[1], bb[2] - a[2]];
        let mut aa: Real = 0.0;
        let mut n = [0.0; 3];
        for i in 1..self.pl[facpoints].len() {
            let ppt = self.pl[facpoints][i];
            let q = self.pt(ppt);
            let v2 = [q[0] - a[0], q[1] - a[1], q[2] - a[2]];
            cross(&v1, &v2, &mut n);
            let area = dot(&n, &n);
            if area > aa {
                aa = area;
                pc = ppt;
            }
        }
        if aa == 0.0 {
            // All points are collinear. No above point.
            return false;
        }

        if self.set_above_point3(pa, pb, pc) == 0 {
            // set _above_point
            terminatetetgen(2);
        }

        if let Some((qa, qb, qc)) = ppa {
            // Return the three points.
            *qa = pa;
            *qb = pb;
            *qc = pc;
        }

        true
    }

    /// tetgen.cxx:14146 (1.6.1)
    ///
    /// Create a CDT for the facet. `ptlist` holds the vertices of the facet, `conlist` the
    /// segments as consecutive pairs of points (TetGen's arraypool of `point[2]`: item `i` is
    /// `conlist[2 * i], conlist[2 * i + 1]`). All segments created here get the marker -1.
    pub fn triangulate(&mut self, shmark: i32, ptlist: PL, conlist: PL, holes: i32, holelist: &[Real]) -> i32 {
        let mut searchsh: Face;
        let mut newsh: Face;
        let mut newseg: Face;
        let pa: Point;
        let pb: Point;
        let pc: Point;
        let mut iloc: i32;

        let ptobjects = self.pl[ptlist].len() as i64;
        let conobjects = (self.pl[conlist].len() / 2) as i64;

        if self.b.verbose > 2 {
            let mut s = format!("      f{}:  {} vertices, {} segments", shmark, ptobjects, conobjects);
            if holes > 0 {
                s.push_str(&format!(", {} holes", holes));
            }
            s.push('.');
            eprintln!("{}", s);
        }

        if ptobjects < 2 {
            // Not a segment or a facet.
            return 1;
        } else if ptobjects == 2 {
            let pa = self.pl[ptlist][0];
            let pb = self.pl[ptlist][1];
            if distance(&self.pt(pa), &self.pt(pb)) > 0.0 {
                // It is a single segment.
                newseg = self.makeshellface(SUBSEGS);
                self.setshvertices(newseg, pa, pb, NULL);
                self.setshellmark(newseg, -1);
            }
            if self.pointtype(pa) == VOLVERTEX {
                self.setpointtype(pa, FACETVERTEX);
            }
            if self.pointtype(pb) == VOLVERTEX {
                self.setpointtype(pb, FACETVERTEX);
            }
            return 1;
        } else if ptobjects == 3 {
            pa = self.pl[ptlist][0];
            pb = self.pl[ptlist][1];
            pc = self.pl[ptlist][2];
        } else {
            // Calculate an above point of this facet.
            let (mut qa, mut qb, mut qc) = (NULL, NULL, NULL);
            if !self.get_first_triangle(ptlist, Some((&mut qa, &mut qb, &mut qc))) {
                return 0; // The point set is degenerate.
            }
            pa = qa;
            pb = qb;
            pc = qc;
        }

        // Create an initial triangulation.
        newsh = self.makeshellface(SUBFACES);
        self.setshvertices(newsh, pa, pb, pc);
        self.setshellmark(newsh, shmark);
        self.recentsh = newsh;

        if self.pointtype(pa) == VOLVERTEX {
            self.setpointtype(pa, FACETVERTEX);
        }
        if self.pointtype(pb) == VOLVERTEX {
            self.setpointtype(pb, FACETVERTEX);
        }
        if self.pointtype(pc) == VOLVERTEX {
            self.setpointtype(pc, FACETVERTEX);
        }

        // Are there area constraints?
        if self.b.quality != 0 && !self.inp.facetconstraintlist.is_empty() {
            for i in 0..self.inp.numberoffacetconstraints as usize {
                if shmark == (self.inp.facetconstraintlist[i * 2] as i32) {
                    let area = self.inp.facetconstraintlist[i * 2 + 1];
                    self.setareabound(newsh, area);
                    break;
                }
            }
        }

        if ptobjects == 3 {
            // The triangulation only has one element.
            for _i in 0..3 {
                newseg = self.makeshellface(SUBSEGS);
                self.setshvertices(newseg, self.sorg(newsh), self.sdest(newsh), NULL);
                self.setshellmark(newseg, -1);
                self.ssbond(newsh, newseg);
                senextself(&mut newsh);
            }
            return 1;
        }

        // Triangulate the facet. It may not success (due to rounding error, or
        //   incorrect input data), use 'caveencshlist' and 'caveencseglist' are
        //   re-used to store all the newly created subfaces and segments. So we
        //   can clean them if the triangulation is not successful.
        self.fl[CAVEENCSHLIST].push(newsh);

        // Incrementally build the triangulation.
        self.pinfect(pa);
        self.pinfect(pb);
        self.pinfect(pc);
        let mut i: i64 = 0;
        while i < ptobjects {
            let ppt = self.pl[ptlist][i as usize];
            if !self.pinfected(ppt) {
                searchsh = self.recentsh; // Start from 'recentsh'.
                iloc = OUTSIDE;
                // Insert the vertex. Use Bowyer-Watson algo. Round the location.
                iloc = self.sinsertvertex(ppt, &mut searchsh, None, iloc, 1, 1);
                if iloc != ONVERTEX {
                    // Point inserted successfully.
                    if self.pointtype(ppt) == VOLVERTEX {
                        self.setpointtype(ppt, FACETVERTEX);
                    }
                    // Save the set of new subfaces.
                    for j in 0..self.fl[CAVESHBDLIST].len() {
                        // Get an old subface at edge [a, b].
                        let parysh = self.fl[CAVESHBDLIST][j];
                        searchsh = self.spivot(parysh); // The new subface [a, b, p].
                        // Do not save a deleted new face (degenerated).
                        if self.s(searchsh.sh).v[0] != NULL {
                            self.fl[CAVEENCSHLIST].push(searchsh);
                        }
                    }
                    // Delete all removed subfaces.
                    for j in 0..self.fl[CAVESHLIST].len() {
                        let parysh = self.fl[CAVESHLIST][j];
                        self.shellfacedealloc(SUBFACES, parysh.sh);
                    }
                    // Clear the global lists.
                    self.fl[CAVESHBDLIST].clear();
                    self.fl[CAVESHLIST].clear();
                    self.fl[CAVESEGSHLIST].clear();
                } else {
                    // The facet triangulation is failed.
                    break;
                }
            }
            i += 1;
        } // i
        self.puninfect(pa);
        self.puninfect(pb);
        self.puninfect(pc);

        if i < ptobjects {
            //The facet triangulation is failed. Clean the new subfaces.
            //  There is no new segment be created yet.
            for i in 0..self.fl[CAVEENCSHLIST].len() {
                let parysh = self.fl[CAVEENCSHLIST][i];
                if self.s(parysh.sh).v[0] != NULL {
                    self.shellfacedealloc(SUBFACES, parysh.sh);
                }
            }
            self.fl[CAVEENCSHLIST].clear();
            return 0;
        }

        // Insert the segments.
        let mut i: i64 = 0;
        while i < conobjects {
            let cons0 = self.pl[conlist][(2 * i) as usize];
            let cons1 = self.pl[conlist][(2 * i + 1) as usize];
            searchsh = self.recentsh;
            iloc = self.slocate(cons0, &mut searchsh, 1, 1, 0);
            if iloc != ONVERTEX {
                // Not found due to roundoff errors. Do a brute-force search.
                let mut bflag = false;
                self.subfaces.traversalinit();
                searchsh.sh = self.shellfacetraverse(SUBFACES);
                while searchsh.sh != NULL {
                    // Only search the subface in the same facet.
                    if self.shellmark(searchsh) == shmark {
                        let v = self.s(searchsh.sh).v;
                        if v[0] == cons0 {
                            searchsh.shver = 0;
                            bflag = true;
                        } else if v[1] == cons0 {
                            searchsh.shver = 2;
                            bflag = true;
                        } else if v[2] == cons0 {
                            searchsh.shver = 4;
                            bflag = true;
                        }
                    }
                    if bflag {
                        // [2019-12-03] The subface is not guaranteed to be coplanar,
                        //    only use "shmark" is not enough.
                        let pa = self.sorg(searchsh);
                        let pb = self.sdest(searchsh);
                        let pc = self.sapex(searchsh);
                        let chkori = self.orient3d(pa, pb, pc, cons1);
                        if chkori != 0.0 {
                            let mut len = distance(&self.pt(pa), &self.pt(pb));
                            len += distance(&self.pt(pb), &self.pt(pc));
                            len += distance(&self.pt(pc), &self.pt(pa));
                            len /= 3.0;
                            let len3 = len * len * len;
                            let eps = chkori.abs() / len3;
                            if eps < 1e-5 {
                                break; // They are almost coplanar.
                            }
                        } else {
                            break;
                        }
                        bflag = false; // not this subface.
                    }
                    searchsh.sh = self.shellfacetraverse(SUBFACES);
                }
            }
            if searchsh.sh != NULL {
                // Recover the segment. Some edges may be flipped.
                if self.sscoutsegment(&mut searchsh, cons1, 1, 1, 0) != SHAREEDGE {
                    break; // Fail to recover a segment.
                }
                // Save this newseg.
                newseg = self.sspivot(searchsh);
                self.fl[CAVEENCSEGLIST].push(newseg);
                if self.flipstack != 0 {
                    // Recover locally Delaunay edges.
                    self.lawsonflip();
                }
            } else {
                break; // Failed to find a segment.
            }
            i += 1;
        } // i

        if i < conobjects {
            for i in 0..self.fl[CAVEENCSHLIST].len() {
                let parysh = self.fl[CAVEENCSHLIST][i];
                if self.s(parysh.sh).v[0] != NULL {
                    self.shellfacedealloc(SUBFACES, parysh.sh);
                }
            }
            for i in 0..self.fl[CAVEENCSEGLIST].len() {
                let paryseg = self.fl[CAVEENCSEGLIST][i];
                if self.s(paryseg.sh).v[0] != NULL {
                    self.shellfacedealloc(SUBSEGS, paryseg.sh);
                }
            }
            self.fl[CAVEENCSHLIST].clear();
            self.fl[CAVEENCSEGLIST].clear();
            return 0;
        }

        // Remove exterior and hole triangles.
        self.scarveholes(holes, holelist);

        self.fl[CAVEENCSHLIST].clear();
        self.fl[CAVEENCSEGLIST].clear();
        1
    }

    /// tetgen.cxx:14412 (1.6.1)
    ///
    /// Remove redundant segments and create face links (face rings at segments). Uses
    /// `flippool` as a scratch pool: the faces at a segment are a linked list through
    /// `nextitem`, starting at `facelink`.
    pub fn unifysegments(&mut self) {
        let mut facelink: u32 = 0;
        let mut newlinkitem: u32;
        let mut f1: u32;
        let mut f2: u32;
        let mut facperverlist: Vec<Face> = Vec::new();
        let mut sface: Face;
        let mut subsegloop = Face::default();
        let mut testseg: Face;
        let mut torg: Point;
        let mut tdest: Point;
        let mut ori1: Real;
        let mut ori2: Real;
        let mut n1 = [0.0; 3];
        let mut n2 = [0.0; 3];
        let mut cosang: Real;
        let mut ang: Real;
        let mut idx2faclist: Vec<i32> = Vec::new();
        let mut idx: i32;

        if self.b.verbose > 1 {
            eprintln!("  Unifying segments.");
        }
        // Create a mapping from vertices to subfaces.
        self.makepoint2submap(SUBFACES, &mut idx2faclist, &mut facperverlist);

        subsegloop.shver = 0;
        self.subsegs.traversalinit();
        subsegloop.sh = self.shellfacetraverse(SUBSEGS);
        while subsegloop.sh != NULL {
            torg = self.sorg(subsegloop);
            tdest = self.sdest(subsegloop);

            idx = self.pointmark(torg) - self.inp.firstnumber;
            // Loop through the set of subfaces containing 'torg'.  Get all the
            //   subfaces containing the edge (torg, tdest). Save and order them
            //   in 'sfacelist', the ordering is defined by the right-hand rule
            //   with thumb points from torg to tdest.
            let mut k = idx2faclist[idx as usize];
            while k < idx2faclist[(idx + 1) as usize] {
                sface = facperverlist[k as usize];
                k += 1;
                // The face may be deleted if it is a duplicated face.
                if self.s(sface.sh).v[0] == NULL {
                    continue;
                }
                // Search the edge torg->tdest.
                if self.sdest(sface) != tdest {
                    senext2self(&mut sface);
                    sesymself(&mut sface);
                }
                if self.sdest(sface) != tdest {
                    continue;
                }

                // Save the face f in facelink.
                if self.flippool.items() >= 2 {
                    f1 = facelink;
                    let mut m: i64 = 0;
                    while m < self.flippool.items() - 1 {
                        f2 = self.flippool[f1].nextitem;
                        let f1ss = self.flippool[f1].ss;
                        let f2ss = self.flippool[f2].ss;
                        ori1 = self.facedihedral(torg, tdest, self.sapex(f1ss), self.sapex(f2ss));
                        ori2 = self.facedihedral(torg, tdest, self.sapex(f1ss), self.sapex(sface));
                        if ori1 >= ori2 {
                            break; // insert this face between f1 and f2.
                        }
                        // Go to the next item;
                        f1 = f2;
                        m += 1;
                    } // for (m = 0; ...)
                    // Insert sface between f1 and f2.
                    newlinkitem = self.flippool.alloc();
                    let next = self.flippool[f1].nextitem;
                    self.flippool[newlinkitem].ss = sface;
                    self.flippool[newlinkitem].nextitem = next;
                    self.flippool[f1].nextitem = newlinkitem;
                } else if self.flippool.items() == 1 {
                    f1 = facelink;
                    // Add this face into link.
                    newlinkitem = self.flippool.alloc();
                    self.flippool[newlinkitem].ss = sface;
                    self.flippool[newlinkitem].nextitem = 0;
                    self.flippool[f1].nextitem = newlinkitem;
                } else {
                    // The first face.
                    newlinkitem = self.flippool.alloc();
                    self.flippool[newlinkitem].ss = sface;
                    self.flippool[newlinkitem].nextitem = 0;
                    facelink = newlinkitem;
                }
            } // for (k = idx2faclist[idx]; ...)

            // Set the connection between this segment and faces containing it,
            //   at the same time, remove redundant segments.
            f1 = facelink;
            let mut k: i64 = 0;
            while k < self.flippool.items() {
                let f1ss = self.flippool[f1].ss;
                testseg = self.sspivot(f1ss);
                // If 'testseg' is not 'subsegloop' and is not dead, it is redundant.
                if (testseg.sh != subsegloop.sh) && (self.s(testseg.sh).v[0] != NULL) {
                    self.shellfacedealloc(SUBSEGS, testseg.sh);
                }
                // Bonds the subface and the segment together.
                self.ssbond(f1ss, subsegloop);
                f1 = self.flippool[f1].nextitem;
                k += 1;
            }

            // Create the face ring at the segment.
            if self.flippool.items() > 1 {
                f1 = facelink;
                let mut k: i64 = 1;
                while k <= self.flippool.items() {
                    if k < self.flippool.items() {
                        f2 = self.flippool[f1].nextitem;
                    } else {
                        f2 = facelink;
                    }
                    let f1ss = self.flippool[f1].ss;
                    let f2ss = self.flippool[f2].ss;
                    // Calculate the dihedral angle between the two facet.
                    self.facenormal(torg, tdest, self.sapex(f1ss), &mut n1, 1, None);
                    self.facenormal(torg, tdest, self.sapex(f2ss), &mut n2, 1, None);
                    cosang = dot(&n1, &n2) / (dot(&n1, &n1).sqrt() * dot(&n2, &n2).sqrt());
                    // Rounding.
                    if cosang > 1.0 {
                        cosang = 1.0;
                    } else if cosang < -1.0 {
                        cosang = -1.0;
                    }
                    ang = cosang.acos();
                    // (1.6.1 no longer reports two facets at an angle below `facet_overlap_ang_tol` here.)
                    // Record the smallest input dihedral angle.
                    if ang < self.min_input_facet_dihed {
                        self.min_input_facet_dihed = ang;
                    }
                    self.sbond1(f1ss, f2ss);
                    f1 = f2;
                    k += 1;
                }
            }

            self.flippool.restart();

            // Are there length constraints?
            if self.b.quality != 0 && !self.inp.segmentconstraintlist.is_empty() {
                for k in 0..self.inp.numberofsegmentconstraints as usize {
                    let e1 = self.inp.segmentconstraintlist[k * 3] as i32;
                    let e2 = self.inp.segmentconstraintlist[k * 3 + 1] as i32;
                    if ((self.pointmark(torg) == e1) && (self.pointmark(tdest) == e2)) || ((self.pointmark(torg) == e2) && (self.pointmark(tdest) == e1)) {
                        let len = self.inp.segmentconstraintlist[k * 3 + 2];
                        self.setareabound(subsegloop, len);
                        break;
                    }
                }
            }

            subsegloop.sh = self.shellfacetraverse(SUBSEGS);
        }
    }

    /// tetgen.cxx:14576 (1.6.1)
    ///
    /// Identify the input edges (`in->edgelist`) in the surface mesh and make them segments. (TetGen bug, reproduced:
    /// the loop over the segment length constraints (`-q` with a `.var` file) reuses the index `i` of the loop over
    /// the edges, and it reads `pa`, `pb` of an earlier edge when the edge already was a segment.)
    pub fn identifyinputedges(&mut self, idx2verlist: &[Point]) {
        let mut shperverlist: Vec<Face> = Vec::new();
        let mut idx2shlist: Vec<i32> = Vec::new();
        let mut searchsh: Face;
        let mut neighsh: Face;
        let mut segloop: Face;
        let mut checkseg: Face;
        let mut newseg: Face;
        let mut checkpt: Point;
        let mut pa: Point = NULL;
        let mut pb: Point = NULL;
        let mut edgemarker: i32;
        let mut idx: i32;

        if self.b.quiet == 0 {
            eprintln!("Inserting edges ...");
        }

        // Construct a map from points to subfaces.
        self.makepoint2submap(SUBFACES, &mut idx2shlist, &mut shperverlist);

        // Process the set of input edges.
        let mut i: i32 = 0;
        while i < self.inp.numberofedges {
            let e0 = (i << 1) as usize;
            if self.inp.edgelist[e0] == self.inp.edgelist[e0 + 1] {
                if self.b.quiet == 0 {
                    eprintln!("Warning:  Edge #{} is degenerated. Skipped.", i);
                }
                i += 1;
                continue; // Skip a degenerated edge.
            } else if self.dupverts > 0 {
                // Replace duplicated vertices.
                for j in 0..2 {
                    checkpt = idx2verlist[self.inp.edgelist[e0 + j] as usize];
                    if self.pointtype(checkpt) == DUPLICATEDVERTEX {
                        let meshpt = self.point2ppt(checkpt);
                        self.inp.edgelist[e0 + j] = self.pointmark(meshpt);
                    }
                }
            }
            let endpts = [self.inp.edgelist[e0], self.inp.edgelist[e0 + 1]];
            // Recall that all existing segments have a default marker '-1'.
            // We assign all identified segments a default marker '-2'.
            edgemarker = if let Some(list) = &self.inp.edgemarkerlist { list[i as usize] } else { -2 };

            // Find a face contains the edge.
            newseg = Face::default();
            searchsh = Face::default();
            idx = endpts[0] - self.inp.firstnumber;
            for j in idx2shlist[idx as usize]..idx2shlist[idx as usize + 1] {
                checkpt = self.sdest(shperverlist[j as usize]);
                if self.pointmark(checkpt) == endpts[1] {
                    searchsh = shperverlist[j as usize];
                    break; // Found.
                } else {
                    checkpt = self.sapex(shperverlist[j as usize]);
                    if self.pointmark(checkpt) == endpts[1] {
                        searchsh = senext2(shperverlist[j as usize]);
                        sesymself(&mut searchsh);
                        break;
                    }
                }
            } // j

            if searchsh.sh != NULL {
                // Check if this edge is already a segment of the mesh.
                checkseg = self.sspivot(searchsh);
                if checkseg.sh != NULL {
                    // This segment already exist.
                    newseg = checkseg;
                } else {
                    // Create a new segment at this edge.
                    pa = self.sorg(searchsh);
                    pb = self.sdest(searchsh);
                    newseg = self.makeshellface(SUBSEGS);
                    self.setshvertices(newseg, pa, pb, NULL);
                    self.ssbond(searchsh, newseg);
                    neighsh = self.spivot(searchsh);
                    if neighsh.sh != NULL {
                        self.ssbond(neighsh, newseg);
                    }
                }
            } else {
                // It is a dangling segment (not belong to any facets).
                // Get the two endpoints of this segment.
                pa = idx2verlist[endpts[0] as usize];
                pb = idx2verlist[endpts[1] as usize];
                if pa == pb {
                    if self.b.quiet == 0 {
                        eprintln!("Warning:  Edge #{} is degenerated. Skipped.", i);
                    }
                    i += 1;
                    continue;
                }
                // Check if segment [a,b] already exists.
                // TODO: Change the brute-force search. Slow!
                self.subsegs.traversalinit();
                segloop = Face { sh: self.shellfacetraverse(SUBSEGS), shver: 0 };
                while segloop.sh != NULL {
                    let ppt = self.s(segloop.sh).v;
                    if ((ppt[0] == pa) && (ppt[1] == pb)) || ((ppt[0] == pb) && (ppt[1] == pa)) {
                        // Found!
                        newseg = segloop;
                        break;
                    }
                    segloop.sh = self.shellfacetraverse(SUBSEGS);
                }
                if newseg.sh == NULL {
                    newseg = self.makeshellface(SUBSEGS);
                    self.setshvertices(newseg, pa, pb, NULL);
                }
            }

            self.setshellmark(newseg, edgemarker);

            if self.b.quality != 0 && !self.inp.segmentconstraintlist.is_empty() {
                // (TetGen reuses `i` here.)
                i = 0;
                while i < self.inp.numberofsegmentconstraints {
                    let e1 = self.inp.segmentconstraintlist[(i * 3) as usize] as i32;
                    let e2 = self.inp.segmentconstraintlist[(i * 3 + 1) as usize] as i32;
                    if ((self.pointmark(pa) == e1) && (self.pointmark(pb) == e2)) || ((self.pointmark(pa) == e2) && (self.pointmark(pb) == e1)) {
                        let len = self.inp.segmentconstraintlist[(i * 3 + 2) as usize];
                        self.setareabound(newseg, len);
                        break;
                    }
                    i += 1;
                }
            }
            i += 1;
        } // i
    }

    /// tetgen.cxx:14714 (1.6.1)
    ///
    /// mergefacets()    Merge adjacent facets. (TetGen keeps the cosine of the dihedral angle at a segment in the
    /// segment's `sh[6]`, a pointer into an array it deletes at the end; the port keeps them in a map.)
    pub fn mergefacets(&mut self) {
        let mut parentsh: Face;
        let mut neighsh: Face;
        let mut neineish: Face;
        let mut segloop: Face;
        let (mut pa, mut pb, mut pc, mut pd): (Point, Point, Point, Point);
        let mut n1 = [0.0; 3];
        let mut n2 = [0.0; 3];
        let mut cosang: Real;
        let mut cosang_tol: Real;

        // Allocate an array to save calcaulated dihedral angles at segments.
        let mut dihedangarray: std::collections::HashMap<u32, Real> = std::collections::HashMap::new();

        // First, remove coplanar segments.
        // The dihedral angle bound for two different facets.
        cosang_tol = (self.b.facet_separate_ang_tol / 180.0 * PI).cos();

        self.subsegs.traversalinit();
        segloop = Face { sh: self.shellfacetraverse(SUBSEGS), shver: 0 };
        while segloop.sh != NULL {
            // Only remove a segment if it has a marker '-1'.
            if self.shellmark(segloop) != -1 {
                segloop.sh = self.shellfacetraverse(SUBSEGS);
                continue;
            }
            parentsh = self.spivot(segloop);
            if parentsh.sh != NULL {
                neighsh = self.spivot(parentsh);
                if neighsh.sh != NULL {
                    neineish = self.spivot(neighsh);
                    if neineish.sh == parentsh.sh {
                        // Exactly two subfaces at this segment.
                        // Only merge them if they have the same boundary marker.
                        if self.shellmark(parentsh) == self.shellmark(neighsh) {
                            pa = self.sorg(segloop);
                            pb = self.sdest(segloop);
                            pc = self.sapex(parentsh);
                            pd = self.sapex(neighsh);
                            // Calculate the dihedral angle at the segment [a,b].
                            self.facenormal(pa, pb, pc, &mut n1, 1, None);
                            self.facenormal(pa, pb, pd, &mut n2, 1, None);
                            cosang = dot(&n1, &n2) / (dot(&n1, &n1).sqrt() * dot(&n2, &n2).sqrt());
                            if cosang < cosang_tol {
                                self.ssdissolve(parentsh);
                                self.ssdissolve(neighsh);
                                self.shellfacedealloc(SUBSEGS, segloop.sh);
                                // Add the edge to flip stack.
                                self.flipshpush(&parentsh);
                            } else {
                                // Save 'cosang' to avoid re-calculate it.
                                // Re-use the pointer at the first segment.
                                dihedangarray.insert(segloop.sh, cosang);
                            }
                        }
                    } // if (neineish.sh == parentsh.sh)
                }
            }
            segloop.sh = self.shellfacetraverse(SUBSEGS);
        }

        // Second, remove ridge segments at small angles.
        // The dihedral angle bound for two different facets.
        cosang_tol = (self.b.facet_small_ang_tol / 180.0 * PI).cos();
        let cosang_sep_tol = ((self.b.facet_separate_ang_tol - 5.0) / 180.0 * PI).cos();
        let mut shloop: Face;
        let mut seg1: Face;
        let mut seg2: Face;
        let mut cosang1: Real;
        let mut cosang2: Real;

        self.subfaces.traversalinit();
        shloop = Face { sh: self.shellfacetraverse(SUBFACES), shver: 0 };
        while shloop.sh != NULL {
            for _i in 0..3 {
                if self.isshsubseg(shloop) {
                    neighsh = senext(shloop);
                    if self.isshsubseg(neighsh) {
                        // Found two segments sharing at one vertex.
                        // Check if they form a small angle.
                        pa = self.sorg(shloop);
                        pb = self.sdest(shloop);
                        pc = self.sapex(shloop);
                        let (xa, xb, xc) = (self.pt(pa), self.pt(pb), self.pt(pc));
                        for j in 0..3 {
                            n1[j] = xa[j] - xb[j];
                        }
                        for j in 0..3 {
                            n2[j] = xc[j] - xb[j];
                        }
                        cosang = dot(&n1, &n2) / (dot(&n1, &n1).sqrt() * dot(&n2, &n2).sqrt());
                        if cosang > cosang_tol {
                            // Found a small angle.
                            segloop = Face::default();
                            seg1 = self.sspivot(shloop);
                            seg2 = self.sspivot(neighsh);
                            cosang1 = dihedangarray.get(&seg1.sh).copied().unwrap_or(1.0); // 1.0: 0 degree;
                            cosang2 = dihedangarray.get(&seg2.sh).copied().unwrap_or(1.0); // 1.0: 0 degree;
                            if cosang1 < cosang_sep_tol {
                                if cosang2 < cosang_sep_tol {
                                    if cosang1 < cosang2 {
                                        segloop = seg1;
                                    } else {
                                        segloop = seg2;
                                    }
                                } else {
                                    segloop = seg1;
                                }
                            } else {
                                if cosang2 < cosang_sep_tol {
                                    segloop = seg2;
                                }
                            }
                            if segloop.sh != NULL {
                                // Remove this segment.
                                segloop.shver = 0;
                                parentsh = self.spivot(segloop);
                                neighsh = self.spivot(parentsh);
                                self.ssdissolve(parentsh);
                                self.ssdissolve(neighsh);
                                self.shellfacedealloc(SUBSEGS, segloop.sh);
                                // Add the edge to flip stack.
                                self.flipshpush(&parentsh);
                                break;
                            }
                        }
                    } // if (isshsubseg)
                } // if (isshsubseg)
                senextself(&mut shloop);
            }
            shloop.sh = self.shellfacetraverse(SUBFACES);
        }

        if self.flipstack != NULL {
            self.lawsonflip(); // Recover Delaunayness.
        }
    }

    /// tetgen.cxx:14865 (1.6.1)
    ///
    /// Create a surface mesh of the input PLC.
    pub fn meshsurface(&mut self) {
        let mut idx2verlist: Vec<Point> = Vec::new();
        let mut tstart: Point;
        let mut tend: Point;
        let mut end1: i32;
        let mut end2: i32;

        if self.b.quiet == 0 {
            eprintln!("Creating surface mesh ...");
        }

        // Create a map from indices to points.
        self.makeindex2pointmap(&mut idx2verlist);

        // Initialize arrays (block size: 2^8 = 256).
        let ptlist = self.pl.alloc();
        // Two points per segment.
        let conlist = self.pl.alloc();

        // Loop the facet list, triangulate each facet.
        let mut shmark = 1;
        while shmark <= self.inp.numberoffacets {
            // Get a facet F.
            let fi = (shmark - 1) as usize;

            // Process the duplicated points first, they are marked with type
            //   DUPLICATEDVERTEX.  If p and q are duplicated, and p'index > q's,
            //   then p is substituted by q.
            if self.dupverts > 0 {
                // Loop all polygons of this facet.
                for i in 0..self.inp.facetlist[fi].polygonlist.len() {
                    // Loop other vertices of this polygon.
                    for j in 0..self.inp.facetlist[fi].polygonlist[i].vertexlist.len() {
                        end1 = self.inp.facetlist[fi].polygonlist[i].vertexlist[j];
                        tstart = idx2verlist[end1 as usize];
                        if tstart == NULL {
                            terminatetetgen(10); // Report an input error!
                        }
                        if self.pointtype(tstart) == DUPLICATEDVERTEX {
                            // Reset the index of vertex-j.
                            tend = self.point2ppt(tstart);
                            end2 = self.pointmark(tend);
                            self.inp.facetlist[fi].polygonlist[i].vertexlist[j] = end2;
                        }
                    }
                }
            }

            // Loop polygons of F, get the set of vertices and segments.
            for i in 0..self.inp.facetlist[fi].polygonlist.len() {
                // Get a polygon.
                let numberofvertices = self.inp.facetlist[fi].polygonlist[i].vertexlist.len();
                // Get the first vertex.
                end1 = self.inp.facetlist[fi].polygonlist[i].vertexlist[0];
                if (end1 < self.inp.firstnumber) || (end1 >= self.inp.firstnumber + self.inp.numberofpoints) {
                    if self.b.quiet == 0 {
                        eprintln!("Warning:  Invalid the 1st vertex {} of polygon {} in facet {}.", end1, i + 1, shmark);
                    }
                    continue; // Skip this polygon.
                }
                tstart = idx2verlist[end1 as usize];
                if tstart == NULL {
                    terminatetetgen(10); // Report an input error!
                }
                // Add tstart to V if it haven't been added yet.
                if !self.pinfected(tstart) {
                    self.pinfect(tstart);
                    self.pl[ptlist].push(tstart);
                }
                // Loop other vertices of this polygon.
                for j in 1..=numberofvertices {
                    // get a vertex.
                    if j < numberofvertices {
                        end2 = self.inp.facetlist[fi].polygonlist[i].vertexlist[j];
                    } else {
                        end2 = self.inp.facetlist[fi].polygonlist[i].vertexlist[0]; // Form a loop from last to first.
                    }
                    if (end2 < self.inp.firstnumber) || (end2 >= self.inp.firstnumber + self.inp.numberofpoints) {
                        if self.b.quiet == 0 {
                            eprintln!("Warning:  Invalid vertex {} in polygon {} in facet {}.", end2, i + 1, shmark);
                        }
                    } else {
                        if end1 != end2 {
                            // 'end1' and 'end2' form a segment.
                            tend = idx2verlist[end2 as usize];
                            // Add tstart to V if it haven't been added yet.
                            if !self.pinfected(tend) {
                                self.pinfect(tend);
                                self.pl[ptlist].push(tend);
                            }
                            // Save the segment in S (conlist).
                            self.pl[conlist].push(tstart);
                            self.pl[conlist].push(tend);
                            // Set the start for next continuous segment.
                            end1 = end2;
                            tstart = tend;
                        } else {
                            // Two identical vertices mean an isolated vertex of F.
                            if numberofvertices > 2 {
                                // This may be an error in the input, anyway, we can continue
                                //   by simply skipping this segment.
                                if self.b.quiet == 0 {
                                    eprintln!("Warning:  Polygon {} has two identical verts in facet {}.", i + 1, shmark);
                                }
                            }
                            // Ignore this vertex.
                        }
                    }
                    // Is the polygon degenerate (a segment or a vertex)?
                    if numberofvertices == 2 {
                        break;
                    }
                }
            }
            // Unmark vertices.
            for i in 0..self.pl[ptlist].len() {
                let pnewpt = self.pl[ptlist][i];
                self.puninfect(pnewpt);
            }

            // Triangulate F into a CDT.
            // If in->facetmarklist is NULL, use the default marker -1.
            let mark = if let Some(list) = &self.inp.facetmarkerlist { list[fi] } else { -1 };
            let holelist = self.inp.facetlist[fi].holelist.clone();
            let numberofholes = (holelist.len() / 3) as i32;
            self.triangulate(mark, ptlist, conlist, numberofholes, &holelist);

            // Clear working lists.
            self.pl[ptlist].clear();
            self.pl[conlist].clear();
            shmark += 1;
        }

        // Remove redundant segments and build the face links.
        self.unifysegments();
        if self.inp.numberofedges > 0 {
            // There are input segments. Insert them.
            self.identifyinputedges(&idx2verlist);
        }
        if self.b.diagnose == 0 && self.b.nomergefacet == 0 && self.b.nobisect == 0 {
            // No -d -M -Y
            // Merge coplanar facets.
            self.mergefacets();
        }

        // Mark all segment vertices to be RIDGEVERTEX.
        self.subsegs.traversalinit();
        let mut segloop = Face { sh: self.shellfacetraverse(SUBSEGS), shver: 0 };
        while segloop.sh != NULL {
            let ppt = self.s(segloop.sh).v;
            for i in 0..2 {
                self.setpointtype(ppt[i], RIDGEVERTEX);
            }
            segloop.sh = self.shellfacetraverse(SUBSEGS);
        }

        if self.b.object == ObjectType::Stl {
            // Remove redundant vertices (for .stl input mesh).
            self.jettisonnodes();
            // Update the number of input vertices.
            self.inp.numberofpoints = self.points.items as i32;
        }
        // (Was: `if (b->object == tetgenbehavior::STL) jettisonnodes();` not ported — the input is
        // never read from an .stl file here (Behavior has no `object`).

        if self.b.verbose != 0 {
            eprintln!("  {} ({}) subfaces (segments).", self.subfaces.items, self.subsegs.items);
        }

        // The total number of iunput segments.
        self.insegments = self.subsegs.items;

        self.pl.free(ptlist);
        self.pl.free(conlist);
    }
}
