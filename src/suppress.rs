//! Steiner point suppression, boundary recovery driver and exterior removal
//! (tetgen.cxx, `steiner_cxx`, second part, and `reconstruct_cxx`: `carveholes`).
//!
//! Port of TetGen 1.6.1 by Hang Si (WIAS Berlin): `recoverboundary`, `removevertexbyflips`, `getvertexstar`, `getedge`,
//! `reduceedgesatvertex`, `suppressbdrysteinerpoint`, `suppresssteinerpoints`, `carveholes`. AGPL-3.0-or-later.

use crate::mesh::*;

impl TetgenMesh {
    /// tetgen.cxx:21764 (1.6.1)
    ///
    /// `getvertexstar()`: return the star of a vertex. If `fullstar` is set, return the complete
    /// star; otherwise only the part of the star bounded by facets. `tetlist` returns the tets in
    /// the star, each at the face opposite to `searchpt`. `vertlist` returns the vertices of the
    /// star (excluding `searchpt`). `shlist` returns the subfaces in the star, each facing the
    /// interior of the star.
    pub fn getvertexstar(&mut self, fullstar: i32, searchpt: Point, tetlist: TL, vertlist: Option<PL>, shlist: Option<FL>) -> i32 {
        let mut searchtet;
        let mut neightet;
        let mut checksh;
        let mut pt;
        let mut collectflag;
        let j;

        searchtet = self.point2tetorg(searchpt);

        // Go to the opposite face (the link face) of the vertex.
        enextesymself(&mut searchtet);
        self.infect(searchtet); // Collect this tet (link face).
        self.tl[tetlist].push(searchtet);
        if let Some(vl) = vertlist {
            // Collect three (link) vertices.
            j = searchtet.ver & 3; // The current vertex index.
            for i in 1..4usize {
                pt = self.t(searchtet.tet).v[(j + i) % 4];
                self.pinfect(pt);
                self.pl[vl].push(pt);
            }
        }

        collectflag = 1;
        neightet = esym(searchtet);
        if self.issubface(neightet) {
            if let Some(sl) = shlist {
                checksh = self.tspivot(neightet);
                if !self.sinfected(checksh) {
                    // Collect this subface (link edge).
                    self.sinfect(checksh);
                    self.fl[sl].push(checksh);
                }
            }
            if fullstar == 0 {
                collectflag = 0;
            }
        }
        if collectflag != 0 {
            self.fsymself(&mut neightet); // Goto the adj tet of this face.
            esymself(&mut neightet); // Goto the oppo face of this vertex.
            self.infect(neightet); // Collect this tet (link face).
            self.tl[tetlist].push(neightet);
            if let Some(vl) = vertlist {
                // Collect its apex.
                pt = self.apex(neightet);
                self.pinfect(pt);
                self.pl[vl].push(pt);
            }
        }

        // Continue to collect all tets in the star.
        let mut i = 0usize;
        while i < self.tl[tetlist].len() {
            searchtet = self.tl[tetlist][i];
            // 'searchtet' is a face opposite to 'searchpt', and the neighbor tet at the current
            //   edge is already collected. Check the neighbors at the other two edges.
            for _j in 0..2 {
                collectflag = 1;
                enextself(&mut searchtet);
                neightet = esym(searchtet);
                if self.issubface(neightet) {
                    if let Some(sl) = shlist {
                        checksh = self.tspivot(neightet);
                        if !self.sinfected(checksh) {
                            // Collect this subface (link edge).
                            self.sinfect(checksh);
                            self.fl[sl].push(checksh);
                        }
                    }
                    if fullstar == 0 {
                        collectflag = 0;
                    }
                }
                if collectflag != 0 {
                    self.fsymself(&mut neightet);
                    if !self.infected(neightet) {
                        esymself(&mut neightet); // Go to the face opposite to 'searchpt'.
                        self.infect(neightet);
                        self.tl[tetlist].push(neightet);
                        if let Some(vl) = vertlist {
                            // Check if a vertex is collected.
                            pt = self.apex(neightet);
                            if !self.pinfected(pt) {
                                self.pinfect(pt);
                                self.pl[vl].push(pt);
                            }
                        }
                    }
                }
            } // j
            i += 1;
        } // i

        // Uninfect the list of tets and vertices.
        for i in 0..self.tl[tetlist].len() {
            let parytet = self.tl[tetlist][i];
            self.uninfect(parytet);
        }

        if let Some(vl) = vertlist {
            for i in 0..self.pl[vl].len() {
                let parypt = self.pl[vl][i];
                self.puninfect(parypt);
            }
        }

        if let Some(sl) = shlist {
            for i in 0..self.fl[sl].len() {
                let parysh = self.fl[sl][i];
                self.suninfect(parysh);
            }
        }

        self.tl[tetlist].len() as i32
    }

    /// tetgen.cxx:21906 (1.6.1)
    ///
    /// `getedge()`: get a tet having the two endpoints. Searches the second vertex in the link
    /// faces of the first vertex (`cavebdrylist` is re-used). Used when the mesh is non-convex.
    pub fn getedge(&mut self, e1: Point, e2: Point, tedge: &mut TriFace) -> i32 {
        let mut searchtet;
        let mut neightet;
        let mut pt;
        let mut done;

        if e1 == NULL || e2 == NULL {
            return 0;
        }
        if (self.pointtype(e1) == UNUSEDVERTEX) || (self.pointtype(e2) == UNUSEDVERTEX) {
            return 0;
        }

        // Quickly check if 'tedge' is just this edge.
        if !self.isdeadtet(*tedge) {
            if self.org(*tedge) == e1 {
                if self.dest(*tedge) == e2 {
                    return 1;
                }
            } else if self.org(*tedge) == e2 {
                if self.dest(*tedge) == e1 {
                    esymself(tedge);
                    return 1;
                }
            }
        }

        // Search for the edge [e1, e2].
        *tedge = self.point2tetorg(e1);
        self.finddirection(tedge, e2);
        if self.dest(*tedge) == e2 {
            return 1;
        } else {
            // Search for the edge [e2, e1].
            *tedge = self.point2tetorg(e2);
            self.finddirection(tedge, e1);
            if self.dest(*tedge) == e1 {
                esymself(tedge);
                return 1;
            }
        }

        // Go to the link face of e1.
        searchtet = self.point2tetorg(e1);
        enextesymself(&mut searchtet);
        let tetlist = CAVEBDRYLIST;

        // Search e2.
        for _i in 0..3 {
            pt = self.apex(searchtet);
            if pt == e2 {
                // Found. 'searchtet' is [#,#,e2,e1].
                *tedge = eorgoppo(searchtet); // [e1,e2,#,#].
                return 1;
            }
            enextself(&mut searchtet);
        }

        // Get the adjacent link face at 'searchtet'.
        neightet = self.fnext(searchtet);
        esymself(&mut neightet);
        pt = self.apex(neightet);
        if pt == e2 {
            // Found. 'neightet' is [#,#,e2,e1].
            *tedge = eorgoppo(neightet); // [e1,e2,#,#].
            return 1;
        }

        // Continue searching in the link face of e1.
        self.infect(searchtet);
        self.tl[tetlist].push(searchtet);
        self.infect(neightet);
        self.tl[tetlist].push(neightet);

        done = 0;

        let mut i = 0usize;
        while (i < self.tl[tetlist].len()) && done == 0 {
            searchtet = self.tl[tetlist][i];
            let mut j = 0;
            while (j < 2) && done == 0 {
                enextself(&mut searchtet);
                neightet = self.fnext(searchtet);
                if !self.infected(neightet) {
                    esymself(&mut neightet);
                    pt = self.apex(neightet);
                    if pt == e2 {
                        // Found. 'neightet' is [#,#,e2,e1].
                        *tedge = eorgoppo(neightet);
                        done = 1;
                    } else {
                        self.infect(neightet);
                        self.tl[tetlist].push(neightet);
                    }
                }
                j += 1;
            } // j
            i += 1;
        } // i

        // Uninfect the list of visited tets.
        for i in 0..self.tl[tetlist].len() {
            let parytet = self.tl[tetlist][i];
            self.uninfect(parytet);
        }
        self.tl[tetlist].clear();

        done
    }

    /// tetgen.cxx:22028 (1.6.1)
    ///
    /// `reduceedgesatvertex()`: reduce the number of edges at a given vertex. `endptlist`
    /// contains the endpoints of edges connecting at the vertex.
    pub fn reduceedgesatvertex(&mut self, startpt: Point, endptlist: PL, fc: &mut FlipConstraints) -> i32 {
        let mut searchtet = TriFace::default();
        let mut dir;
        let mut reduceflag;
        let mut count;
        let mut n;

        fc.remvert = startpt;
        fc.checkflipeligibility = 1;

        loop {
            count = 0;

            let mut i: i64 = 0;
            while i < self.pl[endptlist].len() as i64 {
                let pendpt = self.pl[endptlist][i as usize];
                if pendpt == DUMMYPOINT {
                    i += 1;
                    continue; // Do not reduce a virtual edge.
                }
                reduceflag = 0;
                // Find the edge.
                if self.nonconvex != 0 {
                    if self.getedge(startpt, pendpt, &mut searchtet) != 0 {
                        dir = ACROSSVERT;
                    } else {
                        // The edge does not exist (was flipped).
                        dir = INTERSECT;
                    }
                } else {
                    searchtet = self.point2tetorg(startpt);
                    dir = self.finddirection(&mut searchtet, pendpt);
                }
                if dir == ACROSSVERT {
                    if self.dest(searchtet) == pendpt {
                        // Do not flip a segment.
                        if !self.issubseg(searchtet) {
                            n = self.removeedgebyflips(&mut searchtet, fc);
                            if n == 2 {
                                reduceflag = 1;
                            }
                        }
                    } else {
                        terminatetetgen(2);
                    }
                } else {
                    // The edge has been flipped.
                    reduceflag = 1;
                }
                if reduceflag != 0 {
                    count += 1;
                    // Move the last vertex into this slot.
                    let j = self.pl[endptlist].len() - 1;
                    let parypt = self.pl[endptlist][j];
                    self.pl[endptlist][i as usize] = parypt;
                    self.pl[endptlist].pop();
                    i -= 1;
                }
                i += 1;
            } // i

            if count == 0 {
                // No edge is reduced.
                break;
            }
        } // while (1)

        self.pl[endptlist].len() as i32
    }

    /// tetgen.cxx:22118 (1.6.1)
    ///
    /// `removevertexbyflips()`: remove a vertex by a sequence of flips (a simple edge reduce
    /// method: flip any non-segment edge at p). There is no guarantee that p can be removed
    /// unless the mesh is Delaunay.
    pub fn removevertexbyflips(&mut self, steinerpt: Point, fc: &mut FlipConstraints) -> bool {
        let mut fliptets: Vec<TriFace>;
        let mut wrktets = [TriFace::default(); 4];
        let mut searchtet = TriFace::default();
        let mut spintet;
        let mut neightet = TriFace::default();
        let mut parentsh;
        let mut spinsh;
        let mut leftseg = Face::default();
        let mut rightseg = Face::default();
        let mut checkseg;
        let mut lpt: Point = NULL;
        let mut rpt: Point = NULL;
        let mut apexpt;
        let vt: VertType;
        let mut loc: LocateResult = UNKNOWN;
        let mut valence;
        let mut removeflag;
        let slawson;
        let mut n;
        let mut i;

        vt = self.pointtype(steinerpt);

        if vt == FREESEGVERTEX {
            leftseg = sdecode(self.point2sh(steinerpt));
            if leftseg.sh == NULL {
                terminatetetgen(2);
            }
            leftseg.shver = 0;
            if self.sdest(leftseg) == steinerpt {
                rightseg = senext(leftseg);
                self.spivotself(&mut rightseg);
                if rightseg.sh == NULL {
                    terminatetetgen(2);
                }
                rightseg.shver = 0;
                if self.sorg(rightseg) != steinerpt {
                    sesymself(&mut rightseg);
                }
                if self.sorg(rightseg) != steinerpt {
                    terminatetetgen(2);
                }
            } else if self.sorg(leftseg) == steinerpt {
                rightseg = leftseg;
                leftseg = senext2(rightseg);
                self.spivotself(&mut leftseg);
                if leftseg.sh == NULL {
                    terminatetetgen(2);
                }
                leftseg.shver = 0;
                if self.sdest(leftseg) != steinerpt {
                    sesymself(&mut leftseg);
                }
                if self.sdest(leftseg) != steinerpt {
                    terminatetetgen(2);
                }
            } else {
                terminatetetgen(2);
            }
            lpt = self.sorg(leftseg);
            rpt = self.sdest(rightseg);

            neightet = self.sstpivot1(leftseg);
            if neightet.tet == NULL {
                return false; // Do not remove this Steiner point.
            }
            neightet = self.sstpivot1(rightseg);
            if neightet.tet == NULL {
                return false; // Do not remove this Steiner point.
            }

            if self.b.verbose > 2 {
                eprintln!("      Removing Steiner point {} in segment ({}, {}).", self.pointmark(steinerpt), self.pointmark(lpt), self.pointmark(rpt));
            }
        } else if vt == FREEFACETVERTEX {
            if self.b.verbose > 2 {
                eprintln!("      Removing Steiner point {} in facet.", self.pointmark(steinerpt));
            }
        } else if vt == FREEVOLVERTEX {
            if self.b.verbose > 2 {
                eprintln!("      Removing Steiner point {} in volume.", self.pointmark(steinerpt));
            }
        } else if vt == VOLVERTEX {
            if self.b.verbose > 2 {
                eprintln!("      Removing a point {} in volume.", self.pointmark(steinerpt));
            }
        } else {
            // It is not a Steiner point.
            return false;
        }

        self.b.flip_valid_angles = 1;

        // Try to reduce the number of edges at 'p' by flips.
        self.getvertexstar(1, steinerpt, CAVETETLIST, Some(CAVETETVERTLIST), None);
        self.tl[CAVETETLIST].clear(); // This list may be re-used.
        if self.pl[CAVETETVERTLIST].len() as i64 > 3 {
            valence = self.reduceedgesatvertex(steinerpt, CAVETETVERTLIST, fc);
        } else {
            valence = self.pl[CAVETETVERTLIST].len() as i32;
        }
        self.pl[CAVETETVERTLIST].clear();

        self.b.flip_valid_angles = 0;

        removeflag = 0;

        if valence == 4 {
            // Only 4 vertices (4 tets) left! 'p' is inside the convex hull of the 4 vertices.
            //   This case is due to that 'p' is not exactly on the segment.
            searchtet = self.point2tetorg(steinerpt);
            loc = INTETRAHEDRON;
            removeflag = 1;
        } else if valence == 5 {
            // There are 5 edges.
            if vt == FREESEGVERTEX {
                searchtet = self.sstpivot1(leftseg);
                if self.org(searchtet) != steinerpt {
                    esymself(&mut searchtet);
                }
                i = 0; // Count the numbe of tet at the edge [p,lpt].
                neightet.tet = NULL; // Init the face.
                spintet = searchtet;
                loop {
                    i += 1;
                    if self.apex(spintet) == rpt {
                        // Remember the face containing the edge [lpt, rpt].
                        neightet = spintet;
                    }
                    self.fnextself(&mut spintet);
                    if spintet.tet == searchtet.tet {
                        break;
                    }
                }
                if i == 3 {
                    // This case has been checked below.
                } else if i == 4 {
                    // There are 4 tets sharing at [p,lpt]. There must be 4 tets sharing
                    //   at [p,rpt].  There must be a face [p, lpt, rpt].
                    if self.apex(neightet) == rpt {
                        // The edge (segment) has been already recovered!
                        // Check if a 6-to-2 flip is possible (to remove 'p').
                        // Let 'searchtet' be [p,d,a,b]
                        searchtet = esym(neightet);
                        enextself(&mut searchtet);
                        // Check if there are exactly three tets at edge [p,d].
                        wrktets[0] = searchtet; // [p,d,a,b]
                        for i in 0..2 {
                            wrktets[i + 1] = self.fnext(wrktets[i]); // [p,d,b,c], [p,d,c,a]
                        }
                        if self.apex(wrktets[0]) == self.oppo(wrktets[2]) {
                            loc = ONFACE;
                            removeflag = 1;
                        }
                    }
                }
            } else if vt == FREEFACETVERTEX {
                // It is possible to do a 6-to-2 flip to remove the vertex.
                searchtet = self.point2tetorg(steinerpt);
                // Get the three faces of 'searchtet' which share at p.
                //    All faces has p as origin.
                wrktets[0] = searchtet;
                wrktets[1] = searchtet;
                esymself(&mut wrktets[1]);
                enextself(&mut wrktets[1]);
                wrktets[2] = searchtet;
                eprevself(&mut wrktets[2]);
                esymself(&mut wrktets[2]);
                // All internal edges of the six tets have valance either 3 or 4.
                // Get one edge which has valance 3.
                searchtet.tet = NULL;
                for i in 0..3 {
                    spintet = wrktets[i];
                    valence = 0;
                    loop {
                        valence += 1;
                        self.fnextself(&mut spintet);
                        if spintet.tet == wrktets[i].tet {
                            break;
                        }
                    }
                    if valence == 3 {
                        // Found the edge.
                        searchtet = wrktets[i];
                        break;
                    }
                }
                // Note, we do not detach the three subfaces at p.
                // They will be removed within a 4-to-1 flip.
                loc = ONFACE;
                removeflag = 1;
            }
        }

        if removeflag == 0 {
            if vt == FREESEGVERTEX {
                // Check is it possible to recover the edge [lpt,rpt].
                // The condition to check is:  Whether each tet containing 'leftseg' is
                //   adjacent to a tet containing 'rightseg'.
                searchtet = self.sstpivot1(leftseg);
                if self.org(searchtet) != steinerpt {
                    esymself(&mut searchtet);
                }
                spintet = searchtet;
                loop {
                    // Go to the bottom face of this tet.
                    neightet = eprev(spintet);
                    esymself(&mut neightet); // [steinerpt, p1, p2, lpt]
                    // Get the adjacent tet.
                    self.fsymself(&mut neightet); // [p1, steinerpt, p2, rpt]
                    if self.oppo(neightet) != rpt {
                        // Found a non-matching adjacent tet.
                        break;
                    }
                    {
                        // [2017-10-15] Do not flip if the resulting tet is inverted?
                        let chkp1 = self.org(neightet);
                        let chkp2 = self.apex(neightet);
                        if (chkp1 != DUMMYPOINT) && (chkp2 != DUMMYPOINT) {
                            let chkori = self.orient3d(rpt, lpt, chkp1, chkp2);
                            if chkori >= 0.0 {
                                break; // Either inverted or degenerated.
                            }
                        }
                    }
                    if self.issubface(spintet) {
                        let spinsh = self.tspivot(spintet);
                        let mut neighsh = senext2(spinsh);
                        self.spivotself(&mut neighsh);
                        if neighsh.sh == NULL {
                            terminatetetgen(2);
                        }
                        if self.sapex(neighsh) != rpt {
                            break; // do not flip.
                        }
                    } // issubface(spintet)
                    self.fnextself(&mut spintet);
                    if spintet.tet == searchtet.tet {
                        // 'searchtet' is [p,d,p1,p2].
                        loc = ONEDGE;
                        removeflag = 1;
                        break;
                    }
                }
            } // if (vt == FREESEGVERTEX)
        }

        if removeflag == 0 {
            if vt == FREESEGVERTEX {
                // Check if the edge [lpt, rpt] exists.
                if self.getedge(lpt, rpt, &mut searchtet) != 0 {
                    // We have recovered this edge. Shift the vertex into the volume.
                    // We can recover this edge if the subfaces are not recovered yet.
                    if self.checksubfaceflag == 0 {
                        // Remove the vertex from the surface mesh.
                        //   This will re-create the segment [lpt, rpt] and re-triangulate
                        //   all the facets at the segment.
                        // Detach the subsegments from their surrounding tets.
                        for i in 0..2 {
                            checkseg = if i == 0 { leftseg } else { rightseg };
                            neightet = self.sstpivot1(checkseg);
                            spintet = neightet;
                            loop {
                                self.tssdissolve1(spintet);
                                self.fnextself(&mut spintet);
                                if spintet.tet == neightet.tet {
                                    break;
                                }
                            }
                            self.sstdissolve1(checkseg);
                        } // i
                        let slawson = 1; // Do lawson flip after removal.
                        parentsh = self.spivot(rightseg); // 'rightseg' has p as its origin.
                        self.sremovevertex(steinerpt, &mut parentsh, Some(&mut rightseg), slawson);
                        // Clear the list for new subfaces.
                        self.fl[CAVESHBDLIST].clear();
                        // Insert the new segment.
                        self.sstbond1(rightseg, searchtet);
                        spintet = searchtet;
                        loop {
                            self.tssbond1(spintet, rightseg);
                            self.fnextself(&mut spintet);
                            if spintet.tet == searchtet.tet {
                                break;
                            }
                        }
                        // The Steiner point has been shifted into the volume.
                        self.setpointtype(steinerpt, FREEVOLVERTEX);
                        self.st_segref_count -= 1;
                        self.st_volref_count += 1;
                        return true;
                    } // if (!checksubfaceflag)
                } // if (getedge(...))
            } // if (vt == FREESEGVERTEX)
        } // if (!removeflag)

        if removeflag == 0 {
            return false;
        }

        if vt == FREESEGVERTEX {
            // Detach the subsegments from their surronding tets.
            for i in 0..2 {
                checkseg = if i == 0 { leftseg } else { rightseg };
                neightet = self.sstpivot1(checkseg);
                spintet = neightet;
                loop {
                    self.tssdissolve1(spintet);
                    self.fnextself(&mut spintet);
                    if spintet.tet == neightet.tet {
                        break;
                    }
                }
                self.sstdissolve1(checkseg);
            } // i
            if self.checksubfaceflag != 0 {
                // Detach the subfaces at the subsegments from their attached tets.
                for i in 0..2 {
                    checkseg = if i == 0 { leftseg } else { rightseg };
                    parentsh = self.spivot(checkseg);
                    if parentsh.sh != NULL {
                        spinsh = parentsh;
                        loop {
                            neightet = self.stpivot(spinsh);
                            if neightet.tet != NULL {
                                self.tsdissolve(neightet);
                            }
                            sesymself(&mut spinsh);
                            neightet = self.stpivot(spinsh);
                            if neightet.tet != NULL {
                                self.tsdissolve(neightet);
                            }
                            self.stdissolve(spinsh);
                            self.spivotself(&mut spinsh); // Go to the next subface.
                            if spinsh.sh == parentsh.sh {
                                break;
                            }
                            if spinsh.sh == NULL {
                                break;
                            }
                        }
                    }
                } // i
            } // if (checksubfaceflag)
        }

        if loc == INTETRAHEDRON {
            // Collect the four tets containing 'p'.
            fliptets = vec![TriFace::default(); 4];
            fliptets[0] = searchtet; // [p,d,a,b]
            for i in 0..2 {
                fliptets[i + 1] = self.fnext(fliptets[i]); // [p,d,b,c], [p,d,c,a]
            }
            fliptets[3] = eprev(fliptets[0]);
            self.fnextself(&mut fliptets[3]); // it is [a,p,b,c]
            eprevself(&mut fliptets[3]);
            esymself(&mut fliptets[3]); // [a,b,c,p].
            // Remove p by a 4-to-1 flip.
            if vt == FREEFACETVERTEX {
                // [2018-03-08] Check if the last 4-to-1 flip is valid.
                // fliptets[0],[1],[2] are [p,d,a,b],[p,d,b,c],[p,d,c,a]
                if !self.check_last_flip41(&fliptets) {
                    return false;
                }
            } // if (vt == FREEFACETVERTEX)
            self.flip41(&mut fliptets, 1, fc);
        } else if loc == ONFACE {
            // Let the original two tets be [a,b,c,d] and [b,a,c,e]. And p is in
            //   face [a,b,c].  Let 'searchtet' be the tet [p,d,a,b].
            // Collect the six tets containing 'p'.
            fliptets = vec![TriFace::default(); 6];
            fliptets[0] = searchtet; // [p,d,a,b]
            for i in 0..2 {
                fliptets[i + 1] = self.fnext(fliptets[i]); // [p,d,b,c], [p,d,c,a]
            }
            fliptets[3] = eprev(fliptets[0]);
            self.fnextself(&mut fliptets[3]); // [a,p,b,e]
            esymself(&mut fliptets[3]); // [p,a,e,b]
            eprevself(&mut fliptets[3]); // [e,p,a,b]
            for i in 3..5 {
                fliptets[i + 1] = self.fnext(fliptets[i]); // [e,p,b,c], [e,p,c,a]
            }
            if vt == FREEFACETVERTEX {
                // We need to determine the location of three subfaces at p.
                valence = 0; // Re-use it.
                for i in 3..6 {
                    if self.issubface(fliptets[i]) {
                        valence += 1;
                    }
                }
                if valence > 0 {
                    // We must do 3-to-2 flip in the upper part. We simply re-arrange
                    //   the six tets.
                    for i in 0..3 {
                        wrktets[i] = esym(fliptets[i + 3]);
                        fliptets[i + 3] = esym(fliptets[i]);
                        fliptets[i] = wrktets[i];
                    }
                    // Swap the last two pairs, i.e., [1]<->[[2], and [4]<->[5]
                    wrktets[1] = fliptets[1];
                    fliptets[1] = fliptets[2];
                    fliptets[2] = wrktets[1];
                    wrktets[1] = fliptets[4];
                    fliptets[4] = fliptets[5];
                    fliptets[5] = wrktets[1];
                }
                // [2018-03-08] Check if the last 4-to-1 flip is valid.
                // fliptets[0],[1],[2] are [p,d,a,b],[p,d,b,c],[p,d,c,a]
                if !self.check_last_flip41(&fliptets) {
                    return false;
                }
            } // vt == FREEFACETVERTEX
            // Remove p by a 6-to-2 flip, which is a combination of two flips:
            //   a 3-to-2 (deletes the edge [e,p]), and
            //   a 4-to-1 (deletes the vertex p).
            // First do a 3-to-2 flip on [e,p,a,b],[e,p,b,c],[e,p,c,a]. It creates
            //   two new tets: [a,b,c,p] and [b,a,c,e].  The new tet [a,b,c,p] is
            //   degenerate (has zero volume). It will be deleted in the followed
            //   4-to-1 flip.
            self.flip32(&mut fliptets[3..], 1, fc);
            // Second do a 4-to-1 flip on [p,d,a,b],[p,d,b,c],[p,d,c,a],[a,b,c,p].
            //   This creates a new tet [a,b,c,d].
            self.flip41(&mut fliptets[..], 1, fc);
        } else if loc == ONEDGE {
            // Let the original edge be [e,d] and p is in [e,d]. Assume there are n
            //   tets sharing at edge [e,d] originally.  We number the link vertices
            //   of [e,d]: p_0, p_1, ..., p_n-1. 'searchtet' is [p,d,p_0,p_1].
            // Count the number of tets at edge [e,p] and [p,d] (this is n).
            n = 0usize;
            spintet = searchtet;
            loop {
                n += 1;
                self.fnextself(&mut spintet);
                if spintet.tet == searchtet.tet {
                    break;
                }
            }
            // Collect the 2n tets containing 'p'.
            fliptets = vec![TriFace::default(); 2 * n];
            fliptets[0] = searchtet; // [p,b,p_0,p_1]
            for i in 0..(n - 1) {
                fliptets[i + 1] = self.fnext(fliptets[i]); // [p,d,p_i,p_i+1].
            }
            fliptets[n] = eprev(fliptets[0]);
            self.fnextself(&mut fliptets[n]); // [p_0,p,p_1,e]
            esymself(&mut fliptets[n]); // [p,p_0,e,p_1]
            eprevself(&mut fliptets[n]); // [e,p,p_0,p_1]
            for i in n..(2 * n - 1) {
                fliptets[i + 1] = self.fnext(fliptets[i]); // [e,p,p_i,p_i+1].
            }

            // Save the attributes for assiging to the new tets.
            let attribs: Vec<Real> = if self.numelemattrib > 0 { (0..n).map(|i| self.elemattribute(fliptets[i].tet, 0)).collect() } else { Vec::new() };
            let volumes: Vec<Real> = if self.b.varvolume != 0 { (0..n).map(|i| self.volumebound(fliptets[i].tet)).collect() } else { Vec::new() };
            // Remove p by a 2n-to-n flip, it is a sequence of n flips:
            // - Do a 2-to-3 flip on [p_0,p_1,p,d] and [p,p_1,p_0,e].
            //   This produces: [e,d,p_0,p_1], [e,d,p_1,p] (degenerated), and
            //     [e,d,p,p_0] (degenerated).
            wrktets[0] = fliptets[0]; // [p,d,p_0,p_1]
            eprevself(&mut wrktets[0]); // [p_0,p,d,p_1]
            esymself(&mut wrktets[0]); // [p,p_0,p_1,d]
            enextself(&mut wrktets[0]); // [p_0,p_1,p,d] [0]
            wrktets[1] = fliptets[n]; // [e,p,p_0,p_1]
            enextself(&mut wrktets[1]); // [p,p_0,e,p_1]
            esymself(&mut wrktets[1]); // [p_0,p,p_1,e]
            eprevself(&mut wrktets[1]); // [p_1,p_0,p,e] [1]
            self.flip23(&mut wrktets[..], 1, fc);
            // Save the new tet [e,d,p,p_0] (degenerated).
            fliptets[n] = wrktets[2];
            // Save the new tet [e,d,p_0,p_1].
            fliptets[0] = wrktets[0];
            // - Repeat from i = 1 to n-2: (n - 2) flips
            //   - Do a 3-to-2 flip on [p,p_i,d,e], [p,p_i,e,p_i+1], and [p,p_i,p_i+1,d].
            //     This produces: [d,e,p_i+1,p_i], and [e,d,p_i+1,p] (degenerated).
            for i in 1..(n - 1) {
                wrktets[0] = wrktets[1]; // [e,d,p_i,p] (degenerated).
                enextself(&mut wrktets[0]); // [d,p_i,e,p] (...)
                esymself(&mut wrktets[0]); // [p_i,d,p,e] (...)
                eprevself(&mut wrktets[0]); // [p,p_i,d,e] (degenerated) [0].
                wrktets[1] = fliptets[n + i]; // [e,p,p_i,p_i+1]
                enextself(&mut wrktets[1]); // [p,p_i,e,p_i+1] [1]
                wrktets[2] = fliptets[i]; // [p,d,p_i,p_i+1]
                eprevself(&mut wrktets[2]); // [p_i,p,d,p_i+1]
                esymself(&mut wrktets[2]); // [p,p_i,p_i+1,d] [2]
                self.flip32(&mut wrktets[..], 1, fc);
                // Save the new tet [e,d,p_i,p_i+1].         // FOR DEBUG ONLY
                fliptets[i] = wrktets[0]; // [d,e,p_i+1,p_i] // FOR DEBUG ONLY
                esymself(&mut fliptets[i]); // [e,d,p_i,p_i+1] // FOR DEBUG ONLY
            }
            // - Do a 4-to-1 flip on
            //     [p,p_0,e,d],     [d,e,p_0,p],
            //     [p,p_0,d,p_n-1], [e,p_n-1,p_0,p],
            //     [p,p_0,p_n-1,e], [p_0,p_n-1,d,p], and
            //     [e,d,p_n-1,p].
            //   This produces [e,d,p_n-1,p_0] and deletes p.
            wrktets[3] = wrktets[1]; // [e,d,p_n-1,p] (degenerated) [3]
            wrktets[0] = fliptets[n]; // [e,d,p,p_0] (degenerated)
            eprevself(&mut wrktets[0]); // [p,e,d,p_0] (...)
            esymself(&mut wrktets[0]); // [e,p,p_0,d] (...)
            enextself(&mut wrktets[0]); // [p,p_0,e,d] (degenerated) [0]
            wrktets[1] = fliptets[n - 1]; // [p,d,p_n-1,p_0]
            esymself(&mut wrktets[1]); // [d,p,p_0,p_n-1]
            enextself(&mut wrktets[1]); // [p,p_0,d,p_n-1] [1]
            wrktets[2] = fliptets[2 * n - 1]; // [e,p,p_n-1,p_0]
            enextself(&mut wrktets[2]); // [p_p_n-1,e,p_0]
            esymself(&mut wrktets[2]); // [p_n-1,p,p_0,e]
            enextself(&mut wrktets[2]); // [p,p_0,p_n-1,e] [2]
            self.flip41(&mut wrktets[..], 1, fc);
            // Save the new tet [e,d,p_n-1,p_0]             // FOR DEBUG ONLY
            fliptets[n - 1] = wrktets[0]; // [e,d,p_n-1,p_0] // FOR DEBUG ONLY

            fliptets[0] = self.fnext(fliptets[n - 1]); // [0] [e,d,p0,p1]
            for i in 0..(n - 1) {
                fliptets[i + 1] = self.fnext(fliptets[i]); // [e,d,p_i,p_i+1].
            }
            for i in 0..n {
                if self.numelemattrib > 0 {
                    self.setelemattribute(fliptets[i].tet, 0, attribs[i]);
                }
                if self.b.varvolume != 0 {
                    self.setvolumebound(fliptets[i].tet, volumes[i]);
                }
            }
        }

        // (delete [] fliptets)

        if vt == FREESEGVERTEX {
            // Remove the vertex from the surface mesh.
            //   This will re-create the segment [lpt, rpt] and re-triangulate
            //   all the facets at the segment.
            // Only do lawson flip when subfaces are not recovery yet.
            slawson = if self.checksubfaceflag != 0 { 0 } else { 1 };
            parentsh = self.spivot(rightseg); // 'rightseg' has p as its origin.
            self.sremovevertex(steinerpt, &mut parentsh, Some(&mut rightseg), slawson);

            // The original segment is returned in 'rightseg'.
            rightseg.shver = 0;
            // Insert the new segment.
            searchtet = self.point2tetorg(lpt);
            self.finddirection(&mut searchtet, rpt);
            if self.dest(searchtet) != rpt {
                terminatetetgen(2);
            }
            self.sstbond1(rightseg, searchtet);
            spintet = searchtet;
            loop {
                self.tssbond1(spintet, rightseg);
                self.fnextself(&mut spintet);
                if spintet.tet == searchtet.tet {
                    break;
                }
            }

            if self.checksubfaceflag != 0 {
                // Insert subfaces at segment [lpt,rpt] into the tetrahedralization.
                parentsh = self.spivot(rightseg);
                if parentsh.sh != NULL {
                    spinsh = parentsh;
                    loop {
                        if self.sorg(spinsh) != lpt {
                            sesymself(&mut spinsh);
                        }
                        apexpt = self.sapex(spinsh);
                        // Find the adjacent tet of [lpt,rpt,apexpt];
                        spintet = searchtet;
                        loop {
                            if self.apex(spintet) == apexpt {
                                self.tsbond(spintet, spinsh);
                                sesymself(&mut spinsh); // Get to another side of this face.
                                neightet = self.fsym(spintet);
                                self.tsbond(neightet, spinsh);
                                sesymself(&mut spinsh); // Get back to the original side.
                                break;
                            }
                            self.fnextself(&mut spintet);
                        }
                        self.spivotself(&mut spinsh);
                        if spinsh.sh == parentsh.sh {
                            break;
                        }
                        if spinsh.sh == NULL {
                            break;
                        }
                    }
                }
            } // if (checksubfaceflag)

            // Clear the set of new subfaces.
            self.fl[CAVESHBDLIST].clear();
        } // if (vt == FREESEGVERTEX)

        // The point has been removed.
        if self.pointtype(steinerpt) != UNUSEDVERTEX {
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

        true
    }

    /// The "`[2018-03-08]` Check if the last 4-to-1 flip is valid." block of
    /// `removevertexbyflips()` (it appears twice there, identically). Returns false where TetGen
    /// does `delete [] fliptets; return 0;`.
    ///
    /// Note: in the `i == 3` fallback TetGen tests `issubface(chkface)` (not `checktet`); `chkface`
    /// keeps the value it had at the end of the first loop. This is reproduced.
    fn check_last_flip41(&self, fliptets: &[TriFace]) -> bool {
        let mut checktet;
        let mut chkface = TriFace::default();
        let mut i = 0;
        while i < 3 {
            checktet = enext(fliptets[i]);
            esymself(&mut checktet); // [a,d,b,p],[b,d,c,p],[c,d,a,p]
            let mut scount = 0;
            for _k in 0..3 {
                chkface = esym(checktet);
                if self.issubface(chkface) {
                    scount += 1;
                }
                enextself(&mut checktet);
            }
            if scount == 3 {
                break; // Found a tet which support a 3-to-1 flip.
            } else if scount == 2 {
                // This is a strange configuration. Debug it.
                // Do not do this flip.
                return false;
            }
            i += 1;
        }
        if i == 3 {
            // No tet in [p,d,a,b],[p,d,b,c],[p,d,c,a] support it.
            let mut scount = 0;
            for i in 0..3 {
                checktet = eprev(fliptets[i]);
                esymself(&mut checktet); // [p,a,b,d],[p,b,c,d],[p,c,a,d]
                let _ = checktet;
                if self.issubface(chkface) {
                    scount += 1;
                }
            }
            if scount != 3 {
                // Do not do this flip.
                return false;
            }
        }
        true
    }

    /// tetgen.cxx:22990 (1.6.1)
    ///
    /// `suppressbdrysteinerpoint()`: suppress a boundary Steiner point (in a segment or in a
    /// facet) by shifting it into the volume: one new interior Steiner point per sector, inserted by `insertpoint()`
    /// into the star of the Steiner point, which is then removed by `removevertexbyflips()`.
    pub fn suppressbdrysteinerpoint(&mut self, steinerpt: Point) -> i32 {
        let mut parentsh = Face::default();
        let mut spinsh;
        let mut leftseg = Face::default();
        let mut rightseg = Face::default();
        let mut lpt: Point = NULL;
        let mut _rpt: Point = NULL;
        let mut i: usize;

        let vt: VertType = self.pointtype(steinerpt);

        if vt == FREESEGVERTEX {
            leftseg = sdecode(self.point2sh(steinerpt));
            leftseg.shver = 0;
            if self.sdest(leftseg) == steinerpt {
                rightseg = senext(leftseg);
                self.spivotself(&mut rightseg);
                rightseg.shver = 0;
            } else {
                rightseg = leftseg;
                leftseg = senext2(rightseg);
                self.spivotself(&mut leftseg);
                leftseg.shver = 0;
            }
            lpt = self.sorg(leftseg);
            _rpt = self.sdest(rightseg);
            if self.b.verbose > 2 {
                eprintln!("      Suppressing Steiner point {} in segment ({}, {}).", self.pointmark(steinerpt), self.pointmark(lpt), self.pointmark(_rpt));
            }
            // Get all subfaces at the left segment [lpt, steinerpt].
            parentsh = self.spivot(leftseg);
            if parentsh.sh != NULL {
                // It is not a dangling segment.
                spinsh = parentsh;
                loop {
                    let mut parysh = spinsh;
                    // Orient the face consistently.
                    if self.sorg(parysh) != self.sorg(parentsh) {
                        sesymself(&mut parysh);
                    }
                    self.fl[CAVESEGSHLIST].push(parysh);
                    self.spivotself(&mut spinsh);
                    if spinsh.sh == NULL {
                        break;
                    }
                    if spinsh.sh == parentsh.sh {
                        break;
                    }
                }
            }
            if (self.fl[CAVESEGSHLIST].len() as i64) < 2 {
                // It is a single segment. Not handle it yet.
                self.fl[CAVESEGSHLIST].clear();
                return 0;
            }
        } else if vt == FREEFACETVERTEX {
            if self.b.verbose > 2 {
                eprintln!("      Suppressing Steiner point {} from facet.", self.pointmark(steinerpt));
            }
            parentsh = sdecode(self.point2sh(steinerpt));
            // A facet Steiner point. There are exactly two sectors.
            for _i in 0..2 {
                self.fl[CAVESEGSHLIST].push(parentsh);
                sesymself(&mut parentsh);
            }
        } else {
            return 0;
        }

        let mut searchtet;
        let mut neightet = TriFace::default();
        let mut pa;
        let mut pb;
        let mut pc;
        let mut pd;
        let mut v1 = [0.0 as Real; 3];
        let mut v2 = [0.0 as Real; 3];
        let mut len;
        let mut u: Real = 0.0;

        let mut startpt: [Real; 3] = [0.0; 3];
        let mut samplept: [Real; 3] = [0.0; 3];
        let mut candpt: [Real; 3] = [0.0; 3];
        let mut ori;
        let mut minvol;
        let mut smallvol;
        let mut samplesize;
        let mut it;
        let mut j: usize;
        let mut k: usize;

        let n = self.fl[CAVESEGSHLIST].len();
        let mut newsteiners: Vec<Point> = vec![NULL; n];

        // Search for each sector an interior vertex.
        i = 0;
        while i < self.fl[CAVESEGSHLIST].len() {
            let mut parysh = self.fl[CAVESEGSHLIST][i];
            searchtet = self.stpivot(parysh);
            // Skip it if it is outside.
            if self.ishulltet(searchtet) {
                i += 1;
                continue;
            }
            // Get the "half-ball". Tets in 'cavetetlist' all contain 'steinerpt' as
            //   opposite.  Subfaces in 'caveshlist' all contain 'steinerpt' as apex.
            //   Moreover, subfaces are oriented towards the interior of the ball.
            self.setpoint2tet(steinerpt, encode(searchtet));
            self.getvertexstar(0, steinerpt, CAVETETLIST, None, Some(CAVESHLIST));
            // Calculate the searching vector.
            pa = self.sorg(parysh);
            pb = self.sdest(parysh);
            pc = self.sapex(parysh);
            self.facenormal(pa, pb, pc, &mut v1, 1, None);
            len = dot(&v1, &v1).sqrt();
            v1[0] /= len;
            v1[1] /= len;
            v1[2] /= len;
            if vt == FREESEGVERTEX {
                parysh = self.fl[CAVESEGSHLIST][(i + 1) % n];
                pd = self.sapex(parysh);
                self.facenormal(pb, pa, pd, &mut v2, 1, None);
                len = dot(&v2, &v2).sqrt();
                v2[0] /= len;
                v2[1] /= len;
                v2[2] /= len;
                // Average the two vectors.
                v1[0] = 0.5 * (v1[0] + v2[0]);
                v1[1] = 0.5 * (v1[1] + v2[1]);
                v1[2] = 0.5 * (v1[2] + v2[2]);
            }
            // Search the intersection of the ray starting from 'steinerpt' to
            //   the search direction 'v1' and the shell of the half-ball.
            // - Construct an endpoint.
            len = distance(&self.pt(pa), &self.pt(pb));
            let sp = self.pt(steinerpt);
            v2[0] = sp[0] + len * v1[0];
            v2[1] = sp[1] + len * v1[1];
            v2[2] = sp[2] + len * v1[2];
            j = 0;
            while j < self.tl[CAVETETLIST].len() {
                let parytet = self.tl[CAVETETLIST][j];
                pa = self.org(parytet);
                pb = self.dest(parytet);
                pc = self.apex(parytet);
                // Test if the ray startpt->v2 lies in the cone: where 'steinerpt'
                //   is the apex, and three sides are defined by the triangle [pa, pb, pc].
                ori = self.orient3d_c(&sp, &self.pt(pa), &self.pt(pb), &v2);
                if ori >= 0.0 {
                    ori = self.orient3d_c(&sp, &self.pt(pb), &self.pt(pc), &v2);
                    if ori >= 0.0 {
                        ori = self.orient3d_c(&sp, &self.pt(pc), &self.pt(pa), &v2);
                        if ori >= 0.0 {
                            // Found! Calculate the intersection.
                            self.planelineint(&self.pt(pa), &self.pt(pb), &self.pt(pc), &sp, &v2, &mut startpt, &mut u);
                            break;
                        }
                    }
                }
                j += 1;
            } // j
            if j == self.tl[CAVETETLIST].len() {
                break; // There is no intersection!! Debug is needed.
            }
            // Close the ball by adding the subfaces.
            for j in 0..self.fl[CAVESHLIST].len() {
                let parysh = self.fl[CAVESHLIST][j];
                neightet = self.stpivot(parysh);
                self.tl[CAVETETLIST].push(neightet);
            }
            // Search a best point inside the segment [startpt, steinerpt].
            it = 0;
            samplesize = 100;
            v1[0] = sp[0] - startpt[0];
            v1[1] = sp[1] - startpt[1];
            v1[2] = sp[2] - startpt[2];
            minvol = -1.0;
            while it < 3 {
                for j in 1..(samplesize - 1) {
                    samplept[0] = startpt[0] + (j as Real / samplesize as Real) * v1[0];
                    samplept[1] = startpt[1] + (j as Real / samplesize as Real) * v1[1];
                    samplept[2] = startpt[2] + (j as Real / samplesize as Real) * v1[2];
                    // Find the minimum volume for 'samplept'.
                    smallvol = -1.0;
                    k = 0;
                    while k < self.tl[CAVETETLIST].len() {
                        let parytet = self.tl[CAVETETLIST][k];
                        pa = self.org(parytet);
                        pb = self.dest(parytet);
                        pc = self.apex(parytet);
                        ori = self.orient3d_c(&self.pt(pb), &self.pt(pa), &self.pt(pc), &samplept);
                        {
                            // [2017-10-15] Rounding
                            let lab = distance(&self.pt(pa), &self.pt(pb));
                            let lbc = distance(&self.pt(pb), &self.pt(pc));
                            let lca = distance(&self.pt(pc), &self.pt(pa));
                            let lv = (lab + lbc + lca) / 3.0;
                            let l3 = lv * lv * lv;
                            if ori.abs() / l3 < 1e-8 {
                                ori = 0.0;
                            }
                        }
                        if ori <= 0.0 {
                            break; // An invalid tet.
                        }
                        if smallvol == -1.0 {
                            smallvol = ori;
                        } else if ori < smallvol {
                            smallvol = ori;
                        }
                        k += 1;
                    } // k
                    if k == self.tl[CAVETETLIST].len() {
                        // Found a valid point. Remember it.
                        if minvol == -1.0 {
                            candpt[0] = samplept[0];
                            candpt[1] = samplept[1];
                            candpt[2] = samplept[2];
                            minvol = smallvol;
                        } else if minvol < smallvol {
                            // It is a better location. Remember it.
                            candpt[0] = samplept[0];
                            candpt[1] = samplept[1];
                            candpt[2] = samplept[2];
                            minvol = smallvol;
                        } else {
                            // No improvement of smallest volume.
                            // Since we are searching along the line [startpt, steinerpy],
                            // The smallest volume can only be decreased later.
                            break;
                        }
                    }
                } // j
                if minvol > 0.0 {
                    break;
                }
                samplesize *= 10;
                it += 1;
            } // while (it < 3)
            if minvol == -1.0 {
                // Failed to find a valid point.
                self.tl[CAVETETLIST].clear();
                self.fl[CAVESHLIST].clear();
                break;
            }
            // Create a new Steiner point inside this section.
            newsteiners[i] = self.makepoint(FREEVOLVERTEX);
            let np = newsteiners[i];
            self.pt_mut(np)[0] = candpt[0];
            self.pt_mut(np)[1] = candpt[1];
            self.pt_mut(np)[2] = candpt[2];
            self.tl[CAVETETLIST].clear();
            self.fl[CAVESHLIST].clear();
            i += 1;
        } // i

        if i < self.fl[CAVESEGSHLIST].len() {
            // Failed to suppress the vertex.
            while i > 0 {
                if newsteiners[i - 1] != NULL {
                    self.pointdealloc(newsteiners[i - 1]);
                }
                i -= 1;
            }
            self.fl[CAVESEGSHLIST].clear();
            return 0;
        }

        // First insert Steiner points into the mesh.
        // 'cavesegshlist' will be used by insertpoint().
        let segshlist: Vec<Face> = self.fl[CAVESEGSHLIST].clone();
        self.fl[CAVESEGSHLIST].clear();

        i = 0;
        while i < n {
            let parysh = segshlist[i];
            // 'parysh' is the face [lpt, steinerpt, #].
            searchtet = self.stpivot(parysh);
            // Skip it if it is outside.
            if self.ishulltet(searchtet) {
                i += 1;
                continue;
            }

            // Get the "half-ball". Tets in 'cavetetlist' all contain 'steinerpt' as
            //   opposite.  Subfaces in 'caveshlist' all contain 'steinerpt' as apex.
            //   Moreover, subfaces are oriented towards the interior of the ball.
            self.setpoint2tet(steinerpt, encode(searchtet));
            self.getvertexstar(0, steinerpt, CAVETETLIST, None, Some(CAVESHLIST));

            // Get all tets in this sector.
            for j in 0..self.tl[CAVETETLIST].len() {
                neightet = self.tl[CAVETETLIST][j];
                self.infect(neightet);
                self.tl[CAVEOLDTETLIST].push(neightet);
            }
            self.tl[CAVETETLIST].clear();
            self.fl[CAVESHLIST].clear();

            let mut ivf = InsertVertexFlags::default();
            searchtet = neightet; // No need point location.
            ivf.iloc = INSTAR; // No need point location.
            // The following are default options.
            ivf.assignmeshsize = self.b.metric;
            if ivf.assignmeshsize != 0 {
                // Search the tet containing 'steinerpt' for size interpolation.
                self.locate(newsteiners[i], &mut searchtet, 0);
            }

            // Insert the new point into the tetrahedralization T.
            // Note that T is convex (nonconvex = 0).
            if self.insertpoint(newsteiners[i], &mut searchtet, None, None, &mut ivf) != 0 {
                // The vertex has been inserted.
                self.st_volref_count += 1;
                if self.steinerleft > 0 {
                    self.steinerleft -= 1;
                }
            } else {
                // Not inserted.
                self.pointdealloc(newsteiners[i]);
                newsteiners[i] = NULL;
                break; //return 0;
            }
            i += 1;
        } // i

        if i < n {
            // (The Steiner points of the sectors not reached stay in the point pool, as in TetGen.)
            return 0;
        }

        // Now remove the Steiner point from the segment.
        if !self.removevertexbyflips(steinerpt, &mut FlipConstraints::default()) {
            return 0;
        }

        // We've removed a Steiner points.
        self.setpointtype(steinerpt, UNUSEDVERTEX);
        self.unuverts += 1;

        let mut steinercount = 0;

        let bak_fliplinklevel = self.b.fliplinklevel;
        self.b.fliplinklevel = 100000; // Unlimited flip level.

        // Try to remove newly added Steiner points.
        for i in 0..n {
            if newsteiners[i] != NULL {
                if !self.removevertexbyflips(newsteiners[i], &mut FlipConstraints::default()) {
                    if self.b.supsteiner_level > 0 {
                        // Not -Y/0
                        // Save it in subvertstack for removal.
                        self.pl[SUBVERTSTACK].push(newsteiners[i]);
                    }
                    steinercount += 1;
                }
            }
        }

        self.b.fliplinklevel = bak_fliplinklevel;

        if steinercount > 0 {
            if self.b.verbose > 3 {
                eprintln!("      Added {} interior Steiner points.", steinercount);
            }
        }

        let _ = (u, lpt, leftseg, rightseg, parentsh);
        1
    }

    /// tetgen.cxx:23359 (1.6.1)
    ///
    /// `suppresssteinerpoints()`: all Steiner points have been saved in `subvertstack` (by
    /// `carveholes()` and `suppressbdrysteinerpoint()`). Each is either removed or shifted into
    /// the interior.
    pub fn suppresssteinerpoints(&mut self) -> i32 {
        if self.b.quiet == 0 {
            eprintln!("Suppressing Steiner points ...");
        }

        let mut rempt;

        let bak_fliplinklevel = self.b.fliplinklevel;
        self.b.fliplinklevel = 30; // 100000; // Unlimited flip level.
        let mut suppcount = 0;
        let mut remcount = 0;

        // Try to suppress boundary Steiner points.
        // (The list may grow while it is traversed: suppressbdrysteinerpoint() appends to it.)
        let mut i = 0usize;
        while i < self.pl[SUBVERTSTACK].len() {
            rempt = self.pl[SUBVERTSTACK][i];
            if self.pointtype(rempt) != UNUSEDVERTEX {
                if (self.pointtype(rempt) == FREESEGVERTEX) || (self.pointtype(rempt) == FREEFACETVERTEX) {
                    if self.suppressbdrysteinerpoint(rempt) != 0 {
                        suppcount += 1;
                    }
                }
            }
            i += 1;
        } // i

        if suppcount > 0 {
            if self.b.verbose != 0 {
                eprintln!("  Suppressed {} boundary Steiner points.", suppcount);
            }
        }

        if self.b.supsteiner_level > 0 {
            // -Y/1
            let mut i = 0usize;
            while i < self.pl[SUBVERTSTACK].len() {
                rempt = self.pl[SUBVERTSTACK][i];
                if self.pointtype(rempt) != UNUSEDVERTEX {
                    if self.pointtype(rempt) == FREEVOLVERTEX {
                        if self.removevertexbyflips(rempt, &mut FlipConstraints::default()) {
                            remcount += 1;
                        }
                    }
                }
                i += 1;
            }
        }

        if remcount > 0 {
            if self.b.verbose != 0 {
                eprintln!("  Removed {} interior Steiner points.", remcount);
            }
        }

        self.b.fliplinklevel = bak_fliplinklevel;

        if self.b.supsteiner_level > 1 {
            // -Y/2
            // Smooth interior Steiner points.
            let mut opm = OptParameters::default();
            let mut ori;
            let mut smtcount;
            let mut count;
            let mut ivcount = 0;
            let mut nt;

            // Point smooth options.
            opm.max_min_volume = 1;
            opm.numofsearchdirs = 20;
            opm.searchstep = 0.001;
            opm.maxiter = 30; // Limit the maximum iterations.

            smtcount = 0;

            loop {
                nt = 0;

                loop {
                    count = 0;
                    ivcount = 0; // Clear the inverted count.

                    let mut i = 0usize;
                    while i < self.pl[SUBVERTSTACK].len() {
                        rempt = self.pl[SUBVERTSTACK][i];
                        if self.pointtype(rempt) == FREEVOLVERTEX {
                            self.getvertexstar(1, rempt, CAVETETLIST, None, None);
                            // Calculate the initial smallest volume (maybe zero or negative).
                            for j in 0..self.tl[CAVETETLIST].len() {
                                let parytet = self.tl[CAVETETLIST][j];
                                let ppt = self.t(parytet.tet).v;
                                ori = self.orient3dfast(&self.pt(ppt[1]), &self.pt(ppt[0]), &self.pt(ppt[2]), &self.pt(ppt[3]));
                                if j == 0 {
                                    opm.initval = ori;
                                } else if opm.initval > ori {
                                    opm.initval = ori;
                                }
                            }
                            if self.smoothpoint(rempt, CAVETETLIST, 1, &mut opm) != 0 {
                                count += 1;
                            }
                            if opm.imprval <= 0.0 {
                                ivcount += 1; // The mesh contains inverted elements.
                            }
                            self.tl[CAVETETLIST].clear();
                        }
                        i += 1;
                    } // i

                    smtcount += count;

                    if count == 0 {
                        // No point has been smoothed.
                        break;
                    }

                    nt += 1;
                    if nt > 2 {
                        break; // Already three iterations.
                    }
                } // while

                if ivcount > 0 {
                    // There are inverted elements!
                    if opm.maxiter > 0 {
                        // Set unlimited smoothing steps. Try again.
                        opm.numofsearchdirs = 30;
                        opm.searchstep = 0.0001;
                        opm.maxiter = -1;
                        continue;
                    }
                }

                break;
            } // Additional loop for (ivcount > 0)

            if ivcount > 0 {
                eprintln!("BUG Report!  The mesh contain inverted elements.");
            }

            if self.b.verbose != 0 {
                if smtcount > 0 {
                    eprintln!("  Smoothed {} Steiner points.", smtcount);
                }
            }
        } // -Y2

        self.pl[SUBVERTSTACK].clear();

        1
    }

    /// tetgen.cxx:23516 (1.6.1; the `clock_t&` timing argument is dropped).
    ///
    /// `recoverboundary()`: recover segments and facets (the `-Y` driver).
    pub fn recoverboundary(&mut self) {
        let misseglist: FL;
        let misshlist: FL;
        let bdrysteinerptlist: PL;
        let mut searchsh = Face::default();
        let mut searchseg = Face::default();
        let mut rempt;
        let mut ms: i64; // The number of missing segments/subfaces.
        let mut nit; // The number of iterations.
        let mut s: i32;

        // Counters.
        let bak_segref_count;
        let bak_facref_count;
        let bak_volref_count;

        if self.b.quiet == 0 {
            eprintln!("Recovering boundaries...");
        }

        self.boundary_recovery_flag = 1;
        self.cos_collinear_ang_tol = (self.b.collinear_ang_tol / 180. * PI).cos();

        if self.segmentendpointslist.is_empty() {
            // We need segment adjacent information during flips.
            self.makesegmentendpointsmap();
        }

        if self.b.verbose != 0 {
            eprintln!("  Recovering segments.");
        }

        // Segments will be introduced.
        self.checksubsegflag = 1;

        misseglist = self.fl.alloc();
        bdrysteinerptlist = self.pl.alloc();

        // In random order.
        self.subsegs.traversalinit();
        let mut i: i64 = 0;
        while i < self.subsegs.items {
            s = self.randomnation((i + 1) as u32) as i32;
            // Move the s-th seg to the i-th.
            self.fl[SUBSEGSTACK].push(Face::default());
            let last = self.fl[SUBSEGSTACK].len() - 1;
            self.fl[SUBSEGSTACK][last] = self.fl[SUBSEGSTACK][s as usize];
            // Put i-th seg to be the s-th.
            searchseg.sh = self.shellfacetraverse(SUBSEGS);
            self.fl[SUBSEGSTACK][s as usize] = searchseg;
            i += 1;
        }

        // The init number of missing segments.
        ms = self.subsegs.items;
        nit = 0;
        if self.b.fliplinklevel < 0 {
            self.autofliplinklevel = 1; // Init value.
        }

        // First, trying to recover segments by only doing flips.
        loop {
            self.recoversegments(misseglist, 0, 0);

            if !self.fl[misseglist].is_empty() {
                if self.b.fliplinklevel >= 0 {
                    break;
                } else {
                    if self.fl[misseglist].len() as i64 >= ms {
                        nit += 1;
                        if nit >= 3 {
                            //break;
                            // Do the last round with unbounded flip link level.
                            self.b.fliplinklevel = 1850; // 100000;
                        }
                    } else {
                        ms = self.fl[misseglist].len() as i64;
                        if nit > 0 {
                            nit -= 1;
                        }
                    }
                    self.push_list_to(misseglist, SUBSEGSTACK);
                    self.fl[misseglist].clear();
                    self.autofliplinklevel += self.b.fliplinklevelinc;
                }
            } else {
                // All segments are recovered.
                break;
            }
        } // while (1)

        if self.b.verbose != 0 {
            eprintln!("  {} ({}) segments are recovered (missing).", self.subsegs.items - self.fl[misseglist].len() as i64, self.fl[misseglist].len());
        }

        if !self.fl[misseglist].is_empty() {
            // Second, trying to recover segments by doing more flips (fullsearch).
            while !self.fl[misseglist].is_empty() {
                ms = self.fl[misseglist].len() as i64;
                self.push_list_to(misseglist, SUBSEGSTACK);
                self.fl[misseglist].clear();

                self.recoversegments(misseglist, 1, 0);

                if (self.fl[misseglist].len() as i64) < ms {
                    // The number of missing segments is reduced.
                    continue;
                } else {
                    break;
                }
            }
            if self.b.verbose != 0 {
                eprintln!("  {} ({}) segments are recovered (missing).", self.subsegs.items - self.fl[misseglist].len() as i64, self.fl[misseglist].len());
            }
        }

        if !self.fl[misseglist].is_empty() {
            // Third, trying to recover segments by doing more flips (fullsearch)
            //   and adding Steiner points in the volume.

            if self.b.verbose != 0 {
                eprintln!("  Recovering Delaunay.");
            }

            let mut fc = FlipConstraints::default();
            self.recoverdelaunay(&mut fc);

            if self.b.verbose != 0 {
                eprintln!("  Recovering segments with Steiner points.");
            }

            while !self.fl[misseglist].is_empty() {
                ms = self.fl[misseglist].len() as i64;
                self.push_list_to(misseglist, SUBSEGSTACK);
                self.fl[misseglist].clear();

                //recoversegments(misseglist, 1, 1);
                self.recoversegments(misseglist, 0, 1); // no full search

                if (self.fl[misseglist].len() as i64) < ms {
                    // The number of missing segments is reduced.
                    continue;
                } else {
                    break;
                }
            }
            if self.b.verbose != 0 {
                eprintln!("  Added {} Steiner points in volume.", self.st_volref_count);
            }
        }

        if !self.fl[misseglist].is_empty() {
            // Last, trying to recover segments by doing more flips (fullsearch),
            //   and adding Steiner points in the volume, and splitting segments.
            let bak_inpoly_count = self.st_volref_count; //st_inpoly_count;

            if self.b.verbose != 0 {
                eprintln!("  Recovering Delaunay.");
            }

            let mut fc = FlipConstraints::default();
            self.recoverdelaunay(&mut fc);

            if self.b.verbose != 0 {
                eprintln!("  Recovering segments with Steiner points.");
            }

            while !self.fl[misseglist].is_empty() {
                ms = self.fl[misseglist].len() as i64;
                self.push_list_to(misseglist, SUBSEGSTACK);
                self.fl[misseglist].clear();

                //recoversegments(misseglist, 1, 2);
                self.recoversegments(misseglist, 0, 2); // no full search

                if (self.fl[misseglist].len() as i64) < ms {
                    // The number of missing segments is reduced.
                    continue;
                } else {
                    break;
                }
            } // while (misseglist->objects > 0)

            if self.b.verbose != 0 {
                eprintln!("  Added {} Steiner points in segments.", self.st_segref_count);
                if self.st_volref_count > bak_inpoly_count {
                    eprintln!("  Added another {} Steiner points in volume.", self.st_volref_count - bak_inpoly_count);
                }
            }

            // There may be un-recovered subsegments.
            if !self.fl[misseglist].is_empty() {
                if self.b.verbose != 0 {
                    eprintln!("  !! {} subsegments are missing.", self.fl[misseglist].len());
                }
            }
        }

        if let Some(list) = self.skipped_segment_list.take() {
            if self.b.quiet == 0 {
                eprintln!("  Skipped {} segments due to intersections.", list.len());
            }
            // (delete skipped_segment_list; the pointer is not reset.)
            self.skipped_segment_list = Some(Vec::new());
        }

        if self.st_segref_count > 0 {
            // Try to remove the Steiner points added in segments.
            if self.b.verbose != 0 {
                eprintln!("  Suppressing {} Steiner points in segments.", self.st_segref_count);
            }
            let bak_fliplinklevel = self.b.fliplinklevel;
            self.b.fliplinklevel = 20; // limit this value

            bak_segref_count = self.st_segref_count;
            bak_volref_count = self.st_volref_count;
            let mut i = 0usize;
            while i < self.pl[SUBVERTSTACK].len() {
                // Get the Steiner point.
                rempt = self.pl[SUBVERTSTACK][i];
                let mut fc1 = FlipConstraints::default();
                if !self.removevertexbyflips(rempt, &mut fc1) {
                    // Save it in list.
                    self.pl[bdrysteinerptlist].push(rempt);
                }
                i += 1;
            }
            if self.b.verbose != 0 {
                if self.st_segref_count < bak_segref_count {
                    if bak_volref_count < self.st_volref_count {
                        eprintln!("  Suppressed {} Steiner points in segments.", self.st_volref_count - bak_volref_count);
                    }
                    if (self.st_segref_count + (self.st_volref_count - bak_volref_count)) < bak_segref_count {
                        eprintln!("  Removed {} Steiner points in segments.", bak_segref_count - (self.st_segref_count + (self.st_volref_count - bak_volref_count)));
                    }
                }
            }

            self.b.fliplinklevel = bak_fliplinklevel; // restore it.
            self.pl[SUBVERTSTACK].clear();
        }

        // (tv = clock();)

        if self.b.verbose != 0 {
            eprintln!("  Recovering facets.");
        }

        // Subfaces will be introduced.
        self.checksubfaceflag = 1;

        misshlist = self.fl.alloc();

        // Randomly order the subfaces.
        self.subfaces.traversalinit();
        let mut i: i64 = 0;
        while i < self.subfaces.items {
            s = self.randomnation((i + 1) as u32) as i32;
            // Move the s-th subface to the i-th.
            self.fl[SUBFACSTACK].push(Face::default());
            let last = self.fl[SUBFACSTACK].len() - 1;
            self.fl[SUBFACSTACK][last] = self.fl[SUBFACSTACK][s as usize];
            // Put i-th subface to be the s-th.
            searchsh.sh = self.shellfacetraverse(SUBFACES);
            self.fl[SUBFACSTACK][s as usize] = searchsh;
            i += 1;
        }

        ms = self.subfaces.items;
        nit = 0;
        self.b.fliplinklevel = -1; // Init.
        if self.b.fliplinklevel < 0 {
            self.autofliplinklevel = 1; // Init value.
        }

        loop {
            self.recoversubfaces(misshlist, 0);

            if !self.fl[misshlist].is_empty() {
                if self.b.fliplinklevel >= 0 {
                    break;
                } else {
                    if self.fl[misshlist].len() as i64 >= ms {
                        nit += 1;
                        if nit >= 3 {
                            //break;
                            // Do the last round with unbounded flip link level.
                            //b->fliplinklevel = 100000; // this can be very slow.
                            if self.autofliplinklevel < 30 {
                                self.b.fliplinklevel = 30;
                            } else {
                                self.b.fliplinklevel = self.autofliplinklevel + 30;
                            }
                        }
                    } else {
                        ms = self.fl[misshlist].len() as i64;
                        if nit > 0 {
                            nit -= 1;
                        }
                    }
                    self.push_list_to(misshlist, SUBFACSTACK);
                    self.fl[misshlist].clear();
                    self.autofliplinklevel += self.b.fliplinklevelinc;
                }
            } else {
                // All subfaces are recovered.
                break;
            }
        } // while (1)

        if self.b.verbose != 0 {
            eprintln!("  {} ({}) subfaces are recovered (missing).", self.subfaces.items - self.fl[misshlist].len() as i64, self.fl[misshlist].len());
        }

        if !self.fl[misshlist].is_empty() {
            // There are missing subfaces. Add Steiner points.

            if self.b.verbose != 0 {
                eprintln!("  Recovering Delaunay.");
            }

            let mut fc = FlipConstraints::default();
            self.recoverdelaunay(&mut fc);

            if self.b.verbose != 0 {
                eprintln!("  Recovering facets with Steiner points.");
            }

            while !self.fl[misshlist].is_empty() {
                ms = self.fl[misshlist].len() as i64;
                self.push_list_to(misshlist, SUBFACSTACK);
                self.fl[misshlist].clear();

                self.recoversubfaces(misshlist, 1);

                if (self.fl[misshlist].len() as i64) < ms {
                    continue;
                } else {
                    break;
                }
            }

            if self.b.verbose != 0 {
                eprintln!("  {} ({}) subfaces are recovered (missing).", self.subfaces.items - self.fl[misshlist].len() as i64, self.fl[misshlist].len());
                eprintln!("  Added {} Steiner points in facets.", self.st_facref_count);
            }
        }

        if !self.fl[misshlist].is_empty() {
            let bak_steiner = self.st_facref_count;

            if self.b.verbose != 0 {
                eprintln!("  Recovering Delaunay.");
            }

            let mut fc = FlipConstraints::default();
            self.recoverdelaunay(&mut fc);

            if self.b.verbose != 0 {
                eprintln!("  Recovering facets with Steiner points.");
            }

            while !self.fl[misshlist].is_empty() {
                ms = self.fl[misshlist].len() as i64;
                self.push_list_to(misshlist, SUBFACSTACK);
                self.fl[misshlist].clear();

                self.recoversubfaces(misshlist, 2); // steinerflag = 2;

                if (self.fl[misshlist].len() as i64) < ms {
                    continue;
                } else {
                    break;
                }
            }

            if !self.fl[SUBSEGSTACK].is_empty() {
                // Save unrecovered subsegments.
                for i in 0..self.fl[SUBSEGSTACK].len() {
                    let checkseg = self.fl[SUBSEGSTACK][i];
                    if (checkseg.sh == NULL) || (self.s(checkseg.sh).v[0] == NULL) {
                        continue;
                    }
                    // Check if this subsegment is missing.
                    let neightet = self.sstpivot1(checkseg);
                    if neightet.tet != NULL {
                        continue;
                    }
                    // Save a missing subsegment.
                    self.fl[misseglist].push(checkseg);
                }
                self.fl[SUBSEGSTACK].clear();
            } // if (subsegstack->objects > 0)

            if self.b.verbose != 0 {
                eprintln!("  {} ({}) subfaces are recovered (missing).", self.subfaces.items - self.fl[misshlist].len() as i64, self.fl[misshlist].len());
                eprintln!("  Added {} Steiner points in facets.", self.st_facref_count - bak_steiner);
            }
        }

        // There may be un-recovered subsegments.
        if !self.fl[misshlist].is_empty() {
            if self.b.verbose != 0 {
                eprintln!("  !! {} subfaces are missing.", self.fl[misshlist].len());
            }
            terminatetetgen(2);
        }

        if self.duplicated_facets_count > 0 {
            if self.b.verbose != 0 {
                eprintln!("  Deleting {} duplicated facets.", self.duplicated_facets_count);
            }
            let mut neightet: TriFace;
            let mut spintet: TriFace;
            let mut sfaces: Vec<Face> = Vec::new();
            let mut sseg: Face;
            let snum_limit = 256;
            self.subfaces.traversalinit();
            let mut faceloop = Face { sh: self.shellfacetraverse(SUBFACES), shver: 0 };
            while faceloop.sh != NULL {
                if self.sinfected(faceloop) {
                    // Delete an ignored duplicated subface.
                    self.shellfacedealloc(SUBFACES, faceloop.sh);
                }
                if !self.smarktest3ed(faceloop) {
                    faceloop.shver = 0;
                    neightet = self.stpivot(faceloop);
                    if neightet.tet == NULL {
                        terminatetetgen(2);
                    }
                    // Update the subface connections at its three edges.
                    for _k in 0..3 {
                        sseg = self.sspivot(faceloop);
                        if sseg.sh != NULL {
                            self.ssbond(faceloop, sseg); // Update segment connection.
                        }
                        // Get all subfaces at this edge.
                        sfaces.clear();
                        spintet = neightet;
                        loop {
                            if self.issubface(spintet) {
                                sfaces.push(self.tspivot(spintet));
                                if sfaces.len() > snum_limit {
                                    // Unlikely to happen.
                                    terminatetetgen(2);
                                }
                            }
                            self.fnextself(&mut spintet);
                            if spintet.tet == neightet.tet {
                                break;
                            }
                        }
                        // Re-create the face ring.
                        let snum = sfaces.len();
                        for j in 0..snum.saturating_sub(1) {
                            self.sbond1(sfaces[j], sfaces[j + 1]);
                        }
                        self.sbond1(sfaces[snum - 1], sfaces[0]);
                        enextself(&mut neightet);
                        senextself(&mut faceloop);
                    } // k
                }
                faceloop.sh = self.shellfacetraverse(SUBFACES);
            }
        } // if (duplicated_facets_count > 0l)

        if self.st_facref_count > 0 {
            // Try to remove the Steiner points added in facets.
            if self.b.verbose != 0 {
                eprintln!("  Suppressing {} Steiner points in facets.", self.st_facref_count);
            }
            let bak_fliplinklevel = self.b.fliplinklevel;
            self.b.fliplinklevel = 30; // limit this value

            bak_facref_count = self.st_facref_count;
            let mut i = 0usize;
            while i < self.pl[SUBVERTSTACK].len() {
                // Get the Steiner point.
                rempt = self.pl[SUBVERTSTACK][i];
                let mut fc1 = FlipConstraints::default();
                if !self.removevertexbyflips(rempt, &mut fc1) {
                    // Save it in list.
                    self.pl[bdrysteinerptlist].push(rempt);
                }
                i += 1;
            }
            if self.b.verbose != 0 {
                if self.st_facref_count < bak_facref_count {
                    eprintln!("  Removed {} Steiner points in facets.", bak_facref_count - self.st_facref_count);
                }
            }

            self.b.fliplinklevel = bak_fliplinklevel;
            self.pl[SUBVERTSTACK].clear();
        }

        // There may be missing segments and subfaces.
        if !self.fl[misseglist].is_empty() {
            for i in 0..self.fl[misseglist].len() {
                let checkseg = self.fl[misseglist][i];
                // A saved missing segment might be split or recovered.
                if (checkseg.sh == NULL) || (self.s(checkseg.sh).v[0] == NULL) {
                    continue; // it is split.
                }
                let adjtet = self.sstpivot1(checkseg);
                if adjtet.tet != NULL {
                    continue; // it is recovered.
                }
                // This is a missing segmemt.
                self.fl[SUBSEGSTACK].push(checkseg);
            }
            if !self.fl[SUBSEGSTACK].is_empty() {
                if self.b.quiet == 0 && self.b.nowarning == 0 {
                    eprintln!("Warning:  {} segments are not recovered.", self.fl[SUBSEGSTACK].len());
                }
                //assert(0); // to do...
                self.fl[SUBSEGSTACK].clear();
            }
        }

        if !self.pl[bdrysteinerptlist].is_empty() {
            if self.b.verbose != 0 {
                eprintln!("  {} Steiner points remained in boundary.", self.pl[bdrysteinerptlist].len());
            }
        } // if

        self.boundary_recovery_flag = 0;

        // (Accumulate the dynamic memory: totalworkmemory is not tracked for local lists.)

        self.pl.free(bdrysteinerptlist);
        self.fl.free(misseglist);
        self.fl.free(misshlist);
    }

    /// Appends all items of face list `from` to face list `to` (the
    /// `for (i...) { to->newindex(); *p = fastlookup(from, i); }` loops).
    fn push_list_to(&mut self, from: FL, to: FL) {
        for i in 0..self.fl[from].len() {
            let f = self.fl[from][i];
            self.fl[to].push(f);
        }
    }

    /// tetgen.cxx:24118 (1.6.1)
    ///
    /// `carveholes()`: remove tetrahedra not in the mesh domain (hull tets, volume holes, subdomains whose
    /// boundary facet has the tag 0, and with `-A2` the interior subdomains), then with `-A` spread the region
    /// attributes (and with `-a` without a number the region volume bounds). (Not ported: `-c`.)
    pub fn carveholes(&mut self) {
        let tetarray: TL;
        let hullarray: TL;
        let mut tetloop = TriFace::default();
        let mut neightet;
        let mut checksh;
        let mut checkseg;
        let mut ptloop;

        if self.b.quiet == 0 {
            if self.b.convex != 0 {
                eprintln!("Marking exterior tetrahedra ...");
            } else {
                eprintln!("Removing exterior tetrahedra ...");
            }
        }

        // Initialize the pool of exterior tets.
        tetarray = self.tl.alloc();
        hullarray = self.tl.alloc();
        let mut regiontets: Vec<TriFace> = Vec::new();
        let mut subdomain_tets: Vec<TriFace> = Vec::new();

        if self.b.convert_interior_subdomains_to_holes != 0 {
            // -A2
            if self.b.verbose != 0 {
                eprintln!("  Convert interior subdomains to holes...");
            }
            let workarray = self.tl.alloc();
            let mut converted_subdomains_count = 0;

            self.tetrahedrons.traversalinit();
            tetloop.tet = self.tetrahedrontraverse();
            while tetloop.tet != NULL {
                if !self.ishulltet(tetloop) && !self.infected(tetloop) {
                    // An unmarked region.
                    let mut is_interior_subdomain = true;
                    self.tl[tetarray].clear(); // Re-use this array.
                    self.infect(tetloop);
                    self.tl[tetarray].push(tetloop);
                    // Find and mark all tets.
                    let mut j = 0;
                    while j < self.tl[tetarray].len() {
                        tetloop = self.tl[tetarray][j];
                        for k in 0..4 {
                            neightet = decode(self.t(tetloop.tet).nb[k]);
                            if !self.ishulltet(neightet) {
                                // Is the adjacent tet already checked?
                                if !self.infected(neightet) {
                                    // Is this side protected by a subface?
                                    if !self.issubface(neightet) {
                                        self.infect(neightet);
                                        self.tl[tetarray].push(neightet);
                                    }
                                }
                            } else {
                                is_interior_subdomain = false;
                            }
                        } // k
                        j += 1;
                    } // j
                    if is_interior_subdomain {
                        // Save all tets to workarray.
                        for j in 0..self.tl[tetarray].len() {
                            tetloop = self.tl[tetarray][j];
                            self.tl[workarray].push(tetloop);
                        }
                        converted_subdomains_count += 1;
                    }
                }
                tetloop.tet = self.tetrahedrontraverse();
            }

            // Uninfect processed tets.
            self.tetrahedrons.traversalinit();
            tetloop.tet = self.tetrahedrontraverse();
            while tetloop.tet != NULL {
                self.uninfect(tetloop);
                tetloop.tet = self.tetrahedrontraverse();
            }

            if self.b.verbose != 0 {
                eprintln!("  Found {} holes.", converted_subdomains_count);
            }

            self.tl[tetarray].clear();
            for j in 0..self.tl[workarray].len() {
                tetloop = self.tl[workarray][j];
                self.infect(tetloop);
                self.tl[tetarray].push(tetloop);
            }

            self.tl.free(workarray);
        } // if (b->convert_interior_subdomains_to_holes)

        // Collect unprotected tets and hull tets.
        self.tetrahedrons.traversalinit();
        tetloop.ver = 11; // The face opposite to dummypoint.
        tetloop.tet = self.alltetrahedrontraverse();
        while tetloop.tet != NULL {
            if self.ishulltet(tetloop) {
                // Is this side protected by a subface?
                if !self.issubface(tetloop) {
                    // Collect an unprotected hull tet and tet.
                    self.infect(tetloop);
                    self.tl[hullarray].push(tetloop);
                    // tetloop's face number is 11 & 3 = 3.
                    neightet = decode(self.t(tetloop.tet).nb[3]);
                    if !self.infected(neightet) {
                        self.infect(neightet);
                        self.tl[tetarray].push(neightet);
                    }
                }
            }
            tetloop.tet = self.alltetrahedrontraverse();
        }

        if self.inp.numberofholes > 0 {
            // Mark as infected any tets inside volume holes. (randomsample() and locate() take a point here, where
            //   TetGen passes coordinates: the hole point is a temporary point, removed afterwards.)
            let holelist = self.inp.holelist.clone();
            let holept = self.makepoint(UNUSEDVERTEX);
            for i in (0..3 * self.inp.numberofholes as usize).step_by(3) {
                *self.pt_mut(holept) = [holelist[i], holelist[i + 1], holelist[i + 2]];
                // Search a tet containing the i-th hole point.
                neightet = TriFace { tet: NULL, ver: 0 };
                self.randomsample(holept, &mut neightet);
                if self.locate(holept, &mut neightet, 0) != OUTSIDE {
                    // The tet 'neightet' contain this point.
                    if !self.infected(neightet) {
                        self.infect(neightet);
                        self.tl[tetarray].push(neightet);
                        tetloop = decode(self.t(neightet.tet).nb[neightet.ver & 3]);
                        if !self.issubface(neightet) {
                            // Add its adjacent tet if it is not protected.
                            if !self.infected(tetloop) {
                                self.infect(tetloop);
                                if self.ishulltet(tetloop) {
                                    self.tl[hullarray].push(tetloop);
                                } else {
                                    self.tl[tetarray].push(tetloop);
                                }
                            }
                        } else {
                            // It is protected. Check if its adjacent tet is a hull tet.
                            if self.ishulltet(tetloop) && !self.infected(tetloop) {
                                // It is hull tet, add it into the list. Moreover, the subface is dead, i.e., both
                                //   sides are in exterior.
                                self.infect(tetloop);
                                self.tl[hullarray].push(tetloop);
                            }
                            if self.infected(tetloop) {
                                // Both sides of this subface are in exterior.
                                checksh = self.tspivot(neightet);
                                self.sinfect(checksh); // Only queue it once.
                                self.fl[SUBFACSTACK].push(checksh);
                            }
                        }
                    }
                } else if self.b.quiet == 0 {
                    // A hole point locates outside of the convex hull.
                    eprintln!("Warning:  The {}-th hole point lies outside the convex hull.", i / 3 + 1);
                }
            }
            self.pointdealloc(holept);
        }

        if self.b.regionattrib != 0 && (self.inp.numberofregions > 0) {
            // -A option.
            // Record the tetrahedra that contains the region points for assigning
            //   region attributes after the holes have been carved.
            regiontets = vec![TriFace::default(); self.inp.numberofregions as usize];
            // Mark as marktested any tetrahedra inside volume regions. (A temporary point for the coordinates, as
            //   for the holes.)
            let regionlist = self.inp.regionlist.clone();
            let regionpt = self.makepoint(UNUSEDVERTEX);
            for i in (0..5 * self.inp.numberofregions as usize).step_by(5) {
                *self.pt_mut(regionpt) = [regionlist[i], regionlist[i + 1], regionlist[i + 2]];
                // Search a tet containing the i-th region point.
                neightet = TriFace { tet: NULL, ver: 0 };
                self.randomsample(regionpt, &mut neightet);
                if self.locate(regionpt, &mut neightet, 0) != OUTSIDE {
                    regiontets[i / 5] = neightet;
                } else {
                    if self.b.quiet == 0 {
                        eprintln!("Warning:  The {}-th region point lies outside the convex hull.", i / 5 + 1);
                    }
                    regiontets[i / 5].tet = NULL;
                }
            }
            self.pointdealloc(regionpt);
        }

        if !self.inp.subdomain_facets.is_empty() {
            let nsf = self.inp.subdomain_facets.len();
            subdomain_tets = vec![TriFace::default(); nsf];
            let mut idx2verlist: Vec<Point> = Vec::new();
            self.makeindex2pointmap(&mut idx2verlist);

            for i in 0..nsf {
                subdomain_tets[i].tet = NULL;
                let sf = self.inp.subdomain_facets[i];
                // (TetGen indexes idx2verlist without a range check.)
                let p1 = idx2verlist[sf.v1 as usize];
                let p2 = idx2verlist[sf.v2 as usize];
                let p3 = idx2verlist[sf.v3 as usize];

                // Search the facet.
                let mut checktet = TriFace::default();
                if self.getedge(p1, p2, &mut checktet) == 0 {
                    continue;
                }
                let mut spintet = checktet;
                while self.apex(spintet) != p3 {
                    self.fnextself(&mut spintet);
                    if spintet.tet == checktet.tet {
                        break;
                    }
                }
                if self.apex(spintet) != p3 {
                    continue;
                }
                if !self.issubface(spintet) {
                    if self.b.quiet == 0 {
                        eprintln!("Warning:  Failed to find the {}-th region facet.  ({},{},{}) tag({}).", i + 1, sf.v1, sf.v2, sf.v3, sf.tag);
                    }
                    continue;
                }
                // Save the region tet.
                subdomain_tets[i] = spintet;
                // Is this subdomain a hole? (by checking its tag)
                if sf.tag == 0 {
                    self.infect(spintet); // It is a hole!
                    self.tl[tetarray].push(spintet);
                }
            }
        }

        // Collect all exterior tets (in concave place and in holes).
        let mut i = 0usize;
        while i < self.tl[tetarray].len() {
            let parytet = self.tl[tetarray][i];
            let j = parytet.ver & 3; // j is the current face number.
            for k in 1..4usize {
                self.prefetch_tet(decode(self.t(parytet.tet).nb[(j + k) % 4]).tet);
            }
            // Check the other three adjacent tets.
            for k in 1..4usize {
                neightet = decode(self.t(parytet.tet).nb[(j + k) % 4]);
                // neightet may be a hull tet.
                if !self.infected(neightet) {
                    // Is neightet protected by a subface.
                    if !self.issubface(neightet) {
                        // Not proected. Collect it. (It must not be a hull tet).
                        self.infect(neightet);
                        self.tl[tetarray].push(neightet);
                    } else {
                        // Protected. Check if it is a hull tet.
                        if self.ishulltet(neightet) {
                            // A hull tet. Collect it.
                            self.infect(neightet);
                            self.tl[hullarray].push(neightet);
                            // Both sides of this subface are exterior.
                            checksh = self.tspivot(neightet);
                            // Queue this subface (to be deleted later).
                            self.sinfect(checksh); // Only queue it once.
                            self.fl[SUBFACSTACK].push(checksh);
                        }
                    }
                } else {
                    // Both sides of this face are in exterior.
                    // If there is a subface. It should be collected.
                    if self.issubface(neightet) {
                        checksh = self.tspivot(neightet);
                        if !self.sinfected(checksh) {
                            self.sinfect(checksh);
                            self.fl[SUBFACSTACK].push(checksh);
                        }
                    }
                }
            } // j, k
            i += 1;
        } // i

        if self.b.regionattrib != 0 && (self.inp.numberofregions > 0) {
            // Re-check saved region tets to see if they lie outside.
            for i in 0..self.inp.numberofregions as usize {
                if (regiontets[i].tet != NULL) && self.infected(regiontets[i]) {
                    if self.b.verbose != 0 {
                        eprintln!("Warning:  The {}-th region point lies in the exterior of the domain.", i + 1);
                    }
                    regiontets[i].tet = NULL;
                }
            }
        }

        // Collect vertices which point to infected tets. These vertices
        //   may get deleted after the removal of exterior tets.
        //   If -Y1 option is used, collect all Steiner points for removal.
        //   The lists 'cavetetvertlist' and 'subvertstack' are re-used.
        self.points.traversalinit();
        ptloop = self.pointtraverse();
        while ptloop != NULL {
            if (self.pointtype(ptloop) != UNUSEDVERTEX) && (self.pointtype(ptloop) != DUPLICATEDVERTEX) {
                neightet = decode(self.point2tet(ptloop));
                if self.infected(neightet) {
                    self.pl[CAVETETVERTLIST].push(ptloop);
                }
                if (self.b.cdt == 0 || self.b.nobisect != 0) && (self.b.supsteiner_level > 0) {
                    // -Y/1
                    // Queue it if it is a Steiner point.
                    if self.pointmark(ptloop) > (self.inp.numberofpoints - (if self.inp.firstnumber != 0 { 0 } else { 1 })) {
                        self.pl[SUBVERTSTACK].push(ptloop);
                    }
                }
            }
            ptloop = self.pointtraverse();
        }

        if self.b.convex == 0 && (!self.tl[tetarray].is_empty()) {
            // No -c option.
            // Remove exterior tets. Hull tets are updated.
            let newhullfacearray: TL;
            let mut hulltet;
            let mut casface;
            let mut segloop = Face::default();
            let mut pa;
            let mut pb;
            let mut pc;
            let mut delsegcount: i64 = 0;

            // Collect segments which point to infected tets. Some segments
            //   may get deleted after the removal of exterior tets.
            self.subsegs.traversalinit();
            segloop.sh = self.shellfacetraverse(SUBSEGS);
            while segloop.sh != NULL {
                neightet = self.sstpivot1(segloop);
                if self.infected(neightet) {
                    self.fl[SUBSEGSTACK].push(segloop);
                }
                segloop.sh = self.shellfacetraverse(SUBSEGS);
            }

            newhullfacearray = self.tl.alloc();

            // Create and save new hull tets.
            for i in 0..self.tl[tetarray].len() {
                let parytet = self.tl[tetarray][i];
                for j in 0..4usize {
                    tetloop = decode(self.t(parytet.tet).nb[j]);
                    if !self.infected(tetloop) {
                        // Found a new hull face (must be a subface).
                        checksh = self.tspivot(tetloop);
                        hulltet = self.maketetrahedron();
                        pa = self.org(tetloop);
                        pb = self.dest(tetloop);
                        pc = self.apex(tetloop);
                        self.setvertices(hulltet, pb, pa, pc, DUMMYPOINT);
                        self.bond(tetloop, hulltet);
                        // Update the subface-to-tet map.
                        sesymself(&mut checksh);
                        self.tsbond(hulltet, checksh);
                        // Update the segment-to-tet map.
                        for _k in 0..3 {
                            if self.issubseg(tetloop) {
                                checkseg = self.tsspivot1(tetloop);
                                self.tssbond1(hulltet, checkseg);
                                self.sstbond1(checkseg, hulltet);
                            }
                            enextself(&mut tetloop);
                            eprevself(&mut hulltet);
                        }
                        // Update the point-to-tet map.
                        self.setpoint2tet(pa, encode2(tetloop.tet, 0));
                        self.setpoint2tet(pb, encode2(tetloop.tet, 0));
                        self.setpoint2tet(pc, encode2(tetloop.tet, 0));
                        // Save the exterior tet at this hull face. It still holds pointer
                        //   to the adjacent interior tet. Use it to connect new hull tets.
                        self.tl[newhullfacearray].push(TriFace { tet: parytet.tet, ver: j });
                    } // if (!infected(tetloop))
                } // j
            } // i

            // Connect new hull tets.
            for i in 0..self.tl[newhullfacearray].len() {
                let mut parytet = self.tl[newhullfacearray][i];
                neightet = self.fsym(parytet);
                // Get the new hull tet.
                hulltet = self.fsym(neightet);
                for _j in 0..3 {
                    casface = esym(hulltet);
                    if self.t(casface.tet).nb[casface.ver & 3] == NULL {
                        // Since the boundary of the domain may not be a manifold, we
                        //   find the adjacent hull face by traversing the tets in the
                        //   exterior (which are all infected tets).
                        neightet = parytet;
                        loop {
                            self.fnextself(&mut neightet);
                            if !self.infected(neightet) {
                                break;
                            }
                        }
                        if !self.ishulltet(neightet) {
                            // An interior tet. Get the new hull tet.
                            self.fsymself(&mut neightet);
                            esymself(&mut neightet);
                        }
                        // Bond them together.
                        self.bond(casface, neightet);
                    }
                    enextself(&mut hulltet);
                    enextself(&mut parytet);
                    self.tl[newhullfacearray][i] = parytet;
                } // j
            } // i

            if !self.fl[SUBFACSTACK].is_empty() {
                // Remove all subfaces which do not attach to any tetrahedron.
                //   Segments which are not attached to any subfaces and tets
                //   are deleted too.
                let mut casingout;
                let mut casingin;

                for i in 0..self.fl[SUBFACSTACK].len() {
                    let mut parysh = self.fl[SUBFACSTACK][i];
                    if i == 0 {
                        if self.b.verbose != 0 {
                            eprintln!("Warning:  Removed an exterior face ({}, {}, {}) #{}", self.pointmark(self.sorg(parysh)), self.pointmark(self.sdest(parysh)), self.pointmark(self.sapex(parysh)), self.shellmark(parysh));
                        }
                    }
                    // Dissolve this subface from face links.
                    for _j in 0..3 {
                        casingout = self.spivot(parysh);
                        checkseg = self.sspivot(parysh);
                        if casingout.sh != NULL {
                            casingin = casingout;
                            loop {
                                checksh = self.spivot(casingin);
                                if checksh.sh == parysh.sh {
                                    break;
                                }
                                casingin = checksh;
                            }
                            if casingin.sh != casingout.sh {
                                // Update the link: ... -> casingin -> casingout ->...
                                self.sbond1(casingin, casingout);
                            } else {
                                // Only one subface at this edge is left.
                                self.sdissolve(casingout);
                            }
                            if checkseg.sh != NULL {
                                // Make sure the segment does not connect to a dead one.
                                self.ssbond(casingout, checkseg);
                            }
                        } else if checkseg.sh != NULL {
                            if delsegcount == 0 {
                                if self.b.verbose != 0 {
                                    eprintln!("Warning:  Removed an exterior segment ({}, {}) #{}", self.pointmark(self.sorg(checkseg)), self.pointmark(self.sdest(checkseg)), self.shellmark(checkseg));
                                }
                            }
                            self.shellfacedealloc(SUBSEGS, checkseg.sh);
                            delsegcount += 1;
                        }
                        senextself(&mut parysh);
                        self.fl[SUBFACSTACK][i] = parysh;
                    } // j
                    // Delete this subface.
                    self.shellfacedealloc(SUBFACES, parysh.sh);
                } // i
                if self.b.verbose != 0 {
                    eprintln!("  Deleted {} subfaces.", self.fl[SUBFACSTACK].len());
                }
                self.fl[SUBFACSTACK].clear();
            } // if (subfacstack->objects > 0l)

            if !self.fl[SUBSEGSTACK].is_empty() {
                for i in 0..self.fl[SUBSEGSTACK].len() {
                    let paryseg = self.fl[SUBSEGSTACK][i];
                    if paryseg.sh != NULL && (self.s(paryseg.sh).v[0] != NULL) {
                        neightet = self.sstpivot1(paryseg);
                        if self.infected(neightet) {
                            if self.b.verbose != 0 {
                                eprintln!("Warning:  Removed an exterior segment ({}, {}) #{}", self.pointmark(self.sorg(paryseg)), self.pointmark(self.sdest(paryseg)), self.shellmark(paryseg));
                            }
                            self.shellfacedealloc(SUBSEGS, paryseg.sh);
                            delsegcount += 1;
                        }
                    }
                }
                self.fl[SUBSEGSTACK].clear();
            } // if (subsegstack->objects > 0l)

            if delsegcount > 0 {
                if self.b.verbose != 0 {
                    eprintln!("  Deleted {} segments.", delsegcount);
                }
            }

            if !self.pl[CAVETETVERTLIST].is_empty() {
                // Some vertices may lie in exterior. Marke them as UNUSEDVERTEX.
                let delvertcount = self.unuverts;
                let mut delsteinercount: i64 = 0;

                for i in 0..self.pl[CAVETETVERTLIST].len() {
                    let parypt = self.pl[CAVETETVERTLIST][i];
                    neightet = decode(self.point2tet(parypt));
                    if self.infected(neightet) {
                        // Found an exterior vertex.
                        if self.pointmark(parypt) > (self.inp.numberofpoints - (if self.inp.firstnumber != 0 { 0 } else { 1 })) {
                            // A Steiner point.
                            if self.pointtype(parypt) == FREESEGVERTEX {
                                self.st_segref_count -= 1;
                            } else if self.pointtype(parypt) == FREEFACETVERTEX {
                                self.st_facref_count -= 1;
                            } else {
                                self.st_volref_count -= 1;
                            }
                            delsteinercount += 1;
                            if self.steinerleft > 0 {
                                self.steinerleft += 1;
                            }
                        }
                        self.setpointtype(parypt, UNUSEDVERTEX);
                        self.unuverts += 1;
                    }
                }

                if self.b.verbose != 0 {
                    if self.unuverts > delvertcount {
                        if delsteinercount > 0 {
                            if self.unuverts > (delvertcount + delsteinercount) {
                                eprintln!("  Removed {} exterior input vertices.", self.unuverts - delvertcount - delsteinercount);
                            }
                            eprintln!("  Removed {} exterior Steiner vertices.", delsteinercount);
                        } else {
                            eprintln!("  Removed {} exterior input vertices.", self.unuverts - delvertcount);
                        }
                    }
                }
                self.pl[CAVETETVERTLIST].clear();
                // Comment: 'subvertstack' will be cleaned in routine suppresssteinerpoints().
            } // if (cavetetvertlist->objects > 0l)

            // Update the hull size.
            self.hullsize += self.tl[newhullfacearray].len() as i64 - self.tl[hullarray].len() as i64;

            // Delete all exterior tets and old hull tets.
            for i in 0..self.tl[tetarray].len() {
                let parytet = self.tl[tetarray][i];
                self.tetrahedrondealloc(parytet.tet);
            }
            self.tl[tetarray].clear();

            for i in 0..self.tl[hullarray].len() {
                let parytet = self.tl[hullarray][i];
                self.tetrahedrondealloc(parytet.tet);
            }
            self.tl[hullarray].clear();

            self.tl.free(newhullfacearray);
        } // if (!b->convex && (tetarray->objects > 0l))

        if self.b.convex != 0 && (!self.tl[tetarray].is_empty()) {
            // Not ported: -c (exterior tets get region marker -1 via setelemattribute()).
            terminatetetgen(2);
        }

        if self.b.regionattrib != 0 {
            // With -A option.
            if self.b.quiet == 0 {
                eprintln!("Spreading region attributes.");
            }
            let mut volume: Real;
            let mut attr: i32;
            let mut maxattr: i32 = 0; // Choose a small number here.
            let attrnum = self.numelemattrib - 1;
            // Comment: The element region marker is at the end of the list of
            //   the element attributes.
            let mut regioncount = 0;
            let mut tmpary: Vec<i32> = Vec::new();

            // If has user-defined region attributes.
            if self.inp.numberofregions > 0 {
                // Spread region attributes.
                for i in (0..5 * self.inp.numberofregions as usize).step_by(5) {
                    if regiontets[i / 5].tet != NULL {
                        attr = self.inp.regionlist[i + 3] as i32;
                        if attr > maxattr {
                            maxattr = attr;
                        }
                        volume = self.inp.regionlist[i + 4];
                        self.tl[tetarray].clear(); // Re-use this array.
                        self.infect(regiontets[i / 5]);
                        self.tl[tetarray].push(regiontets[i / 5]);
                        // Collect and set attrs for all tets of this region.
                        self.spread_region(tetarray, attrnum, attr as Real, Some(volume));
                        tmpary.push(attr);
                        regioncount += 1;
                    } // if (regiontets[i/5].tet != NULL)
                } // i
            }

            if !self.inp.subdomain_facets.is_empty() {
                // Spread region attributes.
                for i in 0..self.inp.subdomain_facets.len() {
                    if subdomain_tets[i].tet == NULL {
                        continue;
                    }
                    let sf = self.inp.subdomain_facets[i];
                    if sf.tag == 0 {
                        continue; // skip a hole region
                    }
                    attr = sf.tag;
                    if attr > maxattr {
                        maxattr = attr;
                    }
                    volume = 0.; //sf.maxvol; // must initialize.
                    self.tl[tetarray].clear(); // Re-use this array.
                    self.infect(subdomain_tets[i]);
                    self.tl[tetarray].push(subdomain_tets[i]);
                    // Collect and set attrs for all tets of this region.
                    self.spread_region(tetarray, attrnum, attr as Real, Some(volume));
                    tmpary.push(attr);
                    regioncount += 1;
                } // i
            }

            // Set attributes for all tetrahedra.
            attr = maxattr + 1;
            self.tetrahedrons.traversalinit();
            tetloop.tet = self.tetrahedrontraverse();
            while tetloop.tet != NULL {
                if !self.infected(tetloop) {
                    // An unmarked region.
                    self.tl[tetarray].clear(); // Re-use this array.
                    self.infect(tetloop);
                    self.tl[tetarray].push(tetloop);
                    // Find and mark all tets.
                    self.spread_region(tetarray, attrnum, attr as Real, None);
                    tmpary.push(attr);
                    attr += 1; // Increase the attribute.
                    regioncount += 1;
                }
                tetloop.tet = self.tetrahedrontraverse();
            }

            // Uninfect processed tets.
            self.tetrahedrons.traversalinit();
            tetloop.tet = self.tetrahedrontraverse();
            while tetloop.tet != NULL {
                self.uninfect(tetloop);
                tetloop.tet = self.tetrahedrontraverse();
            }

            // Until here, every tet has a region attribute.
            self.subdomains = regioncount; // Remember it for output.
            self.subdomain_markers = tmpary;

            if self.b.verbose != 0 {
                if regioncount > 1 {
                    eprintln!("  Found {} subdomains.", regioncount);
                } else {
                    eprintln!("  Found {} domain.", regioncount);
                }
            }
        } // if (b->regionattrib)
        self.tl.free(tetarray);
        self.tl.free(hullarray);

        if self.b.convex == 0 {
            // No -c option
            // The mesh is non-convex now.
            self.nonconvex = 1;

            // Push all hull tets into 'flipstack'.
            self.tetrahedrons.traversalinit();
            tetloop.ver = 11; // The face opposite to dummypoint.
            tetloop.tet = self.alltetrahedrontraverse();
            while tetloop.tet != NULL {
                if self.t(tetloop.tet).v[3] == DUMMYPOINT {
                    neightet = self.fsym(tetloop);
                    self.flippush(&neightet);
                }
                tetloop.tet = self.alltetrahedrontraverse();
            }

            let mut fc = FlipConstraints::default();
            fc.enqflag = 2;
            let sliver_peel_count = self.lawsonflip3d(&mut fc);

            if sliver_peel_count > 0 {
                if self.b.verbose != 0 {
                    eprintln!("  Removed {} hull slivers.", sliver_peel_count);
                }
            }
            self.bl[UNFLIPQUEUE].clear();
        } // if (!b->convex)
    }

    /// The loop of `carveholes()` (three copies in TetGen) that spreads a region attribute (and, with `volume` and
    /// `-a` without a number, its volume bound) from the infected tets of `tetarray` over the tets reached without
    /// crossing a subface, infecting them.
    fn spread_region(&mut self, tetarray: TL, attrnum: i32, attr: Real, volume: Option<Real>) {
        let mut j = 0;
        while j < self.tl[tetarray].len() {
            let tetloop = self.tl[tetarray][j];
            self.setelemattribute(tetloop.tet, attrnum, attr);
            if let Some(volume) = volume {
                if self.b.varvolume != 0 {
                    // If has -a option.
                    self.setvolumebound(tetloop.tet, volume);
                }
            }
            for k in 0..4 {
                let neightet = decode(self.t(tetloop.tet).nb[k]);
                // Is the adjacent already checked?
                if !self.infected(neightet) {
                    // Is this side protected by a subface?
                    if !self.issubface(neightet) {
                        self.infect(neightet);
                        self.tl[tetarray].push(neightet);
                    }
                }
            } // k
            j += 1;
        } // j
    }
}
