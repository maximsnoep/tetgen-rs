//! Delaunay tetrahedralization (tetgen.cxx, `delaunay_cxx`).
//!
//! Port of TetGen 1.6.1 by Hang Si (WIAS Berlin). AGPL-3.0-or-later.

use crate::mesh::*;

/// The C library's `srand()` / `rand()`, which TetGen uses to permute the vertices (`incrementaldelaunay()`), to
/// pick walk directions (`locate_dt()`) and new handles (`insert_vertex_bw()`), and elsewhere. TetGen's result
/// depends on the C runtime it was built with, so both common ones are reproduced: glibc (`TYPE_3` additive feedback
/// generator; the default, as TetGen built on Linux) and the Microsoft CRT (`Behavior::msvc_rand`, as TetGen built on
/// Windows). The C state is global: the mesh keeps one generator (`TetgenMesh::crand`), reseeded where TetGen calls
/// `srand()`.
pub(crate) enum CRand {
    Msvc { holdrand: u32 },
    Glibc { r: [i32; 34], k: usize },
}

impl CRand {
    /// `srand(seed)`.
    pub(crate) fn srand(seed: u32, msvc: bool) -> Self {
        if msvc {
            return CRand::Msvc { holdrand: seed };
        }
        // glibc `srandom_r` with `TYPE_3`, then 310 discarded outputs.
        let mut r = [0i32; 344];
        let seed = if seed == 0 { 1 } else { seed };
        r[0] = seed as i32;
        for i in 1..31 {
            // Schrage's method, as glibc: (16807 * r) % 2147483647.
            let hi = r[i - 1] / 127773;
            let lo = r[i - 1] % 127773;
            let mut word = 16807i64 * lo as i64 - 2836i64 * hi as i64;
            if word < 0 {
                word += 2147483647;
            }
            r[i] = word as i32;
        }
        for i in 31..34 {
            r[i] = r[i - 31];
        }
        for i in 34..344 {
            r[i] = r[i - 31].wrapping_add(r[i - 3]);
        }
        let mut ring = [0i32; 34];
        ring.copy_from_slice(&r[310..344]);
        // ring[j] holds r[310 + j]; the next output index is 344 (= ring slot 0 modulo 34).
        CRand::Glibc { r: ring, k: 0 }
    }

    /// `rand()`: in `0..=0x7fff` (MSVC) or `0..=0x7fffffff` (glibc).
    pub(crate) fn rand(&mut self) -> i32 {
        match self {
            CRand::Msvc { holdrand } => {
                *holdrand = holdrand.wrapping_mul(214013).wrapping_add(2531011);
                ((*holdrand >> 16) & 0x7fff) as i32
            }
            CRand::Glibc { r, k } => {
                // r[n] = r[n - 31] + r[n - 3], with r[n - 34] stored at ring slot k.
                let a = r[(*k + 3) % 34]; // r[n - 31]
                let b = r[(*k + 31) % 34]; // r[n - 3]
                let v = a.wrapping_add(b);
                r[*k] = v;
                *k = (*k + 1) % 34;
                ((v as u32) >> 1) as i32
            }
        }
    }
}

impl TetgenMesh {
    /// tetgen.cxx:10890 (1.6.1)
    ///
    /// transfernodes()    Read the vertices from the input (tetgenio).
    ///
    /// Transferring all points from input ('in->pointlist') to TetGen's 'points'. All points are
    /// indexed (the first point index is 'in->firstnumber'). Each point's type is initialized as
    /// UNUSEDVERTEX. The bounding box (xmax, xmin, ...) and the diameter (longest) of the point
    /// set are calculated.
    pub fn transfernodes(&mut self) {
        let mut pointloop: Point;
        let (mut x, mut y, mut z): (Real, Real, Real);
        let mut coordindex: usize;
        let mut attribindex: usize = 0;
        let mut mtrindex: usize = 0;
        let mut i: i32;

        // Read the points.
        coordindex = 0;
        i = 0;
        while i < self.inp.numberofpoints {
            pointloop = self.makepoint(UNUSEDVERTEX);
            // Read the point coordinates.
            x = self.inp.pointlist[coordindex];
            self.pt_mut(pointloop)[0] = x;
            coordindex += 1;
            y = self.inp.pointlist[coordindex];
            self.pt_mut(pointloop)[1] = y;
            coordindex += 1;
            z = self.inp.pointlist[coordindex];
            self.pt_mut(pointloop)[2] = z;
            coordindex += 1;
            // Read the point attributes. (Including point weights.)
            for j in 0..self.inp.numberofpointattributes {
                let v = self.inp.pointattributelist[attribindex];
                attribindex += 1;
                self.setpointattr(pointloop, j, v);
            }
            // Read the point metric tensor.
            for j in 0..self.inp.numberofpointmtrs {
                let mtr = self.inp.pointmtrlist[mtrindex] * self.b.metric_scale;
                mtrindex += 1;
                // pointloop[pointmtrindex + j] = mtr: the slots after pointmtrindex are the metric (sizeoftensor - 1
                // of them with an insertion radius) and then the insertion radius. (A metric value beyond these
                // slots overwrites the point's pointers in TetGen, undefined behaviour; the port drops it.)
                let nmtr = self.sizeoftensor - self.useinsertradius;
                if j < nmtr {
                    self.pts[pointloop as usize].mtr = mtr;
                } else if j < self.sizeoftensor {
                    self.setpointinsradius(pointloop, mtr);
                }
            }
            if self.b.weighted != 0 {
                // -w option
                // Not ported: -w (point weights are not stored).
                terminatetetgen(2);
            }
            // Determine the smallest and largest x, y and z coordinates.
            if i == 0 {
                self.xmin = x;
                self.xmax = x;
                self.ymin = y;
                self.ymax = y;
                self.zmin = z;
                self.zmax = z;
            } else {
                self.xmin = if x < self.xmin { x } else { self.xmin };
                self.xmax = if x > self.xmax { x } else { self.xmax };
                self.ymin = if y < self.ymin { y } else { self.ymin };
                self.ymax = if y > self.ymax { y } else { self.ymax };
                self.zmin = if z < self.zmin { z } else { self.zmin };
                self.zmax = if z > self.zmax { z } else { self.zmax };
            }
            i += 1;
        }

        x = self.xmax - self.xmin;
        y = self.ymax - self.ymin;
        z = self.zmax - self.zmin;

        // Let dummypoint represent the center of the bbox.
        let d = [0.5 * x + self.xmin, 0.5 * y + self.ymin, 0.5 * z + self.zmin];
        *self.pt_mut(DUMMYPOINT) = d;

        // Calculate additionally three above points.
        let ap = self.above_points;
        *self.pt_mut(ap[0]) = [d[0] + x, d[1], d[2]];
        *self.pt_mut(ap[1]) = [d[0], d[1] + y, d[2]];
        *self.pt_mut(ap[2]) = [d[0], d[1], d[2] + z];

        self.pred.exactinit(self.b.verbose, self.b.noexact, self.b.nostaticfilter, x, y, z);

        // Use the number of points as the random seed.
        self.srand(self.inp.numberofpoints as u32);

        // 'longest' is the largest possible edge length formed by input vertices.
        self.longest = (x * x + y * y + z * z).sqrt();
        if self.longest == 0.0 {
            // printf("Error:  The point set is trivial.\n");
            terminatetetgen(10);
        }
        // Two identical points are distinguished by 'minedgelength'.
        self.minedgelength = self.longest * self.b.epsilon;
    }

    /// tetgen.cxx:11018 (1.6.1)
    ///
    /// hilbert_init()    Initialize the Gray code permutation table.
    ///
    /// The table 'transgc' has 8 x 3 x 8 entries. It contains all possible Gray code sequences
    /// traveled by the 1st order Hilbert curve in 3 dimensions. The first column is the Gray code
    /// of the entry point of the curve, and the second column is the direction (0, 1, or 2, 0
    /// means the x-axis) where the exit point of curve lies.
    ///
    /// The table 'tsb1mod3' contains the numbers of trailing set '1' bits of the indices from 0
    /// to 7, modulo by '3'.
    pub fn hilbert_init(&mut self, n: i32) {
        let mut gc = [0i32; 8];
        let (nn, mask, mut travel_bit): (i32, i32, i32);
        let (mut f, mut k, mut g): (i32, i32, i32);
        let (mut v, mut c): (i32, i32);

        nn = if n == 2 { 4 } else { 8 };
        mask = if n == 2 { 3 } else { 7 };

        // Generate the Gray code sequence.
        for i in 0..nn {
            gc[i as usize] = i ^ (i >> 1);
        }

        for e in 0..nn {
            for d in 0..n {
                // Calculate the end point (f).
                f = e ^ (1 << d); // Toggle the d-th bit of 'e'.
                // travel_bit = 2**p, the bit we want to travel.
                travel_bit = e ^ f;
                for i in 0..nn {
                    // Rotate gc[i] left by (p + 1) % n bits.
                    k = gc[i as usize] * (travel_bit * 2);
                    g = (k | (k / nn)) & mask;
                    // Calculate the permuted Gray code by xor with the start point (e).
                    self.transgc[e as usize][d as usize][i as usize] = g ^ e;
                }
            } // d
        } // e

        // Count the consecutive '1' bits (trailing) on the right.
        self.tsb1mod3[0] = 0;
        for i in 1..nn {
            v = !i; // Count the 0s.
            v = (v ^ (v - 1)) >> 1; // Set v's trailing 0s to 1s and zero rest
            c = 0;
            while v != 0 {
                v >>= 1;
                c += 1;
            }
            self.tsb1mod3[i as usize] = c % n;
        }
    }

    /// tetgen.cxx:11067 (1.6.1)
    #[allow(clippy::too_many_arguments)]
    pub fn hilbert_split(&mut self, vertexarray: &mut [Point], arraysize: i32, gc0: i32, gc1: i32, bxmin: Real, bxmax: Real, bymin: Real, bymax: Real, bzmin: Real, bzmax: Real) -> i32 {
        let mut swapvert: Point;
        let axis: usize;
        let d: i32;
        let split: Real;
        let (mut i, mut j): (i32, i32);

        // Find the current splitting axis. 'axis' is a value 0, or 1, or 2, which
        //   correspoding to x-, or y- or z-axis.
        axis = ((gc0 ^ gc1) >> 1) as usize;

        // Calulate the split position along the axis.
        if axis == 0 {
            split = 0.5 * (bxmin + bxmax);
        } else if axis == 1 {
            split = 0.5 * (bymin + bymax);
        } else {
            // == 2
            split = 0.5 * (bzmin + bzmax);
        }

        // Find the direction (+1 or -1) of the axis. If 'd' is +1, the direction
        //   of the axis is to the positive of the axis, otherwise, it is -1.
        d = if (gc0 & (1 << axis)) == 0 { 1 } else { -1 };

        // Partition the vertices into left- and right-arrays such that left points
        //   have Hilbert indices lower than the right points.
        i = 0;
        j = arraysize - 1;

        // Partition the vertices into left- and right-arrays.
        if d > 0 {
            loop {
                while i < arraysize {
                    if self.pt(vertexarray[i as usize])[axis] >= split {
                        break;
                    }
                    i += 1;
                }
                while j >= 0 {
                    if self.pt(vertexarray[j as usize])[axis] < split {
                        break;
                    }
                    j -= 1;
                }
                // Is the partition finished?
                if i == (j + 1) {
                    break;
                }
                // Swap i-th and j-th vertices.
                swapvert = vertexarray[i as usize];
                vertexarray[i as usize] = vertexarray[j as usize];
                vertexarray[j as usize] = swapvert;
                // Continue patitioning the array;
            }
        } else {
            loop {
                while i < arraysize {
                    if self.pt(vertexarray[i as usize])[axis] <= split {
                        break;
                    }
                    i += 1;
                }
                while j >= 0 {
                    if self.pt(vertexarray[j as usize])[axis] > split {
                        break;
                    }
                    j -= 1;
                }
                // Is the partition finished?
                if i == (j + 1) {
                    break;
                }
                // Swap i-th and j-th vertices.
                swapvert = vertexarray[i as usize];
                vertexarray[i as usize] = vertexarray[j as usize];
                vertexarray[j as usize] = swapvert;
                // Continue patitioning the array;
            }
        }

        i
    }

    /// tetgen.cxx:11138 (1.6.1)
    ///
    /// hilbert_sort3()    Sort points using the 3d Hilbert curve.
    #[allow(clippy::too_many_arguments)]
    pub fn hilbert_sort3(&mut self, vertexarray: &mut [Point], arraysize: i32, e: i32, d: i32, bxmin: Real, bxmax: Real, bymin: Real, bymax: Real, bzmin: Real, bzmax: Real, depth: i32) {
        let (mut x1, mut x2, mut y1, mut y2, mut z1, mut z2): (Real, Real, Real, Real, Real, Real);
        let mut p = [0i32; 9];
        let (mut e_w, mut d_w, mut k, mut ei, mut di): (i32, i32, i32, i32, i32);
        let n: i32 = 3;
        let mask: i32 = 7;
        let tg = self.transgc[e as usize][d as usize];

        p[0] = 0;
        p[8] = arraysize;

        // Sort the points according to the 1st order Hilbert curve in 3d.
        p[4] = self.hilbert_split(vertexarray, p[8], tg[3], tg[4], bxmin, bxmax, bymin, bymax, bzmin, bzmax);
        p[2] = self.hilbert_split(vertexarray, p[4], tg[1], tg[2], bxmin, bxmax, bymin, bymax, bzmin, bzmax);
        p[1] = self.hilbert_split(vertexarray, p[2], tg[0], tg[1], bxmin, bxmax, bymin, bymax, bzmin, bzmax);
        p[3] = self.hilbert_split(&mut vertexarray[p[2] as usize..], p[4] - p[2], tg[2], tg[3], bxmin, bxmax, bymin, bymax, bzmin, bzmax) + p[2];
        p[6] = self.hilbert_split(&mut vertexarray[p[4] as usize..], p[8] - p[4], tg[5], tg[6], bxmin, bxmax, bymin, bymax, bzmin, bzmax) + p[4];
        p[5] = self.hilbert_split(&mut vertexarray[p[4] as usize..], p[6] - p[4], tg[4], tg[5], bxmin, bxmax, bymin, bymax, bzmin, bzmax) + p[4];
        p[7] = self.hilbert_split(&mut vertexarray[p[6] as usize..], p[8] - p[6], tg[6], tg[7], bxmin, bxmax, bymin, bymax, bzmin, bzmax) + p[6];

        if self.b.hilbert_order > 0 {
            // A maximum order is prescribed.
            if (depth + 1) == self.b.hilbert_order {
                // The maximum prescribed order is reached.
                return;
            }
        }

        // Recursively sort the points in sub-boxes.
        for w in 0..8i32 {
            let wu = w as usize;
            // w is the local Hilbert index (NOT Gray code).
            // Sort into the sub-box either there are more than 2 points in it, or
            //   the prescribed order of the curve is not reached yet.
            if (p[wu + 1] - p[wu]) > self.b.hilbert_limit {
                // Calculcate the start point (ei) of the curve in this sub-box.
                //   update e = e ^ (e(w) left_rotate (d+1)).
                if w == 0 {
                    e_w = 0;
                } else {
                    //   calculate e(w) = gc(2 * floor((w - 1) / 2)).
                    k = 2 * ((w - 1) / 2);
                    e_w = k ^ (k >> 1); // = gc(k).
                }
                k = e_w;
                e_w = ((k << (d + 1)) & mask) | ((k >> (n - d - 1)) & mask);
                ei = e ^ e_w;
                // Calulcate the direction (di) of the curve in this sub-box.
                //   update d = (d + d(w) + 1) % n
                if w == 0 {
                    d_w = 0;
                } else {
                    d_w = if (w % 2) == 0 { self.tsb1mod3[wu - 1] } else { self.tsb1mod3[wu] };
                }
                di = (d + d_w + 1) % n;
                // Calculate the bounding box of the sub-box.
                if (tg[wu] & 1) != 0 {
                    // x-axis
                    x1 = 0.5 * (bxmin + bxmax);
                    x2 = bxmax;
                } else {
                    x1 = bxmin;
                    x2 = 0.5 * (bxmin + bxmax);
                }
                if (tg[wu] & 2) != 0 {
                    // y-axis
                    y1 = 0.5 * (bymin + bymax);
                    y2 = bymax;
                } else {
                    y1 = bymin;
                    y2 = 0.5 * (bymin + bymax);
                }
                if (tg[wu] & 4) != 0 {
                    // z-axis
                    z1 = 0.5 * (bzmin + bzmax);
                    z2 = bzmax;
                } else {
                    z1 = bzmin;
                    z2 = 0.5 * (bzmin + bzmax);
                }
                self.hilbert_sort3(&mut vertexarray[p[wu] as usize..], p[wu + 1] - p[wu], ei, di, x1, x2, y1, y2, z1, z2, depth + 1);
            } // if (p[w+1] - p[w] > 1)
        } // w
    }

    /// tetgen.cxx:11238 (1.6.1)
    ///
    /// brio_multiscale_sort()    Sort the points using BRIO and Hilbert curve.
    pub fn brio_multiscale_sort(&mut self, vertexarray: &mut [Point], arraysize: i32, threshold: i32, ratio: Real, depth: &mut i32) {
        let mut middle: i32;

        middle = 0;
        if arraysize >= threshold {
            *depth += 1;
            middle = (arraysize as Real * ratio) as i32;
            self.brio_multiscale_sort(vertexarray, middle, threshold, ratio, depth);
        }
        // Sort the right-array (rnd-th round) using the Hilbert curve.
        let (xmin, xmax, ymin, ymax, zmin, zmax) = (self.xmin, self.xmax, self.ymin, self.ymax, self.zmin, self.zmax);
        self.hilbert_sort3(
            &mut vertexarray[middle as usize..],
            arraysize - middle,
            0,
            0, // e, d
            xmin,
            xmax,
            ymin,
            ymax,
            zmin,
            zmax,
            0,
        ); // depth.
    }

    /// tetgen.cxx:11260 (1.6.1)
    ///
    /// randomnation()    Generate a random number between 0 and 'choices' - 1.
    pub fn randomnation(&mut self, choices: u32) -> u64 {
        let mut newrandom: u64;
        let choices = choices as u64;

        if choices >= 714025 {
            newrandom = (self.randomseed * 1366 + 150889) % 714025;
            self.randomseed = (newrandom * 1366 + 150889) % 714025;
            newrandom = newrandom * (choices / 714025) + self.randomseed;
            if newrandom >= choices { newrandom - choices } else { newrandom }
        } else {
            self.randomseed = (self.randomseed * 1366 + 150889) % 714025;
            self.randomseed % choices
        }
    }

    /// tetgen.cxx:11290 (1.6.1)
    ///
    /// randomsample()    Randomly sample the tetrahedra for point loation.
    ///
    /// Searching begins from one of handles:  the input 'searchtet', a recently encountered
    /// tetrahedron 'recenttet',  or from one chosen from a random sample.  The choice is made by
    /// determining which one's origin is closest to the point we are searching for.
    ///
    /// Pool mapping: TetGen's `tetrahedrons` memorypool hands out items block by block, each block
    /// holding `itemsperblock = b->tetrahedraperblock` items, in allocation order (dead items are
    /// reused from a stack and do not advance `maxitems`). Our arena hands out slots the same way
    /// (`MemPool`), so the k-th item ever handed out since the last restart (k = 0, 1, ..., i.e.
    /// `maxitems = next - first`) is slot `first + k`, and item `samplenum` of block `i` is slot
    /// `first + i * tetrahedraperblock + samplenum`. Blocks are walked from `firstblock` in the same
    /// order, so the same random choices pick the same tets. A dead tet has `tet[4] == NULL`, i.e.
    /// `v[0] == NULL`.
    pub fn randomsample(&mut self, searchpt: Point, searchtet: &mut TriFace) {
        let mut torg: [Real; 3];
        let mut tetptr: u32;
        let (mut sampleblocks, samplesperblock, mut samplenum): (i64, i64, i64);
        let tetblocks: i64;
        let (mut i, mut j): (i64, i64);
        let mut searchdist: Real;
        let mut dist: Real;
        let sp = self.pt(searchpt);

        if self.b.verbose > 2 {
            eprintln!("      Random sampling tetrahedra for searching point {}.", self.pointmark(searchpt));
        }

        if self.nonconvex == 0 {
            if searchtet.tet == NULL {
                // A null tet. Choose the recenttet as the starting tet.
                *searchtet = self.recenttet;
            }

            // 'searchtet' should be a valid tetrahedron. Choose the base face
            //   whose vertices must not be 'dummypoint'.
            searchtet.ver = 3;
            // Record the distance from its origin to the searching point.
            torg = self.pt(self.org(*searchtet));
            searchdist = (sp[0] - torg[0]) * (sp[0] - torg[0]) + (sp[1] - torg[1]) * (sp[1] - torg[1]) + (sp[2] - torg[2]) * (sp[2] - torg[2]);

            // If a recently encountered tetrahedron has been recorded and has not
            //   been deallocated, test it as a good starting point.
            if self.recenttet.tet != searchtet.tet {
                self.recenttet.ver = 3;
                torg = self.pt(self.org(self.recenttet));
                dist = (sp[0] - torg[0]) * (sp[0] - torg[0]) + (sp[1] - torg[1]) * (sp[1] - torg[1]) + (sp[2] - torg[2]) * (sp[2] - torg[2]);
                if dist < searchdist {
                    *searchtet = self.recenttet;
                    searchdist = dist;
                }
            }
        } else {
            // The mesh is non-convex. Do not use 'recenttet'.
            searchdist = self.longest;
        }

        // Select "good" candidate using k random samples, taking the closest one.
        //   The number of random samples taken is proportional to the fourth root
        //   of the number of tetrahedra in the mesh.
        while self.samples * self.samples * self.samples * self.samples < self.tetrahedrons.items {
            self.samples += 1;
        }
        // tetrahedrons->maxitems.
        let maxitems: i64 = (self.tetrahedrons.next - self.tetrahedrons.first) as i64;
        let tpb: i64 = self.b.tetrahedraperblock as i64;
        // Find how much blocks in current tet pool.
        tetblocks = (maxitems + tpb - 1) / tpb;
        // Find the average samples per block. Each block at least have 1 sample.
        samplesperblock = 1 + (self.samples / tetblocks);
        sampleblocks = self.samples / samplesperblock;
        if sampleblocks == 0 {
            sampleblocks = 1; // at least one sample block is needed.
        }
        i = 0;
        while i < sampleblocks {
            // The first item of block i (firsttet).
            let firsttet: u32 = self.tetrahedrons.first + (i * tpb) as u32;
            j = 0;
            while j < samplesperblock {
                if i == tetblocks - 1 {
                    // This is the last block.
                    samplenum = self.randomnation((maxitems - (i * tpb)) as i32 as u32) as i64;
                } else {
                    samplenum = self.randomnation(self.b.tetrahedraperblock as u32) as i64;
                }
                tetptr = firsttet + samplenum as u32;
                let torgp = self.t(tetptr).v[0];
                if torgp != NULL {
                    torg = self.pt(torgp);
                    dist = (sp[0] - torg[0]) * (sp[0] - torg[0]) + (sp[1] - torg[1]) * (sp[1] - torg[1]) + (sp[2] - torg[2]) * (sp[2] - torg[2]);
                    if dist < searchdist {
                        searchtet.tet = tetptr;
                        searchtet.ver = 11; // torg = org(t);
                        searchdist = dist;
                    }
                } else {
                    // A dead tet. Re-sample it.
                    if i != tetblocks - 1 {
                        j -= 1;
                    }
                }
                j += 1;
            }
            // sampleblock = (void **) *sampleblock;
            i += 1;
        }
    }

    /// tetgen.cxx:11532 (1.6.1; TetGen's default for `chkencflag` is 0).
    ///
    /// locate()    Find a tetrahedron containing a given point.
    ///
    /// Begins its search from 'searchtet', assume there is a line segment L from a vertex of
    /// 'searchtet' to the query point 'searchpt', and simply walk towards 'searchpt' by
    /// traversing all faces intersected by L.
    ///
    /// On completion, 'searchtet' is a tetrahedron that contains 'searchpt'. The returned value
    /// indicates one of the following cases:
    ///   - ONVERTEX, the search point lies on the origin of 'searchtet'.
    ///   - ONEDGE, the search point lies on an edge of 'searchtet'.
    ///   - ONFACE, the search point lies on a face of 'searchtet'.
    ///   - INTET, the search point lies in the interior of 'searchtet'.
    ///   - OUTSIDE, the search point lies outside the mesh. 'searchtet' is a hull face which is
    ///     visible by the search point.
    ///
    /// WARNING: This routine is designed for convex triangulations, and will not generally work
    /// after the holes and concavities have been carved.
    pub fn locate(&mut self, searchpt: Point, searchtet: &mut TriFace, chkencflag: i32) -> LocateResult {
        const ORGMOVE: i32 = 0;
        const DESTMOVE: i32 = 1;
        const APEXMOVE: i32 = 2;
        let (mut torg, mut tdest, mut tapex, mut toppo): (Point, Point, Point, Point);
        let mut nextmove: i32;
        let (mut ori, mut oriorg, mut oridest, mut oriapex): (Real, Real, Real, Real);
        let mut loc: LocateResult = OUTSIDE;
        let mut s: i32;

        torg = NULL;
        tdest = NULL;
        tapex = NULL;
        toppo = NULL;
        let _ = toppo;

        if searchtet.tet == NULL {
            // A null tet. Choose the recenttet as the starting tet.
            searchtet.tet = self.recenttet.tet;
        }

        // Check if we are in the outside of the convex hull.
        if self.ishulltet(*searchtet) {
            // Get its adjacent tet (inside the hull).
            searchtet.tet = decode(self.t(searchtet.tet).nb[3]).tet;
        }

        // Let searchtet be the face such that 'searchpt' lies above to it.
        searchtet.ver = 0;
        while searchtet.ver < 4 {
            torg = self.org(*searchtet);
            tdest = self.dest(*searchtet);
            tapex = self.apex(*searchtet);
            ori = self.orient3d(torg, tdest, tapex, searchpt);
            if ori < 0.0 {
                break;
            }
            searchtet.ver += 1;
        }
        if searchtet.ver == 4 {
            terminatetetgen(2);
        }

        // Walk through tetrahedra to locate the point.
        loop {
            toppo = self.oppo(*searchtet);

            // Check if the vertex is we seek.
            if toppo == searchpt {
                // Adjust the origin of searchtet to be searchpt.
                esymself(searchtet);
                eprevself(searchtet);
                loc = ONVERTEX; // return ONVERTEX;
                break;
            }

            // We enter from one of serarchtet's faces, which face do we exit?
            oriorg = self.orient3d(tdest, tapex, toppo, searchpt);
            oridest = self.orient3d(tapex, torg, toppo, searchpt);
            oriapex = self.orient3d(torg, tdest, toppo, searchpt);

            // Now decide which face to move. It is possible there are more than one
            //   faces are viable moves. If so, randomly choose one.
            if oriorg < 0.0 {
                if oridest < 0.0 {
                    if oriapex < 0.0 {
                        // All three faces are possible.
                        s = self.randomnation(3) as i32; // 's' is in {0,1,2}.
                        if s == 0 {
                            nextmove = ORGMOVE;
                        } else if s == 1 {
                            nextmove = DESTMOVE;
                        } else {
                            nextmove = APEXMOVE;
                        }
                    } else {
                        // Two faces, opposite to origin and destination, are viable.
                        if self.randomnation(2) != 0 {
                            nextmove = ORGMOVE;
                        } else {
                            nextmove = DESTMOVE;
                        }
                    }
                } else {
                    if oriapex < 0.0 {
                        // Two faces, opposite to origin and apex, are viable.
                        if self.randomnation(2) != 0 {
                            nextmove = ORGMOVE;
                        } else {
                            nextmove = APEXMOVE;
                        }
                    } else {
                        // Only the face opposite to origin is viable.
                        nextmove = ORGMOVE;
                    }
                }
            } else {
                if oridest < 0.0 {
                    if oriapex < 0.0 {
                        // Two faces, opposite to destination and apex, are viable.
                        if self.randomnation(2) != 0 {
                            nextmove = DESTMOVE;
                        } else {
                            nextmove = APEXMOVE;
                        }
                    } else {
                        // Only the face opposite to destination is viable.
                        nextmove = DESTMOVE;
                    }
                } else {
                    if oriapex < 0.0 {
                        // Only the face opposite to apex is viable.
                        nextmove = APEXMOVE;
                    } else {
                        // The point we seek must be on the boundary of or inside this
                        //   tetrahedron. Check for boundary cases.
                        if oriorg == 0.0 {
                            // Go to the face opposite to origin.
                            enextesymself(searchtet);
                            if oridest == 0.0 {
                                eprevself(searchtet); // edge oppo->apex
                                if oriapex == 0.0 {
                                    // oppo is duplicated with p.
                                    loc = ONVERTEX; // return ONVERTEX;
                                    break;
                                }
                                loc = ONEDGE; // return ONEDGE;
                                break;
                            }
                            if oriapex == 0.0 {
                                enextself(searchtet); // edge dest->oppo
                                loc = ONEDGE; // return ONEDGE;
                                break;
                            }
                            loc = ONFACE; // return ONFACE;
                            break;
                        }
                        if oridest == 0.0 {
                            // Go to the face opposite to destination.
                            eprevesymself(searchtet);
                            if oriapex == 0.0 {
                                eprevself(searchtet); // edge oppo->org
                                loc = ONEDGE; // return ONEDGE;
                                break;
                            }
                            loc = ONFACE; // return ONFACE;
                            break;
                        }
                        if oriapex == 0.0 {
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
            if nextmove == ORGMOVE {
                enextesymself(searchtet);
            } else if nextmove == DESTMOVE {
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

            // Retreat the three vertices of the base face.
            torg = self.org(*searchtet);
            tdest = self.dest(*searchtet);
            tapex = self.apex(*searchtet);
        } // while (true)

        loc
    }

    /// tetgen.cxx:7256 (1.6.1). TetGen always passes the member `flipstack`.
    ///
    /// flippush()    Push a face (possibly will be flipped) into flipstack.
    ///
    /// The face is marked. The flag is used to check the validity of the face on its popup.
    /// Some other flips may change it already.
    pub fn flippush(&mut self, flipface: &TriFace) {
        if !self.facemarked(*flipface) {
            let newflipface = self.flippool.alloc();
            self.flippool[newflipface].tt = *flipface;
            let tt = self.flippool[newflipface].tt;
            self.markface(tt);
            // Push this face into stack.
            self.flippool[newflipface].nextitem = self.flipstack;
            self.flipstack = newflipface;
        }
    }

    /// tetgen.cxx:11410 (1.6.1)
    ///
    /// locate_dt()    Find a tetrahedron containing a given point (in a Delaunay tetrahedralization).
    ///
    /// As `locate()`, but at each tet it tests the three exit faces starting from a randomly chosen one (C `rand()`)
    /// and takes the first through which `searchpt` is visible.
    pub fn locate_dt(&mut self, searchpt: Point, searchtet: &mut TriFace) -> LocateResult {
        //enum {ORGMOVE, DESTMOVE, APEXMOVE} nextmove;
        let mut ori: Real;
        let (mut oriorg, mut oridest, mut oriapex): (Real, Real, Real);
        let loc: LocateResult;
        let mut toppo: Point;
        let mut s: i32;

        if searchtet.tet == NULL {
            searchtet.tet = self.recenttet.tet;
        }

        if self.ishulltet(*searchtet) {
            // Get its adjacent tet (inside the hull).
            searchtet.tet = decode(self.t(searchtet.tet).nb[3]).tet;
        }

        // Let searchtet be the face such that 'searchpt' lies above to it.
        searchtet.ver = 0;
        while searchtet.ver < 4 {
            ori = self.orient3d(self.org(*searchtet), self.dest(*searchtet), self.apex(*searchtet), searchpt);
            if ori < 0.0 {
                break;
            }
            searchtet.ver += 1;
        }

        if searchtet.ver == 4 {
            terminatetetgen(2);
        }

        // Walk through tetrahedra to locate the point.
        loop {
            toppo = self.oppo(*searchtet);

            // Check if the vertex is we seek.
            if toppo == searchpt {
                // Adjust the origin of searchtet to be searchpt.
                esymself(searchtet);
                eprevself(searchtet);
                loc = ONVERTEX; // return ONVERTEX;
                break;
            }

            // We enter from one of serarchtet's faces, which face do we exit?
            // Randomly choose one of three faces (containig  toppo) of this tet.
            s = self.rand() % 3; // s in {0,1,2}
            for _ in 0..s {
                enextself(searchtet);
            }

            oriorg = self.orient3d(self.dest(*searchtet), self.apex(*searchtet), toppo, searchpt);
            if oriorg < 0.0 {
                //nextmove = ORGMOVE;
                enextesymself(searchtet);
            } else {
                oridest = self.orient3d(self.apex(*searchtet), self.org(*searchtet), toppo, searchpt);
                if oridest < 0.0 {
                    //nextmove = DESTMOVE;
                    eprevesymself(searchtet);
                } else {
                    oriapex = self.orient3d(self.org(*searchtet), self.dest(*searchtet), toppo, searchpt);
                    if oriapex < 0.0 {
                        //nextmove = APEXMOVE;
                        esymself(searchtet);
                    } else {
                        // oriorg >= 0, oridest >= 0, oriapex >= 0 ==> found the point.
                        // The point we seek must be on the boundary of or inside this
                        //   tetrahedron. Check for boundary cases first.
                        if oriorg == 0.0 {
                            // Go to the face opposite to origin.
                            enextesymself(searchtet);
                            if oridest == 0.0 {
                                eprevself(searchtet); // edge oppo->apex
                                if oriapex == 0.0 {
                                    // oppo is duplicated with p.
                                    loc = ONVERTEX; // return ONVERTEX;
                                    break;
                                }
                                loc = ONEDGE; // return ONEDGE;
                                break;
                            }
                            if oriapex == 0.0 {
                                enextself(searchtet); // edge dest->oppo
                                loc = ONEDGE; // return ONEDGE;
                                break;
                            }
                            loc = ONFACE; // return ONFACE;
                            break;
                        }
                        if oridest == 0.0 {
                            // Go to the face opposite to destination.
                            eprevesymself(searchtet);
                            if oriapex == 0.0 {
                                eprevself(searchtet); // edge oppo->org
                                loc = ONEDGE; // return ONEDGE;
                                break;
                            }
                            loc = ONFACE; // return ONFACE;
                            break;
                        }
                        if oriapex == 0.0 {
                            // Go to the face opposite to apex
                            esymself(searchtet);
                            loc = ONFACE; // return ONFACE;
                            break;
                        }
                        loc = INTETRAHEDRON;
                        break;
                    }
                }
            } // if (locateflag)

            // Move to the next tet adjacent to the selected face.
            *searchtet = decode(self.t(searchtet.tet).nb[searchtet.ver & 3]); // fsymself

            if self.ishulltet(*searchtet) {
                loc = OUTSIDE; // return OUTSIDE;
                break;
            }
        }

        loc
    }

    /// `((point *) point2tet(p))[6] != insertpt` in `insert_vertex_bw()`: whether the tet that `p` points to does not
    /// have `insertpt` as its third vertex. TetGen reads the pointer as stored, including its version bits: a version
    /// other than 0 (only `initialdelaunay()` stores one here) makes it read 8 bytes at a misaligned address, across
    /// the third and fourth vertex pointers, which is never `insertpt` (a valid point pointer).
    #[inline]
    fn bw_unvisited(&self, p: Point, insertpt: Point) -> bool {
        let tptr = self.point2tet(p);
        !((tptr & 15) == 0 && self.t(tptr >> 4).v[2] == insertpt)
    }

    /// tetgen.cxx:11728 (1.6.1)
    ///
    /// insert_vertex_bw()    Insert a vertex using the Bowyer-Watson algorithm.
    ///
    /// This function is only used for initial Delaunay triangulation construction. It improves the speed of
    /// incremental algorithm.
    pub fn insert_vertex_bw(&mut self, insertpt: Point, searchtet: &mut TriFace, ivf: &mut InsertVertexFlags) -> i32 {
        let mut cavetet: TriFace;
        let mut spintet: TriFace;
        let mut neightet = TriFace::default();
        let mut neineitet = TriFace::default();
        let mut oldtet = TriFace::default();
        let mut newtet: TriFace;
        let mut loc: LocateResult = OUTSIDE;
        let mut sign: Real;
        let mut ori: Real;
        let mut enqflag: bool;
        let (mut i, mut j, mut k): (i32, i32, i32);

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
            loc = self.locate_dt(insertpt, searchtet);
        }

        ivf.iloc = loc; // The return value.

        if self.b.weighted != 0 {
            if loc != OUTSIDE {
                // Check if this vertex is regular.
                // Not ported: -w (orient4d_s needs the point weights pts[i][3]).
                terminatetetgen(2);
            }
        }

        // Create the initial cavity C(p) which contains all tetrahedra that
        //   intersect p. It may include 1, 2, or n tetrahedra.

        if loc == OUTSIDE {
            self.infect(*searchtet);
            self.cave_oldtet_list.push(searchtet.tet);
        } else if loc == INTETRAHEDRON {
            self.infect(*searchtet);
            self.cave_oldtet_list.push(searchtet.tet);
        } else if loc == ONFACE {
            self.infect(*searchtet);
            self.cave_oldtet_list.push(searchtet.tet);
            neightet.tet = decode(self.t(searchtet.tet).nb[searchtet.ver & 3]).tet;
            self.infect(neightet);
            self.cave_oldtet_list.push(neightet.tet);
        } else if loc == ONEDGE {
            // Add all adjacent boundary tets into list.
            spintet = *searchtet;
            loop {
                self.infect(spintet);
                self.cave_oldtet_list.push(spintet.tet);
                self.fnextself(&mut spintet);
                if spintet.tet == searchtet.tet {
                    break;
                }
            } // while (1)
        } else if loc == ONVERTEX {
            // The point already exist. Do nothing and return.
            return 0;
        }

        // Create the cavity C(p).

        i = 0;
        while (i as usize) < self.cave_oldtet_list.len() {
            cavetet = TriFace { tet: self.cave_oldtet_list[i as usize], ver: 0 };
            while cavetet.ver < 4 {
                neightet.tet = decode(self.t(cavetet.tet).nb[cavetet.ver]).tet;
                if !self.infected(neightet) {
                    // neightet.tet is current outside the cavity.
                    enqflag = false;
                    if !self.marktested(neightet) {
                        if !self.ishulltet(neightet) {
                            let pts = self.t(neightet.tet).v;
                            sign = self.insphere_s(pts[0], pts[1], pts[2], pts[3], insertpt);
                            enqflag = sign < 0.0;
                        } else {
                            let pts = self.t(neightet.tet).v;
                            ori = self.orient3d(pts[0], pts[1], pts[2], insertpt);
                            if ori < 0.0 {
                                // A visible hull face.
                                enqflag = true;
                            } else if ori == 0.0 {
                                // A coplanar hull face. We need to test if this hull face is
                                //   Delaunay or not. We test if the adjacent tet (not faked)
                                //   of this hull face is Delaunay or not.
                                neineitet.tet = decode(self.t(neightet.tet).nb[3]).tet;
                                let pts = self.t(neineitet.tet).v;
                                sign = self.insphere_s(pts[0], pts[1], pts[2], pts[3], insertpt);
                                enqflag = sign < 0.0;
                            }
                        }
                        self.marktest(neightet);
                    }
                    if enqflag {
                        self.infect(neightet);
                        self.cave_oldtet_list.push(neightet.tet);
                    } else {
                        // A boundary face.
                        self.tl[CAVEBDRYLIST].push(cavetet);
                    }
                } // if (!infected(neightet))
                cavetet.ver += 1;
            }
            i += 1;
        } // i

        // Create new tetrahedra to fill the cavity.
        let f_out = self.tl[CAVEBDRYLIST].len() as i32;
        let v_out = (f_out + 4) / 2;

        let mut v: [Point; 3] = [NULL; 3];
        let mut local_vcount: i32 = 0; // local index of vertex
        let mut sidx = [0i32; 3];

        const ROW_V08_TBL: [usize; 12] = [8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 6, 7];
        const ROW_V11_TBL: [usize; 12] = [8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 6, 7];
        const COL_V01_TBL: [usize; 12] = [1, 1, 1, 1, 5, 5, 5, 5, 9, 9, 9, 9];
        const COL_V02_TBL: [usize; 12] = [2, 2, 2, 2, 6, 6, 6, 6, 10, 10, 10, 10];
        const COL_V08_TBL: [usize; 12] = [8, 8, 8, 8, 0, 0, 0, 0, 4, 4, 4, 4];
        const COL_V11_TBL: [usize; 12] = [11, 11, 11, 11, 3, 3, 3, 3, 7, 7, 7, 7];

        let mut shiftbits: i32 = 0;
        // (The member `_bw_faces` is taken out of the mesh while it is in use.)
        let mut tmp_bw_faces: Vec<TriFace> = Vec::new();

        if v_out < 64 {
            shiftbits = 6;
            tmp_bw_faces = std::mem::take(&mut self.bw_faces);
        } else if v_out < 1024 {
            // Dynamically allocate an array to store the adjacencies.
            let mut arysize: i32 = 1;
            let mut tmp = v_out;
            shiftbits = 1;
            loop {
                tmp >>= 1;
                if tmp == 0 {
                    break;
                }
                shiftbits += 1;
            }
            arysize <<= shiftbits;
            // TetGen allocates a new (cleared) array each time; here one buffer is kept, all NULL between calls (the
            // entries written are cleared after use).
            tmp_bw_faces = std::mem::take(&mut self.bw_faces_big);
            if tmp_bw_faces.len() < (arysize * arysize) as usize {
                tmp_bw_faces.resize((arysize * arysize) as usize, TriFace::default());
            }
        }

        if v_out < 1024 {
            for i in 0..f_out as usize {
                oldtet = self.tl[CAVEBDRYLIST][i];

                // Get the tet outside the cavity.
                neightet = decode(self.t(oldtet.tet).nb[oldtet.ver]);
                self.unmarktest(neightet);

                if self.ishulltet(oldtet) {
                    // neightet.tet may be also a hull tet (=> oldtet is a hull edge).
                    neightet.ver = EPIVOT[neightet.ver];
                    if self.apex(neightet) == DUMMYPOINT {
                        self.hullsize += 1; // Create a new hull tet.
                    }
                }

                // Create a new tet in the cavity.
                v[0] = self.dest(neightet);
                v[1] = self.org(neightet);
                v[2] = self.apex(neightet);
                newtet = self.maketetrahedron2(v[1], v[0], insertpt, v[2]);
                //bond(newtet, neightet);
                self.tm(newtet.tet).nb[2] = encode2(neightet.tet, neightet.ver);
                self.tm(neightet.tet).nb[neightet.ver & 3] = encode2(newtet.tet, COL_V02_TBL[neightet.ver]);

                // Fill the adjacency matrix, and count v_out.
                for j in 0..3 {
                    if self.bw_unvisited(v[j], insertpt) {
                        // Found a unique vertex of the cavity.
                        self.setpointgeomtag(v[j], local_vcount);
                        local_vcount += 1;
                        self.setpoint2tet(v[j], encode2(newtet.tet, 0));
                    }
                    sidx[j] = self.pointgeomtag(v[j]);
                } // j

                neightet.tet = newtet.tet;
                // Avoid using lookup tables.
                neightet.ver = 11;
                tmp_bw_faces[((sidx[1] << shiftbits) | sidx[0]) as usize] = neightet;
                neightet.ver = 1;
                tmp_bw_faces[((sidx[2] << shiftbits) | sidx[1]) as usize] = neightet;
                neightet.ver = 8;
                tmp_bw_faces[((sidx[0] << shiftbits) | sidx[2]) as usize] = neightet;

                self.tl[CAVEBDRYLIST][i] = newtet;
            } // i // f_out

            // Set a handle for speeding point location.
            // Randomly pick a new tet.
            i = self.rand() % f_out;
            self.recenttet = self.tl[CAVEBDRYLIST][i as usize];
            self.setpoint2tet(insertpt, encode2(self.recenttet.tet, 0));

            for i in 0..f_out as usize {
                neightet = self.tl[CAVEBDRYLIST][i];
                if self.t(neightet.tet).nb[3] == NULL {
                    neightet.ver = 11;
                    j = self.pointgeomtag(self.org(neightet));
                    k = self.pointgeomtag(self.dest(neightet));
                    neineitet = tmp_bw_faces[((k << shiftbits) | j) as usize];
                    // bondtbl[i][j] = (j & 3) + (((i & 12) + (j & 12)) % 12);
                    self.tm(neightet.tet).nb[3] = encode2(neineitet.tet, ROW_V11_TBL[neineitet.ver]);
                    self.tm(neineitet.tet).nb[neineitet.ver & 3] = encode2(neightet.tet, COL_V11_TBL[neineitet.ver]);
                }
                if self.t(neightet.tet).nb[1] == NULL {
                    neightet.ver = 1;
                    j = self.pointgeomtag(self.org(neightet));
                    k = self.pointgeomtag(self.dest(neightet));
                    neineitet = tmp_bw_faces[((k << shiftbits) | j) as usize];
                    self.tm(neightet.tet).nb[1] = encode2(neineitet.tet, neineitet.ver); // row_v01_tbl
                    self.tm(neineitet.tet).nb[neineitet.ver & 3] = encode2(neightet.tet, COL_V01_TBL[neineitet.ver]);
                }
                if self.t(neightet.tet).nb[0] == NULL {
                    neightet.ver = 8;
                    j = self.pointgeomtag(self.org(neightet));
                    k = self.pointgeomtag(self.dest(neightet));
                    neineitet = tmp_bw_faces[((k << shiftbits) | j) as usize];
                    // bondtbl[i][j] = (j & 3) + (((i & 12) + (j & 12)) % 12);
                    self.tm(neightet.tet).nb[0] = encode2(neineitet.tet, ROW_V08_TBL[neineitet.ver]);
                    self.tm(neineitet.tet).nb[neineitet.ver & 3] = encode2(neightet.tet, COL_V08_TBL[neineitet.ver]);
                }
            } // i

            if v_out < 64 {
                self.bw_faces = tmp_bw_faces;
            } else {
                for i in 0..f_out as usize {
                    // The new tet is [v[1], v[0], insertpt, v[2]] (see above): clear the three entries written.
                    let r = self.t(self.tl[CAVEBDRYLIST][i].tet).v;
                    let s = [self.pointgeomtag(r[1]), self.pointgeomtag(r[0]), self.pointgeomtag(r[3])];
                    for (a, b) in [(1, 0), (2, 1), (0, 2)] {
                        tmp_bw_faces[((s[a] << shiftbits) | s[b]) as usize] = TriFace::default();
                    }
                }
                debug_assert!(tmp_bw_faces.iter().all(|t| t.tet == NULL && t.ver == 0));
                self.bw_faces_big = tmp_bw_faces;
            }
        }
        // v_out < 1024
        else {
            // Fill a very large cavity with original neighboring searching method.
            for i in 0..f_out as usize {
                oldtet = self.tl[CAVEBDRYLIST][i];

                // Get the tet outside the cavity.
                neightet = decode(self.t(oldtet.tet).nb[oldtet.ver]);
                self.unmarktest(neightet);

                if self.ishulltet(oldtet) {
                    // neightet.tet may be also a hull tet (=> oldtet is a hull edge).
                    neightet.ver = EPIVOT[neightet.ver];
                    if self.apex(neightet) == DUMMYPOINT {
                        self.hullsize += 1; // Create a new hull tet.
                    }
                }

                // Create a new tet in the cavity.
                v[0] = self.dest(neightet);
                v[1] = self.org(neightet);
                v[2] = self.apex(neightet);
                newtet = self.maketetrahedron2(v[1], v[0], insertpt, v[2]);
                //newtet.ver = 2; // esymself(newtet);
                //assert(oppo(newtet) == insertpt);

                //bond(newtet, neightet);
                self.tm(newtet.tet).nb[2] = encode2(neightet.tet, neightet.ver);
                self.tm(neightet.tet).nb[neightet.ver & 3] = encode2(newtet.tet, COL_V02_TBL[neightet.ver]);

                // Fill the adjacency matrix, and count v_out.
                for j in 0..3 {
                    if self.bw_unvisited(v[j], insertpt) {
                        // Found a unique vertex of the cavity.
                        //setpointgeomtag(V[j], local_vcount);
                        local_vcount += 1;
                        self.setpoint2tet(v[j], encode2(newtet.tet, 0));
                    }
                    //sidx[j] = pointgeomtag(V[j]);
                } // j
            } // i, f_out

            // Set a handle for speeding point location.
            //recenttet = newtet;
            //setpoint2tet(insertpt, (tetrahedron) (newtet.tet));
            i = self.rand() % f_out;
            let mut rt = self.tl[CAVEBDRYLIST][i as usize];
            // This is still an oldtet.
            self.fsymself(&mut rt);
            self.fsymself(&mut rt);
            self.recenttet = rt;
            self.setpoint2tet(insertpt, encode2(self.recenttet.tet, 0));

            for i in 0..f_out as usize {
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
                        neineitet = self.fsym(spintet);
                        esymself(&mut neineitet);
                        self.bond(neightet, neineitet);
                    }
                    enextself(&mut newtet);
                    enextself(&mut oldtet);
                } // j
            } // i
        } // fill cavity
        let _ = local_vcount;

        // C(p) is re-meshed successfully.

        // Delete the old tets in C(p).
        for i in 0..self.cave_oldtet_list.len() {
            oldtet.tet = self.cave_oldtet_list[i];
            if self.ishulltet(oldtet) {
                self.hullsize -= 1;
            }
            self.tetrahedrondealloc(oldtet.tet);
        }

        self.cave_oldtet_list.clear();
        self.tl[CAVEBDRYLIST].clear();

        1
    }

    /// tetgen.cxx:12099 (1.6.1)
    ///
    /// initialdelaunay()    Create an initial Delaunay tetrahedralization.
    ///
    /// The tetrahedralization contains only one tetrahedron abcd, and four hull tetrahedra. The
    /// points pa, pb, pc, and pd must be linearly independent.
    pub fn initialdelaunay(&mut self, pa: Point, pb: Point, pc: Point, pd: Point) {
        let (firsttet, tetopa, tetopb, tetopc, tetopd): (TriFace, TriFace, TriFace, TriFace, TriFace);
        let (mut worktet, mut worktet1): (TriFace, TriFace);

        if self.b.verbose > 2 {
            eprintln!("      Create init tet ({}, {}, {}, {})", self.pointmark(pa), self.pointmark(pb), self.pointmark(pc), self.pointmark(pd));
        }

        // Create the first tetrahedron.
        firsttet = self.maketetrahedron2(pa, pb, pc, pd);
        //setvertices(firsttet, pa, pb, pc, pd);

        // Create four hull tetrahedra.
        tetopa = self.maketetrahedron2(pb, pc, pd, DUMMYPOINT);
        tetopb = self.maketetrahedron2(pc, pa, pd, DUMMYPOINT);
        tetopc = self.maketetrahedron2(pa, pb, pd, DUMMYPOINT);
        tetopd = self.maketetrahedron2(pb, pa, pc, DUMMYPOINT);

        self.hullsize += 4;

        // Connect hull tetrahedra to firsttet (at four faces of firsttet).
        self.bond(firsttet, tetopd);
        worktet = esym(firsttet);
        self.bond(worktet, tetopc); // ab
        worktet = enextesym(firsttet);
        self.bond(worktet, tetopa); // bc
        worktet = eprevesym(firsttet);
        self.bond(worktet, tetopb); // ca

        // Connect hull tetrahedra together (at six edges of firsttet).
        worktet = esym(tetopc);
        worktet1 = esym(tetopd);
        self.bond(worktet, worktet1); // ab
        worktet = esym(tetopa);
        worktet1 = eprevesym(tetopd);
        self.bond(worktet, worktet1); // bc
        worktet = esym(tetopb);
        worktet1 = enextesym(tetopd);
        self.bond(worktet, worktet1); // ca
        worktet = eprevesym(tetopc);
        worktet1 = enextesym(tetopb);
        self.bond(worktet, worktet1); // da
        worktet = eprevesym(tetopa);
        worktet1 = enextesym(tetopc);
        self.bond(worktet, worktet1); // db
        worktet = eprevesym(tetopb);
        worktet1 = enextesym(tetopa);
        self.bond(worktet, worktet1); // dc

        // Set the vertex type.
        if self.pointtype(pa) == UNUSEDVERTEX {
            self.setpointtype(pa, VOLVERTEX);
        }
        if self.pointtype(pb) == UNUSEDVERTEX {
            self.setpointtype(pb, VOLVERTEX);
        }
        if self.pointtype(pc) == UNUSEDVERTEX {
            self.setpointtype(pc, VOLVERTEX);
        }
        if self.pointtype(pd) == UNUSEDVERTEX {
            self.setpointtype(pd, VOLVERTEX);
        }

        self.setpoint2tet(pa, encode(firsttet));
        self.setpoint2tet(pb, encode(firsttet));
        self.setpoint2tet(pc, encode(firsttet));
        self.setpoint2tet(pd, encode(firsttet));

        self.setpoint2tet(DUMMYPOINT, encode(tetopa));

        // Remember the first tetrahedron.
        self.recenttet = firsttet;
    }

    /// tetgen.cxx:12188 (1.6.1; the `clock_t&` timing argument is dropped).
    ///
    /// incrementaldelaunay()    Create a Delaunay tetrahedralization by the incremental
    /// approach.
    pub fn incrementaldelaunay(&mut self) {
        let mut searchtet = TriFace::default();
        let mut permutarray: Vec<Point>;
        let mut swapvertex: Point;
        let mut v1 = [0.0 as Real; 3];
        let mut v2 = [0.0 as Real; 3];
        let mut n = [0.0 as Real; 3];
        let (bboxsize, bboxsize2): (Real, Real); // , bboxsize3
        let mut ori: Real;
        let mut randindex: i32;
        let mut ngroup: i32 = 0;
        let mut i: i32;

        if self.b.quiet == 0 {
            eprintln!("Delaunizing vertices...");
        }
        let numberofpoints = self.inp.numberofpoints;

        // Form a random permuation (uniformly at random) of the set of vertices.
        permutarray = vec![NULL; numberofpoints as usize];
        self.points.traversalinit();

        if self.b.no_sort != 0 {
            if self.b.verbose != 0 {
                eprintln!("  Using the input order.");
            }
            for i in 0..numberofpoints as usize {
                permutarray[i] = self.points.traverse_slot().unwrap_or(NULL);
            }
        } else {
            if self.b.verbose != 0 {
                eprintln!("  Permuting vertices.");
            }
            self.srand(numberofpoints as u32);
            i = 0;
            while i < numberofpoints {
                randindex = self.rand() % (i + 1); // randomnation(i + 1);
                permutarray[i as usize] = permutarray[randindex as usize];
                permutarray[randindex as usize] = self.points.traverse_slot().unwrap_or(NULL);
                i += 1;
            }
            if self.b.brio_hilbert != 0 {
                // -b option
                if self.b.verbose != 0 {
                    eprintln!("  Sorting vertices.");
                }
                self.hilbert_init(self.inp.mesh_dim);
                let (brio_threshold, brio_ratio) = (self.b.brio_threshold, self.b.brio_ratio);
                self.brio_multiscale_sort(&mut permutarray, numberofpoints, brio_threshold, brio_ratio, &mut ngroup);
            }
        }

        // tv = clock(); // Remember the time for sorting points.

        // Calculate the diagonal size of its bounding box.
        bboxsize = norm2(self.xmax - self.xmin, self.ymax - self.ymin, self.zmax - self.zmin).sqrt();
        bboxsize2 = bboxsize * bboxsize;
        //bboxsize3 = bboxsize2 * bboxsize;

        // Make sure the second vertex is not identical with the first one.
        i = 1;
        while (distance(&self.pt(permutarray[0]), &self.pt(permutarray[i as usize])) / bboxsize) < self.b.epsilon {
            i += 1;
            if i == numberofpoints - 1 {
                eprintln!("Exception:  All vertices are (nearly) identical (Tol = {}).", self.b.epsilon);
                terminatetetgen(10);
            }
        }
        if i > 1 {
            // Swap to move the non-identical vertex from index i to index 1.
            swapvertex = permutarray[i as usize];
            permutarray[i as usize] = permutarray[1];
            permutarray[1] = swapvertex;
        }

        // Make sure the third vertex is not collinear with the first two.
        i = 2;
        for j in 0..3 {
            v1[j] = self.pt(permutarray[1])[j] - self.pt(permutarray[0])[j];
            v2[j] = self.pt(permutarray[i as usize])[j] - self.pt(permutarray[0])[j];
        }
        cross(&v1, &v2, &mut n);
        while (norm2(n[0], n[1], n[2]).sqrt() / bboxsize2) < self.b.epsilon {
            i += 1;
            if i == numberofpoints - 1 {
                eprintln!("Exception:  All vertices are (nearly) collinear (Tol = {}).", self.b.epsilon);
                terminatetetgen(10);
            }
            for j in 0..3 {
                v2[j] = self.pt(permutarray[i as usize])[j] - self.pt(permutarray[0])[j];
            }
            cross(&v1, &v2, &mut n);
        }
        if i > 2 {
            // Swap to move the non-identical vertex from index i to index 1.
            swapvertex = permutarray[i as usize];
            permutarray[i as usize] = permutarray[2];
            permutarray[2] = swapvertex;
        }

        // Make sure the fourth vertex is not coplanar with the first three.
        i = 3;
        ori = self.orient3d(permutarray[0], permutarray[1], permutarray[2], permutarray[i as usize]);
        while ori == 0.0 {
            i += 1;
            if i == numberofpoints {
                eprintln!("Exception:  All vertices are coplanar (Tol = {}).", self.b.epsilon);
                terminatetetgen(10);
            }
            ori = self.orient3d(permutarray[0], permutarray[1], permutarray[2], permutarray[i as usize]);
        }
        if i > 3 {
            // Swap to move the non-identical vertex from index i to index 1.
            swapvertex = permutarray[i as usize];
            permutarray[i as usize] = permutarray[3];
            permutarray[3] = swapvertex;
        }

        // Orient the first four vertices in permutarray so that they follow the
        //   right-hand rule.
        if ori > 0.0 {
            // Swap the first two vertices.
            swapvertex = permutarray[0];
            permutarray[0] = permutarray[1];
            permutarray[1] = swapvertex;
        }

        // Create the initial Delaunay tetrahedralization.
        self.initialdelaunay(permutarray[0], permutarray[1], permutarray[2], permutarray[3]);

        if self.b.verbose != 0 {
            eprintln!("  Incrementally inserting vertices.");
        }
        let mut ivf = InsertVertexFlags::default();

        ivf.bowywat = 1; // Use Bowyer-Watson algorithm
        ivf.lawson = 0;

        i = 4;
        while i < numberofpoints {
            let pi = permutarray[i as usize];
            if self.pointtype(pi) == UNUSEDVERTEX {
                self.setpointtype(pi, VOLVERTEX);
            }
            if self.b.brio_hilbert != 0 || self.b.no_sort != 0 {
                // -b or -b/1
                // Start the last updated tet.
                searchtet.tet = self.recenttet.tet;
            } else {
                // -b0
                // Randomly choose the starting tet for point location.
                searchtet.tet = NULL;
            }
            ivf.iloc = OUTSIDE;
            // Insert the vertex.
            if self.insert_vertex_bw(pi, &mut searchtet, &mut ivf) == 0 {
                if ivf.iloc == ONVERTEX {
                    // The point already exists. Mark it and do nothing on it.
                    swapvertex = self.org(searchtet);
                    if self.b.object != ObjectType::Stl {
                        if self.b.quiet == 0 {
                            eprintln!("Warning:  Point #{} is coincident with #{}. Ignored!", self.pointmark(pi), self.pointmark(swapvertex));
                        }
                    }
                    self.setpoint2ppt(pi, swapvertex);
                    self.setpointtype(pi, DUPLICATEDVERTEX);
                    self.dupverts += 1;
                } else if ivf.iloc == NEARVERTEX {
                    // This should not happen by insert_point_bw().
                    terminatetetgen(2); // report a bug.
                } else if ivf.iloc == NONREGULAR {
                    // The point is non-regular. Skipped.
                    if self.b.verbose != 0 {
                        eprintln!("  Point #{} is non-regular, skipped.", self.pointmark(pi));
                    }
                    self.setpointtype(pi, NREGULARVERTEX);
                    self.nonregularcount += 1;
                }
            }
            i += 1;
        }

        let _ = ngroup;
    }
}

#[cfg(test)]
mod tests {
    use super::CRand;

    #[test]
    fn c_rand() {
        let mut g = CRand::srand(1, false);
        assert_eq!([g.rand(), g.rand(), g.rand()], [1804289383, 846930886, 1681692777]);
        let mut m = CRand::srand(1, true);
        assert_eq!(m.rand(), 41);
    }
}
