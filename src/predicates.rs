//! Robust geometric predicates: Jonathan Richard Shewchuk's `predicates.cxx` (public domain), as
//! modified for TetGen by Hang Si (static filters, `orient4d`). Only the routines TetGen uses
//! are ported: `exactinit`, `orient3d`, `insphere`, `orient4d` and their adaptive/exact helpers.
//!
//! The static filter bounds depend on the bounding box of the input, so they are kept per mesh in
//! [`Predicates`] instead of in global variables (meshes may be built on several threads).
//!
//! The macros of `predicates.cxx` (`Two_Sum`, `Two_Product`, `Split`, ...) are `#[inline(always)]`
//! functions performing exactly the same IEEE double operations in the same order (Rust never
//! contracts `a * b - c` into an FMA). `INEXACT` is defined as nothing in TetGen, so plain `f64`.

#![allow(clippy::excessive_precision)]
#![allow(clippy::too_many_arguments)]
#![allow(clippy::needless_range_loop)]
#![allow(clippy::just_underscores_and_digits)]

use crate::mesh::Real;

/// The state that `exactinit()` sets (the `static` variables of `predicates.cxx` that depend on
/// the input). The machine constants are computed once in `exactinit()` as well.
#[derive(Clone, Debug, Default)]
pub struct Predicates {
    pub splitter: Real,
    pub epsilon: Real,
    pub resulterrbound: Real,
    pub o3derrbound_a: Real,
    pub o3derrbound_b: Real,
    pub o3derrbound_c: Real,
    pub isperrbound_a: Real,
    pub isperrbound_b: Real,
    pub isperrbound_c: Real,
    pub use_inexact_arith: i32,
    pub use_static_filter: i32,
    pub o3dstaticfilter: Real,
    pub ispstaticfilter: Real,
}

// ---------------------------------------------------------------------------------------------
// The arithmetic macros (predicates.cxx:175-373). Out-parameters are returned; for multi-component
// results (`Two_Two_Diff`, `Two_One_Product`) the components are returned as `[x0, x1, x2, x3]`.
// ---------------------------------------------------------------------------------------------

/// `Fast_Two_Sum(a, b, x, y)` -> `(x, y)`.
#[inline(always)]
fn fast_two_sum(a: Real, b: Real) -> (Real, Real) {
    let x = a + b;
    let bvirt = x - a;
    let y = b - bvirt;
    (x, y)
}

/// `Two_Sum_Tail(a, b, x, y)` -> `y`.
#[inline(always)]
fn two_sum_tail(a: Real, b: Real, x: Real) -> Real {
    let bvirt = x - a;
    let avirt = x - bvirt;
    let bround = b - bvirt;
    let around = a - avirt;
    around + bround
}

/// `Two_Sum(a, b, x, y)` -> `(x, y)`.
#[inline(always)]
fn two_sum(a: Real, b: Real) -> (Real, Real) {
    let x = a + b;
    (x, two_sum_tail(a, b, x))
}

/// `Two_Diff_Tail(a, b, x, y)` -> `y`.
#[inline(always)]
fn two_diff_tail(a: Real, b: Real, x: Real) -> Real {
    let bvirt = a - x;
    let avirt = x + bvirt;
    let bround = bvirt - b;
    let around = a - avirt;
    around + bround
}

/// `Two_Diff(a, b, x, y)` -> `(x, y)`.
#[inline(always)]
fn two_diff(a: Real, b: Real) -> (Real, Real) {
    let x = a - b;
    (x, two_diff_tail(a, b, x))
}

/// `Split(a, ahi, alo)` -> `(ahi, alo)`.
#[inline(always)]
fn split(splitter: Real, a: Real) -> (Real, Real) {
    let c = splitter * a;
    let abig = c - a;
    let ahi = c - abig;
    let alo = a - ahi;
    (ahi, alo)
}

/// `Two_Product_Tail(a, b, x, y)` -> `y`.
#[inline(always)]
fn two_product_tail(splitter: Real, a: Real, b: Real, x: Real) -> Real {
    let (ahi, alo) = split(splitter, a);
    let (bhi, blo) = split(splitter, b);
    let err1 = x - (ahi * bhi);
    let err2 = err1 - (alo * bhi);
    let err3 = err2 - (ahi * blo);
    (alo * blo) - err3
}

/// `Two_Product(a, b, x, y)` -> `(x, y)`.
#[inline(always)]
fn two_product(splitter: Real, a: Real, b: Real) -> (Real, Real) {
    let x = a * b;
    (x, two_product_tail(splitter, a, b, x))
}

/// `Two_Product_Presplit(a, b, bhi, blo, x, y)` -> `(x, y)`.
#[inline(always)]
fn two_product_presplit(splitter: Real, a: Real, b: Real, bhi: Real, blo: Real) -> (Real, Real) {
    let x = a * b;
    let (ahi, alo) = split(splitter, a);
    let err1 = x - (ahi * bhi);
    let err2 = err1 - (alo * bhi);
    let err3 = err2 - (ahi * blo);
    let y = (alo * blo) - err3;
    (x, y)
}

/// `Two_One_Diff(a1, a0, b, x2, x1, x0)` -> `(x2, x1, x0)`.
#[inline(always)]
fn two_one_diff(a1: Real, a0: Real, b: Real) -> (Real, Real, Real) {
    let (_i, x0) = two_diff(a0, b);
    let (x2, x1) = two_sum(a1, _i);
    (x2, x1, x0)
}

/// `Two_Two_Diff(a1, a0, b1, b0, x3, x2, x1, x0)` -> `[x0, x1, x2, x3]`.
#[inline(always)]
fn two_two_diff(a1: Real, a0: Real, b1: Real, b0: Real) -> [Real; 4] {
    let (_j, _0, x0) = two_one_diff(a1, a0, b0);
    let (x3, x2, x1) = two_one_diff(_j, _0, b1);
    [x0, x1, x2, x3]
}
/// Two `Two_Product`s followed by `Two_Two_Diff`: the exact 2x2 determinant `a*b - c*d` as a
/// four-component expansion (the `ab[]`, `bc[]`, ... blocks of the adaptive/exact routines).
#[inline(always)]
fn two_product_diff(splitter: Real, a: Real, b: Real, c: Real, d: Real) -> [Real; 4] {
    let (ab1, ab0) = two_product(splitter, a, b);
    let (cd1, cd0) = two_product(splitter, c, d);
    two_two_diff(ab1, ab0, cd1, cd0)
}

/// `Two_One_Product(a1, a0, b, x3, x2, x1, x0)` -> `[x0, x1, x2, x3]`.
#[inline(always)]
fn two_one_product(splitter: Real, a1: Real, a0: Real, b: Real) -> [Real; 4] {
    let (bhi, blo) = split(splitter, b);
    let (_i, x0) = two_product_presplit(splitter, a0, b, bhi, blo);
    let (_j, _0) = two_product_presplit(splitter, a1, b, bhi, blo);
    let (_k, x1) = two_sum(_i, _0);
    let (x3, x2) = fast_two_sum(_j, _k);
    [x0, x1, x2, x3]
}

/// Reads `e[i]`; the C code reads one element past the expansion (`e[++eindex]`) without using the
/// value, which can be past the end of the array.
#[inline(always)]
fn at(e: &[Real], i: usize) -> Real {
    if i < e.len() { e[i] } else { 0.0 }
}

/// The scratch buffers of `Predicates::exact_lift`, shared by its five calls in `insphereexact`.
struct ExactLift {
    temp192: [Real; 192],
    det384x: [Real; 384],
    det384y: [Real; 384],
    det384z: [Real; 384],
    detxy: [Real; 768],
}

/// The scratch buffers of `Predicates::adapt_lift`, shared by its four calls in `insphereadapt`.
struct AdaptLift {
    temp48: [Real; 48],
    xdet: [Real; 96],
    ydet: [Real; 96],
    zdet: [Real; 96],
    xydet: [Real; 192],
}

/// predicates.cxx:957. `h = e + f`, zero components eliminated. `h` cannot be `e` or `f`.
fn fast_expansion_sum_zeroelim(elen: usize, e: &[Real], flen: usize, f: &[Real], h: &mut [Real]) -> usize {
    let mut q: Real;
    let mut qnew: Real;
    let mut hh: Real;
    let mut eindex: usize;
    let mut findex: usize;
    let mut hindex: usize;
    let mut enow: Real;
    let mut fnow: Real;

    enow = e[0];
    fnow = f[0];
    eindex = 0;
    findex = 0;
    if (fnow > enow) == (fnow > -enow) {
        q = enow;
        eindex += 1;
        enow = at(e, eindex);
    } else {
        q = fnow;
        findex += 1;
        fnow = at(f, findex);
    }
    hindex = 0;
    if (eindex < elen) && (findex < flen) {
        if (fnow > enow) == (fnow > -enow) {
            (qnew, hh) = fast_two_sum(enow, q);
            eindex += 1;
            enow = at(e, eindex);
        } else {
            (qnew, hh) = fast_two_sum(fnow, q);
            findex += 1;
            fnow = at(f, findex);
        }
        q = qnew;
        if hh != 0.0 {
            h[hindex] = hh;
            hindex += 1;
        }
        while (eindex < elen) && (findex < flen) {
            if (fnow > enow) == (fnow > -enow) {
                (qnew, hh) = two_sum(q, enow);
                eindex += 1;
                enow = at(e, eindex);
            } else {
                (qnew, hh) = two_sum(q, fnow);
                findex += 1;
                fnow = at(f, findex);
            }
            q = qnew;
            if hh != 0.0 {
                h[hindex] = hh;
                hindex += 1;
            }
        }
    }
    while eindex < elen {
        (qnew, hh) = two_sum(q, enow);
        eindex += 1;
        enow = at(e, eindex);
        q = qnew;
        if hh != 0.0 {
            h[hindex] = hh;
            hindex += 1;
        }
    }
    while findex < flen {
        (qnew, hh) = two_sum(q, fnow);
        findex += 1;
        fnow = at(f, findex);
        q = qnew;
        if hh != 0.0 {
            h[hindex] = hh;
            hindex += 1;
        }
    }
    if (q != 0.0) || (hindex == 0) {
        h[hindex] = q;
        hindex += 1;
    }
    hindex
}

/// predicates.cxx:1310. One-word estimate of an expansion's value.
fn estimate(elen: usize, e: &[Real]) -> Real {
    let mut q = e[0];
    for eindex in 1..elen {
        q += e[eindex];
    }
    q
}

impl Predicates {
    /// predicates.cxx:543
    pub fn exactinit(&mut self, verbose: i32, noexact: i32, nofilter: i32, maxx: Real, maxy: Real, maxz: Real) {
        let mut maxx = maxx;
        let mut maxy = maxy;
        let mut maxz = maxz;
        let mut half: Real;
        let mut check: Real;
        let mut lastcheck: Real;
        let mut every_other: i32;

        // Not ported: the FPU control word (x87 only; Rust uses SSE2 doubles) and test_double().

        if verbose != 0 {
            eprintln!("  Initializing robust predicates.");
        }

        every_other = 1;
        half = 0.5;
        let mut epsilon: Real = 1.0;
        let mut splitter: Real = 1.0;
        check = 1.0;
        // Repeatedly divide `epsilon' by two until it is too small to add to one without causing
        //   roundoff. (Also check if the sum is equal to the previous sum, for machines that round
        //   up instead of using exact rounding.)
        loop {
            lastcheck = check;
            epsilon *= half;
            if every_other != 0 {
                splitter *= 2.0;
            }
            every_other = (every_other == 0) as i32;
            check = 1.0 + epsilon;
            if !((check != 1.0) && (check != lastcheck)) {
                break;
            }
        }
        splitter += 1.0;
        self.epsilon = epsilon;
        self.splitter = splitter;

        // Error bounds for orientation and insphere tests (the 2D ones are not needed).
        self.resulterrbound = (3.0 + 8.0 * epsilon) * epsilon;
        self.o3derrbound_a = (7.0 + 56.0 * epsilon) * epsilon;
        self.o3derrbound_b = (3.0 + 28.0 * epsilon) * epsilon;
        self.o3derrbound_c = (26.0 + 288.0 * epsilon) * epsilon * epsilon;
        self.isperrbound_a = (16.0 + 224.0 * epsilon) * epsilon;
        self.isperrbound_b = (5.0 + 72.0 * epsilon) * epsilon;
        self.isperrbound_c = (71.0 + 1408.0 * epsilon) * epsilon * epsilon;

        // Set TetGen options.  Added by H. Si, 2012-08-23.
        self.use_inexact_arith = noexact;
        self.use_static_filter = (nofilter == 0) as i32;

        // Calculate the two static filters for orient3d() and insphere() tests.
        // Sort maxx < maxy < maxz. Re-use 'half' for swapping.
        if maxx > maxz {
            half = maxx;
            maxx = maxz;
            maxz = half;
        }
        if maxy > maxz {
            half = maxy;
            maxy = maxz;
            maxz = half;
        } else if maxy < maxx {
            half = maxy;
            maxy = maxx;
            maxx = half;
        }

        self.o3dstaticfilter = 5.1107127829973299e-15 * maxx * maxy * maxz;
        self.ispstaticfilter = 1.2466136531027298e-13 * maxx * maxy * maxz * (maxz * maxz);
    }

    /// predicates.cxx:1215. `h = e * b`, zero components eliminated. `e` and `h` cannot be the same.
    fn scale_expansion_zeroelim(&self, elen: usize, e: &[Real], b: Real, h: &mut [Real]) -> usize {
        let sp = self.splitter;
        let mut q: Real;
        let mut sum: Real;
        let mut hh: Real;
        let mut product1: Real;
        let mut product0: Real;
        let mut hindex: usize;
        let mut enow: Real;

        let (bhi, blo) = split(sp, b);
        (q, hh) = two_product_presplit(sp, e[0], b, bhi, blo);
        hindex = 0;
        if hh != 0.0 {
            h[hindex] = hh;
            hindex += 1;
        }
        for eindex in 1..elen {
            enow = e[eindex];
            (product1, product0) = two_product_presplit(sp, enow, b, bhi, blo);
            (sum, hh) = two_sum(q, product0);
            if hh != 0.0 {
                h[hindex] = hh;
                hindex += 1;
            }
            (q, hh) = fast_two_sum(product1, sum);
            if hh != 0.0 {
                h[hindex] = hh;
                hindex += 1;
            }
        }
        if (q != 0.0) || (hindex == 0) {
            h[hindex] = q;
            hindex += 1;
        }
        hindex
    }

    /// The `temp8a/temp8b/temp16` block of `insphereexact` / `orient4dexact`:
    /// `h = x*xs + y*ys + z*zs` (same operations in the same order). Returns the length of `h`.
    fn exact_triple(&self, x: &[Real; 4], xs: Real, y: &[Real; 4], ys: Real, z: &[Real; 4], zs: Real, h: &mut [Real; 24]) -> usize {
        let mut temp8a = [0.0; 8];
        let mut temp8b = [0.0; 8];
        let mut temp16 = [0.0; 16];
        let mut temp8alen = self.scale_expansion_zeroelim(4, x, xs, &mut temp8a);
        let temp8blen = self.scale_expansion_zeroelim(4, y, ys, &mut temp8b);
        let temp16len = fast_expansion_sum_zeroelim(temp8alen, &temp8a, temp8blen, &temp8b, &mut temp16);
        temp8alen = self.scale_expansion_zeroelim(4, z, zs, &mut temp8a);
        fast_expansion_sum_zeroelim(temp8alen, &temp8a, temp16len, &temp16, h)
    }

    /// The `temp48a/temp48b` block of `insphereexact` / `orient4dexact`: `h = (a + b) - (c + d)`.
    fn exact_quad(alen: usize, a: &[Real; 24], blen: usize, b: &[Real; 24], clen: usize, c: &[Real; 24], dlen: usize, d: &[Real; 24], h: &mut [Real; 96]) -> usize {
        let mut temp48a = [0.0; 48];
        let mut temp48b = [0.0; 48];
        let temp48alen = fast_expansion_sum_zeroelim(alen, a, blen, b, &mut temp48a);
        let temp48blen = fast_expansion_sum_zeroelim(clen, c, dlen, d, &mut temp48b);
        for i in 0..temp48blen {
            temp48b[i] = -temp48b[i];
        }
        fast_expansion_sum_zeroelim(temp48alen, &temp48a, temp48blen, &temp48b, h)
    }

    /// The `temp8a/temp8b/temp8c/temp16/temp24` block of `insphereadapt` / `orient4dadapt`:
    /// `h = z*zs + (x*xs + y*ys)`. Returns the length of `h`.
    fn adapt_triple(&self, x: &[Real; 4], xs: Real, y: &[Real; 4], ys: Real, z: &[Real; 4], zs: Real, h: &mut [Real; 24]) -> usize {
        let mut temp8a = [0.0; 8];
        let mut temp8b = [0.0; 8];
        let mut temp8c = [0.0; 8];
        let mut temp16 = [0.0; 16];
        let temp8alen = self.scale_expansion_zeroelim(4, x, xs, &mut temp8a);
        let temp8blen = self.scale_expansion_zeroelim(4, y, ys, &mut temp8b);
        let temp8clen = self.scale_expansion_zeroelim(4, z, zs, &mut temp8c);
        let temp16len = fast_expansion_sum_zeroelim(temp8alen, &temp8a, temp8blen, &temp8b, &mut temp16);
        fast_expansion_sum_zeroelim(temp8clen, &temp8c, temp16len, &temp16, h)
    }

    /// predicates.cxx:1360. Exact 2D orientation test of `pa[0..2]`, `pb[0..2]`, `pc[0..2]` (the most significant
    /// component of the exact determinant).
    pub fn orient2dexact(&self, pa: &[Real; 3], pb: &[Real; 3], pc: &[Real; 3]) -> Real {
        let sp = self.splitter;
        let mut v = [0.0; 8];
        let mut w = [0.0; 12];

        let aterms = two_product_diff(sp, pa[0], pb[1], pa[0], pc[1]);
        let bterms = two_product_diff(sp, pb[0], pc[1], pb[0], pa[1]);
        let cterms = two_product_diff(sp, pc[0], pa[1], pc[0], pb[1]);

        let vlength = fast_expansion_sum_zeroelim(4, &aterms, 4, &bterms, &mut v);
        let wlength = fast_expansion_sum_zeroelim(vlength, &v, 4, &cterms, &mut w);

        w[wlength - 1]
    }

    /// predicates.cxx:1606. Exact 3D orientation test (the most significant component of the exact determinant).
    pub fn orient3dexact(&self, pa: &[Real; 3], pb: &[Real; 3], pc: &[Real; 3], pd: &[Real; 3]) -> Real {
        let sp = self.splitter;
        let mut temp8 = [0.0; 8];
        let mut abc = [0.0; 12];
        let mut bcd = [0.0; 12];
        let mut cda = [0.0; 12];
        let mut dab = [0.0; 12];
        let mut adet = [0.0; 24];
        let mut bdet = [0.0; 24];
        let mut cdet = [0.0; 24];
        let mut ddet = [0.0; 24];
        let mut abdet = [0.0; 48];
        let mut cddet = [0.0; 48];
        let mut deter = [0.0; 96];

        let ab = two_product_diff(sp, pa[0], pb[1], pb[0], pa[1]);
        let bc = two_product_diff(sp, pb[0], pc[1], pc[0], pb[1]);
        let cd = two_product_diff(sp, pc[0], pd[1], pd[0], pc[1]);
        let da = two_product_diff(sp, pd[0], pa[1], pa[0], pd[1]);
        let mut ac = two_product_diff(sp, pa[0], pc[1], pc[0], pa[1]);
        let mut bd = two_product_diff(sp, pb[0], pd[1], pd[0], pb[1]);

        let mut templen = fast_expansion_sum_zeroelim(4, &cd, 4, &da, &mut temp8);
        let cdalen = fast_expansion_sum_zeroelim(templen, &temp8, 4, &ac, &mut cda);
        templen = fast_expansion_sum_zeroelim(4, &da, 4, &ab, &mut temp8);
        let dablen = fast_expansion_sum_zeroelim(templen, &temp8, 4, &bd, &mut dab);
        for i in 0..4 {
            bd[i] = -bd[i];
            ac[i] = -ac[i];
        }
        templen = fast_expansion_sum_zeroelim(4, &ab, 4, &bc, &mut temp8);
        let abclen = fast_expansion_sum_zeroelim(templen, &temp8, 4, &ac, &mut abc);
        templen = fast_expansion_sum_zeroelim(4, &bc, 4, &cd, &mut temp8);
        let bcdlen = fast_expansion_sum_zeroelim(templen, &temp8, 4, &bd, &mut bcd);

        let alen = self.scale_expansion_zeroelim(bcdlen, &bcd, pa[2], &mut adet);
        let blen = self.scale_expansion_zeroelim(cdalen, &cda, -pb[2], &mut bdet);
        let clen = self.scale_expansion_zeroelim(dablen, &dab, pc[2], &mut cdet);
        let dlen = self.scale_expansion_zeroelim(abclen, &abc, -pd[2], &mut ddet);

        let ablen = fast_expansion_sum_zeroelim(alen, &adet, blen, &bdet, &mut abdet);
        let cdlen = fast_expansion_sum_zeroelim(clen, &cdet, dlen, &ddet, &mut cddet);
        let deterlen = fast_expansion_sum_zeroelim(ablen, &abdet, cdlen, &cddet, &mut deter);

        deter[deterlen - 1]
    }

    /// The `abcd[]`, ..., `eabc[]` blocks of `insphereexact` / `orient4dexact`: the five cofactors of the exact
    /// determinant, `bcde`, `cdea`, `deab`, `eabc` and `abcd` (in this order in `h`). Returns their lengths.
    fn exact_cofactors(&self, pa: &[Real; 3], pb: &[Real; 3], pc: &[Real; 3], pd: &[Real; 3], pe: &[Real; 3], h: &mut [[Real; 96]; 5]) -> [usize; 5] {
        let sp = self.splitter;
        let mut abc = [0.0; 24];
        let mut bcd = [0.0; 24];
        let mut cde = [0.0; 24];
        let mut dea = [0.0; 24];
        let mut eab = [0.0; 24];
        let mut abd = [0.0; 24];
        let mut bce = [0.0; 24];
        let mut cda = [0.0; 24];
        let mut deb = [0.0; 24];
        let mut eac = [0.0; 24];

        let ab = two_product_diff(sp, pa[0], pb[1], pb[0], pa[1]);
        let bc = two_product_diff(sp, pb[0], pc[1], pc[0], pb[1]);
        let cd = two_product_diff(sp, pc[0], pd[1], pd[0], pc[1]);
        let de = two_product_diff(sp, pd[0], pe[1], pe[0], pd[1]);
        let ea = two_product_diff(sp, pe[0], pa[1], pa[0], pe[1]);
        let ac = two_product_diff(sp, pa[0], pc[1], pc[0], pa[1]);
        let bd = two_product_diff(sp, pb[0], pd[1], pd[0], pb[1]);
        let ce = two_product_diff(sp, pc[0], pe[1], pe[0], pc[1]);
        let da = two_product_diff(sp, pd[0], pa[1], pa[0], pd[1]);
        let eb = two_product_diff(sp, pe[0], pb[1], pb[0], pe[1]);

        let abclen = self.exact_triple(&bc, pa[2], &ac, -pb[2], &ab, pc[2], &mut abc);
        let bcdlen = self.exact_triple(&cd, pb[2], &bd, -pc[2], &bc, pd[2], &mut bcd);
        let cdelen = self.exact_triple(&de, pc[2], &ce, -pd[2], &cd, pe[2], &mut cde);
        let dealen = self.exact_triple(&ea, pd[2], &da, -pe[2], &de, pa[2], &mut dea);
        let eablen = self.exact_triple(&ab, pe[2], &eb, -pa[2], &ea, pb[2], &mut eab);
        let abdlen = self.exact_triple(&bd, pa[2], &da, pb[2], &ab, pd[2], &mut abd);
        let bcelen = self.exact_triple(&ce, pb[2], &eb, pc[2], &bc, pe[2], &mut bce);
        let cdalen = self.exact_triple(&da, pc[2], &ac, pd[2], &cd, pa[2], &mut cda);
        let deblen = self.exact_triple(&eb, pd[2], &bd, pe[2], &de, pb[2], &mut deb);
        let eaclen = self.exact_triple(&ac, pe[2], &ce, pa[2], &ea, pc[2], &mut eac);

        let [bcde, cdea, deab, eabc, abcd] = h;
        [Self::exact_quad(cdelen, &cde, bcelen, &bce, deblen, &deb, bcdlen, &bcd, bcde), Self::exact_quad(dealen, &dea, cdalen, &cda, eaclen, &eac, cdelen, &cde, cdea), Self::exact_quad(eablen, &eab, deblen, &deb, abdlen, &abd, dealen, &dea, deab), Self::exact_quad(abclen, &abc, eaclen, &eac, bcelen, &bce, eablen, &eab, eabc), Self::exact_quad(bcdlen, &bcd, abdlen, &abd, cdalen, &cda, abclen, &abc, abcd)]
    }

    /// The `temp192/det384x/det384y/det384z/detxy` block of `insphereexact`: `h = e * (x^2 + y^2 + z^2)` for the point
    /// `p = (x, y, z)`, in the scratch buffers `t`. Returns the length of `h`.
    fn exact_lift(&self, elen: usize, e: &[Real; 96], p: &[Real; 3], t: &mut ExactLift, h: &mut [Real; 1152]) -> usize {
        let mut xlen = self.scale_expansion_zeroelim(elen, e, p[0], &mut t.temp192);
        xlen = self.scale_expansion_zeroelim(xlen, &t.temp192, p[0], &mut t.det384x);
        let mut ylen = self.scale_expansion_zeroelim(elen, e, p[1], &mut t.temp192);
        ylen = self.scale_expansion_zeroelim(ylen, &t.temp192, p[1], &mut t.det384y);
        let mut zlen = self.scale_expansion_zeroelim(elen, e, p[2], &mut t.temp192);
        zlen = self.scale_expansion_zeroelim(zlen, &t.temp192, p[2], &mut t.det384z);
        let xylen = fast_expansion_sum_zeroelim(xlen, &t.det384x, ylen, &t.det384y, &mut t.detxy);
        fast_expansion_sum_zeroelim(xylen, &t.detxy, zlen, &t.det384z, h)
    }

    /// predicates.cxx:3233. Exact 3D insphere test (the most significant component of the exact determinant).
    #[inline(never)]
    fn insphereexact(&self, pa: &[Real; 3], pb: &[Real; 3], pc: &[Real; 3], pd: &[Real; 3], pe: &[Real; 3]) -> Real {
        let mut cof = [[0.0 as Real; 96]; 5];
        let mut t = ExactLift { temp192: [0.0; 192], det384x: [0.0; 384], det384y: [0.0; 384], det384z: [0.0; 384], detxy: [0.0; 768] };
        let mut adet = [0.0 as Real; 1152];
        let mut bdet = [0.0 as Real; 1152];
        let mut cdet = [0.0 as Real; 1152];
        let mut ddet = [0.0 as Real; 1152];
        let mut edet = [0.0 as Real; 1152];
        let mut abdet = [0.0 as Real; 2304];
        let mut cddet = [0.0 as Real; 2304];
        let mut cdedet = [0.0 as Real; 3456];
        let mut deter = [0.0 as Real; 5760];

        let [bcdelen, cdealen, deablen, eabclen, abcdlen] = self.exact_cofactors(pa, pb, pc, pd, pe, &mut cof);
        let alen = self.exact_lift(bcdelen, &cof[0], pa, &mut t, &mut adet);
        let blen = self.exact_lift(cdealen, &cof[1], pb, &mut t, &mut bdet);
        let clen = self.exact_lift(deablen, &cof[2], pc, &mut t, &mut cdet);
        let dlen = self.exact_lift(eabclen, &cof[3], pd, &mut t, &mut ddet);
        let elen = self.exact_lift(abcdlen, &cof[4], pe, &mut t, &mut edet);

        let ablen = fast_expansion_sum_zeroelim(alen, &adet, blen, &bdet, &mut abdet);
        let cdlen = fast_expansion_sum_zeroelim(clen, &cdet, dlen, &ddet, &mut cddet);
        let cdelen = fast_expansion_sum_zeroelim(cdlen, &cddet, elen, &edet, &mut cdedet);
        let deterlen = fast_expansion_sum_zeroelim(ablen, &abdet, cdelen, &cdedet, &mut deter);

        deter[deterlen - 1]
    }

    /// predicates.cxx:4185
    pub fn orient4dexact(&self, pa: &[Real; 3], pb: &[Real; 3], pc: &[Real; 3], pd: &[Real; 3], pe: &[Real; 3], aheight: Real, bheight: Real, cheight: Real, dheight: Real, eheight: Real) -> Real {
        let mut cof = [[0.0 as Real; 96]; 5];
        let mut adet = [0.0 as Real; 192];
        let mut bdet = [0.0 as Real; 192];
        let mut cdet = [0.0 as Real; 192];
        let mut ddet = [0.0 as Real; 192];
        let mut edet = [0.0 as Real; 192];
        let mut abdet = [0.0 as Real; 384];
        let mut cddet = [0.0 as Real; 384];
        let mut cdedet = [0.0 as Real; 576];
        let mut deter = [0.0 as Real; 960];

        let [bcdelen, cdealen, deablen, eabclen, abcdlen] = self.exact_cofactors(pa, pb, pc, pd, pe, &mut cof);
        let alen = self.scale_expansion_zeroelim(bcdelen, &cof[0], aheight, &mut adet);
        let blen = self.scale_expansion_zeroelim(cdealen, &cof[1], bheight, &mut bdet);
        let clen = self.scale_expansion_zeroelim(deablen, &cof[2], cheight, &mut cdet);
        let dlen = self.scale_expansion_zeroelim(eabclen, &cof[3], dheight, &mut ddet);
        let elen = self.scale_expansion_zeroelim(abcdlen, &cof[4], eheight, &mut edet);

        let ablen = fast_expansion_sum_zeroelim(alen, &adet, blen, &bdet, &mut abdet);
        let cdlen = fast_expansion_sum_zeroelim(clen, &cdet, dlen, &ddet, &mut cddet);
        let cdelen = fast_expansion_sum_zeroelim(cdlen, &cddet, elen, &edet, &mut cdedet);
        let deterlen = fast_expansion_sum_zeroelim(ablen, &abdet, cdelen, &cdedet, &mut deter);

        deter[deterlen - 1]
    }

    /// predicates.cxx:4400
    fn orient4dadapt(&self, pa: &[Real; 3], pb: &[Real; 3], pc: &[Real; 3], pd: &[Real; 3], pe: &[Real; 3], aheight: Real, bheight: Real, cheight: Real, dheight: Real, eheight: Real, permanent: Real) -> Real {
        let sp = self.splitter;
        let mut det: Real;
        let mut errbound: Real;

        let mut temp24 = [0.0; 24];
        let mut adet = [0.0; 48];
        let mut bdet = [0.0; 48];
        let mut cdet = [0.0; 48];
        let mut ddet = [0.0; 48];
        let mut abdet = [0.0; 96];
        let mut cddet = [0.0; 96];
        let mut fin1 = [0.0 as Real; 192];

        let aex = pa[0] - pe[0];
        let bex = pb[0] - pe[0];
        let cex = pc[0] - pe[0];
        let dex = pd[0] - pe[0];
        let aey = pa[1] - pe[1];
        let bey = pb[1] - pe[1];
        let cey = pc[1] - pe[1];
        let dey = pd[1] - pe[1];
        let aez = pa[2] - pe[2];
        let bez = pb[2] - pe[2];
        let cez = pc[2] - pe[2];
        let dez = pd[2] - pe[2];
        let aeheight = aheight - eheight;
        let beheight = bheight - eheight;
        let ceheight = cheight - eheight;
        let deheight = dheight - eheight;

        let ab = two_product_diff(sp, aex, bey, bex, aey);
        let ab3 = ab[3];
        let bc = two_product_diff(sp, bex, cey, cex, bey);
        let bc3 = bc[3];
        let cd = two_product_diff(sp, cex, dey, dex, cey);
        let cd3 = cd[3];
        let da = two_product_diff(sp, dex, aey, aex, dey);
        let da3 = da[3];
        let ac = two_product_diff(sp, aex, cey, cex, aey);
        let ac3 = ac[3];
        let bd = two_product_diff(sp, bex, dey, dex, bey);
        let bd3 = bd[3];

        let mut temp24len = self.adapt_triple(&cd, bez, &bd, -cez, &bc, dez, &mut temp24);
        let alen = self.scale_expansion_zeroelim(temp24len, &temp24, -aeheight, &mut adet);

        temp24len = self.adapt_triple(&da, cez, &ac, dez, &cd, aez, &mut temp24);
        let blen = self.scale_expansion_zeroelim(temp24len, &temp24, beheight, &mut bdet);

        temp24len = self.adapt_triple(&ab, dez, &bd, aez, &da, bez, &mut temp24);
        let clen = self.scale_expansion_zeroelim(temp24len, &temp24, -ceheight, &mut cdet);

        temp24len = self.adapt_triple(&bc, aez, &ac, -bez, &ab, cez, &mut temp24);
        let dlen = self.scale_expansion_zeroelim(temp24len, &temp24, deheight, &mut ddet);

        let ablen = fast_expansion_sum_zeroelim(alen, &adet, blen, &bdet, &mut abdet);
        let cdlen = fast_expansion_sum_zeroelim(clen, &cdet, dlen, &ddet, &mut cddet);
        let finlength = fast_expansion_sum_zeroelim(ablen, &abdet, cdlen, &cddet, &mut fin1);

        det = estimate(finlength, &fin1);
        errbound = self.isperrbound_b * permanent;
        if (det >= errbound) || (-det >= errbound) {
            return det;
        }

        let aextail = two_diff_tail(pa[0], pe[0], aex);
        let aeytail = two_diff_tail(pa[1], pe[1], aey);
        let aeztail = two_diff_tail(pa[2], pe[2], aez);
        let aeheighttail = two_diff_tail(aheight, eheight, aeheight);
        let bextail = two_diff_tail(pb[0], pe[0], bex);
        let beytail = two_diff_tail(pb[1], pe[1], bey);
        let beztail = two_diff_tail(pb[2], pe[2], bez);
        let beheighttail = two_diff_tail(bheight, eheight, beheight);
        let cextail = two_diff_tail(pc[0], pe[0], cex);
        let ceytail = two_diff_tail(pc[1], pe[1], cey);
        let ceztail = two_diff_tail(pc[2], pe[2], cez);
        let ceheighttail = two_diff_tail(cheight, eheight, ceheight);
        let dextail = two_diff_tail(pd[0], pe[0], dex);
        let deytail = two_diff_tail(pd[1], pe[1], dey);
        let deztail = two_diff_tail(pd[2], pe[2], dez);
        let deheighttail = two_diff_tail(dheight, eheight, deheight);
        if (aextail == 0.0) && (aeytail == 0.0) && (aeztail == 0.0) && (bextail == 0.0) && (beytail == 0.0) && (beztail == 0.0) && (cextail == 0.0) && (ceytail == 0.0) && (ceztail == 0.0) && (dextail == 0.0) && (deytail == 0.0) && (deztail == 0.0) && (aeheighttail == 0.0) && (beheighttail == 0.0) && (ceheighttail == 0.0) && (deheighttail == 0.0) {
            return det;
        }

        errbound = self.isperrbound_c * permanent + self.resulterrbound * det.abs();
        let abeps = (aex * beytail + bey * aextail) - (aey * bextail + bex * aeytail);
        let bceps = (bex * ceytail + cey * bextail) - (bey * cextail + cex * beytail);
        let cdeps = (cex * deytail + dey * cextail) - (cey * dextail + dex * ceytail);
        let daeps = (dex * aeytail + aey * dextail) - (dey * aextail + aex * deytail);
        let aceps = (aex * ceytail + cey * aextail) - (aey * cextail + cex * aeytail);
        let bdeps = (bex * deytail + dey * bextail) - (bey * dextail + dex * beytail);
        det += ((beheight * ((cez * daeps + dez * aceps + aez * cdeps) + (ceztail * da3 + deztail * ac3 + aeztail * cd3)) + deheight * ((aez * bceps - bez * aceps + cez * abeps) + (aeztail * bc3 - beztail * ac3 + ceztail * ab3))) - (aeheight * ((bez * cdeps - cez * bdeps + dez * bceps) + (beztail * cd3 - ceztail * bd3 + deztail * bc3)) + ceheight * ((dez * abeps + aez * bdeps + bez * daeps) + (deztail * ab3 + aeztail * bd3 + beztail * da3))))
            + ((beheighttail * (cez * da3 + dez * ac3 + aez * cd3) + deheighttail * (aez * bc3 - bez * ac3 + cez * ab3)) - (aeheighttail * (bez * cd3 - cez * bd3 + dez * bc3) + ceheighttail * (dez * ab3 + aez * bd3 + bez * da3)));
        if (det >= errbound) || (-det >= errbound) {
            return det;
        }

        self.orient4dexact(pa, pb, pc, pd, pe, aheight, bheight, cheight, dheight, eheight)
    }

    /// predicates.cxx:4596
    pub fn orient4d(&self, pa: &[Real; 3], pb: &[Real; 3], pc: &[Real; 3], pd: &[Real; 3], pe: &[Real; 3], aheight: Real, bheight: Real, cheight: Real, dheight: Real, eheight: Real) -> Real {
        let aex = pa[0] - pe[0];
        let bex = pb[0] - pe[0];
        let cex = pc[0] - pe[0];
        let dex = pd[0] - pe[0];
        let aey = pa[1] - pe[1];
        let bey = pb[1] - pe[1];
        let cey = pc[1] - pe[1];
        let dey = pd[1] - pe[1];
        let aez = pa[2] - pe[2];
        let bez = pb[2] - pe[2];
        let cez = pc[2] - pe[2];
        let dez = pd[2] - pe[2];
        let aeheight = aheight - eheight;
        let beheight = bheight - eheight;
        let ceheight = cheight - eheight;
        let deheight = dheight - eheight;

        let aexbey = aex * bey;
        let bexaey = bex * aey;
        let ab = aexbey - bexaey;
        let bexcey = bex * cey;
        let cexbey = cex * bey;
        let bc = bexcey - cexbey;
        let cexdey = cex * dey;
        let dexcey = dex * cey;
        let cd = cexdey - dexcey;
        let dexaey = dex * aey;
        let aexdey = aex * dey;
        let da = dexaey - aexdey;

        let aexcey = aex * cey;
        let cexaey = cex * aey;
        let ac = aexcey - cexaey;
        let bexdey = bex * dey;
        let dexbey = dex * bey;
        let bd = bexdey - dexbey;

        let abc = aez * bc - bez * ac + cez * ab;
        let bcd = bez * cd - cez * bd + dez * bc;
        let cda = cez * da + dez * ac + aez * cd;
        let dab = dez * ab + aez * bd + bez * da;

        let det = (deheight * abc - ceheight * dab) + (beheight * cda - aeheight * bcd);

        let aezplus = aez.abs();
        let bezplus = bez.abs();
        let cezplus = cez.abs();
        let dezplus = dez.abs();
        let aexbeyplus = aexbey.abs();
        let bexaeyplus = bexaey.abs();
        let bexceyplus = bexcey.abs();
        let cexbeyplus = cexbey.abs();
        let cexdeyplus = cexdey.abs();
        let dexceyplus = dexcey.abs();
        let dexaeyplus = dexaey.abs();
        let aexdeyplus = aexdey.abs();
        let aexceyplus = aexcey.abs();
        let cexaeyplus = cexaey.abs();
        let bexdeyplus = bexdey.abs();
        let dexbeyplus = dexbey.abs();
        let permanent = ((cexdeyplus + dexceyplus) * bezplus + (dexbeyplus + bexdeyplus) * cezplus + (bexceyplus + cexbeyplus) * dezplus) * aeheight.abs()
            + ((dexaeyplus + aexdeyplus) * cezplus + (aexceyplus + cexaeyplus) * dezplus + (cexdeyplus + dexceyplus) * aezplus) * beheight.abs()
            + ((aexbeyplus + bexaeyplus) * dezplus + (bexdeyplus + dexbeyplus) * aezplus + (dexaeyplus + aexdeyplus) * bezplus) * ceheight.abs()
            + ((bexceyplus + cexbeyplus) * aezplus + (cexaeyplus + aexceyplus) * bezplus + (aexbeyplus + bexaeyplus) * cezplus) * deheight.abs();
        let errbound = self.isperrbound_a * permanent;
        if (det > errbound) || (-det > errbound) {
            return det;
        }

        self.orient4dadapt(pa, pb, pc, pd, pe, aheight, bheight, cheight, dheight, eheight, permanent)
    }
}

/// The `at_b[]/at_c[]` block of `orient3dadapt` (and likewise `bt_c[]/bt_a[]`, `ct_a[]/ct_b[]`): for a point whose
/// differences to `pd` have the tails `xt` and `yt`, and the differences `(ux, uy)` and `(vx, vy)` of the next and the
/// previous point to `pd`, the expansions `xt*uy - yt*ux` and `yt*vx - xt*vy`, each with its length.
#[inline(always)]
fn orient3d_tail_terms(splitter: Real, xt: Real, yt: Real, ux: Real, uy: Real, vx: Real, vy: Real) -> ([Real; 4], usize, [Real; 4], usize) {
    let mut u = [0.0; 4];
    let mut v = [0.0; 4];
    if xt == 0.0 {
        if yt == 0.0 {
            (u, 1, v, 1)
        } else {
            (u[1], u[0]) = two_product(splitter, -yt, ux);
            (v[1], v[0]) = two_product(splitter, yt, vx);
            (u, 2, v, 2)
        }
    } else if yt == 0.0 {
        (u[1], u[0]) = two_product(splitter, xt, uy);
        (v[1], v[0]) = two_product(splitter, -xt, vy);
        (u, 2, v, 2)
    } else {
        (two_product_diff(splitter, xt, uy, yt, ux), 4, two_product_diff(splitter, yt, vx, xt, vy), 4)
    }
}

impl Predicates {
    /// predicates.cxx:1774. The adaptive stages of `orient3d`.
    #[cold]
    #[inline(never)]
    fn orient3dadapt(&self, pa: &[Real; 3], pb: &[Real; 3], pc: &[Real; 3], pd: &[Real; 3], permanent: Real) -> Real {
        let sp = self.splitter;
        let mut adet = [0.0; 8];
        let mut bdet = [0.0; 8];
        let mut cdet = [0.0; 8];
        let mut abdet = [0.0; 16];
        let mut fin1 = [0.0 as Real; 192];

        let adx = pa[0] - pd[0];
        let bdx = pb[0] - pd[0];
        let cdx = pc[0] - pd[0];
        let ady = pa[1] - pd[1];
        let bdy = pb[1] - pd[1];
        let cdy = pc[1] - pd[1];
        let adz = pa[2] - pd[2];
        let bdz = pb[2] - pd[2];
        let cdz = pc[2] - pd[2];

        let bc = two_product_diff(sp, bdx, cdy, cdx, bdy);
        let alen = self.scale_expansion_zeroelim(4, &bc, adz, &mut adet);
        let ca = two_product_diff(sp, cdx, ady, adx, cdy);
        let blen = self.scale_expansion_zeroelim(4, &ca, bdz, &mut bdet);
        let ab = two_product_diff(sp, adx, bdy, bdx, ady);
        let clen = self.scale_expansion_zeroelim(4, &ab, cdz, &mut cdet);
        let ablen = fast_expansion_sum_zeroelim(alen, &adet, blen, &bdet, &mut abdet);
        let mut finlength = fast_expansion_sum_zeroelim(ablen, &abdet, clen, &cdet, &mut fin1);

        let mut det = estimate(finlength, &fin1);
        let mut errbound = self.o3derrbound_b * permanent;
        if (det >= errbound) || (-det >= errbound) {
            return det;
        }

        let adxtail = two_diff_tail(pa[0], pd[0], adx);
        let bdxtail = two_diff_tail(pb[0], pd[0], bdx);
        let cdxtail = two_diff_tail(pc[0], pd[0], cdx);
        let adytail = two_diff_tail(pa[1], pd[1], ady);
        let bdytail = two_diff_tail(pb[1], pd[1], bdy);
        let cdytail = two_diff_tail(pc[1], pd[1], cdy);
        let adztail = two_diff_tail(pa[2], pd[2], adz);
        let bdztail = two_diff_tail(pb[2], pd[2], bdz);
        let cdztail = two_diff_tail(pc[2], pd[2], cdz);
        if (adxtail == 0.0) && (bdxtail == 0.0) && (cdxtail == 0.0) && (adytail == 0.0) && (bdytail == 0.0) && (cdytail == 0.0) && (adztail == 0.0) && (bdztail == 0.0) && (cdztail == 0.0) {
            return det;
        }

        errbound = self.o3derrbound_c * permanent + self.resulterrbound * det.abs();
        det += (adz * ((bdx * cdytail + cdy * bdxtail) - (bdy * cdxtail + cdx * bdytail)) + adztail * (bdx * cdy - bdy * cdx)) + (bdz * ((cdx * adytail + ady * cdxtail) - (cdy * adxtail + adx * cdytail)) + bdztail * (cdx * ady - cdy * adx)) + (cdz * ((adx * bdytail + bdy * adxtail) - (ady * bdxtail + bdx * adytail)) + cdztail * (adx * bdy - ady * bdx));
        if (det >= errbound) || (-det >= errbound) {
            return det;
        }

        let mut fin2 = [0.0 as Real; 192];
        let mut bct = [0.0; 8];
        let mut cat = [0.0; 8];
        let mut abt = [0.0; 8];
        let mut v = [0.0; 12];
        let mut w = [0.0; 16];

        // `finnow` holds the sum so far; each term is added into `finother`, and the two are swapped.
        let (mut finnow, mut finother) = (&mut fin1, &mut fin2);
        macro_rules! add {
            ($len:expr, $e:expr) => {{
                finlength = fast_expansion_sum_zeroelim(finlength, &finnow[..], $len, &$e[..], &mut finother[..]);
                std::mem::swap(&mut finnow, &mut finother);
            }};
        }

        let (at_b, at_blen, at_c, at_clen) = orient3d_tail_terms(sp, adxtail, adytail, bdx, bdy, cdx, cdy);
        let (bt_c, bt_clen, bt_a, bt_alen) = orient3d_tail_terms(sp, bdxtail, bdytail, cdx, cdy, adx, ady);
        let (ct_a, ct_alen, ct_b, ct_blen) = orient3d_tail_terms(sp, cdxtail, cdytail, adx, ady, bdx, bdy);

        let bctlen = fast_expansion_sum_zeroelim(bt_clen, &bt_c, ct_blen, &ct_b, &mut bct);
        let mut wlength = self.scale_expansion_zeroelim(bctlen, &bct, adz, &mut w);
        add!(wlength, w);

        let catlen = fast_expansion_sum_zeroelim(ct_alen, &ct_a, at_clen, &at_c, &mut cat);
        wlength = self.scale_expansion_zeroelim(catlen, &cat, bdz, &mut w);
        add!(wlength, w);

        let abtlen = fast_expansion_sum_zeroelim(at_blen, &at_b, bt_alen, &bt_a, &mut abt);
        wlength = self.scale_expansion_zeroelim(abtlen, &abt, cdz, &mut w);
        add!(wlength, w);

        if adztail != 0.0 {
            let vlength = self.scale_expansion_zeroelim(4, &bc, adztail, &mut v);
            add!(vlength, v);
        }
        if bdztail != 0.0 {
            let vlength = self.scale_expansion_zeroelim(4, &ca, bdztail, &mut v);
            add!(vlength, v);
        }
        if cdztail != 0.0 {
            let vlength = self.scale_expansion_zeroelim(4, &ab, cdztail, &mut v);
            add!(vlength, v);
        }

        // `xt * yt * z`, and `xt * yt * zt` if `zt` is not zero.
        macro_rules! tail_product {
            ($xt:expr, $yt:expr, $z:expr, $zt:expr) => {{
                let (p1, p0) = two_product(sp, $xt, $yt);
                let u = two_one_product(sp, p1, p0, $z);
                add!(4, u);
                if $zt != 0.0 {
                    let u = two_one_product(sp, p1, p0, $zt);
                    add!(4, u);
                }
            }};
        }
        if adxtail != 0.0 {
            if bdytail != 0.0 {
                tail_product!(adxtail, bdytail, cdz, cdztail);
            }
            if cdytail != 0.0 {
                tail_product!(-adxtail, cdytail, bdz, bdztail);
            }
        }
        if bdxtail != 0.0 {
            if cdytail != 0.0 {
                tail_product!(bdxtail, cdytail, adz, adztail);
            }
            if adytail != 0.0 {
                tail_product!(-bdxtail, adytail, cdz, cdztail);
            }
        }
        if cdxtail != 0.0 {
            if adytail != 0.0 {
                tail_product!(cdxtail, adytail, bdz, bdztail);
            }
            if bdytail != 0.0 {
                tail_product!(-cdxtail, bdytail, adz, adztail);
            }
        }

        if adztail != 0.0 {
            wlength = self.scale_expansion_zeroelim(bctlen, &bct, adztail, &mut w);
            add!(wlength, w);
        }
        if bdztail != 0.0 {
            wlength = self.scale_expansion_zeroelim(catlen, &cat, bdztail, &mut w);
            add!(wlength, w);
        }
        if cdztail != 0.0 {
            wlength = self.scale_expansion_zeroelim(abtlen, &abt, cdztail, &mut w);
            add!(wlength, w);
        }

        finnow[finlength - 1]
    }

    /// predicates.cxx:2190. Adaptive exact 3D orientation test, with TetGen's static filter: positive if `pd` lies below
    /// the plane through `pa`, `pb` and `pc` (which appear counterclockwise from above), negative if above, zero if
    /// coplanar.
    #[inline]
    pub fn orient3d(&self, pa: &[Real; 3], pb: &[Real; 3], pc: &[Real; 3], pd: &[Real; 3]) -> Real {
        let (adx, ady, adz) = (pa[0] - pd[0], pa[1] - pd[1], pa[2] - pd[2]);
        let (bdx, bdy, bdz) = (pb[0] - pd[0], pb[1] - pd[1], pb[2] - pd[2]);
        let (cdx, cdy, cdz) = (pc[0] - pd[0], pc[1] - pd[1], pc[2] - pd[2]);
        let (bdxcdy, cdxbdy) = (bdx * cdy, cdx * bdy);
        let (cdxady, adxcdy) = (cdx * ady, adx * cdy);
        let (adxbdy, bdxady) = (adx * bdy, bdx * ady);
        let det = adz * (bdxcdy - cdxbdy) + bdz * (cdxady - adxcdy) + cdz * (adxbdy - bdxady);
        if self.use_inexact_arith != 0 {
            return det;
        }
        if self.use_static_filter != 0 && (det > self.o3dstaticfilter || det < -self.o3dstaticfilter) {
            return det;
        }
        let permanent = (bdxcdy.abs() + cdxbdy.abs()) * adz.abs() + (cdxady.abs() + adxcdy.abs()) * bdz.abs() + (adxbdy.abs() + bdxady.abs()) * cdz.abs();
        let errbound = self.o3derrbound_a * permanent;
        if (det > errbound) || (-det > errbound) {
            return det;
        }
        self.orient3dadapt(pa, pb, pc, pd, permanent)
    }

    /// predicates.cxx:3815. The adaptive stages of `insphere`.
    #[cold]
    #[inline(never)]
    fn insphereadapt(&self, pa: &[Real; 3], pb: &[Real; 3], pc: &[Real; 3], pd: &[Real; 3], pe: &[Real; 3], permanent: Real) -> Real {
        let sp = self.splitter;
        let mut temp24 = [0.0; 24];
        let mut t = AdaptLift { temp48: [0.0; 48], xdet: [0.0; 96], ydet: [0.0; 96], zdet: [0.0; 96], xydet: [0.0; 192] };
        let mut adet = [0.0 as Real; 288];
        let mut bdet = [0.0 as Real; 288];
        let mut cdet = [0.0 as Real; 288];
        let mut ddet = [0.0 as Real; 288];
        let mut abdet = [0.0 as Real; 576];
        let mut cddet = [0.0 as Real; 576];
        let mut fin1 = [0.0 as Real; 1152];

        let aex = pa[0] - pe[0];
        let bex = pb[0] - pe[0];
        let cex = pc[0] - pe[0];
        let dex = pd[0] - pe[0];
        let aey = pa[1] - pe[1];
        let bey = pb[1] - pe[1];
        let cey = pc[1] - pe[1];
        let dey = pd[1] - pe[1];
        let aez = pa[2] - pe[2];
        let bez = pb[2] - pe[2];
        let cez = pc[2] - pe[2];
        let dez = pd[2] - pe[2];

        let ab = two_product_diff(sp, aex, bey, bex, aey);
        let ab3 = ab[3];
        let bc = two_product_diff(sp, bex, cey, cex, bey);
        let bc3 = bc[3];
        let cd = two_product_diff(sp, cex, dey, dex, cey);
        let cd3 = cd[3];
        let da = two_product_diff(sp, dex, aey, aex, dey);
        let da3 = da[3];
        let ac = two_product_diff(sp, aex, cey, cex, aey);
        let ac3 = ac[3];
        let bd = two_product_diff(sp, bex, dey, dex, bey);
        let bd3 = bd[3];

        let mut temp24len = self.adapt_triple(&cd, bez, &bd, -cez, &bc, dez, &mut temp24);
        let alen = self.adapt_lift(temp24len, &temp24, aex, aey, aez, -1.0, &mut t, &mut adet);

        temp24len = self.adapt_triple(&da, cez, &ac, dez, &cd, aez, &mut temp24);
        let blen = self.adapt_lift(temp24len, &temp24, bex, bey, bez, 1.0, &mut t, &mut bdet);

        temp24len = self.adapt_triple(&ab, dez, &bd, aez, &da, bez, &mut temp24);
        let clen = self.adapt_lift(temp24len, &temp24, cex, cey, cez, -1.0, &mut t, &mut cdet);

        temp24len = self.adapt_triple(&bc, aez, &ac, -bez, &ab, cez, &mut temp24);
        let dlen = self.adapt_lift(temp24len, &temp24, dex, dey, dez, 1.0, &mut t, &mut ddet);

        let ablen = fast_expansion_sum_zeroelim(alen, &adet, blen, &bdet, &mut abdet);
        let cdlen = fast_expansion_sum_zeroelim(clen, &cdet, dlen, &ddet, &mut cddet);
        let finlength = fast_expansion_sum_zeroelim(ablen, &abdet, cdlen, &cddet, &mut fin1);

        let mut det = estimate(finlength, &fin1);
        let mut errbound = self.isperrbound_b * permanent;
        if (det >= errbound) || (-det >= errbound) {
            return det;
        }

        let aextail = two_diff_tail(pa[0], pe[0], aex);
        let aeytail = two_diff_tail(pa[1], pe[1], aey);
        let aeztail = two_diff_tail(pa[2], pe[2], aez);
        let bextail = two_diff_tail(pb[0], pe[0], bex);
        let beytail = two_diff_tail(pb[1], pe[1], bey);
        let beztail = two_diff_tail(pb[2], pe[2], bez);
        let cextail = two_diff_tail(pc[0], pe[0], cex);
        let ceytail = two_diff_tail(pc[1], pe[1], cey);
        let ceztail = two_diff_tail(pc[2], pe[2], cez);
        let dextail = two_diff_tail(pd[0], pe[0], dex);
        let deytail = two_diff_tail(pd[1], pe[1], dey);
        let deztail = two_diff_tail(pd[2], pe[2], dez);
        if (aextail == 0.0) && (aeytail == 0.0) && (aeztail == 0.0) && (bextail == 0.0) && (beytail == 0.0) && (beztail == 0.0) && (cextail == 0.0) && (ceytail == 0.0) && (ceztail == 0.0) && (dextail == 0.0) && (deytail == 0.0) && (deztail == 0.0) {
            return det;
        }

        errbound = self.isperrbound_c * permanent + self.resulterrbound * det.abs();
        let abeps = (aex * beytail + bey * aextail) - (aey * bextail + bex * aeytail);
        let bceps = (bex * ceytail + cey * bextail) - (bey * cextail + cex * beytail);
        let cdeps = (cex * deytail + dey * cextail) - (cey * dextail + dex * ceytail);
        let daeps = (dex * aeytail + aey * dextail) - (dey * aextail + aex * deytail);
        let aceps = (aex * ceytail + cey * aextail) - (aey * cextail + cex * aeytail);
        let bdeps = (bex * deytail + dey * bextail) - (bey * dextail + dex * beytail);
        det += (((bex * bex + bey * bey + bez * bez) * ((cez * daeps + dez * aceps + aez * cdeps) + (ceztail * da3 + deztail * ac3 + aeztail * cd3)) + (dex * dex + dey * dey + dez * dez) * ((aez * bceps - bez * aceps + cez * abeps) + (aeztail * bc3 - beztail * ac3 + ceztail * ab3)))
            - ((aex * aex + aey * aey + aez * aez) * ((bez * cdeps - cez * bdeps + dez * bceps) + (beztail * cd3 - ceztail * bd3 + deztail * bc3)) + (cex * cex + cey * cey + cez * cez) * ((dez * abeps + aez * bdeps + bez * daeps) + (deztail * ab3 + aeztail * bd3 + beztail * da3))))
            + 2.0 * (((bex * bextail + bey * beytail + bez * beztail) * (cez * da3 + dez * ac3 + aez * cd3) + (dex * dextail + dey * deytail + dez * deztail) * (aez * bc3 - bez * ac3 + cez * ab3)) - ((aex * aextail + aey * aeytail + aez * aeztail) * (bez * cd3 - cez * bd3 + dez * bc3) + (cex * cextail + cey * ceytail + cez * ceztail) * (dez * ab3 + aez * bd3 + bez * da3)));
        if (det >= errbound) || (-det >= errbound) {
            return det;
        }

        self.insphereexact(pa, pb, pc, pd, pe)
    }

    /// The `temp48/xdet/ydet/zdet/xydet` block of `insphereadapt`: `h = e * (x*(s*x) + y*(s*y) + z*(s*z))`, with the
    /// sign `s` (1 or -1), in the scratch buffers `t`. Returns the length of `h`.
    fn adapt_lift(&self, elen: usize, e: &[Real; 24], x: Real, y: Real, z: Real, s: Real, t: &mut AdaptLift, h: &mut [Real; 288]) -> usize {
        let mut temp48len = self.scale_expansion_zeroelim(elen, e, x, &mut t.temp48);
        let xlen = self.scale_expansion_zeroelim(temp48len, &t.temp48, s * x, &mut t.xdet);
        temp48len = self.scale_expansion_zeroelim(elen, e, y, &mut t.temp48);
        let ylen = self.scale_expansion_zeroelim(temp48len, &t.temp48, s * y, &mut t.ydet);
        temp48len = self.scale_expansion_zeroelim(elen, e, z, &mut t.temp48);
        let zlen = self.scale_expansion_zeroelim(temp48len, &t.temp48, s * z, &mut t.zdet);
        let xylen = fast_expansion_sum_zeroelim(xlen, &t.xdet, ylen, &t.ydet, &mut t.xydet);
        fast_expansion_sum_zeroelim(xylen, &t.xydet, zlen, &t.zdet, h)
    }

    /// predicates.cxx:4046. Adaptive exact 3D insphere test, with TetGen's static filter: positive if `pe` lies inside
    /// the sphere through `pa`, `pb`, `pc` and `pd` (oriented so that `orient3d` of them is positive), negative if
    /// outside, zero if cospherical.
    #[inline]
    pub fn insphere(&self, pa: &[Real; 3], pb: &[Real; 3], pc: &[Real; 3], pd: &[Real; 3], pe: &[Real; 3]) -> Real {
        let (aex, bex, cex, dex) = (pa[0] - pe[0], pb[0] - pe[0], pc[0] - pe[0], pd[0] - pe[0]);
        let (aey, bey, cey, dey) = (pa[1] - pe[1], pb[1] - pe[1], pc[1] - pe[1], pd[1] - pe[1]);
        let (aez, bez, cez, dez) = (pa[2] - pe[2], pb[2] - pe[2], pc[2] - pe[2], pd[2] - pe[2]);
        let (aexbey, bexaey, bexcey, cexbey) = (aex * bey, bex * aey, bex * cey, cex * bey);
        let (cexdey, dexcey, dexaey, aexdey) = (cex * dey, dex * cey, dex * aey, aex * dey);
        let (aexcey, cexaey, bexdey, dexbey) = (aex * cey, cex * aey, bex * dey, dex * bey);
        let (ab, bc, cd, da) = (aexbey - bexaey, bexcey - cexbey, cexdey - dexcey, dexaey - aexdey);
        let (ac, bd) = (aexcey - cexaey, bexdey - dexbey);
        let abc = aez * bc - bez * ac + cez * ab;
        let bcd = bez * cd - cez * bd + dez * bc;
        let cda = cez * da + dez * ac + aez * cd;
        let dab = dez * ab + aez * bd + bez * da;
        let alift = aex * aex + aey * aey + aez * aez;
        let blift = bex * bex + bey * bey + bez * bez;
        let clift = cex * cex + cey * cey + cez * cez;
        let dlift = dex * dex + dey * dey + dez * dez;
        let det = (dlift * abc - clift * dab) + (blift * cda - alift * bcd);
        if self.use_inexact_arith != 0 {
            return det;
        }
        if self.use_static_filter != 0 && det.abs() > self.ispstaticfilter {
            return det;
        }
        let (aezplus, bezplus, cezplus, dezplus) = (aez.abs(), bez.abs(), cez.abs(), dez.abs());
        let (aexbeyplus, bexaeyplus, bexceyplus, cexbeyplus) = (aexbey.abs(), bexaey.abs(), bexcey.abs(), cexbey.abs());
        let (cexdeyplus, dexceyplus, dexaeyplus, aexdeyplus) = (cexdey.abs(), dexcey.abs(), dexaey.abs(), aexdey.abs());
        let (aexceyplus, cexaeyplus, bexdeyplus, dexbeyplus) = (aexcey.abs(), cexaey.abs(), bexdey.abs(), dexbey.abs());
        let permanent = ((cexdeyplus + dexceyplus) * bezplus + (dexbeyplus + bexdeyplus) * cezplus + (bexceyplus + cexbeyplus) * dezplus) * alift
            + ((dexaeyplus + aexdeyplus) * cezplus + (aexceyplus + cexaeyplus) * dezplus + (cexdeyplus + dexceyplus) * aezplus) * blift
            + ((aexbeyplus + bexaeyplus) * dezplus + (bexdeyplus + dexbeyplus) * aezplus + (dexaeyplus + aexdeyplus) * bezplus) * clift
            + ((bexceyplus + cexbeyplus) * aezplus + (cexaeyplus + aexceyplus) * bezplus + (aexbeyplus + bexaeyplus) * cezplus) * dlift;
        let errbound = self.isperrbound_a * permanent;
        if (det > errbound) || (-det > errbound) {
            return det;
        }
        self.insphereadapt(pa, pb, pc, pd, pe, permanent)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// 512-bit two's complement integer (add, sub, mul modulo 2^512), enough to evaluate the
    /// determinants exactly on dyadic inputs scaled to integers.
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    struct W([u64; 8]);

    impl W {
        fn from_i128(v: i128) -> W {
            let mut l = [if v < 0 { u64::MAX } else { 0 }; 8];
            l[0] = v as u64;
            l[1] = (v >> 64) as u64;
            W(l)
        }
        fn add(self, o: W) -> W {
            let mut r = [0u64; 8];
            let mut carry = 0u128;
            for i in 0..8 {
                let s = self.0[i] as u128 + o.0[i] as u128 + carry;
                r[i] = s as u64;
                carry = s >> 64;
            }
            W(r)
        }
        fn neg(self) -> W {
            let mut r = [0u64; 8];
            for i in 0..8 {
                r[i] = !self.0[i];
            }
            W(r).add(W::from_i128(1))
        }
        fn sub(self, o: W) -> W {
            self.add(o.neg())
        }
        fn mul(self, o: W) -> W {
            let mut r = [0u64; 8];
            for i in 0..8 {
                let mut carry = 0u128;
                for j in 0..(8 - i) {
                    let t = r[i + j] as u128 + (self.0[i] as u128) * (o.0[j] as u128) + carry;
                    r[i + j] = t as u64;
                    carry = t >> 64;
                }
            }
            W(r)
        }
        fn signum(self) -> i32 {
            if self.0.iter().all(|&x| x == 0) {
                0
            } else if (self.0[7] >> 63) == 1 {
                -1
            } else {
                1
            }
        }
    }

    /// Fractional bits of the fixed-point scaling; inputs must be multiples of 2^-SCALE.
    const SCALE: i32 = 62;

    fn w(x: Real) -> W {
        let s = x * (2.0 as Real).powi(SCALE);
        assert!(s.fract() == 0.0 && s.abs() < 2f64.powi(100), "input {x} not representable");
        W::from_i128(s as i128)
    }

    fn sgn(x: Real) -> i32 {
        if x > 0.0 {
            1
        } else if x < 0.0 {
            -1
        } else {
            0
        }
    }

    fn det3(a: &[W; 3], b: &[W; 3], c: &[W; 3]) -> W {
        let m1 = a[0].mul(b[1].mul(c[2]).sub(b[2].mul(c[1])));
        let m2 = a[1].mul(b[0].mul(c[2]).sub(b[2].mul(c[0])));
        let m3 = a[2].mul(b[0].mul(c[1]).sub(b[1].mul(c[0])));
        m1.sub(m2).add(m3)
    }

    fn rel(p: &[Real; 3], e: &[Real; 3]) -> [W; 3] {
        [w(p[0]).sub(w(e[0])), w(p[1]).sub(w(e[1])), w(p[2]).sub(w(e[2]))]
    }

    /// Exact sign of det `[a - d; b - d; c - d]`.
    fn exact_orient3d(pa: &[Real; 3], pb: &[Real; 3], pc: &[Real; 3], pd: &[Real; 3]) -> i32 {
        det3(&rel(pa, pd), &rel(pb, pd), &rel(pc, pd)).signum()
    }

    /// det `[p_i - e, h_i]` (4x4, rows a, b, c, d), expanded along the last column.
    fn exact_lifted(p: [&[Real; 3]; 4], h: [W; 4], e: &[Real; 3]) -> W {
        let r: Vec<[W; 3]> = p.iter().map(|q| rel(q, e)).collect();
        let m0 = det3(&r[1], &r[2], &r[3]);
        let m1 = det3(&r[0], &r[2], &r[3]);
        let m2 = det3(&r[0], &r[1], &r[3]);
        let m3 = det3(&r[0], &r[1], &r[2]);
        h[0].mul(m0).neg().add(h[1].mul(m1)).sub(h[2].mul(m2)).add(h[3].mul(m3))
    }

    fn exact_insphere(pa: &[Real; 3], pb: &[Real; 3], pc: &[Real; 3], pd: &[Real; 3], pe: &[Real; 3]) -> i32 {
        let lift = |p: &[Real; 3]| {
            let r = rel(p, pe);
            r[0].mul(r[0]).add(r[1].mul(r[1])).add(r[2].mul(r[2]))
        };
        let h = [lift(pa), lift(pb), lift(pc), lift(pd)];
        exact_lifted([pa, pb, pc, pd], h, pe).signum()
    }

    fn exact_orient4d(p: [&[Real; 3]; 5], hts: [Real; 5]) -> i32 {
        // Heights scaled like coordinates (a positive constant factor).
        let he = w(hts[4]);
        let h = [w(hts[0]).sub(he), w(hts[1]).sub(he), w(hts[2]).sub(he), w(hts[3]).sub(he)];
        exact_lifted([p[0], p[1], p[2], p[3]], h, p[4]).signum()
    }

    struct Rng(u64);
    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0
        }
        /// Uniform in [-r, r) (small values flushed to zero).
        fn coord(&mut self, r: Real) -> Real {
            let u = (self.next() >> 11) as Real / (1u64 << 53) as Real;
            snap((2.0 * u - 1.0) * r)
        }
    }

    /// Makes a value a multiple of 2^-SCALE: values >= 2^-8 in magnitude already are (their ulp is
    /// at least 2^-60); smaller ones are flushed to zero.
    fn snap(x: Real) -> Real {
        if x.abs() < 2f64.powi(-8) { 0.0 } else { x }
    }

    fn pred() -> Predicates {
        let mut p = Predicates::default();
        p.exactinit(0, 0, 0, 200.0, 200.0, 200.0);
        p
    }

    #[test]
    fn exactinit_constants() {
        let p = pred();
        assert_eq!(p.epsilon, 2f64.powi(-53));
        assert_eq!(p.splitter, 2f64.powi(27) + 1.0);
        assert_eq!(p.use_static_filter, 1);
        assert_eq!(p.use_inexact_arith, 0);
        assert_eq!(p.o3dstaticfilter, 5.1107127829973299e-15 * 200.0 * 200.0 * 200.0);
        let mut q = Predicates::default();
        q.exactinit(0, 1, 1, 3.0, 1.0, 2.0);
        assert_eq!(q.use_static_filter, 0);
        assert_eq!(q.use_inexact_arith, 1);
        // Sorted to maxx=1, maxy=2, maxz=3.
        assert_eq!(q.o3dstaticfilter, 5.1107127829973299e-15 * 1.0 * 2.0 * 3.0);
        assert_eq!(q.ispstaticfilter, 1.2466136531027298e-13 * 1.0 * 2.0 * 3.0 * (3.0 * 3.0));
    }

    #[test]
    fn simple_cases() {
        let p = pred();
        let a = [0.0, 0.0, 0.0];
        let b = [1.0, 0.0, 0.0];
        let c = [0.0, 1.0, 0.0];
        let below = [0.0, 0.0, -1.0];
        let above = [0.0, 0.0, 1.0];
        // pd below the plane of a, b, c (ccw from above): positive.
        assert_eq!(p.orient3d(&a, &b, &c, &below), 1.0);
        assert_eq!(p.orient3d(&a, &b, &c, &above), -1.0);
        assert_eq!(p.orient3d(&a, &b, &c, &[0.25, 0.5, 0.0]), 0.0);
        // Positively oriented tet (orient3d > 0): a point inside the sphere gives > 0.
        let d = below;
        assert!(p.orient3d(&a, &b, &c, &d) > 0.0);
        let e = [0.25, 0.25, -0.25];
        assert!(p.insphere(&a, &b, &c, &d, &e) > 0.0);
        assert_eq!(sgn(p.insphere(&a, &b, &c, &d, &e)), exact_insphere(&a, &b, &c, &d, &e));
        assert!(p.insphere(&a, &b, &c, &d, &[5.0, 5.0, 5.0]) < 0.0);
        assert_eq!(p.insphere(&a, &b, &c, &d, &[1.0, 1.0, 0.0]), 0.0);
        // orient4d with heights |p|^2 has the same value as insphere (the heights differ from the
        // e-relative lifts by an affine function).
        let l = |q: &[Real; 3]| q[0] * q[0] + q[1] * q[1] + q[2] * q[2];
        let o = p.orient4d(&a, &b, &c, &d, &e, l(&a), l(&b), l(&c), l(&d), l(&e));
        assert_eq!(sgn(o), exact_orient4d([&a, &b, &c, &d, &e], [l(&a), l(&b), l(&c), l(&d), l(&e)]));
        assert_eq!(sgn(o), sgn(p.insphere(&a, &b, &c, &d, &e)));
        // orient2dexact: twice the signed area of the triangle of the first two coordinates (counterclockwise:
        // positive), exact for a nearly degenerate triangle whose determinant (-2^-104) rounds away in doubles.
        assert_eq!(p.orient2dexact(&a, &b, &c), 1.0);
        assert_eq!(p.orient2dexact(&a, &c, &b), -1.0);
        let eps = f64::EPSILON; // 2^-52
        assert_eq!(p.orient2dexact(&[1.0 + eps, 1.0 + eps, 7.0], &[1.0, 1.0, 0.0], &[1.0 + 2.0 * eps, 1.0 + 3.0 * eps, 0.0]), -(eps * eps));
    }

    #[test]
    fn random_integer_exact_values() {
        // Small integers: every operation of the fast path is exact, so the value is exact.
        let p = pred();
        let mut rng = Rng(0x1234_5678_9abc_def1);
        for _ in 0..2000 {
            let mut q = [[0.0; 3]; 5];
            for v in q.iter_mut() {
                for x in v.iter_mut() {
                    *x = ((rng.next() % 41) as i64 - 20) as Real;
                }
            }
            let r = p.orient3d(&q[0], &q[1], &q[2], &q[3]);
            assert_eq!(sgn(r), exact_orient3d(&q[0], &q[1], &q[2], &q[3]));
            assert_eq!(r.fract(), 0.0);
            let r = p.insphere(&q[0], &q[1], &q[2], &q[3], &q[4]);
            assert_eq!(sgn(r), exact_insphere(&q[0], &q[1], &q[2], &q[3], &q[4]));
        }
    }

    /// Nearly degenerate inputs: d is an affine combination rounded to doubles, so the fast
    /// filters fail and the adaptive (and tail) stages run.
    #[test]
    fn nearly_degenerate_orient3d() {
        for (nofilter, seed) in [(0, 7u64), (1, 99u64)] {
            let mut p = Predicates::default();
            p.exactinit(0, 0, nofilter, 200.0, 200.0, 200.0);
            let mut rng = Rng(seed);
            for it in 0..20000 {
                let r = if it % 2 == 0 { 100.0 } else { 1.0 };
                let a = [rng.coord(r), rng.coord(r), rng.coord(r)];
                let b = [rng.coord(r), rng.coord(r), rng.coord(r)];
                let c = [rng.coord(r), rng.coord(r), rng.coord(r)];
                let s = rng.coord(1.0);
                let t = rng.coord(1.0);
                let d = [snap(a[0] + s * (b[0] - a[0]) + t * (c[0] - a[0])), snap(a[1] + s * (b[1] - a[1]) + t * (c[1] - a[1])), snap(a[2] + s * (b[2] - a[2]) + t * (c[2] - a[2]))];
                let v = p.orient3d(&a, &b, &c, &d);
                assert_eq!(sgn(v), exact_orient3d(&a, &b, &c, &d), "orient3d {a:?} {b:?} {c:?} {d:?}");
            }
        }
    }

    #[test]
    fn nearly_degenerate_insphere_orient4d() {
        let p = pred();
        let mut rng = Rng(0xdead_beef_cafe_f00d);
        for it in 0..3000 {
            // Points nearly on a sphere of center o and radius rad.
            let o = [rng.coord(10.0), rng.coord(10.0), rng.coord(10.0)];
            let rad = 1.0 + rng.coord(1.0).abs() * 10.0;
            let mut pts = [[0.0; 3]; 5];
            for q in pts.iter_mut() {
                let v = [rng.coord(1.0), rng.coord(1.0), rng.coord(1.0)];
                let n = (v[0] * v[0] + v[1] * v[1] + v[2] * v[2]).sqrt();
                let n = if n == 0.0 { 1.0 } else { n };
                for k in 0..3 {
                    q[k] = snap(o[k] + rad * v[k] / n);
                }
            }
            if it % 3 == 0 {
                pts[4] = pts[0];
            }
            let [a, b, c, d, e] = pts;
            let v = p.insphere(&a, &b, &c, &d, &e);
            assert_eq!(sgn(v), exact_insphere(&a, &b, &c, &d, &e), "insphere {pts:?}");

            // orient4d with heights = |p - o|^2 rounded (nearly co-hyperplanar), and with heights
            // zero except one.
            let hs: Vec<Real> = pts.iter().map(|q| snap((q[0] - o[0]) * (q[0] - o[0]) + (q[1] - o[1]) * (q[1] - o[1]) + (q[2] - o[2]) * (q[2] - o[2]))).collect();
            let hts = [hs[0], hs[1], hs[2], hs[3], hs[4]];
            let v = p.orient4d(&a, &b, &c, &d, &e, hts[0], hts[1], hts[2], hts[3], hts[4]);
            assert_eq!(sgn(v), exact_orient4d([&a, &b, &c, &d, &e], hts), "orient4d {pts:?} {hts:?}");
            let z = [0.0, 0.0, 0.0, 0.0, rng.coord(1.0)];
            let v = p.orient4d(&a, &b, &c, &d, &e, z[0], z[1], z[2], z[3], z[4]);
            assert_eq!(sgn(v), exact_orient4d([&a, &b, &c, &d, &e], z));
        }
    }

    #[test]
    fn exact_stage_perturbed_octahedron() {
        // Cospherical octahedron vertices, then the last one perturbed by tiny amounts so that the
        // differences have tails (forces insphereexact / orient3dadapt tail terms).
        let p = pred();
        let base = 3.0;
        let pts: [[Real; 3]; 6] = [[base + 1.0, base, base], [base - 1.0, base, base], [base, base + 1.0, base], [base, base - 1.0, base], [base, base, base + 1.0], [base, base, base - 1.0]];
        assert_eq!(p.insphere(&pts[0], &pts[2], &pts[1], &pts[4], &pts[5]), 0.0);
        for k in 1..50 {
            let eps = k as Real * 2f64.powi(-40);
            let q = [pts[5][0] + eps, pts[5][1] - eps, pts[5][2] + eps * 0.5];
            let v = p.insphere(&pts[0], &pts[2], &pts[1], &pts[4], &q);
            assert_eq!(sgn(v), exact_insphere(&pts[0], &pts[2], &pts[1], &pts[4], &q));
            let o = p.orient3d(&pts[0], &pts[2], &pts[1], &q);
            assert_eq!(sgn(o), exact_orient3d(&pts[0], &pts[2], &pts[1], &q));
        }
    }

    /// Exactly degenerate inputs with coordinates of mixed magnitude, so that the differences
    /// `pa - pd` round (nonzero tails): these reach the last stages (orient3dadapt's tail
    /// expansion, insphereexact, orient4dexact). Also one-ulp perturbations of them.
    #[test]
    fn exact_stages_mixed_magnitudes() {
        // The static filters are only valid for inputs inside the box given to exactinit().
        let mut p = Predicates::default();
        let bb = 2f64.powi(21) + 2.0;
        p.exactinit(0, 0, 0, bb, bb, bb);
        let big = 2f64.powi(20) + 2f64.powi(-20);
        let small = 3.0 * 2f64.powi(-30);
        let one = 1.0;
        let mut pts: Vec<[Real; 3]> = Vec::new();
        for sx in [1.0, -1.0] {
            for sy in [1.0, -1.0] {
                for sz in [1.0, -1.0] {
                    let v = [sx * big, sy * small, sz * one];
                    pts.push(v);
                    pts.push([v[1], v[2], v[0]]);
                    pts.push([v[2], v[0], v[1]]);
                }
            }
        }
        let mut rng = Rng(42);
        let pick = |rng: &mut Rng| pts[(rng.next() % pts.len() as u64) as usize];
        let bump = |x: Real, k: i64| Real::from_bits((x.to_bits() as i64 + k) as u64);
        let (mut zeros_s, mut zeros_o) = (0, 0);
        for it in 0..400 {
            let (a, b, c, d) = (pick(&mut rng), pick(&mut rng), pick(&mut rng), pick(&mut rng));
            let mut e = pick(&mut rng);
            if it % 2 == 1 {
                let k = (rng.next() % 3) as usize;
                let k = if e[k].abs() >= 1.0 { k } else { (0..3).find(|&i| e[i].abs() >= 1.0).unwrap() };
                e[k] = bump(e[k], if rng.next() % 2 == 0 { 1 } else { -1 });
            }
            // Cospherical (center 0) unless perturbed.
            let v = p.insphere(&a, &b, &c, &d, &e);
            let ex = exact_insphere(&a, &b, &c, &d, &e);
            assert_eq!(sgn(v), ex, "insphere {a:?} {b:?} {c:?} {d:?} {e:?}");
            if ex == 0 {
                zeros_s += 1;
            }
            // Heights h = x (+ perturbation): co-hyperplanar unless perturbed.
            let mut h = [a[0], b[0], c[0], d[0], e[0]];
            if it % 4 == 2 && h[4].abs() >= 1.0 {
                h[4] = bump(h[4], 1);
            }
            let v = p.orient4d(&a, &b, &c, &d, &e, h[0], h[1], h[2], h[3], h[4]);
            assert_eq!(sgn(v), exact_orient4d([&a, &b, &c, &d, &e], h), "orient4d");
            if exact_orient4d([&a, &b, &c, &d, &e], h) == 0 {
                zeros_o += 1;
            }
        }
        assert!(zeros_s > 0 && zeros_o > 0);

        // Points on the plane x = z with mixed magnitudes.
        let mut zeros = 0;
        for it in 0..2000 {
            let mut q = [[0.0; 3]; 4];
            for v in q.iter_mut() {
                let t = match rng.next() % 3 {
                    0 => big,
                    1 => -small,
                    _ => one + small,
                };
                let s = match rng.next() % 3 {
                    0 => -big,
                    1 => small,
                    _ => 7.0,
                };
                *v = if rng.next() % 2 == 0 { [t, s, t] } else { [t, t, s] };
            }
            if it % 2 == 1 && q[3][2].abs() >= 1.0 {
                q[3][2] = bump(q[3][2], 1);
            }
            let v = p.orient3d(&q[0], &q[1], &q[2], &q[3]);
            let ex = exact_orient3d(&q[0], &q[1], &q[2], &q[3]);
            assert_eq!(sgn(v), ex, "orient3d {q:?}");
            if ex == 0 {
                zeros += 1;
            }
        }
        assert!(zeros > 0);
    }
}
