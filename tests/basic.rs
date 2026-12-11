//! The output contract on small models: the boundary is exactly the input surface, every tet is
//! positive, the input vertices come first and are unchanged, and the tets fill the volume.

use std::collections::HashMap;
use tetgen_rs::{Options, Plc, TetMesh, tetrahedralize, tetrahedralize_plc};

fn sub(a: [f64; 3], b: [f64; 3]) -> [f64; 3] {
    [a[0] - b[0], a[1] - b[1], a[2] - b[2]]
}
fn cross(a: [f64; 3], b: [f64; 3]) -> [f64; 3] {
    [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]]
}
fn dot(a: [f64; 3], b: [f64; 3]) -> f64 {
    a[0] * b[0] + a[1] * b[1] + a[2] * b[2]
}
fn vol6(p: &[[f64; 3]], t: [usize; 4]) -> f64 {
    dot(cross(sub(p[t[1]], p[t[0]]), sub(p[t[2]], p[t[0]])), sub(p[t[3]], p[t[0]]))
}

/// Signed volume of a closed surface (times 6).
fn surface_vol6(p: &[[f64; 3]], f: &[[usize; 3]]) -> f64 {
    f.iter().map(|t| dot(p[t[0]], cross(p[t[1]], p[t[2]]))).sum()
}

fn check(v: &[[f64; 3]], f: &[[usize; 3]], m: &TetMesh) {
    assert!(m.vertices.len() >= v.len());
    assert_eq!(&m.vertices[..v.len()], v, "input vertices changed");
    let mut faces: HashMap<[usize; 3], usize> = HashMap::new();
    let mut total = 0.0;
    for &t in &m.tets {
        let w = vol6(&m.vertices, t);
        assert!(w > 0.0, "tet {t:?} is not positive ({w})");
        total += w;
        for [i, j, k] in [[1, 2, 3], [0, 3, 2], [0, 1, 3], [0, 2, 1]] {
            let mut key = [t[i], t[j], t[k]];
            key.sort();
            *faces.entry(key).or_default() += 1;
        }
    }
    assert!(faces.values().all(|&c| c <= 2), "non-manifold tets");
    let mut boundary: Vec<[usize; 3]> = faces.into_iter().filter(|&(_, c)| c == 1).map(|(k, _)| k).collect();
    let mut input: Vec<[usize; 3]> = f
        .iter()
        .map(|t| {
            let mut k = *t;
            k.sort();
            k
        })
        .collect();
    boundary.sort();
    input.sort();
    assert_eq!(boundary, input, "the boundary is not the input surface");
    let expected = surface_vol6(v, f).abs();
    assert!((total - expected).abs() <= 1e-9 * expected.max(1.0), "volume {total} != {expected}");
}

fn run(v: &[[f64; 3]], f: &[[usize; 3]]) -> TetMesh {
    let m = tetrahedralize(v, f, &Options::default()).expect("tetrahedralize");
    check(v, f, &m);
    m
}

fn cube() -> (Vec<[f64; 3]>, Vec<[usize; 3]>) {
    let v = vec![[0., 0., 0.], [1., 0., 0.], [1., 1., 0.], [0., 1., 0.], [0., 0., 1.], [1., 0., 1.], [1., 1., 1.], [0., 1., 1.]];
    let f = vec![[0, 2, 1], [0, 3, 2], [4, 5, 6], [4, 6, 7], [0, 1, 5], [0, 5, 4], [1, 2, 6], [1, 6, 5], [2, 3, 7], [2, 7, 6], [3, 0, 4], [3, 4, 7]];
    (v, f)
}

#[test]
fn tetrahedron() {
    let v = [[0., 0., 0.], [1., 0., 0.], [0., 1., 0.], [0., 0., 1.]];
    let f = [[0, 2, 1], [0, 1, 3], [1, 2, 3], [0, 3, 2]];
    let m = run(&v, &f);
    assert_eq!(m.tets.len(), 1);
    assert_eq!(m.vertices.len(), 4);
}

#[test]
fn cube_matches_tetgen() {
    let (v, f) = cube();
    let m = run(&v, &f);
    // TetGen 1.6.1 `-pMYQ` on this cube: 9 points (one interior Steiner point), 12 tets.
    assert_eq!(m.vertices.len(), 9);
    assert_eq!(m.tets.len(), 12);
}

/// A Schönhardt prism: a twisted triangular prism that cannot be tetrahedralized without a Steiner
/// point.
#[test]
fn schoenhardt() {
    let mut v = Vec::new();
    for k in 0..3 {
        let a = 2.0 * std::f64::consts::PI * k as f64 / 3.0;
        v.push([a.cos(), a.sin(), 0.0]);
    }
    for k in 0..3 {
        let a = 2.0 * std::f64::consts::PI * k as f64 / 3.0 + std::f64::consts::PI / 6.0;
        v.push([a.cos(), a.sin(), 1.0]);
    }
    // Bottom (0,1,2), top (3,4,5) rotated by 30 degrees; each side quad (i, i+1, i+4, i+3) is
    // split along its reflex diagonal (i, i+4).
    let mut f = vec![[0, 2, 1], [3, 4, 5]];
    for i in 0..3 {
        let (a, b) = (i, (i + 1) % 3);
        let (c, d) = (3 + i, 3 + (i + 1) % 3);
        f.push([a, b, d]);
        f.push([a, d, c]);
    }
    if surface_vol6(&v, &f) < 0.0 {
        for t in &mut f {
            t.swap(1, 2);
        }
    }
    let m = run(&v, &f);
    // One interior Steiner point, 8 tets.
    assert_eq!(m.vertices.len(), 7, "a Schönhardt prism needs a Steiner point");
    assert_eq!(m.tets.len(), 8);
}

/// A cube whose faces are each split into an n x n grid of coplanar triangles.
fn subdivided_cube(n: usize) -> (Vec<[f64; 3]>, Vec<[usize; 3]>) {
    let mut v: Vec<[f64; 3]> = Vec::new();
    let mut index: HashMap<[i64; 3], usize> = HashMap::new();
    let mut f = Vec::new();
    let mut vid = |p: [i64; 3], v: &mut Vec<[f64; 3]>| {
        *index.entry(p).or_insert_with(|| {
            v.push([p[0] as f64 / n as f64, p[1] as f64 / n as f64, p[2] as f64 / n as f64]);
            v.len() - 1
        })
    };
    let n = n as i64;
    for axis in 0..3 {
        for side in [0, n] {
            for i in 0..n {
                for j in 0..n {
                    let q = |a: i64, b: i64| {
                        let mut p = [0; 3];
                        p[axis] = side;
                        p[(axis + 1) % 3] = a;
                        p[(axis + 2) % 3] = b;
                        p
                    };
                    let (a, b, c, d) = (q(i, j), q(i + 1, j), q(i + 1, j + 1), q(i, j + 1));
                    let (a, b, c, d) = (vid(a, &mut v), vid(b, &mut v), vid(c, &mut v), vid(d, &mut v));
                    if side == n {
                        f.push([a, b, c]);
                        f.push([a, c, d]);
                    } else {
                        f.push([a, c, b]);
                        f.push([a, d, c]);
                    }
                }
            }
        }
    }
    (v, f)
}

#[test]
fn coplanar_triangles() {
    for n in [2, 3, 5] {
        let (v, f) = subdivided_cube(n);
        run(&v, &f);
    }
}

/// An L-shaped (non-convex) prism with coplanar faces.
#[test]
fn l_shape() {
    let base = [[0., 0.], [2., 0.], [2., 1.], [1., 1.], [1., 2.], [0., 2.]];
    let mut v = Vec::new();
    for z in [0.0, 1.0] {
        for p in base {
            v.push([p[0], p[1], z]);
        }
    }
    // The L is star-shaped from vertex 0, so a fan from 0 triangulates the bottom and the top.
    let tri = [[0, 1, 2], [0, 2, 3], [0, 3, 4], [0, 4, 5]];
    let mut f = Vec::new();
    for t in tri {
        f.push([t[0], t[2], t[1]]);
        f.push([t[0] + 6, t[1] + 6, t[2] + 6]);
    }
    for i in 0..6 {
        let j = (i + 1) % 6;
        f.push([i, j, j + 6]);
        f.push([i, j + 6, i + 6]);
    }
    if surface_vol6(&v, &f) < 0.0 {
        for t in &mut f {
            t.swap(1, 2);
        }
    }
    run(&v, &f);
}

/// A solid with a cavity: a cube with a smaller cube inside, turned inside out (the cavity stays empty).
#[test]
fn cavity() {
    let (c, f) = cube();
    let mut v: Vec<[f64; 3]> = c.iter().map(|p| p.map(|x| 4. * x)).collect();
    v.extend(c.iter().map(|p| p.map(|x| 1.5 + x)));
    let mut faces = f.clone();
    faces.extend(f.iter().map(|t| [t[0] + 8, t[2] + 8, t[1] + 8]));
    run(&v, &faces);
}

#[test]
fn unused_or_duplicated_vertices() {
    let (mut v, f) = cube();
    v.push([10., 10., 10.]);
    assert_eq!(tetrahedralize(&v, &f, &Options::default()).unwrap_err(), tetgen_rs::Error::DuplicateOrUnusedVertices);
    let (mut v, mut f) = cube();
    v.push(v[0]);
    f.iter_mut().flatten().filter(|i| **i == 0).take(1).for_each(|i| *i = 8);
    assert_eq!(tetrahedralize(&v, &f, &Options::default()).unwrap_err(), tetgen_rs::Error::DuplicateOrUnusedVertices);
}

/// The Delaunay tetrahedralization of a grid (all points cospherical in groups, coplanar and collinear, so the
/// symbolic perturbation and every degenerate case of point location) is TetGen 1.6.1's `tetgen -Q grid.node`, tet
/// by tet in output order, with both C libraries' shuffles (FNV-1a hashes of TetGen's `.ele` rows).
#[test]
fn delaunay_matches_tetgen_161() {
    let fnv = |tets: &[[usize; 4]]| tets.iter().flatten().fold(0xcbf29ce484222325u64, |h, &x| (h ^ x as u64).wrapping_mul(0x100000001b3));
    for (n, glibc, msvc) in [(5, 0x20c612d1ed37e4cbu64, 0x4c6f5ff82a60ee83u64), (9, 0xe93e46e77023fa6d, 0xeb735997a6194b59)] {
        let v: Vec<[f64; 3]> = (0..n * n * n).map(|i| [(i / (n * n)) as f64, (i / n % n) as f64, (i % n) as f64]).collect();
        for (shuffle, hash) in [(tetgen_rs::Shuffle::Glibc, glibc), (tetgen_rs::Shuffle::Msvc, msvc)] {
            let tets = tetgen_rs::delaunay_tets(&v, &Options { shuffle, ..Options::default() }).unwrap();
            assert_eq!(tets.len(), 6 * (n - 1) * (n - 1) * (n - 1));
            assert_eq!(fnv(&tets), hash, "grid {n}, {shuffle:?}");
        }
    }
}

/// Boundary recovery on a Schönhardt prism (TetGen 1.6.1, `-pMY`): segment recovery fails by flips and adds a Steiner
/// point in the volume (`add_steinerpt_in_schoenhardtpoly`, smoothed by `smoothpoint`), then all subfaces are
/// recovered by flips. The mesh right after `recoverboundary()` (all tets in pool order, hull tets included, and the
/// points) is that of TetGen 1.6.1 (a copy dumping it after `recoverboundary()`), with both C libraries' shuffles.
#[test]
fn boundary_recovery_matches_tetgen_161() {
    let v = [[1.0, 0.0, 0.0], [-0.4999999999999998, 0.8660254037844387, 0.0], [-0.5000000000000004, -0.8660254037844385, 0.0], [0.8660254037844387, 0.49999999999999994, 1.0], [-0.8660254037844385, 0.5000000000000003, 1.0], [-1.8369701987210297e-16, -1.0, 1.0]];
    let f = [[0, 2, 1], [3, 4, 5], [0, 1, 4], [0, 4, 3], [1, 2, 5], [1, 5, 4], [2, 0, 3], [2, 3, 5]];
    let glibc = [[5, 2, 0, -1], [4, 2, 5, -1], [3, 5, 0, -1], [1, 2, 4, -1], [4, 5, 3, -1], [1, 4, 3, -1], [1, 5, 6, 4], [3, 2, 5, 6], [1, 5, 2, 6], [1, 3, 0, -1], [2, 1, 0, -1], [2, 3, 5, 0], [0, 4, 3, 1], [5, 4, 3, 6], [2, 3, 0, 6], [4, 0, 3, 6], [1, 5, 4, 2], [1, 2, 0, 6], [0, 4, 1, 6]];
    let msvc = [[2, 1, 0, -1], [4, 2, 5, -1], [1, 3, 0, -1], [1, 2, 4, -1], [4, 5, 3, -1], [1, 4, 3, -1], [3, 2, 5, 6], [1, 5, 6, 4], [1, 5, 2, 6], [3, 5, 0, -1], [5, 2, 0, -1], [2, 3, 5, 0], [0, 4, 3, 1], [5, 4, 3, 6], [2, 3, 0, 6], [4, 0, 3, 6], [1, 5, 4, 2], [1, 2, 0, 6], [0, 4, 1, 6]];
    let steiner = [0.00090496544320727793, -0.001804467300244954, 0.49860190574290308];
    for (shuffle, expected) in [(tetgen_rs::Shuffle::Glibc, glibc), (tetgen_rs::Shuffle::Msvc, msvc)] {
        let (tets, points) = tetgen_rs::boundary_recovery_tets(&v, &f, &Options { shuffle, ..Options::default() }).unwrap();
        assert_eq!(tets, expected, "{shuffle:?}");
        assert_eq!(points.len(), 7);
        for (i, p) in v.iter().enumerate() {
            assert_eq!(points[i], (i as i32, *p));
        }
        assert_eq!(points[6], (6, steiner), "{shuffle:?}");
    }
}

/// A twisted decagonal prism of two layers (its lateral faces fold inwards).
fn twisted_prism() -> (Vec<[f64; 3]>, Vec<[usize; 3]>) {
    let v = vec![
        [1.0, 0.0, 0.0],
        [0.8090169943749475, 0.5877852522924731, 0.0],
        [0.30901699437494745, 0.9510565162951535, 0.0],
        [-0.30901699437494734, 0.9510565162951536, 0.0],
        [-0.8090169943749473, 0.5877852522924732, 0.0],
        [-1.0, 1.2246467991473532e-16, 0.0],
        [-0.8090169943749475, -0.587785252292473, 0.0],
        [-0.30901699437494756, -0.9510565162951535, 0.0],
        [0.30901699437494723, -0.9510565162951536, 0.0],
        [0.8090169943749473, -0.5877852522924734, 0.0],
        [0.4949747468305833, -0.4949747468305833, 1.0],
        [0.6913818384165964, -0.1095041255281616, 1.0],
        [0.6237045669318575, 0.3177933498176827, 1.0],
        [0.31779334981768276, 0.6237045669318574, 1.0],
        [-0.10950412552816156, 0.6913818384165964, 1.0],
        [-0.4949747468305832, 0.4949747468305833, 1.0],
        [-0.6913818384165963, 0.10950412552816167, 1.0],
        [-0.6237045669318575, -0.31779334981768265, 1.0],
        [-0.3177933498176828, -0.6237045669318574, 1.0],
        [0.10950412552816147, -0.6913818384165964, 1.0],
        [6.123233995736766e-17, -1.0, 2.0],
        [0.5877852522924731, -0.8090169943749475, 2.0],
        [0.9510565162951535, -0.3090169943749474, 2.0],
        [0.9510565162951535, 0.3090169943749474, 2.0],
        [0.5877852522924731, 0.8090169943749475, 2.0],
        [6.123233995736766e-17, 1.0, 2.0],
        [-0.587785252292473, 0.8090169943749475, 2.0],
        [-0.9510565162951535, 0.3090169943749475, 2.0],
        [-0.9510565162951536, -0.3090169943749473, 2.0],
        [-0.5877852522924732, -0.8090169943749473, 2.0],
    ];
    let n = 10;
    // The caps (fans), then per layer and side two triangles.
    let mut f: Vec<[usize; 3]> = (1..n - 1).map(|k| [n - 1, n - 1 - k, n - 2 - k]).collect();
    f.extend((1..n - 1).map(|k| [2 * n, 2 * n + k, 2 * n + k + 1]));
    for l in 0..2 {
        for i in 0..n {
            let (a, b) = (l * n + i, l * n + (i + 1) % n);
            f.push([a, b, a + n]);
            f.push([b, b + n, a + n]);
        }
    }
    (v, f)
}

/// The whole `-pMYQ` pipeline of TetGen 1.6.1 on a twisted decagonal prism of two layers (its lateral faces fold
/// inwards): boundary recovery adds 4 Steiner points in the volume and 2 in segments (and removes one of these),
/// `suppresssteinerpoints` moves the other one into the volume (`suppressbdrysteinerpoint`), removes one volume Steiner
/// point and smooths the others (`smoothpoint`), `smooth_vertices` moves them further (Laplacian smoothing with Lawson
/// flips), and `improve_mesh` repairs a flat tet by flips (with MSVC's shuffle). The result (34 vertices: the 30 input ones and 4 Steiner points; the tets in output order)
/// is TetGen 1.6.1's `tetgen -pMYQ` (FNV-1a hashes of its `.ele` rows and of the bits of its `.node` coordinates), with
/// both C libraries' shuffles.
#[test]
fn pmyq_matches_tetgen_161() {
    let (v, f) = twisted_prism();
    let fnv = |xs: &mut dyn Iterator<Item = u64>| xs.fold(0xcbf29ce484222325u64, |h, x| (h ^ x).wrapping_mul(0x100000001b3));
    for (shuffle, ntets, tethash, verthash) in [(tetgen_rs::Shuffle::Glibc, 87, 0x6796618fffc8b397u64, 0xaeed43cac278c584u64), (tetgen_rs::Shuffle::Msvc, 83, 0x3a0598b98e8f52b1, 0x6a05e7bc8704eecb)] {
        let m = tetrahedralize(&v, &f, &Options { shuffle, ..Options::default() }).expect("tetrahedralize");
        check(&v, &f, &m);
        assert_eq!((m.vertices.len(), m.tets.len()), (34, ntets), "{shuffle:?}");
        assert_eq!(fnv(&mut m.tets.iter().flatten().map(|&i| i as u64)), tethash, "tets, {shuffle:?}");
        assert_eq!(fnv(&mut m.vertices.iter().flatten().map(|x| x.to_bits())), verthash, "vertices, {shuffle:?}");
    }
}

/// Refinement of TetGen 1.6.1 (`tetgen -pq1.2/20a0.01L/1.2MYQ`) on the twisted prism of `pmyq_matches_tetgen_161`:
/// boundary recovery and Steiner point suppression as there, then field points (`-L/1.2`: one of 88 off-centres is
/// inserted, the round of 86 inserts none), then the refinement by radius-edge ratio 1.2, dihedral angle 20 degrees
/// and volume 0.01 (`delaunayrefinement`: two rounds of `repairbadtets`, most circumcentres rejected as they encroach
/// upon the boundary, which `-Y` keeps; the unsplit tets retried at their barycentres), smoothing and improvement. The
/// result is TetGen 1.6.1's (FNV-1a hashes of its `.ele` rows and of the bits of its `.node` coordinates), with both C
/// libraries' shuffles.
#[test]
fn pqa_matches_tetgen_161() {
    let (v, f) = twisted_prism();
    let fnv = |xs: &mut dyn Iterator<Item = u64>| xs.fold(0xcbf29ce484222325u64, |h, x| (h ^ x).wrapping_mul(0x100000001b3));
    for (shuffle, nverts, ntets, tethash, verthash) in [(tetgen_rs::Shuffle::Glibc, 41, 124, 0xe38c3e1b4a57fc09u64, 0xf333aa55b02ee6fau64), (tetgen_rs::Shuffle::Msvc, 39, 116, 0xee58110fffdfbd87, 0x5bca9932ce29098b)] {
        let options = Options { quality: Some(1.2), min_dihedral: 20.0, max_volume: Some(0.01), growth_ratio: 1.2, shuffle, ..Options::default() };
        let m = tetrahedralize(&v, &f, &options).expect("tetrahedralize");
        check(&v, &f, &m);
        assert_eq!((m.vertices.len(), m.tets.len()), (nverts, ntets), "{shuffle:?}");
        assert_eq!(fnv(&mut m.tets.iter().flatten().map(|&i| i as u64)), tethash, "tets, {shuffle:?}");
        assert_eq!(fnv(&mut m.vertices.iter().flatten().map(|x| x.to_bits())), verthash, "vertices, {shuffle:?}");
    }
}

/// FNV-1a over 64-bit words.
fn fnv(xs: &mut dyn Iterator<Item = u64>) -> u64 {
    xs.fold(0xcbf29ce484222325u64, |h, x| (h ^ x).wrapping_mul(0x100000001b3))
}

/// `example.poly` of TetGen's distribution (and of the TetGenTests set): two boxes, the upper one with a hole through
/// a facet (a facet of two polygons with a facet hole), two volume holes, two regions with volume bounds, point and
/// facet markers.
const EXAMPLE_POLY: &str = r#"28  3  0  1
1  0  0  0  1
2  2  0  0  1
3  2  2  0  1
4  0  2  0  1
5  0  0  4  9
6  2  0  4  9
7  2  2  3  9
8  0  2  3  9
9  0  0  5  2
10  2  0  5  2
11  2  2  5  2
12  0  2  5  2
13  0.25  0.25  0.5  4
14  1.75  0.25  0.5  4
15  1.75  1.5  0.5  4
16  0.25  1.5  0.5  4
17  0.25  0.25  1  4
18  1.75  0.25  1  4
19  1.75  1.5  1  4
20  0.25  1.5  1  4
21  0.25  0  2  4
22  1.75  0  2  4
23  1.75  1.5  2  4
24  0.25  1.5  2  4
25  0.25  0  2.5  4
26  1.75  0  2.5  4
27  1.75  1.5  2.5  4
28  0.25  1.5  2.5  4
23  1
1  0  1  # 1
4    1  2  3  4
1  0  9  # 2
4    5  6  7  8
2  1  3  # 3
4    1  2  6  5
4    21  22  26  25
1  1  0  2.25
1  0  3  # 4
4    2  3  7  6
1  0  3  # 5
4    3  4  8  7
1  0  3  # 6
4    4  1  5  8
1  0  2  # 7
4    9  10  11  12
1  0  3  # 8
4    9  10  6  5
1  0  3  # 9
4    10  11  7  6
1  0  3  # 10
4    11  12  8  7
1  0  3  # 11
4    12  9  5  8
1  0  4  # 12
4    13  14  15  16
1  0  4  # 13
4    17  18  19  20
1  0  4  # 14
4    13  14  18  17
1  0  4  # 15
4    14  15  19  18
1  0  4  # 16
4    15  16  20  19
1  0  4  # 17
4    16  13  17  20
1  0  4  # 18
4    21  22  23  24
1  0  4  # 19
4    25  26  27  28
1  0  4  # 20
4    21  22  26  25
1  0  4  # 21
4    22  23  27  26
1  0  4  # 22
4    23  24  28  27
1  0  4  # 23
4    24  21  25  28
2
1  1  0.4  2.25
2  1  0.4  0.75
2
1  1  0.25  0.1  10  0.001
2  1  0.5  4  20  0.01
"#;

/// TetGen 1.6.1's `tetgen -pqAaQ example.poly` (no `-Y`: the refinement splits segments and subfaces; `-A` region
/// attributes, `-a` region volumes; facet holes and volume holes), read by `Plc::load`: vertices (bits), point markers,
/// tets, tet attributes and boundary faces with markers, as FNV-1a hashes of TetGen's `.node`, `.ele` and `.face`
/// files, with both C libraries' shuffles.
#[test]
fn poly_regions_holes_pqaa_matches_tetgen_161() {
    let path = std::env::temp_dir().join(format!("tetgen-rs-test-{}-example.poly", std::process::id()));
    std::fs::write(&path, EXAMPLE_POLY).unwrap();
    let plc = Plc::load(&path).expect("load example.poly");
    let _ = std::fs::remove_file(&path);
    assert_eq!((plc.points.len(), plc.facets.len(), plc.holes.len(), plc.regions.len()), (28, 23, 2, 2));
    #[rustfmt::skip]
    let expected = [
        (tetgen_rs::Shuffle::Glibc, 4826, 23124, 4737, 0xe10ccd5bfd588036u64, 0x2cc63b5935e10703u64, 0xd871f308ed748635u64, 0x5da75428f375f4beu64, 0x4acda6f4db7610b2u64),
        (tetgen_rs::Shuffle::Msvc, 4866, 23223, 4794, 0x3bd97744757817b1, 0xb1a1b9e66800f28e, 0xf18f6f068bd2d5e7, 0x966a43b6974a9f74, 0x549e1dbbce10e704),
    ];
    for (shuffle, nv, nt, nf, verts, tets, tattr, faces, pmark) in expected {
        let options = Options { quality: Some(2.0), region_attributes: true, region_volumes: true, preserve_surface: false, no_merge: false, shuffle, ..Options::default() };
        let m = tetrahedralize_plc(&plc, &options).expect("tetrahedralize_plc");
        assert_eq!((m.vertices.len(), m.tets.len(), m.faces.len()), (nv, nt, nf), "{shuffle:?}");
        assert_eq!(fnv(&mut m.vertices.iter().flatten().map(|x| x.to_bits())), verts, "vertices, {shuffle:?}");
        assert_eq!(fnv(&mut m.tets.iter().flatten().map(|&i| i as u64)), tets, "tets, {shuffle:?}");
        assert_eq!(fnv(&mut m.tet_attributes.iter().map(|x| x.to_bits())), tattr, "tet attributes, {shuffle:?}");
        let face_words: Vec<u64> = m.faces.iter().flatten().map(|&i| i as u64).chain(m.face_markers.iter().map(|&k| k as i64 as u64)).collect();
        assert_eq!(fnv(&mut face_words.into_iter()), faces, "faces, {shuffle:?}");
        assert_eq!(fnv(&mut m.point_markers.as_ref().unwrap().iter().map(|&k| k as i64 as u64)), pmark, "point markers, {shuffle:?}");
    }
}

/// Refinement without `-Y` (`preserve_surface: false`) on the twisted prism of `pmyq_matches_tetgen_161`, through
/// `tetrahedralize`: TetGen 1.6.1's `tetgen -pqMQ` (segments and subfaces split by `repairencsegs`/`repairencfacs`,
/// encroaching circumcentres turned into boundary splits), vertices and tets as FNV-1a hashes of its output, with both
/// C libraries' shuffles. The boundary is the subdivided input surface.
#[test]
fn pq_without_y_matches_tetgen_161() {
    let (v, f) = twisted_prism();
    for (shuffle, nverts, ntets, verthash, tethash) in [(tetgen_rs::Shuffle::Glibc, 120, 398, 0xf695f414d0042421u64, 0xcc78736ef6d15434u64), (tetgen_rs::Shuffle::Msvc, 119, 387, 0x01cf8917378650f4, 0x214e9c2051cd7116)] {
        let options = Options { quality: Some(2.0), preserve_surface: false, shuffle, ..Options::default() };
        let m = tetrahedralize(&v, &f, &options).expect("tetrahedralize");
        assert_eq!((m.vertices.len(), m.tets.len()), (nverts, ntets), "{shuffle:?}");
        assert_eq!(fnv(&mut m.vertices.iter().flatten().map(|x| x.to_bits())), verthash, "vertices, {shuffle:?}");
        assert_eq!(fnv(&mut m.tets.iter().flatten().map(|&i| i as u64)), tethash, "tets, {shuffle:?}");
        // Steiner points on the boundary: the boundary faces cover the input triangles.
        assert!(m.boundary.len() > f.len());
    }
}

/// A twisted 12-gonal prism of two layers on which TetGen 1.6.1 leaves a
/// Steiner point on an input segment, with both shuffles. With the default `-YY` (`strict_surface`) the run stops
/// (`Error::Tetgen(200)`); with `-Y` alone (`strict_surface: false`) it returns a valid mesh: the input vertices first
/// and unchanged, positive tets, the boundary the subdivided input surface.
#[test]
fn strict_surface_decides_boundary_steiner_points() {
    let v: Vec<[f64; 3]> = vec![
        [1.0, 0.0, 0.0],
        [0.8660254037844387, 0.49999999999999994, 0.0],
        [0.5000000000000001, 0.8660254037844386, 0.0],
        [6.123233995736766e-17, 1.0, 0.0],
        [-0.4999999999999998, 0.8660254037844387, 0.0],
        [-0.8660254037844387, 0.49999999999999994, 0.0],
        [-1.0, 1.2246467991473532e-16, 0.0],
        [-0.8660254037844388, -0.4999999999999997, 0.0],
        [-0.5000000000000004, -0.8660254037844385, 0.0],
        [-1.8369701987210297e-16, -1.0, 0.0],
        [0.5000000000000001, -0.8660254037844386, 0.0],
        [0.8660254037844384, -0.5000000000000004, 0.0],
        [0.7071067811865476, -0.7071067811865476, 1.0],
        [0.9659258262890683, -0.2588190451025208, 1.0],
        [0.9659258262890683, 0.2588190451025207, 1.0],
        [0.7071067811865476, 0.7071067811865476, 1.0],
        [0.25881904510252096, 0.9659258262890682, 1.0],
        [-0.25881904510252085, 0.9659258262890683, 1.0],
        [-0.7071067811865475, 0.7071067811865476, 1.0],
        [-0.9659258262890682, 0.258819045102521, 1.0],
        [-0.9659258262890684, -0.25881904510252035, 1.0],
        [-0.7071067811865477, -0.7071067811865475, 1.0],
        [-0.25881904510252063, -0.9659258262890683, 1.0],
        [0.2588190451025203, -0.9659258262890684, 1.0],
        [6.123233995736766e-17, -1.0, 2.0],
        [0.4999999999999999, -0.8660254037844387, 2.0],
        [0.8660254037844386, -0.5, 2.0],
        [1.0, 0.0, 2.0],
        [0.8660254037844387, 0.49999999999999983, 2.0],
        [0.4999999999999999, 0.8660254037844387, 2.0],
        [6.123233995736766e-17, 1.0, 2.0],
        [-0.4999999999999998, 0.8660254037844387, 2.0],
        [-0.8660254037844385, 0.5000000000000003, 2.0],
        [-1.0, 1.2246467991473532e-16, 2.0],
        [-0.8660254037844386, -0.5000000000000001, 2.0],
        [-0.5000000000000004, -0.8660254037844385, 2.0],
    ];
    let f: Vec<[usize; 3]> = vec![
        [11, 10, 9],
        [11, 9, 8],
        [11, 8, 7],
        [11, 7, 6],
        [11, 6, 5],
        [11, 5, 4],
        [11, 4, 3],
        [11, 3, 2],
        [11, 2, 1],
        [11, 1, 0],
        [24, 25, 26],
        [24, 26, 27],
        [24, 27, 28],
        [24, 28, 29],
        [24, 29, 30],
        [24, 30, 31],
        [24, 31, 32],
        [24, 32, 33],
        [24, 33, 34],
        [24, 34, 35],
        [0, 1, 12],
        [1, 13, 12],
        [1, 2, 13],
        [2, 14, 13],
        [2, 3, 14],
        [3, 15, 14],
        [3, 4, 15],
        [4, 16, 15],
        [4, 5, 16],
        [5, 17, 16],
        [5, 6, 17],
        [6, 18, 17],
        [6, 7, 18],
        [7, 19, 18],
        [7, 8, 19],
        [8, 20, 19],
        [8, 9, 20],
        [9, 21, 20],
        [9, 10, 21],
        [10, 22, 21],
        [10, 11, 22],
        [11, 23, 22],
        [11, 0, 23],
        [0, 12, 23],
        [12, 13, 24],
        [13, 25, 24],
        [13, 14, 25],
        [14, 26, 25],
        [14, 15, 26],
        [15, 27, 26],
        [15, 16, 27],
        [16, 28, 27],
        [16, 17, 28],
        [17, 29, 28],
        [17, 18, 29],
        [18, 30, 29],
        [18, 19, 30],
        [19, 31, 30],
        [19, 20, 31],
        [20, 32, 31],
        [20, 21, 32],
        [21, 33, 32],
        [21, 22, 33],
        [22, 34, 33],
        [22, 23, 34],
        [23, 35, 34],
        [23, 12, 35],
        [12, 24, 35],
    ];
    for shuffle in [tetgen_rs::Shuffle::Glibc, tetgen_rs::Shuffle::Msvc] {
        let exact = tetrahedralize(&v, &f, &Options { shuffle, ..Options::default() });
        assert!(matches!(exact, Err(tetgen_rs::Error::Tetgen(200))), "{shuffle:?}: {exact:?}");
        let m = tetrahedralize(&v, &f, &Options { shuffle, strict_surface: false, ..Options::default() }).expect("strict_surface: false");
        assert_eq!(&m.vertices[..v.len()], &v[..]);
        assert!(m.boundary.len() > f.len());
    }
}

/// Two overlapping cubes intersect each other: TetGen stops with exit code 3 (an error, not a panic).
#[test]
fn self_intersection_is_an_error() {
    let (mut v, mut f) = cube();
    let n = v.len();
    v.extend(cube().0.iter().map(|p| [p[0] + 0.5, p[1] + 0.25, p[2] + 0.125]));
    f.extend(cube().1.iter().map(|t| [t[0] + n, t[1] + n, t[2] + n]));
    let r = tetrahedralize(&v, &f, &Options::default());
    assert!(matches!(r, Err(tetgen_rs::Error::Tetgen(3))), "{r:?}");
}
