//! An unofficial Rust port of TetGen 1.6.1 by Hang Si (WIAS Berlin): tetrahedralization of a piecewise linear complex
//! ([`tetrahedralize_plc`], with TetGen's file readers in [`Plc::load`]) or of the solid bounded by a closed triangle
//! surface ([`tetrahedralize`]), as `tetgen -p` does with the switches of [`Options`] (by default `-pMYYQ`).
//!
//! This is a translation of TetGen's source code, function by function; each function keeps the
//! name of its C++ original. Licensed under the GNU Affero General Public License v3 or later,
//! like TetGen. See `README.md` for an overview.

#![allow(clippy::needless_range_loop, clippy::collapsible_if, clippy::collapsible_else_if)]
// TetGen's own dead stores are kept, so that the code follows the C++ line by line.
#![allow(unused_assignments)]

pub mod mesh;
pub mod plc;
pub mod predicates;

mod io;

mod delaunay;
mod flip;
mod geom;
mod improve;
mod insert;
mod optimize;
mod recover;
mod refine;
mod split;
mod suppress;
mod surface;

/// The Fx hash (rustc's): fast for the integer keys of the input and output checks, where SipHash showed in profiles.
/// No map's iteration order reaches a result (it was random with SipHash's random keys).
#[derive(Default, Clone, Copy)]
struct FxHasher(u64);

impl std::hash::Hasher for FxHasher {
    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        for c in bytes.chunks(8) {
            let mut w = [0u8; 8];
            w[..c.len()].copy_from_slice(c);
            self.write_u64(u64::from_le_bytes(w));
        }
    }
    #[inline]
    fn write_u64(&mut self, i: u64) {
        self.0 = (self.0.rotate_left(5) ^ i).wrapping_mul(0x51_7c_c1_b7_27_22_0a_95);
    }
    #[inline]
    fn write_u32(&mut self, i: u32) {
        self.write_u64(i as u64);
    }
    #[inline]
    fn write_usize(&mut self, i: usize) {
        self.write_u64(i as u64);
    }
    #[inline]
    fn finish(&self) -> u64 {
        // As rustc-hash 2: the well-mixed high bits to the low ones that pick the bucket (float bits of round
        // coordinates end in zeros).
        self.0.rotate_left(26)
    }
}

type FxBuild = std::hash::BuildHasherDefault<FxHasher>;
type FxHashMap<K, V> = std::collections::HashMap<K, V, FxBuild>;
type FxHashSet<K> = std::collections::HashSet<K, FxBuild>;

use mesh::*;
pub use plc::{Plc, PlcFacet, Region, SubdomainFacet};

/// Options of [`tetrahedralize`]. The defaults are `-pMYYQ`; each field names the TetGen 1.6.1 switch it sets and
/// TetGen 1.6.1's default.
#[derive(Clone, Debug)]
pub struct Options {
    /// `-q<ratio>`: Delaunay refinement (Steiner points inside the solid, and without `-Y` on the boundary) until no
    /// tet has a radius-edge ratio above `ratio` (`minratio`; TetGen's default for a bare `-q` is 2.0), nor a dihedral
    /// angle below [`min_dihedral`](Self::min_dihedral), nor a volume above [`max_volume`](Self::max_volume), as far as
    /// TetGen gets there. `None`: no `-q` (but [`max_volume`](Self::max_volume) turns the refinement on, with ratio 2.0,
    /// as `-a` does in TetGen).
    pub quality: Option<f64>,
    /// `-q/<angle>`: with refinement, also split tets with a dihedral angle below this many degrees (`mindihedral`;
    /// TetGen 1.6.1's default 3.5, 0 turns the test off).
    pub min_dihedral: f64,
    /// `-q//<angle>`: an input vertex encroaches upon a segment if it sees it at an angle above this many degrees
    /// (`segment_enc_angle`, default 90). TetGen uses it only when it splits segments, i.e. without `-Y`
    /// ([`preserve_surface`](Self::preserve_surface) off); with `-Y` no effect.
    pub segment_enc_angle: f64,
    /// `-q///<angle>`: the dihedral angle above which an input vertex encroaches upon a subface (`facet_enc_dihed_angle`,
    /// default 90). Like [`segment_enc_angle`](Self::segment_enc_angle), used only when TetGen splits subfaces (without
    /// `-Y`).
    pub facet_enc_dihed_angle: f64,
    /// `-a<volume>`: with refinement, also split tets larger than this volume (`maxvolume`; turns the refinement on).
    pub max_volume: Option<f64>,
    /// `-L<length>`: do not insert a Steiner point (in the boundary recovery, the refinement, ...) that would make an
    /// edge shorter than this (`min_edge_length`, default 0: off; negative values count as 0).
    pub min_edge_length: f64,
    /// `-L/<ratio>`: any value above 0 makes the refinement start by inserting "field points" (`growth_ratio`, default
    /// 0: off; TetGen 1.6.1's `insert_field_points`): rounds of the off-centres of all tets whose radius-edge ratio
    /// exceeds the `-q` bound, rejecting those that would make an edge shorter than 0.9 times the bound times the
    /// tet's shortest edge. The value itself is not used. Only with refinement.
    pub growth_ratio: f64,
    /// `-K`: no mesh coarsening during refinement (`nocoarsen`). TetGen 1.6.1 reads it only for `-R` and `-m`, which
    /// are not ported: no effect.
    pub no_coarsen: bool,
    /// `-O<level>`: the highest flip level of the mesh improvement, 0 to 9 (`opt_max_flip_level`, TetGen 1.6.1's
    /// default 3).
    pub optlevel: i32,
    /// `-O/<scheme>`: `opt_scheme`, 0 to 7 (default 7). TetGen 1.6.1 parses it and does not use it: no effect.
    pub opt_scheme: i32,
    /// `-O//<n>`: the number of rounds of the mesh improvement (`opt_iterations`, default 3).
    pub opt_iterations: i32,
    /// `-o/<angle>`: the mesh improvement repairs tets with a dihedral angle above this many degrees
    /// (`optmaxdihedral`, default 177). Without refinement TetGen replaces 177 (also an explicit `-o/177`) by 179.9.
    pub opt_max_dihedral: f64,
    /// `-o//<ratio>`: ... and tets with an aspect ratio above this (`opt_max_asp_ratio`, default 1000).
    pub opt_max_asp_ratio: f64,
    /// `-o///<ratio>`: the edge ratio above which the mesh improvement treats a bad tet as one with a short edge
    /// (`opt_max_edge_ratio`, default 100).
    pub opt_max_edge_ratio: f64,
    /// `-o2`: second-order tets (`order` 2, default 1): a vertex at the midpoint of every edge, after all other
    /// vertices, listed per tet in [`TetMesh::edge_nodes`].
    pub second_order: bool,
    /// `-V`: TetGen's verbosity (messages go to stderr).
    pub verbose: i32,
    /// `-p/<angle>`: in TetGen 1.5.1, two input triangles that share an edge and meet at a dihedral angle below this
    /// many degrees counted as a self-intersection (default 0.1). TetGen 1.6.1 parses `-p/<angle>` and ignores it (it
    /// detects self-intersections while recovering the boundary instead), and so does the port: this option has no
    /// effect.
    pub fold_tolerance: f64,
    /// `-Y` (default `true`): keep the boundary, i.e. do not split segments or subfaces (`nobisect`). TetGen still
    /// adds Steiner points on the boundary where it cannot recover a segment or facet otherwise, and removes them
    /// again where it can (the Steiner point suppression); the refinement (`-q`) then rejects points that would
    /// encroach upon the boundary. `false` (TetGen without `-Y`): the refinement splits encroached segments and
    /// subfaces (and, with [`no_merge`](Self::no_merge) off, coplanar facets are merged first, `mergefacets`), so
    /// the boundary gets Steiner points.
    pub preserve_surface: bool,
    /// `-YY` (default `true`): with [`preserve_surface`](Self::preserve_surface), stop with
    /// [`Error::Tetgen(200)`](Error::Tetgen) if Steiner points remain on the boundary after their suppression
    /// (`nobisect` 2; TetGen prints "Boundary contains Steiner points (-YY option). Program stopped."), and check that
    /// none is left at the end ([`Error::Inconsistent`]): the boundary is exactly the input surface. `false` (`-Y`
    /// alone): accept Steiner points on the boundary (on input edges or inside input triangles) where TetGen cannot
    /// recover or keep the input surface without them, as TetGen does; [`TetMesh::boundary`] says which input
    /// triangle each boundary face lies in.
    pub strict_surface: bool,
    /// `-Y/<level>`: the Steiner point suppression after boundary recovery (`supsteiner_level`, default 2): 0 none,
    /// 1 remove boundary Steiner points, 2 also try harder (TetGen 1.6.1's `suppresssteinerpoints`).
    pub steiner_suppression: i32,
    /// `-Y//<algo>`: how boundary recovery adds Steiner points (`addsteiner_algo`, default 1; 2: TetGen's other
    /// choice of the point on a missing segment).
    pub steiner_algorithm: i32,
    /// `-M` (default `true`): do not merge coplanar facets (`nomergefacet`, `nomergevertex`). `false`: TetGen's
    /// `mergefacets` removes the segments between two adjacent facets with the same marker that meet at a dihedral
    /// angle above [`facet_separate_angle`](Self::facet_separate_angle), and ridges at small angles. Only without
    /// `-Y` ([`preserve_surface`](Self::preserve_surface) `false`).
    pub no_merge: bool,
    /// `-p<angle>`: the dihedral angle above which two facets count as coplanar for `mergefacets`
    /// (`facet_separate_ang_tol`, default 179.9).
    pub facet_separate_angle: f64,
    /// `-A`: assign a region attribute to every tet (`regionattrib`): the attribute of the [`Region`] whose point lies
    /// in its subdomain (the subdomains are bounded by facets), or for subdomains without a region point, numbers
    /// counting up from one more than the largest region attribute; see [`TetMesh::tet_attributes`].
    pub region_attributes: bool,
    /// `-A2`: remove the interior subdomains (those not touching the convex hull) as holes
    /// (`convert_interior_subdomains_to_holes`).
    pub interior_holes: bool,
    /// `-a` without a number: the refinement also splits tets larger than the `max_volume` of their [`Region`]
    /// (`varvolume`; turns the refinement on, as `-a` does). Combine with [`region_attributes`](Self::region_attributes)
    /// (`-A`), as TetGen assigns the region volumes only while spreading the region attributes.
    pub region_volumes: bool,
    /// `-S<n>`: at most this many Steiner points in the refinement (`steinerleft`, default `None`: no limit). TetGen
    /// reads it only in `delaunayrefinement`: it bounds a refinement that would not end (as on some inputs without
    /// `-Y`), where TetGen and the port run until stopped.
    pub max_steiner_points: Option<i32>,
    /// The C library whose `rand()` shuffles the points before they are inserted (TetGen calls `srand`/`rand`, so
    /// TetGen itself gives different meshes on Linux and on Windows). The port gives
    /// the same mesh on every platform: that of TetGen built with glibc (the default) or with the Microsoft CRT.
    pub shuffle: Shuffle,
    /// Not in TetGen (default `false`: exactly TetGen 1.6.1). Where TetGen 1.6.1 cannot split a missing segment
    /// during boundary recovery and then aborts with [`Error::Tetgen(2)`](Error::Tetgen), mesh again, splitting such
    /// segments at their midpoints as TetGen 1.5.1 does. The result equals TetGen 1.6.1's wherever 1.6.1 succeeds.
    /// TetGen 1.6.1 can fail this way, for example, on an input edge in a flat, cocircular quad on the convex hull.
    pub midpoint_fallback: bool,
}

/// The `rand()` of [`Options::shuffle`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Shuffle {
    /// glibc's (TetGen built on Linux).
    #[default]
    Glibc,
    /// The Microsoft C runtime's (TetGen built on Windows with MSVC).
    Msvc,
}

impl Default for Options {
    fn default() -> Self {
        Self {
            quality: None,
            min_dihedral: 3.5,
            segment_enc_angle: 90.0,
            facet_enc_dihed_angle: 90.0,
            max_volume: None,
            min_edge_length: 0.0,
            growth_ratio: 0.0,
            no_coarsen: false,
            optlevel: 3,
            opt_scheme: 7,
            opt_iterations: 3,
            opt_max_dihedral: 177.0,
            opt_max_asp_ratio: 1000.0,
            opt_max_edge_ratio: 100.0,
            second_order: false,
            verbose: 0,
            fold_tolerance: 0.1,
            preserve_surface: true,
            strict_surface: true,
            steiner_suppression: 2,
            steiner_algorithm: 1,
            no_merge: true,
            facet_separate_angle: 179.9,
            region_attributes: false,
            interior_holes: false,
            region_volumes: false,
            max_steiner_points: None,
            shuffle: Shuffle::Glibc,
            midpoint_fallback: false,
        }
    }
}

/// A tetrahedral mesh: the input vertices first (same order), then Steiner points.
#[derive(Clone, Debug, Default)]
pub struct TetMesh {
    pub vertices: Vec<[f64; 3]>,
    /// Positively oriented tets: `(b - a) x (c - a) . (d - a) > 0` for `[a, b, c, d]`.
    pub tets: Vec<[usize; 4]>,
    /// With [`Options::second_order`] (`-o2`), per tet `[a, b, c, d]` the vertices at the midpoints of its edges `dc`,
    /// `da`, `ba`, `bc`, `bd`, `ac` (TetGen's order, columns 5 to 10 of its `.ele` file); otherwise empty.
    pub edge_nodes: Vec<[usize; 6]>,
    /// The boundary faces, oriented like the input triangle they lie in, with that triangle's index. Without
    /// boundary Steiner points these are exactly the input triangles. (Only from [`tetrahedralize`]; empty from
    /// [`tetrahedralize_plc`], see [`faces`](Self::faces).)
    pub boundary: Vec<([usize; 3], usize)>,
    /// The vertex markers, as TetGen writes them to its `.node` file (`outnodes`), if the input points have markers
    /// ([`Plc::point_markers`]): an input vertex keeps its marker, a Steiner point on a segment or facet gets the
    /// marker of that segment or subface, other Steiner points 0.
    pub point_markers: Option<Vec<i32>>,
    /// The number of attributes per vertex ([`Plc::num_point_attributes`]).
    pub num_point_attributes: usize,
    /// The vertex attributes, `num_point_attributes` per vertex (input vertices keep theirs; Steiner points get 0, and
    /// with `-o2` the edge vertices the mean of the edge's ends).
    pub point_attributes: Vec<f64>,
    /// The number of attributes per tet: 1 with [`Options::region_attributes`] (`-A`), else 0.
    pub num_tet_attributes: usize,
    /// The tet attributes (TetGen's `.ele` columns after the vertices), `num_tet_attributes` per tet: with `-A` the
    /// region attribute.
    pub tet_attributes: Vec<f64>,
    /// The boundary faces (subfaces) as TetGen writes them to its `.face` file (`outsubfaces`): in TetGen's order,
    /// each oriented so that its normal points into an adjacent tet (right-hand rule), with [`face_markers`](Self::face_markers).
    pub faces: Vec<[usize; 3]>,
    /// The marker of each face of [`faces`](Self::faces): the marker of the facet it lies in (-1 for facets without
    /// a marker).
    pub face_markers: Vec<i32>,
    /// The segments (subsegments) as TetGen writes them to its `.edge` file (`outsubsegments`), with [`edge_markers`](Self::edge_markers).
    pub edges: Vec<[usize; 2]>,
    /// The marker of each segment of [`edges`](Self::edges): its input edge's marker, or 1 where that would be 0
    /// (segments of facet boundaries have the marker -1).
    pub edge_markers: Vec<i32>,
}

/// Why tetrahedralization failed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Error {
    /// The input is empty or has an invalid index or a non-finite coordinate.
    InvalidInput(String),
    /// TetGen stopped with this exit code (`terminatetetgen`): 1 out of memory, 2 internal error,
    /// 3 self-intersection, 4 very small input feature, 5 very close facets, 10 input error.
    Tetgen(i32),
    /// The input contains duplicated or unused vertices, so the output numbering would differ.
    DuplicateOrUnusedVertices,
    /// TetGen finished, but its boundary is not exactly the input triangles (a boundary Steiner
    /// point could not be suppressed) or a tet is not positively oriented.
    Inconsistent(String),
    /// The port panicked (a bug of the port, or an index TetGen would read out of bounds); a panic never unwinds into
    /// the caller.
    Panic(String),
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Error::InvalidInput(s) => write!(f, "invalid input: {s}"),
            Error::Tetgen(1) => write!(f, "TetGen: out of memory"),
            Error::Tetgen(2) => write!(f, "TetGen: internal error"),
            Error::Tetgen(3) => write!(f, "TetGen: a self-intersection was detected"),
            Error::Tetgen(4) => write!(f, "TetGen: a very small input feature size was detected"),
            Error::Tetgen(5) => write!(f, "TetGen: two very close input facets were detected"),
            Error::Tetgen(10) => write!(f, "TetGen: an input error was detected"),
            Error::Tetgen(c) => write!(f, "TetGen stopped with code {c}"),
            Error::DuplicateOrUnusedVertices => {
                write!(f, "the input has duplicated or unused vertices")
            }
            Error::Inconsistent(s) => write!(f, "inconsistent result: {s}"),
            Error::Panic(s) => write!(f, "tetgen-rs panicked: {s}"),
        }
    }
}

impl std::error::Error for Error {}

/// The switches of `tetgen -p` plus the options (by default `-pMYYQ`), for input of type `object`.
fn behavior(options: &Options, object: ObjectType) -> Behavior {
    let mut b = Behavior { plc: 1, quiet: 1, object, ..Behavior::default() };
    // -p#: facet_separate_ang_tol. (`fold_tolerance` is `-p/#`, which TetGen 1.6.1 parses and ignores.)
    b.facet_separate_ang_tol = options.facet_separate_angle;
    // -M
    if options.no_merge {
        b.nomergefacet = 1;
        b.nomergevertex = 1;
    }
    // -Y, -YY, -Y/#, -Y//#
    if options.preserve_surface {
        b.nobisect = if options.strict_surface { 2 } else { 1 };
    }
    b.supsteiner_level = options.steiner_suppression;
    b.addsteiner_algo = options.steiner_algorithm;
    // -A, -A2
    if options.region_attributes {
        b.regionattrib = 1;
    }
    if options.interior_holes {
        b.convert_interior_subdomains_to_holes = 1;
    }
    // -a (without a number)
    if options.region_volumes {
        b.varvolume = 1;
    }
    b.verbose = options.verbose;
    b.msvc_rand = (options.shuffle == Shuffle::Msvc) as i32;
    if b.verbose > 0 {
        b.quiet = 0;
    }
    // -q#/#/#/#
    if let Some(q) = options.quality {
        b.quality = 1;
        b.minratio = q;
    }
    b.mindihedral = options.min_dihedral;
    b.segment_enc_angle = options.segment_enc_angle;
    b.facet_enc_dihed_angle = options.facet_enc_dihed_angle;
    // -a#
    if let Some(v) = options.max_volume {
        b.fixedvolume = 1;
        b.maxvolume = v;
        b.maxvolume_length = v.powf(1. / 3.) / 3.;
    }
    // -S#
    if let Some(n) = options.max_steiner_points {
        b.steinerleft = n;
    }
    // -L#/#
    b.min_edge_length = options.min_edge_length;
    if b.min_edge_length < 0.0 {
        b.min_edge_length = 0.0; // no use.
    }
    b.growth_ratio = options.growth_ratio;
    // -K
    b.nocoarsen = options.no_coarsen as i32;
    // -O#/#/#
    b.opt_max_flip_level = options.optlevel;
    b.opt_scheme = options.opt_scheme;
    b.opt_iterations = options.opt_iterations;
    // -o/#/#/#
    b.optmaxdihedral = options.opt_max_dihedral;
    b.opt_max_asp_ratio = options.opt_max_asp_ratio;
    b.opt_max_edge_ratio = options.opt_max_edge_ratio;
    // -o2
    if options.second_order {
        b.order = 2;
    }
    // Post-processing of tetgenbehavior::parse_commandline() (1.6.1).
    // If '-a' or '-aa' is in use, enable '-q' option too.
    if b.fixedvolume != 0 || b.varvolume != 0 {
        if b.quality == 0 {
            b.quality = 1;
            if b.plc == 0 && b.refine == 0 {
                b.plc = 1; // enable -p.
            }
        }
    }
    if b.quality == 0 {
        // If no user-specified dihedral angle bound. Use default ones.
        if b.optmaxdihedral == 177.0 {
            // set by -o/#
            b.optmaxdihedral = 179.9;
        }
    }
    if b.quiet > 0 {
        b.verbose = 0; // No printf output during the execution.
    }
    b
}

/// The input as TetGen reads it from a `.smesh` file: the points, and one facet (with one polygon)
/// per triangle, all with marker 0.
fn tetgenio(positions: &[[f64; 3]], triangles: &[[usize; 3]]) -> TetgenIo {
    let holelist: Vec<f64> = cavities(positions, triangles).into_iter().flatten().collect();
    TetgenIo { firstnumber: 0, mesh_dim: 3, numberofpoints: positions.len() as i32, pointlist: positions.iter().flatten().copied().collect(), numberoffacets: triangles.len() as i32, facetlist: triangles.iter().map(|t| Facet { polygonlist: vec![Polygon { vertexlist: t.iter().map(|&i| i as i32).collect() }], holelist: Vec::new() }).collect(), facetmarkerlist: Some(vec![0; triangles.len()]), numberofholes: (holelist.len() / 3) as i32, holelist, ..TetgenIo::default() }
}

/// A point inside every cavity of the solid (for TetGen's hole list, without which it fills them): per shell of the
/// surface (its triangles connected by edges) that is turned inside out (negative volume) and lies inside another
/// shell, a point just inside it, in front of its largest triangle.
fn cavities(positions: &[[f64; 3]], triangles: &[[usize; 3]]) -> Vec<[f64; 3]> {
    let sub = |a: [f64; 3], b: [f64; 3]| [a[0] - b[0], a[1] - b[1], a[2] - b[2]];
    let cross = |a: [f64; 3], b: [f64; 3]| [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
    let dot = |a: [f64; 3], b: [f64; 3]| a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
    let corners = |t: usize| triangles[t].map(|i| positions[i]);
    // Shells: triangles joined across shared edges.
    let mut parent: Vec<usize> = (0..triangles.len()).collect();
    fn find(parent: &mut [usize], mut x: usize) -> usize {
        while parent[x] != x {
            parent[x] = parent[parent[x]];
            x = parent[x];
        }
        x
    }
    let mut edges: FxHashMap<(usize, usize), usize> = FxHashMap::default();
    for (t, tri) in triangles.iter().enumerate() {
        for k in 0..3 {
            let (a, b) = (tri[k], tri[(k + 1) % 3]);
            if let Some(&u) = edges.get(&(a.min(b), a.max(b))) {
                let (ru, rt) = (find(&mut parent, u), find(&mut parent, t));
                parent[ru] = rt;
            } else {
                edges.insert((a.min(b), a.max(b)), t);
            }
        }
    }
    let shell: Vec<usize> = (0..triangles.len()).map(|t| find(&mut parent, t)).collect();
    // The ray parameter where `origin + s * direction` meets triangle `t`.
    let hit = |t: usize, origin: [f64; 3], direction: [f64; 3]| -> Option<f64> {
        let [a, b, c] = corners(t);
        let (e1, e2) = (sub(b, a), sub(c, a));
        let p = cross(direction, e2);
        let det = dot(e1, p);
        if det.abs() < 1e-300 {
            return None;
        }
        let q = sub(origin, a);
        let (u, v) = (dot(q, p) / det, dot(direction, cross(q, e1)) / det);
        (u >= 0. && v >= 0. && u + v <= 1.).then(|| dot(e2, cross(q, e1)) / det)
    };
    let mut volume: std::collections::BTreeMap<usize, f64> = std::collections::BTreeMap::new();
    let mut largest: std::collections::BTreeMap<usize, (f64, usize)> = std::collections::BTreeMap::new();
    for t in 0..triangles.len() {
        let [a, b, c] = corners(t);
        *volume.entry(shell[t]).or_default() += dot(a, cross(b, c));
        let area = dot(cross(sub(b, a), sub(c, a)), cross(sub(b, a), sub(c, a)));
        let entry = largest.entry(shell[t]).or_insert((-1., t));
        if area > entry.0 {
            *entry = (area, t);
        }
    }
    let mut holes = vec![];
    for (&s, &v) in &volume {
        if v >= 0. || volume.len() < 2 {
            continue;
        }
        // In front of the largest triangle (its normal points away from the solid, into the cavity), halfway to the
        // nearest other triangle.
        let t = largest[&s].1;
        let [a, b, c] = corners(t);
        let centre = [0, 1, 2].map(|i| (a[i] + b[i] + c[i]) / 3.);
        let normal = cross(sub(b, a), sub(c, a));
        let nearest = (0..triangles.len()).filter(|&u| u != t).filter_map(|u| hit(u, centre, normal)).filter(|&d| d > 0.).fold(f64::INFINITY, f64::min);
        if !nearest.is_finite() {
            continue;
        }
        let point = [0, 1, 2].map(|i| centre[i] + 0.5 * nearest * normal[i]);
        // A cavity if the other shells enclose it (an odd number of them in front, along some direction).
        let direction = [0.5774, 0.6181, 0.5331];
        let crossings = (0..triangles.len()).filter(|&u| shell[u] != s).filter(|&u| hit(u, point, direction).is_some_and(|d| d > 0.)).count();
        if crossings % 2 == 1 {
            holes.push(point);
        }
    }
    holes
}

/// The stack of the meshing thread (address space only; pages are committed as used).
const STACK_SIZE: usize = 1 << 30;

/// The text of a panic payload.
fn panic_message(payload: &(dyn std::any::Any + Send)) -> String {
    if let Some(s) = payload.downcast_ref::<&str>() {
        s.to_string()
    } else if let Some(s) = payload.downcast_ref::<String>() {
        s.clone()
    } else {
        "unknown panic".into()
    }
}

/// Runs `f` on the mesh on a thread with a large stack (TetGen recurses deeply on some inputs; it is used to
/// Linux's 8 MB main stack). `terminatetetgen(k)` becomes `Error::Tetgen(k)`, any other panic `Error::Panic`.
fn run_mesh(m: &mut TetgenMesh, f: impl FnOnce(&mut TetgenMesh) + Send) -> Result<(), Error> {
    let run = std::thread::scope(|scope| match std::thread::Builder::new().name("tetgen".into()).stack_size(STACK_SIZE).spawn_scoped(scope, || std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| f(m)))) {
        Ok(handle) => handle.join().map_err(|p| Error::Panic(panic_message(p.as_ref()))),
        Err(e) => Err(Error::Panic(format!("cannot start the TetGen thread: {e}"))),
    });
    match run {
        Ok(Ok(())) => Ok(()),
        Ok(Err(payload)) => match payload.downcast::<Terminate>() {
            Ok(t) => Err(Error::Tetgen(t.0)),
            Err(other) => Err(Error::Panic(panic_message(other.as_ref()))),
        },
        Err(e) => Err(e),
    }
}

/// Meshes as TetGen 1.6.1 does. With `midpoint_fallback` ([`Options::midpoint_fallback`]), where 1.6.1 cannot split
/// a missing segment and then aborts (with an internal error), meshes again, splitting such segments at their
/// midpoints as TetGen 1.5.1 does (`midpoint_splits`): the output equals TetGen 1.6.1's wherever 1.6.1 succeeds.
fn run_tetgen(new: impl Fn() -> TetgenMesh, midpoint_fallback: bool) -> Result<TetgenMesh, Error> {
    let mut m = new();
    match run_mesh(&mut m, |m| m.run()) {
        Err(Error::Tetgen(2)) if midpoint_fallback && m.segment_split_failed => {
            if m.b.verbose != 0 {
                eprintln!("TetGen 1.6.1 could not split a missing segment. Meshing again, splitting it at its midpoint (TetGen 1.5.1).");
            }
            drop(m);
            let mut m = new();
            m.midpoint_splits = true;
            run_mesh(&mut m, |m| m.run())?;
            Ok(m)
        }
        Err(e) => Err(e),
        Ok(()) => Ok(m),
    }
}

/// Runs `run`, with a panic turned into [`Error::Panic`].
fn guarded(run: impl FnOnce() -> Result<TetMesh, Error>) -> Result<TetMesh, Error> {
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(run)).unwrap_or_else(|p| Err(Error::Panic(panic_message(p.as_ref()))))
}

/// Tetrahedralizes the solid bounded by the closed surface `triangles` as `tetgen -pMYYQ` does, with the switches
/// that `options` sets.
pub fn tetrahedralize(positions: &[[f64; 3]], triangles: &[[usize; 3]], options: &Options) -> Result<TetMesh, Error> {
    guarded(|| tetrahedralize_with(positions, triangles, options))
}

fn tetrahedralize_with(positions: &[[f64; 3]], triangles: &[[usize; 3]], options: &Options) -> Result<TetMesh, Error> {
    if positions.is_empty() || triangles.is_empty() {
        return Err(Error::InvalidInput("empty mesh".into()));
    }
    if positions.iter().flatten().any(|x| !x.is_finite()) {
        return Err(Error::InvalidInput("non-finite coordinate".into()));
    }
    if triangles.iter().flatten().any(|&i| i >= positions.len()) {
        return Err(Error::InvalidInput("triangle index out of range".into()));
    }
    if positions.len() >= (1 << 27) {
        return Err(Error::InvalidInput("too many vertices".into()));
    }
    // (TetGen would drop these, renumbering the vertices: unused ones, and exact copies of earlier ones.)
    let mut used = vec![false; positions.len()];
    triangles.iter().flatten().for_each(|&i| used[i] = true);
    let mut seen = FxHashSet::with_capacity_and_hasher(positions.len(), FxBuild::default());
    if used.contains(&false) || !positions.iter().all(|p| seen.insert(p.map(|x| (x + 0.0).to_bits()))) {
        return Err(Error::DuplicateOrUnusedVertices);
    }
    if !options.preserve_surface && !options.no_merge {
        return Err(Error::InvalidInput("merging facets (no_merge off) needs tetrahedralize_plc".into()));
    }
    let b = behavior(options, ObjectType::Off);
    let mut m = run_tetgen(|| TetgenMesh::new(tetgenio(positions, triangles), b.clone()), options.midpoint_fallback)?;
    let mesh = m.output(positions.len(), true)?;
    check(&mesh, positions, triangles, !options.strict_surface || !options.preserve_surface)?;
    Ok(mesh)
}

/// Tetrahedralizes a piecewise linear complex as `tetgen -p` does with the switches that `options` sets (by default
/// `-pMYYQ`; see [`Options`]): the input is TetGen's `tetgenio` ([`Plc`], e.g. read by [`Plc::load`] from a `.poly`,
/// `.smesh`, `.node`, `.off`, `.ply`, `.stl` or `.mesh` file). The result is TetGen's output: the vertices of its
/// `.node` file (duplicated and unused input points removed, so the numbering may differ from the input; with
/// markers and attributes), the tets of its `.ele` file (with the region attribute of `-A`), the boundary faces of
/// its `.face` file and the segments of its `.edge` file, with their markers.
///
/// The result is checked: every tet is positively oriented, and the input points that remain are unchanged (where
/// TetGen's mesh improvement moves an input vertex, this is an [`Error::Inconsistent`]). With
/// [`Options::preserve_surface`] and [`Options::strict_surface`], a Steiner point left on a segment or facet is an
/// [`Error::Inconsistent`] too.
pub fn tetrahedralize_plc(plc: &Plc, options: &Options) -> Result<TetMesh, Error> {
    guarded(|| tetrahedralize_plc_with(plc, options))
}

fn tetrahedralize_plc_with(plc: &Plc, options: &Options) -> Result<TetMesh, Error> {
    if plc.points.iter().flatten().any(|x| !x.is_finite()) || plc.holes.iter().flatten().any(|x| !x.is_finite()) || plc.regions.iter().any(|r| r.point.iter().any(|x| !x.is_finite())) {
        return Err(Error::InvalidInput("non-finite coordinate".into()));
    }
    if plc.points.len() >= (1 << 27) {
        return Err(Error::InvalidInput("too many vertices".into()));
    }
    if plc.point_attributes.len() != plc.points.len() * plc.num_point_attributes || plc.point_metrics.len() != plc.points.len() * plc.num_point_metrics || plc.point_markers.as_ref().is_some_and(|m| m.len() != plc.points.len()) || plc.facet_markers.as_ref().is_some_and(|m| m.len() != plc.facets.len()) || plc.edge_markers.as_ref().is_some_and(|m| m.len() != plc.edges.len()) {
        return Err(Error::InvalidInput("a list has the wrong length".into()));
    }
    // (TetGen reads these indices without a range check.)
    let n = plc.points.len() as i64;
    let first = plc.first_number as i64;
    let bad = |i: i32| (i as i64) < first || (i as i64) >= first + n;
    if plc.edges.iter().flatten().any(|&i| bad(i)) || plc.subdomain_facets.iter().any(|f| bad(f.v1) || bad(f.v2) || bad(f.v3)) {
        return Err(Error::InvalidInput("an edge or subdomain facet has an invalid point index".into()));
    }
    if plc.facets.iter().flat_map(|f| f.polygons.iter()).any(|p| p.is_empty()) {
        return Err(Error::InvalidInput("an empty polygon".into()));
    }
    let b = behavior(options, if plc.stl { ObjectType::Stl } else { ObjectType::Poly });
    let mut m = run_tetgen(|| TetgenMesh::new(TetgenIo::from_plc(plc), b.clone()), options.midpoint_fallback)?;
    let mesh = m.output(plc.points.len(), false)?;
    // The input points are the first slots of the point pool (transfernodes()); those that remain must not move.
    let first_slot = m.points.first;
    m.points.traversalinit();
    let mut k = 0;
    loop {
        let p = m.pointtraverse();
        if p == NULL {
            break;
        }
        let slot = (p - first_slot) as usize;
        if slot < plc.points.len() {
            let x = plc.points[slot];
            if mesh.vertices[k] != x && !(x.iter().any(|c| c.is_nan())) {
                return Err(Error::Inconsistent("the input vertices changed".into()));
            }
        } else if options.preserve_surface && options.strict_surface && (m.pointtype(p) == FREESEGVERTEX || m.pointtype(p) == FREEFACETVERTEX) {
            return Err(Error::Inconsistent("a Steiner point remains on the boundary".into()));
        }
        k += 1;
    }
    let mut pred = predicates::Predicates::default();
    pred.exactinit(0, 0, 1, 1.0, 1.0, 1.0);
    for t in &mesh.tets {
        let p = t.map(|i| mesh.vertices[i]);
        if pred.orient3d(&p[0], &p[1], &p[2], &p[3]) >= 0.0 {
            return Err(Error::Inconsistent("a tet is not positively oriented".into()));
        }
    }
    Ok(mesh)
}

/// For checking the port against TetGen (not part of the API): the Delaunay tetrahedralization of the points
/// (distinct, at least four not coplanar) as TetGen builds it for a `.node` file without switches (`tetgen -Q
/// m.node`), its tets in the order of TetGen's `.ele` output. Uses `verbose` and `shuffle` of `options`.
#[doc(hidden)]
pub fn delaunay_tets(positions: &[[f64; 3]], options: &Options) -> Result<Vec<[usize; 4]>, Error> {
    if positions.len() < 4 || positions.iter().flatten().any(|x| !x.is_finite()) || positions.len() >= (1 << 27) {
        return Err(Error::InvalidInput("fewer than four points, or a non-finite coordinate".into()));
    }
    let mut seen = FxHashSet::with_capacity_and_hasher(positions.len(), FxBuild::default());
    if !positions.iter().all(|p| seen.insert(p.map(|x| (x + 0.0).to_bits()))) {
        return Err(Error::DuplicateOrUnusedVertices);
    }
    let mut b = Behavior { quiet: (options.verbose == 0) as i32, verbose: options.verbose, msvc_rand: (options.shuffle == Shuffle::Msvc) as i32, ..Behavior::default() };
    // Post-processing of tetgenbehavior::parse_commandline() (1.6.1) for these switches.
    if b.optmaxdihedral == 177.0 {
        b.optmaxdihedral = 179.9;
    }
    let inp = TetgenIo { firstnumber: 0, mesh_dim: 3, numberofpoints: positions.len() as i32, pointlist: positions.iter().flatten().copied().collect(), ..TetgenIo::default() };
    let mut m = TetgenMesh::new(inp, b);
    run_mesh(&mut m, |m| {
        m.initializepools();
        m.transfernodes();
        m.incrementaldelaunay();
    })?;
    // outelements(): the live non-hull tets in pool order, vertices by point marker.
    let mut tets = Vec::with_capacity((m.tetrahedrons.items - m.hullsize).max(0) as usize);
    m.tetrahedrons.traversalinit();
    loop {
        let t = m.tetrahedrontraverse();
        if t == NULL {
            break;
        }
        tets.push(m.tets[t as usize].v.map(|p| m.pointmark(p) as usize));
    }
    Ok(tets)
}

/// For checking the port against TetGen (not part of the API): the mesh right after boundary recovery
/// (`recoverboundary()`), as `tetgen -pMY` has it: all live tets in pool order, hull tets included, each as the point
/// marks of its four vertices (`-1` is `dummypoint`), and the points in pool order (input points first, then the
/// Steiner points), each with its point mark. Uses `verbose` and `shuffle` of `options`.
#[doc(hidden)]
#[allow(clippy::type_complexity)]
pub fn boundary_recovery_tets(positions: &[[f64; 3]], triangles: &[[usize; 3]], options: &Options) -> Result<(Vec<[i32; 4]>, Vec<(i32, [f64; 3])>), Error> {
    if positions.len() < 4 || triangles.is_empty() || positions.iter().flatten().any(|x| !x.is_finite()) || triangles.iter().flatten().any(|&i| i >= positions.len()) {
        return Err(Error::InvalidInput("invalid input".into()));
    }
    let b = behavior(options, ObjectType::Off);
    let inp = tetgenio(positions, triangles);
    let mut m = TetgenMesh::new(inp, b);
    run_mesh(&mut m, |m| m.run_boundary())?;
    let mut tets = Vec::new();
    m.tetrahedrons.traversalinit();
    loop {
        let t = m.alltetrahedrontraverse();
        if t == NULL {
            break;
        }
        tets.push(m.tets[t as usize].v.map(|p| m.pointmark(p)));
    }
    let mut points = Vec::new();
    m.points.traversalinit();
    loop {
        let p = m.pointtraverse();
        if p == NULL {
            break;
        }
        points.push((m.pointmark(p), m.pt(p)));
    }
    Ok((tets, points))
}

/// The output contract (not part of TetGen): input vertices first and unchanged, positive tets,
/// and a boundary of exactly the input triangles.
fn check(m: &TetMesh, positions: &[[f64; 3]], triangles: &[[usize; 3]], steiner_on_boundary: bool) -> Result<(), Error> {
    let bad = |s: &str| Err(Error::Inconsistent(s.into()));
    if m.vertices.len() < positions.len() || m.vertices[..positions.len()] != *positions {
        return bad("the input vertices changed");
    }
    // Exact predicates without TetGen's static filter (valid for any coordinates).
    let mut pred = predicates::Predicates::default();
    pred.exactinit(0, 0, 1, 1.0, 1.0, 1.0);
    let mut faces: FxHashMap<[usize; 3], u32> = FxHashMap::with_capacity_and_hasher(m.tets.len() * 2, FxBuild::default());
    for &[a, b, c, d] in &m.tets {
        let p = |i: usize| m.vertices[i];
        let (pa, pb, pc, pd) = (p(a), p(b), p(c), p(d));
        // TetGen's orient3d is negative for a positively oriented tet.
        if pred.orient3d(&pa, &pb, &pc, &pd) >= 0.0 {
            return bad("a tet is not positively oriented");
        }
        for mut f in [[b, c, d], [a, d, c], [a, b, d], [a, c, b]] {
            f.sort_unstable();
            *faces.entry(f).or_default() += 1;
        }
    }
    let mut boundary = 0usize;
    for (_, &c) in &faces {
        if c > 2 {
            return bad("a face has more than two tets");
        }
        boundary += (c == 1) as usize;
    }
    if steiner_on_boundary {
        // The boundary of the tets is the set of subfaces, and every input triangle keeps its area.
        if boundary != m.boundary.len()
            || m.boundary.iter().any(|(f, _)| {
                let mut k = *f;
                k.sort_unstable();
                faces.get(&k) != Some(&1)
            })
        {
            return bad("the boundary is not the subdivided input surface");
        }
        let area = |p: [[f64; 3]; 3]| {
            let (u, v) = ([0, 1, 2].map(|i| p[1][i] - p[0][i]), [0, 1, 2].map(|i| p[2][i] - p[0][i]));
            let n = [u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0]];
            (n[0] * n[0] + n[1] * n[1] + n[2] * n[2]).sqrt() / 2.
        };
        let mut covered = vec![0.; triangles.len()];
        for (f, t) in &m.boundary {
            covered[*t] += area(f.map(|i| m.vertices[i]));
        }
        for (t, tri) in triangles.iter().enumerate() {
            let a = area(tri.map(|i| positions[i]));
            if (covered[t] - a).abs() > 1e-6 * a.max(1e-300) {
                return bad("a subdivided input triangle lost area");
            }
        }
        return Ok(());
    }
    if boundary != triangles.len() {
        return bad("the boundary is not the input surface");
    }
    for t in triangles {
        let mut k = *t;
        k.sort_unstable();
        if faces.get(&k) != Some(&1) {
            return bad("the boundary is not the input surface");
        }
    }
    Ok(())
}

impl TetgenMesh {
    /// The `-p` path of TetGen's `tetrahedralize()` (tetgen.cxx:38677, 1.6.1), up to the end of boundary recovery.
    fn run_boundary(&mut self) {
        self.initializepools();
        self.transfernodes();
        self.incrementaldelaunay();
        self.meshsurface();
        self.recoverboundary();
        if let Some(list) = &self.skipped_facet_list {
            if self.b.quiet == 0 {
                eprintln!("\n!!! {} input triangles are skipped due to self-intersections.", list.len());
            }
            terminatetetgen(3); // This is not a normal exit.
        }
    }

    /// The `-p` path of TetGen's `tetrahedralize()` (tetgen.cxx:38677, 1.6.1).
    fn run(&mut self) {
        self.run_boundary();
        self.carveholes();
        if (self.b.cdt == 0 || self.b.nobisect != 0) && (self.b.supsteiner_level > 0) {
            // no -D, -Y/1
            if !self.pl[SUBVERTSTACK].is_empty() {
                self.suppresssteinerpoints();
            }
        }
        if self.b.nobisect > 1 && (self.st_segref_count > 0 || self.st_facref_count > 0) {
            // -YY
            terminatetetgen(200);
        }
        if self.b.quiet == 0 {
            eprintln!("Recovering Delaunayness...");
        }
        let mut fc = FlipConstraints::default();
        self.recoverdelaunay(&mut fc);
        if self.b.quality != 0 && (self.b.growth_ratio > 0.) {
            // -q and -L/1.2
            self.insert_field_points();
        }
        if self.b.quality != 0 {
            // -q
            self.delaunayrefinement();
        }
        if (self.b.plc != 0 || self.b.quality != 0) && (self.b.smooth_maxiter > 0) && ((self.st_volref_count > 0) || (self.st_facref_count > 0)) {
            self.smooth_vertices();
        }
        if self.b.plc != 0 || self.b.quality != 0 || (self.b.metric != 0 || self.b.coarsen != 0) {
            self.improve_mesh();
        }
        if self.b.nojettison == 0 && (self.dupverts > 0 || self.unuverts > 0) {
            self.jettisonnodes();
        }
        if (self.b.order == 2) && self.b.convex == 0 {
            self.highorder();
        }
        if self.b.quiet == 0 {
            eprintln!();
        }
    }

    /// `outnodes()`, `outelements()`, `outsubfaces()` and `outsubsegments()`, into arrays. Points are numbered in
    /// pool order. With `surface` (the input of [`tetrahedralize`]), `n_input` input vertices must remain and
    /// `TetMesh::boundary` is computed.
    fn output(&mut self, n_input: usize, surface: bool) -> Result<TetMesh, Error> {
        let mut index = vec![usize::MAX; self.pts.len()];
        let mut vertices = Vec::with_capacity(self.points.items as usize);
        // outnodes(): the markers (bmark = !b->nobound && in->pointmarkerlist) and attributes.
        let bmark = self.b.nobound == 0 && self.inp.pointmarkerlist.is_some();
        let mut point_markers = Vec::new();
        let nextras = self.numpointattrib as usize;
        let mut point_attributes = Vec::with_capacity(self.points.items as usize * nextras);
        self.points.traversalinit();
        loop {
            let p = self.pointtraverse();
            if p == NULL {
                break;
            }
            let k = vertices.len();
            if bmark {
                // Default the vertex has a zero marker.
                let mut marker = 0;
                // Is it an input vertex?
                if (k as i32) < self.inp.numberofpoints {
                    // Input point's marker is directly copied to output.
                    marker = self.inp.pointmarkerlist.as_ref().unwrap()[k];
                } else if (self.pointtype(p) == FREESEGVERTEX) || (self.pointtype(p) == FREEFACETVERTEX) {
                    let parentsh = sdecode(self.point2sh(p));
                    if parentsh.sh != NULL {
                        marker = self.shellmark(parentsh);
                    }
                }
                point_markers.push(marker);
            }
            for i in 0..nextras as i32 {
                point_attributes.push(self.pointattr(p, i));
            }
            index[p as usize] = k;
            vertices.push(self.pt(p));
        }
        // (Only suppressed Steiner points are jettisoned: the input has no duplicated or unused vertices.)
        if surface && vertices.len() < n_input {
            return Err(Error::Inconsistent("input vertices were removed".into()));
        }
        let mut tets = Vec::with_capacity((self.tetrahedrons.items - self.hullsize).max(0) as usize);
        let mut edge_nodes = Vec::new();
        let eextras = self.numelemattrib.max(0) as usize;
        let mut tet_attributes = Vec::with_capacity(tets.capacity() * eextras);
        self.tetrahedrons.traversalinit();
        loop {
            let t = self.tetrahedrontraverse();
            if t == NULL {
                break;
            }
            let v = self.tets[t as usize].v;
            let (p1, p2) = if self.b.reversetetori == 0 { (v[0], v[1]) } else { (v[1], v[0]) };
            tets.push([index[p1 as usize], index[p2 as usize], index[v[2] as usize], index[v[3] as usize]]);
            if self.b.order == 2 {
                edge_nodes.push(self.highordertable[t as usize].map(|p| index[p as usize]));
            }
            for i in 0..eextras as i32 {
                tet_attributes.push(self.elemattribute(t, i));
            }
        }
        // outsubfaces(): each subface oriented by an adjacent tet (not a hull tet), with its marker.
        let mut faces = Vec::with_capacity(self.subfaces.items as usize);
        let mut face_markers = Vec::with_capacity(self.subfaces.items as usize);
        self.subfaces.traversalinit();
        let mut faceloop = Face { sh: self.shellfacetraverse(SUBFACES), shver: 0 };
        while faceloop.sh != NULL {
            let mut abuttingtet = self.stpivot(faceloop);
            // If there is a tetrahedron containing this subface, orient it so
            //   that the normal of this face points to inside of the volume by
            //   right-hand rule.
            if abuttingtet.tet != NULL && self.ishulltet(abuttingtet) {
                self.fsymself(&mut abuttingtet);
            }
            let (torg, tdest, tapex) = if abuttingtet.tet != NULL { (self.org(abuttingtet), self.dest(abuttingtet), self.apex(abuttingtet)) } else { (self.sorg(faceloop), self.sdest(faceloop), self.sapex(faceloop)) };
            faces.push([index[torg as usize], index[tdest as usize], index[tapex as usize]]);
            face_markers.push(self.shellmark(faceloop));
            faceloop.sh = self.shellfacetraverse(SUBFACES);
        }
        // outsubsegments(): the segments with their markers (0 becomes 1).
        let mut edges = Vec::with_capacity(self.subsegs.items as usize);
        let mut edge_markers = Vec::with_capacity(self.subsegs.items as usize);
        self.subsegs.traversalinit();
        let mut edgeloop = Face { sh: self.shellfacetraverse(SUBSEGS), shver: 0 };
        while edgeloop.sh != NULL {
            let (torg, tdest) = (self.sorg(edgeloop), self.sdest(edgeloop));
            edges.push([index[torg as usize], index[tdest as usize]]);
            let marker = self.shellmark(edgeloop);
            edge_markers.push(if marker == 0 { 1 } else { marker });
            edgeloop.sh = self.shellfacetraverse(SUBSEGS);
        }
        let extra = TetMesh { point_markers: bmark.then_some(point_markers), num_point_attributes: nextras, point_attributes, num_tet_attributes: eextras, tet_attributes, faces, face_markers, edges, edge_markers, ..TetMesh::default() };
        if !surface {
            return Ok(TetMesh { vertices, tets, edge_nodes, ..extra });
        }
        // The subfaces with their facets (`shellmark - 1`). Some subfaces made while recovering the boundary carry no
        // mark (0); they get the facet of the subfaces they share a non-segment edge with (the same input triangle).
        let mut faces: Vec<([usize; 3], i64)> = Vec::with_capacity(self.subfaces.items as usize);
        self.subfaces.traversalinit();
        let mut s = Face { sh: self.shellfacetraverse(SUBFACES), shver: 0 };
        while s.sh != NULL {
            let v = self.s(s.sh).v;
            faces.push(([index[v[0] as usize], index[v[1] as usize], index[v[2] as usize]], self.shellmark(s) as i64 - 1));
            s.sh = self.shellfacetraverse(SUBFACES);
        }
        if faces.iter().any(|f| f.1 < 0) {
            let mut segments = std::collections::HashSet::new();
            self.subsegs.traversalinit();
            let mut g = self.shellfacetraverse(SUBSEGS);
            while g != NULL {
                let v = self.s(g).v;
                let (a, b) = (index[v[0] as usize], index[v[1] as usize]);
                segments.insert((a.min(b), a.max(b)));
                g = self.shellfacetraverse(SUBSEGS);
            }
            let mut by_edge: std::collections::HashMap<(usize, usize), Vec<usize>> = std::collections::HashMap::new();
            for (k, (f, _)) in faces.iter().enumerate() {
                for e in 0..3 {
                    let (a, b) = (f[e], f[(e + 1) % 3]);
                    if !segments.contains(&(a.min(b), a.max(b))) {
                        by_edge.entry((a.min(b), a.max(b))).or_default().push(k);
                    }
                }
            }
            loop {
                let mut changed = false;
                for ks in by_edge.values() {
                    if let [x, y] = ks[..] {
                        if faces[x].1 < 0 && faces[y].1 >= 0 {
                            faces[x].1 = faces[y].1;
                            changed = true;
                        } else if faces[y].1 < 0 && faces[x].1 >= 0 {
                            faces[y].1 = faces[x].1;
                            changed = true;
                        }
                    }
                }
                if !changed {
                    break;
                }
            }
            // What is still unmarked: per region bounded by segments (one input triangle each, as every input edge is
            // a segment), the input triangle with the region's three input corners.
            if faces.iter().any(|f| f.1 < 0) {
                let corners: std::collections::HashMap<[usize; 3], usize> = self
                    .inp
                    .facetlist
                    .iter()
                    .enumerate()
                    .filter_map(|(t, x)| {
                        let mut c: Vec<usize> = x.polygonlist.first()?.vertexlist.iter().map(|&i| i as usize).collect();
                        c.sort_unstable();
                        Some(([c[0], c[1], c[2]], t))
                    })
                    .collect();
                let mut parent: Vec<usize> = (0..faces.len()).collect();
                fn find(parent: &mut [usize], mut x: usize) -> usize {
                    while parent[x] != x {
                        parent[x] = parent[parent[x]];
                        x = parent[x];
                    }
                    x
                }
                for ks in by_edge.values() {
                    if let [x, y] = ks[..] {
                        let (a, b) = (find(&mut parent, x), find(&mut parent, y));
                        parent[a] = b;
                    }
                }
                let mut regions: std::collections::HashMap<usize, Vec<usize>> = std::collections::HashMap::new();
                for k in 0..faces.len() {
                    let r = find(&mut parent, k);
                    regions.entry(r).or_default().push(k);
                }
                for members in regions.values() {
                    if members.iter().all(|&k| faces[k].1 >= 0) {
                        continue;
                    }
                    let mut input: Vec<usize> = members.iter().flat_map(|&k| faces[k].0).filter(|&i| i < n_input).collect();
                    input.sort_unstable();
                    input.dedup();
                    let Some(&t) = (input.len() == 3).then(|| corners.get(&[input[0], input[1], input[2]])).flatten() else {
                        return Err(Error::Inconsistent("a boundary face lies in no input triangle".into()));
                    };
                    for &k in members {
                        faces[k].1 = t as i64;
                    }
                }
            }
        }
        let mut boundary = Vec::with_capacity(faces.len());
        for (mut f, facet) in faces {
            let facet = facet as usize;
            // Orient like the input triangle (its normal points out of the solid).
            if let Some(polygon) = self.inp.facetlist.get(facet).and_then(|x| x.polygonlist.first()) {
                let t: Vec<[f64; 3]> = polygon.vertexlist.iter().map(|&i| vertices[i as usize]).collect();
                let normal = |p: [[f64; 3]; 3]| {
                    let (u, w) = ([0, 1, 2].map(|i| p[1][i] - p[0][i]), [0, 1, 2].map(|i| p[2][i] - p[0][i]));
                    [u[1] * w[2] - u[2] * w[1], u[2] * w[0] - u[0] * w[2], u[0] * w[1] - u[1] * w[0]]
                };
                let (a, b) = (normal([t[0], t[1], t[2]]), normal(f.map(|i| vertices[i])));
                if a[0] * b[0] + a[1] * b[1] + a[2] * b[2] < 0. {
                    f.swap(1, 2);
                }
            }
            boundary.push((f, facet));
        }
        Ok(TetMesh { vertices, tets, edge_nodes, boundary, ..extra })
    }
}
