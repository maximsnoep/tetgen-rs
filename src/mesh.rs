//! The mesh data structure of TetGen (`class tetgenmesh` in `tetgen.h`): handles, lookup tables,
//! memory pools and the inline mesh manipulation primitives.
//!
//! Port of TetGen 1.6.1 by Hang Si (WIAS Berlin). AGPL-3.0-or-later.
//!
//! # Mapping from TetGen's raw pointers
//!
//! TetGen stores elements as arrays of pointers. Here they are records in arenas; index 0 of
//! every arena is reserved so that `0` plays the role of `NULL`.
//!
//! - `tetrahedron` (`REAL **`): [`TetRec`] in `self.tets`. `tet[0..4]` = `nb` (encoded neighbors),
//!   `tet[4..8]` = `v` (vertices, so `tet[4 + i]` is `v[i]`), `tet[8]` = `seg` (6 segments),
//!   `tet[9]` = `sub` (4 subfaces), `tet[10]` = `index` (elemindex), elem marker = `marker`.
//! - `shellface` (subface or segment): [`ShellRec`]. `sh[0..3]` = `nb`, `sh[3..6]` = `v`,
//!   `sh[6..9]` = `seg`, `sh[9..11]` = `tet`. A shell handle `Face.sh` is `(slot << 1) | pool`,
//!   where pool 0 is `subfaces` and pool 1 is `subsegs`.
//! - `point` (`REAL *`): [`Point`] (`u32`), an index into `self.pts`. Index 1 is `dummypoint`, indices 2 to 4
//!   are `_above_points` (allocated outside the pool in TetGen).
//! - Encoded pointers: a tet pointer is `(tet << 4) | ver`, a shell pointer is `(sh << 3) | shver`.

#![allow(dead_code)]

use crate::delaunay::CRand;
use crate::predicates::Predicates;

pub type Real = f64;
/// A point handle (TetGen's `point`). 0 is NULL.
pub type Point = u32;
/// An encoded tet pointer `(tet << 4) | ver` (TetGen's `tetrahedron` stored in a slot). 0 is NULL.
pub type TetPtr = u32;
/// An encoded shell pointer `(sh << 3) | shver` (TetGen's `shellface` stored in a slot). 0 is NULL.
pub type ShPtr = u32;

pub const NULL: u32 = 0;
/// `dummypoint`, the infinite vertex.
pub const DUMMYPOINT: Point = 1;

/// Pool selector for shells (TetGen passes `subfaces` or `subsegs` as a `memorypool*`).
pub type ShPool = usize;
pub const SUBFACES: ShPool = 0;
pub const SUBSEGS: ShPool = 1;

/// TetGen's `PI` literal rounds to the same double as `std::f64::consts::PI`.
pub const PI: Real = std::f64::consts::PI;

// enum verttype (1.6.1 dropped ACUTEVERTEX).
pub type VertType = i32;
pub const UNUSEDVERTEX: VertType = 0;
pub const DUPLICATEDVERTEX: VertType = 1;
pub const RIDGEVERTEX: VertType = 2;
pub const FACETVERTEX: VertType = 3;
pub const VOLVERTEX: VertType = 4;
pub const FREESEGVERTEX: VertType = 5;
pub const FREEFACETVERTEX: VertType = 6;
pub const FREEVOLVERTEX: VertType = 7;
pub const NREGULARVERTEX: VertType = 8;
pub const DEADVERTEX: VertType = 9;

// enum interresult
pub type InterResult = i32;
pub const DISJOINT: InterResult = 0;
pub const INTERSECT: InterResult = 1;
pub const SHAREVERT: InterResult = 2;
pub const SHAREEDGE: InterResult = 3;
pub const SHAREFACE: InterResult = 4;
pub const TOUCHEDGE: InterResult = 5;
pub const TOUCHFACE: InterResult = 6;
pub const ACROSSVERT: InterResult = 7;
pub const ACROSSEDGE: InterResult = 8;
pub const ACROSSFACE: InterResult = 9;
pub const SELF_INTERSECT: InterResult = 10;

// enum locateresult
pub type LocateResult = i32;
pub const UNKNOWN: LocateResult = 0;
pub const OUTSIDE: LocateResult = 1;
pub const INTETRAHEDRON: LocateResult = 2;
pub const ONFACE: LocateResult = 3;
pub const ONEDGE: LocateResult = 4;
pub const ONVERTEX: LocateResult = 5;
pub const ENCVERTEX: LocateResult = 6;
pub const ENCSEGMENT: LocateResult = 7;
pub const ENCSUBFACE: LocateResult = 8;
pub const NEARVERTEX: LocateResult = 9;
pub const NONREGULAR: LocateResult = 10;
pub const INSTAR: LocateResult = 11;
pub const BADELEMENT: LocateResult = 12;
pub const MINEDGELENGTH: LocateResult = 13;
pub const NULLCAVITY: LocateResult = 14;
pub const SHARPCORNER: LocateResult = 15;
pub const FENSEDIN: LocateResult = 16;
pub const NONCOPLANAR: LocateResult = 17;
pub const SELF_ENCROACH: LocateResult = 18;

/// C's `printf("%.*g", prec, x)` (for verbose output that can be diffed against TetGen's `-V`).
pub fn fmt_g(x: Real, prec: usize) -> String {
    if !x.is_finite() {
        return format!("{}", x);
    }
    let p = if prec == 0 { 1 } else { prec };
    if x == 0.0 {
        return if x.is_sign_negative() { "-0".to_string() } else { "0".to_string() };
    }
    // The exponent of x in %e style with p - 1 digits (after rounding).
    let e_str = format!("{:.*e}", p - 1, x);
    let epos = e_str.find('e').unwrap();
    let exp: i32 = e_str[epos + 1..].parse().unwrap();
    let strip = |s: &str| -> String {
        if s.contains('.') {
            let t = s.trim_end_matches('0');
            t.trim_end_matches('.').to_string()
        } else {
            s.to_string()
        }
    };
    if exp < -4 || exp >= p as i32 {
        let mant = strip(&e_str[..epos]);
        let sign = if exp < 0 { '-' } else { '+' };
        format!("{}e{}{:02}", mant, sign, exp.abs())
    } else {
        let f = format!("{:.*}", (p as i32 - 1 - exp) as usize, x);
        strip(&f)
    }
}

/// C's `printf("%e", x)` (6 decimals, an exponent of at least two digits).
pub fn fmt_e(x: Real) -> String {
    if !x.is_finite() {
        return format!("{}", x);
    }
    let s = format!("{:.6e}", x);
    let epos = s.find('e').unwrap();
    let exp: i32 = s[epos + 1..].parse().unwrap();
    format!("{}e{}{:02}", &s[..epos], if exp < 0 { '-' } else { '+' }, exp.abs())
}

/// `terminatetetgen(m, x)`: abort meshing with TetGen's exit code. Unwinds to `tetrahedralize()`.
#[cold]
pub fn terminatetetgen(x: i32) -> ! {
    std::panic::resume_unwind(Box::new(Terminate(x)))
}

/// The payload of a `terminatetetgen()` unwind.
#[derive(Debug, Clone, Copy)]
pub struct Terminate(pub i32);

// ---------------------------------------------------------------------------------------------
// Handles
// ---------------------------------------------------------------------------------------------

/// `triface`: a tet and a version 0..11. `ver` may carry extra bits where TetGen stores data in it.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct TriFace {
    pub tet: u32,
    pub ver: usize,
}

/// `face`: a subface or segment (`sh = (slot << 1) | pool`) and a version 0..5.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Face {
    pub sh: u32,
    pub shver: usize,
}

/// `badface`.
#[derive(Clone, Copy, Debug, Default)]
pub struct BadFace {
    pub tt: TriFace,
    pub ss: Face,
    pub key: Real,
    pub cent: [Real; 6],
    pub forg: Point,
    pub fdest: Point,
    pub fapex: Point,
    pub foppo: Point,
    pub noppo: Point,
    /// Index of the next item in the pool this badface lives in (`badface *nextitem`). 0 is NULL.
    pub nextitem: u32,
}

/// `insertvertexflags`.
#[derive(Clone, Copy, Debug, Default)]
pub struct InsertVertexFlags {
    pub iloc: i32,
    pub bowywat: i32,
    pub lawson: i32,
    pub splitbdflag: i32,
    pub validflag: i32,
    pub respectbdflag: i32,
    pub rejflag: i32,
    pub chkencflag: i32,
    pub cdtflag: i32,
    pub assignmeshsize: i32,
    pub sloc: i32,
    pub sbowywat: i32,
    // Used by Delaunay refinement (1.6.1).
    pub collect_inial_cavity_flag: i32,
    pub ignore_near_vertex: i32,
    pub check_insert_radius: i32,
    pub refineflag: i32,
    pub refinetet: TriFace,
    pub refinesh: Face,
    pub smlenflag: i32,
    pub smlen: Real,
    pub parentpt: Point,
    /// (1.6.1)
    pub check_gr_ratio: i32,
    pub gr_len: Real,
}

/// `flipconstraints`.
#[derive(Clone, Copy, Debug, Default)]
pub struct FlipConstraints {
    pub enqflag: i32,
    pub chkencflag: i32,
    pub unflip: i32,
    pub collectnewtets: i32,
    pub collectencsegflag: i32,
    /// Do not flip edges (not segment) in surface (1.6.1).
    pub noflip_in_surface: i32,
    pub remove_ndelaunay_edge: i32,
    pub bak_tetprism_vol: Real,
    pub tetprism_vol_sum: Real,
    pub remove_large_angle: i32,
    pub cosdihed_in: Real,
    pub cosdihed_out: Real,
    /// Max asp ratio after the improvement of dihedral angle (1.6.1).
    pub max_asp_out: Real,
    pub checkflipeligibility: i32,
    pub seg: [Point; 2],
    pub fac: [Point; 3],
    pub remvert: Point,
}

/// `optparameters`.
#[derive(Clone, Copy, Debug)]
pub struct OptParameters {
    pub max_min_volume: i32,
    pub min_max_aspectratio: i32,
    pub min_max_dihedangle: i32,
    pub initval: Real,
    pub imprval: Real,
    pub numofsearchdirs: i32,
    pub searchstep: Real,
    pub maxiter: i32,
    pub smthiter: i32,
}

impl Default for OptParameters {
    fn default() -> Self {
        Self { max_min_volume: 0, min_max_aspectratio: 0, min_max_dihedangle: 0, initval: 0.0, imprval: 0.0, numofsearchdirs: 10, searchstep: 0.01, maxiter: -1, smthiter: 0 }
    }
}

// ---------------------------------------------------------------------------------------------
// Element records
// ---------------------------------------------------------------------------------------------

/// One cache line: the segments at the edges (`tet[8]`), rarely needed, are in `TetgenMesh::tseg`.
#[derive(Clone, Copy, Debug, Default)]
#[repr(C, align(64))]
pub struct TetRec {
    /// `tet[0..4]`: encoded neighbors.
    pub nb: [TetPtr; 4],
    /// `tet[4..8]`: vertices. `v[0]` is NULL for a dead tet.
    pub v: [Point; 4],
    /// Element marker and flags.
    pub marker: i32,
    /// `tet[10]`: element index (output only).
    pub index: i32,
    /// `tet[9]`: encoded subfaces at the 4 faces.
    pub sub: [ShPtr; 4],
    /// Volume bound (`-a`).
    pub volbound: Real,
}

/// (Not in TetGen.) A cache of `get_tetqual4()` results (`true`/`false`, `cent[0]`, `key`) by the ordered vertices of
/// the tet, for `checkflipeligibility()` in a `flip_edge_to_improve()` search. TetGen's search (`flipnm()` with
/// `unflip`) checks the same few tets over and over; flips move no points, so a result stays valid for the whole search.
/// `begin()` starts a search (older entries no longer count); direct-mapped, a colliding entry is replaced.
#[derive(Default)]
pub struct QualMemo {
    entries: Vec<QualEntry>,
    generation: u32,
}

#[derive(Clone, Copy, Default)]
struct QualEntry {
    key: [Point; 4],
    generation: u32,
    ok: bool,
    cosmaxd: Real,
    asp: Real,
}

impl QualMemo {
    const BITS: u32 = 14;

    pub fn begin(&mut self) {
        if self.entries.is_empty() {
            self.entries = vec![QualEntry::default(); 1 << Self::BITS];
        }
        self.generation = self.generation.wrapping_add(1);
        if self.generation == 0 {
            self.entries.fill(QualEntry::default());
            self.generation = 1;
        }
    }

    #[inline]
    fn slot(key: &[Point; 4]) -> usize {
        let x = (key[0] as u64 | (key[1] as u64) << 32).wrapping_mul(0x9E37_79B9_7F4A_7C15);
        let y = (key[2] as u64 | (key[3] as u64) << 32) ^ x.rotate_left(29);
        (y.wrapping_mul(0xC2B2_AE3D_27D4_EB4F) >> (64 - Self::BITS)) as usize
    }

    /// The cached `(ok, cosmaxd, asp)` of the tet `key`, if any.
    #[inline]
    pub fn get(&self, key: &[Point; 4]) -> Option<(bool, Real, Real)> {
        let e = self.entries.get(Self::slot(key))?;
        (e.generation == self.generation && e.key == *key).then_some((e.ok, e.cosmaxd, e.asp))
    }

    #[inline]
    pub fn put(&mut self, key: [Point; 4], ok: bool, cosmaxd: Real, asp: Real) {
        let generation = self.generation;
        if let Some(e) = self.entries.get_mut(Self::slot(&key)) {
            *e = QualEntry { key, generation, ok, cosmaxd, asp };
        }
    }
}

/// One cache line.
#[derive(Clone, Copy, Debug, Default)]
#[repr(C, align(64))]
pub struct ShellRec {
    pub areabound: Real,
    /// `sh[0..3]`: encoded neighboring shells.
    pub nb: [ShPtr; 3],
    /// `sh[3..6]`: vertices. `v[0]` is NULL for a dead shell; `v[2]` is NULL for a segment.
    pub v: [Point; 3],
    /// `sh[6..9]`: encoded segments at the 3 edges.
    pub seg: [ShPtr; 3],
    /// `sh[9..11]`: encoded adjacent tets.
    pub tet: [TetPtr; 2],
    /// `shellmark`.
    pub mark: i32,
    /// `shmarkindex + 1`: infection and marktest flags.
    pub flags: i32,
    /// `shmarkindex + 2`: facet index.
    pub facetindex: i32,
}

/// The coordinates are in `TetgenMesh::px` (dense, for the predicates).
#[derive(Clone, Copy, Debug, Default)]
pub struct PointRec {
    /// The metric tensor (TetGen's `pointmtrindex`; only one scalar is used, by `-q`).
    pub mtr: Real,
    /// The insertion radius (`pointinsradiusindex`).
    pub insradius: Real,
    /// `point2tet`: an encoded tet pointer.
    pub tet: TetPtr,
    /// `point2ppt`: a parent (or duplicate) point.
    pub ppt: Point,
    /// `point2sh`: an encoded shell pointer.
    pub sh: ShPtr,
    /// `pointmark`.
    pub mark: i32,
    /// `pointmarkindex + 1`: `(type << 8) | flags`.
    pub flags: i32,
    /// `pointmarkindex + 2`: the geometry tag (1.6.1: a local index during `insert_vertex_bw`).
    pub geomtag: i32,
}

// ---------------------------------------------------------------------------------------------
// Memory pools
// ---------------------------------------------------------------------------------------------

/// The bookkeeping of a `memorypool` over an arena whose slots `first..` are pool items.
///
/// It reproduces TetGen's allocation order: a deallocated item is reused first (LIFO), otherwise
/// the next unused slot is taken. Traversal visits slots in order, including dead ones (the caller
/// skips those, as TetGen does).
#[derive(Clone, Debug, Default)]
pub struct MemPool {
    /// Number of live items (`items`).
    pub items: i64,
    /// The first slot of this pool.
    pub first: u32,
    /// One past the last slot handed out since the last restart (`nextitem`).
    pub next: u32,
    /// `deaditemstack`.
    pub dead: Vec<u32>,
    /// Traversal cursor (`pathitem`).
    pub path: u32,
}

impl MemPool {
    pub fn new(first: u32) -> Self {
        Self { items: 0, first, next: first, dead: Vec::new(), path: first }
    }
    /// Returns the slot of a new item and whether the arena must grow by one (`slot == len`).
    #[inline]
    pub fn alloc_slot(&mut self) -> u32 {
        self.items += 1;
        if let Some(s) = self.dead.pop() {
            s
        } else {
            let s = self.next;
            self.next += 1;
            s
        }
    }
    #[inline]
    pub fn dealloc_slot(&mut self, s: u32) {
        self.items -= 1;
        self.dead.push(s);
    }
    pub fn restart(&mut self) {
        self.items = 0;
        self.next = self.first;
        self.dead.clear();
        self.path = self.first;
    }
    pub fn traversalinit(&mut self) {
        self.path = self.first;
    }
    /// The next slot of the traversal (dead ones included), or `None` at the end.
    #[inline]
    pub fn traverse_slot(&mut self) -> Option<u32> {
        if self.path >= self.next {
            return None;
        }
        let s = self.path;
        self.path += 1;
        Some(s)
    }
}

/// Sets the `n` attributes of `slot` in `arena` (`n` per slot) to 0, growing the arena when the slot is new.
#[inline]
pub fn attr_put(arena: &mut Vec<Real>, slot: u32, n: usize) {
    if n == 0 {
        return;
    }
    let s = slot as usize * n;
    if arena.len() < s + n {
        arena.resize(s + n, 0.0);
    }
    arena[s..s + n].fill(0.0);
}

/// Puts `value` into `arena[slot]`, growing the arena when the slot is new.
#[inline]
pub fn arena_put<T: Default>(arena: &mut Vec<T>, slot: u32, value: T) {
    let s = slot as usize;
    if s == arena.len() {
        arena.push(value);
    } else {
        arena[s] = value;
    }
}

/// A memorypool of plain items: badfaces (`flippool`), and the refinement queues of trifaces
/// (`badtetrahedrons`) and faces (`badsubfacs`, `badsubsegs`). Items are addressed by index (0 is
/// NULL); a `badface *nextitem` is such an index.
#[derive(Clone, Debug)]
pub struct ItemPool<T> {
    pub pool: MemPool,
    pub data: Vec<T>,
}

impl<T: Default + Clone> Default for ItemPool<T> {
    fn default() -> Self {
        Self { pool: MemPool::new(1), data: vec![T::default()] }
    }
}

impl<T: Default + Clone> ItemPool<T> {
    /// `alloc()`: a new default item; returns its index.
    pub fn alloc(&mut self) -> u32 {
        let s = self.pool.alloc_slot();
        arena_put(&mut self.data, s, T::default());
        s
    }
    pub fn dealloc(&mut self, i: u32) {
        self.pool.dealloc_slot(i);
    }
    pub fn restart(&mut self) {
        self.pool.restart();
    }
    pub fn items(&self) -> i64 {
        self.pool.items
    }
    /// `traverse()` visits live and dead items alike, as TetGen's memorypool does.
    pub fn traversalinit(&mut self) {
        self.pool.traversalinit();
    }
    /// The next item index of the traversal, or 0 at the end.
    pub fn traverse(&mut self) -> u32 {
        self.pool.traverse_slot().unwrap_or(0)
    }
}

impl<T> std::ops::Index<u32> for ItemPool<T> {
    type Output = T;
    fn index(&self, i: u32) -> &T {
        &self.data[i as usize]
    }
}

impl<T> std::ops::IndexMut<u32> for ItemPool<T> {
    fn index_mut(&mut self, i: u32) -> &mut T {
        &mut self.data[i as usize]
    }
}

/// `ver = -1` marks a deleted item in the triface queues (`bface->ver = -1`).
pub const DELETED_VER: usize = usize::MAX;
/// `shver = -1` marks a deleted item in the face queues.
pub const DELETED_SHVER: usize = usize::MAX;

// ---------------------------------------------------------------------------------------------
// Array pools (TetGen's `arraypool`), addressed by list ids
// ---------------------------------------------------------------------------------------------

/// A set of growable arrays. Members of `tetgenmesh` have fixed ids (the constants below);
/// arrays that TetGen allocates locally with `new arraypool(...)` get an id from `alloc()` and
/// are returned with `free()`.
#[derive(Clone, Debug)]
pub struct Lists<T> {
    pub v: Vec<Vec<T>>,
    free: Vec<usize>,
}

impl<T> Lists<T> {
    pub fn with_members(n: usize) -> Self {
        Self { v: (0..n).map(|_| Vec::new()).collect(), free: Vec::new() }
    }
    fn alloc_id(&mut self) -> usize {
        if let Some(i) = self.free.pop() {
            self.v[i].clear();
            i
        } else {
            self.v.push(Vec::new());
            self.v.len() - 1
        }
    }
    fn free_id(&mut self, i: usize) {
        self.v[i].clear();
        self.free.push(i);
    }
}

macro_rules! list_id {
    ($name:ident, $t:ty) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub struct $name(pub usize);
        impl std::ops::Index<$name> for Lists<$t> {
            type Output = Vec<$t>;
            #[inline]
            fn index(&self, i: $name) -> &Vec<$t> {
                &self.v[i.0]
            }
        }
        impl std::ops::IndexMut<$name> for Lists<$t> {
            #[inline]
            fn index_mut(&mut self, i: $name) -> &mut Vec<$t> {
                &mut self.v[i.0]
            }
        }
        impl Lists<$t> {
            /// `new arraypool(...)`.
            pub fn alloc(&mut self) -> $name {
                $name(self.alloc_id())
            }
            /// `delete pool`.
            pub fn free(&mut self, i: $name) {
                self.free_id(i.0)
            }
        }
    };
}

list_id!(TL, TriFace);
list_id!(FL, Face);
list_id!(PL, Point);
list_id!(BL, BadFace);

// Member arraypools of `tetgenmesh` (arraypool of triface).
pub const CAVETETLIST: TL = TL(0);
pub const CAVEBDRYLIST: TL = TL(1);
pub const CAVEOLDTETLIST: TL = TL(2);
/// (1.6.1) `check_tets_list`: the tets to check in the refinement (`repairbadtets()`).
pub const CHECK_TETS_LIST: TL = TL(3);
pub const N_TL_MEMBERS: usize = 4;
// arraypool of face.
pub const CAVETETSHLIST: FL = FL(0);
pub const CAVETETSEGLIST: FL = FL(1);
pub const CAVEENCSHLIST: FL = FL(2);
pub const CAVEENCSEGLIST: FL = FL(3);
pub const CAVESHLIST: FL = FL(4);
pub const CAVESHBDLIST: FL = FL(5);
pub const CAVESEGSHLIST: FL = FL(6);
pub const SUBSEGSTACK: FL = FL(7);
pub const SUBFACSTACK: FL = FL(8);
pub const N_FL_MEMBERS: usize = 9;
// arraypool of point.
pub const CAVETETVERTLIST: PL = PL(0);
pub const SUBVERTSTACK: PL = PL(1);
pub const N_PL_MEMBERS: usize = 2;
// arraypool of badface.
pub const UNFLIPQUEUE: BL = BL(0);
pub const ENCSHLIST: BL = BL(1);
/// (1.6.1) `later_unflip_queue`: unflippable non-Delaunay faces left by `lawsonflip3d()`.
pub const LATER_UNFLIP_QUEUE: BL = BL(2);
/// (1.6.1) `encseglist`: the segments a rejected refinement point encroaches upon (`insertpoint()`).
pub const ENCSEGLIST: BL = BL(3);
pub const N_BL_MEMBERS: usize = 4;

// ---------------------------------------------------------------------------------------------
// Lookup tables (tetgenmesh::inittables)
// ---------------------------------------------------------------------------------------------

pub const ESYMTBL: [usize; 12] = [9, 6, 11, 4, 3, 7, 1, 5, 10, 0, 8, 2];
pub const ORGPIVOT: [usize; 12] = [7, 7, 5, 5, 6, 4, 4, 6, 5, 6, 7, 4];
pub const DESTPIVOT: [usize; 12] = [6, 4, 4, 6, 5, 6, 7, 4, 7, 7, 5, 5];
pub const APEXPIVOT: [usize; 12] = [5, 6, 7, 4, 7, 7, 5, 5, 6, 4, 4, 6];
pub const OPPOPIVOT: [usize; 12] = [4, 5, 6, 7, 4, 5, 6, 7, 4, 5, 6, 7];
pub const VER2EDGE: [usize; 12] = [0, 1, 2, 3, 3, 5, 1, 5, 4, 0, 4, 2];
pub const EDGE2VER: [usize; 6] = [0, 1, 2, 3, 8, 5];
pub const EPIVOT: [usize; 12] = [4, 5, 2, 11, 4, 5, 2, 11, 4, 5, 2, 11];
pub const SNEXTPIVOT: [usize; 6] = [2, 5, 4, 1, 0, 3];
pub const SORGPIVOT: [usize; 6] = [3, 4, 4, 5, 5, 3];
pub const SDESTPIVOT: [usize; 6] = [4, 3, 5, 4, 3, 5];
pub const SAPEXPIVOT: [usize; 6] = [5, 5, 3, 3, 4, 4];

pub struct Tables {
    pub bondtbl: [[usize; 12]; 12],
    pub fsymtbl: [[usize; 12]; 12],
    pub enexttbl: [usize; 12],
    pub eprevtbl: [usize; 12],
    pub enextesymtbl: [usize; 12],
    pub eprevesymtbl: [usize; 12],
    pub eorgoppotbl: [usize; 12],
    pub edestoppotbl: [usize; 12],
    pub facepivot1: [usize; 12],
    pub facepivot2: [[usize; 12]; 12],
    pub tsbondtbl: [[usize; 6]; 12],
    pub stbondtbl: [[usize; 6]; 12],
    pub tspivottbl: [[usize; 6]; 12],
    pub stpivottbl: [[usize; 6]; 12],
}

/// `inittables()`, evaluated at compile time.
const fn inittables() -> Tables {
    let mut t = Tables { bondtbl: [[0; 12]; 12], fsymtbl: [[0; 12]; 12], enexttbl: [0; 12], eprevtbl: [0; 12], enextesymtbl: [0; 12], eprevesymtbl: [0; 12], eorgoppotbl: [0; 12], edestoppotbl: [0; 12], facepivot1: [0; 12], facepivot2: [[0; 12]; 12], tsbondtbl: [[0; 6]; 12], stbondtbl: [[0; 6]; 12], tspivottbl: [[0; 6]; 12], stpivottbl: [[0; 6]; 12] };
    let mut i = 0;
    while i < 12 {
        let mut j = 0;
        while j < 12 {
            t.bondtbl[i][j] = (j & 3) + (((i & 12) + (j & 12)) % 12);
            t.fsymtbl[i][j] = (j + 12 - (i & 12)) % 12;
            j += 1;
        }
        i += 1;
    }
    i = 0;
    while i < 12 {
        t.facepivot1[i] = ESYMTBL[i] & 3;
        let mut j = 0;
        while j < 12 {
            t.facepivot2[i][j] = t.fsymtbl[ESYMTBL[i]][j];
            j += 1;
        }
        t.enexttbl[i] = (i + 4) % 12;
        t.eprevtbl[i] = (i + 8) % 12;
        i += 1;
    }
    i = 0;
    while i < 12 {
        t.enextesymtbl[i] = ESYMTBL[t.enexttbl[i]];
        t.eprevesymtbl[i] = ESYMTBL[t.eprevtbl[i]];
        i += 1;
    }
    i = 0;
    while i < 12 {
        t.eorgoppotbl[i] = t.eprevtbl[ESYMTBL[t.enexttbl[i]]];
        t.edestoppotbl[i] = t.enexttbl[ESYMTBL[t.eprevtbl[i]]];
        i += 1;
    }
    i = 0;
    while i < 12 {
        let mut j = 0;
        while j < 6 {
            let (soffset, toffset);
            if (j & 1) == 0 {
                soffset = (6 - ((i & 12) >> 1)) % 6;
                toffset = (12 - ((j & 6) << 1)) % 12;
            } else {
                soffset = (i & 12) >> 1;
                toffset = (j & 6) << 1;
            }
            t.tsbondtbl[i][j] = (j & 1) + (((j & 6) + soffset) % 6);
            t.stbondtbl[i][j] = (i & 3) + (((i & 12) + toffset) % 12);
            let (soffset, toffset);
            if (j & 1) == 0 {
                soffset = (i & 12) >> 1;
                toffset = (j & 6) << 1;
            } else {
                soffset = (6 - ((i & 12) >> 1)) % 6;
                toffset = (12 - ((j & 6) << 1)) % 12;
            }
            t.tspivottbl[i][j] = (j & 1) + (((j & 6) + soffset) % 6);
            t.stpivottbl[i][j] = (i & 3) + (((i & 12) + toffset) % 12);
            j += 1;
        }
        i += 1;
    }
    t
}

pub static TBL: Tables = inittables();

// ---------------------------------------------------------------------------------------------
// Free handle primitives (they only touch the version)
// ---------------------------------------------------------------------------------------------

#[inline]
pub fn encode(t: TriFace) -> TetPtr {
    (t.tet << 4) | t.ver as u32
}
#[inline]
pub fn encode2(tet: u32, ver: usize) -> TetPtr {
    (tet << 4) | ver as u32
}
#[inline]
pub fn decode(ptr: TetPtr) -> TriFace {
    TriFace { tet: ptr >> 4, ver: (ptr & 15) as usize }
}
#[inline]
pub fn sencode(s: Face) -> ShPtr {
    (s.sh << 3) | s.shver as u32
}
#[inline]
pub fn sencode2(sh: u32, shver: usize) -> ShPtr {
    (sh << 3) | shver as u32
}
#[inline]
pub fn sdecode(ptr: ShPtr) -> Face {
    Face { sh: ptr >> 3, shver: (ptr & 7) as usize }
}

#[inline]
pub fn enext(t: TriFace) -> TriFace {
    TriFace { tet: t.tet, ver: TBL.enexttbl[t.ver] }
}
#[inline]
pub fn enextself(t: &mut TriFace) {
    t.ver = TBL.enexttbl[t.ver];
}
#[inline]
pub fn eprev(t: TriFace) -> TriFace {
    TriFace { tet: t.tet, ver: TBL.eprevtbl[t.ver] }
}
#[inline]
pub fn eprevself(t: &mut TriFace) {
    t.ver = TBL.eprevtbl[t.ver];
}
#[inline]
pub fn esym(t: TriFace) -> TriFace {
    TriFace { tet: t.tet, ver: ESYMTBL[t.ver] }
}
#[inline]
pub fn esymself(t: &mut TriFace) {
    t.ver = ESYMTBL[t.ver];
}
#[inline]
pub fn enextesym(t: TriFace) -> TriFace {
    TriFace { tet: t.tet, ver: TBL.enextesymtbl[t.ver] }
}
#[inline]
pub fn enextesymself(t: &mut TriFace) {
    t.ver = TBL.enextesymtbl[t.ver];
}
#[inline]
pub fn eprevesym(t: TriFace) -> TriFace {
    TriFace { tet: t.tet, ver: TBL.eprevesymtbl[t.ver] }
}
#[inline]
pub fn eprevesymself(t: &mut TriFace) {
    t.ver = TBL.eprevesymtbl[t.ver];
}
#[inline]
pub fn eorgoppo(t: TriFace) -> TriFace {
    TriFace { tet: t.tet, ver: TBL.eorgoppotbl[t.ver] }
}
#[inline]
pub fn eorgoppoself(t: &mut TriFace) {
    t.ver = TBL.eorgoppotbl[t.ver];
}
#[inline]
pub fn edestoppo(t: TriFace) -> TriFace {
    TriFace { tet: t.tet, ver: TBL.edestoppotbl[t.ver] }
}
#[inline]
pub fn edestoppoself(t: &mut TriFace) {
    t.ver = TBL.edestoppotbl[t.ver];
}

#[inline]
pub fn sesym(s: Face) -> Face {
    Face { sh: s.sh, shver: s.shver ^ 1 }
}
#[inline]
pub fn sesymself(s: &mut Face) {
    s.shver ^= 1;
}
#[inline]
pub fn senext(s: Face) -> Face {
    Face { sh: s.sh, shver: SNEXTPIVOT[s.shver] }
}
#[inline]
pub fn senextself(s: &mut Face) {
    s.shver = SNEXTPIVOT[s.shver];
}
#[inline]
pub fn senext2(s: Face) -> Face {
    Face { sh: s.sh, shver: SNEXTPIVOT[SNEXTPIVOT[s.shver]] }
}
#[inline]
pub fn senext2self(s: &mut Face) {
    s.shver = SNEXTPIVOT[SNEXTPIVOT[s.shver]];
}

// Geometry helpers (inline in tetgen.h).
#[inline]
pub fn dot(v1: &[Real; 3], v2: &[Real; 3]) -> Real {
    v1[0] * v2[0] + v1[1] * v2[1] + v1[2] * v2[2]
}
#[inline]
pub fn cross(v1: &[Real; 3], v2: &[Real; 3], n: &mut [Real; 3]) {
    n[0] = v1[1] * v2[2] - v2[1] * v1[2];
    n[1] = -(v1[0] * v2[2] - v2[0] * v1[2]);
    n[2] = v1[0] * v2[1] - v2[0] * v1[1];
}
#[inline]
pub fn distance(p1: &[Real; 3], p2: &[Real; 3]) -> Real {
    ((p2[0] - p1[0]) * (p2[0] - p1[0]) + (p2[1] - p1[1]) * (p2[1] - p1[1]) + (p2[2] - p1[2]) * (p2[2] - p1[2])).sqrt()
}
#[inline]
pub fn norm2(x: Real, y: Real, z: Real) -> Real {
    x * x + y * y + z * z
}

// ---------------------------------------------------------------------------------------------
// Input and switches
// ---------------------------------------------------------------------------------------------

/// `tetgenio::polygon`.
#[derive(Clone, Debug, Default)]
pub struct Polygon {
    pub vertexlist: Vec<i32>,
}

/// `tetgenio::facet`.
#[derive(Clone, Debug, Default)]
pub struct Facet {
    pub polygonlist: Vec<Polygon>,
    /// Three REALs per hole.
    pub holelist: Vec<Real>,
}

/// `tetgenio` (tetgen.h:114, 1.6.1): the fields that the ported paths read, with TetGen's names. Built from a
/// [`Plc`](crate::Plc) (or from a triangle surface); a missing list (TetGen's NULL) is `None`.
#[derive(Clone, Debug, Default)]
pub struct TetgenIo {
    pub firstnumber: i32,
    pub mesh_dim: i32,
    pub numberofpoints: i32,
    pub pointlist: Vec<Real>,
    pub numberofpointattributes: i32,
    pub pointattributelist: Vec<Real>,
    pub numberofpointmtrs: i32,
    pub pointmtrlist: Vec<Real>,
    pub pointmarkerlist: Option<Vec<i32>>,
    pub numberoffacets: i32,
    pub facetlist: Vec<Facet>,
    pub facetmarkerlist: Option<Vec<i32>>,
    pub numberofholes: i32,
    pub holelist: Vec<Real>,
    pub numberofregions: i32,
    /// Five REALs per region: x, y, z, attribute, maximum volume.
    pub regionlist: Vec<Real>,
    pub numberofedges: i32,
    pub edgelist: Vec<i32>,
    pub edgemarkerlist: Option<Vec<i32>>,
    pub numberoffacetconstraints: i32,
    pub facetconstraintlist: Vec<Real>,
    pub numberofsegmentconstraints: i32,
    pub segmentconstraintlist: Vec<Real>,
    pub subdomain_facets: Vec<crate::SubdomainFacet>,
    /// Always 0 here (only `-r` reads tets).
    pub numberoftetrahedronattributes: i32,
}

impl TetgenIo {
    /// The `tetgenio` of a [`Plc`](crate::Plc), field by field.
    pub fn from_plc(plc: &crate::Plc) -> TetgenIo {
        TetgenIo {
            firstnumber: plc.first_number,
            mesh_dim: plc.mesh_dim,
            numberofpoints: plc.points.len() as i32,
            pointlist: plc.points.iter().flatten().copied().collect(),
            numberofpointattributes: plc.num_point_attributes as i32,
            pointattributelist: plc.point_attributes.clone(),
            numberofpointmtrs: plc.num_point_metrics as i32,
            pointmtrlist: plc.point_metrics.clone(),
            pointmarkerlist: plc.point_markers.clone(),
            numberoffacets: plc.facets.len() as i32,
            facetlist: plc.facets.iter().map(|f| Facet { polygonlist: f.polygons.iter().map(|p| Polygon { vertexlist: p.clone() }).collect(), holelist: f.holes.iter().flatten().copied().collect() }).collect(),
            facetmarkerlist: plc.facet_markers.clone(),
            numberofholes: plc.holes.len() as i32,
            holelist: plc.holes.iter().flatten().copied().collect(),
            numberofregions: plc.regions.len() as i32,
            regionlist: plc.regions.iter().flat_map(|r| [r.point[0], r.point[1], r.point[2], r.attribute, r.max_volume]).collect(),
            numberofedges: plc.edges.len() as i32,
            edgelist: plc.edges.iter().flatten().copied().collect(),
            edgemarkerlist: plc.edge_markers.clone(),
            numberoffacetconstraints: plc.facet_constraints.len() as i32,
            facetconstraintlist: plc.facet_constraints.iter().flatten().copied().collect(),
            numberofsegmentconstraints: plc.segment_constraints.len() as i32,
            segmentconstraintlist: plc.segment_constraints.iter().flatten().copied().collect(),
            subdomain_facets: plc.subdomain_facets.clone(),
            numberoftetrahedronattributes: 0,
        }
    }
}

/// `tetgenbehavior` (1.6.1): TetGen's switches and parameters, with TetGen's defaults.
#[derive(Clone, Debug)]
pub struct Behavior {
    /// '-p', default 0.
    pub plc: i32,
    /// '-s', default 0.
    pub psc: i32,
    /// '-r', default 0.
    pub refine: i32,
    /// '-q', default 0.
    pub quality: i32,
    /// '-Y', default 0.
    pub nobisect: i32,
    /// '-D', default 0.
    pub cdt: i32,
    /// '-D#', default 7.
    pub cdtrefine: i32,
    /// '-R', default 0.
    pub coarsen: i32,
    /// '-w', default 0.
    pub weighted: i32,
    /// '-b', default 1.
    pub brio_hilbert: i32,
    /// '-L', default 0.
    pub flipinsert: i32,
    /// '-m', default 0.
    pub metric: i32,
    /// '-a', default 0.
    pub varvolume: i32,
    /// '-a', default 0.
    pub fixedvolume: i32,
    /// '-A', default 0.
    pub regionattrib: i32,
    /// '-i', default 0.
    pub insertaddpoints: i32,
    /// '-d', default 0.
    pub diagnose: i32,
    /// '-c', default 0.
    pub convex: i32,
    /// '-M', default 0.
    pub nomergefacet: i32,
    /// '-M', default 0.
    pub nomergevertex: i32,
    /// '-X', default 0.
    pub noexact: i32,
    /// '-X1', default 0.
    pub nostaticfilter: i32,
    /// '-z', default 0.
    pub zeroindex: i32,
    /// '-f', default 0.
    pub facesout: i32,
    /// '-e', default 0.
    pub edgesout: i32,
    /// '-n', default 0.
    pub neighout: i32,
    /// '-v', default 0.
    pub voroout: i32,
    /// '-g', default 0.
    pub meditview: i32,
    /// '-g2', default 0.
    pub out_mesh_to_nas: i32,
    /// '-k', default 0.
    pub vtkview: i32,
    /// '-k', default 0.
    pub vtksurfview: i32,
    /// '-B', default 0.
    pub nobound: i32,
    /// '-N', default 0.
    pub nonodewritten: i32,
    /// '-E', default 0.
    pub noelewritten: i32,
    /// '-F', default 0.
    pub nofacewritten: i32,
    /// '-I', default 0.
    pub noiterationnum: i32,
    /// '-J', default 0.
    pub nojettison: i32,
    /// '-C', default 0.
    pub docheck: i32,
    /// '-Q', default 0.
    pub quiet: i32,
    /// '-W', default 0.
    pub nowarning: i32,
    /// '-V', default 0.
    pub verbose: i32,
    /// '-K', default 0.
    pub nocoarsen: i32,
    /// '-G', default 0.
    pub nometricswritten: i32,
    /// '-x', default 4092.
    pub vertexperblock: i32,
    /// '-x', default 8188.
    pub tetrahedraperblock: i32,
    /// '-x', default 4092.
    pub shellfaceperblock: i32,
    /// '-Y/', default 2.
    pub supsteiner_level: i32,
    /// '-Y//', default 1.
    pub addsteiner_algo: i32,
    /// '-R', default 0.
    pub coarsen_param: i32,
    /// '-w', default 0.
    pub weighted_param: i32,
    /// default -1.
    pub fliplinklevel: i32,
    /// default -1.
    pub flipstarsize: i32,
    /// default 1.
    pub fliplinklevelinc: i32,
    /// default 0.
    pub flip_valid_angles: i32,
    /// '-O', default 3.
    pub opt_max_flip_level: i32,
    /// '-O/#', default 7.
    pub opt_scheme: i32,
    /// '-O//#', default 3.
    pub opt_iterations: i32,
    /// '-s', default 3.
    pub smooth_cirterion: i32,
    /// '-s', default 7.
    pub smooth_maxiter: i32,
    /// default 1.
    pub delmaxfliplevel: i32,
    /// '-o', default 1.
    pub order: i32,
    /// '-o/', default 0.
    pub reversetetori: i32,
    /// '-S', default -1.
    pub steinerleft: i32,
    /// '-U#', default 1000.
    pub unflip_queue_limit: i32,
    /// default 0.
    pub no_sort: i32,
    /// '-b///', default 52.
    pub hilbert_order: i32,
    /// '-b//', default 8.
    pub hilbert_limit: i32,
    /// '-b', default 64.
    pub brio_threshold: i32,
    /// '-b/', default 0.125.
    pub brio_ratio: Real,
    /// '-T', default 1.0e-8.
    pub epsilon: Real,
    /// '-p', default 179.9.
    pub facet_separate_ang_tol: Real,
    /// '-p/', default 179.9.
    pub collinear_ang_tol: Real,
    /// '-p//', default 15.0.
    pub facet_small_ang_tol: Real,
    /// '-a', default -1.0.
    pub maxvolume: Real,
    /// '-a', default -1.0.
    pub maxvolume_length: Real,
    /// '-q#', default 2.0.
    pub minratio: Real,
    /// '-q/#', default 3.5.
    pub mindihedral: Real,
    /// '-q//#', default 90.0.
    pub segment_enc_angle: Real,
    /// '-q///#', default 90.0.
    pub facet_enc_dihed_angle: Real,
    /// '-L#', default 0.0.
    pub min_edge_length: Real,
    /// '-L/#', default 0.0.
    pub growth_ratio: Real,
    /// default 1000.0.
    pub opt_max_asp_ratio: Real,
    /// default 100.0.
    pub opt_max_edge_ratio: Real,
    /// '-o/#', default 177.0.
    pub optmaxdihedral: Real,
    /// '-m#', default 1.0.
    pub metric_scale: Real,
    /// '-s', default 0.3.
    pub smooth_alpha: Real,
    /// '-R1/#', default 1.0.
    pub coarsen_percent: Real,
    /// '-r#', default 0.0.
    pub elem_growth_ratio: Real,
    /// '-r/#', default 0.333.
    pub refine_progress_ratio: Real,
    /// '-A2', default 0.
    pub convert_interior_subdomains_to_holes: i32,
    /// '-rS', default 0.
    pub use_volume_size_map: i32,
    /// '-GN', default 0.
    pub debug_out_steiner_tags: i32,
    /// '-GS', default 0.
    pub debug_volume_size_map: i32,
    /// `object`: the input file type (only `NODES` matters here; the port reads no files).
    pub object: ObjectType,
    /// Not a TetGen switch: emulate the Microsoft C runtime's `rand()` instead of glibc's (see
    /// `CRand`), to reproduce a TetGen built on Windows.
    pub msvc_rand: i32,
}

/// `tetgenbehavior::objecttype`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum ObjectType {
    #[default]
    Nodes,
    Poly,
    Off,
    Ply,
    Stl,
    Medit,
    Vtk,
    Mesh,
}

impl Default for Behavior {
    /// `tetgenbehavior()`.
    fn default() -> Self {
        Self {
            plc: 0,
            psc: 0,
            refine: 0,
            quality: 0,
            nobisect: 0,
            cdt: 0,
            cdtrefine: 7,
            coarsen: 0,
            weighted: 0,
            brio_hilbert: 1,
            flipinsert: 0,
            metric: 0,
            varvolume: 0,
            fixedvolume: 0,
            regionattrib: 0,
            insertaddpoints: 0,
            diagnose: 0,
            convex: 0,
            nomergefacet: 0,
            nomergevertex: 0,
            noexact: 0,
            nostaticfilter: 0,
            zeroindex: 0,
            facesout: 0,
            edgesout: 0,
            neighout: 0,
            voroout: 0,
            meditview: 0,
            out_mesh_to_nas: 0,
            vtkview: 0,
            vtksurfview: 0,
            nobound: 0,
            nonodewritten: 0,
            noelewritten: 0,
            nofacewritten: 0,
            noiterationnum: 0,
            nojettison: 0,
            docheck: 0,
            quiet: 0,
            nowarning: 0,
            verbose: 0,
            nocoarsen: 0,
            nometricswritten: 0,
            vertexperblock: 4092,
            tetrahedraperblock: 8188,
            shellfaceperblock: 4092,
            supsteiner_level: 2,
            addsteiner_algo: 1,
            coarsen_param: 0,
            weighted_param: 0,
            fliplinklevel: -1,
            flipstarsize: -1,
            fliplinklevelinc: 1,
            flip_valid_angles: 0,
            opt_max_flip_level: 3,
            opt_scheme: 7,
            opt_iterations: 3,
            smooth_cirterion: 3,
            smooth_maxiter: 7,
            delmaxfliplevel: 1,
            order: 1,
            reversetetori: 0,
            steinerleft: -1,
            unflip_queue_limit: 1000,
            no_sort: 0,
            hilbert_order: 52,
            hilbert_limit: 8,
            brio_threshold: 64,
            brio_ratio: 0.125,
            epsilon: 1.0e-8,
            facet_separate_ang_tol: 179.9,
            collinear_ang_tol: 179.9,
            facet_small_ang_tol: 15.0,
            maxvolume: -1.0,
            maxvolume_length: -1.0,
            minratio: 2.0,
            mindihedral: 3.5,
            segment_enc_angle: 90.0,
            facet_enc_dihed_angle: 90.0,
            min_edge_length: 0.0,
            growth_ratio: 0.0,
            opt_max_asp_ratio: 1000.0,
            opt_max_edge_ratio: 100.0,
            optmaxdihedral: 177.0,
            metric_scale: 1.0,
            smooth_alpha: 0.3,
            coarsen_percent: 1.0,
            elem_growth_ratio: 0.0,
            refine_progress_ratio: 0.333,
            convert_interior_subdomains_to_holes: 0,
            use_volume_size_map: 0,
            debug_out_steiner_tags: 0,
            debug_volume_size_map: 0,
            object: ObjectType::Nodes,
            msvc_rand: 0,
        }
    }
}

// ---------------------------------------------------------------------------------------------
// tetgenmesh
// ---------------------------------------------------------------------------------------------

/// `class tetgenmesh`. Field names are TetGen's.
pub struct TetgenMesh {
    pub inp: TetgenIo,
    pub b: Behavior,
    pub pred: Predicates,

    // Arenas (the storage of the memorypools).
    pub tets: Vec<TetRec>,
    /// `tet[8]`: per tet slot the encoded segments at its 6 edges (TetGen allocates this array lazily; here all NULL
    /// when TetGen's pointer would be NULL).
    pub tseg: Vec<[ShPtr; 6]>,
    pub shs: [Vec<ShellRec>; 2],
    pub pts: Vec<PointRec>,
    /// The coordinates of each point slot (`pointloop[0..3]`).
    pub px: Vec<[Real; 3]>,
    /// The point attributes (`pointloop[3 + i]`), `numpointattrib` per point slot.
    pub pattr: Vec<Real>,
    /// The element attributes (`elemattribute`), `numelemattrib` per tet slot.
    pub tattr: Vec<Real>,

    // Memorypools (bookkeeping).
    pub tetrahedrons: MemPool,
    pub subfaces: MemPool,
    pub subsegs: MemPool,
    pub points: MemPool,

    // Memorypools of bad elements (refinement) and flips.
    pub badtetrahedrons: ItemPool<TriFace>,
    pub badsubfacs: ItemPool<Face>,
    pub badsubsegs: ItemPool<Face>,
    pub flippool: ItemPool<BadFace>,
    /// `badface *flipstack` (index into `flippool`).
    pub flipstack: u32,
    /// (1.6.1) `unflip_queue_front`, `unflip_queue_tail`: a queue of unflippable faces in `flippool`.
    pub unflip_queue_front: u32,
    pub unflip_queue_tail: u32,
    /// `badtetrahedrons != NULL` (TetGen creates the pool in `improve_mesh()` and the refinement only).
    pub badtetrahedrons_on: bool,
    /// (1.6.1) `badqual_tets_pool`: the bad-quality tets of `improve_mesh()`, in 64 priority queues
    /// (`bt_queuefront`, `bt_queuetail`, `bt_nextnonemptyq`, `bt_firstnonemptyq`, `bt_recentq`; indices into the pool).
    pub badqual_tets_pool: ItemPool<BadFace>,
    pub bt_queuefront: [u32; 64],
    pub bt_queuetail: [u32; 64],
    pub bt_nextnonemptyq: [i32; 64],
    pub bt_firstnonemptyq: i32,
    pub bt_recentq: i32,
    /// (1.6.1) `unsplit_badtets`.
    pub unsplit_badtets: Vec<BadFace>,
    /// (Not in TetGen.) The quality checks of one `flip_edge_to_improve()` search, see `QualMemo`.
    pub qual_memo: QualMemo,
    /// (1.6.1, without `-Y`) `split_segments_pool`: the encroached segments, a stack (`stack_enc_segments`).
    pub split_segments_pool: ItemPool<BadFace>,
    pub stack_enc_segments: u32,
    /// (1.6.1, without `-Y`) `split_subfaces_pool`: the encroached subfaces (a stack, `stack_enc_subfaces`) and the
    /// bad-quality subfaces (64 priority queues: `queuefront`, `queuetail`, `nextnonemptyq`, `firstnonemptyq`,
    /// `recentq`; indices into the pool).
    pub split_subfaces_pool: ItemPool<BadFace>,
    pub stack_enc_subfaces: u32,
    pub queuefront: [u32; 64],
    pub queuetail: [u32; 64],
    pub nextnonemptyq: [i32; 64],
    pub firstnonemptyq: i32,
    pub recentq: i32,
    /// (1.6.1) `unsplit_segments`, `unsplit_subfaces`.
    pub unsplit_segments: Vec<BadFace>,
    pub unsplit_subfaces: Vec<BadFace>,
    /// (1.6.1) `segment_info_list`: per segment (by facet index) its smallest dihedral angle, smallest protecting
    /// radius, and the smallest face angles at its two ends (`create_segment_info_list`).
    pub segment_info_list: Vec<Real>,

    // Arraypools.
    pub tl: Lists<TriFace>,
    pub fl: Lists<Face>,
    pub pl: Lists<Point>,
    pub bl: Lists<BadFace>,

    /// Arrays of trifaces that `flipnm()` links from `abtets[i].tet` (TetGen stores a `triface *`
    /// there). Allocated with `new_tmp_tets`, freed with `free_tmp_tets`.
    pub tmptets: Lists<TriFace>,

    // Maps for mesh refinement.
    pub idx2facetlist: Vec<i32>,
    pub facetverticeslist: Vec<Point>,
    pub segmentendpointslist: Vec<Point>,
    /// (1.6.1) The ridge-vertex-to-segment map: the other endpoints of the segments at the vertex with point mark `i`
    /// are `segment_ridge_vertex_list[idx_segment_ridge_vertex_list[i]..idx_segment_ridge_vertex_list[i + 1]]`.
    pub idx_segment_ridge_vertex_list: Vec<i32>,
    pub segment_ridge_vertex_list: Vec<Point>,
    /// (1.6.1) The segment-to-facet map (`create_segment_facet_map()`), empty (NULL) until refinement.
    pub idx_segment_facet_list: Vec<i32>,
    pub segment_facet_list: Vec<i32>,
    /// (1.6.1) The ridge-vertex-to-facet map (`makefacetverticesmap()`), empty (NULL) until refinement.
    pub idx_ridge_vertex_facet_list: Vec<i32>,
    pub ridge_vertex_facet_list: Vec<i32>,
    /// (1.6.1) Segments and subfaces skipped because of self-intersections (`arraypool *`, NULL when empty and never
    /// created: `None`).
    pub skipped_segment_list: Option<Vec<BadFace>>,
    pub skipped_facet_list: Option<Vec<BadFace>>,
    /// Not in TetGen: set when `add_steinerpt_to_recover_edge()` could not split a missing segment.
    pub segment_split_failed: bool,
    /// Not in TetGen: where TetGen 1.6.1 cannot split a missing segment, split it at its midpoint, as TetGen 1.5.1
    /// does (see `run_tetgen()` in lib.rs).
    pub midpoint_splits: bool,

    pub recenttet: TriFace,
    pub recentsh: Face,

    /// `cave_oldtet_list`: the old tets of a Bowyer-Watson cavity (`insert_vertex_bw`), tets only.
    pub cave_oldtet_list: Vec<u32>,
    /// `highordertable` (`-o2`): per tet slot, the points at the midpoints of its six edges (TetGen keeps a pointer to
    /// them in `tet[11]`), in the order of `ver2edge`.
    pub highordertable: Vec<[Point; 6]>,
    /// `_bw_faces[64][64]`: the faces of a cavity indexed by their local vertex indices (`insert_vertex_bw`).
    pub bw_faces: Vec<TriFace>,
    /// The array of `insert_vertex_bw` for cavities of 64 to 1023 vertices (all NULL between calls).
    pub bw_faces_big: Vec<TriFace>,
    /// `_above_points[3]`: three points beside the bounding box centre (`dummypoint`), for coplanar tests.
    pub above_points: [Point; 3],
    /// `_above_point`: the one chosen by `set_above_point3()`.
    pub above_point: Point,
    /// The C library's `rand()` state: global in TetGen, so one sequence per mesh, continued across calls until the
    /// next `srand()`.
    pub(crate) crand: CRand,

    // Various variables.
    pub numpointattrib: i32,
    pub numelemattrib: i32,
    pub sizeoftensor: i32,
    pub checksubsegflag: i32,
    pub checksubfaceflag: i32,
    pub checkconstraints: i32,
    pub nonconvex: i32,
    pub autofliplinklevel: i32,
    pub useinsertradius: i32,
    pub samples: i64,
    pub randomseed: u64,
    pub cosmaxdihed: Real,
    pub cosmindihed: Real,
    pub cossmtdihed: Real,
    pub cosslidihed: Real,
    pub boundary_recovery_flag: i32,
    pub number_of_facets: i32,
    pub segmentendpointslist_length: i32,
    pub subdomains: i32,
    /// The region attribute of each subdomain (`subdomain_markers`, set by `carveholes` with `-A`).
    pub subdomain_markers: Vec<i32>,
    /// The cosine value of large dihedral (135 degree).
    pub cos_large_dihed: Real,
    /// = 10 x b->opt_max_asp_ratio.
    pub opt_max_sliver_asp_ratio: Real,
    /// The angle corresponds to b->minratio.
    pub minratio_ang: Real,
    /// The minimum input dihedral angle.
    pub min_input_facet_dihed: Real,
    pub cos_facet_separate_ang_tol: Real,
    pub cos_collinear_ang_tol: Real,
    pub cos_flip_valid_ang_tol: Real,
    pub cos_flip_valid_dihed_ang_tol: Real,
    /// -q//# b->segment_enc_angle.
    pub cos_segment_enc_angle: Real,
    /// -q///# b->facet_enc_dihed_angle.
    pub cos_facet_enc_dihed_angle: Real,
    /// -r sum of all tet volumes.
    pub total_ele_volume: Real,
    /// Calculated by qualitystatistics().
    pub big_radius_edge_ratio: Real,
    /// Save the smallest insertion radius.
    pub smallest_insradius: Real,
    pub elem_limit: i64,
    /// Number of attempted insertions.
    pub insert_point_count: i64,
    /// The next report event.
    pub report_refine_progress: i64,
    /// Number of points after last report event.
    pub last_point_count: i64,
    /// Number of insertions after last report event.
    pub last_insertion_count: i64,
    pub tetprism_vol_sum: Real,
    pub longest: Real,
    pub minedgelength: Real,
    pub xmax: Real,
    pub xmin: Real,
    pub ymax: Real,
    pub ymin: Real,
    pub zmax: Real,
    pub zmin: Real,

    // Counters.
    pub insegments: i64,
    pub hullsize: i64,
    pub meshedges: i64,
    pub meshhulledges: i64,
    pub steinerleft: i64,
    pub dupverts: i64,
    pub unuverts: i64,
    /// Are there duplicated facets?
    pub duplicated_facets_count: i64,
    pub nonregularcount: i64,
    pub st_segref_count: i64,
    pub st_facref_count: i64,
    pub st_volref_count: i64,
    pub fillregioncount: i64,
    pub cavitycount: i64,
    pub cavityexpcount: i64,
    pub flip14count: i64,
    pub flip26count: i64,
    pub flipn2ncount: i64,
    pub flip23count: i64,
    pub flip32count: i64,
    pub flip44count: i64,
    pub flip41count: i64,
    pub flip31count: i64,
    pub flip22count: i64,
    pub recover_delaunay_count: i64,
    pub opt_flips_count: i64,
    pub opt_collapse_count: i64,
    pub opt_smooth_count: i64,
    pub totalworkmemory: u64,

    // Hilbert sort tables (members in TetGen).
    pub transgc: [[[i32; 8]; 3]; 8],
    pub tsb1mod3: [i32; 8],
}

impl TetgenMesh {
    /// `tetgenmesh()` / `initializetetgenmesh()`.
    pub fn new(inp: TetgenIo, b: Behavior) -> Self {
        // (A C program starts as if `srand(1)` had been called.)
        let crand = CRand::srand(1, b.msvc_rand != 0);
        Self {
            inp,
            b,
            pred: Predicates::default(),
            tets: Vec::new(),
            tseg: Vec::new(),
            shs: [Vec::new(), Vec::new()],
            pts: Vec::new(),
            px: Vec::new(),
            pattr: Vec::new(),
            tattr: Vec::new(),
            tetrahedrons: MemPool::new(1),
            subfaces: MemPool::new(1),
            subsegs: MemPool::new(1),
            points: MemPool::new(2),
            badtetrahedrons: ItemPool::default(),
            badsubfacs: ItemPool::default(),
            badsubsegs: ItemPool::default(),
            flippool: ItemPool::default(),
            flipstack: 0,
            unflip_queue_front: 0,
            unflip_queue_tail: 0,
            badtetrahedrons_on: false,
            badqual_tets_pool: ItemPool::default(),
            bt_queuefront: [NULL; 64],
            bt_queuetail: [NULL; 64],
            bt_nextnonemptyq: [0; 64],
            bt_firstnonemptyq: -1,
            bt_recentq: -1,
            unsplit_badtets: Vec::new(),
            qual_memo: QualMemo::default(),
            split_segments_pool: ItemPool::default(),
            stack_enc_segments: NULL,
            split_subfaces_pool: ItemPool::default(),
            stack_enc_subfaces: NULL,
            queuefront: [NULL; 64],
            queuetail: [NULL; 64],
            nextnonemptyq: [0; 64],
            firstnonemptyq: -1,
            recentq: -1,
            unsplit_segments: Vec::new(),
            unsplit_subfaces: Vec::new(),
            segment_info_list: Vec::new(),
            tl: Lists::with_members(N_TL_MEMBERS),
            fl: Lists::with_members(N_FL_MEMBERS),
            pl: Lists::with_members(N_PL_MEMBERS),
            bl: Lists::with_members(N_BL_MEMBERS),
            tmptets: Lists::with_members(0),
            idx2facetlist: Vec::new(),
            facetverticeslist: Vec::new(),
            segmentendpointslist: Vec::new(),
            idx_segment_ridge_vertex_list: Vec::new(),
            segment_ridge_vertex_list: Vec::new(),
            idx_segment_facet_list: Vec::new(),
            segment_facet_list: Vec::new(),
            idx_ridge_vertex_facet_list: Vec::new(),
            ridge_vertex_facet_list: Vec::new(),
            skipped_segment_list: None,
            skipped_facet_list: None,
            segment_split_failed: false,
            midpoint_splits: false,
            recenttet: TriFace::default(),
            recentsh: Face::default(),
            cave_oldtet_list: Vec::new(),
            highordertable: Vec::new(),
            bw_faces: vec![TriFace::default(); 4096],
            bw_faces_big: Vec::new(),
            above_points: [NULL; 3],
            above_point: NULL,
            crand,
            numpointattrib: 0,
            numelemattrib: 0,
            sizeoftensor: 0,
            checksubsegflag: 0,
            checksubfaceflag: 0,
            checkconstraints: 0,
            nonconvex: 0,
            autofliplinklevel: 1,
            useinsertradius: 0,
            samples: 0,
            randomseed: 1,
            cosmaxdihed: 0.0,
            cosmindihed: 0.0,
            cossmtdihed: 0.0,
            cosslidihed: 0.0,
            boundary_recovery_flag: 0,
            number_of_facets: 0,
            segmentendpointslist_length: 0,
            subdomains: 0,
            subdomain_markers: Vec::new(),
            cos_large_dihed: 0.0,
            opt_max_sliver_asp_ratio: 0.0,
            minratio_ang: 0.0,
            min_input_facet_dihed: PI,
            cos_facet_separate_ang_tol: (179.9 / 180. * PI).cos(),
            cos_collinear_ang_tol: (179.9 / 180. * PI).cos(),
            cos_flip_valid_ang_tol: (179.97 / 180. * PI).cos(),
            cos_flip_valid_dihed_ang_tol: (179.97 / 180. * PI).cos(),
            cos_segment_enc_angle: (90.0 / 180.0 * PI).cos(),
            cos_facet_enc_dihed_angle: (90.0 / 180.0 * PI).cos(),
            total_ele_volume: 0.0,
            big_radius_edge_ratio: 100.0,
            smallest_insradius: 1.0e30,
            elem_limit: 0,
            insert_point_count: 0,
            report_refine_progress: 0,
            last_point_count: 0,
            last_insertion_count: 0,
            tetprism_vol_sum: 0.0,
            longest: 0.0,
            minedgelength: 0.0,
            xmax: 0.0,
            xmin: 0.0,
            ymax: 0.0,
            ymin: 0.0,
            zmax: 0.0,
            zmin: 0.0,
            insegments: 0,
            hullsize: 0,
            meshedges: 0,
            meshhulledges: 0,
            steinerleft: -1,
            dupverts: 0,
            unuverts: 0,
            duplicated_facets_count: 0,
            nonregularcount: 0,
            st_segref_count: 0,
            st_facref_count: 0,
            st_volref_count: 0,
            fillregioncount: 0,
            cavitycount: 0,
            cavityexpcount: 0,
            flip14count: 0,
            flip26count: 0,
            flipn2ncount: 0,
            flip23count: 0,
            flip32count: 0,
            flip44count: 0,
            flip41count: 0,
            flip31count: 0,
            flip22count: 0,
            recover_delaunay_count: 0,
            opt_flips_count: 0,
            opt_collapse_count: 0,
            opt_smooth_count: 0,
            totalworkmemory: 0,
            transgc: [[[0; 8]; 3]; 8],
            tsb1mod3: [0; 8],
        }
    }

    // -----------------------------------------------------------------------------------------
    // Record access
    // -----------------------------------------------------------------------------------------

    #[inline]
    pub fn t(&self, tet: u32) -> &TetRec {
        &self.tets[tet as usize]
    }
    #[inline]
    pub fn prefetch_tet(&self, tet: u32) {
        // A hint only (no effect on results): the record is read soon, e.g. queued in a cavity search.
        #[cfg(target_arch = "x86_64")]
        if let Some(r) = self.tets.get(tet as usize) {
            unsafe { std::arch::x86_64::_mm_prefetch::<{ std::arch::x86_64::_MM_HINT_T0 }>((r as *const TetRec).cast()) };
        }
        #[cfg(not(target_arch = "x86_64"))]
        let _ = tet;
    }
    #[inline]
    pub fn tm(&mut self, tet: u32) -> &mut TetRec {
        &mut self.tets[tet as usize]
    }
    #[inline]
    pub fn s(&self, sh: u32) -> &ShellRec {
        &self.shs[(sh & 1) as usize][(sh >> 1) as usize]
    }
    #[inline]
    pub fn sm(&mut self, sh: u32) -> &mut ShellRec {
        &mut self.shs[(sh & 1) as usize][(sh >> 1) as usize]
    }
    #[inline]
    pub fn p(&self, p: Point) -> &PointRec {
        &self.pts[p as usize]
    }
    #[inline]
    pub fn pm(&mut self, p: Point) -> &mut PointRec {
        &mut self.pts[p as usize]
    }
    /// The coordinates of a point (`pt[0..3]`), copied.
    #[inline]
    pub fn pt(&self, p: Point) -> [Real; 3] {
        self.px[p as usize]
    }
    /// Mutable coordinates of a point.
    #[inline]
    pub fn pt_mut(&mut self, p: Point) -> &mut [Real; 3] {
        &mut self.px[p as usize]
    }
    /// The memorypool of a shell pool selector.
    #[inline]
    pub fn shpool(&mut self, pool: ShPool) -> &mut MemPool {
        if pool == SUBFACES { &mut self.subfaces } else { &mut self.subsegs }
    }

    /// Allocates a triface array for `flipnm()`; its id fits in `TriFace.tet`.
    pub fn new_tmp_tets(&mut self, n: usize) -> u32 {
        let id = self.tmptets.alloc();
        self.tmptets[id].resize(n, TriFace::default());
        id.0 as u32
    }
    pub fn free_tmp_tets(&mut self, id: u32) {
        self.tmptets.free(TL(id as usize));
    }
    #[inline]
    pub fn tmp_tets(&mut self, id: u32) -> &mut Vec<TriFace> {
        &mut self.tmptets[TL(id as usize)]
    }

    // -----------------------------------------------------------------------------------------
    // Robust predicates on points (`orient3d(pa, pb, pc, pd)` etc. with `point` arguments) and on
    // raw coordinates (`_c`, for TetGen's local `REAL[3]` arrays).
    // -----------------------------------------------------------------------------------------

    #[inline]
    pub fn orient3d(&self, pa: Point, pb: Point, pc: Point, pd: Point) -> Real {
        self.pred.orient3d(&self.px[pa as usize], &self.px[pb as usize], &self.px[pc as usize], &self.px[pd as usize])
    }
    #[inline]
    pub fn orient3d_c(&self, pa: &[Real; 3], pb: &[Real; 3], pc: &[Real; 3], pd: &[Real; 3]) -> Real {
        self.pred.orient3d(pa, pb, pc, pd)
    }
    #[inline]
    pub fn insphere(&self, pa: Point, pb: Point, pc: Point, pd: Point, pe: Point) -> Real {
        self.pred.insphere(&self.px[pa as usize], &self.px[pb as usize], &self.px[pc as usize], &self.px[pd as usize], &self.px[pe as usize])
    }
    #[allow(clippy::too_many_arguments)]
    #[inline]
    pub fn orient4d(&self, pa: Point, pb: Point, pc: Point, pd: Point, pe: Point, ah: Real, bh: Real, ch: Real, dh: Real, eh: Real) -> Real {
        self.pred.orient4d(&self.px[pa as usize], &self.px[pb as usize], &self.px[pc as usize], &self.px[pd as usize], &self.px[pe as usize], ah, bh, ch, dh, eh)
    }

    // -----------------------------------------------------------------------------------------
    // Primitives for tetrahedra
    // -----------------------------------------------------------------------------------------

    #[inline]
    pub fn bond(&mut self, t1: TriFace, t2: TriFace) {
        self.tets[t1.tet as usize].nb[t1.ver & 3] = encode2(t2.tet, TBL.bondtbl[t1.ver][t2.ver]);
        self.tets[t2.tet as usize].nb[t2.ver & 3] = encode2(t1.tet, TBL.bondtbl[t2.ver][t1.ver]);
    }
    #[inline]
    pub fn dissolve(&mut self, t: TriFace) {
        self.tets[t.tet as usize].nb[t.ver & 3] = NULL;
    }
    #[inline]
    pub fn fsym(&self, t1: TriFace) -> TriFace {
        let mut t2 = decode(self.tets[t1.tet as usize].nb[t1.ver & 3]);
        t2.ver = TBL.fsymtbl[t1.ver][t2.ver];
        t2
    }
    #[inline]
    pub fn fsymself(&self, t: &mut TriFace) {
        *t = self.fsym(*t);
    }
    #[inline]
    pub fn fnext(&self, t1: TriFace) -> TriFace {
        let mut t2 = decode(self.tets[t1.tet as usize].nb[TBL.facepivot1[t1.ver]]);
        t2.ver = TBL.facepivot2[t1.ver][t2.ver];
        t2
    }
    #[inline]
    pub fn fnextself(&self, t: &mut TriFace) {
        *t = self.fnext(*t);
    }
    #[inline]
    pub fn org(&self, t: TriFace) -> Point {
        self.tets[t.tet as usize].v[ORGPIVOT[t.ver] - 4]
    }
    #[inline]
    pub fn dest(&self, t: TriFace) -> Point {
        self.tets[t.tet as usize].v[DESTPIVOT[t.ver] - 4]
    }
    #[inline]
    pub fn apex(&self, t: TriFace) -> Point {
        self.tets[t.tet as usize].v[APEXPIVOT[t.ver] - 4]
    }
    #[inline]
    pub fn oppo(&self, t: TriFace) -> Point {
        self.tets[t.tet as usize].v[OPPOPIVOT[t.ver] - 4]
    }
    #[inline]
    pub fn setorg(&mut self, t: TriFace, p: Point) {
        self.tets[t.tet as usize].v[ORGPIVOT[t.ver] - 4] = p;
    }
    #[inline]
    pub fn setdest(&mut self, t: TriFace, p: Point) {
        self.tets[t.tet as usize].v[DESTPIVOT[t.ver] - 4] = p;
    }
    #[inline]
    pub fn setapex(&mut self, t: TriFace, p: Point) {
        self.tets[t.tet as usize].v[APEXPIVOT[t.ver] - 4] = p;
    }
    #[inline]
    pub fn setoppo(&mut self, t: TriFace, p: Point) {
        self.tets[t.tet as usize].v[OPPOPIVOT[t.ver] - 4] = p;
    }
    /// The `setvertices(t, torg, tdest, tapex, toppo)` macro.
    #[inline]
    pub fn setvertices(&mut self, t: TriFace, torg: Point, tdest: Point, tapex: Point, toppo: Point) {
        let v = &mut self.tets[t.tet as usize].v;
        v[ORGPIVOT[t.ver] - 4] = torg;
        v[DESTPIVOT[t.ver] - 4] = tdest;
        v[APEXPIVOT[t.ver] - 4] = tapex;
        v[OPPOPIVOT[t.ver] - 4] = toppo;
    }

    #[inline]
    pub fn elemattribute(&self, tet: u32, i: i32) -> Real {
        self.tattr[tet as usize * self.numelemattrib as usize + i as usize]
    }
    #[inline]
    pub fn setelemattribute(&mut self, tet: u32, i: i32, value: Real) {
        let n = self.numelemattrib as usize;
        self.tattr[tet as usize * n + i as usize] = value;
    }
    /// `point[3 + i]`: attribute `i` of a point.
    #[inline]
    pub fn pointattr(&self, p: Point, i: i32) -> Real {
        self.pattr[p as usize * self.numpointattrib as usize + i as usize]
    }
    #[inline]
    pub fn setpointattr(&mut self, p: Point, i: i32, value: Real) {
        let n = self.numpointattrib as usize;
        self.pattr[p as usize * n + i as usize] = value;
    }
    #[inline]
    pub fn volumebound(&self, tet: u32) -> Real {
        self.tets[tet as usize].volbound
    }
    #[inline]
    pub fn setvolumebound(&mut self, tet: u32, value: Real) {
        self.tets[tet as usize].volbound = value;
    }
    #[inline]
    pub fn setelemmarker(&mut self, tet: u32, value: i32) {
        self.tets[tet as usize].marker = value;
    }
    #[inline]
    pub fn infect(&mut self, t: TriFace) {
        self.tets[t.tet as usize].marker |= 1;
    }
    #[inline]
    pub fn uninfect(&mut self, t: TriFace) {
        self.tets[t.tet as usize].marker &= !1;
    }
    #[inline]
    pub fn infected(&self, t: TriFace) -> bool {
        (self.tets[t.tet as usize].marker & 1) != 0
    }
    #[inline]
    pub fn marktest(&mut self, t: TriFace) {
        self.tets[t.tet as usize].marker |= 2;
    }
    #[inline]
    pub fn unmarktest(&mut self, t: TriFace) {
        self.tets[t.tet as usize].marker &= !2;
    }
    #[inline]
    pub fn marktested(&self, t: TriFace) -> bool {
        (self.tets[t.tet as usize].marker & 2) != 0
    }
    #[inline]
    pub fn markface(&mut self, t: TriFace) {
        self.tets[t.tet as usize].marker |= 4 << (t.ver & 3);
    }
    #[inline]
    pub fn unmarkface(&mut self, t: TriFace) {
        self.tets[t.tet as usize].marker &= !(4 << (t.ver & 3));
    }
    #[inline]
    pub fn facemarked(&self, t: TriFace) -> bool {
        (self.tets[t.tet as usize].marker & (4 << (t.ver & 3))) != 0
    }
    #[inline]
    pub fn marktest2(&mut self, t: TriFace) {
        self.tets[t.tet as usize].marker |= 4096;
    }
    #[inline]
    pub fn unmarktest2(&mut self, t: TriFace) {
        self.tets[t.tet as usize].marker &= !4096;
    }
    #[inline]
    pub fn marktest2ed(&self, t: TriFace) -> bool {
        (self.tets[t.tet as usize].marker & 4096) != 0
    }
    #[inline]
    pub fn elemcounter(&self, t: TriFace) -> i32 {
        self.tets[t.tet as usize].marker >> 16
    }
    #[inline]
    pub fn setelemcounter(&mut self, t: TriFace, value: i32) {
        let mut c = self.tets[t.tet as usize].marker;
        c &= 65535;
        c |= value << 16;
        self.tets[t.tet as usize].marker = c;
    }
    #[inline]
    pub fn increaseelemcounter(&mut self, t: TriFace) {
        let c = self.elemcounter(t);
        self.setelemcounter(t, c + 1);
    }
    #[inline]
    pub fn decreaseelemcounter(&mut self, t: TriFace) {
        let c = self.elemcounter(t);
        self.setelemcounter(t, c - 1);
    }
    #[inline]
    pub fn ishulltet(&self, t: TriFace) -> bool {
        self.tets[t.tet as usize].v[3] == DUMMYPOINT
    }
    #[inline]
    pub fn isdeadtet(&self, t: TriFace) -> bool {
        t.tet == NULL || self.tets[t.tet as usize].v[0] == NULL
    }

    // -----------------------------------------------------------------------------------------
    // Primitives for subfaces and subsegments
    // -----------------------------------------------------------------------------------------

    #[inline]
    pub fn sbond(&mut self, s1: Face, s2: Face) {
        self.sm(s1.sh).nb[s1.shver >> 1] = sencode(s2);
        self.sm(s2.sh).nb[s2.shver >> 1] = sencode(s1);
    }
    #[inline]
    pub fn sbond1(&mut self, s1: Face, s2: Face) {
        self.sm(s1.sh).nb[s1.shver >> 1] = sencode(s2);
    }
    #[inline]
    pub fn sdissolve(&mut self, s: Face) {
        self.sm(s.sh).nb[s.shver >> 1] = NULL;
    }
    #[inline]
    pub fn spivot(&self, s1: Face) -> Face {
        sdecode(self.s(s1.sh).nb[s1.shver >> 1])
    }
    #[inline]
    pub fn spivotself(&self, s: &mut Face) {
        *s = sdecode(self.s(s.sh).nb[s.shver >> 1]);
    }
    #[inline]
    pub fn sorg(&self, s: Face) -> Point {
        self.s(s.sh).v[SORGPIVOT[s.shver] - 3]
    }
    #[inline]
    pub fn sdest(&self, s: Face) -> Point {
        self.s(s.sh).v[SDESTPIVOT[s.shver] - 3]
    }
    #[inline]
    pub fn sapex(&self, s: Face) -> Point {
        self.s(s.sh).v[SAPEXPIVOT[s.shver] - 3]
    }
    #[inline]
    pub fn setsorg(&mut self, s: Face, p: Point) {
        self.sm(s.sh).v[SORGPIVOT[s.shver] - 3] = p;
    }
    #[inline]
    pub fn setsdest(&mut self, s: Face, p: Point) {
        self.sm(s.sh).v[SDESTPIVOT[s.shver] - 3] = p;
    }
    #[inline]
    pub fn setsapex(&mut self, s: Face, p: Point) {
        self.sm(s.sh).v[SAPEXPIVOT[s.shver] - 3] = p;
    }
    /// The `setshvertices(s, pa, pb, pc)` macro.
    #[inline]
    pub fn setshvertices(&mut self, s: Face, pa: Point, pb: Point, pc: Point) {
        self.setsorg(s, pa);
        self.setsdest(s, pb);
        self.setsapex(s, pc);
    }
    #[inline]
    pub fn areabound(&self, s: Face) -> Real {
        self.s(s.sh).areabound
    }
    #[inline]
    pub fn setareabound(&mut self, s: Face, value: Real) {
        self.sm(s.sh).areabound = value;
    }
    #[inline]
    pub fn shellmark(&self, s: Face) -> i32 {
        self.s(s.sh).mark
    }
    #[inline]
    pub fn setshellmark(&mut self, s: Face, value: i32) {
        self.sm(s.sh).mark = value;
    }
    #[inline]
    pub fn sinfect(&mut self, s: Face) {
        self.sm(s.sh).flags |= 1;
    }
    #[inline]
    pub fn suninfect(&mut self, s: Face) {
        self.sm(s.sh).flags &= !1;
    }
    #[inline]
    pub fn sinfected(&self, s: Face) -> bool {
        (self.s(s.sh).flags & 1) != 0
    }
    #[inline]
    pub fn smarktest(&mut self, s: Face) {
        self.sm(s.sh).flags |= 2;
    }
    #[inline]
    pub fn sunmarktest(&mut self, s: Face) {
        self.sm(s.sh).flags &= !2;
    }
    #[inline]
    pub fn smarktested(&self, s: Face) -> bool {
        (self.s(s.sh).flags & 2) != 0
    }
    #[inline]
    pub fn smarktest2(&mut self, s: Face) {
        self.sm(s.sh).flags |= 4;
    }
    #[inline]
    pub fn sunmarktest2(&mut self, s: Face) {
        self.sm(s.sh).flags &= !4;
    }
    #[inline]
    pub fn smarktest2ed(&self, s: Face) -> bool {
        (self.s(s.sh).flags & 4) != 0
    }
    #[inline]
    pub fn smarktest3(&mut self, s: Face) {
        self.sm(s.sh).flags |= 8;
    }
    #[inline]
    pub fn smarktest3ed(&self, s: Face) -> bool {
        (self.s(s.sh).flags & 8) != 0
    }
    #[inline]
    pub fn setfacetindex(&mut self, s: Face, value: i32) {
        self.sm(s.sh).facetindex = value;
    }
    #[inline]
    pub fn getfacetindex(&self, s: Face) -> i32 {
        self.s(s.sh).facetindex
    }

    // -----------------------------------------------------------------------------------------
    // Primitives for interacting tetrahedra and subfaces
    // -----------------------------------------------------------------------------------------

    #[inline]
    pub fn tsbond(&mut self, t: TriFace, s: Face) {
        self.tets[t.tet as usize].sub[t.ver & 3] = sencode2(s.sh, TBL.tsbondtbl[t.ver][s.shver]);
        self.sm(s.sh).tet[s.shver & 1] = encode2(t.tet, TBL.stbondtbl[t.ver][s.shver]);
    }
    /// `tspivot(t, s)`: the subface at `t`, or `sh == NULL`.
    #[inline]
    pub fn tspivot(&self, t: TriFace) -> Face {
        let mut s = sdecode(self.tets[t.tet as usize].sub[t.ver & 3]);
        if s.sh == NULL {
            return Face::default();
        }
        s.shver = TBL.tspivottbl[t.ver][s.shver];
        s
    }
    /// The `issubface(t)` macro.
    #[inline]
    pub fn issubface(&self, t: TriFace) -> bool {
        self.tets[t.tet as usize].sub[t.ver & 3] != NULL
    }
    /// `stpivot(s, t)`: the tet at `s`, or `tet == NULL`.
    #[inline]
    pub fn stpivot(&self, s: Face) -> TriFace {
        let mut t = decode(self.s(s.sh).tet[s.shver & 1]);
        if t.tet == NULL {
            return t;
        }
        t.ver = TBL.stpivottbl[t.ver][s.shver];
        t
    }
    /// The `isshtet(s)` macro.
    #[inline]
    pub fn isshtet(&self, s: Face) -> bool {
        self.s(s.sh).tet[s.shver & 1] != NULL
    }
    #[inline]
    pub fn tsdissolve(&mut self, t: TriFace) {
        self.tets[t.tet as usize].sub[t.ver & 3] = NULL;
    }
    #[inline]
    pub fn stdissolve(&mut self, s: Face) {
        let r = self.sm(s.sh);
        r.tet[0] = NULL;
        r.tet[1] = NULL;
    }

    // -----------------------------------------------------------------------------------------
    // Primitives for interacting subfaces and segments
    // -----------------------------------------------------------------------------------------

    #[inline]
    pub fn ssbond(&mut self, s: Face, edge: Face) {
        self.sm(s.sh).seg[s.shver >> 1] = sencode(edge);
        self.sm(edge.sh).nb[0] = sencode(s);
    }
    #[inline]
    pub fn ssdissolve(&mut self, s: Face) {
        self.sm(s.sh).seg[s.shver >> 1] = NULL;
    }
    #[inline]
    pub fn sspivot(&self, s: Face) -> Face {
        sdecode(self.s(s.sh).seg[s.shver >> 1])
    }
    /// The `isshsubseg(s)` macro.
    #[inline]
    pub fn isshsubseg(&self, s: Face) -> bool {
        self.s(s.sh).seg[s.shver >> 1] != NULL
    }

    // -----------------------------------------------------------------------------------------
    // Primitives for interacting tetrahedra and segments
    // -----------------------------------------------------------------------------------------

    #[inline]
    pub fn tssbond1(&mut self, t: TriFace, s: Face) {
        self.tseg[t.tet as usize][VER2EDGE[t.ver]] = sencode(s);
    }
    #[inline]
    pub fn sstbond1(&mut self, s: Face, t: TriFace) {
        self.sm(s.sh).tet[0] = encode(t);
    }
    #[inline]
    pub fn tssdissolve1(&mut self, t: TriFace) {
        self.tseg[t.tet as usize][VER2EDGE[t.ver]] = NULL;
    }
    #[inline]
    pub fn sstdissolve1(&mut self, s: Face) {
        self.sm(s.sh).tet[0] = NULL;
    }
    /// `tsspivot1(t, s)`: the segment at the edge of `t`, or `sh == NULL`.
    #[inline]
    pub fn tsspivot1(&self, t: TriFace) -> Face {
        sdecode(self.tseg[t.tet as usize][VER2EDGE[t.ver]])
    }
    /// The `issubseg(t)` macro.
    #[inline]
    pub fn issubseg(&self, t: TriFace) -> bool {
        self.tseg[t.tet as usize][VER2EDGE[t.ver]] != NULL
    }
    #[inline]
    pub fn sstpivot1(&self, s: Face) -> TriFace {
        decode(self.s(s.sh).tet[0])
    }

    // -----------------------------------------------------------------------------------------
    // Primitives for points
    // -----------------------------------------------------------------------------------------

    #[inline]
    pub fn pointmark(&self, pt: Point) -> i32 {
        self.pts[pt as usize].mark
    }
    #[inline]
    pub fn setpointmark(&mut self, pt: Point, value: i32) {
        self.pts[pt as usize].mark = value;
    }
    #[inline]
    pub fn pointtype(&self, pt: Point) -> VertType {
        self.pts[pt as usize].flags >> 8
    }
    #[inline]
    pub fn setpointtype(&mut self, pt: Point, value: VertType) {
        let f = &mut self.pts[pt as usize].flags;
        *f = (value << 8) + (*f & 255);
    }
    #[inline]
    pub fn pinfect(&mut self, pt: Point) {
        self.pts[pt as usize].flags |= 1;
    }
    #[inline]
    pub fn puninfect(&mut self, pt: Point) {
        self.pts[pt as usize].flags &= !1;
    }
    #[inline]
    pub fn pinfected(&self, pt: Point) -> bool {
        (self.pts[pt as usize].flags & 1) != 0
    }
    #[inline]
    pub fn pmarktest(&mut self, pt: Point) {
        self.pts[pt as usize].flags |= 2;
    }
    #[inline]
    pub fn punmarktest(&mut self, pt: Point) {
        self.pts[pt as usize].flags &= !2;
    }
    #[inline]
    pub fn pmarktested(&self, pt: Point) -> bool {
        (self.pts[pt as usize].flags & 2) != 0
    }
    #[inline]
    pub fn pmarktest2(&mut self, pt: Point) {
        self.pts[pt as usize].flags |= 4;
    }
    #[inline]
    pub fn punmarktest2(&mut self, pt: Point) {
        self.pts[pt as usize].flags &= !4;
    }
    #[inline]
    pub fn pmarktest2ed(&self, pt: Point) -> bool {
        (self.pts[pt as usize].flags & 4) != 0
    }
    #[inline]
    pub fn pmarktest3(&mut self, pt: Point) {
        self.pts[pt as usize].flags |= 8;
    }
    #[inline]
    pub fn punmarktest3(&mut self, pt: Point) {
        self.pts[pt as usize].flags &= !8;
    }
    #[inline]
    pub fn pmarktest3ed(&self, pt: Point) -> bool {
        (self.pts[pt as usize].flags & 8) != 0
    }
    /// The geometry tag of the point (`-s`; 1.6.1 also uses it as a local index in `insert_vertex_bw`).
    #[inline]
    pub fn pointgeomtag(&self, pt: Point) -> i32 {
        self.pts[pt as usize].geomtag
    }
    #[inline]
    pub fn setpointgeomtag(&mut self, pt: Point, value: i32) {
        self.pts[pt as usize].geomtag = value;
    }
    #[inline]
    pub fn point2tet(&self, pt: Point) -> TetPtr {
        self.pts[pt as usize].tet
    }
    #[inline]
    pub fn setpoint2tet(&mut self, pt: Point, value: TetPtr) {
        self.pts[pt as usize].tet = value;
    }
    #[inline]
    pub fn point2ppt(&self, pt: Point) -> Point {
        self.pts[pt as usize].ppt
    }
    #[inline]
    pub fn setpoint2ppt(&mut self, pt: Point, value: Point) {
        self.pts[pt as usize].ppt = value;
    }
    #[inline]
    pub fn point2sh(&self, pt: Point) -> ShPtr {
        self.pts[pt as usize].sh
    }
    #[inline]
    pub fn setpoint2sh(&mut self, pt: Point, value: ShPtr) {
        self.pts[pt as usize].sh = value;
    }
    #[inline]
    pub fn setpointinsradius(&mut self, pt: Point, value: Real) {
        self.pts[pt as usize].insradius = value;
    }
    #[inline]
    pub fn getpointinsradius(&self, pt: Point) -> Real {
        self.pts[pt as usize].insradius
    }
    #[inline]
    pub fn issteinerpoint(&self, pt: Point) -> bool {
        let t = self.pointtype(pt);
        t == FREESEGVERTEX || t == FREEFACETVERTEX || t == FREEVOLVERTEX
    }

    /// `point2tetorg(pa, searchtet)`.
    #[inline]
    pub fn point2tetorg(&self, pa: Point) -> TriFace {
        let mut t = decode(self.point2tet(pa));
        let v = &self.tets[t.tet as usize].v;
        t.ver = if v[0] == pa {
            11
        } else if v[1] == pa {
            3
        } else if v[2] == pa {
            7
        } else {
            0
        };
        t
    }

    // -----------------------------------------------------------------------------------------
    // Memory management (tetgen.cxx, mempool_cxx)
    // -----------------------------------------------------------------------------------------

    pub fn tetrahedrondealloc(&mut self, dyingtetrahedron: u32) {
        let r = &mut self.tets[dyingtetrahedron as usize];
        r.v[0] = NULL;
        // TetGen frees the lazily allocated segment/subface arrays here; the next maketetrahedron()
        // starts with NULL arrays again.
        self.tetrahedrons.dealloc_slot(dyingtetrahedron);
    }

    /// `tetrahedrontraverse()`: the next live non-hull tet, or 0.
    pub fn tetrahedrontraverse(&mut self) -> u32 {
        loop {
            let Some(s) = self.tetrahedrons.traverse_slot() else {
                return NULL;
            };
            let v = &self.tets[s as usize].v;
            if v[0] != NULL && v[3] != DUMMYPOINT {
                return s;
            }
        }
    }

    /// `alltetrahedrontraverse()`: the next live tet (hull tets included), or 0.
    pub fn alltetrahedrontraverse(&mut self) -> u32 {
        loop {
            let Some(s) = self.tetrahedrons.traverse_slot() else {
                return NULL;
            };
            if self.tets[s as usize].v[0] != NULL {
                return s;
            }
        }
    }

    pub fn shellfacedealloc(&mut self, pool: ShPool, dyingsh: u32) {
        self.sm(dyingsh).v[0] = NULL;
        self.shpool(pool).dealloc_slot(dyingsh >> 1);
    }

    /// `shellfacetraverse(pool)`: the next live shell of the pool (its `Face.sh`), or 0.
    pub fn shellfacetraverse(&mut self, pool: ShPool) -> u32 {
        loop {
            let Some(s) = self.shpool(pool).traverse_slot() else {
                return NULL;
            };
            if self.shs[pool][s as usize].v[0] != NULL {
                return (s << 1) | pool as u32;
            }
        }
    }

    pub fn pointdealloc(&mut self, dyingpoint: Point) {
        self.setpointtype(dyingpoint, DEADVERTEX);
        self.points.dealloc_slot(dyingpoint);
    }

    /// `pointtraverse()`: the next live point, or 0.
    pub fn pointtraverse(&mut self) -> Point {
        loop {
            let Some(s) = self.points.traverse_slot() else {
                return NULL;
            };
            if self.pointtype(s) != DEADVERTEX {
                return s;
            }
        }
    }

    /// tetgen.cxx:4840 (1.6.1). `maketetrahedron(newtet)`: a new tet with version 11.
    pub fn maketetrahedron(&mut self) -> TriFace {
        let s = self.tetrahedrons.alloc_slot();
        // (Handles keep the version in 4 low bits of a u32: more tets do not fit, as if out of memory.)
        if s >= 1 << 28 {
            terminatetetgen(1);
        }
        // Four NULL neighbors and vertices, no segments and subfaces, the marker cleared.
        let mut r = TetRec::default();
        if self.b.varvolume != 0 {
            r.volbound = 0.0;
        }
        arena_put(&mut self.tets, s, r);
        arena_put(&mut self.tseg, s, [NULL; 6]);
        attr_put(&mut self.tattr, s, self.numelemattrib as usize);
        TriFace { tet: s, ver: 11 }
    }

    /// tetgen.cxx:4878 (1.6.1). `maketetrahedron2(newtet, pa, pb, pc, pd)`: a new tet `[pa, pb, pc, pd]` (`pd` may be
    /// dummypoint) with version 11.
    pub fn maketetrahedron2(&mut self, pa: Point, pb: Point, pc: Point, pd: Point) -> TriFace {
        let s = self.tetrahedrons.alloc_slot();
        // (Handles keep the version in 4 low bits of a u32: more tets do not fit, as if out of memory.)
        if s >= 1 << 28 {
            terminatetetgen(1);
        }
        // Four NULL neighbors, no segments and subfaces, the marker cleared. (USE_SUBDETS is not defined in TetGen's
        // builds: no sub-determinants are pre-calculated here; see `pre_calculate_insphere`.)
        let mut r = TetRec { v: [pa, pb, pc, pd], ..TetRec::default() };
        if self.b.varvolume != 0 {
            r.volbound = -1.0;
        }
        arena_put(&mut self.tets, s, r);
        arena_put(&mut self.tseg, s, [NULL; 6]);
        attr_put(&mut self.tattr, s, self.numelemattrib as usize);
        TriFace { tet: s, ver: 11 }
    }

    /// `makeshellface(pool, newface)`: a new shell with version 0.
    pub fn makeshellface(&mut self, pool: ShPool) -> Face {
        let s = self.shpool(pool).alloc_slot();
        // (Handles keep the pool and the version in 4 low bits of a u32.)
        if s >= 1 << 28 {
            terminatetetgen(1);
        }
        // areabound is 0 and the facet index is 0, as TetGen sets them when they exist.
        arena_put(&mut self.shs[pool], s, ShellRec::default());
        Face { sh: (s << 1) | pool as u32, shver: 0 }
    }

    /// `makepoint(pnewpoint, vtype)`: a new point (coordinates are zero; the caller sets them).
    pub fn makepoint(&mut self, vtype: VertType) -> Point {
        let s = self.points.alloc_slot();
        arena_put(&mut self.pts, s, PointRec::default());
        arena_put(&mut self.px, s, [0.0; 3]);
        // Initialize the point attributes.
        attr_put(&mut self.pattr, s, self.numpointattrib as usize);
        // The point marker (starting from in->firstnumber).
        let mark = (self.points.items as i32) - (self.inp.firstnumber == 0) as i32;
        let r = &mut self.pts[s as usize];
        r.mark = mark;
        r.flags = 0;
        self.setpointtype(s, vtype);
        s
    }

    /// tetgen.cxx:5006 (1.6.1). `initializepools()`: the parts that matter with index arenas (TetGen's byte layout
    /// computations do not apply).
    pub fn initializepools(&mut self) {
        // There are three input point lists available, which are in, addin,
        //   and bgm->in. These point lists may have different number of
        //   attributes. Decide the maximum number. (No addin, no bgm: -i, -m are not ported.)
        self.numpointattrib = self.inp.numberofpointattributes;
        if self.b.weighted != 0 || self.b.flipinsert != 0 {
            // -w or -L.
            // The internal number of point attribute needs to be at least 1
            //   (for storing point weights).
            if self.numpointattrib == 0 {
                self.numpointattrib = 1;
            }
        }
        // Default varconstraint = 0;
        if !self.inp.segmentconstraintlist.is_empty() || !self.inp.facetconstraintlist.is_empty() {
            self.checkconstraints = 1;
        }
        if self.b.plc != 0 || self.b.refine != 0 || self.b.quality != 0 {
            // Save the insertion radius for Steiner points if boundaries
            //   are allowed be split.
            //if (!b->nobisect || checkconstraints) {
            self.useinsertradius = 1;
            //}
        }
        self.sizeoftensor = if self.b.quality != 0 { 1 } else { 0 };
        if self.useinsertradius != 0 {
            self.sizeoftensor += 1;
        }
        // The actual number of element attributes. Note that if the
        //   `b->regionattrib' flag is set, an additional attribute will be added.
        self.numelemattrib = self.inp.numberoftetrahedronattributes + (self.b.regionattrib > 0) as i32;

        // Arenas with their reserved NULL slots; slot 1 of the points is dummypoint, slots 2 to 4 are the three
        // above points.
        self.tets.clear();
        self.tets.push(TetRec::default());
        self.tseg.clear();
        self.tseg.push([NULL; 6]);
        self.shs = [vec![ShellRec::default()], vec![ShellRec::default()]];
        self.pts.clear();
        self.pts.push(PointRec::default());
        self.px.clear();
        self.px.push([0.0; 3]);
        self.pattr.clear();
        self.tattr.clear();
        // The unique marker for dummypoint; all flags cleared; the point type UNUSEDVERTEX (does not matter).
        self.pts.push(PointRec { mark: -1, flags: UNUSEDVERTEX << 8, ..PointRec::default() });
        self.px.push([0.0; 3]);
        // [2025-12-29] Initialize three above points.
        for i in 0..3 {
            self.above_points[i] = self.pts.len() as Point;
            self.pts.push(PointRec { mark: -1 - (i as i32 + 1), flags: UNUSEDVERTEX << 8, ..PointRec::default() }); // -2, -3, -4
            self.px.push([0.0; 3]);
        }
        self.tetrahedrons = MemPool::new(1);
        self.subfaces = MemPool::new(1);
        self.subsegs = MemPool::new(1);
        self.points = MemPool::new(self.pts.len() as u32);
        // The attributes of dummypoint and the above points are 0.
        for p in 0..self.pts.len() as u32 {
            attr_put(&mut self.pattr, p, self.numpointattrib as usize);
        }
    }

    /// `srand(seed)` of the C library (global state in TetGen; see `crand`).
    pub fn srand(&mut self, seed: u32) {
        self.crand = CRand::srand(seed, self.b.msvc_rand != 0);
    }

    /// `rand()` of the C library.
    #[inline]
    pub fn rand(&mut self) -> i32 {
        self.crand.rand()
    }
}

const _: () = assert!(std::mem::size_of::<TetRec>() == 64 && std::mem::size_of::<ShellRec>() == 64 && std::mem::size_of::<PointRec>() == 40);
