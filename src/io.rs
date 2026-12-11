//! TetGen 1.6.1's file readers (`tetgenio::load_*`, tetgen.cxx:68-2564) for a [`Plc`]: `.node`, `.poly`, `.smesh`,
//! `.off`, `.ply`, `.stl` (ASCII and binary), Medit `.mesh`, and the side files `.edge`, `.var`, `.mtr` and `.region`.
//!
//! Port of TetGen 1.6.1 by Hang Si (WIAS Berlin). AGPL-3.0-or-later.
//!
//! The readers parse as TetGen's C code does: lines are read with `fgets` into buffers of `INPUTLINESIZE` (2048)
//! bytes (a longer line is split), numbers with C's `strtol(.., 0)` (so `010` is octal 8 and `0x10` is 16) and
//! `strtod`, fields are found by `findnextnumber` (which also cuts a line at a `#`). Files are read as bytes (as the
//! g++ build of TetGen reads them; a `\r` before a line end is skipped like other separators). Where TetGen would
//! crash or read past its data (a file that ends early, a negative count), the reader returns an error. TetGen's
//! messages ("Opening ...") are not printed. Not ported: `.vtk` (an error), the `uvflag` column of `.node` headers
//! (TetGen allocates `pointparamlist` but reads no values into it).
//!
//! TetGen quirks that the readers reproduce (each is noted at its function):
//! - A file name without a recognized extension is read as a `.node` file (TetGen's default object is `NODES`); a
//!   `.smesh` file is read only if no `.poly` file of the same base name exists (`load_poly` tries `.poly` first).
//! - `.node`: the number of points is read from the start of the first line (`strtol(inputline, ..)`), not from the
//!   first number on it.
//! - `.poly`: a region without a volume bound gets its attribute as the bound (`regionlist[index] =
//!   regionlist[index - 1]`); facet markers are read only if the facet header says `1` markers (not any non-zero
//!   value); a facet's marker is read only if its number of holes is given; the fifth header number (`uvflag`) is
//!   read without skipping to the next field.
//! - `.off` / `.ply` / Medit: the smallest vertex index of the faces decides `firstnumber`, and must be 0 or 1, so a
//!   file without faces is rejected; a face with 0 vertices is a syntax error, one with more stays one polygon.
//! - Medit: only `Dimension`, `Vertices`, `Triangles` and `Quadrilaterals` are read (`Edges`, `Corners`, `Ridges`,
//!   `Tetrahedra`, ... are skipped, so a `.mesh` file gives no input edges); without a `Dimension` line the z
//!   coordinates are read as 0; the vertex references are skipped (no point markers); every face gets a marker (its
//!   reference, or 0); several face sections are appended.
//! - `.stl`: a file whose first line starts with `solid` or `SOLID` is read as ASCII, any other as binary (so a binary
//!   file whose 80-byte header starts with `solid` gives no vertices and is rejected); in a binary file, a facet count
//!   above 100,000,000 is byte-swapped (and then read big-endian); every vertex of every triangle is a new point
//!   (`firstnumber` 1).

use crate::Error;
use crate::plc::{Plc, PlcFacet, Region, SubdomainFacet};
use std::ffi::{OsStr, OsString};
use std::path::Path;

/// tetgen.h:73 (1.6.1): the size of TetGen's line buffers.
const INPUTLINESIZE: usize = 2048;

fn err<T>(msg: impl Into<String>) -> Result<T, Error> {
    Err(Error::InvalidInput(msg.into()))
}

// ---------------------------------------------------------------------------------------------
// C library emulation: FILE, fgets, fread, strtol, strtod, strstr, sscanf("%d").
// ---------------------------------------------------------------------------------------------

/// A C `FILE*` opened in binary mode, over the file's bytes.
struct CFile {
    data: Vec<u8>,
    pos: usize,
    eof: bool,
}

impl CFile {
    fn open(name: &OsStr) -> Option<CFile> {
        std::fs::read(name).ok().map(|data| CFile { data, pos: 0, eof: false })
    }

    /// `fgets(s, size, f)`: up to `size - 1` bytes, up to and including a newline; `None` at the end of the file.
    fn fgets(&mut self, size: usize) -> Option<Line> {
        if self.pos >= self.data.len() {
            self.eof = true;
            return None;
        }
        let start = self.pos;
        let mut end = start;
        while end < self.data.len() && end - start < size - 1 {
            let c = self.data[end];
            end += 1;
            if c == b'\n' {
                break;
            }
        }
        self.pos = end;
        let mut b = self.data[start..end].to_vec();
        b.push(0);
        Some(Line { b })
    }

    /// `fread(buf, 1, n, f)`: the bytes read (fewer at the end of the file, which sets the end-of-file flag).
    fn fread(&mut self, n: usize) -> &[u8] {
        let start = self.pos;
        let end = start.saturating_add(n).min(self.data.len());
        if end - start < n {
            self.eof = true;
        }
        self.pos = end;
        &self.data[start..end]
    }
}

/// A line buffer as C sees it: the bytes, then a NUL. "Pointers" into it are indices; [`Line::at`] reads 0 past
/// the end, and an embedded NUL ends the string as in C.
struct Line {
    b: Vec<u8>,
}

impl Line {
    #[inline]
    fn at(&self, i: usize) -> u8 {
        self.b.get(i).copied().unwrap_or(0)
    }

    /// `strstr(s + i, pat)`.
    fn strstr(&self, i: usize, pat: &str) -> Option<usize> {
        let end = (i..self.b.len()).find(|&k| self.b[k] == 0).unwrap_or(self.b.len());
        let p = pat.as_bytes();
        if i > end || end - i < p.len() {
            return None;
        }
        (i..=end - p.len()).find(|&k| &self.b[k..k + p.len()] == p)
    }
}

/// C's `isspace` in the C locale.
#[inline]
fn isspace(c: u8) -> bool {
    matches!(c, b' ' | b'\t' | b'\n' | 0x0b | 0x0c | b'\r')
}

/// `strtol(s + i, &end, 0)` as glibc does it (a 64-bit `long`; out-of-range values saturate): returns the value and
/// the end index (`i` itself if nothing was converted). TetGen casts the result to `int` (the low 32 bits).
fn strtol(l: &Line, i: usize) -> (i64, usize) {
    let mut j = i;
    while isspace(l.at(j)) {
        j += 1;
    }
    let mut neg = false;
    if l.at(j) == b'+' || l.at(j) == b'-' {
        neg = l.at(j) == b'-';
        j += 1;
    }
    let base: u64 = if l.at(j) == b'0' && (l.at(j + 1) | 0x20) == b'x' && l.at(j + 2).is_ascii_hexdigit() {
        j += 2;
        16
    } else if l.at(j) == b'0' {
        8
    } else {
        10
    };
    let start = j;
    let mut val: u64 = 0;
    let mut overflow = false;
    while let Some(d) = (l.at(j) as char).to_digit(base as u32) {
        match val.checked_mul(base).and_then(|v| v.checked_add(d as u64)) {
            Some(v) => val = v,
            None => overflow = true,
        }
        j += 1;
    }
    if j == start {
        return (0, i);
    }
    let v = if overflow {
        if neg { i64::MIN } else { i64::MAX }
    } else if neg {
        if val > 1u64 << 63 { i64::MIN } else { (val as i128).wrapping_neg() as i64 }
    } else if val > i64::MAX as u64 {
        i64::MAX
    } else {
        val as i64
    };
    (v, j)
}

/// `(int) strtol(s + i, &end, 0)`.
#[inline]
fn strtoi(l: &Line, i: usize) -> (i32, usize) {
    let (v, e) = strtol(l, i);
    (v as i32, e)
}

/// `strtod(s + i, &end)` in the C locale (decimal and hexadecimal numbers, `inf`, `infinity`, `nan`, `nan(...)`):
/// returns the value and the end index (`i` itself if nothing was converted). Decimal numbers are correctly rounded
/// (Rust's parser, like glibc's and the UCRT's `strtod`); a `nan(...)` payload is ignored, and a hexadecimal number
/// with a subnormal result may be rounded twice.
fn strtod(l: &Line, i: usize) -> (f64, usize) {
    let mut j = i;
    while isspace(l.at(j)) {
        j += 1;
    }
    let mut neg = false;
    if l.at(j) == b'+' || l.at(j) == b'-' {
        neg = l.at(j) == b'-';
        j += 1;
    }
    let sign = |x: f64| if neg { -x } else { x };
    let lower = |k: usize| l.at(k).to_ascii_lowercase();
    let word = |k: usize, w: &str| w.bytes().enumerate().all(|(n, c)| lower(k + n) == c);
    if word(j, "inf") {
        let e = if word(j, "infinity") { j + 8 } else { j + 3 };
        return (sign(f64::INFINITY), e);
    }
    if word(j, "nan") {
        let mut e = j + 3;
        if l.at(e) == b'(' {
            let mut k = e + 1;
            while l.at(k).is_ascii_alphanumeric() || l.at(k) == b'_' {
                k += 1;
            }
            if l.at(k) == b')' {
                e = k + 1;
            }
        }
        return (sign(f64::NAN), e);
    }
    if l.at(j) == b'0' && lower(j + 1) == b'x' && (l.at(j + 2).is_ascii_hexdigit() || (l.at(j + 2) == b'.' && l.at(j + 3).is_ascii_hexdigit())) {
        let (v, e) = hexfloat(l, j + 2);
        return (sign(v), e);
    }
    // Decimal: digits, optional point and digits (at least one digit), optional exponent.
    let int_start = j;
    while l.at(j).is_ascii_digit() {
        j += 1;
    }
    let int_end = j;
    let mut frac = (j, j);
    if l.at(j) == b'.' {
        let s = j + 1;
        let mut k = s;
        while l.at(k).is_ascii_digit() {
            k += 1;
        }
        frac = (s, k);
        if int_end > int_start || k > s {
            j = k;
        }
    }
    if int_end == int_start && frac.1 == frac.0 {
        return (0.0, i);
    }
    let mut exp: i64 = 0;
    if lower(j) == b'e' {
        let mut k = j + 1;
        let mut eneg = false;
        if l.at(k) == b'+' || l.at(k) == b'-' {
            eneg = l.at(k) == b'-';
            k += 1;
        }
        if l.at(k).is_ascii_digit() {
            while l.at(k).is_ascii_digit() {
                exp = (exp * 10 + (l.at(k) - b'0') as i64).min(1_000_000);
                k += 1;
            }
            if eneg {
                exp = -exp;
            }
            j = k;
        }
    }
    // The token itself (digits, point, exponent) is Rust's float syntax: parse it in place (both round correctly).
    if exp.abs() < 1_000_000 {
        if let Some(v) = std::str::from_utf8(&l.b[int_start..j]).ok().and_then(|t| t.parse::<f64>().ok()) {
            return (sign(v), j);
        }
    }
    let digits = |a: usize, b: usize| String::from_utf8_lossy(&l.b[a..b]).into_owned();
    let ip = if int_end > int_start { digits(int_start, int_end) } else { "0".into() };
    let fp = if frac.1 > frac.0 { digits(frac.0, frac.1) } else { "0".into() };
    let v: f64 = format!("{ip}.{fp}e{exp}").parse().unwrap_or(0.0);
    (sign(v), j)
}

/// The hexadecimal part of `strtod` after `0x`: hex digits, an optional point and hex digits, an optional binary
/// exponent `p[+-]digits`.
fn hexfloat(l: &Line, mut j: usize) -> (f64, usize) {
    let mut mant: u128 = 0;
    let mut sticky = false;
    let mut exp: i64 = 0;
    let mut seen_point = false;
    loop {
        let c = l.at(j);
        if c == b'.' && !seen_point {
            seen_point = true;
        } else if let Some(d) = (c as char).to_digit(16) {
            if mant >> 120 == 0 {
                mant = (mant << 4) | d as u128;
                if seen_point {
                    exp -= 4;
                }
            } else {
                sticky |= d != 0;
                if !seen_point {
                    exp += 4;
                }
            }
        } else {
            break;
        }
        j += 1;
    }
    if (l.at(j) | 0x20) == b'p' {
        let mut k = j + 1;
        let mut eneg = false;
        if l.at(k) == b'+' || l.at(k) == b'-' {
            eneg = l.at(k) == b'-';
            k += 1;
        }
        if l.at(k).is_ascii_digit() {
            let mut e: i64 = 0;
            while l.at(k).is_ascii_digit() {
                e = (e * 10 + (l.at(k) - b'0') as i64).min(1_000_000);
                k += 1;
            }
            exp += if eneg { -e } else { e };
            j = k;
        }
    }
    if mant == 0 {
        return (0.0, j);
    }
    // Round the significand to 53 bits (half to even, with the sticky bit).
    let bits = 128 - mant.leading_zeros() as i64;
    if bits > 53 {
        let shift = (bits - 53) as u32;
        let rest = mant & ((1u128 << shift) - 1);
        let half = 1u128 << (shift - 1);
        mant >>= shift;
        exp += shift as i64;
        if rest > half || (rest == half && (sticky || mant & 1 == 1)) {
            mant += 1;
        }
    }
    let mut v = mant as f64;
    let mut e = exp.clamp(-2200, 2200);
    while e > 0 {
        let s = e.min(1000);
        v *= 2f64.powi(s as i32);
        e -= s;
    }
    while e < 0 {
        let s = (-e).min(1000);
        v *= 2f64.powi(-(s as i32));
        e += s;
    }
    (v, j)
}

/// `sscanf(s + i, "%d")` for one number: whitespace, sign, decimal digits. `None` if there is no number.
fn scan_d(l: &Line, i: usize) -> Option<(i32, usize)> {
    let mut j = i;
    while isspace(l.at(j)) {
        j += 1;
    }
    let s = j;
    if l.at(j) == b'+' || l.at(j) == b'-' {
        j += 1;
    }
    if !l.at(j).is_ascii_digit() {
        return None;
    }
    let mut val: i64 = 0;
    while l.at(j).is_ascii_digit() {
        val = (val * 10 + (l.at(j) - b'0') as i64).min(1 << 40);
        j += 1;
    }
    if l.at(s) == b'-' {
        val = -val;
    }
    Some((val as i32, j))
}

// ---------------------------------------------------------------------------------------------
// tetgenio's line helpers.
// ---------------------------------------------------------------------------------------------

/// tetgen.cxx:2941 (1.6.1) `readline()`: the next line that is not empty (after leading blanks); returns it and
/// the index of its first non-blank character, or `None` at the end of the file.
fn readline(f: &mut CFile, linenumber: &mut i32) -> Option<(Line, usize)> {
    // Search for a non-empty line.
    loop {
        let result = f.fgets(INPUTLINESIZE - 1);
        *linenumber += 1;
        let l = result?;
        // Skip white spaces.
        let mut r = 0;
        while l.at(r) == b' ' || l.at(r) == b'\t' {
            r += 1;
        }
        // If it's end of line, read another line and try again.
        if !matches!(l.at(r), 0 | b'\r' | b'\n') {
            return Some((l, r));
        }
    }
}

/// tetgen.cxx:2968 (1.6.1) `findnextfield()`: jumps past the current field (up to whitespace, a comma or a
/// semicolon), then past the whitespace, commas and semicolons.
fn findnextfield(l: &Line, string: usize) -> usize {
    let mut result = string;
    // Skip the current field.  Stop upon reaching whitespace or a comma.
    while !matches!(l.at(result), 0 | b' ' | b'\t' | b',' | b';') {
        result += 1;
    }
    // Now skip the whitespace or the comma, stop at anything else that looks
    //   like a character, or the end of a line.
    while matches!(l.at(result), b' ' | b'\t' | b',' | b';') {
        result += 1;
    }
    result
}

/// tetgen.cxx:2996 (1.6.1) `readnumberline()`: the next line that contains something that looks like a number
/// (comments, prefaced by `#`, are ignored); returns it and the index of that character, or `None` at the end of
/// the file.
fn readnumberline(f: &mut CFile) -> Option<(Line, usize)> {
    // Search for something that looks like a number.
    loop {
        let l = f.fgets(INPUTLINESIZE)?;
        // Skip anything that doesn't look like a number, a comment,
        //   or the end of a line.
        let mut r = 0;
        while !matches!(l.at(r), 0 | b'#' | b'.' | b'+' | b'-' | b'0'..=b'9') {
            r += 1;
        }
        // If it's a comment or end of line, read another line and try again.
        if !matches!(l.at(r), b'#' | 0) {
            return Some((l, r));
        }
    }
}

/// tetgen.cxx:3028 (1.6.1) `findnextnumber()`: jumps past the current field (up to whitespace, a comma or a `#`),
/// then past anything that does not look like a number; a `#` (a comment) ends the line there.
fn findnextnumber(l: &mut Line, string: usize) -> usize {
    let mut result = string;
    // Skip the current field.  Stop upon reaching whitespace or a comma.
    while !matches!(l.at(result), 0 | b'#' | b' ' | b'\t' | b',') {
        result += 1;
    }
    // Now skip the whitespace and anything else that doesn't look like a
    //   number, a comment, or the end of a line.
    while !matches!(l.at(result), 0 | b'#' | b'.' | b'+' | b'-' | b'0'..=b'9') {
        result += 1;
    }
    // Check for a comment (prefixed with `#').
    if l.at(result) == b'#' {
        l.b[result] = 0;
    }
    result
}

/// `readnumberline()` where TetGen would go on with a NULL line (and crash) at the end of the file.
fn need_numberline(f: &mut CFile, name: &OsStr) -> Result<(Line, usize), Error> {
    readnumberline(f).map_or_else(|| err(format!("Unexpected end of file {}.", name.to_string_lossy())), Ok)
}

/// `strcpy(name, base); strcat(name, ext)`.
fn with_ext(base: &OsStr, ext: &str) -> OsString {
    let mut s = base.to_owned();
    s.push(ext);
    s
}

/// `strcmp(&name[strlen(name) - n], ext) == 0` (without TetGen's read before a name shorter than `ext`).
fn ends_with(name: &OsStr, ext: &str) -> bool {
    name.to_string_lossy().ends_with(ext)
}

/// A count read by TetGen as `int` and used as an array size: negative counts make TetGen's `new` throw.
fn count(n: i32, what: &str) -> Result<usize, Error> {
    if n < 0 { err(format!("Error:  negative number of {what} ({n}).")) } else { Ok(n as usize) }
}

/// The type of input file, as `parse_commandline` recognizes it by its extension (`tetgenbehavior::objecttype`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Object {
    Nodes,
    Poly,
    Off,
    Ply,
    Stl,
    Medit,
    Vtk,
    Mesh,
}

impl Plc {
    /// Reads a PLC as `tetgen -p FILE` does: the file type by its extension, as tetgen.cxx:3970 (1.6.1)
    /// `parse_commandline` recognizes it (`.node`, `.poly`, `.smesh`, `.off`, `.ply`, `.stl`, `.mesh` (Medit),
    /// `.vtk` (not ported: an error); any other name, also one without an extension, is read as `NAME.node`, TetGen's
    /// default object), then `load_plc` with the name without its extension. A `.smesh` file is
    /// read only if there is no `.poly` file of the same base name (TetGen's `load_poly` tries `.poly` first).
    pub fn load(path: impl AsRef<Path>) -> Result<Plc, Error> {
        let name = path.as_ref().as_os_str();
        let s = name.to_string_lossy();
        // Recognize the object from file extension if it is available.
        let exts: [(&str, Object); 9] = [(".node", Object::Nodes), (".poly", Object::Poly), (".smesh", Object::Poly), (".off", Object::Off), (".ply", Object::Ply), (".stl", Object::Stl), (".mesh", Object::Medit), (".vtk", Object::Vtk), (".ele", Object::Mesh)];
        let (base, object) = match exts.iter().find(|(e, _)| s.ends_with(e)) {
            Some(&(e, o)) => {
                // Cut the extension (its bytes are ASCII, so the lossy string and the name agree on its length).
                let b = name.as_encoded_bytes();
                // SAFETY: cutting an ASCII suffix keeps a valid encoded OsStr.
                (unsafe { OsStr::from_encoded_bytes_unchecked(&b[..b.len() - e.len()]) }.to_owned(), o)
            }
            None => (name.to_owned(), Object::Nodes),
        };
        if object == Object::Mesh {
            return err("An .ele file is a tetrahedral mesh (tetgen -r), not a PLC.");
        }
        Self::load_plc(&base, object)
    }

    /// tetgen.cxx:2526 (1.6.1) `load_plc()`: the main file of `filebasename`, then the side files `.edge`, `.var`,
    /// `.mtr` and `.region` if they exist.
    fn load_plc(filebasename: &OsStr, object: Object) -> Result<Plc, Error> {
        let mut plc = match object {
            Object::Nodes => Self::load_node(filebasename)?,
            Object::Poly => Self::load_poly(filebasename)?,
            Object::Off => Self::load_off(filebasename)?,
            Object::Ply => Self::load_ply(filebasename)?,
            Object::Stl => Self::load_stl(filebasename)?,
            Object::Medit => Self::load_medit(filebasename)?,
            Object::Vtk => return err("TetGen's .vtk reader is not ported."),
            Object::Mesh => Self::load_poly(filebasename)?,
        };
        plc.stl = object == Object::Stl;
        // Try to load the following files (.edge, .var, .mtr).
        plc.load_edge(filebasename)?;
        plc.load_var(filebasename)?;
        plc.load_mtr(filebasename)?;
        plc.load_region(filebasename)?;
        Ok(plc)
    }

    /// tetgen.cxx:68 (1.6.1) `load_node_call()`: reads `numberofpoints` points (with `numberofpointattributes`
    /// attributes and, if `markers` is not 0, a marker each) from a `.node`, `.poly` or `.smesh` file. With
    /// `useindex`, the first index of the first point decides `firstnumber` (if it is 0 or 1).
    fn load_node_call(&mut self, infile: &mut CFile, numberofpoints: usize, markers: i32, useindex: bool, infilename: &OsStr) -> Result<(), Error> {
        let numberofpointattributes = self.num_point_attributes;
        // Initialize 'pointlist', 'pointattributelist', and 'pointmarkerlist'.
        let mut pointlist = Vec::with_capacity(numberofpoints);
        let mut pointattributelist = Vec::with_capacity(numberofpoints * numberofpointattributes);
        let mut pointmarkerlist = if markers != 0 { Some(Vec::with_capacity(numberofpoints)) } else { None };
        // (uvflag: TetGen allocates pointparamlist and reads nothing into it.)

        // Read the point section.
        for i in 0..numberofpoints {
            let (mut l, mut stringptr) = need_numberline(infile, infilename)?;
            if useindex {
                if i == 0 {
                    let (firstnode, e) = strtoi(&l, stringptr);
                    stringptr = e;
                    if (firstnode == 0) || (firstnode == 1) {
                        self.first_number = firstnode;
                    }
                }
                stringptr = findnextnumber(&mut l, stringptr);
            } // if (useindex)
            let pn = self.first_number + i as i32;
            if l.at(stringptr) == 0 {
                return err(format!("Error:  Point {pn} has no x coordinate."));
            }
            let (x, e) = strtod(&l, stringptr);
            stringptr = findnextnumber(&mut l, e);
            if l.at(stringptr) == 0 {
                return err(format!("Error:  Point {pn} has no y coordinate."));
            }
            let (y, e) = strtod(&l, stringptr);
            stringptr = e;
            let z;
            if self.mesh_dim == 3 {
                stringptr = findnextnumber(&mut l, stringptr);
                if l.at(stringptr) == 0 {
                    return err(format!("Error:  Point {pn} has no z coordinate."));
                }
                let (v, e) = strtod(&l, stringptr);
                z = v;
                stringptr = e;
            } else {
                z = 0.0; // mesh_dim == 2;
            }
            pointlist.push([x, y, z]);
            // Read the point attributes.
            for _ in 0..numberofpointattributes {
                stringptr = findnextnumber(&mut l, stringptr);
                let attrib = if l.at(stringptr) == 0 {
                    0.0
                } else {
                    let (v, e) = strtod(&l, stringptr);
                    stringptr = e;
                    v
                };
                pointattributelist.push(attrib);
            }
            if let Some(m) = pointmarkerlist.as_mut() {
                // Read a point marker.
                stringptr = findnextnumber(&mut l, stringptr);
                let currentmarker = if l.at(stringptr) == 0 { 0 } else { strtoi(&l, stringptr).0 };
                m.push(currentmarker);
            }
        }
        self.points = pointlist;
        self.point_attributes = pointattributelist;
        self.point_markers = pointmarkerlist;
        Ok(())
    }

    /// tetgen.cxx:189 (1.6.1) `load_node()`: reads the points of `filebasename.node` (an rbox file too). TetGen bug
    /// (reproduced): the number of points is read from the start of the first line, not from its first number.
    pub fn load_node(filebasename: impl AsRef<Path>) -> Result<Plc, Error> {
        let mut plc = Plc::default();
        plc.load_node_into(filebasename.as_ref().as_os_str())?;
        Ok(plc)
    }

    /// `load_node()` into this `tetgenio` (also called by `load_poly` for a file that claims zero points).
    fn load_node_into(&mut self, filebasename: &OsStr) -> Result<(), Error> {
        // Assembling the actual file names we want to open.
        let innodefilename = with_ext(filebasename, ".node");
        // Try to open a .node file.
        let Some(mut infile) = CFile::open(&innodefilename) else {
            return err(format!("  Cannot access file {}.", innodefilename.to_string_lossy()));
        };

        // Set initial flags.
        self.mesh_dim = 3;
        let mut numberofpointattributes: i32 = 0; // no point attribute.
        let mut markers = 0; // no boundary marker.
        let mut useindex = true;
        let numberofpoints: i32;

        // Read the first line of the file.
        let (mut inputline, _) = need_numberline(&mut infile, &innodefilename)?;
        // Does this file contain an index column?
        if inputline.strstr(0, "rbox").is_none() {
            // Read number of points, number of dimensions, number of point
            //   attributes, and number of boundary markers.
            let (n, mut stringptr) = strtoi(&inputline, 0);
            numberofpoints = n;
            stringptr = findnextnumber(&mut inputline, stringptr);
            if inputline.at(stringptr) != 0 {
                let (v, e) = strtoi(&inputline, stringptr);
                self.mesh_dim = v;
                stringptr = e;
            }
            stringptr = findnextnumber(&mut inputline, stringptr);
            if inputline.at(stringptr) != 0 {
                let (v, e) = strtoi(&inputline, stringptr);
                numberofpointattributes = v;
                stringptr = e;
            }
            stringptr = findnextnumber(&mut inputline, stringptr);
            if inputline.at(stringptr) != 0 {
                markers = strtoi(&inputline, stringptr).0;
            }
            // (The fifth number, uvflag, only allocates pointparamlist.)
        } else {
            // It is a rbox (qhull) input file.
            // Get the dimension.
            self.mesh_dim = strtoi(&inputline, 0).0;
            // Get the number of points.
            let (l, s) = need_numberline(&mut infile, &innodefilename)?;
            numberofpoints = strtoi(&l, s).0;
            // There is no index column.
            useindex = false;
        }
        // (A negative number of attributes reads none; the port keeps 0.)
        self.num_point_attributes = numberofpointattributes.max(0) as usize;

        // Load the list of nodes.
        let n = count(numberofpoints, "points")?;
        self.load_node_call(&mut infile, n, markers, useindex, &innodefilename)
    }

    /// tetgen.cxx:267 (1.6.1) `load_edge()`: reads the input edges of `filebasename.edge`, if the file exists
    /// (returns whether it was read). An invalid vertex index is an error (TetGen exits with code 1).
    pub fn load_edge(&mut self, filebasename: impl AsRef<Path>) -> Result<bool, Error> {
        let inedgefilename = with_ext(filebasename.as_ref().as_os_str(), ".edge");
        let Some(mut infile) = CFile::open(&inedgefilename) else {
            return Ok(false);
        };
        let name = inedgefilename.to_string_lossy();

        // Read number of boundary edges.
        let (mut l, mut stringptr) = need_numberline(&mut infile, &inedgefilename)?;
        let (numberofedges, e) = strtoi(&l, stringptr);
        stringptr = e;
        let mut edgelist = Vec::new();
        let mut edgemarkerlist = None;
        if numberofedges > 0 {
            stringptr = findnextnumber(&mut l, stringptr);
            let markers = if l.at(stringptr) == 0 {
                0 // Default value.
            } else {
                strtoi(&l, stringptr).0
            };
            if markers > 0 {
                edgemarkerlist = Some(Vec::with_capacity(numberofedges as usize));
            } else if markers < 0 {
                // TetGen writes the markers into a NULL list.
                return err(format!("Error:  negative number of edge markers in {name}."));
            }
        }

        // Read the list of edges.
        let numberofpoints = self.points.len() as i32;
        for i in 0..numberofedges.max(0) {
            // Read edge index and the edge's two endpoints.
            let (mut l, mut stringptr) = need_numberline(&mut infile, &inedgefilename)?;
            let mut e = [0i32; 2];
            for j in 0..2 {
                stringptr = findnextnumber(&mut l, stringptr);
                if l.at(stringptr) == 0 {
                    return err(format!("Error:  Edge {} is missing vertex {} in {name}.", i + self.first_number, j + 1));
                }
                let (corner, end) = strtoi(&l, stringptr);
                stringptr = end;
                if corner < self.first_number || corner >= numberofpoints + self.first_number {
                    return err(format!("Error:  Edge {} has an invalid vertex index.", i + self.first_number));
                }
                e[j] = corner;
            }
            edgelist.push(e);
            // (numberofcorners is 4 here: no extra vertex of -o2 to skip.)
            // Read the edge marker if it has.
            if let Some(m) = edgemarkerlist.as_mut() {
                stringptr = findnextnumber(&mut l, stringptr);
                m.push(strtoi(&l, stringptr).0);
            }
        }
        self.edges = edgelist;
        self.edge_markers = edgemarkerlist;
        Ok(true)
    }

    /// tetgen.cxx:563 (1.6.1) `load_region()`: reads the subdomain facets of `filebasename.region`, if the file
    /// exists and lists at least one (returns whether it did). Each line: index, three vertex indices, a tag and a
    /// volume bound (the missing ones are 0).
    pub fn load_region(&mut self, filebasename: impl AsRef<Path>) -> Result<bool, Error> {
        let infilename = with_ext(filebasename.as_ref().as_os_str(), ".region");
        let Some(mut infile) = CFile::open(&infilename) else {
            return Ok(false);
        };

        // Read number of elements, number of corners (4 or 10), number of
        //   element attributes.
        let (l, stringptr) = need_numberline(&mut infile, &infilename)?;
        let sfnum = strtoi(&l, stringptr).0;
        if sfnum <= 0 {
            return Ok(false);
        }

        for _ in 0..sfnum {
            let (mut l, mut stringptr) = need_numberline(&mut infile, &infilename)?;
            let mut sf = SubdomainFacet::default();
            // Skip the index
            stringptr = findnextnumber(&mut l, stringptr);
            (sf.v1, stringptr) = strtoi(&l, stringptr);
            stringptr = findnextnumber(&mut l, stringptr);
            if l.at(stringptr) != 0 {
                (sf.v2, stringptr) = strtoi(&l, stringptr);
                stringptr = findnextnumber(&mut l, stringptr);
                if l.at(stringptr) != 0 {
                    (sf.v3, stringptr) = strtoi(&l, stringptr);
                    stringptr = findnextnumber(&mut l, stringptr);
                    if l.at(stringptr) != 0 {
                        (sf.tag, stringptr) = strtoi(&l, stringptr);
                        stringptr = findnextnumber(&mut l, stringptr);
                        if l.at(stringptr) != 0 {
                            sf.max_volume = strtod(&l, stringptr).0;
                        }
                    }
                }
            }
            self.subdomain_facets.push(sf);
        }
        Ok(true)
    }

    /// tetgen.cxx:689 (1.6.1) `load_var()`: reads the facet constraints (marker, maximum area) and the segment
    /// constraints (two point indices, maximum length) of `filebasename.var`, if the file exists (returns whether it
    /// was read without error). On a syntax error TetGen keeps the list with its unread entries uninitialized (and
    /// `load_plc` ignores the error); the port keeps them as 0.
    pub fn load_var(&mut self, filebasename: impl AsRef<Path>) -> Result<bool, Error> {
        let varfilename = with_ext(filebasename.as_ref().as_os_str(), ".var");
        let Some(mut infile) = CFile::open(&varfilename) else {
            return Ok(false);
        };

        // Read the facet constraint section.
        let Some((l, stringptr)) = readnumberline(&mut infile) else {
            // No region list, return.
            return Ok(true);
        };
        let numberoffacetconstraints = if l.at(stringptr) != 0 { strtoi(&l, stringptr).0 } else { 0 };
        if numberoffacetconstraints > 0 {
            // Initialize 'facetconstraintlist'.
            self.facet_constraints = vec![[0.0; 2]; numberoffacetconstraints as usize];
            for i in 0..numberoffacetconstraints as usize {
                let (mut l, mut stringptr) = need_numberline(&mut infile, &varfilename)?;
                for k in 0..2 {
                    stringptr = findnextnumber(&mut l, stringptr);
                    if l.at(stringptr) == 0 {
                        // "Error:  facet constraint %d has no facet marker." / "... no maximum area bound."
                        return Ok(false);
                    }
                    let (v, e) = strtod(&l, stringptr);
                    self.facet_constraints[i][k] = v;
                    stringptr = e;
                }
            }
        }

        // Read the segment constraint section.
        let Some((l, stringptr)) = readnumberline(&mut infile) else {
            // No segment list, return.
            return Ok(true);
        };
        let numberofsegmentconstraints = if l.at(stringptr) != 0 { strtoi(&l, stringptr).0 } else { 0 };
        if numberofsegmentconstraints > 0 {
            // Initialize 'segmentconstraintlist'.
            self.segment_constraints = vec![[0.0; 3]; numberofsegmentconstraints as usize];
            for i in 0..numberofsegmentconstraints as usize {
                let (mut l, mut stringptr) = need_numberline(&mut infile, &varfilename)?;
                for k in 0..3 {
                    stringptr = findnextnumber(&mut l, stringptr);
                    if l.at(stringptr) == 0 {
                        // "Error:  segment constraint %d has no ... endpoint." / "... no maximum length bound."
                        return Ok(false);
                    }
                    let (v, e) = strtod(&l, stringptr);
                    self.segment_constraints[i][k] = v;
                    stringptr = e;
                }
            }
        }
        Ok(true)
    }

    /// tetgen.cxx:810 (1.6.1) `load_mtr()`: reads the metric (1, 3 or 6 numbers per point) of `filebasename.mtr`,
    /// if the file exists and its number of points is that of the PLC (returns whether it was read). A missing value
    /// is an error (TetGen exits with code 1).
    pub fn load_mtr(&mut self, filebasename: impl AsRef<Path>) -> Result<bool, Error> {
        let mtrfilename = with_ext(filebasename.as_ref().as_os_str(), ".mtr");
        let Some(mut infile) = CFile::open(&mtrfilename) else {
            return Ok(false);
        };

        // Read the number of points.
        let (mut l, mut stringptr) = need_numberline(&mut infile, &mtrfilename)?;
        let (ptnum, e) = strtoi(&l, stringptr);
        stringptr = e;
        let numberofpoints = self.points.len();
        if ptnum as i64 != numberofpoints as i64 {
            // "  !! Point numbers are not equal. Ignored."
            return Ok(false);
        }
        // Read the number of columns (1, 3, or 6).
        stringptr = findnextnumber(&mut l, stringptr); // Skip number of points.
        let mut numberofpointmtrs = self.num_point_metrics as i32;
        if l.at(stringptr) != 0 {
            numberofpointmtrs = strtoi(&l, stringptr).0;
        }
        if (numberofpointmtrs != 1) && (numberofpointmtrs != 3) && (numberofpointmtrs != 6) {
            // Column number doesn't match.
            // "  !! Metric size does not match (1, 3, or 6). Ignored."
            self.num_point_metrics = 0;
            return Ok(false);
        }
        let numberofpointmtrs = numberofpointmtrs as usize;

        // Allocate space for pointmtrlist.
        let mut pointmtrlist = Vec::with_capacity(numberofpoints * numberofpointmtrs);
        for i in 0..numberofpoints {
            // Read metrics.
            let (mut l, mut stringptr) = need_numberline(&mut infile, &mtrfilename)?;
            for j in 0..numberofpointmtrs {
                if l.at(stringptr) == 0 {
                    return err(format!("Error:  Metric {} is missing value #{} in {}.", i as i32 + self.first_number, j + 1, mtrfilename.to_string_lossy()));
                }
                let (mtr, e) = strtod(&l, stringptr);
                pointmtrlist.push(mtr);
                stringptr = findnextnumber(&mut l, e);
            }
        }
        self.num_point_metrics = numberofpointmtrs;
        self.point_metrics = pointmtrlist;
        Ok(true)
    }

    /// tetgen.cxx:957 (1.6.1) `load_poly()`: reads `filebasename.poly`, or if it does not exist
    /// `filebasename.smesh`: the points (or, if the file lists none, those of `filebasename.node`), the facets
    /// (`.poly`: polygons and facet holes; `.smesh`: one polygon each), the volume holes and the regions. TetGen bugs
    /// (reproduced): a region without a volume bound gets its attribute as the bound; facet markers are read only if
    /// the facet header gives exactly `1` marker column; in a `.poly` file a facet's marker is read only if its number
    /// of holes is given.
    pub fn load_poly(filebasename: impl AsRef<Path>) -> Result<Plc, Error> {
        let filebasename = filebasename.as_ref().as_os_str();
        let mut io = Plc::default();
        // Assembling the actual file names we want to open.
        let inpolyfilename = with_ext(filebasename, ".poly");
        let insmeshfilename = with_ext(filebasename, ".smesh");

        // First assume it is a .poly file.
        let smesh;
        let infilename;
        // Try to open a .poly file.
        let mut infile = match CFile::open(&inpolyfilename) {
            Some(f) => {
                infilename = inpolyfilename.clone();
                smesh = false;
                f
            }
            None => {
                // .poly doesn't exist! Try to open a .smesh file.
                match CFile::open(&insmeshfilename) {
                    Some(f) => {
                        infilename = insmeshfilename.clone();
                        smesh = true;
                        f
                    }
                    None => return err(format!("  Cannot access file {} and {}.", inpolyfilename.to_string_lossy(), insmeshfilename.to_string_lossy())),
                }
            }
        };

        // Initialize the default values.
        io.mesh_dim = 3; // Three-dimensional coordinates.
        let mut numberofpointattributes: i32 = 0; // no point attribute.
        let mut markers: i32 = 0; // no boundary marker.

        // Read number of points, number of dimensions, number of point
        //   attributes, and number of boundary markers.
        let (mut l, mut stringptr) = need_numberline(&mut infile, &infilename)?;
        let numberofpoints;
        (numberofpoints, stringptr) = strtoi(&l, stringptr);
        stringptr = findnextnumber(&mut l, stringptr);
        if l.at(stringptr) != 0 {
            (io.mesh_dim, stringptr) = strtoi(&l, stringptr);
        }
        stringptr = findnextnumber(&mut l, stringptr);
        if l.at(stringptr) != 0 {
            (numberofpointattributes, stringptr) = strtoi(&l, stringptr);
        }
        stringptr = findnextnumber(&mut l, stringptr);
        if l.at(stringptr) != 0 {
            (markers, stringptr) = strtoi(&l, stringptr);
        }
        // (TetGen reads uvflag here, at `stringptr` without skipping to the next number; it only allocates
        //   pointparamlist.)
        let _ = stringptr;

        if numberofpoints > 0 {
            // Load the list of nodes.
            io.num_point_attributes = numberofpointattributes.max(0) as usize;
            io.load_node_call(&mut infile, numberofpoints as usize, markers, true, &infilename)?;
        } else {
            // If the .poly or .smesh file claims there are zero points, that
            //   means the points should be read from a separate .node file.
            io.load_node_into(filebasename)?;
        }

        if (io.mesh_dim != 3) && (io.mesh_dim != 2) {
            return err("Input error:  TetGen only works for 2D & 3D point sets.");
        }
        if (io.points.len() as i64) < (io.mesh_dim as i64 + 1) {
            return err(format!("Input error:  TetGen needs at least {} points.", io.mesh_dim + 1));
        }

        if io.mesh_dim == 3 {
            // Read number of facets and number of boundary markers.
            let Some((mut l, mut stringptr)) = readnumberline(&mut infile) else {
                // No facet list, return.
                return Ok(io);
            };
            let numberoffacets;
            (numberoffacets, stringptr) = strtoi(&l, stringptr);
            if numberoffacets <= 0 {
                // No facet list, return.
                return Ok(io);
            }
            stringptr = findnextnumber(&mut l, stringptr);
            markers = if l.at(stringptr) == 0 {
                0 // no boundary marker.
            } else {
                strtoi(&l, stringptr).0
            };

            // Initialize the 'facetlist', 'facetmarkerlist'.
            let mut facetlist: Vec<PlcFacet> = Vec::with_capacity(numberoffacets as usize);
            let mut facetmarkerlist = if markers == 1 { Some(Vec::with_capacity(numberoffacets as usize)) } else { None };

            // Read data into 'facetlist', 'facetmarkerlist'.
            if !smesh {
                // Facets are in .poly file format.
                for i in 1..=numberoffacets {
                    let mut f = PlcFacet::default();
                    let mut numberofholes = 0;
                    let mut currentmarker = 0;
                    // Read number of polygons, number of holes, and a boundary marker.
                    let (mut l, mut stringptr) = need_numberline(&mut infile, &infilename)?;
                    let numberofpolygons;
                    (numberofpolygons, stringptr) = strtoi(&l, stringptr);
                    stringptr = findnextnumber(&mut l, stringptr);
                    if l.at(stringptr) != 0 {
                        (numberofholes, stringptr) = strtoi(&l, stringptr);
                        if markers == 1 {
                            stringptr = findnextnumber(&mut l, stringptr);
                            if l.at(stringptr) != 0 {
                                currentmarker = strtoi(&l, stringptr).0;
                            }
                        }
                    }
                    // Initialize facetmarker if it needs.
                    if let Some(m) = facetmarkerlist.as_mut() {
                        m.push(currentmarker);
                    }
                    // Each facet should has at least one polygon.
                    if numberofpolygons <= 0 {
                        return err(format!("Error:  Wrong number of polygon in {i} facet."));
                    }
                    // Go through all polygons, read in their vertices.
                    for j in 1..=numberofpolygons {
                        // Read number of vertices of this polygon.
                        let (mut l, mut stringptr) = need_numberline(&mut infile, &infilename)?;
                        let numberofvertices;
                        (numberofvertices, stringptr) = strtoi(&l, stringptr);
                        if numberofvertices < 1 {
                            return err(format!("Error:  Wrong polygon {j} in facet {i}"));
                        }
                        let mut vertexlist = Vec::with_capacity(numberofvertices as usize);
                        // Read all vertices of this polygon.
                        for k in 1..=numberofvertices {
                            stringptr = findnextnumber(&mut l, stringptr);
                            if l.at(stringptr) == 0 {
                                // Try to load another non-empty line and continue to read the
                                //   rest of vertices.
                                let Some((nl, ns)) = readnumberline(&mut infile) else {
                                    return err(format!("Error: Missing {} endpoints of polygon {j} in facet {i}", numberofvertices - k));
                                };
                                (l, stringptr) = (nl, ns);
                            }
                            let v;
                            (v, stringptr) = strtoi(&l, stringptr);
                            vertexlist.push(v);
                        }
                        f.polygons.push(vertexlist);
                    }
                    // If this facet has hole pints defined, read them.
                    for j in 1..=numberofholes {
                        let (mut l, mut stringptr) = need_numberline(&mut infile, &infilename)?;
                        let mut h = [0.0; 3];
                        for k in 0..3 {
                            stringptr = findnextnumber(&mut l, stringptr);
                            if l.at(stringptr) == 0 {
                                return err(format!("Error:  Hole {j} in facet {i} has no coordinates"));
                            }
                            (h[k], stringptr) = strtod(&l, stringptr);
                        }
                        f.holes.push(h);
                    }
                    facetlist.push(f);
                }
            } else {
                // Read the facets from a .smesh file.
                for i in 1..=numberoffacets {
                    // In a .smesh file, each facetlist only contains exactly one polygon, no hole.
                    // Read number of vertices of this polygon.
                    let (mut l, mut stringptr) = need_numberline(&mut infile, &insmeshfilename)?;
                    let numberofvertices;
                    (numberofvertices, stringptr) = strtoi(&l, stringptr);
                    if numberofvertices < 1 {
                        return err(format!("Error:  Wrong number of vertex in facet {i}"));
                    }
                    let mut vertexlist = Vec::with_capacity(numberofvertices as usize);
                    for k in 1..=numberofvertices {
                        stringptr = findnextnumber(&mut l, stringptr);
                        if l.at(stringptr) == 0 {
                            // Try to load another non-empty line and continue to read the
                            //   rest of vertices.
                            let Some((nl, ns)) = readnumberline(&mut infile) else {
                                return err(format!("Error:  Missing {} endpoints in facet {i}", numberofvertices - k));
                            };
                            (l, stringptr) = (nl, ns);
                        }
                        let v;
                        (v, stringptr) = strtoi(&l, stringptr);
                        vertexlist.push(v);
                    }
                    // Read facet's boundary marker at last.
                    if let Some(m) = facetmarkerlist.as_mut() {
                        stringptr = findnextnumber(&mut l, stringptr);
                        let currentmarker = if l.at(stringptr) == 0 { 0 } else { strtoi(&l, stringptr).0 };
                        m.push(currentmarker);
                    }
                    facetlist.push(PlcFacet { polygons: vec![vertexlist], holes: Vec::new() });
                }
            }
            io.facets = facetlist;
            io.facet_markers = facetmarkerlist;

            // Read the hole section.
            let Some((l, stringptr)) = readnumberline(&mut infile) else {
                // No hole list, return.
                return Ok(io);
            };
            let numberofholes = if l.at(stringptr) != 0 { strtoi(&l, stringptr).0 } else { 0 };
            for i in 0..numberofholes.max(0) {
                let (mut l, mut stringptr) = need_numberline(&mut infile, &infilename)?;
                let mut h = [0.0; 3];
                for (k, c) in ["x", "y", "z"].iter().enumerate() {
                    stringptr = findnextnumber(&mut l, stringptr);
                    if l.at(stringptr) == 0 {
                        return err(format!("Error:  Hole {} has no {c} coord.", io.first_number + i));
                    }
                    (h[k], stringptr) = strtod(&l, stringptr);
                }
                io.holes.push(h);
            }

            // Read the region section.  The 'region' section is optional, if we
            //   don't reach the end-of-file, try read it in.
            let numberofregions = match readnumberline(&mut infile) {
                Some((l, s)) if l.at(s) != 0 => strtoi(&l, s).0,
                _ => 0,
            };
            for i in 0..numberofregions.max(0) {
                let (mut l, mut stringptr) = need_numberline(&mut infile, &infilename)?;
                let mut r = [0.0; 5];
                for (k, what) in ["x coordinate", "y coordinate", "z coordinate", "region attrib"].iter().enumerate() {
                    stringptr = findnextnumber(&mut l, stringptr);
                    if l.at(stringptr) == 0 {
                        return err(format!("Error:  Region {} has no {what}.", io.first_number + i));
                    }
                    (r[k], stringptr) = strtod(&l, stringptr);
                }
                stringptr = findnextnumber(&mut l, stringptr);
                r[4] = if l.at(stringptr) == 0 {
                    // TetGen bug (reproduced): the missing volume bound is the attribute.
                    r[3]
                } else {
                    strtod(&l, stringptr).0
                };
                io.regions.push(Region { point: [r[0], r[1], r[2]], attribute: r[3], max_volume: r[4] });
            }
        }

        // End of reading poly/smesh file.
        Ok(io)
    }

    /// tetgen.cxx:1361 (1.6.1) `load_off()`: reads a Geomview `.off` file (`.off` is appended to `filename` unless it
    /// ends with it): each face is a facet with one polygon. The smallest index of the faces decides `firstnumber`
    /// and must be 0 or 1 (so a file without faces is rejected).
    pub fn load_off(filename: impl AsRef<Path>) -> Result<Plc, Error> {
        Self::load_off_ply(filename.as_ref().as_os_str(), false)
    }

    /// tetgen.cxx:1522 (1.6.1) `load_ply()`: reads an ASCII `.ply` file (`.ply` is appended to `filename` unless it
    /// ends with it): its vertex and face elements (the first three numbers of a vertex line, the vertex list of a
    /// face line), as [`load_off`](Self::load_off) does after the header.
    pub fn load_ply(filename: impl AsRef<Path>) -> Result<Plc, Error> {
        Self::load_off_ply(filename.as_ref().as_os_str(), true)
    }

    /// `load_off()` (tetgen.cxx:1361) and `load_ply()` (tetgen.cxx:1522), which differ only in the header.
    fn load_off_ply(filebasename: &OsStr, ply: bool) -> Result<Plc, Error> {
        let mut io = Plc::default();
        let ext = if ply { ".ply" } else { ".off" };
        let mut nverts: i32 = 0;
        let mut iverts: i32 = 0;
        let mut nfaces: i32 = 0;
        let mut ifaces: i32 = 0;
        let mut line_count = 0;
        let mut endheader = false;
        let mut format = false;

        // Default, the off file's index is from '0'. We check it by remembering the
        //   smallest index we found in the file. It should be either 0 or 1.
        let mut smallestidx: i32 = 0;

        if filebasename.is_empty() {
            return err("Error:  No filename.");
        }
        let infilename = if ends_with(filebasename, ext) { filebasename.to_owned() } else { with_ext(filebasename, ext) };
        let name = infilename.to_string_lossy().into_owned();
        let Some(mut fp) = CFile::open(&infilename) else {
            return err(format!("  Unable to open file {name}"));
        };

        let mut facetlist: Vec<PlcFacet> = Vec::new();
        while let Some((mut l, mut bufferp)) = readline(&mut fp, &mut line_count) {
            if !ply && nverts == 0 {
                // Read header
                if let Some(s) = l.strstr(bufferp, "OFF") {
                    // Read mesh counts
                    bufferp = findnextnumber(&mut l, s); // Skip field "OFF".
                    if l.at(bufferp) == 0 {
                        // Read a non-empty line.
                        match readline(&mut fp, &mut line_count) {
                            Some((nl, nb)) => (l, bufferp) = (nl, nb),
                            None => return err(format!("Syntax error reading header on line {line_count} in file {name}")),
                        }
                    }
                    let counts = scan_d(&l, bufferp).and_then(|(a, e)| scan_d(&l, e).and_then(|(b, e)| scan_d(&l, e).map(|(c, _)| (a, b, c))));
                    match counts {
                        Some((a, b, _)) if a != 0 => (nverts, nfaces) = (a, b),
                        _ => return err(format!("Syntax error reading header on line {line_count} in file {name}")),
                    }
                    // Allocate memory for 'tetgenio'
                    if nverts > 0 {
                        smallestidx = nverts + 1; // A bigger enough number.
                    }
                }
            } else if ply && !endheader {
                // Find if it is the keyword "end_header".
                let s = l.strstr(bufferp, "end_header").or_else(|| l.strstr(bufferp, "End_header")).or_else(|| l.strstr(bufferp, "End_Header"));
                // strstr() is case sensitive.
                if s.is_some() {
                    // This is the end of the header section.
                    endheader = true;
                    continue;
                }
                // Parse the number of vertices and the number of faces.
                if nverts == 0 || nfaces == 0 {
                    // Find if it si the keyword "element".
                    if let Some(s) = l.strstr(bufferp, "element").or_else(|| l.strstr(bufferp, "Element")) {
                        bufferp = findnextfield(&l, s);
                        if l.at(bufferp) == 0 {
                            return err(format!("Syntax error reading element type on line{line_count} in file {name}"));
                        }
                        if nverts == 0 {
                            // Find if it is the keyword "vertex".
                            if let Some(s) = l.strstr(bufferp, "vertex").or_else(|| l.strstr(bufferp, "Vertex")) {
                                bufferp = findnextnumber(&mut l, s);
                                if l.at(bufferp) == 0 {
                                    return err(format!("Syntax error reading vertex number on line {line_count} in file {name}"));
                                }
                                (nverts, bufferp) = strtoi(&l, bufferp);
                                // Allocate memory for 'tetgenio'
                                if nverts > 0 {
                                    smallestidx = nverts + 1; // A big enough index.
                                }
                            }
                        }
                        if nfaces == 0 {
                            // Find if it is the keyword "face".
                            if let Some(s) = l.strstr(bufferp, "face").or_else(|| l.strstr(bufferp, "Face")) {
                                bufferp = findnextnumber(&mut l, s);
                                if l.at(bufferp) == 0 {
                                    return err(format!("Syntax error reading face number on line {line_count} in file {name}"));
                                }
                                (nfaces, bufferp) = strtoi(&l, bufferp);
                            }
                        }
                    } // It is not the string "element".
                }
                if !format {
                    // Find the keyword "format".
                    if let Some(s) = l.strstr(bufferp, "format").or_else(|| l.strstr(bufferp, "Format")) {
                        format = true;
                        bufferp = findnextfield(&l, s);
                        // Find if it is the string "ascii".
                        if l.strstr(bufferp, "ascii").or_else(|| l.strstr(bufferp, "ASCII")).is_none() {
                            return err("This routine only reads ascii format of ply files.");
                        }
                    }
                }
            } else if iverts < nverts {
                // Read vertex coordinates
                let mut coord = [0.0; 3];
                for c in coord.iter_mut() {
                    if l.at(bufferp) == 0 {
                        return err(format!("Syntax error reading vertex coords on line {line_count} in file {name}"));
                    }
                    let e;
                    (*c, e) = strtod(&l, bufferp);
                    bufferp = findnextnumber(&mut l, e);
                }
                io.points.push(coord);
                iverts += 1;
            } else if ifaces < nfaces {
                // Get next face
                // In .off format, each facet has one polygon, no hole.
                // Read the number of vertices, it should be greater than 0.
                let numberofvertices;
                (numberofvertices, bufferp) = strtoi(&l, bufferp);
                if numberofvertices == 0 {
                    return err(format!("Syntax error reading polygon on line {line_count} in file {name}"));
                }
                let n = count(numberofvertices, "polygon vertices")?;
                // Allocate memory for face vertices
                let mut vertexlist = Vec::with_capacity(n);
                for _ in 0..n {
                    bufferp = findnextnumber(&mut l, bufferp);
                    if l.at(bufferp) == 0 {
                        return err(format!("Syntax error reading polygon on line {line_count} in file {name}"));
                    }
                    let v;
                    (v, bufferp) = strtoi(&l, bufferp);
                    // Detect the smallest index.
                    if v < smallestidx {
                        smallestidx = v;
                    }
                    vertexlist.push(v);
                }
                facetlist.push(PlcFacet { polygons: vec![vertexlist], holes: Vec::new() });
                ifaces += 1;
            } else {
                // Should never get here
                // "Found extra text starting at line %d in file %s"
                break;
            }
        }

        // Decide the firstnumber of the index.
        if smallestidx == 0 {
            io.first_number = 0;
        } else if smallestidx == 1 {
            io.first_number = 1;
        } else {
            return err(format!("A wrong smallest index ({smallestidx}) was detected in file {name}"));
        }

        if iverts != nverts {
            return err(format!("Expected {nverts} vertices, but read only {iverts} vertices in file {name}"));
        }
        if ifaces != nfaces {
            return err(format!("Expected {nfaces} faces, but read only {ifaces} faces in file {name}"));
        }
        io.facets = facetlist;
        Ok(io)
    }

    /// tetgen.cxx:1752 (1.6.1) `load_stl()`: reads an `.stl` file (`.stl` is appended to `filename` unless it ends
    /// with it), ASCII if its first line starts with `solid` or `SOLID`, binary otherwise: every vertex of every
    /// triangle is a new point (TetGen merges the duplicates later, see [`Plc::stl`]), every triangle a facet;
    /// `firstnumber` is 1. TetGen bugs (reproduced): a binary file whose header starts with `solid` is read as ASCII
    /// and rejected (no vertices); a binary facet count above 100,000,000 is taken as big-endian. (A count so large
    /// that TetGen's `nfacets * 50` overflows is an error.)
    pub fn load_stl(filename: impl AsRef<Path>) -> Result<Plc, Error> {
        let filebasename = filename.as_ref().as_os_str();
        let mut io = Plc::default();
        let mut line_count = 0;

        if filebasename.is_empty() {
            return err("Error:  No filename.");
        }
        let infilename = if ends_with(filebasename, ".stl") { filebasename.to_owned() } else { with_ext(filebasename, ".stl") };
        let name = infilename.to_string_lossy().into_owned();
        let Some(mut fp) = CFile::open(&infilename) else {
            return err(format!("Error:  Unable to open file {name}"));
        };

        // "solid", or binary data header
        let Some(first) = fp.fgets(INPUTLINESIZE) else {
            return err(format!("Error:  Wrong number of vertices in file {name}."));
        };
        let starts = |w: &[u8]| (0..5).all(|k| first.at(k) == w[k]);
        let binary = !starts(b"solid") && !starts(b"SOLID");

        // STL file has no number of points available. Use a list to read points.
        let mut plist: Vec<[f64; 3]> = Vec::new();

        if !binary {
            let mut solid = true;
            while let Some((mut l, bufferp)) = readline(&mut fp, &mut line_count) {
                // The ASCII .stl file must start with the lower case keyword solid and
                //   end with endsolid.
                if !solid {
                    // Read header
                    if l.strstr(bufferp, "solid").is_some() {
                        solid = true;
                    }
                } else {
                    // We're inside the block of the solid.
                    // Is this the end of the solid.
                    if l.strstr(bufferp, "endsolid").is_some() {
                        solid = false;
                    } else {
                        // Read the XYZ coordinates if it is a vertex.
                        if let Some(mut b) = l.strstr(bufferp, "vertex") {
                            let mut coord = [0.0; 3];
                            for c in coord.iter_mut() {
                                b = findnextnumber(&mut l, b);
                                if l.at(b) == 0 {
                                    return err(format!("Syntax error reading vertex coords on line {line_count}"));
                                }
                                (*c, b) = strtod(&l, b);
                            }
                            plist.push(coord);
                        }
                    }
                }
            }
        } else {
            // rewind(fp);
            fp.pos = 0;
            fp.eof = false;
            while !fp.eof {
                if fp.fread(80).is_empty() {
                    break;
                }
                let n = fp.fread(4);
                let ret = n.len() == 4;
                let mut nfacets = if ret { u32::from_le_bytes([n[0], n[1], n[2], n[3]]) } else { 0 };
                let mut swap = false;
                if nfacets > 100000000 {
                    // Swapping bytes from binary file
                    swap = true;
                    nfacets = nfacets.swap_bytes();
                }
                if ret && nfacets != 0 {
                    let Some(size) = nfacets.checked_mul(50) else {
                        return err(format!("Error:  too many facets ({nfacets}) in the binary file {name}."));
                    };
                    let data = fp.fread(size as usize);
                    if data.len() == size as usize {
                        for i in 0..nfacets as usize {
                            let xyz = |k: usize| {
                                let o = i * 50 + 4 * k;
                                let b = [data[o], data[o + 1], data[o + 2], data[o + 3]];
                                if swap { f32::from_be_bytes(b) } else { f32::from_le_bytes(b) }
                            };
                            for j in 0..3 {
                                plist.push([xyz(3 + 3 * j) as f64, xyz(3 + 3 * j + 1) as f64, xyz(3 + 3 * j + 2) as f64]);
                            }
                        }
                    }
                }
            } // while (!feof(fp))
        } // binary

        let nverts = plist.len();
        // nverts should be an integer times 3 (every 3 vertices denote a face).
        if nverts == 0 || (nverts % 3 != 0) {
            return err(format!("Error:  Wrong number of vertices in file {name}."));
        }
        io.points = plist;

        // Default use '1' as the array starting index.
        io.first_number = 1;
        let nfaces = nverts / 3;
        io.facets = (0..nfaces)
            .map(|i| {
                // In .stl format, each facet has one polygon, no hole.
                // Each polygon has three vertices.
                let v = io.first_number + 3 * i as i32;
                PlcFacet { polygons: vec![vec![v, v + 1, v + 2]], holes: Vec::new() }
            })
            .collect();
        Ok(io)
    }

    /// tetgen.cxx:1924 (1.6.1) `load_medit(filename, 0)`: reads a Medit `.mesh` file as a surface (`.mesh` is
    /// appended to `filename` unless it ends with it): `Dimension`, `Vertices` (the reference of a vertex is
    /// skipped), `Triangles` and `Quadrilaterals` (each face a facet with one polygon and its reference as marker,
    /// sections appended). Every other section (`Edges`, `Tetrahedra`, `Corners`, ...) is skipped: TetGen reads no
    /// input edges from a `.mesh` file. TetGen bugs (reproduced): without a `Dimension` line the z coordinates are
    /// read as 0; a file without faces is rejected (the smallest face index decides `firstnumber`).
    pub fn load_medit(filename: impl AsRef<Path>) -> Result<Plc, Error> {
        let filebasename = filename.as_ref().as_os_str();
        let mut io = Plc::default();
        let istetmesh = false;
        let mut dimension = 0;
        let mut nverts: i32 = 0;
        let mut nfaces: i32;
        let mut line_count = 0;
        let mut smallestidx: i32 = 0;
        let mut facetlist: Vec<PlcFacet> = Vec::new();
        let mut facetmarkerlist: Option<Vec<i32>> = None;

        if filebasename.is_empty() {
            return err("Error:  No filename.");
        }
        let infilename = if ends_with(filebasename, ".mesh") { filebasename.to_owned() } else { with_ext(filebasename, ".mesh") };
        let name = infilename.to_string_lossy().into_owned();
        let Some(mut fp) = CFile::open(&infilename) else {
            return err(format!("Error:  Unable to open file {name}"));
        };
        let eof = |line_count: i32| err(format!("Unexpected end of file on line {line_count} in file {name}"));

        while let Some((mut l, mut bufferp)) = readline(&mut fp, &mut line_count) {
            if l.at(bufferp) == b'#' {
                continue; // A comment line is skipped.
            }
            if dimension == 0 {
                // Find if it is the keyword "Dimension".
                let s = l.strstr(bufferp, "Dimension").or_else(|| l.strstr(bufferp, "dimension")).or_else(|| l.strstr(bufferp, "DIMENSION"));
                if let Some(s) = s {
                    // Read the dimensions
                    bufferp = findnextnumber(&mut l, s); // Skip field "Dimension".
                    if l.at(bufferp) == 0 {
                        // Read a non-empty line.
                        match readline(&mut fp, &mut line_count) {
                            Some((nl, nb)) => (l, bufferp) = (nl, nb),
                            None => return eof(line_count),
                        }
                    }
                    (dimension, bufferp) = strtoi(&l, bufferp);
                    if dimension != 2 && dimension != 3 {
                        return err(format!("Unknown dimension in file on line {line_count} in file {name}"));
                    }
                    io.mesh_dim = dimension;
                }
            }
            if nverts == 0 {
                // Find if it is the keyword "Vertices".
                let s = l.strstr(bufferp, "Vertices").or_else(|| l.strstr(bufferp, "vertices")).or_else(|| l.strstr(bufferp, "VERTICES"));
                if let Some(s) = s {
                    // Read the number of vertices.
                    bufferp = findnextnumber(&mut l, s); // Skip field "Vertices".
                    if l.at(bufferp) == 0 {
                        // Read a non-empty line.
                        match readline(&mut fp, &mut line_count) {
                            Some((nl, nb)) => (l, bufferp) = (nl, nb),
                            None => return eof(line_count),
                        }
                    }
                    (nverts, _) = strtoi(&l, bufferp);
                    // Initialize the smallest index.
                    smallestidx = nverts.wrapping_add(1);
                    // Read the follwoing node list.
                    for _ in 0..nverts.max(0) {
                        let Some((mut l, mut bufferp)) = readline(&mut fp, &mut line_count) else {
                            return eof(line_count);
                        };
                        // Read vertex coordinates
                        let mut coord = [0.0; 3];
                        for (j, c) in coord.iter_mut().enumerate() {
                            if l.at(bufferp) == 0 {
                                return err(format!("Syntax error reading vertex coords on line {line_count} in file {name}"));
                            }
                            if (j < 2) || (dimension == 3) {
                                (*c, bufferp) = strtod(&l, bufferp);
                            } else {
                                *c = 0.0;
                            }
                            bufferp = findnextnumber(&mut l, bufferp);
                        }
                        io.points.push(coord);
                    }
                    continue;
                }
            }
            // (Tetrahedra are read only if 'istetmesh = 1'.)
            let _ = istetmesh;
            // (nfaces is 0 here: it is reset after each section of faces.)
            {
                // Find if it is the keyword "Triangles" or "Quadrilaterals".
                let mut corners = 0;
                let mut s = l.strstr(bufferp, "Triangles").or_else(|| l.strstr(bufferp, "triangles")).or_else(|| l.strstr(bufferp, "TRIANGLES"));
                if s.is_some() {
                    corners = 3;
                } else {
                    s = l.strstr(bufferp, "Quadrilaterals").or_else(|| l.strstr(bufferp, "quadrilaterals")).or_else(|| l.strstr(bufferp, "QUADRILATERALS"));
                    if s.is_some() {
                        corners = 4;
                    }
                }
                if let (3 | 4, Some(s)) = (corners, s) {
                    // Read the number of triangles (or quadrilaterals).
                    bufferp = findnextnumber(&mut l, s); // Skip field "Triangles".
                    if l.at(bufferp) == 0 {
                        // Read a non-empty line.
                        match readline(&mut fp, &mut line_count) {
                            Some((nl, nb)) => (l, bufferp) = (nl, nb),
                            None => return eof(line_count),
                        }
                    }
                    (nfaces, _) = strtoi(&l, bufferp);
                    // Allocate memory for 'tetgenio'
                    if nfaces > 0 && facetmarkerlist.is_none() {
                        // This is the first time to allocate facetlist.
                        facetmarkerlist = Some(Vec::new());
                    }
                    // Read the following list of faces.
                    for _ in 0..nfaces.max(0) {
                        let Some((mut l, mut bufferp)) = readline(&mut fp, &mut line_count) else {
                            return eof(line_count);
                        };
                        // In .mesh format, each facet has one polygon, no hole.
                        let mut vertexlist = Vec::with_capacity(corners);
                        // Read the vertices of the face.
                        for _ in 0..corners {
                            if l.at(bufferp) == 0 {
                                return err(format!("Syntax error reading face on line {line_count} in file {name}"));
                            }
                            let v;
                            (v, bufferp) = strtoi(&l, bufferp);
                            // Remember the smallest index.
                            if v < smallestidx {
                                smallestidx = v;
                            }
                            vertexlist.push(v);
                            bufferp = findnextnumber(&mut l, bufferp);
                        }
                        // Read the marker of the face if it exists.
                        let marker = if l.at(bufferp) != 0 { strtoi(&l, bufferp).0 } else { 0 };
                        facetlist.push(PlcFacet { polygons: vec![vertexlist], holes: Vec::new() });
                        facetmarkerlist.as_mut().unwrap().push(marker);
                    }
                    // Have read in a list of triangles/quads.
                    if nfaces < 0 {
                        // TetGen subtracts it from numberoffacets (and later writes before its arrays).
                        return err(format!("Error:  negative number of faces on line {line_count} in file {name}"));
                    }
                }
            }
        }

        // Decide the firstnumber of the index.
        if smallestidx == 0 {
            io.first_number = 0;
        } else if smallestidx == 1 {
            io.first_number = 1;
        } else {
            return err(format!("A wrong smallest index ({smallestidx}) was detected in file {name}"));
        }
        io.facets = facetlist;
        io.facet_markers = facetmarkerlist;
        Ok(io)
    }
}
