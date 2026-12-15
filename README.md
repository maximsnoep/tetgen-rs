# tetgen-rs

An unofficial Rust port of [TetGen](https://wias-berlin.de/software/tetgen/) 1.6.1 by Hang Si: constrained Delaunay
tetrahedralization of closed triangle surfaces, with TetGen's quality refinement and mesh improvement. On the meshes
tested, [TetGenTests](https://codeberg.org/TetGen/TetGenTests) and [tue-alga/meshes](https://github.com/tue-alga/meshes),
it gives the same output as TetGen (every vertex bit for bit, the tets in the same order) wherever TetGen itself does
not fail, at comparable speed.

```rust
use tetgen_rs::{tetrahedralize, Options};

let mesh = tetrahedralize(&positions, &triangles, &Options::default())?; // tetgen -pMYYQ
let refined = tetrahedralize(&positions, &triangles, &Options { quality: Some(1.4), ..Options::default() })?; // -pq1.4MYYQ
println!("{} vertices, {} tets", mesh.vertices.len(), mesh.tets.len());
```

## Input and output

`tetrahedralize(positions, triangles, options)` takes a closed, manifold triangle surface. The input vertices come
first in the output; by default the boundary of the result is exactly the input surface (checked). The result,
`TetMesh`, holds what TetGen writes: vertices (`.node`), tets (`.ele`) with `-o2` edge nodes, boundary faces (`.face`)
and segments (`.edge`).

## Options

`Options::default()` is `tetgen -pMYYQ`. Each field is a TetGen switch; `#` is the switch's number. The fields that are
`true` by default (`-Y`, `-YY`, `-M`) are switches that keep the input surface as it is: set them to `false` to leave
the switch out.

| field | switch | default | |
|---|---|---|---|
| `quality` | `-q#` | off | refine until no tet has a radius-edge ratio above `#` (`-q` alone: 2.0; e.g. 1.4) |
| `min_dihedral` | `-q/#` | 3.5 | ... nor a dihedral angle below `#` degrees |
| `max_volume` | `-a#` | off | ... nor a volume above `#` |
| `min_edge_length` | `-L#` | 0: off | no new vertex closer than `#` to another |
| `growth_ratio` | `-L/#` | 0: off | above 0: start the refinement with field points |
| `max_steiner_points` | `-S#` | no limit | stop the refinement after `#` new vertices |
| `optlevel`, `opt_iterations` | `-O#`, `-O//#` | 3, 3 | the mesh improvement: highest flip level (0 to 9) and rounds |
| `opt_max_dihedral`, `opt_max_asp_ratio` | `-o/#`, `-o//#` | 177, 1000 | the improvement repairs tets with a dihedral angle or aspect ratio above `#` |
| `opt_max_edge_ratio` | `-o///#` | 100 | ... and treats those with an edge ratio above `#` as having a short edge |
| `second_order` | `-o2` | `false` | `true`: a node at the midpoint of every edge |
| `preserve_surface` | `-Y` | `true` | `true`: no new vertices on the input surface where TetGen can avoid them. `false`: the refinement splits the surface too |
| `strict_surface` | `-YY` | `true` | `true`: fail where TetGen must leave new vertices on the surface. `false`: accept them, as TetGen does with `-Y` alone |
| `steiner_suppression` | `-Y/#` | 2 | after the boundary recovery, remove its vertices on the surface: 0 no, 1 yes, 2 trying harder |
| `steiner_algorithm` | `-Y//#` | 1 | where the boundary recovery places new vertices (1 or 2) |
| `segment_enc_angle`, `facet_enc_dihed_angle` | `-q//#`, `-q///#` | 90, 90 | encroachment angles for splitting the surface (only with `preserve_surface: false`) |
| `no_merge` | `-M` | `true` | `false`: merge adjacent coplanar triangles, meeting at an angle above `facet_separate_angle` (`-p#`, 179.9) (only with `preserve_surface: false`) |
| `verbose` | `-V` | 0 | TetGen's messages on stderr, one level per `V` |
| `shuffle` | | `Shuffle::Glibc` | the mesh of TetGen's Linux build (`Shuffle::Glibc`) or Windows build (`Shuffle::Msvc`) |
| `midpoint_fallback` | | `false` | `true`: where TetGen 1.6.1 fails to split a missing input edge, mesh again as TetGen 1.5.1 does (see below) |

Not ported: `-r`, `-m`, `-i`, `-R`, `-D`, `-c`, `-w` and the output switches.

## Differences from TetGen

The original TetGen's output is platform-dependent: it shuffles the points with the C library's `rand()`, which differs
between Linux and Windows. tetgen-rs implements both, so it gives the same mesh on every platform: by default that of
TetGen's Linux build, or with `shuffle: Shuffle::Msvc` that of its Windows build.

TetGen 1.6.1 can fail with an internal error where it cannot split a missing input edge during boundary recovery, for
example on an input edge in a flat, cocircular quad on the convex hull. tetgen-rs fails there too, unless
`midpoint_fallback` is set: then it meshes again, splitting such edges at their midpoints as TetGen 1.5.1 does. Its
output then differs from TetGen 1.6.1's only where TetGen 1.6.1 fails.

## License

AGPL-3.0-or-later, like TetGen (see `LICENSE`). TetGen is Copyright (C) 2002–2026 Hang Si; this port, a
function-by-function translation of TetGen 1.6.1 made in 2026, is Copyright (C) 2026 Maxim Snoep. It is not an
official TetGen release.
