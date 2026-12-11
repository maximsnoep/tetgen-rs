//! The input of [`tetrahedralize_plc`](crate::tetrahedralize_plc): a piecewise linear complex as TetGen 1.6.1's
//! `tetgenio` holds it (tetgen.h:114, 1.6.1), and TetGen's file readers for it (`io.rs`).

/// A polygonal facet of a [`Plc`] (`tetgenio::facet`): one or more polygons (each a list of point indices, a closed
/// loop; a polygon of two points is a segment, of one point an isolated vertex), and points in its holes.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct PlcFacet {
    /// `polygonlist`: the polygons, as point indices counted from [`Plc::first_number`].
    pub polygons: Vec<Vec<i32>>,
    /// `holelist`: a point in each hole of the facet (in the facet's plane).
    pub holes: Vec<[f64; 3]>,
}

/// A region of a [`Plc`] (`tetgenio::regionlist`, five numbers per region): the tets of the subdomain that contains
/// `point` get `attribute` (with `-A`, [`Options::region_attributes`](crate::Options::region_attributes)) and the
/// volume bound `max_volume` (with `-a` without a number, [`Options::region_volumes`](crate::Options::region_volumes);
/// a bound of 0 or less is no bound).
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Region {
    pub point: [f64; 3],
    pub attribute: f64,
    pub max_volume: f64,
}

/// A subdomain given by a boundary triangle (`tetgenio::Subdomain_Facet`, read from a `.region` file): the region on
/// the side of the triangle `v1 v2 v3` its normal points to (right-hand rule) gets the attribute `tag` (0: a hole)
/// and the volume bound `max_volume`.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct SubdomainFacet {
    pub v1: i32,
    pub v2: i32,
    pub v3: i32,
    pub tag: i32,
    pub max_volume: f64,
}

/// A piecewise linear complex, as TetGen 1.6.1 takes it (`tetgenio`): points, polygonal facets with holes, input
/// edges (segments to keep), volume holes and regions. Point indices count from [`first_number`](Self::first_number)
/// (0 or 1), as in TetGen's files. Optional lists are `None` where TetGen's pointer would be NULL (TetGen treats a
/// missing list differently from a list of zeros, e.g. facets without markers get the marker -1).
#[derive(Clone, Debug, PartialEq)]
pub struct Plc {
    /// `firstnumber`: the index of the first point (0 or 1).
    pub first_number: i32,
    /// `mesh_dim`: the dimension of the points, 3 (default) or 2 (a `.node` or Medit file may say 2; the points then
    /// have z = 0). TetGen's point sorting uses it (`hilbert_init(in->mesh_dim)`).
    pub mesh_dim: i32,
    /// `pointlist`.
    pub points: Vec<[f64; 3]>,
    /// `numberofpointattributes`: the number of attributes per point.
    pub num_point_attributes: usize,
    /// `pointattributelist`: `num_point_attributes` numbers per point. TetGen copies them to the output vertices
    /// (Steiner points get zeros, or the average of the two ends of their edge with `-o2`).
    pub point_attributes: Vec<f64>,
    /// `numberofpointmtrs`: the number of metric values per point (`.mtr` file).
    pub num_point_metrics: usize,
    /// `pointmtrlist`: `num_point_metrics` numbers per point.
    pub point_metrics: Vec<f64>,
    /// `pointmarkerlist`: a marker per point (the output vertices carry markers only if the input points do).
    pub point_markers: Option<Vec<i32>>,
    /// `facetlist`.
    pub facets: Vec<PlcFacet>,
    /// `facetmarkerlist`: a marker per facet (`None`: every facet has the marker -1).
    pub facet_markers: Option<Vec<i32>>,
    /// `edgelist`: input edges (segments to keep), as pairs of point indices.
    pub edges: Vec<[i32; 2]>,
    /// `edgemarkerlist`: a marker per input edge.
    pub edge_markers: Option<Vec<i32>>,
    /// `holelist`: a point in each hole of the volume (the tets of the subdomain that contains it are removed).
    pub holes: Vec<[f64; 3]>,
    /// `regionlist`.
    pub regions: Vec<Region>,
    /// `facetconstraintlist` (`.var` file): pairs (facet marker, maximum area); used with `-q`.
    pub facet_constraints: Vec<[f64; 2]>,
    /// `segmentconstraintlist` (`.var` file): triples (point index, point index, maximum length); used with `-q`.
    pub segment_constraints: Vec<[f64; 3]>,
    /// `Subdomain_Facets` (`.region` file).
    pub subdomain_facets: Vec<SubdomainFacet>,
    /// Whether the PLC was read from an `.stl` file (`b->object == STL`): TetGen then merges duplicated points
    /// silently and removes them after the surface mesh (`jettisonnodes`), renumbering the points.
    pub stl: bool,
}

impl Default for Plc {
    /// An empty PLC, as `tetgenio::initialize()` (tetgen.h, 1.6.1) leaves it: `firstnumber` 0, `mesh_dim` 3.
    fn default() -> Self {
        Plc { first_number: 0, mesh_dim: 3, points: Vec::new(), num_point_attributes: 0, point_attributes: Vec::new(), num_point_metrics: 0, point_metrics: Vec::new(), point_markers: None, facets: Vec::new(), facet_markers: None, edges: Vec::new(), edge_markers: None, holes: Vec::new(), regions: Vec::new(), facet_constraints: Vec::new(), segment_constraints: Vec::new(), subdomain_facets: Vec::new(), stl: false }
    }
}
