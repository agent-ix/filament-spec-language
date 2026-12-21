// SPDX-License-Identifier: AGPL-3.0-or-later
//! The one definition of each form's node path (FSpec FR-322 "Structural node
//! identity") and of the key built from it.
//!
//! Every producer, emitter and reader that writes a node key for one of these
//! forms calls the form's function here rather than spelling the segments
//! itself. A path function returns the segments only; [`node_key`] builds the
//! key from a package, a path and the ordinal the caller's own rule chose
//! (FR-322 lets a producer choose any ordinal that is unique per package and
//! path, so no form here fixes one).

use filament_exact::{
    length_amount, Bounds, InvalidNodeKey, LimitKind, Needed, NodeKey, PathSegment, PhysicalStop,
    SemanticStop, Stop, StorageBudget,
};
use ix_trace_rs::implements;

/// The segments of a node path.
pub type NodePath = Vec<PathSegment>;

/// The built-in scalar types whose nodes carry no declaration (FSpec FR-322,
/// path `["scalar_type", form]`; FSL FR-092 builds the nodes).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum BuiltinScalar {
    /// `Boolean`.
    Boolean,
    /// `Integer`.
    Integer,
    /// `Rational`.
    Rational,
    /// `String`.
    String,
    /// `Text`.
    Text,
}

impl BuiltinScalar {
    /// The semantic form the type's node carries, its path's second segment.
    #[must_use]
    pub const fn form(self) -> &'static str {
        match self {
            Self::Boolean => "boolean",
            Self::Integer => "integer",
            Self::Rational => "rational",
            Self::String => "string",
            Self::Text => "text",
        }
    }
}

/// `error` as the kernel stop that carries a refused node identity.
pub(crate) fn node_stop(error: InvalidNodeKey) -> Stop {
    Stop::Semantic(SemanticStop::NodeKey(error))
}

/// The key of `package`, `path` and `ordinal`: the one constructor of every
/// form's key. The kernel reserves the key's package, path and segment text
/// against `storage`.
///
/// # Errors
///
/// The kernel [`Stop`] when the package is empty, the path is empty, the
/// ordinal is out of range, a limit is reached, storage cannot be reserved or
/// the work is cancelled.
pub fn node_key(
    package: &str,
    path: NodePath,
    ordinal: u64,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<NodeKey, Stop> {
    NodeKey::construct(owned_text(package, bounds)?, path, ordinal, bounds, storage)
}

/// A copy of `text` whose length is checked against the caller's text input
/// limit before any byte is allocated.
pub(crate) fn owned_text(text: &str, bounds: &Bounds) -> Result<String, Stop> {
    bounds.poll()?;
    let bound = bounds.limits().text_input_bytes;
    if length_amount(text.len()) > bound {
        return Err(Stop::ValueLimit {
            limit: LimitKind::TextInputBytes,
            bound,
            needed: Needed::Exact(length_amount(text.len())),
        });
    }
    let mut owned = String::new();
    owned.try_reserve_exact(text.len()).map_err(|_| {
        Stop::Physical(PhysicalStop::Allocation {
            requested_bytes: text.len(),
        })
    })?;
    owned.push_str(text);
    Ok(owned)
}

/// One text segment of a path.
fn segment(text: &str, bounds: &Bounds) -> Result<PathSegment, Stop> {
    owned_text(text, bounds).map(PathSegment::Text)
}

/// An empty path with room for `capacity` segments, reserved fallibly.
fn path_with(capacity: usize) -> Result<NodePath, Stop> {
    let mut path = Vec::new();
    path.try_reserve_exact(capacity).map_err(|_| {
        Stop::Physical(PhysicalStop::Allocation {
            requested_bytes: capacity.saturating_mul(std::mem::size_of::<PathSegment>()),
        })
    })?;
    Ok(path)
}

/// A path of text segments, each admitted against the text input limit.
fn text_path<'a>(
    names: impl IntoIterator<IntoIter: ExactSizeIterator, Item = &'a str>,
    tail: usize,
    bounds: &Bounds,
) -> Result<NodePath, Stop> {
    let names = names.into_iter();
    let mut path = path_with(names.len().saturating_add(tail))?;
    for name in names {
        path.push(segment(name, bounds)?);
    }
    Ok(path)
}

/// A declared node's path: its declaration's segments. An opaque IR
/// declaration string is one segment; callers never split it into inferred
/// scopes.
///
/// # Errors
///
/// A kernel [`Stop`] when a segment exceeds the text input limit, storage
/// cannot be reserved or the work is cancelled.
pub fn declared_path<'a>(
    names: impl IntoIterator<IntoIter: ExactSizeIterator, Item = &'a str>,
    bounds: &Bounds,
) -> Result<NodePath, Stop> {
    text_path(names, 0, bounds)
}

/// A declared node's path under an optional leading `prefix` segment: the
/// prefix, then `names`, with the storage reserved before any segment is
/// built.
///
/// # Errors
///
/// A kernel [`Stop`] as for [`declared_path`].
pub fn prefixed_declared_path(
    prefix: Option<&str>,
    names: &[String],
    bounds: &Bounds,
) -> Result<NodePath, Stop> {
    let mut path = path_with(names.len().saturating_add(usize::from(prefix.is_some())))?;
    if let Some(prefix) = prefix {
        path.push(segment(prefix, bounds)?);
    }
    for name in names {
        path.push(segment(name, bounds)?);
    }
    Ok(path)
}

/// A protocol clause's path (FSpec FR-322 "Protocol clause owner identity"):
/// its declaration's segments and, with an `owner`, one final operand naming
/// that node.
///
/// # Errors
///
/// A kernel [`Stop`] as for [`declared_path`].
#[implements("FR-383-AC-26")]
pub fn owner_clause_path<'a>(
    names: impl IntoIterator<IntoIter: ExactSizeIterator, Item = &'a str>,
    owner: Option<&NodeKey>,
    bounds: &Bounds,
) -> Result<NodePath, Stop> {
    let mut path = text_path(names, usize::from(owner.is_some()), bounds)?;
    path.extend(owner.cloned().map(PathSegment::Node));
    Ok(path)
}

/// A derived node's path under FSpec FR-322's non-group rule:
/// `[node_tag, semantic_form, ...operands]`. Recursion-group members use their
/// producer-chosen path instead.
///
/// # Errors
///
/// A kernel [`Stop`] as for [`declared_path`].
pub fn derived_path(
    node_tag: &str,
    semantic_form: &str,
    operands: Vec<PathSegment>,
    bounds: &Bounds,
) -> Result<NodePath, Stop> {
    let mut path = text_path([node_tag, semantic_form], operands.len(), bounds)?;
    path.extend(operands);
    Ok(path)
}

/// A model declaration's path (FSpec FR-322 "Model-owned members"):
/// `[tag, form, node]`, the node string one opaque segment.
///
/// # Errors
///
/// A kernel [`Stop`] as for [`declared_path`].
pub fn model_declaration_path(
    tag: &str,
    form: &str,
    node: &str,
    bounds: &Bounds,
) -> Result<NodePath, Stop> {
    declared_path([tag, form, node], bounds)
}

/// The path of a model-owned member (FSpec FR-322 "Model-owned members"):
/// `["model", form, node, ..path]`, the IR `declaration_id` shape.
///
/// # Errors
///
/// A kernel [`Stop`] as for [`declared_path`].
pub fn model_member_path(
    form: &str,
    node: &str,
    path: &[String],
    bounds: &Bounds,
) -> Result<NodePath, Stop> {
    let mut member = text_path(["model", form, node], path.len(), bounds)?;
    for name in path {
        member.push(segment(name, bounds)?);
    }
    Ok(member)
}

/// The path of the generated node that holds a model's correspondence
/// literals: `["correspondence", "model_correspondence", identity]`.
///
/// # Errors
///
/// A kernel [`Stop`] as for [`declared_path`].
pub fn model_correspondence_path(identity: &str, bounds: &Bounds) -> Result<NodePath, Stop> {
    declared_path(["correspondence", "model_correspondence", identity], bounds)
}

/// The path of a selected model package's root node (FSpec FR-322
/// `model_root`).
///
/// # Errors
///
/// A kernel [`Stop`] as for [`declared_path`].
pub fn model_root_path(bounds: &Bounds) -> Result<NodePath, Stop> {
    declared_path(["model", "model_root"], bounds)
}

/// The path of the object type `name` a unit declares in its source: the type
/// name alone, under the checked package.
///
/// # Errors
///
/// A kernel [`Stop`] as for [`declared_path`].
pub fn source_object_path(name: &str, bounds: &Bounds) -> Result<NodePath, Stop> {
    declared_path([name], bounds)
}

/// The key of the object type `name` a unit of `package` declares in its
/// source (FSL FR-569), ordinal 0. Every route that names a source object type
/// keys it here.
///
/// # Errors
///
/// A kernel [`Stop`] when no key can be formed or work stops.
pub fn source_object_node_key(
    package: &str,
    name: &str,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<NodeKey, Stop> {
    node_key(
        package,
        source_object_path(name, bounds)?,
        0,
        bounds,
        storage,
    )
}

/// The names of a built-in scalar type node's path (FSpec FR-322 "Nominal
/// nodes"): `["scalar_type", form]`. A checked-package id writes them as name
/// segments; [`builtin_scalar_path`] writes them as text segments.
#[must_use]
pub const fn builtin_scalar_names(scalar: BuiltinScalar) -> [&'static str; 2] {
    ["scalar_type", scalar.form()]
}

/// The path of a built-in scalar type node: [`builtin_scalar_names`] as text
/// segments.
///
/// # Errors
///
/// A kernel [`Stop`] as for [`declared_path`].
pub fn builtin_scalar_path(scalar: BuiltinScalar, bounds: &Bounds) -> Result<NodePath, Stop> {
    declared_path(builtin_scalar_names(scalar), bounds)
}

/// The path of a clock-place template (FSpec FR-322 "Timed-model nodes").
///
/// # Errors
///
/// A kernel [`Stop`] as for [`declared_path`].
pub fn clock_place_path(bounds: &Bounds) -> Result<NodePath, Stop> {
    declared_path(["timed_model", "clock_place"], bounds)
}

/// A timed model's root name uses the domain package's FR-814 module name
/// followed by `Timed` (FSL FR-850, FR-940).
///
/// # Errors
///
/// A kernel [`Stop`] if a name cannot be allocated or exceeds the text input
/// limit.
#[implements("FR-850-AC-9")]
pub fn timed_root_name(model_owner: &str, bounds: &Bounds) -> Result<[String; 2], Stop> {
    let module =
        fsl_foundation::identifier_mangling::try_module_name(model_owner).map_err(node_stop)?;
    Ok([owned_text(&module, bounds)?, owned_text("Timed", bounds)?])
}

/// The path of a timed model's root node.
///
/// # Errors
///
/// A kernel [`Stop`] as for [`timed_root_name`].
pub fn timed_root_path(model_owner: &str, bounds: &Bounds) -> Result<NodePath, Stop> {
    let [module, timed] = timed_root_name(model_owner, bounds)?;
    let mut path = path_with(2)?;
    path.push(PathSegment::Text(module));
    path.push(PathSegment::Text(timed));
    Ok(path)
}

/// The path of the member `member` of the union declared at `declaration`
/// (FSL FR-319): the declaration's path with the member name last. The
/// declaration's own segments are text; a nested node segment has no owned
/// copy in the kernel, so such a declaration is refused with
/// [`InvalidNodeKey::EmptyPath`].
///
/// # Errors
///
/// A kernel [`Stop`] as for [`declared_path`].
pub fn union_member_path(
    declaration: &NodeKey,
    member: &str,
    bounds: &Bounds,
) -> Result<NodePath, Stop> {
    let mut path = path_with(0)?;
    for segment_view in declaration.view().path() {
        bounds.poll()?;
        match segment_view {
            filament_exact::PathSegmentView::Text(text) => {
                path.try_reserve(1).map_err(|_| {
                    Stop::Physical(PhysicalStop::Allocation {
                        requested_bytes: std::mem::size_of::<PathSegment>(),
                    })
                })?;
                path.push(segment(text, bounds)?);
            }
            filament_exact::PathSegmentView::Node(_) => {
                return Err(node_stop(InvalidNodeKey::EmptyPath))
            }
        }
    }
    path.try_reserve(1).map_err(|_| {
        Stop::Physical(PhysicalStop::Allocation {
            requested_bytes: std::mem::size_of::<PathSegment>(),
        })
    })?;
    path.push(segment(member, bounds)?);
    Ok(path)
}

/// The path of the enum value `case` of the enum declared at `declaration`
/// (FSpec FR-141: `["value", "enum_value", declaration, case]`).
///
/// # Errors
///
/// A kernel [`Stop`] as for [`declared_path`].
pub fn enum_value_path(
    declaration: &NodeKey,
    case: &str,
    bounds: &Bounds,
) -> Result<NodePath, Stop> {
    let mut path = text_path(["value", "enum_value"], 2, bounds)?;
    path.push(PathSegment::Node(declaration.clone()));
    path.push(segment(case, bounds)?);
    Ok(path)
}

/// The path of a clock binding (FSL FR-255, FR-933): `["clock-binding", form,
/// clock]` and, for a binding with a unit, that unit.
///
/// # Errors
///
/// A kernel [`Stop`] as for [`declared_path`].
pub fn clock_binding_path(
    form: &str,
    clock: &str,
    unit: Option<&str>,
    bounds: &Bounds,
) -> Result<NodePath, Stop> {
    let mut path = text_path(
        ["clock-binding", form, clock],
        usize::from(unit.is_some()),
        bounds,
    )?;
    if let Some(unit) = unit {
        path.push(segment(unit, bounds)?);
    }
    Ok(path)
}

/// The path of a `probabilistic` node (FSpec FR-640): `["probabilistic", form,
/// operands...]`.
///
/// # Errors
///
/// A kernel [`Stop`] as for [`declared_path`].
pub fn probabilistic_path(
    form: &str,
    operands: Vec<PathSegment>,
    bounds: &Bounds,
) -> Result<NodePath, Stop> {
    let mut path = text_path(["probabilistic", form], operands.len(), bounds)?;
    path.extend(operands);
    Ok(path)
}

/// The path of a plan node: its text segments.
///
/// # Errors
///
/// A kernel [`Stop`] as for [`declared_path`].
pub fn plan_path(segments: &[&str], bounds: &Bounds) -> Result<NodePath, Stop> {
    declared_path(segments.iter().copied(), bounds)
}
