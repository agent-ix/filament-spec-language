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

use filament_exact::{InvalidNodeKey, NodeKey, PathSegment};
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

/// The key of `package`, `path` and `ordinal`: the one constructor of every
/// form's key.
///
/// # Errors
///
/// [`InvalidNodeKey`] when the package is empty or storage cannot be reserved.
pub fn node_key(package: &str, path: NodePath, ordinal: u64) -> Result<NodeKey, InvalidNodeKey> {
    NodeKey::new(package.to_owned(), path, ordinal)
}

/// A path of `segments` followed by `tail`, with its storage reserved up
/// front so an allocation failure is a refusal.
fn path_of(
    segments: impl ExactSizeIterator<Item = PathSegment>,
    tail: usize,
) -> Result<NodePath, InvalidNodeKey> {
    let requested = segments.len().saturating_add(tail);
    let mut path = Vec::new();
    path.try_reserve_exact(requested)
        .map_err(|_| InvalidNodeKey::Allocation {
            requested: requested.saturating_mul(std::mem::size_of::<PathSegment>()),
        })?;
    path.extend(segments);
    Ok(path)
}

/// A declared node's path: its declaration's segments. An opaque IR
/// declaration string is one segment; callers never split it into inferred
/// scopes.
///
/// # Errors
///
/// [`InvalidNodeKey::Allocation`] when the storage cannot be reserved.
pub fn declared_path(
    names: impl IntoIterator<IntoIter: ExactSizeIterator, Item = String>,
) -> Result<NodePath, InvalidNodeKey> {
    path_of(names.into_iter().map(PathSegment::Text), 0)
}

/// A declared node's path under an optional leading `prefix` segment: the
/// prefix, then `names`, with the storage reserved before any segment is
/// built.
///
/// # Errors
///
/// [`InvalidNodeKey::Allocation`] when the storage cannot be reserved.
pub fn prefixed_declared_path(
    prefix: Option<&str>,
    names: &[String],
) -> Result<NodePath, InvalidNodeKey> {
    let mut path = path_of(
        prefix
            .into_iter()
            .map(|prefix| PathSegment::Text(prefix.to_owned())),
        names.len(),
    )?;
    path.extend(names.iter().cloned().map(PathSegment::Text));
    Ok(path)
}

/// A protocol clause's path (FSpec FR-322 "Protocol clause owner identity"):
/// its declaration's segments and, with an `owner`, one final operand naming
/// that node.
///
/// # Errors
///
/// [`InvalidNodeKey::Allocation`] when the storage cannot be reserved.
#[implements("FR-383-AC-26")]
pub fn owner_clause_path<'a>(
    names: impl IntoIterator<IntoIter: ExactSizeIterator, Item = &'a str>,
    owner: Option<&NodeKey>,
) -> Result<NodePath, InvalidNodeKey> {
    let mut path = path_of(
        names
            .into_iter()
            .map(|name| PathSegment::Text(name.to_owned())),
        usize::from(owner.is_some()),
    )?;
    path.extend(owner.cloned().map(PathSegment::Node));
    Ok(path)
}

/// A derived node's path under FSpec FR-322's non-group rule:
/// `[node_tag, semantic_form, ...operands]`. Recursion-group members use their
/// producer-chosen path instead.
///
/// # Errors
///
/// [`InvalidNodeKey::Allocation`] when the storage cannot be reserved.
pub fn derived_path(
    node_tag: &str,
    semantic_form: &str,
    operands: Vec<PathSegment>,
) -> Result<NodePath, InvalidNodeKey> {
    let mut path = path_of(
        [
            PathSegment::Text(node_tag.to_owned()),
            PathSegment::Text(semantic_form.to_owned()),
        ]
        .into_iter(),
        operands.len(),
    )?;
    path.extend(operands);
    Ok(path)
}

/// A model declaration's path (FSpec FR-322 "Model-owned members"):
/// `[tag, form, node]`, the node string one opaque segment.
///
/// # Errors
///
/// [`InvalidNodeKey::Allocation`] when the storage cannot be reserved.
pub fn model_declaration_path(
    tag: &str,
    form: &str,
    node: &str,
) -> Result<NodePath, InvalidNodeKey> {
    declared_path([tag.to_owned(), form.to_owned(), node.to_owned()])
}

/// The path of a model-owned member (FSpec FR-322 "Model-owned members"):
/// `["model", form, node, ..path]`, the IR `declaration_id` shape.
///
/// # Errors
///
/// [`InvalidNodeKey::Allocation`] when the storage cannot be reserved.
pub fn model_member_path(
    form: &str,
    node: &str,
    path: &[String],
) -> Result<NodePath, InvalidNodeKey> {
    let mut member = path_of(
        [
            PathSegment::Text("model".to_owned()),
            PathSegment::Text(form.to_owned()),
            PathSegment::Text(node.to_owned()),
        ]
        .into_iter(),
        path.len(),
    )?;
    member.extend(path.iter().cloned().map(PathSegment::Text));
    Ok(member)
}

/// The path of the generated node that holds a model's correspondence
/// literals: `["correspondence", "model_correspondence", identity]`.
///
/// # Errors
///
/// [`InvalidNodeKey::Allocation`] when the storage cannot be reserved.
pub fn model_correspondence_path(identity: &str) -> Result<NodePath, InvalidNodeKey> {
    declared_path([
        "correspondence".to_owned(),
        "model_correspondence".to_owned(),
        identity.to_owned(),
    ])
}

/// The path of a selected model package's root node (FSpec FR-322
/// `model_root`).
///
/// # Errors
///
/// [`InvalidNodeKey::Allocation`] when the storage cannot be reserved.
pub fn model_root_path() -> Result<NodePath, InvalidNodeKey> {
    declared_path(["model".to_owned(), "model_root".to_owned()])
}

/// The path of the object type `name` a unit declares in its source: the type
/// name alone, under the checked package.
///
/// # Errors
///
/// [`InvalidNodeKey::Allocation`] when the storage cannot be reserved.
pub fn source_object_path(name: &str) -> Result<NodePath, InvalidNodeKey> {
    declared_path([name.to_owned()])
}

/// The key of the object type `name` a unit of `package` declares in its
/// source (FSL FR-569), ordinal 0, or `None` when no key can be formed. Every
/// route that names a source object type keys it here.
#[must_use]
pub fn source_object_node_key(package: &str, name: &str) -> Option<NodeKey> {
    node_key(package, source_object_path(name).ok()?, 0).ok()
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
/// [`InvalidNodeKey::Allocation`] when the storage cannot be reserved.
pub fn builtin_scalar_path(scalar: BuiltinScalar) -> Result<NodePath, InvalidNodeKey> {
    declared_path(builtin_scalar_names(scalar).map(str::to_owned))
}

/// The path of a clock-place template (FSpec FR-322 "Timed-model nodes").
///
/// # Errors
///
/// [`InvalidNodeKey::Allocation`] when the storage cannot be reserved.
pub fn clock_place_path() -> Result<NodePath, InvalidNodeKey> {
    declared_path(["timed_model".to_owned(), "clock_place".to_owned()])
}

/// A timed model's root name uses the domain package's FR-814 module name
/// followed by `Timed` (FSL FR-850, FR-940).
///
/// # Errors
///
/// [`InvalidNodeKey::Allocation`] if the name cannot be allocated.
#[implements("FR-850-AC-9")]
pub fn timed_root_name(model_owner: &str) -> Result<[String; 2], InvalidNodeKey> {
    let module = fsl_foundation::identifier_mangling::try_module_name(model_owner)?;
    let mut timed = String::new();
    timed
        .try_reserve_exact("Timed".len())
        .map_err(|_| InvalidNodeKey::Allocation { requested: "Timed".len() })?;
    timed.push_str("Timed");
    Ok([module, timed])
}

/// The path of a timed model's root node.
///
/// # Errors
///
/// [`InvalidNodeKey::Allocation`] when the storage cannot be reserved.
pub fn timed_root_path(model_owner: &str) -> Result<NodePath, InvalidNodeKey> {
    declared_path(timed_root_name(model_owner)?)
}

/// The path of the member `member` of the union declared at `declaration`
/// (FSL FR-319): the declaration's path with the member name last.
///
/// # Errors
///
/// [`InvalidNodeKey::Allocation`] when the storage cannot be reserved.
pub fn union_member_path(declaration: &NodeKey, member: &str) -> Result<NodePath, InvalidNodeKey> {
    let mut path = declaration.path();
    path.try_reserve_exact(1)
        .map_err(|_| InvalidNodeKey::Allocation {
            requested: std::mem::size_of::<PathSegment>(),
        })?;
    path.push(PathSegment::Text(member.to_owned()));
    Ok(path)
}

/// The path of the enum value `case` of the enum declared at `declaration`
/// (FSpec FR-141: `["value", "enum_value", declaration, case]`).
///
/// # Errors
///
/// [`InvalidNodeKey::Allocation`] when the storage cannot be reserved.
pub fn enum_value_path(declaration: &NodeKey, case: &str) -> Result<NodePath, InvalidNodeKey> {
    path_of(
        [
            PathSegment::Text("value".to_owned()),
            PathSegment::Text("enum_value".to_owned()),
            PathSegment::Node(declaration.clone()),
            PathSegment::Text(case.to_owned()),
        ]
        .into_iter(),
        0,
    )
}

/// The path of a clock binding (FSL FR-255, FR-933): `["clock-binding", form,
/// clock]` and, for a binding with a unit, that unit.
///
/// # Errors
///
/// [`InvalidNodeKey::Allocation`] when the storage cannot be reserved.
pub fn clock_binding_path(
    form: &str,
    clock: &str,
    unit: Option<&str>,
) -> Result<NodePath, InvalidNodeKey> {
    let mut path = path_of(
        [
            PathSegment::Text("clock-binding".to_owned()),
            PathSegment::Text(form.to_owned()),
            PathSegment::Text(clock.to_owned()),
        ]
        .into_iter(),
        usize::from(unit.is_some()),
    )?;
    path.extend(unit.map(|unit| PathSegment::Text(unit.to_owned())));
    Ok(path)
}

/// The path of a `probabilistic` node (FSpec FR-640): `["probabilistic", form,
/// operands...]`.
///
/// # Errors
///
/// [`InvalidNodeKey::Allocation`] when the storage cannot be reserved.
pub fn probabilistic_path(
    form: &str,
    operands: Vec<PathSegment>,
) -> Result<NodePath, InvalidNodeKey> {
    let mut path = path_of(
        [
            PathSegment::Text("probabilistic".to_owned()),
            PathSegment::Text(form.to_owned()),
        ]
        .into_iter(),
        operands.len(),
    )?;
    path.extend(operands);
    Ok(path)
}

/// The path of a plan node: its text segments.
///
/// # Errors
///
/// [`InvalidNodeKey::Allocation`] when the storage cannot be reserved.
pub fn plan_path(segments: &[&str]) -> Result<NodePath, InvalidNodeKey> {
    declared_path(segments.iter().map(|segment| (*segment).to_owned()))
}
