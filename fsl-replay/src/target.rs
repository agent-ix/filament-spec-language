// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-070, FR-071 (FSpec FR-323): the replay target.
//!
//! A counterexample packet, its envelope and the replay request each select
//! the item to replay by exactly one of three FR-323 target members: a
//! function's [`QualifiedName`], a frame's [`FrameOperation`] or a state
//! clause's own declared [`QualifiedName`]. [`ReplayTargetMembers`] is the
//! wire shape (each member optional, so a packet can omit or double one),
//! and [`ReplayTarget`] is the one typed target a reader builds from it.

use std::fmt;

use filament_exact::{Identifier, NodeKey};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::QualifiedName;
use fsl_semantics::library::LibraryName;
use ix_trace_rs::implements;

/// The operation a frame counterexample refutes, FSpec FR-323's
/// `frame_operation` replay target: its declaring object type's `QualifiedName`
/// (`M::T`, the model alias then the type) and the operation's name.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FrameOperation {
    /// The declaring object type, `M::T`.
    pub object: QualifiedName,
    /// The operation's name.
    pub operation: Identifier,
}

impl fmt::Display for FrameOperation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for segment in self.object.segments() {
            write!(f, "{}::", segment.as_str())?;
        }
        f.write_str(self.operation.as_str())
    }
}

/// One of FSpec FR-323's replay target members, in FR-323's order.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum TargetMember {
    /// `function`: a function's `QualifiedName`.
    Function,
    /// `frame_operation`: `{object, operation}`.
    FrameOperation,
    /// `state_clause`: a state clause's declared `QualifiedName`.
    StateClause,
}

/// Typed internal selector for a model-derived temporal replay (FSpec
/// FR-071-AC-34). It is deliberately absent from `RequestTargetWire` and
/// cannot be converted to an FR-323 target member.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ModelSubjectTarget {
    model_root: NodeKey,
}

impl ModelSubjectTarget {
    /// Select the model root named by a generated model-item occurrence.
    /// The replay entry checks that this root belongs to the admitted package.
    #[implements("FR-071-AC-34")]
    pub fn from_occurrence(occurrence: &OccurrenceKey) -> Option<Self> {
        (occurrence.origin().role().as_str() == "generated" && occurrence.origin().ordinal() == 0)
            .then(|| Self {
                model_root: occurrence.node().clone(),
            })
    }

    /// The selected model's structural root node.
    pub fn model_root(&self) -> &NodeKey {
        &self.model_root
    }
}

/// The RFC 6901 pointer of the `function` target's optional owner.
pub(crate) const FUNCTION_OWNER_POINTER: &str = "/replay/function_owner";

impl TargetMember {
    /// The member's wire name.
    pub fn name(self) -> &'static str {
        match self {
            Self::Function => "function",
            Self::FrameOperation => "frame_operation",
            Self::StateClause => "state_clause",
        }
    }

    /// The RFC 6901 pointer of this member in a replay request.
    pub fn pointer(self) -> &'static str {
        match self {
            Self::Function => "/replay/function",
            Self::FrameOperation => "/replay/frame_operation",
            Self::StateClause => "/replay/state_clause",
        }
    }
}

impl fmt::Display for TargetMember {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

/// The replay entries that read a replay target, as a refusal names them.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum ReplayEntry {
    /// `replay` (FR-098).
    Replay,
    /// `replay_value_parity` (FR-357).
    ReplayValueParity,
    /// `replay_operator_parity` (FR-357).
    ReplayOperatorParity,
    /// `replay_composite_parity` (FR-358).
    ReplayCompositeParity,
    /// `replay_frame` (FR-116).
    ReplayFrame,
    /// `replay_state_clause` (FR-122).
    ReplayStateClause,
}

impl ReplayEntry {
    /// The entry's function name.
    pub fn name(self) -> &'static str {
        match self {
            Self::Replay => "replay",
            Self::ReplayValueParity => "replay_value_parity",
            Self::ReplayOperatorParity => "replay_operator_parity",
            Self::ReplayCompositeParity => "replay_composite_parity",
            Self::ReplayFrame => "replay_frame",
            Self::ReplayStateClause => "replay_state_clause",
        }
    }
}

impl fmt::Display for ReplayEntry {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

/// Which declaration a named replay target selects.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum NamedKind {
    /// A function, by its declared name (`function`).
    Function,
    /// A state clause, by its declared name (`state_clause`).
    StateClause,
}

/// The one item a packet, envelope or request selects (FSpec FR-323). It
/// holds typed names only. A declared name is a component of the target,
/// never an identity on its own (FR-088-AC-6): it is resolved against the
/// recompiled package, so it sits beside the kind of declaration it names.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ReplayTarget {
    /// Internal typed selector for model-derived temporal replay. This arm
    /// has no conversion to an FR-323 target member.
    ModelSubject(ModelSubjectTarget),
    /// A function or a state clause, by its declared name (FR-098, FR-122).
    Declaration {
        /// Which kind of declaration the name selects.
        kind: NamedKind,
        /// The declared name.
        name: QualifiedName,
        /// The library that declares the function, for a `function` target
        /// naming a function of a direct import of the unit; `None` selects
        /// the unit's own function (FR-098, FR-121).
        owner: Option<LibraryName>,
        /// A `function` request's FSpec FR-323 `occurrence_key`: the failing
        /// node's occurrence key, which selects the claim the replay decides
        /// (FR-071, FR-098). Present on every decoded `function` request;
        /// absent on a `state_clause` target and on an envelope's target,
        /// whose packet carries no such member.
        occurrence_key: Option<OccurrenceKey>,
    },
    /// The operation whose frame is replayed (FR-116).
    FrameOperation(FrameOperation),
}

impl ReplayTarget {
    /// A `function` target, with its `occurrence_key` when it comes from a
    /// request.
    pub fn function(name: QualifiedName, occurrence_key: Option<OccurrenceKey>) -> Self {
        Self::Declaration {
            kind: NamedKind::Function,
            name,
            owner: None,
            occurrence_key,
        }
    }

    /// A `function` target naming `name` as declared by the library `owner`,
    /// a direct import of the unit.
    pub fn imported_function(
        owner: LibraryName,
        name: QualifiedName,
        occurrence_key: Option<OccurrenceKey>,
    ) -> Self {
        Self::Declaration {
            kind: NamedKind::Function,
            name,
            owner: Some(owner),
            occurrence_key,
        }
    }

    /// A `state_clause` target.
    pub fn state_clause(name: QualifiedName) -> Self {
        Self::Declaration {
            kind: NamedKind::StateClause,
            name,
            owner: None,
            occurrence_key: None,
        }
    }

    /// The FR-323 member this external target is carried in.
    ///
    /// Model-subject targets are internal and have no FR-323 member; calling
    /// this accessor for one indicates an invalid external-wire path.
    ///
    /// # Errors
    ///
    /// Returns [`ReplayTargetConversionRefusal::ModelSubject`] when called on
    /// `ReplayTarget::ModelSubject`.
    #[implements("FR-071-AC-34")]
    pub fn member(&self) -> Result<TargetMember, ReplayTargetConversionRefusal> {
        match self {
            Self::ModelSubject(_) => Err(ReplayTargetConversionRefusal::ModelSubject),
            Self::Declaration {
                kind: NamedKind::Function,
                ..
            } => Ok(TargetMember::Function),
            Self::Declaration {
                kind: NamedKind::StateClause,
                ..
            } => Ok(TargetMember::StateClause),
            Self::FrameOperation(_) => Ok(TargetMember::FrameOperation),
        }
    }

    /// The target member's pointer, or the replay root when this is an
    /// internal model-subject selector.
    pub(crate) fn member_pointer(&self) -> &'static str {
        self.member()
            .map(TargetMember::pointer)
            .unwrap_or("/replay")
    }

    /// The function name, when this is a `function` target.
    pub fn as_function(&self) -> Option<&QualifiedName> {
        match self {
            Self::Declaration {
                kind: NamedKind::Function,
                name,
                ..
            } => Some(name),
            Self::Declaration {
                kind: NamedKind::StateClause,
                ..
            }
            | Self::FrameOperation(_)
            | Self::ModelSubject(_) => None,
        }
    }

    /// The declaring library, when this is a `function` target naming a
    /// function of an import rather than of the unit.
    pub fn function_owner(&self) -> Option<&LibraryName> {
        match self {
            Self::Declaration {
                kind: NamedKind::Function,
                owner,
                ..
            } => owner.as_ref(),
            Self::Declaration {
                kind: NamedKind::StateClause,
                ..
            }
            | Self::FrameOperation(_)
            | Self::ModelSubject(_) => None,
        }
    }

    /// The clause name, when this is a `state_clause` target.
    pub fn as_state_clause(&self) -> Option<&QualifiedName> {
        match self {
            Self::Declaration {
                kind: NamedKind::StateClause,
                name,
                ..
            } => Some(name),
            Self::Declaration {
                kind: NamedKind::Function,
                ..
            }
            | Self::FrameOperation(_)
            | Self::ModelSubject(_) => None,
        }
    }

    /// The `function` request's `occurrence_key`, when it carries one.
    pub fn occurrence_key(&self) -> Option<&OccurrenceKey> {
        match self {
            Self::Declaration { occurrence_key, .. } => occurrence_key.as_ref(),
            Self::FrameOperation(_) => None,
            Self::ModelSubject(_) => None,
        }
    }

    /// The frame operation, when this is a `frame_operation` target.
    pub fn as_frame_operation(&self) -> Option<&FrameOperation> {
        match self {
            Self::FrameOperation(operation) => Some(operation),
            Self::Declaration { .. } | Self::ModelSubject(_) => None,
        }
    }
}

impl fmt::Display for ReplayTarget {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Declaration {
                kind: NamedKind::Function,
                name,
                owner: Some(owner),
                ..
            } => write!(f, "function `{}` of `{owner}`", name.render_dotted()),
            Self::Declaration {
                kind: NamedKind::Function,
                name,
                ..
            } => write!(f, "function `{}`", name.render_dotted()),
            Self::Declaration {
                kind: NamedKind::StateClause,
                name,
                ..
            } => write!(f, "state_clause `{}`", name.render_dotted()),
            Self::FrameOperation(operation) => write!(f, "frame_operation `{operation}`"),
            Self::ModelSubject(target) => write!(f, "model subject `{}`", target.model_root()),
        }
    }
}

/// The wire shape of the replay target: the three FR-323 members, each
/// present or absent. Exactly one must be present for
/// [`ReplayTargetMembers::select`] to build a [`ReplayTarget`].
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct ReplayTargetMembers {
    /// The `function` member.
    pub function: Option<QualifiedName>,
    /// The `function_owner` member: the library that declares `function`,
    /// present only beside `function`.
    pub function_owner: Option<LibraryName>,
    /// The `frame_operation` member.
    pub frame_operation: Option<FrameOperation>,
    /// The `state_clause` member.
    pub state_clause: Option<QualifiedName>,
}

/// [`ReplayTargetMembers::select`]'s refusal.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TargetSelectionRefusal {
    /// No target member is present.
    Missing,
    /// More than one target member is present: the members it carries, in
    /// FR-323's order.
    Conflicting {
        /// The members present.
        members: Vec<TargetMember>,
    },
    /// `function_owner` is present without `function`.
    OwnerWithoutFunction,
}

impl ReplayTargetMembers {
    /// A `function` target.
    pub fn function(name: QualifiedName) -> Self {
        Self {
            function: Some(name),
            ..Self::default()
        }
    }

    /// A `function` target naming a function the library `owner` declares.
    pub fn imported_function(owner: LibraryName, name: QualifiedName) -> Self {
        Self {
            function: Some(name),
            function_owner: Some(owner),
            ..Self::default()
        }
    }

    /// A `frame_operation` target.
    pub fn frame_operation(operation: FrameOperation) -> Self {
        Self {
            frame_operation: Some(operation),
            ..Self::default()
        }
    }

    /// A `state_clause` target.
    pub fn state_clause(name: QualifiedName) -> Self {
        Self {
            state_clause: Some(name),
            ..Self::default()
        }
    }

    /// The members present, in FR-323's order.
    fn present(&self) -> Vec<TargetMember> {
        [
            (self.function.is_some(), TargetMember::Function),
            (self.frame_operation.is_some(), TargetMember::FrameOperation),
            (self.state_clause.is_some(), TargetMember::StateClause),
        ]
        .into_iter()
        .filter_map(|(present, member)| present.then_some(member))
        .collect()
    }

    /// The one target these members carry. Refuses none and several; no
    /// target is defaulted or inferred.
    pub fn select(self) -> Result<ReplayTarget, TargetSelectionRefusal> {
        let members = self.present();
        if self.function_owner.is_some() && self.function.is_none() {
            return Err(TargetSelectionRefusal::OwnerWithoutFunction);
        }
        match (self.function, self.frame_operation, self.state_clause) {
            (Some(name), None, None) => Ok(match self.function_owner {
                Some(owner) => ReplayTarget::imported_function(owner, name, None),
                None => ReplayTarget::function(name, None),
            }),

            (None, Some(operation), None) => Ok(ReplayTarget::FrameOperation(operation)),
            (None, None, Some(name)) => Ok(ReplayTarget::state_clause(name)),
            (None, None, None) => Err(TargetSelectionRefusal::Missing),
            _ => Err(TargetSelectionRefusal::Conflicting { members }),
        }
    }

    /// The members' measured encoded size.
    pub(crate) fn measured_bytes(&self) -> usize {
        self.function
            .iter()
            .chain(self.state_clause.iter())
            .map(|name| name.render_dotted().len())
            .sum::<usize>()
            + self
                .function_owner
                .as_ref()
                .map_or(0, |owner| owner.as_str().len())
            + self
                .frame_operation
                .as_ref()
                .map_or(0, |operation| operation.to_string().len())
    }
}

/// Why an internal replay selector cannot be represented in FR-323.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ReplayTargetConversionRefusal {
    /// A typed model subject is internal and has no FR-323 target member.
    ModelSubject,
}

impl TryFrom<ReplayTarget> for ReplayTargetMembers {
    type Error = ReplayTargetConversionRefusal;

    #[implements("FR-071-AC-34")]
    fn try_from(target: ReplayTarget) -> Result<Self, Self::Error> {
        match target {
            ReplayTarget::Declaration {
                kind: NamedKind::Function,
                name,
                owner: Some(owner),
                ..
            } => Ok(Self::imported_function(owner, name)),
            ReplayTarget::Declaration {
                kind: NamedKind::Function,
                name,
                owner: None,
                ..
            } => Ok(Self::function(name)),
            ReplayTarget::Declaration {
                kind: NamedKind::StateClause,
                name,
                ..
            } => Ok(Self::state_clause(name)),
            ReplayTarget::FrameOperation(operation) => Ok(Self::frame_operation(operation)),
            ReplayTarget::ModelSubject(_) => Err(ReplayTargetConversionRefusal::ModelSubject),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{
        ModelSubjectTarget, NodeKey, ReplayTarget, ReplayTargetMembers, RequestTargetWire,
    };
    use ix_trace_rs::trace;

    #[trace("FR-071-AC-34")]
    #[test]
    fn model_subject_cannot_be_converted_to_external_target_members() {
        let root = NodeKey::new(
            "test/model",
            vec![filament_exact::PathSegment::Text("model_root".into())],
            0,
        )
        .expect("model root");
        let target = ReplayTarget::ModelSubject(ModelSubjectTarget { model_root: root });
        assert_eq!(
            ReplayTargetMembers::try_from(target.clone()),
            Err(super::ReplayTargetConversionRefusal::ModelSubject)
        );
        assert_eq!(
            RequestTargetWire::try_from(target),
            Err(super::ReplayTargetConversionRefusal::ModelSubject)
        );
    }

    #[trace("FR-071-AC-34")]
    #[test]
    fn model_subject_member_returns_the_typed_conversion_refusal() {
        let root = NodeKey::new(
            "test/model",
            vec![filament_exact::PathSegment::Text("model_root".into())],
            0,
        )
        .expect("model root");
        let target = ReplayTarget::ModelSubject(ModelSubjectTarget { model_root: root });
        assert_eq!(
            target.member(),
            Err(super::ReplayTargetConversionRefusal::ModelSubject)
        );
    }
}

/// The replay target in a request's wire form: the three target members,
/// the function-only `occurrence_key` and whether the request carries an
/// `arguments` member (FSpec FR-323 decode rule 1: a `function` request
/// requires the occurrence key; a frame or state-clause request refuses it
/// and `arguments`). A function request ignores `arguments`: decode keeps
/// no such member, so [`crate::ReplayRequest::to_wire`] writes `false`.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct RequestTargetWire {
    /// The target members.
    pub members: ReplayTargetMembers,
    /// The request carries an `arguments` member.
    pub arguments: bool,
    /// The request's `occurrence_key` member, if it carries one.
    pub occurrence_key: Option<OccurrenceKey>,
    /// The object selected for the `over` parameter of an observed temporal
    /// clause replay (`FR-331`).
    pub over: Option<ReplayOverBinding>,
}

/// The population and key supplied to replay a temporal clause over an
/// observed trace.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ReplayOverBinding {
    /// The population declaration identity.
    pub population: fsl_semantics::model::key::PopulationKey,
    /// The object key in that population.
    pub key: String,
}

impl RequestTargetWire {
    /// A function request for the claim at `occurrence_key`.
    pub fn function(name: QualifiedName, occurrence_key: OccurrenceKey) -> Self {
        Self {
            occurrence_key: Some(occurrence_key),
            ..ReplayTargetMembers::function(name).into()
        }
    }

    /// A function request for the claim at `occurrence_key` of `name`, a
    /// function the library `owner` declares.
    pub fn imported_function(
        owner: LibraryName,
        name: QualifiedName,
        occurrence_key: OccurrenceKey,
    ) -> Self {
        Self {
            occurrence_key: Some(occurrence_key),
            ..ReplayTargetMembers::imported_function(owner, name).into()
        }
    }

    /// A frame request.
    pub fn frame_operation(operation: FrameOperation) -> Self {
        ReplayTargetMembers::frame_operation(operation).into()
    }

    /// A state-clause request.
    pub fn state_clause(name: QualifiedName) -> Self {
        ReplayTargetMembers::state_clause(name).into()
    }

    /// A temporal state-clause request with its observed `over` object.
    pub fn state_clause_over(name: QualifiedName, over: ReplayOverBinding) -> Self {
        Self {
            over: Some(over),
            ..ReplayTargetMembers::state_clause(name).into()
        }
    }
}

impl From<ReplayTargetMembers> for RequestTargetWire {
    fn from(members: ReplayTargetMembers) -> Self {
        Self {
            members,
            arguments: false,
            occurrence_key: None,
            over: None,
        }
    }
}

impl TryFrom<ReplayTarget> for RequestTargetWire {
    type Error = ReplayTargetConversionRefusal;

    #[implements("FR-071-AC-34")]
    fn try_from(target: ReplayTarget) -> Result<Self, Self::Error> {
        let occurrence_key = target.occurrence_key().cloned();
        let members = ReplayTargetMembers::try_from(target)?;
        Ok(Self {
            occurrence_key,
            over: None,
            ..members.into()
        })
    }
}

/// A function request's `occurrence_key` for tests: a `declaration`
/// occurrence at ordinal 0.
#[cfg(test)]
pub(crate) fn test_key() -> OccurrenceKey {
    OccurrenceKey::new(
        crate::test_support::fixture_node(7),
        filament_exact::Origin::new(filament_exact::Role::new("declaration"), 0),
    )
}
