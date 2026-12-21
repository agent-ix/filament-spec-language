// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSL FR-530, FSpec FR-491: the S3 check of an authored component
//! composition declaration, a `Relation` family declaration beside the
//! implementation guarantee (ADR-012 §3, ADR-017 AR-1).
//!
//! [`SourceCheckedGraph::check_declared_compositions`] applies FSpec FR-491 "Static
//! checks" 2 to 5 in order and produces one [`CheckedComposition`] per
//! declaration, or the first refusal of each declaration that is refused. The
//! composition's constructor is private to this module, so the checker and the
//! node reader are its only writers.
//!
//! A component is the subject `M` of an imported checked package: its clauses
//! are read from the import's checked graph ([`AdmittedImport::graph`]), the
//! same graph a refinement's abstract side is read from. The dependency graph
//! and its cycles are derived here, and a cycle is not a declaration refusal:
//! [`CheckedComposition::cycles`] lists it, and the item that selects the
//! declaration settles `unsupported` (FSpec FR-489 "Cycles"). No slot is
//! derived for a cycle.
//!
//! [`AdmittedImport::graph`]: super::AdmittedImport

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use filament_contract_model::{NativeJoinBudget, NativeJoinLocus, NativeJoinLocusSource};
use filament_exact::{Bounds, Identifier, NodeKey, Stop, StorageBudget, StorageLease};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::fairness::{
    FairnessConstraint, FairnessGranularity, FairnessKind, PropertyForm,
};
use filament_semantic_value::location::{
    ExpressionLocation as Location, ExpressionOwner as Origin,
};
use filament_semantic_value::selection::DefinitionRef;
use fsl_forms::{
    ComponentClauseForm, CompositionDeclarationForm, CompositionMemberForm, CompositionRuleForm,
    GuaranteeSuppliesForm, NameForm,
};
use fsl_foundation::{Code, Span};
use ix_trace_rs::implements;

use super::abstraction::name_parts;
use super::exact_ops::Exact;
use super::guarantee::{
    granularity_spelling, kind_spelling, ClauseConstraint, EnvironmentMember, ExtentClass,
    ItemKind, ReadEnvironment, SlotBacking, SlotKey, SlotRole, SubjectOperation, Supplies,
};
use super::lowering::SemanticNode;
use super::node_key::{
    ClauseEntry, ComponentEntry, CompositionRule, CompositionTerm, EnvironmentEntry, NodeRef,
    PremiseEntry, SourceOwner, SuppliesEntry, SupplyEntry,
};
use super::SourceCheckedGraph;
use filament_checked::model::capability::Capability;
use filament_checked::model::capability::DeclarationFamily;

/// The profile that authorizes native assume-guarantee fixed-point settlement.
pub const GUARANTEE_POWERSET_COMPOSITION_PROFILE: &str =
    "filament.composition.guarantee-powerset/v1";

/// What a refused name was written for.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum CompositionName {
    /// The `from I` import alias, or a package a node names.
    Import,
    /// The `using M` model alias, or a subject a node names.
    Model,
    /// The `using P` header profile alias.
    Profile,
    /// The component `C` of a `C::G`.
    Component,
    /// The clause `G` of a `C::G`.
    Clause,
    /// The operation a `supplies` or scheduling `environment` member names.
    Operation,
    /// The predicate an `assumes` member names.
    Assumption,
}

/// Why a member is malformed (FSpec FR-491 "Static checks" 3 and 4).
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum MalformedMember {
    /// Check 3: the `C::G` of a `rely` or `depends` is not a declared
    /// `guarantee`.
    UndeclaredGuarantee,
    /// Check 3: the `C` of a `rely` or `depends` equals its `D`.
    SelfComponent,
    /// Check 4: a `rely` whose `H` FR-363 classifies as `liveness`.
    RelyOnLiveness,
    /// Check 4: a `depends` whose `G` or `H` FR-363 does not classify as
    /// `liveness`.
    DependsNotLiveness,
    /// An `assumes` name that resolves to a declaration other than a
    /// `predicate`.
    AssumptionNotPredicate,
    /// Check 2: a composition with no `guarantee` member claims nothing.
    NoGuarantee,
}

/// Why S3 refused an authored `compose` declaration (FSpec FR-491 "Static
/// checks" 2 to 5). Every variant names its member by span.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum CompositionRefusal {
    /// Check 2 or 5: a name that resolves to nothing the member needs.
    MissingName {
        /// What the name was written for.
        what: CompositionName,
        /// The name as written.
        name: String,
        /// The span of the name.
        span: Span,
    },
    /// Check 2: two `component` members of one name.
    ConflictingComponent {
        /// The shared name.
        name: String,
        /// The span of the first member.
        first: Span,
        /// The span of the second member.
        second: Span,
    },
    /// Check 2: two `component` members over one subject identity.
    ConflictingSubject {
        /// The shared subject identity.
        subject: String,
        /// The first component's name.
        first_component: String,
        /// The second component's name.
        second_component: String,
        /// The span of the first member.
        first: Span,
        /// The span of the second member.
        second: Span,
    },
    /// Two members that state one premise, guarantee, supply or environment
    /// name.
    ConflictingMember {
        /// The member as written.
        member: String,
        /// The span of the first member.
        first: Span,
        /// The span of the second member.
        second: Span,
    },
    /// Check 3 or 4: a member the declaration cannot hold.
    Malformed {
        /// Why.
        reason: MalformedMember,
        /// The member as written.
        member: String,
        /// The span of the member.
        span: Span,
    },
    /// A check invariant is broken.
    Internal(InternalFault),
}

impl CompositionRefusal {
    /// The catalog code.
    pub fn code(&self) -> Code {
        match self {
            Self::MissingName { .. } => Code::MissingDeclaration,
            Self::ConflictingComponent { .. }
            | Self::ConflictingSubject { .. }
            | Self::ConflictingMember { .. }
            | Self::Malformed { .. } => Code::InvalidModelBinding,
            Self::Internal(_) => Code::RuntimeInvariant,
        }
    }

    /// The catalog cause.
    pub fn cause(&self) -> &'static str {
        match self {
            Self::MissingName { .. } => "missing-name",
            Self::ConflictingComponent { .. }
            | Self::ConflictingSubject { .. }
            | Self::ConflictingMember { .. } => "conflicting-binding",
            Self::Malformed { .. } => "malformed-declaration",
            Self::Internal(_) => "established-invariant-broken",
        }
    }

    /// The span of the member the refusal names, when it has one.
    pub fn span(&self) -> Option<Span> {
        match self {
            Self::MissingName { span, .. } | Self::Malformed { span, .. } => Some(*span),
            Self::ConflictingComponent { second, .. }
            | Self::ConflictingSubject { second, .. }
            | Self::ConflictingMember { second, .. } => Some(*second),
            Self::Internal(_) => None,
        }
    }
}

/// A component's subject identity: the identity of the imported package and
/// of the model `M` selects within it (FSpec FR-491 "Declaration form").
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct ComponentSubject {
    /// The imported package's identity.
    pub package: String,
    /// The identity of the domain package the model alias selects.
    pub model: String,
}

impl fmt::Display for ComponentSubject {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} using {}", self.package, self.model)
    }
}

/// One checked `component C from I using M;` member.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckedComponent {
    /// The component name `C`.
    pub name: String,
    /// The component's subject identity.
    pub subject: ComponentSubject,
    /// The subject's node in the imported package: the first object type the
    /// model exports.
    pub subject_node: NodeKey,
    /// The span of the member.
    pub source: Span,
}

/// A component's temporal clause, `C::G`.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct ClauseRef {
    /// The component name `C`.
    pub component: String,
    /// The clause name `G`.
    pub name: String,
    /// The clause's `temporal`/`temporal_clause` node, in the component's
    /// package.
    pub node: NodeKey,
}

impl fmt::Display for ClauseRef {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}::{}", self.component, self.name)
    }
}

/// The checked facts of a clause a composition names (FSpec FR-363, FR-362).
#[derive(Clone, Debug, PartialEq)]
pub struct CompositionClauseFacts {
    /// The clause.
    pub reference: ClauseRef,
    /// FR-363's property form of the clause.
    pub form: PropertyForm,
    /// The clause's resolved fairness set, in the clause's order.
    pub fairness: Vec<ClauseConstraint>,
}

impl CompositionClauseFacts {
    /// Whether FR-363 classifies the clause as `liveness`.
    pub fn is_liveness(&self) -> bool {
        self.form == PropertyForm::Liveness
    }
}

/// One `guarantee C::G;` member.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CompositionGuarantee {
    /// The guarantee.
    pub reference: ClauseRef,
    /// The span of the member.
    pub source: Span,
}

/// One `rely C::G on D::H;` or `depends C::G on D::H;` member.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CompositionPremise {
    /// The guarantee that carries the premise.
    pub guarantee: ClauseRef,
    /// The peer guarantee the premise is on.
    pub on: ClauseRef,
    /// The span of the member.
    pub source: Span,
}

/// One `supplies fair ...;` member.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CompositionSupply {
    /// The kind, `weak` when unwritten.
    pub kind: FairnessKind,
    /// The granularity, `whole` when unwritten.
    pub granularity: FairnessGranularity,
    /// The operation's declaring object type node, in a component's package.
    pub context: NodeKey,
    /// The operation.
    pub operation: Identifier,
    /// The span of the member.
    pub source: Span,
}

/// The spans of the members a declaration is made of.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CompositionSpans {
    /// The whole declaration.
    pub declaration: Span,
    /// The rule spelling.
    pub rule: Span,
}

/// A cycle of the dependency graph: its guarantees in edge order.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CompositionCycle {
    /// The cycle's guarantees, each the tail of one of the cycle's edges, in
    /// the order the `rely` and `depends` members that make the edges are
    /// written.
    pub guarantees: Vec<ClauseRef>,
    /// The span of the first member that makes one of the cycle's edges.
    pub source: Span,
}

/// The packages whose graphs the node ids of a composition's component slots
/// index (FSpec FR-322 "Scope"): the package of each `components` entry by
/// name, and the package of the component of each guarantee clause.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct ComponentPackages {
    by_name: BTreeMap<String, String>,
    by_clause: BTreeMap<NodeKey, String>,
}

impl ComponentPackages {
    /// The packages of the components named `by_name`, and of the component of
    /// each guarantee clause node in `by_clause`.
    pub fn new(by_name: BTreeMap<String, String>, by_clause: BTreeMap<NodeKey, String>) -> Self {
        Self { by_name, by_clause }
    }

    /// The package of the `components` entry named `name`.
    pub fn of_component(&self, name: &str) -> Option<&str> {
        self.by_name.get(name).map(String::as_str)
    }

    /// The package of the component of the guarantee clause at `node`: the
    /// `components` entry whose `name` is the `component` of that guarantee.
    pub fn of_clause(&self, node: &NodeKey) -> Option<&str> {
        self.by_clause.get(node).map(String::as_str)
    }

    /// Whether `package` is the package of some `components` entry.
    pub fn holds_package(&self, package: &str) -> bool {
        self.by_name.values().any(|entry| entry == package)
    }
}

/// A checked component composition declaration (FSpec FR-489, FR-491).
#[derive(Clone, Debug, PartialEq)]
pub struct CheckedComposition {
    name: String,
    owner: SourceOwner,
    key: NodeKey,
    package: String,
    rule: CompositionRule,
    composition_profile: Option<DefinitionRef>,
    spans: CompositionSpans,
    components: Vec<CheckedComponent>,
    guarantees: Vec<CompositionGuarantee>,
    relies: Vec<CompositionPremise>,
    liveness_dependencies: Vec<CompositionPremise>,
    supplies: Vec<CompositionSupply>,
    environment: Vec<EnvironmentMember>,
    clauses: Vec<CompositionClauseFacts>,
    cycles: Vec<CompositionCycle>,
}

/// The slot key of a `component-guarantee` slot (FSpec FR-491 "Derived item
/// and slots"): the item of `G` over `C`'s subject, with the component
/// guarantee slot indices that the FR-491 assumptions bind to.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ComponentGuaranteeKey {
    /// The item's FR-492 slot key without the assumption set.
    pub key: SlotKey,
    /// The peer clauses behind `assumptions`, by full identity (component and
    /// clause), sorted: two components built from one package name one clause
    /// node yet are distinct peers (FSpec FR-491 "Assumption binding").
    pub peers: Vec<ClauseRef>,
}

/// The slot key of an item-backed composition slot.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CompositionSlotKey {
    /// A `component-guarantee` slot.
    ComponentGuarantee(ComponentGuaranteeKey),
}

/// One derived premise slot (FSpec FR-491 "Derived item and slots").
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CompositionSlot {
    /// The slot's position in the derived order.
    pub index: usize,
    /// The role.
    pub role: SlotRole,
    /// What backs the slot.
    pub backing: SlotBacking,
    /// The slot key of an item-backed slot.
    pub key: Option<CompositionSlotKey>,
    /// The guarantee the slot concerns, for every role but `environment`.
    pub guarantee: Option<ClauseRef>,
    /// The peer guarantee, for a `rely` and a `liveness-dependency` slot.
    pub on: Option<ClauseRef>,
    /// The constraint, for a `fairness` slot.
    pub constraint: Option<FairnessConstraint>,
    /// The environment member's name, for an `environment` slot.
    pub environment: Option<Identifier>,
    /// The span of the member that produced the slot.
    pub source: Span,
}

/// Where the composition item is settled (FSpec FR-491 "Derived item and
/// slots").
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ItemPlacement {
    /// `assume-guarantee`: one planner-local item.
    PlannerLocal,
    /// The other three rules: one FR-331 `composition` request item.
    Request,
}

/// The item a checked declaration derives.
#[derive(Clone, Debug, PartialEq)]
pub struct CompositionItem {
    /// Who settles the item.
    pub placement: ItemPlacement,
    /// The selected rule.
    pub rule: CompositionRule,
    /// The declaration's node: the item's anchor.
    pub node: NodeKey,
    /// The checked package's identity text.
    pub package: String,
    /// Every component subject identity, by component name.
    pub subjects: Vec<ComponentSubject>,
    /// The item's `premises` member: its slots in derived order. A `Request`
    /// item holds the `component-guarantee`, `rely`, `liveness-dependency`,
    /// `fairness` and `environment` slots.
    pub premises: Vec<CompositionSlot>,
    /// The item's `assumptions` member (FSpec FR-331, FR-491 "Assumption
    /// binding"): one array per `component-guarantee` entry of `premises`, in
    /// `premises` order, each strictly ascending and holding the `premises`
    /// indices of the peer `component-guarantee` entries the guarantee's
    /// `rely` and `depends` members name. Every array is empty under a rule
    /// other than `assume-guarantee`.
    pub assumptions: Vec<Vec<usize>>,
}

impl CheckedComposition {
    /// The declared name `S`.
    pub fn name(&self) -> &str {
        &self.name
    }

    /// The node `S` is emitted as (`correspondence`/`component_composition`).
    pub fn node(&self) -> &NodeKey {
        &self.key
    }

    /// The identity text of the checked package that carries `S`.
    pub fn package(&self) -> &str {
        &self.package
    }

    /// The selected rule.
    pub fn rule(&self) -> CompositionRule {
        self.rule
    }

    /// The exact profile selected by the declaration's `using` alias.
    #[implements("FR-530-AC-11")]
    pub fn composition_profile(&self) -> Option<&DefinitionRef> {
        self.composition_profile.as_ref()
    }

    /// Whether this declaration selects the profile for one or more cycles.
    #[implements("FR-530-AC-11", "FR-530-AC-13")]
    pub fn has_selected_fixed_point_profile(&self) -> bool {
        self.rule == CompositionRule::AssumeGuarantee
            && !self.cycles.is_empty()
            && self.composition_profile.as_ref().is_some_and(|profile| {
                profile.authority() == "agent-ix"
                    && profile.identity() == GUARANTEE_POWERSET_COMPOSITION_PROFILE
            })
    }

    /// The spans of the declaration's members.
    pub fn spans(&self) -> CompositionSpans {
        self.spans
    }

    /// The `component` members in source order.
    pub fn components(&self) -> &[CheckedComponent] {
        &self.components
    }

    /// The `guarantee` members in source order.
    pub fn guarantees(&self) -> &[CompositionGuarantee] {
        &self.guarantees
    }

    /// The `rely` members in source order: the `relies` list.
    pub fn relies(&self) -> &[CompositionPremise] {
        &self.relies
    }

    /// The `depends` members in source order: the `liveness_dependencies`
    /// list.
    pub fn liveness_dependencies(&self) -> &[CompositionPremise] {
        &self.liveness_dependencies
    }

    /// The `supplies` members in source order.
    pub fn supplies(&self) -> &[CompositionSupply] {
        &self.supplies
    }

    /// The `environment` members in source order: the `environment` list.
    pub fn environment(&self) -> &[EnvironmentMember] {
        &self.environment
    }

    /// Every clause a member names, with its FR-363 form and fairness set.
    pub fn clauses(&self) -> &[CompositionClauseFacts] {
        &self.clauses
    }

    /// The dependency graph's cycles (strongly connected components of more
    /// than one node, and self edges).
    pub fn cycles(&self) -> &[CompositionCycle] {
        &self.cycles
    }

    /// The package of each `components` entry, and of the component of each
    /// guarantee clause the declaration names (FSpec FR-322 "Scope").
    pub fn component_packages(&self) -> ComponentPackages {
        let by_name: BTreeMap<String, String> = self
            .components
            .iter()
            .map(|component| (component.name.clone(), component.subject.package.clone()))
            .collect();
        let named = self
            .guarantees
            .iter()
            .map(|guarantee| &guarantee.reference)
            .chain(
                self.relies
                    .iter()
                    .flat_map(|rely| [&rely.guarantee, &rely.on]),
            )
            .chain(
                self.liveness_dependencies
                    .iter()
                    .flat_map(|premise| [&premise.guarantee, &premise.on]),
            );
        let by_clause = named
            .filter_map(|clause| {
                let package = by_name.get(&clause.component)?;
                Some((clause.node.clone(), package.clone()))
            })
            .collect();
        ComponentPackages { by_name, by_clause }
    }

    fn facts(&self, reference: &ClauseRef) -> Option<&CompositionClauseFacts> {
        self.clauses
            .iter()
            .find(|facts| facts.reference == *reference)
    }

    fn component(&self, name: &str) -> Option<&CheckedComponent> {
        self.components
            .iter()
            .find(|component| component.name == name)
    }

    /// The slot key of the `component-guarantee` slot of `reference`, with the
    /// peer guarantees its `rely` and `depends` members give it.
    fn guarantee_key(&self, reference: &ClauseRef) -> Option<ComponentGuaranteeKey> {
        let facts = self.facts(reference)?;
        let component = self.component(&reference.component)?;
        let mut fairness: Vec<FairnessConstraint> = facts
            .fairness
            .iter()
            .map(|entry| entry.constraint.clone())
            .collect();
        fairness.sort();
        let assumes = self.rule == CompositionRule::AssumeGuarantee;
        let peers: BTreeSet<ClauseRef> = self
            .relies
            .iter()
            .chain(&self.liveness_dependencies)
            .filter(|premise| assumes && premise.guarantee == *reference)
            .filter(|premise| self.guarantees.iter().any(|g| g.reference == premise.on))
            .map(|premise| premise.on.clone())
            .collect();
        Some(ComponentGuaranteeKey {
            key: SlotKey {
                node: reference.node.clone(),
                package: reference.node.package().to_owned(),
                ordinal: 0,
                subject: component.subject.to_string(),
                claim: reference.node.clone(),
                family: DeclarationFamily::TemporalTrace,
                kind: Capability::TemporalSatisfaction,
                item_kind: Some(ItemKind::Formula),
                fairness,
                stutter_closure: facts.is_liveness(),
                correspondence: None,
                extent: ExtentClass::Unbounded,
            },
            peers: peers.into_iter().collect(),
        })
    }

    /// The premise slots FSpec FR-491 "Derived item and slots" derives, in
    /// its order: one `component-guarantee` slot per declared guarantee, one
    /// `rely` slot per `rely`, one `liveness-dependency` slot per `depends`,
    /// one `fairness` slot per derived fairness premise (each constraint of
    /// the resolved fairness set of each declared guarantee and of each `H` a
    /// `rely` or `depends` member names), one `environment` slot per
    /// `environment` member.
    pub fn slots(&self) -> Vec<CompositionSlot> {
        let mut slots: Vec<CompositionSlot> = Vec::new();
        let mut push = |slot: CompositionSlot| {
            let index = slots.len();
            slots.push(CompositionSlot { index, ..slot });
        };
        let slot = |role, backing, source| CompositionSlot {
            index: 0,
            role,
            backing,
            key: None,
            guarantee: None,
            on: None,
            constraint: None,
            environment: None,
            source,
        };
        for member in &self.guarantees {
            push(CompositionSlot {
                key: self
                    .guarantee_key(&member.reference)
                    .map(CompositionSlotKey::ComponentGuarantee),
                guarantee: Some(member.reference.clone()),
                ..slot(
                    SlotRole::ComponentGuarantee,
                    SlotBacking::Item,
                    member.source,
                )
            });
        }
        for (role, premises) in [
            (SlotRole::Rely, &self.relies),
            (SlotRole::LivenessDependency, &self.liveness_dependencies),
        ] {
            for premise in premises {
                push(CompositionSlot {
                    guarantee: Some(premise.guarantee.clone()),
                    on: Some(premise.on.clone()),
                    ..slot(role, SlotBacking::PlannerLocal, premise.source)
                });
            }
        }
        // The fairness premises: the declared guarantees first, then each
        // peer a `rely` and then a `depends` member names; a premise a clause
        // already derived is not derived again.
        let mut derived: BTreeSet<(&ClauseRef, &FairnessConstraint)> = BTreeSet::new();
        let owners = self
            .guarantees
            .iter()
            .map(|member| (&member.reference, member.source))
            .chain(
                self.relies
                    .iter()
                    .chain(&self.liveness_dependencies)
                    .map(|premise| (&premise.on, premise.source)),
            );
        for (reference, source) in owners {
            let Some(facts) = self.facts(reference) else {
                continue;
            };
            for entry in &facts.fairness {
                if derived.insert((reference, &entry.constraint)) {
                    push(CompositionSlot {
                        guarantee: Some(reference.clone()),
                        constraint: Some(entry.constraint.clone()),
                        ..slot(SlotRole::Fairness, SlotBacking::PlannerLocal, source)
                    });
                }
            }
        }
        for member in &self.environment {
            push(CompositionSlot {
                environment: Some(member.name.clone()),
                ..slot(
                    SlotRole::Environment,
                    SlotBacking::Environment,
                    member.source,
                )
            });
        }
        slots
    }

    /// The item the declaration derives (FSpec FR-491 "Derived item and
    /// slots"): one planner-local item under `assume-guarantee`, one FR-331
    /// `composition` request item under the other three rules. An item of a
    /// declaration with a dependency cycle is not settled (see
    /// [`Self::cycles`]).
    pub fn item(&self) -> CompositionItem {
        let placement = match self.rule {
            CompositionRule::AssumeGuarantee => ItemPlacement::PlannerLocal,
            CompositionRule::ProtocolRefinement
            | CompositionRule::RefinementTransfer
            | CompositionRule::Interface => ItemPlacement::Request,
        };
        let premises = self.slots();
        let assumptions = self.assumption_indices(&premises);
        let mut subjects: Vec<&CheckedComponent> = self.components.iter().collect();
        subjects.sort_by(|left, right| left.name.cmp(&right.name));
        CompositionItem {
            placement,
            rule: self.rule,
            node: self.key.clone(),
            package: self.package.clone(),
            subjects: subjects
                .into_iter()
                .map(|component| component.subject.clone())
                .collect(),
            premises,
            assumptions,
        }
    }

    /// The `assumptions` member of `slots`, the derived slot list (FSpec
    /// FR-491 "Assumption binding"). A peer guarantee no declared `guarantee`
    /// names contributes no index.
    fn assumption_indices(&self, slots: &[CompositionSlot]) -> Vec<Vec<usize>> {
        let guarantees: Vec<(usize, &ClauseRef)> = slots
            .iter()
            .filter(|slot| slot.role == SlotRole::ComponentGuarantee)
            .filter_map(|slot| Some((slot.index, slot.guarantee.as_ref()?)))
            .collect();
        slots
            .iter()
            .filter_map(|slot| {
                slot.key
                    .as_ref()
                    .map(|CompositionSlotKey::ComponentGuarantee(key)| key)
            })
            .map(|key| {
                let mut indices: Vec<usize> = key
                    .peers
                    .iter()
                    .filter_map(|peer| {
                        guarantees
                            .iter()
                            .find_map(|(index, reference)| (*reference == peer).then_some(*index))
                    })
                    .collect();
                indices.sort_unstable();
                indices.dedup();
                indices
            })
            .collect()
    }

    /// The checked-graph node `S` is emitted as (FSpec FR-491), and the
    /// location of its `declaration` occurrence, its name admitted under
    /// `bounds` and `storage`.
    ///
    /// # Errors
    /// The kernel stop of admitting the name.
    pub fn semantic_node(
        &self,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<(SemanticNode, Location), filament_exact::Stop> {
        let location = Location::root(Origin::TypeDeclaration {
            name: declaration_origin(&self.name),
        });
        Ok((
            SemanticNode::component_composition(
                self.key.clone(),
                &self.name,
                self.owner.clone(),
                self.term(),
                super::exact_ops::Exact::new(bounds, storage),
            )?,
            location,
        ))
    }

    /// The term the composition node's body is (FSpec FR-491 "Checked-package
    /// node"), its arrays in canonical order.
    pub fn term(&self) -> CompositionTerm {
        self.term_and_member_spans().0
    }

    /// Exact authored spans in the canonical body-array concatenation order
    /// used by generated occurrence ordinals (FSpec FR-491).
    pub(super) fn canonical_member_spans(&self) -> Vec<Span> {
        self.term_and_member_spans().1
    }

    #[implements("FR-530-AC-11")]
    fn term_and_member_spans(&self) -> (CompositionTerm, Vec<Span>) {
        let clause = |reference: &ClauseRef| {
            ClauseEntry::new(reference.component.clone(), reference.node.clone())
        };
        let premise = |premise: &CompositionPremise| {
            PremiseEntry::new(clause(&premise.guarantee), clause(&premise.on))
        };
        let mut components: Vec<_> = self
            .components
            .iter()
            .map(|component| {
                (
                    ComponentEntry::new(
                        component.name.clone(),
                        component.subject.package.clone(),
                        component.subject_node.clone(),
                    ),
                    component.source,
                )
            })
            .collect();
        let mut guarantees: Vec<_> = self
            .guarantees
            .iter()
            .map(|member| (clause(&member.reference), member.source))
            .collect();
        let mut relies: Vec<_> = self
            .relies
            .iter()
            .map(|member| (premise(member), member.source))
            .collect();
        let mut liveness_dependencies: Vec<_> = self
            .liveness_dependencies
            .iter()
            .map(|member| (premise(member), member.source))
            .collect();
        let mut supplies: Vec<_> = self
            .supplies
            .iter()
            .map(|supply| {
                (
                    SupplyEntry::new(
                        kind_spelling(supply.kind).to_owned(),
                        granularity_spelling(supply.granularity).to_owned(),
                        supply.context.clone(),
                        supply.operation.as_str().to_owned(),
                    ),
                    supply.source,
                )
            })
            .collect();
        let mut environment: Vec<_> = self
            .environment
            .iter()
            .map(|member| {
                (
                    EnvironmentEntry::new(
                        member.name.as_str().to_owned(),
                        member.supplier.clone(),
                        match &member.supplies {
                            Supplies::Fairness {
                                kind,
                                granularity,
                                context,
                                operation,
                            } => SuppliesEntry::Fairness {
                                kind: kind_spelling(*kind).to_owned(),
                                granularity: granularity_spelling(*granularity).to_owned(),
                                context: NodeRef::Admitted(context.clone()),
                                operation: operation.as_str().to_owned(),
                            },
                            Supplies::Assumption(node) => {
                                SuppliesEntry::Assumption(NodeRef::Admitted(node.clone()))
                            }
                        },
                    ),
                    member.source,
                )
            })
            .collect();
        components.sort_by(|(left, _), (right, _)| left.name().cmp(right.name()));
        guarantees.sort_by(|(left, _), (right, _)| left.sort_key().cmp(&right.sort_key()));
        relies.sort_by(|(left, _), (right, _)| left.sort_key().cmp(&right.sort_key()));
        liveness_dependencies
            .sort_by(|(left, _), (right, _)| left.sort_key().cmp(&right.sort_key()));
        supplies.sort_by(|(left, _), (right, _)| left.sort_key().cmp(&right.sort_key()));
        environment.sort_by(|(left, _), (right, _)| left.name().cmp(right.name()));
        let mut spans = Vec::new();
        fn entries<T>(pairs: Vec<(T, Span)>, spans: &mut Vec<Span>) -> Vec<T> {
            pairs
                .into_iter()
                .map(|(entry, span)| {
                    spans.push(span);
                    entry
                })
                .collect()
        }
        let term = CompositionTerm::from_wire(
            self.rule,
            self.composition_profile.clone(),
            super::node_key::CompositionEntries {
                components: entries(components, &mut spans),
                guarantees: entries(guarantees, &mut spans),
                relies: entries(relies, &mut spans),
                liveness_dependencies: entries(liveness_dependencies, &mut spans),
                supplies: entries(supplies, &mut spans),
                environment: entries(environment, &mut spans),
            },
        );
        (term, spans)
    }
}

/// The `Origin::TypeDeclaration` name a `compose` declaration is located
/// under (FSpec FR-451's pattern, as the guarantee's).
pub(crate) fn declaration_origin(name: &str) -> String {
    format!("compose {name}")
}

/// What an imported package says about one component `M`.
struct ComponentFacts {
    subject: ComponentSubject,
    subject_node: NodeKey,
    operations: BTreeSet<SubjectOperation>,
}

/// A component with the graph it is read from.
struct Component<'g> {
    name: String,
    graph: &'g SourceCheckedGraph,
    alias: String,
    facts: ComponentFacts,
    source: Span,
}

/// The facts of the model `alias` of the package `graph` (identity
/// `library`): its subject identity, its subject node and every operation of
/// the object types it exports, read under `exact`.
fn component_facts(
    graph: &SourceCheckedGraph,
    library: &str,
    alias: &str,
    exact: Exact<'_>,
) -> Result<Option<ComponentFacts>, Stop> {
    let Some(names) = graph.model_names.read(alias, None) else {
        return Ok(None);
    };
    let mut subject_node: Option<NodeKey> = None;
    let mut operations = BTreeSet::new();
    for key in names.exports() {
        let (Some(node), Some(id)) = (
            graph.checked.object_nodes().get(key),
            graph.checked.object_types().get(key),
        ) else {
            continue;
        };
        subject_node.get_or_insert_with(|| node.clone());
        for (declaring, operation) in graph.scope.operations().effective(
            graph.scope.types(),
            id.clone(),
            exact.bounds(),
            exact.storage(),
        )? {
            let Some((_, context)) = graph.context_of(&declaring) else {
                return Ok(None);
            };
            let Some(operation) = exact.identifier(operation.name())? else {
                return Ok(None);
            };
            operations.insert(SubjectOperation { context, operation });
        }
    }
    let Some(subject_node) = subject_node else {
        return Ok(None);
    };
    Ok(Some(ComponentFacts {
        subject: ComponentSubject {
            package: library.to_owned(),
            model: names.package().to_owned(),
        },
        subject_node,
        operations,
    }))
}

/// Why a composition check produced no composition: the declaration's
/// refusal, or the kernel's stop.
enum Failed {
    Refused(CompositionRefusal),
    Stopped(Stop),
}

impl From<CompositionRefusal> for Failed {
    fn from(refusal: CompositionRefusal) -> Self {
        Self::Refused(refusal)
    }
}

impl From<Stop> for Failed {
    fn from(stop: Stop) -> Self {
        Self::Stopped(stop)
    }
}

/// A fairness kind a node spells.
#[ix_trace_rs::string_edge]
fn kind_of(spelling: &str) -> Option<FairnessKind> {
    match spelling {
        "weak" => Some(FairnessKind::Weak),
        "strong" => Some(FairnessKind::Strong),
        _ => None,
    }
}

/// A fairness granularity a node spells.
#[ix_trace_rs::string_edge]
fn granularity_of(spelling: &str) -> Option<FairnessGranularity> {
    match spelling {
        "whole" => Some(FairnessGranularity::Whole),
        "each" => Some(FairnessGranularity::Each),
        _ => None,
    }
}

fn rule_of(form: CompositionRuleForm) -> CompositionRule {
    match form {
        CompositionRuleForm::AssumeGuarantee => CompositionRule::AssumeGuarantee,
        CompositionRuleForm::ProtocolRefinement => CompositionRule::ProtocolRefinement,
        CompositionRuleForm::RefinementTransfer => CompositionRule::RefinementTransfer,
        CompositionRuleForm::Interface => CompositionRule::Interface,
    }
}

/// The members check 3 and 4 read, in the same shape on the source path and
/// on the reader's.
struct Members {
    guarantees: Vec<CompositionGuarantee>,
    relies: Vec<CompositionPremise>,
    liveness_dependencies: Vec<CompositionPremise>,
    clauses: Vec<CompositionClauseFacts>,
}

impl Members {
    /// FSpec FR-491 "Static checks" 2: a composition with no `guarantee`
    /// member is malformed at the declaration, under every rule.
    #[implements("FR-530-AC-19", "FSpec-FR-491-AC-12")]
    fn require_guarantee(&self, declaration: Span) -> Result<(), CompositionRefusal> {
        if self.guarantees.is_empty() {
            return Err(CompositionRefusal::Malformed {
                reason: MalformedMember::NoGuarantee,
                member: "compose".to_owned(),
                span: declaration,
            });
        }
        Ok(())
    }

    fn facts(&self, reference: &ClauseRef) -> Option<&CompositionClauseFacts> {
        self.clauses
            .iter()
            .find(|facts| facts.reference == *reference)
    }

    /// FSpec FR-491 "Static checks" 3 then 4 over every `rely` and `depends`
    /// member, in source order within each check.
    fn check_premises(&self) -> Result<(), CompositionRefusal> {
        // Each member with the word it is written with and whether it is a
        // `rely`, in source order within each list.
        let premises = || {
            self.relies
                .iter()
                .map(|premise| ("rely", true, premise))
                .chain(
                    self.liveness_dependencies
                        .iter()
                        .map(|premise| ("depends", false, premise)),
                )
        };
        let malformed = |reason, word: &str, premise: &CompositionPremise| {
            Err(CompositionRefusal::Malformed {
                reason,
                member: format!("{word} {} on {}", premise.guarantee, premise.on),
                span: premise.source,
            })
        };
        // Check 3.
        for (word, _, premise) in premises() {
            if !self
                .guarantees
                .iter()
                .any(|member| member.reference == premise.guarantee)
            {
                return malformed(MalformedMember::UndeclaredGuarantee, word, premise);
            }
            if premise.guarantee.component == premise.on.component {
                return malformed(MalformedMember::SelfComponent, word, premise);
            }
        }
        // Check 4.
        let liveness =
            |reference: &ClauseRef| self.facts(reference).is_some_and(|f| f.is_liveness());
        for (word, is_rely, premise) in premises() {
            if is_rely {
                if liveness(&premise.on) {
                    return malformed(MalformedMember::RelyOnLiveness, word, premise);
                }
            } else if !(liveness(&premise.guarantee) && liveness(&premise.on)) {
                return malformed(MalformedMember::DependsNotLiveness, word, premise);
            }
        }
        Ok(())
    }

    /// Two members that state one guarantee, `rely`, `depends`, `supplies` or
    /// `environment` name, as the first such pair.
    fn check_distinct(
        &self,
        supplies: &[CompositionSupply],
        environment: &[EnvironmentMember],
    ) -> Result<(), CompositionRefusal> {
        let conflict = |member: String, first: Span, second: Span| {
            Err(CompositionRefusal::ConflictingMember {
                member,
                first,
                second,
            })
        };
        let mut seen: BTreeMap<&ClauseRef, Span> = BTreeMap::new();
        for member in &self.guarantees {
            if let Some(first) = seen.insert(&member.reference, member.source) {
                return conflict(
                    format!("guarantee {}", member.reference),
                    first,
                    member.source,
                );
            }
        }
        for (word, premises) in [
            ("rely", &self.relies),
            ("depends", &self.liveness_dependencies),
        ] {
            let mut seen: BTreeMap<(&ClauseRef, &ClauseRef), Span> = BTreeMap::new();
            for premise in premises {
                if let Some(first) = seen.insert((&premise.guarantee, &premise.on), premise.source)
                {
                    return conflict(
                        format!("{word} {} on {}", premise.guarantee, premise.on),
                        first,
                        premise.source,
                    );
                }
            }
        }
        let mut seen: BTreeMap<(&NodeKey, &str, &str, &str), Span> = BTreeMap::new();
        for supply in supplies {
            let key = (
                &supply.context,
                supply.operation.as_str(),
                kind_spelling(supply.kind),
                granularity_spelling(supply.granularity),
            );
            if let Some(first) = seen.insert(key, supply.source) {
                return conflict(
                    format!("supplies {}", supply.operation.as_str()),
                    first,
                    supply.source,
                );
            }
        }
        let mut seen: BTreeMap<&str, Span> = BTreeMap::new();
        for member in environment {
            if let Some(first) = seen.insert(member.name.as_str(), member.source) {
                return conflict(
                    format!("environment {}", member.name.as_str()),
                    first,
                    member.source,
                );
            }
        }
        Ok(())
    }

    /// The dependency graph's cycles: the strongly connected components of
    /// more than one node, and the nodes with an edge to themselves. A node is
    /// a declared guarantee; an edge `C::G -> D::H` is a `rely` or `depends`
    /// member between two declared guarantees.
    fn cycles(&self) -> Vec<CompositionCycle> {
        let nodes: Vec<&ClauseRef> = self
            .guarantees
            .iter()
            .map(|member| &member.reference)
            .collect();
        let position = |reference: &ClauseRef| nodes.iter().position(|node| *node == reference);
        // The edges in member order: rely members, then depends members.
        let edges: Vec<(usize, usize, Span)> = self
            .relies
            .iter()
            .chain(&self.liveness_dependencies)
            .filter_map(|premise| {
                Some((
                    position(&premise.guarantee)?,
                    position(&premise.on)?,
                    premise.source,
                ))
            })
            .collect();
        let mut successors: Vec<Vec<usize>> = vec![Vec::new(); nodes.len()];
        for (from, to, _) in &edges {
            if let Some(list) = successors.get_mut(*from) {
                list.push(*to);
            }
        }
        let mut cycles = Vec::new();
        for component in strongly_connected(&successors) {
            let internal: Vec<&(usize, usize, Span)> = edges
                .iter()
                .filter(|(from, to, _)| component.contains(from) && component.contains(to))
                .collect();
            if component.len() < 2 && internal.is_empty() {
                continue;
            }
            let mut tails: Vec<usize> = Vec::new();
            for (from, _, _) in &internal {
                if !tails.contains(from) {
                    tails.push(*from);
                }
            }
            let Some(source) = internal
                .iter()
                .map(|(_, _, span)| *span)
                .min_by_key(|s| s.start)
            else {
                continue;
            };
            cycles.push(CompositionCycle {
                guarantees: tails
                    .into_iter()
                    .filter_map(|index| nodes.get(index).map(|node| (*node).clone()))
                    .collect(),
                source,
            });
        }
        cycles.sort_by_key(|cycle| cycle.source.start);
        cycles
    }
}

/// The strongly connected components of the graph whose successor lists are
/// `successors` (Tarjan's algorithm, iterative so a long chain of members
/// cannot exhaust the stack).
fn strongly_connected(successors: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let mut components =
        crate::check::scc::components(successors, &mut crate::check::scc::Unmetered)
            .expect("source composition adjacency names declared guarantees");
    for component in &mut components {
        component.sort_unstable();
    }
    components
}

/// Stable conditions returned by the bounded composition graph walk.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CompositionGraphErrorCode {
    /// The original native work allowance was exhausted.
    WorkLimit,
    /// The original native logical-storage allowance was exhausted.
    StorageLimit,
    /// A successor does not name a row of this graph.
    IndexOutOfRange,
    /// A paid buffer could not reserve memory.
    Allocation,
}

/// A composition graph refusal without an allocated diagnostic payload.
#[derive(Debug, thiserror::Error)]
pub enum CompositionGraphRefusal {
    /// The caller's discrete visit limit was exhausted.
    #[error("composition graph visit limit {limit} exhausted at {locus:?}")]
    Visits {
        /// The caller's configured visit limit.
        limit: u64,
        /// The step that needed the refused visits.
        locus: NativeJoinLocus,
    },
    /// The caller's live storage owner refused a reservation.
    #[error("composition graph storage refused: {stop:?} at {locus:?}")]
    Storage {
        /// The owner's refusal.
        stop: Stop,
        /// The step that needed the refused storage.
        locus: NativeJoinLocus,
    },
    /// A successor index lies outside the supplied graph.
    #[error("composition row {row} successor {index} is outside {len} rows")]
    IndexOutOfRange {
        /// Row carrying the invalid successor.
        row: usize,
        /// Invalid successor.
        index: usize,
        /// Number of supplied rows.
        len: usize,
    },
    /// A paid allocation failed.
    #[error(transparent)]
    Allocation(#[from] std::collections::TryReserveError),
}

impl CompositionGraphRefusal {
    /// Stable typed condition for this refusal.
    pub fn code(&self) -> CompositionGraphErrorCode {
        match self {
            Self::Visits { .. } => CompositionGraphErrorCode::WorkLimit,
            Self::Storage { .. } => CompositionGraphErrorCode::StorageLimit,
            Self::IndexOutOfRange { .. } => CompositionGraphErrorCode::IndexOutOfRange,
            Self::Allocation(_) => CompositionGraphErrorCode::Allocation,
        }
    }
}

/// Return every strongly connected component, including isolated singletons.
///
/// Uses the source checker's iterative Tarjan walk: roots and successors are
/// visited in supplied order, each component's row indices are sorted, and
/// components retain completion order. Work charges cover row/edge visits,
/// stack steps and sorted output members. Logical storage covers every working
/// container and each reserved entry, including returned component buffers.
/// Input adjacency is borrowed, never copied. No cache or allowance is reset.
///
/// # Errors
///
/// Returns the first native denial, an invalid successor index, or a paid
/// reservation failure. Malformed adjacency never indexes outside a row.
pub fn composition_components(
    successors: &[Vec<usize>],
    budget: &mut NativeJoinBudget,
) -> Result<Vec<Vec<usize>>, CompositionGraphRefusal> {
    strongly_connected_components(successors, budget)
}

/// Return strongly connected components in Tarjan completion order, using
/// the caller's cumulative native work and storage allowance.
pub fn strongly_connected_components(
    successors: &[Vec<usize>],
    budget: &mut NativeJoinBudget,
) -> Result<Vec<Vec<usize>>, CompositionGraphRefusal> {
    composition_components_core(successors, &mut CompositionProvision::new(budget))
}

/// Return strongly connected components in Tarjan completion order under the
/// caller's bounded execution and storage owners.
#[implements("FR-1044-AC-6", "FR-1051-AC-43")]
pub fn strongly_connected_components_bounded(
    successors: &[Vec<usize>],
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Vec<Vec<usize>>, BoundedCompositionGraphRefusal> {
    let mut provision = BoundedCompositionProvision {
        bounds,
        storage,
        held: None,
    };
    let mut components = crate::check::scc::components(successors, &mut provision).map_err(
        |error| match error {
            crate::check::scc::Error::Meter(refusal) => refusal,
            crate::check::scc::Error::InvalidSuccessor { row, index, len } => {
                CompositionGraphRefusal::IndexOutOfRange { row, index, len }.into()
            }
            crate::check::scc::Error::Allocation(error) => {
                CompositionGraphRefusal::Allocation(error).into()
            }
        },
    )?;
    for component in &mut components {
        component.sort_unstable();
    }
    Ok(components)
}

/// Why bounded composition graph traversal stopped or refused malformed data.
#[derive(Debug, thiserror::Error)]
pub enum BoundedCompositionGraphRefusal {
    /// The caller's bounds or storage owner stopped traversal.
    #[error("composition graph stopped: {0:?}")]
    Stopped(Stop),
    /// The adjacency list is malformed or a paid allocation failed.
    #[error(transparent)]
    Graph(#[from] CompositionGraphRefusal),
}

struct BoundedCompositionProvision<'a> {
    bounds: &'a Bounds,
    storage: &'a StorageBudget,
    held: Option<StorageLease>,
}

impl crate::check::scc::Meter for BoundedCompositionProvision<'_> {
    type Error = BoundedCompositionGraphRefusal;

    fn charge(
        &mut self,
        kind: crate::check::scc::ChargeKind,
        amount: u128,
        _row: Option<usize>,
    ) -> Result<(), Self::Error> {
        use crate::check::scc::ChargeKind;
        match kind {
            ChargeKind::WorkRootVisit
            | ChargeKind::WorkAdmission
            | ChargeKind::WorkRootLoop
            | ChargeKind::WorkTraversal
            | ChargeKind::WorkStack
            | ChargeKind::WorkEdge
            | ChargeKind::WorkOutput => {
                let count = usize::try_from(amount).unwrap_or(usize::MAX);
                for _ in 0..count {
                    self.bounds.poll().map_err(BoundedCompositionGraphRefusal::Stopped)?;
                }
            }
            ChargeKind::Storage => {
                let bytes = u64::try_from(
                    amount.saturating_mul(std::mem::size_of::<usize>() as u128),
                )
                .unwrap_or(u64::MAX);
                let total = self
                    .held
                    .as_ref()
                    .map_or(0, StorageLease::bytes)
                    .saturating_add(bytes);
                let next = self
                    .storage
                    .reserve(total)
                    .map_err(BoundedCompositionGraphRefusal::Stopped)?;
                self.held = Some(next);
            }
        }
        Ok(())
    }
}

struct CompositionProvision<'a> {
    budget: &'a mut NativeJoinBudget,
    visits: u64,
    storage: Option<StorageLease>,
}

impl<'a> CompositionProvision<'a> {
    fn new(budget: &'a mut NativeJoinBudget) -> Self {
        Self {
            budget,
            visits: 0,
            storage: None,
        }
    }

    fn locus(row: Option<usize>) -> NativeJoinLocus {
        NativeJoinLocus {
            source: row.map_or(
                NativeJoinLocusSource::Package,
                NativeJoinLocusSource::AdapterRow,
            ),
            form: "composition_components",
        }
    }

    fn visit(&mut self, amount: u128, row: Option<usize>) -> Result<(), CompositionGraphRefusal> {
        let limit = self.budget.visit_limit();
        match u64::try_from(amount)
            .ok()
            .and_then(|amount| self.visits.checked_add(amount))
            .filter(|visits| *visits <= limit)
        {
            Some(visits) => {
                self.visits = visits;
                Ok(())
            }
            None => Err(CompositionGraphRefusal::Visits {
                limit,
                locus: Self::locus(row),
            }),
        }
    }

    fn reserve(
        &mut self,
        entries: u128,
        row: Option<usize>,
    ) -> Result<(), CompositionGraphRefusal> {
        let refuse = |stop| CompositionGraphRefusal::Storage {
            stop,
            locus: Self::locus(row),
        };
        let bytes = entries
            .saturating_mul(std::mem::size_of::<usize>() as u128)
            .min(u128::from(u64::MAX)) as u64;
        let lease = self.budget.storage().reserve(bytes).map_err(refuse)?;
        match &mut self.storage {
            Some(held) => held
                .merge(lease)
                .expect("one storage owner backs the composition walk"),
            None => self.storage = Some(lease),
        }
        Ok(())
    }
}

#[implements("FR-1044-AC-6")]
fn composition_components_core(
    successors: &[Vec<usize>],
    provision: &mut CompositionProvision<'_>,
) -> Result<Vec<Vec<usize>>, CompositionGraphRefusal> {
    use crate::check::scc::Error;
    let mut components =
        crate::check::scc::components(successors, provision).map_err(|error| match error {
            Error::Meter(refusal) => refusal,
            Error::InvalidSuccessor { row, index, len } => {
                CompositionGraphRefusal::IndexOutOfRange { row, index, len }
            }
            Error::Allocation(error) => CompositionGraphRefusal::Allocation(error),
        })?;
    // Composition components kept ascending members in the previous kernel.
    for component in &mut components {
        component.sort_unstable();
    }
    Ok(components)
}

impl crate::check::scc::Meter for CompositionProvision<'_> {
    type Error = CompositionGraphRefusal;

    fn charge(
        &mut self,
        kind: crate::check::scc::ChargeKind,
        amount: u128,
        row: Option<usize>,
    ) -> Result<(), Self::Error> {
        use crate::check::scc::ChargeKind;
        match kind {
            ChargeKind::WorkRootVisit | ChargeKind::WorkEdge => Ok(()),
            ChargeKind::WorkAdmission
            | ChargeKind::WorkRootLoop
            | ChargeKind::WorkTraversal
            | ChargeKind::WorkStack
            | ChargeKind::WorkOutput => self.visit(amount, row),
            ChargeKind::Storage => self.reserve(amount, row),
        }
    }
}

#[cfg(all(test, not(feature = "test-heavy")))]
mod bounded_components_tests {
    use super::*;

    fn budget(visits: u64, storage: u64) -> NativeJoinBudget {
        NativeJoinBudget::new(visits, storage)
    }

    /// Trace: FR-1044-AC-6
    #[test]
    fn bounded_components_preserve_source_order_for_cycles_chains_and_empty_graphs() {
        let cases = [
            (vec![], vec![]),
            (
                vec![vec![1], vec![2], vec![]],
                vec![vec![2], vec![1], vec![0]],
            ),
            (
                vec![vec![1], vec![0, 2], vec![3], vec![2], vec![], vec![5]],
                vec![vec![2, 3], vec![0, 1], vec![4], vec![5]],
            ),
        ];
        for (graph, expected) in cases {
            let source = strongly_connected(&graph);
            assert_eq!(source, expected);
            let mut ledger = budget(10_000, 10_000);
            assert_eq!(composition_components(&graph, &mut ledger).unwrap(), source);
        }
    }

    /// Trace: FR-1044-AC-6
    #[test]
    fn bounded_components_refuse_an_out_of_range_successor() {
        let mut ledger = budget(10_000, 10_000);
        let refusal = composition_components(&[vec![usize::MAX]], &mut ledger).unwrap_err();
        assert_eq!(refusal.code(), CompositionGraphErrorCode::IndexOutOfRange);
        assert!(matches!(
            refusal,
            CompositionGraphRefusal::IndexOutOfRange {
                row: 0,
                index: usize::MAX,
                len: 1,
            }
        ));
        assert_eq!(ledger.visits(), 0);
    }

    /// Trace: FR-1044-AC-6
    #[test]
    fn bounded_components_refuse_short_visit_and_storage_allowances() {
        // Repeated edges, nested DFS frames, a singleton, and more than one
        // component exercise every working buffer and its growth.
        let graph = vec![vec![1, 1], vec![2], vec![0, 3], vec![], vec![4]];
        let expected = composition_components(&graph, &mut budget(10_000, 10_000)).unwrap();

        let visits = (0..10_000u64)
            .find(|limit| composition_components(&graph, &mut budget(*limit, 10_000)).is_ok())
            .expect("a finite visit limit admits the walk");
        assert!(visits > 0);
        assert_eq!(
            composition_components(&graph, &mut budget(visits, 10_000)).unwrap(),
            expected
        );
        let refusal = composition_components(&graph, &mut budget(visits - 1, 10_000)).unwrap_err();
        assert_eq!(refusal.code(), CompositionGraphErrorCode::WorkLimit);
        assert!(matches!(
            refusal,
            CompositionGraphRefusal::Visits { limit, locus }
                if limit == visits - 1 && locus.form == "composition_components"
        ));

        let bytes = (0..10_000u64)
            .find(|bound| composition_components(&graph, &mut budget(10_000, *bound)).is_ok())
            .expect("a finite storage bound admits the walk");
        assert_eq!(
            composition_components(&graph, &mut budget(10_000, bytes)).unwrap(),
            expected
        );
        let refusal = composition_components(&graph, &mut budget(10_000, bytes - 1)).unwrap_err();
        assert_eq!(refusal.code(), CompositionGraphErrorCode::StorageLimit);
        assert!(matches!(
            refusal,
            CompositionGraphRefusal::Storage { stop: Stop::Physical(_), locus }
                if locus.form == "composition_components"
        ));
    }

    /// Trace: FR-1044-AC-6
    #[test]
    fn bounded_components_release_their_storage_when_the_walk_ends() {
        let graph = vec![vec![1], vec![0]];
        let mut ledger = budget(10_000, 10_000);
        composition_components(&graph, &mut ledger).unwrap();
        composition_components(&graph, &mut ledger).unwrap();
        assert_eq!(ledger.storage().live(), 0);
    }
}

impl SourceCheckedGraph {
    /// FSpec FR-491: the unit's checked `compose` declarations, in
    /// declaration order.
    pub fn compositions(&self) -> &[CheckedComposition] {
        &self.compositions
    }

    /// Where a refusal in the `index`th `compose` declaration is located.
    pub(super) fn composition_location(&self, index: usize) -> Location {
        Location::root(Origin::TypeDeclaration {
            name: self
                .composition_forms
                .get(index)
                .map(|declaration| declaration_origin(&declaration.name.name))
                .unwrap_or_default(),
        })
    }

    /// FSpec FR-491 "Static checks" 2 to 5 over every `compose` declaration,
    /// under `exact`. A declaration's first refusal is reported with its
    /// index; a declaration that checks is produced.
    ///
    /// # Errors
    ///
    /// The kernel stop met while checking a declaration, with its index; it
    /// ends the check of every later declaration.
    #[allow(clippy::type_complexity)]
    pub(super) fn check_declared_compositions(
        &self,
        exact: Exact<'_>,
    ) -> Result<Result<Vec<CheckedComposition>, Vec<(usize, CompositionRefusal)>>, (usize, Stop)>
    {
        let mut checked = Vec::new();
        let mut refusals = Vec::new();
        for (index, form) in self.composition_forms.iter().enumerate() {
            match self.check_composition(form, exact) {
                Ok(composition) => checked.push(composition),
                Err(Failed::Refused(refusal)) => refusals.push((index, refusal)),
                Err(Failed::Stopped(stop)) => return Err((index, stop)),
            }
        }
        Ok(if refusals.is_empty() {
            Ok(checked)
        } else {
            Err(refusals)
        })
    }

    /// The structural key of the node of the composition named `name`.
    pub(super) fn composition_node_key(
        &self,
        name: &str,
        exact: Exact<'_>,
    ) -> Result<NodeKey, Stop> {
        super::declared_node_key(
            self.checked().package_name(),
            &[name.to_owned()],
            0,
            exact.bounds(),
            exact.storage(),
        )
    }

    #[implements("FR-530-AC-11")]
    fn check_composition(
        &self,
        form: &CompositionDeclarationForm,
        exact: Exact<'_>,
    ) -> Result<CheckedComposition, Failed> {
        let missing = |what, name: &str, span| CompositionRefusal::MissingName {
            what,
            name: name.to_owned(),
            span,
        };
        let composition_profile = form
            .using
            .as_ref()
            .map(|using| {
                let selection = self
                    .profile_selections
                    .iter()
                    .find(|profile| profile.selection.alias == using.name)
                    .ok_or_else(|| CompositionRefusal::MissingName {
                        what: CompositionName::Profile,
                        name: using.name.clone(),
                        span: using.span,
                    })?;
                DefinitionRef::new("agent-ix", &selection.selection.identity).map_err(|_| {
                    CompositionRefusal::Internal(InternalFault::new(
                        "check.composition",
                        "selected-profile-identity-is-a-definition-reference",
                    ))
                })
            })
            .transpose()?;
        // Check 2: the components.
        let mut components: Vec<Component<'_>> = Vec::new();
        for member in &form.components {
            let import = self.scope.imported(&member.import.name).ok_or_else(|| {
                missing(
                    CompositionName::Import,
                    &member.import.name,
                    member.import.span,
                )
            })?;
            let graph = import.graph.as_ref();
            let facts =
                component_facts(graph, import.identity.as_str(), &member.model.name, exact)?
                    .ok_or_else(|| {
                        missing(
                            CompositionName::Model,
                            &member.model.name,
                            member.model.span,
                        )
                    })?;
            if let Some(first) = components.iter().find(|c| c.name == member.name.name) {
                return Err(CompositionRefusal::ConflictingComponent {
                    name: member.name.name.clone(),
                    first: first.source,
                    second: member.span,
                }
                .into());
            }
            if let Some(first) = components.iter().find(|c| c.facts.subject == facts.subject) {
                return Err(CompositionRefusal::ConflictingSubject {
                    subject: facts.subject.to_string(),
                    first_component: first.name.clone(),
                    second_component: member.name.name.clone(),
                    first: first.source,
                    second: member.span,
                }
                .into());
            }
            components.push(Component {
                name: member.name.name.clone(),
                graph,
                alias: member.model.name.clone(),
                facts,
                source: member.span,
            });
        }
        // Check 2: the clauses the members name.
        let mut clauses: Vec<CompositionClauseFacts> = Vec::new();
        let mut resolve = |name: &ComponentClauseForm| -> Result<ClauseRef, Failed> {
            let component = components
                .iter()
                .find(|component| component.name == name.component.name)
                .ok_or_else(|| {
                    missing(
                        CompositionName::Component,
                        &name.component.name,
                        name.component.span,
                    )
                })?;
            let absent = || missing(CompositionName::Clause, &name.clause.name, name.clause.span);
            let graph = component.graph;
            let node = graph
                .checked
                .temporal_clauses()
                .iter()
                .find(|node| node.clause().name() == name.clause.name)
                .ok_or_else(absent)?;
            if graph.temporal_subject_aliases.get(&name.clause.name) != Some(&component.alias) {
                return Err(absent().into());
            }
            let facts = graph
                .guarantee_clause(
                    node,
                    component.alias.clone(),
                    exact.bounds(),
                    exact.storage(),
                )?
                .ok_or_else(absent)?;
            let reference = ClauseRef {
                component: name.component.name.clone(),
                name: name.clause.name.clone(),
                node: facts.node.clone(),
            };
            if !clauses.iter().any(|known| known.reference == reference) {
                clauses.push(CompositionClauseFacts {
                    reference: reference.clone(),
                    form: facts.form,
                    fairness: facts.fairness,
                });
            }
            Ok(reference)
        };
        let mut guarantees = Vec::new();
        let mut relies = Vec::new();
        let mut liveness_dependencies = Vec::new();
        for member in &form.members {
            match member {
                CompositionMemberForm::Guarantee(member) => guarantees.push(CompositionGuarantee {
                    reference: resolve(&member.guarantee)?,
                    source: member.span,
                }),
                CompositionMemberForm::Rely(member) => {
                    relies.push(CompositionPremise {
                        guarantee: resolve(&member.guarantee)?,
                        on: resolve(&member.on)?,
                        source: member.span,
                    });
                }
                CompositionMemberForm::Depends(member) => {
                    liveness_dependencies.push(CompositionPremise {
                        guarantee: resolve(&member.guarantee)?,
                        on: resolve(&member.on)?,
                        source: member.span,
                    });
                }
                CompositionMemberForm::Supplies(_) | CompositionMemberForm::Environment(_) => {}
            }
        }
        let members = Members {
            guarantees,
            relies,
            liveness_dependencies,
            clauses,
        };
        members.require_guarantee(form.span)?;
        // Checks 3 and 4.
        members.check_premises()?;
        // Check 5: the operations and predicates the members name.
        let mut supplies = Vec::new();
        let mut environment = Vec::new();
        for member in &form.members {
            match member {
                CompositionMemberForm::Supplies(member) => {
                    let (context, operation) =
                        resolve_operation(&components, &member.constraint.operation, exact)?;
                    supplies.push(CompositionSupply {
                        kind: super::temporal_clause::checked_kind(&member.constraint),
                        granularity: super::temporal_clause::checked_granularity(
                            &member.constraint,
                        ),
                        context,
                        operation,
                        source: member.span,
                    });
                }
                CompositionMemberForm::Environment(member) => {
                    let name = exact.identifier(&member.name.name)?.ok_or_else(|| {
                        missing(
                            CompositionName::Operation,
                            &member.name.name,
                            member.name.span,
                        )
                    })?;
                    let supplies = match &member.supplies {
                        GuaranteeSuppliesForm::Fairness(constraint) => {
                            let (context, operation) =
                                resolve_operation(&components, &constraint.operation, exact)?;
                            Supplies::Fairness {
                                kind: super::temporal_clause::checked_kind(constraint),
                                granularity: super::temporal_clause::checked_granularity(
                                    constraint,
                                ),
                                context,
                                operation,
                            }
                        }
                        GuaranteeSuppliesForm::Assumes(predicate) => Supplies::Assumption(
                            self.resolve_assumption(&member.name.name, predicate)?,
                        ),
                    };
                    environment.push(EnvironmentMember {
                        name,
                        supplier: member.supplier.text.clone(),
                        supplies,
                        source: member.span,
                    });
                }
                CompositionMemberForm::Guarantee(_)
                | CompositionMemberForm::Rely(_)
                | CompositionMemberForm::Depends(_) => {}
            }
        }
        members.check_distinct(&supplies, &environment)?;
        let key = self.composition_node_key(&form.name.name, exact)?;
        Ok(self.finish_composition(
            form.name.name.clone(),
            key,
            rule_of(form.rule),
            composition_profile,
            CompositionSpans {
                declaration: form.span,
                rule: form.rule_span,
            },
            components
                .iter()
                .map(|component| CheckedComponent {
                    name: component.name.clone(),
                    subject: component.facts.subject.clone(),
                    subject_node: component.facts.subject_node.clone(),
                    source: component.source,
                })
                .collect(),
            members,
            supplies,
            environment,
        ))
    }

    /// The composition, its dependency graph's cycles found.
    #[allow(
        clippy::too_many_arguments,
        reason = "the checked composition's members"
    )]
    #[implements("FR-530-AC-11")]
    fn finish_composition(
        &self,
        name: String,
        key: NodeKey,
        rule: CompositionRule,
        composition_profile: Option<DefinitionRef>,
        spans: CompositionSpans,
        components: Vec<CheckedComponent>,
        mut members: Members,
        supplies: Vec<CompositionSupply>,
        environment: Vec<EnvironmentMember>,
    ) -> CheckedComposition {
        // The order the clauses were found in depends on the path that found
        // them (the source's, or the node's), so they are kept by identity.
        members
            .clauses
            .sort_by(|left, right| left.reference.cmp(&right.reference));
        let cycles = members.cycles();
        CheckedComposition {
            owner: SourceOwner::from(
                self.source_owners
                    .get(&declaration_origin(&name))
                    .unwrap_or(&self.source),
            ),
            name,
            key,
            package: self.checked().package_name().to_owned(),
            rule,
            composition_profile,
            spans,
            components,
            guarantees: members.guarantees,
            relies: members.relies,
            liveness_dependencies: members.liveness_dependencies,
            supplies,
            environment,
            clauses: members.clauses,
            cycles,
        }
    }

    /// Check 5 for an `assumes` name: the node of the `predicate` it names.
    fn resolve_assumption(
        &self,
        environment: &str,
        name: &NameForm,
    ) -> Result<NodeKey, CompositionRefusal> {
        let missing = || CompositionRefusal::MissingName {
            what: CompositionName::Assumption,
            name: name.name.clone(),
            span: name.span,
        };
        if self.predicate_names.contains(&name.name) {
            return self.function_identity(&name.name).ok_or_else(missing);
        }
        if self.declares_function(&name.name) || self.type_spans.contains_key(&name.name) {
            return Err(CompositionRefusal::Malformed {
                reason: MalformedMember::AssumptionNotPredicate,
                member: format!("environment {environment} assumes {}", name.name),
                span: name.span,
            });
        }
        Err(missing())
    }
}

/// Check 5 for an operation name `D::T::o`: it resolves, in a component whose
/// model alias (or name) is `D`, to an operation of that component's subject,
/// as its declaring object type node and name.
fn resolve_operation(
    components: &[Component<'_>],
    name: &NameForm,
    exact: Exact<'_>,
) -> Result<(NodeKey, Identifier), Failed> {
    let missing = || CompositionRefusal::MissingName {
        what: CompositionName::Operation,
        name: name.name.clone(),
        span: name.span,
    };
    let parts = name_parts(name, 3, exact)?.ok_or_else(missing)?;
    let written = parts.first().ok_or_else(missing)?;
    for component in components {
        if component.alias != written.as_str() && component.name != written.as_str() {
            continue;
        }
        let graph = component.graph;
        let Some(declaring) = graph
            .model_names
            .read(component.alias.as_str(), None)
            .zip(parts.get(1))
            .and_then(|(model, ty)| model.export(ty))
        else {
            continue;
        };
        let Some(owner) = graph.checked.object_types().get(declaring) else {
            continue;
        };
        let Some(operation_name) = parts.get(2) else {
            continue;
        };
        let filament_checked::model::operation::OperationLookup::Declared {
            declaring: resolved,
            operation,
        } = graph.scope.operations().resolve(
            graph.scope.types(),
            owner.clone(),
            operation_name.as_str(),
            exact.bounds(),
            exact.storage(),
        )?
        else {
            continue;
        };
        let Some((_, context)) = graph.context_of(&resolved) else {
            continue;
        };
        let Some(operation) = exact.identifier(operation.name())? else {
            continue;
        };
        let wanted = SubjectOperation {
            context: context.clone(),
            operation: operation.clone(),
        };
        if component.facts.operations.contains(&wanted) {
            return Ok((context, operation));
        }
    }
    Err(missing().into())
}

/// One component of a composition node as a reader found it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ReadComponent {
    /// The component name.
    pub name: String,
    /// The identity of the component's package.
    pub package: String,
    /// The subject node, in the component's package.
    pub subject: NodeKey,
    /// The span of the member, from the node's source map.
    pub span: Span,
}

/// A `C::G` of a composition node as a reader found it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ReadClause {
    /// The component name.
    pub component: String,
    /// The clause node, in the component's package.
    pub clause: NodeKey,
}

/// A `guarantee` entry of a composition node as a reader found it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ReadGuaranteeMember {
    /// The guarantee.
    pub clause: ReadClause,
    /// The span of the member, from the node's source map.
    pub span: Span,
}

/// A `rely` or `depends` entry of a composition node as a reader found it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ReadPremise {
    /// The guarantee that carries the premise.
    pub guarantee: ReadClause,
    /// The peer guarantee.
    pub on: ReadClause,
    /// The span of the member, from the node's source map.
    pub span: Span,
}

/// A `supplies` entry of a composition node as a reader found it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ReadSupply {
    /// `weak` or `strong`.
    pub kind: String,
    /// `whole` or `each`.
    pub granularity: String,
    /// The operation's declaring object type node.
    pub context: NodeKey,
    /// The operation name.
    pub operation: String,
    /// The span of the member, from the node's source map.
    pub span: Span,
}

/// A composition node's body and source map as a reader found them, after the
/// reader's shape, identity and dependency checks.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ReadComposition {
    /// The declared name, from the node's id.
    pub name: String,
    /// The rule.
    pub rule: CompositionRule,
    /// The exact profile reference retained by the admitted body.
    pub composition_profile: Option<DefinitionRef>,
    /// The `components` entries in the node's order.
    pub components: Vec<ReadComponent>,
    /// The `guarantees` entries in the node's order.
    pub guarantees: Vec<ReadGuaranteeMember>,
    /// The `relies` entries in the node's order.
    pub relies: Vec<ReadPremise>,
    /// The `liveness_dependencies` entries in the node's order.
    pub liveness_dependencies: Vec<ReadPremise>,
    /// The `supplies` entries in the node's order.
    pub supplies: Vec<ReadSupply>,
    /// The `environment` entries in the node's order.
    pub environment: Vec<ReadEnvironment>,
    /// The spans of the declaration's members.
    pub spans: CompositionSpans,
}

impl SourceCheckedGraph {
    /// FSpec FR-491 "Checked-package node", the reader's steps after the
    /// shape, identity, term and canonical-order checks: each target is a node
    /// of the component package it names, in `dependency`'s resolution of the
    /// package identities (FR-322), then static checks 2 to 5 on the read
    /// values, read under `bounds` and `storage`. `Ok(Err(_))` is the first
    /// defect, in the reader's order.
    ///
    /// # Errors
    ///
    /// The kernel [`Stop`] met while reading.
    #[implements("FR-530-AC-11")]
    pub fn read_composition<'g>(
        &self,
        dependency: &dyn Fn(&str) -> Option<&'g SourceCheckedGraph>,
        read: &ReadComposition,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Result<CheckedComposition, CompositionRefusal>, Stop> {
        match self.read_composition_under(dependency, read, Exact::new(bounds, storage)) {
            Ok(composition) => Ok(Ok(composition)),
            Err(Failed::Refused(refusal)) => Ok(Err(refusal)),
            Err(Failed::Stopped(stop)) => Err(stop),
        }
    }

    fn read_composition_under<'g>(
        &self,
        dependency: &dyn Fn(&str) -> Option<&'g SourceCheckedGraph>,
        read: &ReadComposition,
        exact: Exact<'_>,
    ) -> Result<CheckedComposition, Failed> {
        let internal = |invariant| {
            CompositionRefusal::Internal(InternalFault::new("check.composition-read", invariant))
        };
        let missing = |what, name: &str, span| CompositionRefusal::MissingName {
            what,
            name: name.to_owned(),
            span,
        };
        let key = self.composition_node_key(&read.name, exact)?;
        // Check 2: the components, whose subjects are nodes of their packages.
        let mut components: Vec<Component<'_>> = Vec::new();
        for entry in &read.components {
            let graph = dependency(&entry.package)
                .ok_or_else(|| missing(CompositionName::Import, &entry.package, entry.span))?;
            let mut found = None;
            for (alias, _) in graph.model_names.aliases() {
                if let Some(facts) = component_facts(graph, &entry.package, alias, exact)? {
                    if facts.subject_node == entry.subject {
                        found = Some((alias.clone(), facts));
                        break;
                    }
                }
            }
            let Some((alias, facts)) = found else {
                return Err(missing(
                    CompositionName::Model,
                    &exact.key_text(&entry.subject)?,
                    entry.span,
                )
                .into());
            };
            if let Some(first) = components.iter().find(|c| c.name == entry.name) {
                return Err(CompositionRefusal::ConflictingComponent {
                    name: entry.name.clone(),
                    first: first.source,
                    second: entry.span,
                }
                .into());
            }
            if let Some(first) = components.iter().find(|c| c.facts.subject == facts.subject) {
                return Err(CompositionRefusal::ConflictingSubject {
                    subject: facts.subject.to_string(),
                    first_component: first.name.clone(),
                    second_component: entry.name.clone(),
                    first: first.source,
                    second: entry.span,
                }
                .into());
            }
            components.push(Component {
                name: entry.name.clone(),
                graph,
                alias,
                facts,
                source: entry.span,
            });
        }
        // Check 2: the clauses the entries name.
        let mut clauses: Vec<CompositionClauseFacts> = Vec::new();
        let mut resolve = |entry: &ReadClause, span: Span| -> Result<ClauseRef, Failed> {
            let component = components
                .iter()
                .find(|component| component.name == entry.component)
                .ok_or_else(|| missing(CompositionName::Component, &entry.component, span))?;
            let absent = || -> Result<Failed, Stop> {
                Ok(missing(
                    CompositionName::Clause,
                    &exact.key_text(&entry.clause)?,
                    span,
                )
                .into())
            };
            let graph = component.graph;
            let Some(node) = graph
                .checked
                .temporal_clauses()
                .iter()
                .find(|node| *node.identity() == entry.clause)
            else {
                return Err(absent()?);
            };
            let name = node.clause().name().to_owned();
            if graph.temporal_subject_aliases.get(&name) != Some(&component.alias) {
                return Err(absent()?);
            }
            let Some(facts) = graph.guarantee_clause(
                node,
                component.alias.clone(),
                exact.bounds(),
                exact.storage(),
            )?
            else {
                return Err(absent()?);
            };
            let reference = ClauseRef {
                component: entry.component.clone(),
                name,
                node: facts.node.clone(),
            };
            if !clauses.iter().any(|known| known.reference == reference) {
                clauses.push(CompositionClauseFacts {
                    reference: reference.clone(),
                    form: facts.form,
                    fairness: facts.fairness,
                });
            }
            Ok(reference)
        };
        let mut guarantees = Vec::new();
        for member in &read.guarantees {
            guarantees.push(CompositionGuarantee {
                reference: resolve(&member.clause, member.span)?,
                source: member.span,
            });
        }
        let mut premises = |entries: &[ReadPremise]| -> Result<Vec<CompositionPremise>, Failed> {
            entries
                .iter()
                .map(|entry| {
                    Ok(CompositionPremise {
                        guarantee: resolve(&entry.guarantee, entry.span)?,
                        on: resolve(&entry.on, entry.span)?,
                        source: entry.span,
                    })
                })
                .collect()
        };
        let mut relies = premises(&read.relies)?;
        let mut liveness_dependencies = premises(&read.liveness_dependencies)?;
        // The source map gives source order back.
        guarantees.sort_by_key(|member| (member.source.start, member.source.end));
        relies.sort_by_key(|member| (member.source.start, member.source.end));
        liveness_dependencies.sort_by_key(|member| (member.source.start, member.source.end));
        let members = Members {
            guarantees,
            relies,
            liveness_dependencies,
            clauses,
        };
        members.require_guarantee(read.spans.declaration)?;
        // Checks 3 and 4.
        members.check_premises()?;
        // Check 5: every operation is one of a component subject's.
        let is_operation = |context: &NodeKey, operation: &Identifier| {
            let wanted = SubjectOperation {
                context: context.clone(),
                operation: operation.clone(),
            };
            components
                .iter()
                .any(|component| component.facts.operations.contains(&wanted))
        };
        let mut supplies = Vec::new();
        for entry in &read.supplies {
            let operation = exact
                .identifier(&entry.operation)?
                .ok_or_else(|| missing(CompositionName::Operation, &entry.operation, entry.span))?;
            if !is_operation(&entry.context, &operation) {
                return Err(
                    missing(CompositionName::Operation, &entry.operation, entry.span).into(),
                );
            }
            supplies.push(CompositionSupply {
                kind: kind_of(&entry.kind).ok_or_else(|| internal("fairness-kind-is-spelled"))?,
                granularity: granularity_of(&entry.granularity)
                    .ok_or_else(|| internal("fairness-granularity-is-spelled"))?,
                context: entry.context.clone(),
                operation,
                source: entry.span,
            });
        }
        let mut environment = Vec::new();
        for entry in &read.environment {
            let supplies = match &entry.supplies {
                SuppliesEntry::Fairness {
                    kind,
                    granularity,
                    context,
                    operation,
                } => {
                    let context = context
                        .admitted()
                        .cloned()
                        .ok_or_else(|| internal("environment-context-is-admitted"))?;
                    let identifier = exact.identifier(operation)?.ok_or_else(|| {
                        missing(CompositionName::Operation, operation, entry.span)
                    })?;
                    if !is_operation(&context, &identifier) {
                        return Err(
                            missing(CompositionName::Operation, operation, entry.span).into()
                        );
                    }
                    Supplies::Fairness {
                        kind: kind_of(kind).ok_or_else(|| internal("fairness-kind-is-spelled"))?,
                        granularity: granularity_of(granularity)
                            .ok_or_else(|| internal("fairness-granularity-is-spelled"))?,
                        context,
                        operation: identifier,
                    }
                }
                SuppliesEntry::Assumption(node) => {
                    let node = node
                        .admitted()
                        .cloned()
                        .ok_or_else(|| internal("assumption-is-admitted"))?;
                    if self.is_predicate_node(&node) {
                        Supplies::Assumption(node)
                    } else if self.semantic_graph().node(node.clone()).is_some() {
                        return Err(CompositionRefusal::Malformed {
                            reason: MalformedMember::AssumptionNotPredicate,
                            member: format!(
                                "environment {} assumes {}",
                                entry.name,
                                exact.key_text(&node)?
                            ),
                            span: entry.span,
                        }
                        .into());
                    } else {
                        return Err(missing(
                            CompositionName::Assumption,
                            &exact.key_text(&node)?,
                            entry.span,
                        )
                        .into());
                    }
                }
            };
            environment.push(EnvironmentMember {
                name: exact
                    .identifier(&entry.name)?
                    .ok_or_else(|| internal("environment-name-is-an-identifier"))?,
                supplier: entry.supplier.clone(),
                supplies,
                source: entry.span,
            });
        }
        supplies.sort_by_key(|member: &CompositionSupply| (member.source.start, member.source.end));
        environment
            .sort_by_key(|member: &EnvironmentMember| (member.source.start, member.source.end));
        members.check_distinct(&supplies, &environment)?;
        Ok(self.finish_composition(
            read.name.clone(),
            key,
            read.rule,
            read.composition_profile.clone(),
            read.spans,
            {
                let mut checked: Vec<CheckedComponent> = components
                    .iter()
                    .map(|component| CheckedComponent {
                        name: component.name.clone(),
                        subject: component.facts.subject.clone(),
                        subject_node: component.facts.subject_node.clone(),
                        source: component.source,
                    })
                    .collect();
                checked.sort_by_key(|component| (component.source.start, component.source.end));
                checked
            },
            members,
            supplies,
            environment,
        ))
    }
}
