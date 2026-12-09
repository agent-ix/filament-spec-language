// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-491 "Checked-package node": the body of a
//! `correspondence`/`component_composition` node.
//!
//! The term mirrors the IR crate's body term of the same form. Its
//! arrays are in FR-491's canonical order whatever order they were built in:
//! [`CompositionTerm::new`] sorts them, and [`CompositionTerm::from_wire`]
//! keeps the order it is given so a reader can refuse an out-of-order node.

use std::collections::BTreeSet;

use filament_exact::NodeKey;
use filament_semantic_value::selection::DefinitionRef;
use ix_trace_rs::implements;

use super::{EnvironmentEntry, NodeKeyRefusal, NodeRef, SuppliesEntry};

/// A composition rule (FSpec FR-491 "Declaration form").
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum CompositionRule {
    /// `assume-guarantee` (FR-176).
    AssumeGuarantee,
    /// `protocol-refinement` (FR-177).
    ProtocolRefinement,
    /// `refinement-transfer` (FR-380).
    RefinementTransfer,
    /// `interface` (FR-348).
    Interface,
}

impl CompositionRule {
    /// The rule's spelling.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::AssumeGuarantee => "assume-guarantee",
            Self::ProtocolRefinement => "protocol-refinement",
            Self::RefinementTransfer => "refinement-transfer",
            Self::Interface => "interface",
        }
    }

    /// The rule a spelling names: the one place a node's `rule` is read.
    #[ix_trace_rs::string_edge]
    pub fn from_spelling(spelling: &str) -> Option<Self> {
        [
            Self::AssumeGuarantee,
            Self::ProtocolRefinement,
            Self::RefinementTransfer,
            Self::Interface,
        ]
        .into_iter()
        .find(|rule| rule.as_str() == spelling)
    }
}

/// A component composition node's body, `{term: "component_composition",
/// rule, components, guarantees, relies, liveness_dependencies, supplies,
/// environment}` (FSpec FR-491).
#[derive(Clone, Eq, Hash, PartialEq)]
pub struct CompositionTerm {
    rule: CompositionRule,
    composition_profile: Option<DefinitionRef>,
    components: Vec<ComponentEntry>,
    guarantees: Vec<ClauseEntry>,
    relies: Vec<PremiseEntry>,
    liveness_dependencies: Vec<PremiseEntry>,
    supplies: Vec<SupplyEntry>,
    environment: Vec<EnvironmentEntry>,
}

filament_semantic_value::debug_with_struct!(CompositionTerm, "CompositionTerm" { rule: plain, composition_profile: plain, components: with, guarantees: with, relies: with, liveness_dependencies: with, supplies: with, environment: with });

/// The ordered body arrays of a component composition term.
#[derive(Clone, Eq, Hash, PartialEq)]
pub struct CompositionEntries {
    /// The named component declarations.
    pub components: Vec<ComponentEntry>,
    /// The guaranteed temporal clauses.
    pub guarantees: Vec<ClauseEntry>,
    /// The assumptions made about peer components.
    pub relies: Vec<PremiseEntry>,
    /// The liveness dependencies on peer components.
    pub liveness_dependencies: Vec<PremiseEntry>,
    /// The operation supply constraints.
    pub supplies: Vec<SupplyEntry>,
    /// The environment values.
    pub environment: Vec<EnvironmentEntry>,
}

filament_semantic_value::debug_with_struct!(CompositionEntries, "CompositionEntries" { components: with, guarantees: with, relies: with, liveness_dependencies: with, supplies: with, environment: with });

/// One component: `{name, package, subject}`.
#[derive(Clone, Eq, Hash, PartialEq)]
pub struct ComponentEntry {
    name: String,
    package: String,
    subject: NodeRef,
}

filament_semantic_value::debug_with_struct!(ComponentEntry, "ComponentEntry" { name: plain, package: plain, subject: with });

/// A component's temporal clause: `{component, clause}`.
#[derive(Clone, Eq, Hash, PartialEq)]
pub struct ClauseEntry {
    component: String,
    clause: NodeRef,
}

filament_semantic_value::debug_with_struct!(ClauseEntry, "ClauseEntry" { component: plain, clause: with });

/// A `rely` or `depends` premise: `{guarantee, on}`.
#[derive(Clone, Eq, Hash, PartialEq)]
pub struct PremiseEntry {
    guarantee: ClauseEntry,
    on: ClauseEntry,
}

filament_semantic_value::debug_with_struct!(PremiseEntry, "PremiseEntry" { guarantee: with, on: with });

/// A scheduling `supplies` constraint: `{kind, granularity, context,
/// operation}`.
#[derive(Clone, Eq, Hash, PartialEq)]
pub struct SupplyEntry {
    kind: String,
    granularity: String,
    context: NodeRef,
    operation: String,
}

filament_semantic_value::debug_with_struct!(SupplyEntry, "SupplyEntry" { kind: plain, granularity: plain, context: with, operation: plain });

impl ComponentEntry {
    /// The component `name` over the package `package`, whose subject is the
    /// node `subject` of that package.
    pub fn new(name: String, package: String, subject: NodeKey) -> Self {
        Self {
            name,
            package,
            subject: NodeRef::Admitted(subject),
        }
    }

    /// The component name.
    pub fn name(&self) -> &str {
        &self.name
    }

    /// The identity of the component's package.
    pub fn package(&self) -> &str {
        &self.package
    }

    /// The component's subject node.
    pub fn subject(&self) -> &NodeRef {
        &self.subject
    }
}

impl ClauseEntry {
    /// The clause `clause` of the component `component`.
    pub fn new(component: String, clause: NodeKey) -> Self {
        Self {
            component,
            clause: NodeRef::Admitted(clause),
        }
    }

    /// The component name.
    pub fn component(&self) -> &str {
        &self.component
    }

    /// The clause node.
    pub fn clause(&self) -> &NodeRef {
        &self.clause
    }

    /// The FR-491 canonical component and clause ordering key.
    pub(crate) fn sort_key(&self) -> (&str, &NodeRef) {
        (&self.component, &self.clause)
    }
}

impl PremiseEntry {
    /// The premise of `guarantee` on the peer `on`.
    pub fn new(guarantee: ClauseEntry, on: ClauseEntry) -> Self {
        Self { guarantee, on }
    }

    /// The guarantee that carries the premise.
    pub fn guarantee(&self) -> &ClauseEntry {
        &self.guarantee
    }

    /// The peer guarantee the premise is on.
    pub fn on(&self) -> &ClauseEntry {
        &self.on
    }

    /// The FR-491 canonical first-clause then peer-clause ordering key.
    pub(crate) fn sort_key(&self) -> ((&str, &NodeRef), (&str, &NodeRef)) {
        (self.guarantee.sort_key(), self.on.sort_key())
    }
}

impl SupplyEntry {
    /// The supplied constraint over `operation` of the object type `context`.
    pub fn new(kind: String, granularity: String, context: NodeKey, operation: String) -> Self {
        Self {
            kind,
            granularity,
            context: NodeRef::Admitted(context),
            operation,
        }
    }

    /// `weak` or `strong`.
    pub fn kind(&self) -> &str {
        &self.kind
    }

    /// `whole` or `each`.
    pub fn granularity(&self) -> &str {
        &self.granularity
    }

    /// The operation's declaring object type node.
    pub fn context(&self) -> &NodeRef {
        &self.context
    }

    /// The operation name.
    pub fn operation(&self) -> &str {
        &self.operation
    }

    /// The FR-491 canonical scheduling-constraint ordering key.
    pub(crate) fn sort_key(&self) -> (&NodeRef, &str, &str, &str) {
        (
            &self.context,
            &self.operation,
            &self.kind,
            &self.granularity,
        )
    }
}

impl CompositionTerm {
    /// The body holding these entries, each array in FR-491's canonical
    /// order: `components` by `name` bytes, `guarantees`, `relies` and
    /// `liveness_dependencies` by their first `component` name then `clause`
    /// node id, then the second member's, `supplies` by `context` then
    /// `operation`, and `environment` by `name`.
    #[implements("FR-530-AC-11")]
    pub fn new(
        rule: CompositionRule,
        composition_profile: Option<DefinitionRef>,
        mut entries: CompositionEntries,
    ) -> Self {
        entries
            .components
            .sort_by(|left, right| left.name.cmp(&right.name));
        entries
            .guarantees
            .sort_by(|left, right| left.sort_key().cmp(&right.sort_key()));
        entries
            .relies
            .sort_by(|left, right| left.sort_key().cmp(&right.sort_key()));
        entries
            .liveness_dependencies
            .sort_by(|left, right| left.sort_key().cmp(&right.sort_key()));
        entries
            .supplies
            .sort_by(|left, right| left.sort_key().cmp(&right.sort_key()));
        entries
            .environment
            .sort_by(|left, right| left.name().cmp(right.name()));
        Self::from_wire(rule, composition_profile, entries)
    }

    /// The body holding these entries in exactly the order given, as a
    /// reader found them: [`Self::is_canonical`] says whether the order is
    /// FR-491's.
    #[implements("FR-530-AC-11")]
    pub fn from_wire(
        rule: CompositionRule,
        composition_profile: Option<DefinitionRef>,
        entries: CompositionEntries,
    ) -> Self {
        Self {
            rule,
            composition_profile,
            components: entries.components,
            guarantees: entries.guarantees,
            relies: entries.relies,
            liveness_dependencies: entries.liveness_dependencies,
            supplies: entries.supplies,
            environment: entries.environment,
        }
    }

    /// The selected rule.
    pub fn rule(&self) -> CompositionRule {
        self.rule
    }

    /// The exact source-selected composition profile, if any.
    #[implements("FR-530-AC-11")]
    pub fn composition_profile(&self) -> Option<&DefinitionRef> {
        self.composition_profile.as_ref()
    }

    /// The `components` entries.
    pub fn components(&self) -> &[ComponentEntry] {
        &self.components
    }

    /// The `guarantees` entries.
    pub fn guarantees(&self) -> &[ClauseEntry] {
        &self.guarantees
    }

    /// The `relies` entries.
    pub fn relies(&self) -> &[PremiseEntry] {
        &self.relies
    }

    /// The `liveness_dependencies` entries.
    pub fn liveness_dependencies(&self) -> &[PremiseEntry] {
        &self.liveness_dependencies
    }

    /// The `supplies` entries.
    pub fn supplies(&self) -> &[SupplyEntry] {
        &self.supplies
    }

    /// The `environment` entries.
    pub fn environment(&self) -> &[EnvironmentEntry] {
        &self.environment
    }

    /// Whether every array is strictly ascending in FR-491's key (no
    /// duplicate key).
    pub fn is_canonical(&self) -> bool {
        self.components
            .windows(2)
            .all(|pair| pair[0].name < pair[1].name)
            && self
                .guarantees
                .windows(2)
                .all(|pair| pair[0].sort_key() < pair[1].sort_key())
            && self
                .relies
                .windows(2)
                .all(|pair| pair[0].sort_key() < pair[1].sort_key())
            && self
                .liveness_dependencies
                .windows(2)
                .all(|pair| pair[0].sort_key() < pair[1].sort_key())
            && self
                .supplies
                .windows(2)
                .all(|pair| pair[0].sort_key() < pair[1].sort_key())
            && self
                .environment
                .windows(2)
                .all(|pair| pair[0].name() < pair[1].name())
    }

    /// Every admitted `subject`, `clause`, `context` and `assumption` target:
    /// the node's `dependencies`. A pending target is a lowering fault and
    /// cannot be emitted.
    pub fn targets(&self) -> Result<BTreeSet<NodeKey>, NodeKeyRefusal> {
        let mut references: Vec<&NodeRef> = Vec::new();
        self.visit(&mut |reference| references.push(reference));
        references
            .into_iter()
            .map(|reference| {
                reference
                    .admitted()
                    .cloned()
                    .ok_or(NodeKeyRefusal::UnresolvedPlaceholder)
            })
            .collect()
    }

    fn visit<'a>(&'a self, visit: &mut impl FnMut(&'a NodeRef)) {
        for component in &self.components {
            visit(&component.subject);
        }
        for guarantee in &self.guarantees {
            visit(&guarantee.clause);
        }
        for premise in self.relies.iter().chain(&self.liveness_dependencies) {
            visit(&premise.guarantee.clause);
            visit(&premise.on.clause);
        }
        for supply in &self.supplies {
            visit(&supply.context);
        }
        for entry in &self.environment {
            match entry.supplies() {
                SuppliesEntry::Fairness { context, .. } => visit(context),
                SuppliesEntry::Assumption(node) => visit(node),
            }
        }
    }

    /// Call `visit` with every node reference this term holds.
    pub(crate) fn for_each_ref(&self, visit: &mut impl FnMut(&NodeRef)) {
        self.visit(&mut |reference| visit(reference));
    }

    /// Remap every node reference.
    #[implements("FR-530-AC-11")]
    pub(crate) fn map_refs(&self, map: &mut impl FnMut(&NodeRef) -> NodeRef) -> Self {
        fn clause(entry: &ClauseEntry, map: &mut impl FnMut(&NodeRef) -> NodeRef) -> ClauseEntry {
            ClauseEntry {
                component: entry.component.clone(),
                clause: map(&entry.clause),
            }
        }
        fn premise(
            entry: &PremiseEntry,
            map: &mut impl FnMut(&NodeRef) -> NodeRef,
        ) -> PremiseEntry {
            PremiseEntry {
                guarantee: clause(&entry.guarantee, map),
                on: clause(&entry.on, map),
            }
        }
        let components = self
            .components
            .iter()
            .map(|entry| ComponentEntry {
                subject: map(&entry.subject),
                ..entry.clone()
            })
            .collect();
        let guarantees = self
            .guarantees
            .iter()
            .map(|entry| clause(entry, map))
            .collect();
        let relies = self
            .relies
            .iter()
            .map(|entry| premise(entry, map))
            .collect();
        let liveness_dependencies = self
            .liveness_dependencies
            .iter()
            .map(|entry| premise(entry, map))
            .collect();
        let supplies = self
            .supplies
            .iter()
            .map(|entry| SupplyEntry {
                context: map(&entry.context),
                ..entry.clone()
            })
            .collect();
        let environment = self
            .environment
            .iter()
            .map(|entry| {
                EnvironmentEntry::new(
                    entry.name().to_owned(),
                    entry.supplier().to_owned(),
                    match entry.supplies() {
                        SuppliesEntry::Fairness {
                            kind,
                            granularity,
                            context,
                            operation,
                        } => SuppliesEntry::Fairness {
                            kind: kind.clone(),
                            granularity: granularity.clone(),
                            context: map(context),
                            operation: operation.clone(),
                        },
                        SuppliesEntry::Assumption(node) => SuppliesEntry::Assumption(map(node)),
                    },
                )
            })
            .collect();
        Self {
            rule: self.rule,
            composition_profile: self.composition_profile.clone(),
            components,
            guarantees,
            relies,
            liveness_dependencies,
            supplies,
            environment,
        }
    }
}
