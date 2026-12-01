// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1051 "No producer objects" (QSL-3501, rows O-2, O-8 and O-9): the
//! subject a check entry takes, as plain data the checker builds its own
//! model input from.
//!
//! A request names its package by a handle ([`SubjectPackage`]: the checked
//! source package, or the package route's [`PackageModelInput`]) and carries
//! the caller-supplied members of FR-120's subject ([`SubjectBinding`]) and
//! its limits ([`SubjectRunLimits`]). The checker reads its
//! [`ModelCheckInput`] from the handle with its own code, so the evaluator
//! and the tables it evaluates are always the checked package's, never a
//! value the producer built and paired.

use std::collections::BTreeSet;

use filament_checked::model::temporal::FormulaNodeId;
use filament_exact::{Meter, NodeKey, ScalarLimits};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::checking::CheckingLimits;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::model_subject::{
    AtomStop, CapacityBinding, ModelInstance, ModelLetters, ModelSubject, ProtocolSubject,
    RoleBinding,
};
use fsl_eval::simulation::model::{
    ClauseLetters, ExpansionLimits, LettersRefusal, ModelCheckInput, ModelSimState,
    ModelSimulationRequest, ModelSystem, PackageModelInput, PopulationUniverse,
};
use fsl_eval::simulation::protocol::ResolvedMemory;
use fsl_eval::temporal::AtomReading;
use fsl_foundation::bound::ProofBound;
use fsl_package::{CheckedPackage, EmitLimits, SourceRead};
use fsl_semantics::check::footprint::{FootprintRefusal, SymbolicLocation};
use fsl_semantics::check::{CheckedTemporalClause, TemporalClauseNode};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::intake::PackageInput;
use fsl_semantics::model::observation::{DocumentProvision, DocumentRef, ObservationLimits};

use crate::model_check::identity::{node_occurrence, ClauseRootRefusal};
use crate::model_check::item::{CheckItem, InvariantClause, ItemRefusal, ModelCheckItem};

/// FR-120's caller-supplied subject members other than the checked package.
///
/// The provider and analyze operations combine this value with the package
/// and their limits to admit one model system before running any item; a
/// check entry combines it with a [`SubjectPackage`] and
/// [`SubjectRunLimits`] in a [`CheckedSubject`].
#[derive(Clone)]
pub struct SubjectBinding<'a> {
    /// FR-056's domain package input.
    pub packages: &'a PackageInput,
    /// The snapshot documents selected by `initial`.
    pub snapshots: &'a DocumentProvision,
    /// Initial states selected from `snapshots`, in request order.
    pub initial: Vec<DocumentRef>,
    /// The finite key sets for the subject's populations.
    pub universes: Vec<PopulationUniverse>,
}

/// The limits a checked subject's model system runs under: FR-106's
/// normalization and document limits, the per-expansion candidate bound,
/// the evaluation meter and the emission ceiling.
#[derive(Clone, Copy, Debug)]
pub struct SubjectRunLimits {
    /// The normalization limits FR-106 admission takes.
    pub normalization: ModelNormalizationLimits,
    /// FR-106's document limits.
    pub observation: ObservationLimits,
    /// The per-expansion candidate bound.
    pub expansion: ExpansionLimits,
    /// The evaluation meter budget; each clause evaluation gets a fresh meter.
    pub meter: ScalarLimits,
    /// The ceiling on the canonical bytes of each package emission the
    /// subject's analysis makes (`emit.output_bytes`, FR-264 Behavior 5).
    pub emit: EmitLimits,
}

/// The checked package a subject is over, by route.
#[derive(Clone, Copy)]
pub enum SubjectPackage<'p> {
    /// The source route (FR-531): the checked package and, where the run
    /// holds one, its strict read of the package's own emission. The read
    /// is a hint the checker validates against the package before use
    /// (`SourceRead::admitted_for`); without it, or when it does not stand
    /// for this package, the package is emitted and read back.
    Source {
        /// The checked package.
        package: &'p CheckedPackage,
        /// The run's held strict read, if any.
        read: Option<SourceRead<'p>>,
    },
    /// The package route (FR-940): the owner of the admitted package's
    /// tables.
    Package(&'p PackageModelInput<'p>),
}

impl<'p> SubjectPackage<'p> {
    /// The checker's own model input: every table and the evaluator read
    /// from this one package.
    pub(crate) fn input(&self) -> ModelCheckInput<'p> {
        match *self {
            Self::Source { package, read } => {
                let mut input = ModelCheckInput::source(package);
                input.source_read = read;
                input
            }
            Self::Package(owner) => owner.input(),
        }
    }
}

/// A check entry's model subject: the package handle, the binding, the
/// limits and the ADR-014 B-4 proof bounds the item is qualified by.
#[derive(Clone)]
pub struct CheckedSubject<'a> {
    /// The checked package the subject is over.
    pub package: SubjectPackage<'a>,
    /// The caller-supplied subject members.
    pub binding: SubjectBinding<'a>,
    /// The limits its model system runs under.
    pub limits: SubjectRunLimits,
    /// The proof bounds the item is qualified by.
    pub proof_bounds: Vec<ProofBound>,
}

impl<'a> CheckedSubject<'a> {
    /// FR-120's simulation request over the checker's own model input.
    pub(crate) fn simulation(&self) -> ModelSimulationRequest<'a> {
        ModelSimulationRequest {
            input: self.package.input(),
            packages: self.binding.packages,
            normalization: self.limits.normalization,
            snapshots: self.binding.snapshots,
            initial: self.binding.initial.clone(),
            universes: self.binding.universes.clone(),
            observation: self.limits.observation,
            expansion: self.limits.expansion,
            meter: self.limits.meter,
            emit: self.limits.emit,
        }
    }

    /// FR-125's model subject over the checker's own model input.
    pub(crate) fn model_subject(&self) -> ModelSubject<'a> {
        ModelSubject {
            simulation: self.simulation(),
            proof_bounds: self.proof_bounds.clone(),
        }
    }
}

/// A check entry's protocol subject (FR-205, ADR-027 PS-1): a
/// [`CheckedSubject`] together with one protocol clause of its package and
/// the clause's bindings, all plain data.
#[derive(Clone)]
pub struct ProtocolCheckSubject<'a> {
    /// The model subject the protocol's roles act on.
    pub model: CheckedSubject<'a>,
    /// The declared name of one protocol clause of the subject's package.
    pub protocol: String,
    /// The selected object for a reference-typed `over` parameter.
    pub over: ModelInstance,
    /// A binding for each static role.
    pub roles: Vec<RoleBinding>,
    /// A binding for each `symbolic(<name>)` queue capacity (FSpec FR-785).
    pub capacities: Vec<CapacityBinding>,
    /// The resolved memory model of each outermost `parallel` (FR-219).
    pub memory: ResolvedMemory,
}

impl<'a> ProtocolCheckSubject<'a> {
    /// FR-205's protocol subject over the checker's own model input.
    #[allow(
        dead_code,
        reason = "QSL-3501: the protocol-closure entries take it in the protocol commit"
    )]
    pub(crate) fn protocol_subject(&self) -> ProtocolSubject<'a> {
        ProtocolSubject {
            model: self.model.model_subject(),
            protocol: self.protocol.clone(),
            over: self.over.clone(),
            roles: self.roles.clone(),
            capacities: self.capacities.clone(),
            memory: self.memory.clone(),
        }
    }
}

/// The temporal clause a [`CheckItem::Clause`] names, read by the checker
/// from its own package: the source graph's listed node, or the package
/// route's clause read back at its claim occurrence.
#[allow(
    dead_code,
    reason = "QSL-3501: the closure, protocol and zone entries take it in their commits"
)]
pub(crate) enum OwnClause<'p> {
    /// A node of the source package's graph.
    Source(&'p TemporalClauseNode),
    /// A clause the package route read at `node`'s claim occurrence.
    Package {
        /// The clause.
        clause: CheckedTemporalClause,
        /// The clause's node.
        node: NodeKey,
    },
}

#[allow(
    dead_code,
    reason = "QSL-3501: the closure, protocol and zone entries take it in their commits"
)]
impl<'p> OwnClause<'p> {
    /// The checked clause.
    pub(crate) fn clause(&self) -> &CheckedTemporalClause {
        match self {
            Self::Source(node) => node.clause(),
            Self::Package { clause, .. } => clause,
        }
    }

    /// The clause's letters over `system`: the one clause evaluator's
    /// readings of its `holds` atoms in the checked package (B-6).
    ///
    /// # Errors
    ///
    /// [`LettersRefusal`] as the letters' preparation gives it.
    pub(crate) fn letters<'s, 'a>(
        &'s self,
        system: &'s ModelSystem<'a>,
    ) -> Result<ClauseLetters<'s, 'a>, LettersRefusal> {
        match self {
            Self::Source(node) => system.clause_letters(node),
            Self::Package { clause, node } => system.package_clause_letters(clause, node),
        }
    }
}

/// The clause `package` lists at `claim`. A claim the package lists no
/// clause at is refused: the checker settles only clauses of its own
/// package.
///
/// # Errors
///
/// [`ItemRefusal::ClauseRoot`] (`Undeclared`) for an unlisted claim, or the
/// package route's refusal to read the clause.
#[allow(
    dead_code,
    reason = "QSL-3501: the closure, protocol and zone entries take it in their commits"
)]
pub(crate) fn own_clause<'p>(
    package: &SubjectPackage<'p>,
    claim: &OccurrenceKey,
) -> Result<OwnClause<'p>, ItemRefusal> {
    match *package {
        SubjectPackage::Source { package, .. } => package
            .graph()
            .temporal_clauses()
            .iter()
            .find(|node| node_occurrence(node) == *claim)
            .map(OwnClause::Source)
            .ok_or_else(|| unlisted(claim)),
        SubjectPackage::Package(owner) => owner
            .temporal_clause_with_source(claim, CheckingLimits::default().nodes())
            .map(|(clause, _)| OwnClause::Package {
                clause,
                node: claim.node().clone(),
            })
            .map_err(|_| unlisted(claim)),
    }
}

fn unlisted(claim: &OccurrenceKey) -> ItemRefusal {
    ItemRefusal::ClauseRoot(ClauseRootRefusal::Undeclared {
        name: format!("{claim:?}"),
    })
}

/// FR-951: the `invariant` state clause of the checker's own `input` at
/// `claim` (its node and `claim` occurrence), with its declared name read
/// from the same entry. One rule for both routes: the source route's input
/// lists the graph's state clauses, the package route's the owner's.
///
/// # Errors
///
/// [`ItemRefusal::ClauseRoot`] (`Undeclared`) when no `invariant` entry, or
/// more than one, stands at `claim`.
#[allow(
    dead_code,
    reason = "QSL-3501: the closure entries take it in the closure commit"
)]
pub(crate) fn own_invariant<'i>(
    input: &'i ModelCheckInput<'_>,
    claim: &'i OccurrenceKey,
) -> Result<InvariantClause<'i>, ItemRefusal> {
    let mut matching = input.state_clauses.iter().filter(|entry| {
        entry.invariant && entry.identity == *claim.node() && entry.claim == *claim.origin()
    });
    match (matching.next(), matching.next()) {
        (Some(entry), None) => Ok(InvariantClause {
            name: &entry.name,
            node: &entry.identity,
            claim: &entry.claim,
        }),
        _ => Err(unlisted(claim)),
    }
}

/// The checker's own [`ModelCheckItem`] for `item`: a clause item reads
/// `clause` through `letters`, both built by the checker; an invariant item
/// is named from `input`; a derived item carries nothing.
///
/// # Errors
///
/// As [`own_invariant`], or a fault when a clause item comes without its
/// clause.
#[allow(
    dead_code,
    reason = "QSL-3501: the closure, protocol and zone entries take it in their commits"
)]
pub(crate) fn own_item<'s>(
    item: &CheckItem<'s>,
    clause: Option<(&'s CheckedTemporalClause, &'s dyn ModelLetters)>,
    input: &'s ModelCheckInput<'_>,
) -> Result<ModelCheckItem<'s>, ItemRefusal> {
    Ok(match *item {
        CheckItem::Clause { .. } => {
            let (clause, letters) = clause.ok_or_else(|| {
                ItemRefusal::Fault(InternalFault::new(
                    "check-item",
                    "a-clause-item-has-its-clause",
                ))
            })?;
            ModelCheckItem::Clause { clause, letters }
        }
        CheckItem::DeadlockFreedom => ModelCheckItem::DeadlockFreedom,
        CheckItem::RaceFreedom => ModelCheckItem::RaceFreedom,
        CheckItem::Invariant { claim } => ModelCheckItem::Invariant {
            clause: own_invariant(input, claim)?,
        },
        CheckItem::LoopInvariant { repeat } => ModelCheckItem::LoopInvariant { repeat },
        CheckItem::LoopTermination { repeat } => ModelCheckItem::LoopTermination { repeat },
    })
}

/// The letters of a derived item, which reads no `holds` atom: checker code
/// (FR-1051), standing in for the producer's letters where a
/// [`ModelCheckItem`] needs some. Any read is an invariant fault.
#[allow(
    dead_code,
    reason = "QSL-3501: the closure and protocol entries take it in their commits"
)]
pub(crate) struct NoAtoms;

#[allow(
    dead_code,
    reason = "QSL-3501: the closure and protocol entries take it in their commits"
)]
impl NoAtoms {
    fn fault() -> AtomStop {
        AtomStop::Fault(InternalFault::new(
            "check-item",
            "a-derived-item-reads-no-atom",
        ))
    }
}

impl ModelLetters for NoAtoms {
    fn atom(
        &self,
        _atom: FormulaNodeId,
        _instance: &ModelInstance,
        _state: &ModelSimState,
        _meter: &mut Meter,
    ) -> Result<AtomReading, AtomStop> {
        Err(Self::fault())
    }

    fn activation(
        &self,
        _instance: &ModelInstance,
        _state: &ModelSimState,
        _meter: &mut Meter,
    ) -> Result<AtomReading, AtomStop> {
        Err(Self::fault())
    }

    fn activation_reads(&self) -> Result<BTreeSet<SymbolicLocation>, FootprintRefusal> {
        Ok(BTreeSet::new())
    }

    fn reads(&self, _atom: FormulaNodeId) -> Result<BTreeSet<SymbolicLocation>, FootprintRefusal> {
        Ok(BTreeSet::new())
    }
}

#[cfg(test)]
mod tests {
    use filament_semantic_value::checking::{CheckMode, CheckingLimits};
    use fsl_eval::simulation::model::ModelEvaluator;
    use ix_trace_rs::trace;

    use super::*;

    fn package() -> CheckedPackage {
        use filament_exact::{NodeKey, PathSegment, Presence, ValueType};
        use filament_semantic_value::declaration::{
            CompositeDeclaration, CompositeShape, FieldDeclaration, TypeEnvironment,
        };
        let record = CompositeDeclaration::new(
            NodeKey::new("fixture", vec![PathSegment::Text("Money".to_owned())], 0)
                .expect("a fixture node"),
            "Money",
            CompositeShape::Record(vec![FieldDeclaration::new(
                "amount_minor",
                ValueType::Integer,
                Presence::Required,
            )]),
        );
        let mut declarations = fsl_semantics::check::PackageDeclarations::new(
            fsl_semantics::check::fixture_source(),
            "fixture",
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        );
        declarations.types = TypeEnvironment::new([record], []).expect("the record admits");
        CheckedPackage::link(
            declarations
                .check(
                    CheckMode::Linked,
                    CheckingLimits::default(),
                    &fsl_eval::value::S6aRewardEvaluator,
                )
                .expect("the package checks"),
        )
    }

    fn same(evaluator: &dyn ModelEvaluator, package: &CheckedPackage) -> bool {
        std::ptr::addr_eq(evaluator, package)
    }

    /// QSL-3501 hand vector 3: the source handle's input evaluates with the
    /// package it names and reads its tables from it, whichever package a
    /// caller holds beside it.
    #[test]
    fn the_source_input_is_the_named_package_s_own() {
        let a = package();
        let b = package();
        let input = SubjectPackage::Source {
            package: &a,
            read: None,
        }
        .input();
        assert!(same(input.evaluator, &a));
        assert!(!same(input.evaluator, &b));
        assert!(input.source.is_some_and(|source| std::ptr::eq(source, &a)));
        assert!(input.source_read.is_none());
        assert!(input.package_owner().is_none());
    }

    fn node(name: &str) -> NodeKey {
        NodeKey::new(
            "fixture",
            vec![filament_exact::PathSegment::Text(name.to_owned())],
            0,
        )
        .expect("a fixture node")
    }

    fn claim(ordinal: u64) -> filament_exact::Origin {
        filament_exact::Origin::new(filament_exact::Role::new("claim"), ordinal)
    }

    fn entry(
        name: &str,
        node_name: &str,
        invariant: bool,
    ) -> fsl_eval::simulation::model::StateClauseEntry {
        fsl_eval::simulation::model::StateClauseEntry {
            name: name.to_owned(),
            identity: node(node_name),
            claim: claim(0),
            context: filament_exact::EffectiveId::new(
                None,
                filament_exact::OriginalDeclarationKey::new("model", "T"),
            ),
            operation: None,
            observation: fsl_semantics::model::clause_observation::Observation::Current,
            invariant,
        }
    }

    fn named<'i>(
        input: &'i ModelCheckInput<'_>,
        at: &'i OccurrenceKey,
    ) -> Result<&'i str, ItemRefusal> {
        own_invariant(input, at).map(|clause| clause.name)
    }

    /// QSL-3501 FND-002/FND-011 hand vectors: the checker names an invariant
    /// item from its own input's entry at the item's node and claim. Entries
    /// `A` (invariant at `nA`), `B` (invariant at `nB`) and `C` (a
    /// constraint at `nC`), all at claim 0: `nA` is `A`, `nB` is `B`; `nC`
    /// is no invariant, `nA` at claim 1 and an unknown node are unlisted;
    /// two invariant entries at `nA` are ambiguous. Each refusal is
    /// `Undeclared`. The rule reads only `state_clauses`, which both routes
    /// fill, so it is one rule for the source and the package route.
    #[trace("FR-951-AC-1")]
    #[test]
    fn the_invariant_is_named_from_the_checker_s_own_entry() {
        let a = package();
        let mut input = SubjectPackage::Source {
            package: &a,
            read: None,
        }
        .input();
        input.state_clauses = vec![
            entry("A", "nA", true),
            entry("B", "nB", true),
            entry("C", "nC", false),
        ];
        let at = |name: &str, ordinal| OccurrenceKey::new(node(name), claim(ordinal));
        let (na, nb, nc, na1, nz) = (
            at("nA", 0),
            at("nB", 0),
            at("nC", 0),
            at("nA", 1),
            at("nZ", 0),
        );
        assert_eq!(named(&input, &na).ok(), Some("A"));
        assert_eq!(named(&input, &nb).ok(), Some("B"));
        for refused in [&nc, &na1, &nz] {
            assert!(
                matches!(
                    named(&input, refused),
                    Err(ItemRefusal::ClauseRoot(
                        ClauseRootRefusal::Undeclared { .. }
                    ))
                ),
                "{refused:?}"
            );
        }
        let item = own_item(&CheckItem::Invariant { claim: &na }, None, &input)
            .expect("the item is the checker's");
        assert!(matches!(
            item,
            ModelCheckItem::Invariant { clause } if clause.name == "A" && *clause.node == node("nA")
        ));
        assert!(matches!(
            own_item(&CheckItem::DeadlockFreedom, None, &input),
            Ok(ModelCheckItem::DeadlockFreedom)
        ));

        input.state_clauses.push(entry("A2", "nA", true));
        assert!(matches!(
            named(&input, &na),
            Err(ItemRefusal::ClauseRoot(
                ClauseRootRefusal::Undeclared { .. }
            ))
        ));
    }

    /// A clause item names a claim the package lists, or is refused: the
    /// fixture package lists no temporal clause.
    #[test]
    fn an_unlisted_clause_claim_is_refused() {
        let a = package();
        let handle = SubjectPackage::Source {
            package: &a,
            read: None,
        };
        let claim = OccurrenceKey::new(node("nA"), claim(0));
        assert!(matches!(
            own_clause(&handle, &claim),
            Err(ItemRefusal::ClauseRoot(
                ClauseRootRefusal::Undeclared { .. }
            ))
        ));
    }
}
