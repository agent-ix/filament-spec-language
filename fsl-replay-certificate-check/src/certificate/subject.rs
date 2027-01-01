// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1051 "No producer objects" (QSL-3501, rows O-2, O-8 and O-9): the
//! subject a check entry takes, as plain data the checker builds its own
//! model input from.
//!
//! A request names its package by a handle ([`SubjectPackage`]: the checked
//! source package, or the package route's
//! [`fsl_eval::simulation::model::PackageModelInput`]) and carries
//! the caller-supplied members of FR-120's subject ([`SubjectBinding`]) and
//! its limits ([`SubjectRunLimits`]). The checker reads its
//! [`ModelCheckInput`] from the handle with its own code, so the evaluator
//! and the tables it evaluates are always the checked package's, never a
//! value the producer built and paired.

use crate::certificate::exact_ops::{self, Route};
use filament_checked::model::temporal::CheckedTemporalClause;
use filament_checked::model::temporal::CheckedTemporalClauseNode;
use filament_exact::NodeKey;
use filament_exact::Stop;
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::checking::CheckingLimits;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::context::EvalContext;
use fsl_eval::model_subject::{ModelLetters, ModelSubject, ProtocolSubject};
use fsl_eval::simulation::model::{
    ClauseLetters, LettersRefusal, ModelCheckInput, ModelSimulationRequest, ModelSystem,
};
use fsl_eval::simulation::protocol::StepReads;
use fsl_foundation::bound::ProofBound;
use ix_trace_rs::implements;

pub use fsl_eval::simulation::model::SubjectRunLimits;
use fsl_replay_base::certificate::subject::vocabulary;
pub use vocabulary::{
    CheckedProductSubject, CheckedSubject, ModelTraceSubject, ProtocolCheckSubject,
    SettlementClockSelection, SubjectBinding, SubjectPackage, TimedReplay,
};

use fsl_replay_base::model_check::identity::{node_occurrence, ClauseRootRefusal};
use fsl_replay_base::model_check::item::{CheckItem, InvariantClause, ItemRefusal, ModelCheckItem};

/// The checker's own model input: every table and the evaluator read
/// from this one package.
pub(crate) fn subject_input<'p>(package: &SubjectPackage<'p>) -> ModelCheckInput<'p> {
    match *package {
        SubjectPackage::Source { package, read } => {
            let mut input = ModelCheckInput::source(package);
            input.source_read = read;
            input
        }
        SubjectPackage::Package(owner) => owner.input(),
    }
}

/// FR-120's simulation request over the checker's own model input.
#[implements("FR-1051-AC-4", "FR-531-AC-69")]
pub fn subject_simulation<'a>(subject: &CheckedSubject<'a>) -> ModelSimulationRequest<'a> {
    let mut input =
        subject_input(&subject.package).with_checker_expansions(subject.expansions.clone());
    if let Some((budget, identity)) = &subject.reference_budget {
        input = input.with_reference_budget(std::sync::Arc::clone(budget), *identity);
    }
    ModelSimulationRequest {
        input,
        packages: subject.binding.packages,
        snapshots: subject.binding.snapshots,
        initial: subject.binding.initial.clone(),
        universes: subject.binding.universes.clone(),
        limits: subject.limits,
    }
}

/// FR-125's model subject over the checker's own model input.
pub(crate) fn subject_model<'a>(
    subject: &CheckedSubject<'a>,
    route: &(impl Route + ?Sized),
) -> Result<ModelSubject<'a>, Stop> {
    let mut proof_bounds = Vec::new();
    exact_ops::growth(&mut proof_bounds, subject.proof_bounds.len(), route)?;
    for bound in &subject.proof_bounds {
        proof_bounds.push(bound.checked_copy(route.bounds(), route.storage())?);
    }
    Ok(ModelSubject {
        simulation: subject_simulation(subject),
        proof_bounds,
    })
}

/// The protocol subject rebuilt over the checked package's own model input.
#[implements("FR-1051-AC-4", "FR-338-AC-1")]
pub(crate) fn protocol_subject<'a>(
    subject: &ProtocolCheckSubject<'a>,
    route: &(impl Route + ?Sized),
) -> Result<ProtocolSubject<'a>, Stop> {
    Ok(ProtocolSubject {
        model: subject_model(&subject.model, route)?,
        protocol: subject.protocol.clone(),
        over: subject.over.clone(),
        roles: subject.roles.clone(),
        capacities: subject.capacities.clone(),
        memory: subject.memory.clone(),
    })
}

/// The temporal clause a [`CheckItem::Clause`] names, read by the checker
/// from its own package: the source graph's listed node, or the package
/// route's clause read back at its claim occurrence.
pub(crate) enum OwnClause<'p> {
    /// A node of the source package's graph.
    Source(&'p CheckedTemporalClauseNode),
    /// A clause the package route read at `node`'s claim occurrence.
    Package {
        /// The clause.
        clause: Box<CheckedTemporalClause>,
        /// The clause's node.
        node: NodeKey,
    },
}

impl OwnClause<'_> {
    /// The checked clause.
    pub(crate) fn clause(&self) -> &CheckedTemporalClause {
        match self {
            Self::Source(node) => node.clause(),
            Self::Package { clause, .. } => clause,
        }
    }

    /// The step identities the clause reads (FR-205-AC-17), which the
    /// checker's protocol system keys its cycles by, as the search's does.
    pub(crate) fn step_reads(
        &self,
        model: &ModelSystem<'_>,
        ctx: &EvalContext<'_>,
    ) -> Result<StepReads, Stop> {
        match self {
            Self::Source(node) => Ok(StepReads::Source(
                fsl_eval::simulation::protocol::clause_step_reads(node),
            )),
            Self::Package { node, .. } => model.package_clause_step_reads(node, ctx),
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
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        ctx: &EvalContext<'_>,
    ) -> Result<ClauseLetters<'s, 'a>, LettersRefusal> {
        match self {
            Self::Source(node) => system.clause_letters_with_identity(node, identity, ctx),
            Self::Package { clause, node } => {
                system.package_clause_letters_with_identity(clause, node, identity, ctx)
            }
        }
    }
}

/// The clause `package` lists at `claim`. A claim the package lists no
/// clause at is refused: the checker settles only clauses of its own
/// package (FR-1051 "No producer objects").
///
/// # Errors
///
/// [`ItemRefusal::ClauseRoot`] (`Undeclared`) for an unlisted claim, or the
/// original [`ItemRefusal::Stopped`] when the package route stops reading it.
#[implements("FR-338-AC-1")]
pub(crate) fn own_clause<'p>(
    package: &SubjectPackage<'p>,
    claim: &OccurrenceKey,
    route: &(impl Route + ?Sized),
) -> Result<OwnClause<'p>, ItemRefusal> {
    match *package {
        SubjectPackage::Source { package, .. } => package
            .checked()
            .temporal_clauses()
            .iter()
            .find(|node| node_occurrence(node) == *claim)
            .map(OwnClause::Source)
            .ok_or_else(|| unlisted(claim)),
        SubjectPackage::Package(owner) => owner
            .temporal_clause_with_source(
                claim,
                CheckingLimits::default().nodes(),
                route.bounds(),
                route.storage(),
            )
            .map(|(clause, _)| OwnClause::Package {
                clause: Box::new(clause),
                node: claim.node().clone(),
            })
            .map_err(|refusal| match refusal.into_stop() {
                Ok(stop) => ItemRefusal::Stopped(stop),
                Err(_) => unlisted(claim),
            }),
    }
}

/// The clause of `item` when it is a clause item, read by [`own_clause`].
///
/// # Errors
///
/// As [`own_clause`].
pub(crate) fn own_item_clause<'p>(
    package: &SubjectPackage<'p>,
    item: &CheckItem<'_>,
    route: &(impl Route + ?Sized),
) -> Result<Option<OwnClause<'p>>, ItemRefusal> {
    match item {
        CheckItem::Clause { claim } => own_clause(package, claim, route).map(Some),
        _ => Ok(None),
    }
}

fn unlisted(claim: &OccurrenceKey) -> ItemRefusal {
    ItemRefusal::ClauseRoot(ClauseRootRefusal::Undeclared {
        name: format!(
            "{} {}/{}",
            fsl_foundation::identity_text::node_for_message(claim.node()),
            claim.origin().role().as_str(),
            claim.origin().ordinal()
        ),
    })
}

/// FR-951: the `invariant` state clause of the checker's own `input` at
/// `node` and its `claim` occurrence, with its declared name read
/// from the same entry. One rule for both routes: the source route's input
/// lists the graph's state clauses, the package route's the owner's.
///
/// # Errors
///
/// [`ItemRefusal::ClauseRoot`] (`Undeclared`) when no `invariant` entry, or
/// more than one, stands at `claim`.
#[implements("FR-951-AC-1")]
pub(crate) fn own_invariant<'i>(
    input: &'i ModelCheckInput<'_>,
    node: &NodeKey,
    claim: &filament_exact::Origin,
) -> Result<InvariantClause<'i>, ItemRefusal> {
    let mut matching = input
        .state_clauses
        .iter()
        .filter(|entry| entry.invariant && entry.identity == *node && entry.claim == *claim);
    match (matching.next(), matching.next()) {
        (Some(entry), None) => Ok(InvariantClause {
            name: &entry.name,
            node: &entry.identity,
            claim: &entry.claim,
        }),
        _ => Err(unlisted(&OccurrenceKey::new(node.clone(), claim.clone()))),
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
#[implements("FR-338-AC-1", "FR-951-AC-1")]
pub(crate) fn own_item<'s>(
    item: &CheckItem<'_>,
    clause: Option<(&'s CheckedTemporalClause, &'s dyn ModelLetters)>,
    input: &'s ModelCheckInput<'_>,
) -> Result<ModelCheckItem<'s>, ItemRefusal> {
    Ok(match item {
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
        CheckItem::Invariant { node, claim } => ModelCheckItem::Invariant {
            clause: own_invariant(input, node, claim)?,
        },
        CheckItem::LoopInvariant { repeat } => ModelCheckItem::LoopInvariant { repeat: *repeat },
        CheckItem::LoopTermination { repeat } => {
            ModelCheckItem::LoopTermination { repeat: *repeat }
        }
    })
}

/// The binding a run's `simulation` request carries: its provisions,
/// initial states and universes, as plain data (FR-1051 "No producer
/// objects").
#[implements("FR-1051-AC-4")]
pub fn subject_binding<'a>(simulation: &ModelSimulationRequest<'a>) -> SubjectBinding<'a> {
    SubjectBinding {
        // A value-only simulation has no original document selector list.
        universe_selectors: Vec::new(),
        packages: simulation.packages,
        snapshots: simulation.snapshots,
        initial: simulation.initial.clone(),
        universes: simulation.universes.clone(),
    }
}

/// The checked subject of a run's `simulation` request (FR-1051 "No
/// producer objects"): the package its input names (the source package with
/// the run's held read, or the package route's owner), its binding, its
/// limits and `proof_bounds`. The input itself, with its evaluator and
/// tables, is not kept: the checker reads its own from the package. `None`
/// when the input names no package.
#[implements("FR-1051-AC-4")]
pub fn checked_subject<'a>(
    simulation: &ModelSimulationRequest<'a>,
    proof_bounds: Vec<ProofBound>,
) -> Option<CheckedSubject<'a>> {
    checked_subject_for(&simulation.input, simulation.limits, proof_bounds, || {
        subject_binding(simulation)
    })
}

/// Convert the run's owned subject into a checker request, moving its
/// binding members and proof bounds. The checker obtains its evaluator and
/// tables from the selected package. Returns `None` when there is no package.
#[implements("FR-1051-AC-4")]
pub fn into_checked_subject(subject: ModelSubject<'_>) -> Option<CheckedSubject<'_>> {
    let ModelSubject {
        simulation:
            ModelSimulationRequest {
                input,
                packages,
                snapshots,
                initial,
                universes,
                limits,
            },
        proof_bounds,
    } = subject;
    checked_subject_for(&input, limits, proof_bounds, || SubjectBinding {
        universe_selectors: Vec::new(),
        packages,
        snapshots,
        initial,
        universes,
    })
}

fn checked_subject_for<'a>(
    input: &ModelCheckInput<'a>,
    limits: SubjectRunLimits,
    proof_bounds: Vec<ProofBound>,
    binding: impl FnOnce() -> SubjectBinding<'a>,
) -> Option<CheckedSubject<'a>> {
    let package = match input.source {
        Some(package) => SubjectPackage::Source {
            package,
            read: input.source_read,
        },
        None => SubjectPackage::Package(input.package_owner()?),
    };
    Some(CheckedSubject {
        package,
        binding: binding(),
        limits,
        proof_bounds,
        reference_budget: input
            .reference_budget()
            .map(|(budget, identity)| (std::sync::Arc::clone(budget), identity)),
        expansions: input.checker_expansions(),
    })
}

#[cfg(test)]
mod tests {
    use filament_exact::NodeKey;
    use filament_semantic_value::checking::{CheckMode, CheckingLimits};
    use fsl_eval::simulation::model::ModelEvaluator;
    use fsl_package_base::CheckedPackage;
    use ix_trace_rs::trace;

    use super::*;

    fn package() -> CheckedPackage {
        use filament_exact::{NodeKey, PathSegment, Presence, ValueType};
        use filament_semantic_value::declaration::{
            CompositeDeclaration, CompositeShape, FieldDeclaration, TypeEnvironment,
        };
        let root = crate::exec_fixture::Root::new();
        let exec = root.exec();
        let record = CompositeDeclaration::new(
            NodeKey::construct(
                "fixture".to_owned(),
                vec![PathSegment::Text("Money".to_owned())],
                0,
                exec.bounds(),
                exec.storage().budget(),
            )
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
        declarations.types = TypeEnvironment::bounded(
            [record],
            [],
            filament_semantic_value::declaration::TypeEnvironmentLimits::default(),
            exec.bounds(),
            exec.storage().budget(),
        )
        .expect("the record admits");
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
        let input = subject_input(&SubjectPackage::Source {
            package: &a,
            read: None,
        });
        assert!(same(input.evaluator, &a));
        assert!(!same(input.evaluator, &b));
        assert!(input.source.is_some_and(|source| std::ptr::eq(source, &a)));
        assert!(input.source_read.is_none());
        assert!(input.package_owner().is_none());
    }

    #[trace("FR-1051-AC-4")]
    #[test]
    fn an_owned_subject_moves_selections_and_keeps_checker_input_independent() {
        use fsl_eval::simulation::model::{ExpansionLimits, PopulationUniverse};
        use fsl_semantics::model::{
            intake::ModelPackageInput,
            observation::{DocumentProvision, DocumentRef},
        };

        let source = package();
        let evaluator = package();
        let mut input = ModelCheckInput::source(&source);
        input.evaluator = &evaluator;
        let packages = ModelPackageInput::new();
        let snapshots = DocumentProvision::new();
        let simulation = ModelSimulationRequest {
            input,
            packages: &packages,
            snapshots: &snapshots,
            initial: vec![DocumentRef {
                authority: "fixture".to_owned(),
                identity: "start".to_owned(),
            }],
            universes: vec![PopulationUniverse {
                population: filament_checked::key::DeclarationKey {
                    package: "fixture".to_owned(),
                    node: "ix://fixture/population".to_owned(),
                },
                keys: vec!["first".to_owned()],
            }],
            limits: SubjectRunLimits {
                normalization: Default::default(),
                observation: Default::default(),
                expansion: ExpansionLimits { max_candidates: 2 },
                emit: fsl_package_base::EmitLimits::new(16_384),
            },
        };
        let borrowed = checked_subject(&simulation, Vec::new()).expect("source package");
        let initial_storage = simulation.initial.as_ptr();
        let universe_storage = simulation.universes.as_ptr();

        let checked = into_checked_subject(ModelSubject {
            simulation,
            proof_bounds: Vec::new(),
        })
        .expect("source package");

        assert_eq!(checked.binding.initial, borrowed.binding.initial);
        assert_eq!(checked.binding.universes, borrowed.binding.universes);
        assert_eq!(checked.binding.initial.as_ptr(), initial_storage);
        assert_eq!(checked.binding.universes.as_ptr(), universe_storage);
        assert!(same(subject_input(&checked.package).evaluator, &source));
    }

    fn node(name: &str) -> NodeKey {
        let root = crate::exec_fixture::Root::new();
        let exec = root.exec();
        NodeKey::construct(
            "fixture".to_owned(),
            vec![filament_exact::PathSegment::Text(name.to_owned())],
            0,
            exec.bounds(),
            exec.storage().budget(),
        )
        .expect("a fixture node")
    }

    fn claim(ordinal: u64) -> filament_exact::Origin {
        fsl_replay_base::test_support::fixture_origin("claim", ordinal)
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
            context: fsl_replay_base::test_support::fixture_effective(1),
            operation: None,
            observation: filament_checked::model::observation::Observation::Current,
            invariant,
        }
    }

    fn named<'i>(
        input: &'i ModelCheckInput<'_>,
        at: &'i OccurrenceKey,
    ) -> Result<&'i str, ItemRefusal> {
        own_invariant(input, at.node(), at.origin()).map(|clause| clause.name)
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
        let mut input = subject_input(&SubjectPackage::Source {
            package: &a,
            read: None,
        });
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
        let item = own_item(
            &CheckItem::Invariant {
                node: na.node(),
                claim: na.origin(),
            },
            None,
            &input,
        )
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

    /// QSL-3501 Q5: a clause item names a claim its package lists, or is
    /// refused: the fixture package lists no temporal clause.
    #[trace("FR-338-AC-8")]
    #[test]
    fn an_unlisted_clause_claim_is_refused() {
        let a = package();
        let handle = SubjectPackage::Source {
            package: &a,
            read: None,
        };
        let root = crate::exec_fixture::Root::new();
        let ctx = root.ctx();
        let claim = OccurrenceKey::new(node("nA"), claim(0));
        assert!(matches!(
            own_clause(&handle, &claim, &ctx),
            Err(ItemRefusal::ClauseRoot(
                ClauseRootRefusal::Undeclared { .. }
            ))
        ));
        assert!(matches!(
            own_item_clause(&handle, &CheckItem::Clause { claim: &claim }, &ctx),
            Err(ItemRefusal::ClauseRoot(
                ClauseRootRefusal::Undeclared { .. }
            ))
        ));
        assert!(matches!(
            own_item_clause(&handle, &CheckItem::DeadlockFreedom, &ctx),
            Ok(None)
        ));
    }
}
