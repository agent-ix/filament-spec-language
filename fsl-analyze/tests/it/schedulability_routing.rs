// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSL FR-246 (TC-701 step 1): each checked schedulability claim carries the
//! FR-290 kind `schedulability`, and FR-075's request writer routes it to EN-7,
//! the backend for claims without a checked release-backed task product.

use crate::shared_world::{self, ModelDocuments, OperationClauses, UnitSource};
use filament_checked::model::capability::Capability;
use filament_checked::model::task::CheckedScheduleClaim;
use filament_checked::model::task::SchedulingPolicy;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_analyze::schedulability::manifest;
use fsl_replay_base::test_support::{
    fixture_identifier, fixture_origin, fixture_rational, FixtureContext,
};
use fsl_route::request::items_from_requirements;
use fsl_route::{CandidateOutcome, ProviderOrigin, Registry};
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::check::{RequirementMap, RequirementRecord, SemanticCheckRefusal};
use fsl_semantics::family::{ClaimExtent, Requirements};
use ix_trace_rs::trace;

/// The requirements the checker routes every schedulability claim by.
fn schedulability_requirements() -> Requirements {
    Requirements::new(Capability::Schedulability, ClaimExtent::Bounded)
}

#[test]
#[trace("TC-701")]
fn en_7_registers_and_a_schedulability_claim_routes_to_it() {
    let mut registry = Registry::new();
    registry
        .register(
            manifest::descriptor(ProviderOrigin::Linked).expect("EN-7's manifest is admitted"),
        )
        .expect("EN-7 registers");
    let fixture = FixtureContext::new();
    let records = [
        ("CtlFp", SchedulingPolicy::FixedPriority, 1_u8),
        ("CtlEdf", SchedulingPolicy::Edf, 2),
    ]
    .into_iter()
        .map(|(_, _, fill)| {
            RequirementRecord::model_claim(
                schedulability_requirements(),
                crate::fixture_ids::node_key([99]),
                fixture.bounds(),
                fixture.storage(),
            )
            .map(|record| {
                (
                    OccurrenceKey::new(
                        crate::fixture_ids::node_key([fill]),
                        fixture_origin("claim", 0),
                    ),
                    record,
                )
            })
        })
    .collect::<Result<Vec<_>, _>>()
    .unwrap_or_else(|stop| std::panic::panic_any(stop));
    let records = RequirementMap::from_records(records, fixture.bounds(), fixture.storage())
        .unwrap_or_else(|stop| std::panic::panic_any(stop));
    let items = items_from_requirements(&records, &registry, None);
    assert_eq!(items.len(), 2);
    for item in &items {
        assert_eq!(item.kind(), Capability::Schedulability);
        let CandidateOutcome::Candidates(set) = item.candidates() else {
            panic!("a candidate set: {:?}", item.candidates());
        };
        let ids: Vec<_> = set.candidates().iter().map(|c| c.id().as_str()).collect();
        assert_eq!(ids, ["en-7"]);
    }
}

/// ADR-026 §12's `Ctl` with the third WCET 5, and the response claims at the
/// fixpoint 12 and one below it.
const CTL: &str = "language \"ix:native\" edition \"1-draft\";\n\
     profile t = \"filament.temporal.complete/v1\";\n\
     dimension Time;\nunit ms : Time = rational(1, 1);\n\
     taskset Ctl {\n\
     task a periodic 4 ms deadline 4 ms wcet 1 ms priority 1 lo;\n\
     task b periodic 6 ms deadline 6 ms wcet 2 ms priority 2 lo;\n\
     task c periodic 12 ms deadline 12 ms wcet 5 ms priority 3 lo;\n\
     }\n\
     response Twelve on Ctl.c <= 12 ms under fixed_priority;\n\
     response Eleven on Ctl.c <= 11 ms under fixed_priority;\n";

/// What this file holds next to the shared world.
pub(crate) struct RoutingExtra {
    provision: fsl_analyze::analyze::SourceProvision,
}

/// The checked `Ctl` package, its empty model input and snapshots, and the
/// provision of its one source.
pub(crate) type World = crate::shared_world::World<RoutingExtra>;

fn declarations(source: &str) -> fsl_semantics::check::PackageDeclarations {
    match shared_world::declarations(
        source,
        &UnitSource {
            authority: "agent-ix",
            identity: "test:schedulability-routing",
            path: "ctl.native",
        },
        "fixture",
        &ModelDocuments::without_models().packages,
        OperationClauses::Unparsed,
        Vec::new(),
    ) {
        Ok(declarations) => declarations,
        Err(shared_world::UnitFailure::Stopped(stop)) => std::panic::panic_any(stop),
        Err(failure) => panic!("the unit assembles: {failure:?}"),
    }
}

fn checked_graph(source: &str) -> Result<SourceCheckedGraph, Vec<SemanticCheckRefusal>> {
    use filament_semantic_value::checking::{CheckMode, CheckingLimits};
    declarations(source).check(
        CheckMode::Linked,
        CheckingLimits::default(),
        &fsl_eval::value::S6aRewardEvaluator,
    )
}

impl World {
    fn new() -> Self {
        Self::from_source(CTL)
    }

    fn from_source(source: &str) -> Self {
        // Emission needs the source owner of the original check (FSpec FR-322).
        let mut owner = fsl_package::UseEmissionBudget::new(
            fsl_package::EmitLimits::fixture(),
            &filament_exact::Cancel::new(),
        );
        let graph = owner
            .check_source(
                declarations(source),
                filament_semantic_value::checking::CheckMode::Linked,
                Default::default(),
                &fsl_eval::value::S6aRewardEvaluator,
                false,
            )
            .expect("the unit checks");
        let provision =
            fsl_analyze::analyze::SourceProvision::single(graph.source(), source.as_bytes());
        Self {
            package: std::sync::Arc::new(
                fsl_package::link_prepared(graph, owner).expect("original source owner"),
            ),
            documents: ModelDocuments::without_models(),
            initial: Vec::new(),
            extra: RoutingExtra { provision },
        }
    }

    fn claim(&self, name: &str) -> OccurrenceKey {
        let fixture = FixtureContext::new();
        self.package
            .checked()
            .task_sets()
            .claims()
            .iter()
            .find(|claim| claim.name() == name)
            .and_then(|claim| {
                fsl_semantics::source::schedule_claim_occurrence(
                    claim,
                    fixture.bounds(),
                    fixture.storage(),
                )
                .expect("the claim occurrence fits fixture bounds")
            })
            .expect("an authored schedulability claim")
    }

    /// `name`'s item at `index`, its disposition settled from the candidates
    /// `registry` computes for the checked claim's own requirement (FR-246:
    /// `schedulability`), by FR-057's table.
    fn routed(
        &self,
        registry: &Registry,
        index: usize,
        name: &str,
    ) -> fsl_analyze::analyze::NegotiatedItem {
        use fsl_analyze::analyze::{ClaimItem, NegotiatedItem};
        use fsl_route::routing::RouteDisposition;
        use fsl_route::{CandidateOutcome, NegotiationCause};
        let checked = self
            .package
            .checked()
            .task_sets()
            .claims()
            .iter()
            .find(|claim| claim.name() == name)
            .expect("an authored schedulability claim");
        let kind = fsl_semantics::source::schedule_claim_requirements(checked).kind();
        assert_eq!(kind, Capability::Schedulability);
        let claim = self.claim(name);
        let routed =
            items_from_requirements(self.package.checker_record().requirements(), registry, None);
        let candidates = routed
            .iter()
            .find(|item| item.occurrence() == &claim)
            .expect("the checked claim has a requirement item")
            .candidates();
        let fixture = FixtureContext::new();
        let mut item = ClaimItem::new(
            &self.package,
            fsl_foundation::RequestIndex::new(index),
            claim,
            kind,
            fsl_route::request::ExtentClassification::Unbounded {
                finite_bound_available: false,
            },
            fixture.bounds(),
            fixture.storage(),
        )
        .expect("a checked schedulability claim");
        // This helper stands in for Codegen's `negotiate_*` (FR-281, AD-016);
        // FSL owns no candidate table.
        let cause = match candidates {
            CandidateOutcome::Candidates(set) => match set.candidates() {
                [one] => {
                    let candidate = one.clone();
                    item.candidates = vec![candidate.clone()];
                    return NegotiatedItem {
                        item,
                        disposition: RouteDisposition::Supported(candidate),
                        diagnostic: None,
                    };
                }
                [] => NegotiationCause::UnsupportedRequestedCapability(kind, None),
                many => NegotiationCause::AmbiguousBackend(
                    many.iter().map(|c| c.id().clone()).collect(),
                ),
            },
            CandidateOutcome::UnknownBackend(id) => NegotiationCause::UnknownBackend(id.clone()),
        };
        let (disposition, diagnostic) = (
            RouteDisposition::Unsupported,
            Some(fsl_analyze::analyze::DispositionDiagnostic::new(
                cause.code(),
            )),
        );
        NegotiatedItem {
            item,
            disposition,
            diagnostic,
        }
    }

    fn analyze(
        &self,
        engines: &fsl_analyze::analyze::Engines,
        items: Vec<fsl_analyze::analyze::NegotiatedItem>,
    ) -> fsl_analyze::analyze::AnalyzeOutcome {
        use fsl_analyze::analyze::DeadlineSupply;
        use fsl_analyze::analyze::{AnalyzeLimits, AnalyzeRequest, SubjectBinding};
        fsl_analyze::analyze::analyze(
            &self.package,
            &AnalyzeRequest {
                binding: SubjectBinding {
                    universe_selectors: Vec::new(),
                    packages: &self.documents.packages,
                    snapshots: &self.documents.snapshots,
                    initial: Vec::new(),
                    universes: Vec::new(),
                },
                provision: self.extra.provision.clone(),
                items,
                certification: Default::default(),
                invocation: None,
            },
            engines,
            &AnalyzeLimits::published(DeadlineSupply::Unbounded),
            &filament_exact::Cancel::new(),
        )
        .expect("the empty binding admits")
        .into_value()
    }
}

/// The registry of `engines`' descriptors (FR-489).
fn registry_of(engines: &fsl_analyze::analyze::Engines) -> Registry {
    let mut registry = Registry::new();
    for descriptor in engines.registrations() {
        registry
            .register(descriptor.clone())
            .expect("each linked descriptor registers");
    }
    registry
}

/// EN-7's direct result over `Ctl` with `c`'s response bounded by `bound`:
/// its outcome and FR-248's settlement of it.
fn direct(bound: i64) -> (fsl_replay::ClosedFormOutcome, fsl_replay::TerminalValue) {
    use filament_checked::model::task::{Arrival, Criticality, Wcet};
    use fsl_engine_zone::task_admission::schedule::{
        subject as admit_schedule_subject, task_set as admit_task_set,
    };
    use fsl_replay::{ClosedFormTask, QualifiedName};
    let root = crate::route::TestRoot::new();
    let ctx = root.exec();
    let n = |value: i64| fixture_rational(value, 1);
    let id = fixture_identifier;
    let task = |name: &str, wcet: i64, period: i64, priority: u64| ClosedFormTask {
        name: id(name),
        arrival: Arrival::Periodic { period: n(period) },
        deadline: n(period),
        wcet: Wcet::Single(n(wcet)),
        priority: Some(priority),
        criticality: Criticality::Lo,
        jitter: n(0),
        blocking: n(0),
    };
    let set = admit_task_set(
        QualifiedName::new(vec![id("Ctl")]).expect("one segment"),
        vec![task("a", 1, 4, 1), task("b", 2, 6, 2), task("c", 5, 12, 3)],
        ctx.route(),
    )
    .expect("an admitted task set");
    let subject = admit_schedule_subject(
        set,
        fsl_replay::ClosedFormScheduleClaim::Response {
            task: id("c"),
            bound: n(bound),
        },
        ctx.route(),
    )
    .expect("an admitted claim");
    let outcome = fsl_analyze::schedulability::analyze(
        &subject,
        &fsl_analyze::schedulability::ScheduleLimits::default(),
        ctx.route(),
    );
    let value = crate::schedule_source::checked_schedule(&subject)
        .settle(outcome, &ctx)
        .expect("the checked settlement fits fixture bounds")
        .into_parts()
        .0;
    let outcome = fsl_analyze::schedulability::analyze(
        &subject,
        &fsl_analyze::schedulability::ScheduleLimits::default(),
        ctx.route(),
    );
    (outcome, value)
}

/// FR-620-AC-8, FR-281-AC-23, FR-489-AC-5: `Engines::fsl()` registers EN-7
/// under `en-7`, advertising `schedulability` in the `unbounded` mode.
#[test]
#[trace("TC-1580", "FR-620-AC-8")]
#[trace("TC-1580", "FR-281-AC-23")]
#[trace("TC-1272", "FR-489-AC-5")]
fn schedulability_is_registered() {
    let engines = fsl_analyze::analyze::Engines::fsl().expect("the engines register");
    let en7 = engines
        .registrations()
        .find(|descriptor| descriptor.id().as_str() == manifest::BACKEND_ID)
        .expect("Engines::fsl() registers en-7");
    assert_eq!(
        en7.advertises().collect::<Vec<_>>(),
        [(Capability::Schedulability, fsl_route::Mode::Unbounded)]
    );
    let mut schedulability: Vec<_> = engines
        .registrations()
        .filter(|descriptor| {
            descriptor
                .advertises()
                .any(|(kind, _)| kind == Capability::Schedulability)
        })
        .map(|descriptor| descriptor.id().as_str())
        .collect();
    schedulability.sort_unstable();
    assert_eq!(schedulability, ["en-6", "en-7"]);
    let unbounded: Vec<_> = engines
        .registrations()
        .filter(|descriptor| {
            descriptor
                .advertises()
                .any(|pair| pair == (Capability::Schedulability, fsl_route::Mode::Unbounded))
        })
        .map(|descriptor| descriptor.id().as_str())
        .collect();
    assert_eq!(
        unbounded,
        ["en-7"],
        "only en-7 serves unbounded schedulability"
    );
}

/// FR-281-AC-23, FR-633-AC-2: a response claim routed through the registry
/// of `Engines::fsl()` runs on EN-7 and settles as EN-7 called directly does:
/// `proved` at the fixpoint 12 and `refuted` at 11, with the same evidence.
#[test]
#[trace("TC-1580", "FR-281-AC-23")]
#[trace("TC-1593", "FR-633-AC-2")]
fn registry_route_matches_direct_call() {
    use fsl_foundation::RequestIndex;
    let world = World::new();
    let engines = fsl_analyze::analyze::Engines::fsl().expect("the engines register");
    let registry = registry_of(&engines);
    let items = vec![
        world.routed(&registry, 0, "Twelve"),
        world.routed(&registry, 1, "Eleven"),
    ];
    for item in &items {
        assert_eq!(
            item.disposition,
            fsl_route::routing::RouteDisposition::Supported(fsl_route::Candidate::new(
                fsl_foundation::BackendId::new("en-7")
            ))
        );
    }
    let outcome = world.analyze(&engines, items);
    for (index, bound, proved) in [(0, 12, true), (1, 11, false)] {
        let (direct_outcome, direct_value) = direct(bound);
        let record = &outcome.records[index];
        if proved {
            assert!(
                matches!(
                    (&direct_value, record.value()),
                    (
                        fsl_replay::TerminalValue::Proved {
                            basis: fsl_replay::ProofBasis::ClosedForm {
                                analysis: fsl_replay::ClosedFormAnalysis::FixedPriorityRta
                            },
                            certification: fsl_replay::Certification::Certified,
                        },
                        fsl_replay::TerminalValue::Proved {
                            basis: fsl_replay::ProofBasis::ClosedForm {
                                analysis: fsl_replay::ClosedFormAnalysis::FixedPriorityRta
                            },
                            certification: fsl_replay::Certification::Certified,
                        }
                    )
                ),
                "bound {bound}"
            );
        } else {
            assert!(
                matches!(
                    (&direct_value, record.value()),
                    (
                        fsl_replay::TerminalValue::Refuted,
                        fsl_replay::TerminalValue::Refuted
                    )
                ),
                "bound {bound}"
            );
        }
        assert_eq!(
            matches!(record.value(), fsl_replay::TerminalValue::Proved { .. }),
            proved,
            "bound {bound}"
        );
        assert_eq!(
            matches!(record.value(), fsl_replay::TerminalValue::Refuted),
            !proved,
            "bound {bound}"
        );
        assert_eq!(record.backend().map(|id| id.as_str()), Some("en-7"));
        match (
            outcome.closed_form.get(&RequestIndex::new(index)),
            &direct_outcome,
        ) {
            (
                Some(fsl_replay::ClosedFormOutcome::Schedulable(actual)),
                fsl_replay::ClosedFormOutcome::Schedulable(expected),
            ) => assert_eq!(actual, expected, "bound {bound}: EN-7's evidence"),
            (
                Some(fsl_replay::ClosedFormOutcome::Miss(actual)),
                fsl_replay::ClosedFormOutcome::Miss(expected),
            ) => assert_eq!(actual, expected, "bound {bound}: EN-7's evidence"),
            _ => panic!("bound {bound}: the routed evidence is EN-7's"),
        }
    }
    let fsl_replay::ClosedFormOutcome::Miss(fsl_replay::MissEvidence::FixedPriority {
        task,
        iterates,
        ..
    }) = &outcome.closed_form[&RequestIndex::new(1)]
    else {
        panic!("a fixed-priority miss: {:?}", outcome.closed_form);
    };
    assert_eq!(task.as_str(), "c");
    assert_eq!(
        iterates.last(),
        Some(&fixture_rational(12, 1)),
        "the last iterate, 12, exceeds the bound 11"
    );
}

/// FR-281 rule 4, FR-633 "Refusals": without EN-7 the registry computes no
/// candidate for a schedulability claim, so it settles `unsupported` with the
/// typed no-engine refusal, and an item still dispositioned to `en-7`
/// settles `invalid-request` `unknown-backend` without running.
#[test]
#[trace("TC-1580", "FR-281-AC-23")]
fn without_en7_a_schedulability_claim_has_no_engine() {
    let world = World::new();
    let mut without = fsl_analyze::analyze::Engines::default();
    for engine in [
        fsl_analyze::analyze::Engine::model_check(),
        fsl_analyze::analyze::Engine::statistical(),
        fsl_analyze::analyze::Engine::exact_probabilistic(),
        fsl_analyze::analyze::Engine::zone_check(),
        fsl_analyze::analyze::Engine::value_check(),
        fsl_analyze::analyze::Engine::contract_check(),
        fsl_analyze::analyze::Engine::protocol_analysis(),
    ] {
        without
            .with(engine.expect("the engine registers"))
            .expect("distinct backends");
    }
    let unrouted = world.routed(&registry_of(&without), 0, "Twelve");
    assert_eq!(
        unrouted.disposition,
        fsl_route::routing::RouteDisposition::Unsupported
    );
    let full = fsl_analyze::analyze::Engines::fsl().expect("the engines register");
    let routed = world.routed(&registry_of(&full), 1, "Twelve");
    let outcome = world.analyze(&without, vec![unrouted, routed]);
    let unsupported = &outcome.records[0];
    assert!(
        matches!(
            unsupported.value(),
            fsl_replay::TerminalValue::Unsupported(_)
        ),
        "{unsupported:?}"
    );
    assert_eq!(
        unsupported.diagnostic().map(|code| code.cause()),
        Some("unsupported-requested-capability")
    );
    let unknown = &outcome.records[1];
    assert!(
        matches!(unknown.value(), fsl_replay::TerminalValue::Declined { .. }),
        "{unknown:?}"
    );
    assert_eq!(
        unknown.diagnostic().map(|code| code.cause()),
        Some("unknown-backend")
    );
    assert!(outcome.closed_form.is_empty(), "no item ran on EN-7");
}

/// FR-246-AC-4: S3 writes one `schedulability` requirement record per
/// task-set claim, so FR-075's request builder routes each to EN-7.
#[test]
#[trace("TC-2961", "FR-246-AC-4")]
fn task_set_claims_have_requirement_records_that_route_to_en_7() {
    let world = World::new();
    let records = world.package.checker_record().requirements();
    let schedulability: Vec<_> = records
        .iter()
        .filter(|(_, record)| record.requirements().kind() == Capability::Schedulability)
        .collect();
    assert_eq!(schedulability.len(), 2, "one record per response claim");
    let engines = fsl_analyze::analyze::Engines::fsl().expect("the engines register");
    let items = items_from_requirements(records, &registry_of(&engines), None);
    let routed: Vec<_> = items
        .iter()
        .filter(|item| item.kind() == Capability::Schedulability)
        .collect();
    assert_eq!(routed.len(), 2);
    for item in routed {
        let CandidateOutcome::Candidates(set) = item.candidates() else {
            panic!("EN-7 is a candidate");
        };
        let ids: Vec<_> = set.candidates().iter().map(|c| c.id().as_str()).collect();
        assert_eq!(ids, [manifest::BACKEND_ID]);
    }
}

/// FR-246-AC-4: all three claim forms write one bounded, unowned
/// schedulability record at their claim occurrence; request items follow the
/// occurrence-key order, and admitted package rows reconstruct equal items.
#[test]
#[trace("TC-2961", "FR-246-AC-4")]
fn three_task_claim_records_and_package_rows_preserve_occurrence_order() {
    const SOURCE: &str = "language \"ix:native\" edition \"1-draft\";\n\
        profile t = \"filament.temporal.complete/v1\";\n\
        dimension Time;\nunit ms : Time = rational(1, 1);\n\
        taskset Ctl {\n\
        task a periodic 4 ms deadline 4 ms wcet 1 ms priority 1 lo;\n\
        task b periodic 6 ms deadline 6 ms wcet 2 ms priority 2 lo;\n\
        task c periodic 12 ms deadline 12 ms wcet 5 ms priority 3 lo;\n\
        }\n\
        schedulable CtlFp on Ctl under fixed_priority;\n\
        schedulable CtlEdf on Ctl under edf;\n\
        response R on Ctl.c <= 12 ms under fixed_priority;\n";

    let world = World::from_source(SOURCE);
    let graph = world.package.checker_record();
    let claims = graph.checked().task_sets().claims();
    assert_eq!(claims.len(), 3);
    assert_eq!(
        claims.iter().map(|claim| claim.name()).collect::<Vec<_>>(),
        ["CtlFp", "CtlEdf", "R"]
    );
    assert_eq!(
        claims
            .iter()
            .map(CheckedScheduleClaim::policy)
            .collect::<Vec<_>>(),
        [
            SchedulingPolicy::FixedPriority,
            SchedulingPolicy::Edf,
            SchedulingPolicy::FixedPriority,
        ]
    );

    let records = graph.requirements();
    let fixture = FixtureContext::new();
    let claim_occurrences = claims
        .iter()
        .map(|claim| {
            fsl_semantics::source::schedule_claim_occurrence(
                claim,
                fixture.bounds(),
                fixture.storage(),
            )
            .expect("the occurrence fits fixture bounds")
            .expect("checked claim occurrence")
        })
        .collect::<Vec<_>>();
    for occurrence in &claim_occurrences {
        let record = records
            .get(occurrence)
            .expect("each claim occurrence keys one requirement record");
        assert_eq!(record.requirements().kind(), Capability::Schedulability);
        assert_eq!(record.requirements().extent(), &ClaimExtent::Bounded);
        assert!(!record.requirements().task_product());
        assert_eq!(record.owner(), None);
        assert!(record.extent_roots().is_empty());
        assert!(record.path_condition().is_empty());
    }
    let schedulability_records = records
        .iter()
        .filter(|(_, record)| record.requirements().kind() == Capability::Schedulability)
        .collect::<Vec<_>>();
    assert_eq!(schedulability_records.len(), 3);

    let engines = fsl_analyze::analyze::Engines::fsl().expect("the engines register");
    let registry = registry_of(&engines);
    let source_items = items_from_requirements(records, &registry, None);
    assert_eq!(source_items.len(), 3);
    let mut expected_occurrences = claim_occurrences.clone();
    expected_occurrences.sort();
    assert_eq!(
        source_items
            .iter()
            .map(|item| item.occurrence().clone())
            .collect::<Vec<_>>(),
        expected_occurrences,
        "items use canonical occurrence-key order"
    );
    for (index, item) in source_items.iter().enumerate() {
        assert_eq!(item.index(), fsl_foundation::RequestIndex::new(index));
        assert_eq!(item.kind(), Capability::Schedulability);
        let CandidateOutcome::Candidates(set) = item.candidates() else {
            panic!("registered backend candidates: {:?}", item.candidates());
        };
        assert_eq!(
            set.candidates()
                .iter()
                .map(|candidate| candidate.id().as_str())
                .collect::<Vec<_>>(),
            ["en-7"]
        );
    }

    let emission = fsl_package::original_source_operation(&world.package)
        .and_then(|mut operation| {
            operation.emit(&fsl_package::EmitRequest::new(fsl_package::EmitLimits::fixture()))
        })
        .expect("the checked claims emit");
    let admitted = match filament_contract_model::read_checked_package_bounded(
        emission.package().bytes(),
        filament_contract_model::CheckedPackageReadLimits::bounded(),
        emission.evidence(),
        fixture.bounds(),
        fixture.storage(),
    ) {
        filament_contract_model::CheckedPackageDispatchResult::AdmittedV2(package) => package,
        result => panic!("the compiled package is admitted: {result:?}"),
    };
    let roots = fsl_package::schedulability_roots(&admitted, fixture.bounds(), fixture.storage())
        .expect("the admitted roots fit fixture bounds")
        .expect("the package exposes admitted claim rows");
    assert_eq!(roots.len(), 3);
    let package_records = roots
        .iter()
        .map(|root| {
            let occurrence = root.occurrence().clone();
            let source_record = records
                .get(&occurrence)
                .expect("package claim row joins its source claim occurrence");
            let claim = root.claim();
            let mut requirements =
                Requirements::new(Capability::Schedulability, ClaimExtent::Bounded);
            if claim.kind() == filament_contract_model::CheckedSchedulabilityKind::Schedulable
                && claim.release_bindings().next().is_some()
            {
                requirements = requirements.for_task_product();
            }
            RequirementRecord::model_claim(
                requirements,
                source_record.result_bound().node().clone(),
                fixture.bounds(),
                fixture.storage(),
            )
            .map(|record| (occurrence, record))
        })
        .collect::<Result<Vec<_>, _>>()
        .unwrap_or_else(|stop| std::panic::panic_any(stop));
    let package_records = RequirementMap::from_records(
        package_records,
        fixture.bounds(),
        fixture.storage(),
    )
    .unwrap_or_else(|stop| std::panic::panic_any(stop));
    let package_items = items_from_requirements(&package_records, &registry, None);
    assert_eq!(
        package_items, source_items,
        "records reconstructed from the admitted package rows produce equal request items"
    );
}

/// FR-075-AC-23 and FR-962-AC-6: rebuilding the real schedulability
/// registrations in either insertion order preserves the final candidates,
/// including the release-backed unnamed EN-7 tie resolution.
#[test]
#[trace("TC-3009", "FR-075-AC-23")]
#[trace("TC-3009", "FR-962-AC-6")]
fn schedulability_candidate_sets_ignore_registration_order() {
    let engines = fsl_analyze::analyze::Engines::fsl().expect("the engines register");
    let world = World::new();
    let fixture = FixtureContext::new();
    let claim = fsl_semantics::source::schedule_claim_occurrence(
        &world.package.checked().task_sets().claims()[0],
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("the occurrence fits fixture bounds")
    .expect("the checked claim has an occurrence");
    let descriptors = engines
        .registrations()
        .filter(|descriptor| {
            descriptor
                .advertises()
                .any(|(kind, _)| kind == Capability::Schedulability)
        })
        .cloned()
        .collect::<Vec<_>>();
    assert_eq!(
        descriptors
            .iter()
            .map(|descriptor| descriptor.id().as_str())
            .collect::<Vec<_>>(),
        ["en-6", "en-7"]
    );

    let candidate_ids = |outcome: CandidateOutcome| match outcome {
        CandidateOutcome::Candidates(set) => set
            .candidates()
            .iter()
            .map(|candidate| candidate.id().as_str().to_owned())
            .collect::<Vec<_>>(),
        CandidateOutcome::UnknownBackend(backend) => vec![format!("unknown:{}", backend.as_str())],
    };
    let mut outcomes = Vec::new();
    for reverse in [false, true] {
        let mut registry = Registry::new();
        let ordered = if reverse {
            descriptors.iter().rev().collect::<Vec<_>>()
        } else {
            descriptors.iter().collect::<Vec<_>>()
        };
        for descriptor in ordered {
            registry
                .register(descriptor.clone())
                .expect("the engine descriptors register");
        }

        let ordinary = Requirements::new(Capability::Schedulability, ClaimExtent::Bounded);
        let backed = ordinary.clone().for_task_product();
        let ordinary_all = fsl_route::request::requirement_candidates(&ordinary, &registry, None);
        let ordinary_named = fsl_route::request::requirement_candidates(
            &ordinary,
            &registry,
            Some(&fsl_foundation::BackendId::new("en-6")),
        );
        let backed_all = fsl_route::request::requirement_candidates(&backed, &registry, None);
        let backed_all_ids = candidate_ids(backed_all.clone());
        let backed_unnamed_final = fsl_analyze::tie_rule::resolve_tie(
            &world.package,
            &claim,
            Capability::Schedulability,
            None,
            false,
            backed_all,
            &fixture.exec(),
        )
        .expect("tie resolution fits fixture bounds");
        let CandidateOutcome::Candidates(final_set) = &backed_unnamed_final else {
            panic!("the backed unnamed item has a candidate: {backed_unnamed_final:?}");
        };
        assert_eq!(
            final_set.candidates().len(),
            1,
            "FR-962 leaves one backend, so negotiation is not ambiguous"
        );
        assert_eq!(final_set.candidates()[0].id().as_str(), "en-7");
        let backed_named = fsl_route::request::requirement_candidates(
            &backed,
            &registry,
            Some(&fsl_foundation::BackendId::new("en-6")),
        );
        let backed_named_final = fsl_analyze::tie_rule::resolve_tie(
            &world.package,
            &claim,
            Capability::Schedulability,
            Some(&fsl_foundation::BackendId::new("en-6")),
            false,
            backed_named,
            &fixture.exec(),
        )
        .expect("tie resolution fits fixture bounds");
        outcomes.push((
            candidate_ids(ordinary_all),
            candidate_ids(ordinary_named),
            backed_all_ids,
            candidate_ids(backed_unnamed_final),
            candidate_ids(backed_named_final),
        ));
    }
    let expected = (
        vec!["en-7".to_owned()],
        Vec::new(),
        vec!["en-6".to_owned(), "en-7".to_owned()],
        vec!["en-7".to_owned()],
        vec!["en-6".to_owned()],
    );
    assert_eq!(outcomes, [expected.clone(), expected]);
}

/// FR-246-AC-4: a claim over a zero-period task set is refused during S3, so
/// no checked graph or schedulability requirement record can be emitted.
#[test]
#[trace("TC-2961", "FR-246-AC-4")]
fn zero_period_task_set_claim_is_omitted_from_checked_requirements() {
    const SOURCE: &str = "language \"ix:native\" edition \"1-draft\";\n\
        profile t = \"filament.temporal.complete/v1\";\n\
        dimension Time;\nunit ms : Time = rational(1, 1);\n\
        taskset Empty {\n\
        task a periodic 0 ms deadline 4 ms wcet 1 ms priority 1 lo;\n\
        }\n\
        schedulable EmptyFp on Empty under fixed_priority;\n\
        response EmptyResponse on Empty.a <= 4 ms under fixed_priority;\n";

    let Err(refusals) = checked_graph(SOURCE) else {
        panic!("an invalid zero-period task set must not produce a checked graph");
    };
    assert_eq!(refusals.len(), 1, "{refusals:?}");
    let refusal = &refusals[0];
    assert_eq!(
        refusal.cause.code(),
        fsl_foundation::diagnostic::Code::InvalidTimedModel
    );
    let fsl_semantics::check::CheckCause::Temporal(cause) = refusal.cause.as_ref() else {
        panic!("period zero is a temporal refusal: {refusal:?}");
    };
    assert_eq!(cause.tag(), "invalid-task-set");
    let fsl_semantics::check::TemporalCause::InvalidTaskSet {
        task_set,
        tasks,
        defect,
        ..
    } = cause.as_ref()
    else {
        panic!("period zero is a task-set refusal: {refusal:?}");
    };
    assert_eq!(task_set, "Empty");
    assert_eq!(tasks, &["a".to_owned()]);
    assert_eq!(
        defect,
        &fsl_semantics::check::TaskSetDefect::NotPositive(
            fsl_semantics::check::TaskTimeMember::Period
        )
    );
}

/// ADR-026 §12's `Ctl` with the third WCET 6, which misses under both
/// policies, and its two schedulability claims.
const CTL_MISSES: &str = "language \"ix:native\" edition \"1-draft\";\n\
     profile t = \"filament.temporal.complete/v1\";\n\
     dimension Time;\nunit ms : Time = rational(1, 1);\n\
     taskset Ctl {\n\
     task a periodic 4 ms deadline 4 ms wcet 1 ms priority 1 lo;\n\
     task b periodic 6 ms deadline 6 ms wcet 2 ms priority 2 lo;\n\
     task c periodic 12 ms deadline 12 ms wcet 6 ms priority 3 lo;\n\
     }\n\
     schedulable CtlFp on Ctl under fixed_priority;\n\
     schedulable CtlEdf on Ctl under edf;\n";

fn rational(numerator: i64, denominator: i64) -> serde_json::Value {
    serde_json::json!({"type": "rational", "numerator": numerator.to_string(),
        "denominator": denominator.to_string()})
}

/// FR-621-AC-13, FSpec FR-419-AC-13: a refuted EN-7 item carries its miss as
/// the FSpec FR-419 `schedulability-miss` counterexample, with no replay.
#[test]
#[trace("TC-2960", "FR-621-AC-13")]
#[trace("FSpec-TC-2006", "FSpec-FR-419-AC-13")]
fn a_refuted_schedulability_item_carries_its_miss_as_its_counterexample() {
    use serde_json::json;
    let ws = crate::analyze_cli_support::Workspace::new("schedulability-miss");
    let request = crate::analyze_cli_support::request_over(
        &ws,
        CTL_MISSES,
        &crate::counter::document(false),
        &[],
        json!({"items": [{"claim": "CtlFp"}, {"claim": "CtlEdf"}]}),
    );
    let run = crate::analyze_cli_support::analyze(&request);
    assert_eq!(run.exit, 10, "{}", run.document());
    let fp = run.item(0);
    assert_eq!(crate::analyze_cli_support::label(&fp), "refuted", "{fp}");
    assert!(fp.get("replay").is_none(), "{fp}");
    let miss = &fp["counterexample"]["counterexample"];
    assert_eq!(miss["type"], "schedulability-miss", "{fp}");
    assert_eq!(miss["analysis"], "fixed-priority", "{fp}");
    assert_eq!(miss["unit"], "ms", "{fp}");
    assert_eq!(
        miss["miss"],
        json!({"kind": "response", "task": "c", "job": "0",
            "iterates": [rational(6, 1), rational(10, 1), rational(13, 1)],
            "response": rational(13, 1), "bound": rational(12, 1)}),
        "{fp}"
    );
    let edf = run.item(1);
    assert_eq!(
        edf["counterexample"]["counterexample"]["miss"],
        json!({"kind": "utilization", "utilization": rational(13, 12)}),
        "{edf}"
    );
    assert_eq!(run.document()["last_stage"], "S7", "{}", run.document());
}
