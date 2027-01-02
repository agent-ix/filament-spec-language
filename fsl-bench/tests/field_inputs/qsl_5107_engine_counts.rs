// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg(feature = "engine-probe")]
//! Public Analyze regressions for the shared ordinary safety engine.

use std::path::{Path, PathBuf};

use filament_exact::{Bounds, Cancel, Stop, StorageBudget};
use fsl_analyze::analyze::document::Negotiate;
use fsl_analyze::analyze::{
    AnalyzeRouteStage, ClaimItem, DispositionDiagnostic, Engine, ExecutedRouteClass,
};
use fsl_analyze::provider::{EngineSet, ProviderOptions};
use fsl_bench::field_fixture::{fixture_with_property, Family, Variant};
use fsl_command::command::{CommandLimits, RunLimits};
use fsl_engine_explicit::model_check::{with_generic_fixed_stride, OrderedDiscoveryCounts};
use fsl_foundation::Setting;
use fsl_route::{routing::RouteDisposition, CandidateOutcome};
use ix_trace_rs::trace;
use serde_json::json;

struct ExplicitOnly;

impl Negotiate for ExplicitOnly {
    fn negotiate(
        &mut self,
        _item: &ClaimItem,
        candidates: &CandidateOutcome,
        _bounds: &Bounds,
        _storage: &StorageBudget,
        _cancel: &Cancel,
    ) -> Result<(RouteDisposition, Option<DispositionDiagnostic>), Stop> {
        let route = match candidates {
            CandidateOutcome::Candidates(candidates) => candidates
                .candidates()
                .iter()
                .find(|candidate| candidate.id().as_str() == "en-1")
                .map(|candidate| RouteDisposition::Supported(candidate.clone()))
                .unwrap_or(RouteDisposition::Unsupported),
            _ => RouteDisposition::Unsupported,
        };
        Ok((route, None))
    }
}

#[derive(Clone, Copy)]
struct SafetyCase {
    name: &'static str,
    family: Family,
    size: usize,
    claim: &'static str,
    states: u64,
    transitions: u64,
}

const COMMIT_12: SafetyCase = SafetyCase {
    name: "commit-12",
    family: Family::TwoPhaseCommit,
    size: 12,
    claim: "TypeSafety",
    states: 539_634,
    transitions: 4_844_412,
};

const COMMIT_14: SafetyCase = SafetyCase {
    name: "commit-14",
    family: Family::TwoPhaseCommit,
    size: 14,
    claim: "TypeSafety",
    states: 4_815_738,
    transitions: 49_702_544,
};

const MUTEX_7: SafetyCase = SafetyCase {
    name: "mutex-7",
    family: Family::Mutex,
    size: 7,
    claim: "MutualExclusion",
    states: 576,
    transitions: 3_264,
};

fn request_for(case: SafetyCase, directory: &Path) -> PathBuf {
    std::fs::create_dir_all(directory).unwrap();
    let property = (case.family == Family::Mutex).then(|| {
        let expression = (0..case.size)
            .flat_map(|left| ((left + 1)..case.size).map(move |right| (left, right)))
            .map(|(left, right)| {
                format!("(self.participant{left} != 2 or self.participant{right} != 2)")
            })
            .collect::<Vec<_>>()
            .join(" and ");
        ("MutualExclusion", expression)
    });
    let property_ref = property
        .as_ref()
        .map(|(name, expression)| (*name, expression.as_str()));
    let model = fixture_with_property(case.family, case.size, Variant::Split, property_ref);
    std::fs::write(directory.join("model.json"), model.document()).unwrap();
    std::fs::write(directory.join("program.fsl"), model.unit()).unwrap();
    std::fs::write(directory.join("initial.json"), model.snapshot()).unwrap();

    let source = |file: &str, document: &str, identity: String| {
        json!({
            "authority": "bench",
            "document": document,
            "file": file,
            "formal_revision": 1,
            "identity": identity,
        })
    };
    let request = json!({
        "format": "native-analyze/1",
        "request": {
            "documents": [{"file": "initial.json"}],
            "engine_set": "empty",
            "items": [{"claim": case.claim}],
            "models": [{
                "format": "semantic-ir/2.0.0",
                "source": source("model.json", "SafetyDomain", format!("{}-domain", case.name)),
            }],
            "program": {
                "source": source("program.fsl", "Safety", format!("{}-safety", case.name)),
            },
        },
    });
    let path = directory.join("analyze.json");
    std::fs::write(&path, serde_json::to_vec(&request).unwrap()).unwrap();
    path
}

fn run(case: SafetyCase, generic: bool) -> (ExecutedRouteClass, OrderedDiscoveryCounts) {
    let directory = tempfile::tempdir().unwrap();
    let request = request_for(case, directory.path());
    let mut limits = CommandLimits::analyze();
    limits.set(Setting::EvaluationDeadlineMs, 600_000).unwrap();
    let mut observation = None;
    let mut execute = || {
        fsl_command::command::analyze_with_providers_and_limits_observing_routes(
            &request,
            RunLimits::default(),
            &limits,
            &mut ExplicitOnly,
            vec![Engine::model_check().unwrap()],
            &ProviderOptions {
                engine_set: EngineSet::Empty,
                ..ProviderOptions::default()
            },
            &Cancel::new(),
            Some(&mut |receipt| {
                if receipt.request_index.get() == 0
                    && receipt
                        .backend
                        .is_some_and(|backend| backend.as_str() == "en-1")
                    && matches!(
                        receipt.stage,
                        AnalyzeRouteStage::NativeReturned { refused: false }
                    )
                {
                    observation = receipt.execution_class.zip(receipt.ordered_discovery);
                }
            }),
            None,
        )
    };
    let result = if generic {
        with_generic_fixed_stride(0, execute)
    } else {
        execute()
    }
    .unwrap();
    assert_eq!(result.exit_code, 0, "{}", case.name);
    observation.unwrap_or_else(|| panic!("{} did not report ordered discovery", case.name))
}

fn assert_counts(case: SafetyCase, counts: OrderedDiscoveryCounts) {
    assert!(counts.completed, "{} did not close its store", case.name);
    assert_eq!(counts.states, Some(case.states), "{} states", case.name);
    assert_eq!(
        counts.transitions,
        Some(case.transitions),
        "{} transitions",
        case.name
    );
    assert_eq!(counts.workers, 1, "{} workers", case.name);
    assert_eq!(
        counts.product,
        fsl_engine_explicit::model_check::OrderedDiscoveryProduct::ModelRow
    );
    assert_eq!(
        counts.storage,
        fsl_engine_explicit::model_check::OrderedDiscoveryStorage::Memory
    );
}

#[test]
#[trace("FR-1097-AC-25", "FR-127-AC-23")]
fn commit_12_generic_staged_route_is_exact_and_not_scalar_specialized() {
    let (class, counts) = run(COMMIT_12, true);
    assert_counts(COMMIT_12, counts);
    assert!(!counts.scalar_specialized);
    // QSL-5107 Done-when 1 acceptance check: the ordinary invariant must be
    // observable on the exact interpreted route. This public command path
    // currently reports Compiled because it always installs a native compiler.
    assert_eq!(class, ExecutedRouteClass::General);
    assert_eq!((counts.direct, counts.staged), (Some(false), Some(true)));
}

#[test]
#[trace("FR-1097-AC-25", "FR-127-AC-23")]
fn commit_12_engine_run_has_exact_counts() {
    let (_, counts) = run(COMMIT_12, false);
    assert_counts(COMMIT_12, counts);
}

#[test]
#[trace("FR-1097-AC-25", "FR-127-AC-23")]
fn commit_14_engine_run_has_exact_counts() {
    let (_, counts) = run(COMMIT_14, false);
    assert_counts(COMMIT_14, counts);
}

#[test]
#[trace("FR-1097-AC-25", "FR-127-AC-23")]
fn mutex_7_mutual_exclusion_engine_run_has_exact_counts() {
    let (_, counts) = run(MUTEX_7, false);
    assert_counts(MUTEX_7, counts);
}
