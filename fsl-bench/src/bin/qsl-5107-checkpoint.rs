// SPDX-License-Identifier: AGPL-3.0-or-later
//! Public Analyze command path for the ordered explorer checkpoint.
//! The request selects an empty registry and registers plain EN-1.

use std::path::Path;

use filament_exact::{Bounds, Cancel, Stop, StorageBudget};
use fsl_analyze::analyze::document::Negotiate;
use fsl_analyze::analyze::{ClaimItem, DispositionDiagnostic, Engine};
use fsl_analyze::provider::{EngineSet, ProviderOptions};
#[cfg(not(feature = "engine-probe"))]
use fsl_command::command::analyze_with_providers_and_limits;
use fsl_command::command::{CommandLimits, RunLimits};
use fsl_foundation::Setting;
use fsl_route::{routing::RouteDisposition, CandidateOutcome};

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

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = std::env::args_os().skip(1);
    let request = args.next().ok_or("expected the native analyze request")?;
    let force_generic = match args.next() {
        None => false,
        Some(option) if option == "--generic-fixed-stride" && args.next().is_none() => true,
        Some(_) => {
            return Err("expected only --generic-fixed-stride after the request path".into())
        }
    };
    let mut limits = CommandLimits::analyze();
    limits.set(Setting::EvaluationDeadlineMs, 600_000)?;
    #[cfg(feature = "engine-probe")]
    let (result, observation) = observe_checkpoint(Path::new(&request), &limits, force_generic)?;
    #[cfg(not(feature = "engine-probe"))]
    let result = {
        if force_generic {
            return Err("--generic-fixed-stride requires the engine-probe feature".into());
        }
        analyze_with_providers_and_limits(
            Path::new(&request),
            RunLimits::default(),
            &limits,
            &mut ExplicitOnly,
            vec![Engine::model_check()?],
            &ProviderOptions {
                engine_set: EngineSet::Empty,
                ..ProviderOptions::default()
            },
            &Cancel::new(),
        )?
    };
    let exit_code = result.exit_code;
    let (document, _) = result.into_document_and_sources();
    serde_json::to_writer(std::io::stdout().lock(), &document)?;
    println!();
    if exit_code != 0 {
        return Err(format!("the public Analyze command exited with code {exit_code}").into());
    }
    #[cfg(feature = "engine-probe")]
    {
        let (class, counts) =
            observation.ok_or("ordered discovery did not complete through Analyze")?;
        if !counts.completed {
            return Err("the ordered discovery receipt is incomplete".into());
        }
        if force_generic
            && (counts.scalar_specialized
                || (counts.direct, counts.staged) != (Some(false), Some(true)))
        {
            return Err("ordered discovery did not use generic staged delivery".into());
        }
        eprintln!(
            "{}",
            serde_json::json!({
                "request_index": 0,
                "backend": "en-1",
                "execution_class": class,
                "induction": false,
                "ordered_discovery": counts,
            })
        );
        if (counts.states, counts.positions, counts.transitions)
            != (Some(539_634), Some(21_585_360), Some(4_844_412))
        {
            return Err("the completed run did not match the Commit n=12 counts".into());
        }
    }
    Ok(())
}

#[cfg(feature = "engine-probe")]
type CheckpointObservation = (
    &'static str,
    fsl_engine_explicit::model_check::OrderedDiscoveryCounts,
);

#[cfg(feature = "engine-probe")]
fn observe_checkpoint(
    path: &Path,
    limits: &CommandLimits,
    force_generic: bool,
) -> Result<
    (
        fsl_command::command::RunResult,
        Option<CheckpointObservation>,
    ),
    Box<dyn std::error::Error>,
> {
    use fsl_analyze::analyze::{AnalyzeRouteStage, ExecutedRouteClass};
    use fsl_command::command::analyze_with_providers_and_limits_observing_routes;
    use fsl_engine_explicit::model_check::with_generic_fixed_stride;

    let mut observation = None;
    let en1 = Engine::model_check()?;
    let execute = || {
        analyze_with_providers_and_limits_observing_routes(
            path,
            RunLimits::default(),
            limits,
            &mut ExplicitOnly,
            vec![en1],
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
                    observation = receipt.execution_class.zip(receipt.ordered_discovery).map(
                        |(class, counts)| {
                            let class = match class {
                                ExecutedRouteClass::General => "general",
                                ExecutedRouteClass::Compiled => "compiled",
                                ExecutedRouteClass::Mixed => "mixed",
                            };
                            (class, counts)
                        },
                    );
                }
            }),
            None,
        )
    };
    let result = if force_generic {
        with_generic_fixed_stride(0, execute)
    } else {
        execute()
    }?;
    Ok((result, observation))
}

#[cfg(all(test, feature = "engine-probe"))]
mod tests {
    use super::*;
    use fsl_bench::field_fixture::{fixture, Family, Variant};
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-1070-AC-17", "FR-1097-AC-7", "FR-1097-AC-9", "FR-127-AC-23")]
    fn small_commit_completes_through_ordered_row_discovery() {
        let directory = tempfile::tempdir().unwrap();
        let dir = directory.path();
        let model = fixture(Family::TwoPhaseCommit, 2, Variant::Split);
        std::fs::write(dir.join("commit.fsl"), model.unit()).unwrap();
        std::fs::write(dir.join("commit-model.json"), model.document()).unwrap();
        std::fs::write(dir.join("initial.json"), model.snapshot()).unwrap();
        let request = dir.join("analyze-ordered.json");
        std::fs::write(
            &request,
            include_str!("../../models/qsl-1907/requests/commit-12/analyze-ordered.json"),
        )
        .unwrap();

        use fsl_engine_explicit::model_check::{OrderedDiscoveryProduct, OrderedDiscoveryStorage};
        let mut row_bits = None;
        for force_generic in [true, false] {
            let (result, observation) =
                observe_checkpoint(&request, &CommandLimits::analyze(), force_generic).unwrap();
            assert_eq!(result.exit_code, 0, "{:?}", result.value);
            let (class, counts) = observation.expect("ordered discovery completed");
            assert!(counts.completed);
            assert_eq!(class, "compiled");
            assert_eq!(counts.scalar_specialized, !force_generic);
            assert_eq!(counts.product, OrderedDiscoveryProduct::ModelRow);
            assert_eq!(counts.storage, OrderedDiscoveryStorage::Memory);
            assert_eq!(counts.workers, 1);
            assert_eq!(counts.row_stride_bytes, 8);
            assert!((1..=64).contains(&counts.row_bits));
            if let Some(previous) = row_bits.replace(counts.row_bits) {
                assert_eq!(counts.row_bits, previous);
            }
            assert!(counts.direct == Some(true) || counts.staged == Some(true));
            if force_generic {
                assert_eq!((counts.direct, counts.staged), (Some(false), Some(true)));
            }
            assert_eq!(
                (counts.states, counts.positions, counts.transitions),
                (Some(18), Some(180), Some(44))
            );
        }
    }
}
