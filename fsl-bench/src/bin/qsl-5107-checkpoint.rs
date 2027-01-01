// SPDX-License-Identifier: AGPL-3.0-or-later
//! Public Analyze command path for the ordered explorer checkpoint.
//! The request selects an empty registry and registers plain EN-1.

use std::path::Path;

use filament_exact::{Bounds, Cancel, Stop, StorageBudget};
use fsl_analyze::analyze::document::Negotiate;
use fsl_analyze::analyze::{ClaimItem, DispositionDiagnostic, Engine};
use fsl_analyze::provider::{EngineSet, ProviderOptions};
use fsl_command::command::{analyze_with_providers_and_limits, CommandLimits, RunLimits};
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
    let mut limits = CommandLimits::analyze();
    limits.set(Setting::EvaluationDeadlineMs, 600_000)?;
    let options = ProviderOptions {
        engine_set: EngineSet::Empty,
        ..ProviderOptions::default()
    };
    let en1 = Engine::model_check()?;
    let run = || {
        analyze_with_providers_and_limits(
            Path::new(&request),
            RunLimits::default(),
            &limits,
            &mut ExplicitOnly,
            vec![en1],
            &options,
            &Cancel::new(),
        )
    };
    #[cfg(feature = "engine-probe")]
    let (result, counts) = fsl_engine_explicit::model_check::probe_ordered_discovery(run);
    #[cfg(not(feature = "engine-probe"))]
    let result = run();
    let result = result?;
    let exit_code = result.exit_code;
    let (document, _) = result.into_document_and_sources();
    serde_json::to_writer(std::io::stdout().lock(), &document)?;
    println!();
    if exit_code != 0 {
        return Err(format!("the public Analyze command exited with code {exit_code}").into());
    }
    #[cfg(feature = "engine-probe")]
    {
        let counts = counts.ok_or("ordered discovery did not complete through Analyze")?;
        if counts.scalar_specialized {
            return Err("ordered discovery selected a scalar provider".into());
        }
        eprintln!(
            "ordered-discovery scalar=off induction=off workers=1 states={} positions={} transitions={}",
            counts.states, counts.positions, counts.transitions,
        );
        if (counts.states, counts.positions, counts.transitions) != (539_634, 21_585_360, 4_844_412)
        {
            return Err("the completed run did not match the Commit n=12 counts".into());
        }
    }
    Ok(())
}

#[cfg(all(test, feature = "engine-probe"))]
mod tests {
    use super::*;
    use fsl_bench::field_fixture::{fixture, Family, Variant};
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-1097-AC-7", "FR-1097-AC-9", "FR-126-AC-26")]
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

        let (result, counts) = fsl_engine_explicit::model_check::probe_ordered_discovery(|| {
            analyze_with_providers_and_limits(
                &request,
                RunLimits::default(),
                &CommandLimits::analyze(),
                &mut ExplicitOnly,
                vec![Engine::model_check().unwrap()],
                &ProviderOptions {
                    engine_set: EngineSet::Empty,
                    ..ProviderOptions::default()
                },
                &Cancel::new(),
            )
        });
        let result = result.unwrap();
        assert_eq!(result.exit_code, 0, "{:?}", result.value);
        let counts = counts.expect("ordered discovery completed");
        assert!(
            counts.scalar_specialized,
            "the fixture must exercise the scalar producer"
        );
        assert_eq!(
            (counts.states, counts.positions, counts.transitions),
            (18, 180, 44)
        );
    }
}
