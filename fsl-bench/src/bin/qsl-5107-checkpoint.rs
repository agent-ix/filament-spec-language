// SPDX-License-Identifier: AGPL-3.0-or-later
//! Public Analyze command path for the ordered explorer checkpoint.

use std::path::Path;

use filament_exact::{Bounds, Cancel, Stop, StorageBudget};
use fsl_analyze::analyze::document::Negotiate;
use fsl_analyze::analyze::{ClaimItem, DispositionDiagnostic};
use fsl_command::command::{analyze_with_limits, CommandLimits, RunLimits};
use fsl_foundation::Setting;
use fsl_route::{routing::RouteDisposition, CandidateOutcome};

struct Linked;

impl Negotiate for Linked {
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
    let run = || {
        analyze_with_limits(
            Path::new(&request),
            RunLimits::default(),
            &limits,
            &mut Linked,
            &Cancel::new(),
        )
    };
    #[cfg(feature = "engine-probe")]
    let (result, counts) = fsl_engine_explicit::model_check::probe_ordered_discovery(run);
    #[cfg(not(feature = "engine-probe"))]
    let result = run();
    let result = result?;
    #[cfg(feature = "engine-probe")]
    if let Some(counts) = counts {
        eprintln!(
            "ordered-discovery states={} positions={} transitions={}",
            counts.states, counts.positions, counts.transitions,
        );
    }
    let (document, _) = result.into_document_and_sources();
    serde_json::to_writer(std::io::stdout().lock(), &document)?;
    println!();
    Ok(())
}
