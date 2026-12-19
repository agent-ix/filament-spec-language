// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-356-AC-9 (TC-902): the statistical window route reads a deep timed
//! formula on a dense idle tail through its public entry on a 512 KiB stack.
//!
//! Public entry: `fsl_analyze::statistical::check_statistical` over the
//! probabilistic claim of a timed model checked from source. The claim's
//! event is a right-nested `or` chain of `DEPTH` `eventually` operators
//! with six distinct interval bounds (seven cut points inside the window,
//! past the twelve pieces the completion search enumerates), ending in one
//! `eventually` over a state formula, an `or` chain of `DEPTH` atoms. After
//! `send` the run idles, so the formula is read over a dense idle tail:
//! `invariant_dense_tail_value` walks the chain (`TailInvariant`), reads the
//! state formula (`IdleState::value`), and the reference evaluator then reads
//! the formula over the sampled positions.
//!
//! The depth is 200, not 100,000. The cost is the route's own, not the
//! walks': the reference evaluator reads every operator of the chain at each
//! position of each of the run's samples, and the checker and the CST cost
//! more than linear in the nesting; at 100,000 the test ran over nine minutes
//! without finishing, at 2,000 it takes 23 s. 200 is past what the recursive
//! reads survive: with the bodies `IdleState::value` and `TailInvariant`
//! replaced (`value_recursive` and `invariant_recursive`, the oracles in
//! `idle_tail_tests`) the test aborts with a stack overflow at depths 60,
//! 150, 300, 500, 1,000 and 2,000 on a 512 KiB stack in the debug profile,
//! and passes at 20.

use filament_exact::Cancel;
use fsl_analyze::statistical::{check_statistical, StatisticalRequest};
use fsl_eval::model_subject::ModelSubject;
use fsl_eval::simulation::model::{
    ExpansionLimits, ModelCheckInput, ModelSimulationRequest, PopulationUniverse,
};
use fsl_model_intake::package_input;
use fsl_replay::statistical::{
    Decision, StatisticalLimits, StatisticalMethod, StatisticalOutcome, TimedSampling,
};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::observation::{document_reference, DocumentRef, ObservationLimits};
use ix_trace_rs::trace;
use serde_json::json;

use crate::stack_safe_support::{deep_unit, on_small_stack};
use crate::timed_world::{document, unit_text, DENSE, METER, PACKAGE};

/// Operators in the chain and atoms in the state formula (see the module
/// comment for why 200).
const DEPTH: usize = 200;

/// `eventually[3 ms, u ms] holds(c.phase = 0)` for the uppers 4 to 9, in turn.
fn rising(level: usize) -> String {
    format!("eventually[3 ms, {} ms] holds(c.phase = 0)", 4 + level % 6)
}

fn deep_event() -> String {
    let mut event = String::new();
    for level in 0..DEPTH {
        event.push_str(&rising(level));
        event.push_str(" or (");
    }
    event.push_str("eventually[3 ms, 9 ms] (");
    for _ in 0..DEPTH {
        event.push_str("holds(c.phase = 0) or (");
    }
    event.push_str("holds(c.phase = 0)");
    event.push_str(&")".repeat(2 * DEPTH + 1));
    event
}

fn unit() -> String {
    let body = format!(
        "{DENSE}\
         pre Send using v on M::Call::send {{ self.phase = 0 }}\n\
         post Sent using v on M::Call::send {{ self.phase = 1 }}\n\
         delay M::Call::send ~ discrete {{ 2 ms: 1 }};\n\
         workload Even on M {{ weight Call::send = 1; }}\n\
         probabilistic Probe using ev on M over (c: M::Call) under Even on origin\n\
         with alpha 0.4, beta 0.4, indifference 0.05\n\
         {{ probability >= 0.5 [{}] }}\n",
        deep_event()
    );
    unit_text(
        PACKAGE,
        "profile ev = \"filament.temporal.timed/v1\";\n",
        &body,
    )
}

/// FR-356-AC-9: the claim `Probe` settles `rejected` at estimate 0 after its
/// deep formula is read over the idle tail, on a 512 KiB stack.
#[trace("FR-356-AC-9", "TC-902")]
#[test]
fn stack_safe_window_deep() {
    let document = document(&["x"], &[("send", &["phase"])]);
    let unit = unit();
    let decided = on_small_stack(move || {
        let package = deep_unit(&document, unit, 2 * DEPTH + 16);
        let packages =
            fsl_model_intake::package_input([document.as_slice()]).expect("the domain admits");
        let object_type = format!("ix://{PACKAGE}/Call");
        let snapshot = json!({
            "format": "filament.state.snapshot/v1",
            "identity": {"authority": "test", "identity": "s0"},
            "observation": "current", "model": {"identity": PACKAGE},
            "anchor": {"kind": "initialization", "name": "start"},
            "populations": [{"population": format!("ix://{PACKAGE}/calls"),
                "complete": true,
                "objects": [{"key": "c", "type": object_type, "fields": {
                    "phase": {"integer": "0"}, "inflight": {"boolean": false},
                    "late": {"boolean": false}, "retried": {"boolean": false}}}]}],
        })
        .to_string()
        .into_bytes();
        let snapshots = std::collections::BTreeMap::from([(
            document_reference(&snapshot).expect("a document names itself"),
            snapshot,
        )]);
        let simulation = ModelSimulationRequest {
            input: ModelCheckInput::source(&package),
            packages: &packages,
            snapshots: &snapshots,
            initial: vec![DocumentRef {
                authority: "test".to_owned(),
                identity: "s0".to_owned(),
            }],
            universes: vec![PopulationUniverse {
                population: filament_checked::key::DeclarationKey {
                    package: PACKAGE.to_owned(),
                    node: format!("ix://{PACKAGE}/calls"),
                },
                keys: vec!["c".to_owned()],
            }],
            limits: fsl_eval::simulation::model::SubjectRunLimits {
                normalization: ModelNormalizationLimits::default(),
                observation: ObservationLimits::default(),
                expansion: ExpansionLimits {
                    max_candidates: 1_000_000,
                },
                evaluation_live_occurrences: 1_048_576,
                accounting_work_units: 1 << 30,
                meter: METER,
                emit: fsl_package::EmitLimits::fixture(),
            },
        };
        let claim = crate::claims::claim_ref(package.checker_record(), "Probe");
        let outcome = check_statistical(
            StatisticalRequest {
                workers: 1,
                subject: ModelSubject {
                    simulation,
                    proof_bounds: Vec::new(),
                },
                claim,
                method: StatisticalMethod::Okamoto,
                seed: 7,
                sampler: fsl_semantic_value_sampler(),
                limits: StatisticalLimits::default(),
                max_witnesses: 1,
                symmetry: Vec::new(),
                timed_sampling: TimedSampling::default(),
                audit_samples: Default::default(),
                execution: None,
            },
            &Cancel::new(),
        );
        match outcome {
            Ok(StatisticalOutcome::Completed(verdict)) => {
                let verdict = *verdict;
                (verdict.estimate.is_some(), verdict.decision)
            }
            other => panic!("expected a completed run, got {other:?}"),
        }
    });
    assert_eq!(decided, (true, Decision::Rejected));
}

fn fsl_semantic_value_sampler() -> filament_semantic_value::selection::DefinitionRef {
    filament_semantic_value::selection::DefinitionRef::new(
        "agent-ix",
        "filament.simulation.sampler/v1",
    )
    .expect("a valid DefinitionRef")
}
