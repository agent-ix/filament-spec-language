// SPDX-License-Identifier: AGPL-3.0-or-later
//! The wire form of a statistical verdict, written by the outcome document
//! and read by the statistical engine.

use ix_trace_rs::implements;

use crate::outcome::counterexample::{self, CounterexampleWireError};
use crate::shared_wire::bound::verdict::{Decision, SampledUndefined};
use crate::statistical::claim::Coverage;
use crate::statistical::verdict::StatisticalVerdict;

fn rational_wire(value: &filament_exact::Rational) -> serde_json::Value {
    crate::shared_wire::RationalObject::value(value)
}

fn statistical_method_wire(
    method: crate::statistical::claim::StatisticalMethod,
) -> serde_json::Value {
    match method {
        crate::statistical::claim::StatisticalMethod::Okamoto => {
            serde_json::json!({"type": "okamoto"})
        }
        crate::statistical::claim::StatisticalMethod::Sprt => serde_json::json!({"type": "sprt"}),
        crate::statistical::claim::StatisticalMethod::ClopperPearson => {
            serde_json::json!({"type": "clopper-pearson"})
        }
        crate::statistical::claim::StatisticalMethod::Regenerative { min_cycles } => {
            serde_json::json!({"type": "regenerative", "min_cycles": min_cycles})
        }
    }
}

fn statistical_decision_wire(
    decision: Decision,
    undefined: Option<&SampledUndefined>,
) -> Result<serde_json::Value, CounterexampleWireError> {
    Ok(match decision {
        Decision::Accepted => serde_json::json!({"type": "accepted"}),
        Decision::Rejected => {
            let mut rejected = serde_json::json!({"type": "rejected"});
            if let Some(found) = undefined {
                rejected["cause"] = counterexample::sampled_undefined_wire(found)?;
            }
            rejected
        }
        Decision::Undecided(cause) => serde_json::json!({"type": "undecided", "cause": cause}),
    })
}

/// FSpec FR-410's `estimate`: write the numeric estimate and, when present,
/// the quantile. A censored quantile carries its finite horizon; an absent
/// numeric estimate has no member in the backend-provider schema.
#[implements("FSpec-FR-410-AC-7")]
fn statistical_estimate_wire(
    estimate: Option<&filament_exact::Rational>,
    quantile: Option<&crate::statistical::claim::MeasureValue>,
) -> Option<serde_json::Value> {
    let mut value = serde_json::Map::new();
    value.insert("value".to_owned(), rational_wire(estimate?));
    match quantile {
        Some(crate::statistical::claim::MeasureValue::Value(quantile)) => {
            value.insert(
                "quantile".to_owned(),
                serde_json::json!({"value": rational_wire(quantile)}),
            );
        }
        Some(crate::statistical::claim::MeasureValue::Censored {
            horizon: Some(horizon),
        }) => {
            let horizon = match horizon {
                crate::statistical::claim::MeasureHorizon::Steps(value) => serde_json::json!({
                    "value": {"numerator": value.to_string(), "denominator": "1"}
                }),
                crate::statistical::claim::MeasureHorizon::Time { value, unit } => {
                    serde_json::json!({
                        "value": rational_wire(value),
                        "unit": unit,
                    })
                }
            };
            value.insert(
                "quantile".to_owned(),
                serde_json::json!({"type": "censored", "horizon": horizon}),
            );
        }
        Some(crate::statistical::claim::MeasureValue::Censored { horizon: None }) | None => {}
    }
    Some(serde_json::Value::Object(value))
}

fn statistical_interval_wire(
    interval: Option<&(filament_exact::Rational, filament_exact::Rational)>,
) -> Option<serde_json::Value> {
    interval.map(|(lower, upper)| {
        serde_json::json!({
            "lower": rational_wire(lower),
            "upper": rational_wire(upper),
        })
    })
}

/// The FSpec FR-410 `StatisticalVerdict` of `verdict`.
///
/// # Errors
///
/// [`CounterexampleWireError`] when a member has no spelling.
#[implements("FSpec-FR-410-AC-1")]
#[implements("FSpec-FR-410-AC-2")]
#[implements("FSpec-FR-410-AC-8")]
#[implements("FSpec-FR-410-AC-9")]
#[implements("FSpec-FR-410-AC-10")]
#[implements("FSpec-FR-410-AC-11")]
#[implements("FSpec-FR-410-AC-3")]
#[implements("FSpec-FR-410-AC-7")]
/// The one statistical verdict writer used by native and backend outcomes.
/// Runtime-bound backend conversion follows this native spelling while its
/// original model declarations and resource owners are still available.
///
/// # Errors
/// A present binding, estimate or witness lacking its declared wire spelling.
pub fn statistical_verdict_wire(
    verdict: &StatisticalVerdict,
) -> Result<serde_json::Value, CounterexampleWireError> {
    let method = statistical_method_wire(verdict.basis.method);
    let rejection = verdict
        .tests
        .iter()
        .find_map(|test| test.undefined.as_ref());
    let decision = statistical_decision_wire(verdict.decision, rejection)?;
    let mut tests = Vec::with_capacity(verdict.tests.len());
    for test in &verdict.tests {
        let mut result = serde_json::Map::new();
        result.insert("index".to_owned(), serde_json::json!(test.index));
        result.insert(
            "decision".to_owned(),
            statistical_decision_wire(test.decision, test.undefined.as_ref())?,
        );
        // A test an undefined sample rejected, or whose first sample reached
        // an undecided successor, has no estimate and the schema has no
        // spelling for that; any other test without one never reaches
        // a verdict (it settles `incomplete`).
        match statistical_estimate_wire(test.estimate.as_ref(), test.quantile.as_ref()) {
            Some(estimate) => {
                result.insert("estimate".to_owned(), estimate);
            }
            None if test.undefined.is_some()
                || test.decision
                    == Decision::Undecided(
                        crate::shared_wire::bound::verdict::UndecidedCause::UndecidedSuccessor,
                    ) => {}
            None => return Err(CounterexampleWireError::Unspelled("test estimate")),
        }
        if let Some(interval) = statistical_interval_wire(test.interval.as_ref()) {
            result.insert("interval".to_owned(), interval);
        }
        result.insert("samples".to_owned(), serde_json::json!(test.samples));
        result.insert("draws".to_owned(), serde_json::json!(test.draws));
        tests.push(serde_json::Value::Object(result));
    }
    let mut provenance_tests = Vec::with_capacity(verdict.provenance.tests.len());
    for test in &verdict.provenance.tests {
        let last = test.traces.first.saturating_add(
            test.traces
                .count
                .saturating_sub(1)
                .saturating_mul(test.traces.step),
        );
        provenance_tests.push(serde_json::json!({
            "index": test.index,
            "initial_state": test.initial,
            "binding": match (&test.reference, &test.binding_wire) {
                (None, _) => serde_json::Value::Null,
                (Some(_), Some(wire)) => wire.clone(),
                (Some(_), None) => {
                    return Err(CounterexampleWireError::Unspelled("test binding"));
                }
            },
            "instance": null,
            "first_trace_index": test.traces.first.to_string(),
            "last_trace_index": last.to_string(),
        }));
    }
    let mut basis = serde_json::json!({
        "method": method,
        "confidence": {
            "alpha": rational_wire(verdict.basis.confidence.alpha()),
            "beta": rational_wire(verdict.basis.confidence.beta()),
            "iota": rational_wire(verdict.basis.confidence.indifference()),
        },
        "samples": verdict.basis.samples,
        "draws": verdict.basis.draws,
        "tests": {
            "m": verdict.basis.tests,
            "alpha": rational_wire(&verdict.basis.alpha_per_test),
            "beta": rational_wire(&verdict.basis.beta_per_test),
        },
        "coverage": match verdict.basis.coverage {
            Coverage::FiniteSample => "finite-sample",
            Coverage::Asymptotic => "asymptotic",
        },
    });
    if let Some(grid) = verdict.basis.delay_grid_bits {
        basis["grid"] = serde_json::json!(grid);
    }
    // The schema's `provenance` closes its members: `timed_horizon`,
    // `delay_grid_bits` and `max_sample_steps` are not written.
    let provenance = serde_json::json!({
        "seed": verdict.provenance.seed.to_string(),
        "sampler": "filament.simulation.sampler/v1",
        "tests": provenance_tests,
    });
    // The engine's order is kept (FSpec FR-408-AC-11: an undefined sample
    // first, then trace-index order). A witness with no whole spelling is
    // named by the item's note instead (`omitted_witnesses`).
    let witnesses: Vec<&serde_json::Value> = verdict
        .witnesses
        .iter()
        .filter_map(|witness| witness.wire.as_ref()?.as_ref().ok())
        .collect();
    let mut value = serde_json::json!({
        "decision": decision,
        "bound": crate::shared_wire::ProbabilisticBound::from(&verdict.bound),
        "basis": basis,
        "provenance": provenance,
        "tests": tests,
        "witnesses": witnesses,
    });
    match statistical_estimate_wire(verdict.estimate.as_ref(), verdict.quantile.as_ref()) {
        Some(estimate) => value["estimate"] = estimate,
        None if rejection.is_some()
            || verdict.decision
                == Decision::Undecided(
                    crate::shared_wire::bound::verdict::UndecidedCause::UndecidedSuccessor,
                ) => {}
        None => return Err(CounterexampleWireError::Unspelled("verdict estimate")),
    }
    if let Some(interval) = statistical_interval_wire(verdict.interval.as_ref()) {
        value["interval"] = interval;
    }
    Ok(value)
}
