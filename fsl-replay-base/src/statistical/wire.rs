// SPDX-License-Identifier: AGPL-3.0-or-later
//! The wire form of statistical verdicts and sampled witnesses.

use filament_exact::Stop;
use fsl_foundation::identity_text::WireLimits;
use ix_trace_rs::implements;
use serde_json::{json, Value as Json};

use crate::model_check::bound::verdict::{Decision, SampledUndefined};
use crate::model_check::counterexample::UndefinedEvaluation;
use crate::outcome::counterexample::{self, CounterexampleWireError};
use crate::outcome::UnspelledMember;
use crate::statistical::claim::Coverage;
use crate::statistical::verdict::StatisticalVerdict;

fn rational_wire(value: &filament_exact::Rational, w: &WireLimits<'_>) -> Result<Json, Stop> {
    crate::shared_wire::RationalObject::value(value, w.bounds, w.storage)
}

/// An integer horizon `value / 1`, spelled without an `Integer`.
fn steps_wire(value: u64) -> Json {
    json!({"numerator": value.to_string(), "denominator": "1"})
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
                rejected["cause"] =
                    sampled_undefined_wire(found.test, found.trace, &found.evaluation)?;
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
    w: &WireLimits<'_>,
) -> Result<Option<serde_json::Value>, Stop> {
    let Some(estimate) = estimate else {
        return Ok(None);
    };
    let mut value = serde_json::Map::new();
    value.insert("value".to_owned(), rational_wire(estimate, w)?);
    match quantile {
        Some(crate::statistical::claim::MeasureValue::Value(quantile)) => {
            value.insert(
                "quantile".to_owned(),
                serde_json::json!({"value": rational_wire(quantile, w)?}),
            );
        }
        Some(crate::statistical::claim::MeasureValue::Censored {
            horizon: Some(horizon),
        }) => {
            let horizon = match horizon {
                crate::statistical::claim::MeasureHorizon::Steps(value) => {
                    serde_json::json!({"value": steps_wire(*value)})
                }
                crate::statistical::claim::MeasureHorizon::Time { value, unit } => {
                    serde_json::json!({
                        "value": rational_wire(value, w)?,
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
    Ok(Some(serde_json::Value::Object(value)))
}

fn statistical_interval_wire(
    interval: Option<&(filament_exact::Rational, filament_exact::Rational)>,
    w: &WireLimits<'_>,
) -> Result<Option<serde_json::Value>, Stop> {
    interval
        .map(|(lower, upper)| {
            Ok(serde_json::json!({
                "lower": rational_wire(lower, w)?,
                "upper": rational_wire(upper, w)?,
            }))
        })
        .transpose()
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
/// The outer error is the kernel stop spelling a number under `w` raised;
/// the inner one is a present binding, estimate or witness lacking its
/// declared wire spelling.
pub fn statistical_verdict_wire(
    verdict: &StatisticalVerdict,
    w: &WireLimits<'_>,
) -> Result<Result<serde_json::Value, CounterexampleWireError>, Stop> {
    match verdict_wire(verdict, w) {
        Ok(value) => Ok(Ok(value)),
        Err(Ended::Unspelled(error)) => Ok(Err(error)),
        Err(Ended::Stopped(stop)) => Err(stop),
    }
}

/// Why [`verdict_wire`] wrote no verdict.
enum Ended {
    Unspelled(CounterexampleWireError),
    Stopped(Stop),
}

impl From<CounterexampleWireError> for Ended {
    fn from(error: CounterexampleWireError) -> Self {
        Self::Unspelled(error)
    }
}

impl From<Stop> for Ended {
    fn from(stop: Stop) -> Self {
        Self::Stopped(stop)
    }
}

fn verdict_wire(verdict: &StatisticalVerdict, w: &WireLimits<'_>) -> Result<Json, Ended> {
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
        match statistical_estimate_wire(test.estimate.as_ref(), test.quantile.as_ref(), w)? {
            Some(estimate) => {
                result.insert("estimate".to_owned(), estimate);
            }
            None if test.undefined.is_some()
                || test.decision
                    == Decision::Undecided(
                        crate::model_check::bound::verdict::UndecidedCause::UndecidedSuccessor,
                    ) => {}
            None => return Err(CounterexampleWireError::Unspelled("test estimate").into()),
        }
        if let Some(interval) = statistical_interval_wire(test.interval.as_ref(), w)? {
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
                    return Err(CounterexampleWireError::Unspelled("test binding").into());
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
            "alpha": rational_wire(verdict.basis.confidence.alpha(), w)?,
            "beta": rational_wire(verdict.basis.confidence.beta(), w)?,
            "iota": rational_wire(verdict.basis.confidence.indifference(), w)?,
        },
        "samples": verdict.basis.samples,
        "draws": verdict.basis.draws,
        "tests": {
            "m": verdict.basis.tests,
            "alpha": rational_wire(&verdict.basis.alpha_per_test, w)?,
            "beta": rational_wire(&verdict.basis.beta_per_test, w)?,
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
        "bound": crate::model_check::bound::ProbabilisticBound::of_verdict(
            &verdict.bound,
            w.bounds,
            w.storage,
        )?,
        "basis": basis,
        "provenance": provenance,
        "tests": tests,
        "witnesses": witnesses,
    });
    match statistical_estimate_wire(verdict.estimate.as_ref(), verdict.quantile.as_ref(), w)? {
        Some(estimate) => value["estimate"] = estimate,
        None if rejection.is_some()
            || verdict.decision
                == Decision::Undecided(
                    crate::model_check::bound::verdict::UndecidedCause::UndecidedSuccessor,
                ) => {}
        None => return Err(CounterexampleWireError::Unspelled("verdict estimate").into()),
    }
    if let Some(interval) = statistical_interval_wire(verdict.interval.as_ref(), w)? {
        value["interval"] = interval;
    }
    Ok(value)
}

/// The FR-410 `where` of an undefined sample: its test, trace, position and
/// state. FR-364's `locus` is not here: the verdict does not hold the claim.
fn sampled_undefined_wire(
    test: u32,
    trace: u64,
    evaluation: &UndefinedEvaluation,
) -> Result<Json, CounterexampleWireError> {
    let site = &evaluation.site;
    let mut written = json!({
        "type": "undefined-evaluation",
        "where": {
            "position": site.position,
            "state_key": counterexample::state(&site.state_key)?,
            "test": test,
            "trace_index": trace.to_string(),
        },
        "cause": crate::outcome::undefined_reason(&evaluation.cause),
    });
    if let Some(detail) =
        crate::shared_wire::diagnostic::MalformedNumberDetail::from_cause(&evaluation.cause)
    {
        written["detail"] = json!(detail);
    }
    Ok(written)
}

/// The declarations of the sampled subject a witness is spelled with.
pub trait WitnessDeclarations {
    /// `value` in FSpec FR-181 typed canonical form; `None` when it has none.
    fn typed_value(&self, value: &filament_exact::Value) -> Option<Json>;

    /// `transition` as an FSpec FR-181 transition identity; `None` when a
    /// member of it has no spelling.
    fn transition(
        &self,
        transition: &filament_semantic_value::model_transition::ModelTransition,
    ) -> Option<Json>;

    /// `transition` without its random arguments (ADR-024 PM-2); `None` for
    /// an operation the subject does not apply.
    fn scheduled(
        &self,
        transition: &filament_semantic_value::model_transition::ModelTransition,
    ) -> Option<filament_semantic_value::model_transition::ModelTransition>;
}

/// [`WitnessDeclarations`] over a sampled model subject: the engine's typed
/// form of each value and transition, its object identities spelled by the
/// shared FSpec FR-181 writer.
pub struct SampledSpelling<'s, 'r> {
    system: &'s fsl_eval::simulation::model::ModelSystem<'r>,
}

impl<'s, 'r> SampledSpelling<'s, 'r> {
    /// Spell with the declarations of the subject that was sampled.
    pub fn new(system: &'s fsl_eval::simulation::model::ModelSystem<'r>) -> Self {
        Self { system }
    }
}

impl WitnessDeclarations for SampledSpelling<'_, '_> {
    fn typed_value(&self, value: &filament_exact::Value) -> Option<Json> {
        let mut written = self.system.typed_value(value)?;
        crate::shared_wire::write_reference_identities(&mut written, "").ok()?;
        Some(written)
    }

    fn transition(
        &self,
        transition: &filament_semantic_value::model_transition::ModelTransition,
    ) -> Option<Json> {
        counterexample::model_transition(transition).ok()
    }

    fn scheduled(
        &self,
        transition: &filament_semantic_value::model_transition::ModelTransition,
    ) -> Option<filament_semantic_value::model_transition::ModelTransition> {
        self.system.scheduled_transition(transition)
    }
}

fn scheduled_wire(
    transition: &filament_semantic_value::model_transition::ModelTransition,
    declarations: &dyn WitnessDeclarations,
) -> Option<Json> {
    declarations.transition(&declarations.scheduled(transition)?)
}

/// One sampled witness step, including the spelling, random values, draws,
/// delay and rewards. Refuses at the first member without a spelling.
#[implements("FSpec-FR-410-AC-6")]
fn sampled_step_wire(
    step: &fsl_eval::simulation::SampledStep,
    declarations: &dyn WitnessDeclarations,
    w: &WireLimits<'_>,
) -> Result<Json, WitnessEnded> {
    use fsl_eval::simulation::model::TransitionId;
    use fsl_eval::simulation::DrawValue;
    let post_state =
        counterexample::state(&step.post_state).map_err(|_| UnspelledMember::new("/post_state"))?;
    let TransitionId::Operation(transition) = &step.transition else {
        return Ok(json!({
            "transition": {"type": "stutter"},
            "post_state": post_state,
            "scheduled": {"type": "stutter"},
            "random": [],
            "draws": [],
            "rewards": [],
        }));
    };
    let identity = declarations
        .transition(transition)
        .ok_or_else(|| UnspelledMember::new("/transition".to_owned()))?;
    let scheduled = scheduled_wire(transition, declarations)
        .ok_or_else(|| UnspelledMember::new("/scheduled".to_owned()))?;
    let mut random = Vec::with_capacity(step.random.len());
    for (index, value) in step.random.iter().enumerate() {
        random.push(
            declarations
                .typed_value(value)
                .ok_or_else(|| UnspelledMember::new(format!("/random/{index}")))?,
        );
    }
    let mut draws = Vec::with_capacity(step.draws.len());
    for (index, draw) in step.draws.iter().enumerate() {
        draws.push(match &draw.value {
            DrawValue::Delay { identity, delay } => json!({
                "choice": draw.choice,
                "delay": {
                    "identity": scheduled_wire(identity, declarations)
                        .ok_or_else(|| UnspelledMember::new(format!("/draws/{index}/delay/identity")))?,
                    "delay": rational_wire(delay, w)?,
                },
            }),
            DrawValue::Item { selected } => json!({
                "choice": draw.choice.ok_or_else(|| UnspelledMember::new(format!("/draws/{index}/choice")))?,
                "item": selected,
            }),
        });
    }
    let mut rewards = Vec::with_capacity(step.rewards.len());
    for (index, (name, value)) in step.rewards.iter().enumerate() {
        rewards.push(json!({
            "name": name.as_str(),
            "value": declarations
                .typed_value(value)
                .ok_or_else(|| UnspelledMember::new(format!("/rewards/{index}/value")))?,
        }));
    }
    let mut written = json!({
        "transition": identity,
        "post_state": post_state,
        "scheduled": scheduled,
        "random": random,
        "draws": draws,
        "rewards": rewards,
    });
    if let Some(delay) = &step.delay {
        written["delay"] = rational_wire(delay, w)?;
    }
    Ok(written)
}

fn sampled_end_wire(
    end: &fsl_eval::simulation::SampleEnd,
    declarations: &dyn WitnessDeclarations,
    w: &WireLimits<'_>,
) -> Result<Json, WitnessEnded> {
    use fsl_eval::simulation::SampleEnd;
    Ok(match end {
        SampleEnd::Crossing(step) => json!({
            "type": "crossing",
            "step": sampled_step_wire(step, declarations, w).map_err(|ended| ended.under("/step"))?,
        }),
        SampleEnd::DenseIdleTail => json!({"type": "idle-tail"}),
        SampleEnd::Complete => json!({"type": "complete"}),
        SampleEnd::TimeLock { state: key, stamp } => json!({
            "type": "time-lock",
            "state": counterexample::state(key).map_err(|_| UnspelledMember::new("/state"))?,
            "stamp": rational_wire(stamp, w)?,
        }),
    })
}

/// One sampled witness and its values spelled with the sampled subject's
/// declarations, preserving trace and member order.
///
/// # Errors
/// The outer error is the kernel stop spelling a number under `w` raised;
/// the inner one is the first member without a spelling (a censored
/// measure needs its horizon).
#[implements("FSpec-FR-410-AC-7")]
#[implements("FSpec-FR-410-AC-14")]
pub fn sampled_witness_wire(
    witness: &crate::statistical::verdict::SampledWitness,
    declarations: &dyn WitnessDeclarations,
    w: &WireLimits<'_>,
) -> Result<Result<Json, UnspelledMember>, Stop> {
    match witness_wire(witness, declarations, w) {
        Ok(written) => Ok(Ok(written)),
        Err(WitnessEnded::Unspelled(member)) => Ok(Err(member)),
        Err(WitnessEnded::Stopped(stop)) => Err(stop),
    }
}

/// Why a witness member was not written.
enum WitnessEnded {
    Unspelled(UnspelledMember),
    Stopped(Stop),
}

impl WitnessEnded {
    /// This end with an unspelled member's pointer below `prefix`.
    fn under(self, prefix: &str) -> Self {
        match self {
            Self::Unspelled(member) => Self::Unspelled(member.under(prefix)),
            Self::Stopped(stop) => Self::Stopped(stop),
        }
    }
}

impl From<UnspelledMember> for WitnessEnded {
    fn from(member: UnspelledMember) -> Self {
        Self::Unspelled(member)
    }
}

impl From<Stop> for WitnessEnded {
    fn from(stop: Stop) -> Self {
        Self::Stopped(stop)
    }
}

fn witness_wire(
    witness: &crate::statistical::verdict::SampledWitness,
    declarations: &dyn WitnessDeclarations,
    w: &WireLimits<'_>,
) -> Result<Json, WitnessEnded> {
    use crate::statistical::claim::{MeasureHorizon, MeasureValue};
    use crate::statistical::verdict::WitnessValue;
    let unspelled = |at: String| WitnessEnded::Unspelled(UnspelledMember { at });
    let value = match &witness.value {
        WitnessValue::Event(holds) => json!({"type": "event", "value": holds}),
        WitnessValue::Fraction(fraction) | WitnessValue::Measure(MeasureValue::Value(fraction)) => {
            json!({"type": "measure", "value": {"value": rational_wire(fraction, w)?}})
        }
        WitnessValue::Measure(MeasureValue::Censored { horizon }) => {
            let Some(horizon) = horizon else {
                return Err(unspelled("/value/horizon".to_owned()));
            };
            let horizon = match horizon {
                MeasureHorizon::Steps(value) => json!({"value": steps_wire(*value)}),
                MeasureHorizon::Time { value, unit } => json!({
                    "value": rational_wire(value, w)?,
                    "unit": unit,
                }),
            };
            json!({"type": "censored", "horizon": horizon})
        }
        WitnessValue::Undefined(evaluation) => {
            sampled_undefined_wire(witness.test, witness.trace, evaluation)
                .map_err(|_| unspelled("/value".to_owned()))?
        }
    };
    let mut steps = Vec::with_capacity(witness.steps.len());
    for (index, step) in witness.steps.iter().enumerate() {
        steps.push(
            sampled_step_wire(step, declarations, w)
                .map_err(|ended| ended.under(&format!("/steps/{index}")))?,
        );
    }
    let mut written = json!({
        "test": witness.test,
        "trace_index": witness.trace.to_string(),
        "steps": steps,
        "probability": rational_wire(&witness.path_probability, w)?,
        "value": value,
    });
    if let Some(end) = &witness.end {
        written["end"] = sampled_end_wire(end, declarations, w).map_err(|ended| ended.under("/end"))?;
    }
    Ok(written)
}

#[cfg(test)]
mod tests;
