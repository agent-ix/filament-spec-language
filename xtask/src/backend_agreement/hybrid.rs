// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-448: the gate's independent replay of a hybrid refutation.
//!
//! The arm is chosen from the gate's own resolved item (`ItemForm::Hybrid`),
//! never from the counterexample a backend wrote. The claim is the checked
//! hybrid claim the item's own clause key names in the gate's compiled
//! package; the counterexample and its `validated-witness` certificate are
//! read against that claim's model and replayed under the item's own limits.

use filament_exact::{Bounds, Cancel, StorageBudget, StorageClass};
use fsl_foundation::identity_text::WireLimits;
use fsl_foundation::stop_record::{StopCause, StopRecord};
use fsl_replay::{
    read_hybrid_certificate, HybridBounds, HybridCertificateExpect, HybridCheckBounds,
    HybridCheckLimits, HybridCounterexample, HybridReplayBounds, HybridReplayRefusal,
    HybridSettlement, HybridWireRefusal, IncompleteCause, TerminalValue,
};
use ix_trace_rs::implements;
use serde_json::Value;

use super::{driver::recheck_kernel_stop, CandidateRecord, Item, Recheck};

fn refused(code: &str, cause: &str) -> Recheck {
    Recheck::Refused {
        code: code.to_owned(),
        cause: cause.to_owned(),
    }
}

fn replay_stopped(stop: &StopRecord) -> Recheck {
    match stop.cause {
        StopCause::Cancelled | StopCause::Deadline => refused("cancelled", stop.cause.as_str()),
        cause => refused("resource_exhausted", stop.setting.unwrap_or(cause.as_str())),
    }
}

/// A hybrid replay refusal as the gate records it: a trace the claim's model
/// rejects keeps the FR-750 replay code and cause; an output-owner denial
/// keeps its native catalog pair. Other refusals are faults of the checked
/// package, never verdicts.
#[implements("FR-448-AC-9")]
fn from_refusal(refusal: &HybridReplayRefusal) -> Recheck {
    match refusal {
        HybridReplayRefusal::Trace(_) => refused("invalid_runtime_input", "invalid-value"),
        HybridReplayRefusal::CertificateRetention { failure, .. } => {
            recheck_kernel_stop(failure.clone())
        }
        HybridReplayRefusal::Stopped { stop } => replay_stopped(stop),
        other => Recheck::Fault {
            detail: format!("{other:?}"),
        },
    }
}

/// Re-check a reported hybrid refutation (FR-448-AC-1, FR-448-AC-4,
/// FR-448-AC-9).
///
/// Exact replay reproducing the trace is `ReproducedWithEvaluatedWitness`. A
/// trace exact replay cannot decide, whose `validated-witness` FR-751 accepts,
/// is `ReproducedWithValidatedWitness`. A counterexample the reader refuses, a
/// replay that completes without reproducing it, or a witness that is absent
/// or rejected is `Inconclusive`. A replay limit reached or a trace the model
/// rejects keeps its code and cause; a fault stays a fault. An
/// `undefined-evaluation` counterexample names a term of the emitted package,
/// which the gate does not emit: it is refused, not compared.
#[implements("FR-448-AC-1", "FR-448-AC-4", "FR-448-AC-9")]
#[implements("FSpec-FR-331-AC-87")]
pub(super) fn recheck_hybrid(item: &Item<'_>, record: &CandidateRecord) -> Recheck {
    let Some(item_record) = record.record.as_ref() else {
        return Recheck::Inconclusive;
    };
    let Some(counterexample) = item_record.get("counterexample") else {
        return Recheck::Inconclusive;
    };
    let graph = item.checked.package().checker_record();
    let key = &item.claim.item.claim;
    let Some(position) = graph
        .hybrid_claim_sites()
        .iter()
        .position(|site| &site.identity == key.node() && &site.claim == key.origin())
    else {
        return refused("evaluator_unsupported", "clause-not-selectable");
    };
    let (Some(claim), Some(model)) = (
        graph.hybrid_claims().get(position),
        graph
            .hybrid_claims()
            .get(position)
            .and_then(|claim| graph.hybrid_models().get(claim.model.get())),
    ) else {
        return Recheck::Fault {
            detail: "hybrid-claim-model".to_owned(),
        };
    };
    if counterexample.pointer("/kind/type").and_then(Value::as_str) == Some("undefined-evaluation")
    {
        return refused("evaluator_unsupported", "undefined-evaluation-locus");
    }
    let cancel = Cancel::new();
    let bounds = Bounds::new(item.limits.value, cancel.clone());
    let storage = StorageBudget::new(StorageClass::Builder, item.limits.engines.storage[3]);
    let wire = WireLimits::new(&bounds, &storage);
    let counterexample = match HybridCounterexample::from_wire(counterexample, model, &wire) {
        Ok(counterexample) => counterexample,
        Err(HybridWireRefusal::Stopped(stop)) => return recheck_kernel_stop(stop),
        Err(HybridWireRefusal::Shape { .. } | HybridWireRefusal::Trace(_)) => {
            return Recheck::Inconclusive;
        }
    };
    // An unreadable certificate is no witness: exact replay still settles a
    // trace it decides, and a trace it cannot decide stays inconclusive.
    let certificate = match item_record.pointer("/certificate/form") {
        Some(form) => match read_hybrid_certificate(
            model,
            HybridCertificateExpect::Witness(&counterexample.trace),
            form,
        ) {
            Ok(Ok(certificate)) => Some(certificate),
            Ok(Err(_)) => None,
            Err(stop) => return recheck_kernel_stop(stop),
        },
        None => None,
    };
    let steps = item.limits.engines.hybrid[0];
    let replay = HybridReplayBounds::new(steps, cancel.clone());
    let check = HybridCheckBounds::new(
        HybridCheckLimits {
            max_boxes: steps,
            max_constraints: steps,
            max_witnesses: steps,
            max_coefficient_bits: item.limits.value.integer_bits,
        },
        cancel,
    );
    match HybridSettlement::from_provider_certified(
        graph,
        claim,
        counterexample,
        certificate.as_ref(),
        HybridBounds {
            replay: &replay,
            check: &check,
        },
    ) {
        Ok(settled) => match settled.value() {
            TerminalValue::Refuted => {
                let validated = settled.certificate().is_some_and(|record| {
                    record.outcome == fsl_replay::CertificateStatus::Accepted
                });
                if validated {
                    Recheck::ReproducedWithValidatedWitness
                } else {
                    Recheck::ReproducedWithEvaluatedWitness
                }
            }
            TerminalValue::Incomplete(IncompleteCause::LimitReached { limit, .. }) => {
                refused("resource_exhausted", limit.setting())
            }
            TerminalValue::Incomplete(IncompleteCause::Stopped { stop }) => replay_stopped(stop),
            TerminalValue::Incomplete(_) => refused("resource_exhausted", "replay-incomplete"),
            _ => Recheck::Inconclusive,
        },
        Err(refusal) => from_refusal(&refusal),
    }
}

#[cfg(test)]
mod tests {
    use filament_exact::{Bounds, Cancel};
    use fsl_analyze::analyze::document::{
        resolve_items, ItemSelection, ResolvedItem, SubjectSelection,
    };
    use fsl_analyze::analyze::{AnalyzeLimits, DeadlineSupply, ItemForm};
    use fsl_foundation::SourceIdentity;
    use fsl_replay::spine::{self, DependencyInput, ParseRequest};
    use fsl_semantics::model::intake::ModelPackageInput;
    use fsl_semantics::model::observation::DocumentProvision;
    use ix_trace_rs::trace;
    use serde_json::{json, Map, Value};
    use std::path::Path;

    use super::super::driver::{agreement_context, Driver};
    use super::super::{CandidateRecord, Item, Negotiated, Provider, Recheck, Settlement};
    use super::recheck_hybrid;

    fn compare(candidates: &mut [CandidateRecord]) -> Settlement {
        let limits = fsl_replay::CallerLimits::default();
        let bounds = filament_exact::Bounds::new(limits.value, Cancel::new());
        let mut context = super::super::driver::agreement_context(&bounds, &limits);
        super::super::compare(candidates, context.bounds(), context.builder())
            .expect("test comparison stays within default bounds")
    }

    const HEADER: &str = "language \"ix:native\" edition \"1-draft\";\n\
         profile p = \"filament.temporal.infinite-trace/v1\";\n";

    const BRAKING: &str = "hybrid Braking using p {\n\
         mode Moving invariant { v >= 0 and v <= 20 and a >= 1 and a <= 2 }\n\
           flow { v' = -a; a' = 0; t' = 1; }\n\
           transition to Stopped when { v = 0 } reset { v = 0 };\n\
         mode Stopped invariant { v = 0 } flow { v' = 0; a' = 0; t' = 1; }\n\
         }\n\
         temporal Positive using p over (h: Braking) clock \"model-time\" on origin {\n\
           always [0, 12] holds(h.v > 0)\n\
         }\n";

    /// A non-polynomial flow, so exact replay answers `NotExact` and only a
    /// `validated-witness` can settle a refutation.
    const GROW: &str = "hybrid Grow using p { initial { mode Up when { v = 1 }; } \
         mode Up invariant { v >= 1 and v <= 100 } flow { v' = 1 - 1 / (1 + v * v); } }\n\
         temporal Below using p over (h: Grow) clock \"model-time\" on origin { \
         always [0, 40] holds(h.v < 30) }\n";

    const GROW_LOWER: [&str; 9] = [
        "1", "3", "33/5", "21/2", "72/5", "183/10", "111/5", "261/10", "30",
    ];

    fn rat(text: &str) -> Value {
        let (numerator, denominator) = text.split_once('/').unwrap_or((text, "1"));
        json!({"numerator": numerator, "denominator": denominator})
    }

    fn iv(lower: &str, upper: &str) -> Value {
        json!({"lower": rat(lower), "upper": rat(upper)})
    }

    fn bx(name: &str, lower: &str, upper: &str) -> Value {
        let mut map = Map::new();
        map.insert(name.to_owned(), iv(lower, upper));
        Value::Object(map)
    }

    fn grow_witness(steps: usize) -> Value {
        let dwell: Vec<Value> = GROW_LOWER
            .iter()
            .take(steps)
            .enumerate()
            .map(|(k, lower)| {
                let k = u32::try_from(k).expect("nine steps");
                json!({
                    "mode": "Up",
                    "time": iv(&(4 * k).to_string(), &(4 * k + 4).to_string()),
                    "step": rat("4"),
                    "box": bx("v", lower, &(1 + 4 * k).to_string()),
                    "apriori": bx("v", lower, &(5 + 4 * k).to_string()),
                })
            })
            .collect();
        json!({"type": "validated-witness", "dwells": [dwell]})
    }

    fn counterexample(mode: &str, enclosure: Value, jumps: Value) -> Value {
        json!({
            "type": "hybrid-counterexample",
            "kind": "formula",
            "trace": {
                "start": {"mode": mode, "time": iv("0", "0"), "enclosure": enclosure},
                "jumps": jumps,
            },
        })
    }

    /// `Braking`'s point trace from `(Moving, v = 20, a = 2, t = 0)`.
    fn braking_counterexample(before_v: &str) -> Value {
        let state = |mode: &str, time: &str, values: [&str; 3]| {
            json!({
                "mode": mode,
                "time": iv(time, time),
                "enclosure": {
                    "v": iv(values[0], values[0]),
                    "a": iv(values[1], values[1]),
                    "t": iv(values[2], values[2]),
                },
            })
        };
        let mut wire = counterexample(
            "Moving",
            json!({"v": iv("20", "20"), "a": iv("2", "2"), "t": iv("0", "0")}),
            json!([{
                "transition": 0,
                "before": {
                    "time": iv("10", "10"),
                    "enclosure": {
                        "v": iv(before_v, before_v), "a": iv("2", "2"), "t": iv("10", "10"),
                    },
                },
                "state": state("Stopped", "10", ["0", "2", "10"]),
            }]),
        );
        wire["trace"]["start"]["time"] = iv("0", "0");
        wire
    }

    fn with_hybrid_item(
        source: &str,
        claim: &str,
        limits: fsl_replay::CallerLimits,
        test: impl FnOnce(&Item<'_>),
    ) {
        let bounds = Bounds::new(limits.value, Cancel::new());
        let mut context = agreement_context(&bounds, &limits);
        let text = format!("{HEADER}{source}");
        let identity = SourceIdentity::new("agent-ix", "hybrid.native");
        let parsed = spine::parse(
            &ParseRequest {
                source: &identity,
                path: "hybrid.native",
                bytes: text.as_bytes(),
            },
            limits.spine.source,
            bounds.cancel(),
        )
        .unwrap()
        .into_value();
        let packages = ModelPackageInput::default();
        let models = spine::select(
            &parsed,
            &packages,
            limits.spine.model,
            &bounds,
            context.builder(),
        )
        .unwrap()
        .into_value();
        let checked = spine::check(
            &parsed,
            fsl_replay::spine::UnitCheckOptions::new(
                "hybrid.native".to_owned(),
                &models,
                &DependencyInput::default(),
                limits.spine,
                &bounds,
                context.builder(),
            ),
        )
        .unwrap()
        .into_value();
        let documents = DocumentProvision::default();
        let driver = Driver::new(Path::new("/unused/fsl")).unwrap();
        let subject = SubjectSelection::default_over(&documents);
        let binding = subject.binding(&packages, &documents);
        let selection = [ItemSelection {
            claim: Some(claim.to_owned()),
            kind: Some("temporal-satisfaction".to_owned()),
            ..Default::default()
        }];
        let mut resolved = resolve_items(
            checked.package(),
            &subject,
            Some(&selection),
            driver.registry(),
            &[checked.source().reference().clone()],
            &binding,
            &AnalyzeLimits::published(DeadlineSupply::Unbounded),
            &mut context,
        );
        assert_eq!(resolved.len(), 1, "the request names one hybrid claim");
        let Some(ResolvedItem::Claim(resolved)) = resolved.pop() else {
            panic!("the hybrid claim resolves")
        };
        assert!(
            matches!(resolved.item.form, Some(ItemForm::Hybrid(_))),
            "a hybrid claim resolves with its hybrid form"
        );
        test(&Item {
            checked: &checked,
            claim: &resolved,
            request: &Value::Null,
            limits: &limits,
            overrides: &[],
            packages: &packages,
            documents: &documents,
        });
    }

    fn refuted(
        backend: &str,
        counterexample: Value,
        certificate: Option<Value>,
    ) -> CandidateRecord {
        let mut record = json!({
            "category": "violation",
            "record": {"result": "refuted", "settled_by": "engine", "backend": backend},
            "counterexample": counterexample,
        });
        if let Some(form) = certificate {
            record["certificate"] = json!({"form": form});
        }
        CandidateRecord {
            backend: backend.to_owned(),
            disposition: Negotiated::Supported,
            record: Some(record),
            declared_domain: None,
            replay: None,
            not_compared: None,
        }
    }

    fn replayed(item: &Item<'_>, mut candidate: CandidateRecord) -> CandidateRecord {
        candidate.replay = Some(recheck_hybrid(item, &candidate));
        candidate
    }

    #[test]
    #[trace("TC-1193", "FR-448-AC-1", "FR-448-AC-4")]
    fn a_hybrid_item_refuted_by_two_backends_is_reproduced_and_agrees() {
        with_hybrid_item(
            BRAKING,
            "Positive",
            fsl_replay::CallerLimits::default(),
            |item| {
                let wire = braking_counterexample("0");
                let mut backends =
                    ["en-1", "other"].map(|name| replayed(item, refuted(name, wire.clone(), None)));
                for candidate in &backends {
                    assert_eq!(
                        candidate.replay,
                        Some(Recheck::ReproducedWithEvaluatedWitness)
                    );
                }
                assert_eq!(compare(&mut backends), Settlement::Agree);
            },
        );
    }

    #[test]
    #[trace("TC-1193", "FR-448-AC-4")]
    fn a_tampered_hybrid_trace_does_not_reproduce_and_the_item_conflicts() {
        with_hybrid_item(
            BRAKING,
            "Positive",
            fsl_replay::CallerLimits::default(),
            |item| {
                let honest = replayed(item, refuted("en-1", braking_counterexample("0"), None));
                let forged = replayed(item, refuted("other", braking_counterexample("1"), None));
                assert_eq!(honest.replay, Some(Recheck::ReproducedWithEvaluatedWitness));
                assert_eq!(forged.replay, Some(Recheck::Inconclusive));
                let mut pair = [honest, forged];
                assert_eq!(compare(&mut pair), Settlement::Conflict);
            },
        );
    }

    #[test]
    #[trace("TC-1193", "FR-448-AC-1", "FR-448-AC-4")]
    fn a_not_exact_trace_with_an_accepted_witness_is_reproduced_and_agrees() {
        with_hybrid_item(GROW, "Below", fsl_replay::CallerLimits::default(), |item| {
            let wire = counterexample("Up", bx("v", "1", "1"), json!([]));
            let mut backends = ["en-1", "other"]
                .map(|name| replayed(item, refuted(name, wire.clone(), Some(grow_witness(9)))));
            for candidate in &backends {
                assert_eq!(
                    candidate.replay,
                    Some(Recheck::ReproducedWithValidatedWitness)
                );
            }
            assert_eq!(compare(&mut backends), Settlement::Agree);
        });
    }

    #[test]
    #[trace("TC-1193", "FR-448-AC-4")]
    fn a_stripped_or_cut_witness_is_inconclusive_and_the_item_conflicts() {
        with_hybrid_item(GROW, "Below", fsl_replay::CallerLimits::default(), |item| {
            let wire = counterexample("Up", bx("v", "1", "1"), json!([]));
            let honest = replayed(item, refuted("en-1", wire.clone(), Some(grow_witness(9))));
            let stripped = replayed(item, refuted("other", wire.clone(), None));
            let cut = replayed(item, refuted("cut", wire, Some(grow_witness(8))));
            assert_eq!(honest.replay, Some(Recheck::ReproducedWithValidatedWitness));
            assert_eq!(stripped.replay, Some(Recheck::Inconclusive));
            assert_eq!(cut.replay, Some(Recheck::Inconclusive));
            let mut pair = [honest, stripped];
            assert_eq!(compare(&mut pair), Settlement::Conflict);
        });
    }

    #[test]
    #[trace("TC-1193", "FR-448-AC-9")]
    fn a_zero_hybrid_step_limit_refuses_the_hybrid_replay_and_the_item_is_not_compared() {
        let mut limits = fsl_replay::CallerLimits::default();
        limits.engines.hybrid[0] = 0;
        with_hybrid_item(BRAKING, "Positive", limits, |item| {
            let wire = braking_counterexample("0");
            let mut backends =
                ["en-1", "other"].map(|name| replayed(item, refuted(name, wire.clone(), None)));
            for candidate in &backends {
                assert!(
                    matches!(&candidate.replay, Some(Recheck::Refused { code, .. }) if code == "resource_exhausted"),
                    "{:?}",
                    candidate.replay
                );
            }
            assert_eq!(compare(&mut backends), Settlement::NotCompared);
        });
    }
}
