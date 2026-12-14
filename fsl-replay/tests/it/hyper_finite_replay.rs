// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-898 finite trace-set replay through authored native clauses and documents.

mod false_claim;

use std::collections::BTreeMap;

use filament_contract_model::ClockConfiguration;
use filament_exact::{Cancel, CancelCause, LimitKind, ScalarLimits};
use fsl_eval::hyper::FiniteFalseTuple;
use fsl_replay::spine::{self, ParseRequest, SpineLimits};
use fsl_replay::{
    replay_finite_hyper_refutation, reproduce_finite_hyper_refutation, AccountingLimits,
    DependencyInput, FiniteHyperReplayFailure, FiniteHyperReplayRequest, ReplayRefusal,
    RequestClocks, SourceIdentity, SubjectBinding,
};
use fsl_semantics::model::intake::ModelPackageInput;
use fsl_semantics::model::observation::{DocumentProvision, DocumentRef};
use ix_trace_rs::trace;
use serde_json::{json, Value};

const DET: &str = "hyper Det using ep over t in Obs bounded 3 \
    forall trace a forall trace b { (a.inp = b.inp) implies (a.res = b.res) }";

struct Native {
    checked: spine::CheckedUnit,
    packages: ModelPackageInput,
    documents: DocumentProvision,
    reference: DocumentRef,
    cancel: Cancel,
}

impl Native {
    fn new(clause: &str, population: Value) -> Self {
        let source = SourceIdentity::new("test", "finite-hyper-native");
        let text = format!(
            "language \"ix:native\" edition \"1-draft\";\n\
             profile ep = \"filament.temporal.event-position.false-extension/v1\";\n\
             record Obs {{ inp: Int[0, 3]; res: Int[0, 3]; }}\n{clause}\n"
        );
        let limits = SpineLimits::default();
        let cancel = Cancel::new();
        let parsed = spine::parse(
            &ParseRequest {
                source: &source,
                path: "finite.native",
                bytes: text.as_bytes(),
            },
            limits.source,
            &cancel,
        )
        .expect("the authored native finite clause parses")
        .into_value();
        let packages = ModelPackageInput::new();
        let models = spine::select(&parsed, &packages, limits.model, &cancel)
            .expect("the native record domain needs no fabricated model subject")
            .into_value();
        let checked = spine::check(
            &parsed,
            fsl_replay::spine::UnitCheckOptions::new(
                "finite".to_owned(),
                &models,
                &DependencyInput::default(),
                limits,
                &cancel,
            ),
        )
        .expect("the authored finite clause checks and assembles")
        .into_value();
        let clocks = RequestClocks::new(BTreeMap::from([(
            "t".to_owned(),
            ClockConfiguration::EventPosition {
                sequence_authority: "obs".into(),
            },
        )]))
        .expect("the event-position clock is well formed");
        let selections = spine::request_package_selections(&clocks, &checked, &[&parsed])
            .expect("the real finite domain clock binds to its native profile");
        spine::package_with_temporal_selections(
            &checked,
            &selections,
            spine::PackageEmissionLimits::default(),
            &cancel,
        )
        .expect("the finite native package emits with its actual clock binding");
        let reference = DocumentRef {
            authority: "test".to_owned(),
            identity: "population".to_owned(),
        };
        let documents = BTreeMap::from([(
            reference.clone(),
            serde_json::to_vec(&population).expect("fixture document writes"),
        )]);
        Self {
            checked,
            packages,
            documents,
            reference,
            cancel,
        }
    }

    fn request(&self, accounting: ScalarLimits) -> FiniteHyperReplayRequest<'_, '_> {
        let claim = self
            .checked
            .package()
            .checker_record()
            .finite_hyper_clauses()
            .iter()
            .find(|clause| clause.name() == "Det")
            .and_then(|clause| clause.occurrence())
            .expect("the real assembled Det occurrence")
            .clone();
        FiniteHyperReplayRequest {
            source: self.checked.package(),
            claim,
            binding: SubjectBinding {
                universe_selectors: Vec::new(),
                packages: &self.packages,
                snapshots: &self.documents,
                initial: vec![],
                universes: vec![],
            },
            traces: self.reference.clone(),
            accounting,
            cancel: &self.cancel,
        }
    }
}

fn population(closure: &str, traces: Value) -> Value {
    json!({"format":"filament.trace-population/1", "record_type":"Obs", "closure":closure, "traces":traces})
}

fn record_trace(identity: &str, states: &[(u64, u64)]) -> Value {
    let integer = |value: u64| json!({"type": "integer", "value": value.to_string()});
    let states = states.iter().map(|(inp, res)| {
        json!({
            "type": "record",
            "name": r#"{"node":"Obs","package":"finite"}"#,
            "fields": [
                {"name": "inp", "value": integer(*inp)},
                {"name": "res", "value": integer(*res)},
            ],
        })
    });
    json!({"identity": identity, "states": states.collect::<Vec<_>>()})
}

fn deterministic_population(last: (u64, u64)) -> Value {
    population(
        "closed",
        json!([
            record_trace("a", &[(0, 0), (1, 1)]),
            record_trace("b", &[(0, 0), (1, 1)]),
            record_trace("c", &[(2, 0), last]),
        ]),
    )
}

fn refutation() -> [FiniteFalseTuple; 1] {
    [FiniteFalseTuple {
        traces: vec!["a".into(), "c".into()],
        position: 1,
    }]
}

#[trace("TC-2535", "FR-898-AC-6")]
#[test]
fn finite_hyper_refutation_replays_only_for_its_trace_tuple_and_position() {
    let native = Native::new(DET, deterministic_population((1, 2)));
    let request = native.request(AccountingLimits::default().0);
    let counterexample = refutation();
    assert!(
        replay_finite_hyper_refutation(&request, &counterexample).expect("native replay evaluates")
    );
    let evidence = reproduce_finite_hyper_refutation(&request, &counterexample)
        .expect("native evidence replay evaluates")
        .expect("the honest refutation reproduces");
    assert_eq!(evidence.counterexample(), counterexample);
    let mut edited_trace = counterexample.clone();
    edited_trace[0].traces[1] = "b".into();
    assert!(!replay_finite_hyper_refutation(&request, &edited_trace)
        .expect("known trace identities remain valid input"));
    let mut edited_position = counterexample;
    edited_position[0].position = 0;
    assert!(!replay_finite_hyper_refutation(&request, &edited_position)
        .expect("position zero is a real joint position"));
}

#[trace("TC-2535", "FR-898-AC-4", "FR-898-AC-6", "FSpec-FR-739-AC-2")]
#[test]
fn native_open_population_reproduces_only_an_actual_refutation() {
    for (last, expected) in [((1, 2), true), ((1, 1), false)] {
        let mut document = deterministic_population(last);
        document["closure"] = json!("open");
        let native = Native::new(DET, document);
        assert_eq!(
            replay_finite_hyper_refutation(
                &native.request(AccountingLimits::default().0),
                &refutation()
            )
            .expect("open native populations remain admissible"),
            expected
        );
    }
}

#[trace("TC-2535", "FR-898-AC-4", "FSpec-FR-739-AC-1")]
#[test]
fn native_identical_and_conflicting_duplicates_refuse_the_second_identity_pointer() {
    for second in [(0, 0), (0, 1)] {
        let native = Native::new(
            DET,
            population(
                "closed",
                json!([record_trace("a", &[(0, 0)]), record_trace("a", &[second]),]),
            ),
        );
        assert!(
            matches!(replay_finite_hyper_refutation(&native.request(AccountingLimits::default().0), &[]),
            Err(FiniteHyperReplayFailure::Population { pointer, trace })
                if pointer == "/traces/1/identity" && trace.as_deref() == Some("a"))
        );
    }
}

/// The same small original work cap admits a one-position false body but
/// cannot be reset at each of a thousand preceding true positions.
#[trace("TC-2535", "FR-898-AC-6")]
#[test]
fn native_replay_keeps_one_original_accounting_meter_across_positions() {
    let clause = "hyper Det using ep over t in Obs bounded 3 forall trace a { a.res = 0 }";
    let accounting = ScalarLimits {
        work_units: 64,
        ..AccountingLimits::default().0
    };
    let short = Native::new(
        clause,
        population("closed", json!([record_trace("a", &[(0, 1)])])),
    );
    let witness = |position| {
        [FiniteFalseTuple {
            traces: vec!["a".into()],
            position,
        }]
    };
    assert!(
        replay_finite_hyper_refutation(&short.request(accounting), &witness(0))
            .expect("the original cap admits the short honest refutation")
    );
    let mut states = vec![(0, 0); 1000];
    states.push((0, 1));
    let long = Native::new(
        clause,
        population("closed", json!([record_trace("a", &states)])),
    );
    assert!(
        matches!(reproduce_finite_hyper_refutation(&long.request(accounting), &witness(1000)),
        Err(FiniteHyperReplayFailure::Accounting(stop))
            if stop.limit_kind == LimitKind::WorkUnits && stop.limit == 64)
    );
}

/// No body charge is needed to refute an existential over an empty domain:
/// the original cancellation still prevents minting its empty evidence token.
#[trace("TC-2535", "FR-898-AC-4", "FR-898-AC-6")]
#[test]
fn native_cancelled_empty_existential_preserves_its_cause_and_mints_no_evidence() {
    let native = Native::new(
        "hyper Det using ep over t in Obs bounded 3 exists trace a { a.res = 0 }",
        population("closed", json!([])),
    );
    assert!(
        reproduce_finite_hyper_refutation(&native.request(AccountingLimits::default().0), &[])
            .expect("the live empty existential evaluates")
            .is_some()
    );
    native.cancel.cancel(CancelCause::Requested);
    assert!(matches!(
        reproduce_finite_hyper_refutation(&native.request(AccountingLimits::default().0), &[]),
        Err(FiniteHyperReplayFailure::Refused(ReplayRefusal::Cancelled(
            CancelCause::Requested
        )))
    ));
}
