// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1051 guard and corpus support for EN-5 certificates: settle a claim,
//! check a (changed) certificate document through the in-process check
//! entry, and change a member of every product key of a document. Shared by
//! `probability_value_guard` and `false_claim_probability`.

use crate::long_run_support::limits;
use crate::prob_world::World;
use base64::Engine as _;
use filament_exact::Cancel;
use fsl_analyze::analyze::claim_identity;
use fsl_analyze::analyze::{analyze_items, exact_probabilistic_item, Engines};
use fsl_foundation::RequestIndex;
use fsl_replay::{
    ExactProbabilityCertificateCheck, ModelCheckLimits, ProbabilityCertificateRule,
    ProbabilityDocumentError, TerminalValue,
};
use serde_json::Value;

/// The terminal value the analyzer settles claim `name` of `world` to.
pub(crate) fn settled(world: &World, name: &str) -> TerminalValue {
    let analysis_request = world.request(name, ModelCheckLimits::default());
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let root = crate::route::TestRoot::new();
    let record = analyze_items(
        &Engines::fsl().expect("the analyzer engines are available"),
        vec![exact_probabilistic_item(
            RequestIndex::new(0),
            analysis_request,
            crate::route::value_limits(),
        )],
        root.bounds().cancel(),
        &root.exec(),
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut output_admission,
    )
    .expect("the explicit analysis request admits its output")
    .remove(0);
    match record.settlement {
        fsl_analyze::analyze::AnalysisSettlement::Terminal(terminal) => terminal.into_value(),
        other => panic!("{name} settles: {other:?}"),
    }
}

/// The proof document of claim `name` of `world`, as JSON.
pub(crate) fn proof(world: &World, name: &str) -> Value {
    let bytes = super::long_run_certificate::produce(world, name);
    serde_json::from_slice(&bytes).expect("a certificate document is JSON")
}

/// The in-process check of `document` for claim `name` of `world`.
pub(crate) fn check(
    world: &World,
    name: &str,
    document: &Value,
) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
    let subject = world.checker();
    let item = claim_identity(world.claim(name)).expect("the claim has a checked identity");
    subject.check_document(
        world.package.checked().probabilistic_model().claims(),
        &item,
        &serde_json::to_vec(document).expect("the document encodes"),
        limits(),
        &Cancel::new(),
    )
}

/// The rule a check rejected with, or what else it returned.
pub(crate) fn rejected_rule(
    checked: &Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError>,
) -> Option<ProbabilityCertificateRule> {
    match checked {
        Ok(ExactProbabilityCertificateCheck::Rejected(rejection)) => Some(rejection.rule),
        _ => None,
    }
}

/// Whether `checked` accepted the document.
pub(crate) fn accepted(
    checked: &Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError>,
) -> bool {
    matches!(checked, Ok(ExactProbabilityCertificateCheck::Accepted(_)))
}

/// The FR-196 product key `text` encodes, when it is one: URL-safe base64
/// of canonical JSON whose first member names the key form.
pub(crate) fn decoded_key(text: &str) -> Option<Value> {
    let bytes = base64::engine::general_purpose::URL_SAFE_NO_PAD
        .decode(text)
        .ok()?;
    let key: Value = serde_json::from_slice(&bytes).ok()?;
    (key[0] == "filament.probability-product-key/v1").then_some(key)
}

/// The product key a document row's `state` names.
pub(crate) fn product_key(state: &Value) -> fsl_replay::ProbabilityProductKey {
    fsl_replay::ProbabilityProductKey::from_canonical_bytes(
        base64::engine::general_purpose::URL_SAFE_NO_PAD
            .decode(state.as_str().expect("a key is base64 text"))
            .expect("a key is URL-safe base64"),
    )
}

/// `key` as a document names it: base64 of its canonical encoding.
pub(crate) fn encoded_key(key: &Value) -> Value {
    let bytes = filament_canonical::to_vec(key, filament_canonical::Limits::new(u64::MAX))
        .expect("a product key re-encodes canonically");
    Value::String(base64::engine::general_purpose::URL_SAFE_NO_PAD.encode(bytes))
}

/// Apply `change` to every product key `document` names, in any member, so
/// the changed document stays consistent with itself.
pub(crate) fn change_every_key(document: &mut Value, change: &dyn Fn(&mut Value)) {
    match document {
        Value::String(text) => {
            if let Some(mut key) = decoded_key(text) {
                change(&mut key);
                *document = encoded_key(&key);
            }
        }
        Value::Array(rows) => rows
            .iter_mut()
            .for_each(|row| change_every_key(row, change)),
        Value::Object(members) => members
            .values_mut()
            .for_each(|member| change_every_key(member, change)),
        _ => {}
    }
}

/// Replace each `(from, to)` in every text of `value`, keys included.
fn replace_text(value: &mut Value, replacements: &[(&str, &str)]) {
    match value {
        Value::String(text) => {
            for (from, to) in replacements {
                *text = text.replace(from, to);
            }
        }
        Value::Array(rows) => rows
            .iter_mut()
            .for_each(|row| replace_text(row, replacements)),
        Value::Object(members) => members
            .values_mut()
            .for_each(|member| replace_text(member, replacements)),
        _ => {}
    }
}

/// `document` written for another claim of the same model: each `(from, to)`
/// replaced in every identity (a conditional document's parts carry their
/// own) and in every product key, whose formula monitor names the claim. The
/// values, ranks and rows are unchanged, so the result is self-consistent
/// wherever the two claims share their product.
pub(crate) fn retarget(document: &Value, replacements: &[(&str, &str)]) -> Value {
    let mut retargeted = document.clone();
    change_every_key(&mut retargeted, &|key| replace_text(key, replacements));
    replace_text(&mut retargeted, replacements);
    retargeted
}

/// A canonical rational member.
pub(crate) fn rational(numerator: i64, denominator: i64) -> Value {
    serde_json::json!({
        "numerator": numerator.to_string(),
        "denominator": denominator.to_string()
    })
}

/// Whether analysis leaves claim `name` of `world` unproved: it refutes it,
/// or settles it no terminal at all (a disposal), but never `proved`.
pub(crate) fn never_proved(world: &World, name: &str) -> bool {
    let analysis_request = world.request(name, ModelCheckLimits::default());
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let root = crate::route::TestRoot::new();
    let record = analyze_items(
        &Engines::fsl().expect("the analyzer engines are available"),
        vec![exact_probabilistic_item(
            RequestIndex::new(0),
            analysis_request,
            crate::route::value_limits(),
        )],
        root.bounds().cancel(),
        &root.exec(),
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut output_admission,
    )
    .expect("the explicit analysis request admits its output")
    .remove(0);
    record
        .terminal()
        .is_none_or(|terminal| !matches!(terminal.value(), TerminalValue::Proved { .. }))
}
