// SPDX-License-Identifier: AGPL-3.0-or-later
//! Private canonical inputs for the fixed Undefined source-run fixture.
use fsl_replay_spine::spine::{
    default_accounting, ClauseRunRequest, ClauseRunSelection, ClauseRunSource, DependencyInput,
    OverObject, SpineLimits, TraceInput,
};
use fsl_semantics::model::intake::{ModelPackageDocument, ModelPackageInput};
use fsl_semantics::model::observation::{DocumentRef, ObservationLimits};
use serde_json::json;
use std::collections::BTreeMap;
pub(crate) fn source() -> fsl_foundation::SourceIdentity {
    fsl_foundation::SourceIdentity::new("agent-ix", "clause-run-fixture")
}
pub(crate) fn document_identity_json(label: &DocumentRef) -> serde_json::Value {
    json!({
        "authority": label.authority,
        "identity": label.identity,
    })
}
/// The shared `ClauseRunRequest` shape for a config-version unit: `unit` and
/// `packages` (either the base unit or a unit extending it) supply the
/// program, `path` names it for diagnostics, and every other member is the
/// same across every config-version test.
pub(crate) fn config_version_request_for(
    unit: String,
    packages: fsl_semantics::model::intake::ModelPackageInput,
    path: &str,
    selection: ClauseRunSelection,
) -> ClauseRunRequest {
    ClauseRunRequest {
        clocks: Default::default(),
        source: ClauseRunSource::Program {
            identity: source(),
            path: path.to_owned(),
            bytes: unit.into_bytes(),
        },
        packages,
        dependencies: DependencyInput::default(),
        snapshots: BTreeMap::new(),
        invocations: BTreeMap::new(),
        selection,
        package_name: "fixture".to_owned(),
        limits: SpineLimits::default(),
        observation_limits: ObservationLimits::default(),
        accounting: default_accounting(1_000_000),
    }
}
pub(crate) fn config_version_document_ref(identity: &str) -> DocumentRef {
    DocumentRef {
        authority: "test".to_owned(),
        identity: identity.to_owned(),
    }
}
/// Builds `name`'s `DocumentRef`, calls `build` with it to produce the
/// document's bytes (a document's own identity fields, but never its digest,
/// are named inside its bytes), then relabels with the real digest computed
/// over those bytes.
pub(crate) fn document_ref_and_bytes(
    name: &str,
    build: impl FnOnce(&DocumentRef) -> Vec<u8>,
) -> (DocumentRef, Vec<u8>) {
    let label = config_version_document_ref(name);
    let bytes = build(&label);
    (label, bytes)
}
#[cfg(test)]
#[path = "../../fsl-semantics/tests/support/receiver_frames.rs"]
pub(crate) mod fixture;

pub(crate) fn type_of(name: &str) -> String {
    format!("ix://{PACKAGE}/{name}")
}

pub(crate) fn population() -> String {
    type_of("counters")
}

/// The unit selecting the fixture's package for `operations`, and its
/// package input.
#[cfg(test)]
pub(crate) fn unit_and_packages(
    operations: &[&str],
) -> (String, fsl_semantics::model::intake::ModelPackageInput) {
    let document = serde_json::to_vec(&fixture::document(operations, &[])).expect("fixture");
    let packages = fsl_model_intake::package_input([document.as_slice()]).unwrap();
    let unit = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         model Counters = {package:?};\n\
         {posts}",
        package = fixture::PACKAGE,
        posts = fixture::posts(operations).replace("M::", "Counters::"),
    );
    (unit, packages)
}

pub(crate) fn counter(key: &str, value: i64) -> serde_json::Value {
    json!({
        "key": key, "type": type_of("Counter"),
        "fields": {
            "counter_id": {"integer": "1"},
            "value": {"integer": value.to_string()},
            "step": {"integer": "0"},
        },
    })
}

pub(crate) fn snapshot(
    label: &DocumentRef,
    observation: &str,
    objects: &[serde_json::Value],
) -> Vec<u8> {
    json!({
        "format": "filament.state.snapshot/v1",
        "identity": document_identity_json(label),
        "observation": observation,
        "model": {"identity": PACKAGE},
        "populations": [{"population": population(), "complete": true, "objects": objects}],
    })
    .to_string()
    .into_bytes()
}
pub(crate) const TEMPORAL_MOD_UNDEFINED: &str =
    "\nfunction temporal_mod_undefined using v(n: Integer): Boolean pure { 3 mod (2 - n) >= 0 }\n";
/// The `Counter` unit and a request for `selection` over snapshots with
/// `c1.value` at each of `values`, in the order the trace names them.
#[cfg(test)]
pub(crate) fn request_from_source(
    profile: &str,
    clauses: &str,
    differential: bool,
    selection: impl FnOnce(&[DocumentRef]) -> ClauseRunSelection,
    values: &[i64],
) -> ClauseRunRequest {
    try_request(profile, clauses, differential, selection, values).expect("valid temporal inputs")
}

// This one package and source are checked against the original TC-1043
// builders in fixed_input_tests. No external test module is linked into the
// feature build. The dev test compares the neutral input to the adapter's
// validated output. The source run performs its normal semantic admission.
const PACKAGE: &str = "test/orders";

pub(crate) fn fixed_packages() -> Result<ModelPackageInput, String> {
    let bytes = include_bytes!("undefined_counter.json");
    let length = u64::try_from(bytes.len()).map_err(|error| error.to_string())?;
    filament_canonical::read(bytes, length).map_err(|error| error.to_string())?;
    let document = ModelPackageDocument::from_value(
        serde_json::from_slice(bytes).map_err(|error| error.to_string())?,
    );
    document
        .check_collection_maxima(u32::MAX)
        .map_err(|error| format!("counter collection limit: {error:?}"))?;
    if document.tree().pointer("/package/identity").and_then(serde_json::Value::as_str)
        != Some(PACKAGE)
    {
        return Err("counter fixture has the wrong package identity".into());
    }
    let mut packages = ModelPackageInput::new();
    packages.insert(PACKAGE.to_owned(), document, length).map_err(|error| error.to_string())?;
    Ok(packages)
}

pub(crate) fn fixed_unit() -> String {
    format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         model Counters = {PACKAGE:?};\n\
         post DoneNoop using v on Counters::Counter::noop {{ true }}\n"
    )
}

fn try_request(
    profile: &str,
    clauses: &str,
    differential: bool,
    selection: impl FnOnce(&[DocumentRef]) -> ClauseRunSelection,
    values: &[i64],
) -> Result<ClauseRunRequest, String> {
    let text = fixed_unit();
    let packages = fixed_packages()?;
    // The profile declaration belongs to the header, before any clause.
    let header = "profile v = \"filament.value.complete/v1\";\n";
    if !text.contains(header) {
        return Err("counter source is missing the value profile".into());
    }
    let mut text = text.replacen(header, &format!("{header}{profile}"), 1);
    text.push_str(clauses);
    let documents: Vec<(DocumentRef, Vec<u8>)> = values
        .iter()
        .enumerate()
        .map(|(position, value)| {
            document_ref_and_bytes(&format!("counter-{position}"), |label| {
                snapshot(label, "current", &[counter("c1", *value)])
            })
        })
        .collect();
    let labels: Vec<DocumentRef> = documents.iter().map(|(label, _)| label.clone()).collect();
    let selection = selection(&labels);
    if differential {
        let ClauseRunSelection::Temporal { name, .. } = &selection else {
            return Err("a differential case must select one temporal clause".into());
        };
        text = text
            .lines()
            .filter(|line| {
                let mut words = line.split_whitespace();
                words.next() != Some("temporal") || words.next() == Some(name.as_str())
            })
            .collect::<Vec<_>>()
            .join("\n");
        text.push('\n');
    }
    if text.contains("refusingCount(") {
        text.push_str("function refusingCount using v(n: Integer): Zero pure { count<Zero>(m in ints(sequence[n]): m > 0) }\n");
    }
    if text.contains("InUnitAny(") {
        text.push_str(
            "function InUnit using v(x: Int[0, 1]): Boolean pure { x >= 0 }\n\
             function InUnitAny using v(x: Int[0, 3]): Boolean pure { InUnit(x) }\n",
        );
    }
    if text.contains("temporal_mod_undefined(") {
        text.push_str(TEMPORAL_MOD_UNDEFINED);
    }
    let mut request =
        config_version_request_for(text, packages, "counter-temporal.native", selection);
    for (label, bytes) in documents {
        request.snapshots.insert(label.clone(), bytes);
    }
    Ok(request)
}
pub(crate) fn over(key: &str) -> OverObject {
    OverObject {
        population: fsl_semantics::model::key::PopulationKey::decode(type_of("counters")),
        key: key.to_owned(),
    }
}

#[cfg(test)]
pub(crate) fn temporal_clock_selections(
    identity: &fsl_foundation::SourceIdentity,
    path: &str,
    bytes: &[u8],
) -> Vec<fsl_package_base::TemporalClockSelection> {
    try_clock_selections(identity, path, bytes).expect("valid temporal clock selections")
}

pub(crate) fn try_clock_selections(
    identity: &fsl_foundation::SourceIdentity,
    path: &str,
    bytes: &[u8],
) -> Result<Vec<fsl_package_base::TemporalClockSelection>, String> {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    use fsl_forms::DeclarationForm;
    use fsl_package::{ClockConfiguration, TemporalClockSelection};

    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        identity.clone(),
        path,
        bytes,
        fsl_cst::SyntaxLimits::default(),
    )
    .map_err(|error| format!("counter source parse failed: {error:?}"))?;
    let unit = fsl_forms::build_unit(&parsed)
        .map_err(|error| format!("counter source forms failed: {error:?}"))?;
    let profiles = &unit.selections().profiles;
    let mut selections = Vec::new();
    for form in unit.forms().iter() {
        let DeclarationForm::Temporal(clause) = form.form() else {
            continue;
        };
        let selected = profiles
            .iter()
            .find(|profile| profile.selection.alias == clause.profile.alias)
            .ok_or_else(|| "the temporal profile is not selected".to_owned())?;
        let clock = match selected.selection.identity.as_str() {
            "filament.temporal.event-position.false-extension/v1" => {
                ClockConfiguration::EventPosition {
                    sequence_authority: "counter-event-sequence".into(),
                }
            }
            "filament.temporal.timestamped-event.finite-window/v1" => {
                ClockConfiguration::TimestampedEvent {
                    timestamp_unit: "ms".into(),
                }
            }
            "filament.temporal.fixed-sample.false-extension/v1" => {
                ClockConfiguration::FixedSample {
                    epoch: fsl_package::ClockExactNumber::Integer {
                        decimal: "0".into(),
                    },
                    period: fsl_package::ClockExactNumber::Integer {
                        decimal: "1".into(),
                    },
                    unit: "sample".into(),
                }
            }
            _ => continue,
        };
        selections.push(fsl_package::temporal_clock_selection(
            parsed.source().reference().clone(),
            form.span(),
            clock,
        ));
    }
    Ok(selections)
}

pub(crate) const UNDEFINED_PROFILE: &str =
    "profile t = \"filament.temporal.event-position.false-extension/v1\";\n";
pub(crate) const UNDEFINED_CLAUSE: &str =
    "temporal Undefined using t over (c: Counters::Counter) clock \"model-steps\" \
     on origin { always[0,2] holds(temporal_mod_undefined(c.value)) }\n";

/// The one canonical request shared by the four existing upper oracles.
pub(crate) fn undefined_finite_request() -> Result<ClauseRunRequest, String> {
    try_request(
        UNDEFINED_PROFILE,
        UNDEFINED_CLAUSE,
        false,
        |labels| ClauseRunSelection::Temporal {
            name: "Undefined".to_owned(),
            trace: TraceInput::Finite(labels.to_vec()),
            over: over("c1"),
            ledger: None,
        },
        &[0, 1, 2],
    )
}
