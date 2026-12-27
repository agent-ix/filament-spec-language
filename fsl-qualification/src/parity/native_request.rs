// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native request selections in the existing parity input domain.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Component, Path};

use ix_trace_rs::implements;
use serde::Deserialize;
use serde_json::{json, Value};

use super::{BuiltCase, Cancel, CaseInputs, CompileStop, UnbuildableCause};

pub(super) enum NativeCase {
    Absent,
    Clause,
    NotSelected,
    Function(Box<BuiltCase>),
    Outcome(Box<NativeOutcome>),
}

// Check intake shape and closure only; the owner retains lowering semantics.
#[implements("FR-350-AC-78", "FR-563-AC-17")]
#[ix_trace_rs::string_edge]
fn lowering_dependencies(
    request: &Value,
    path: &str,
    read: &impl Fn(&Value) -> Result<(String, Vec<u8>), UnbuildableCause>,
) -> Result<(), UnbuildableCause> {
    let invalid = || UnbuildableCause::InvalidCall(path.to_owned());
    let source = |source: &Value| -> Result<(), UnbuildableCause> {
        let source = source.as_object().ok_or_else(invalid)?;
        if source.len() != 5
            || ["file", "authority", "identity", "document"]
                .iter()
                .any(|name| source.get(*name).and_then(Value::as_str).is_none())
            || source
                .get("formal_revision")
                .and_then(Value::as_u64)
                .is_none()
        {
            return Err(invalid());
        }
        read(&source["file"])?;
        Ok(())
    };
    source(&request["program"]["source"])?;
    for model in request
        .get("models")
        .and_then(Value::as_array)
        .ok_or_else(invalid)?
    {
        model
            .get("format")
            .and_then(Value::as_str)
            .ok_or_else(invalid)?;
        source(&model["source"])?;
    }
    if let Some(libraries) = request.get("libraries") {
        for library in libraries.as_array().ok_or_else(invalid)? {
            source(&library["source"])?;
        }
    }
    if let Some(extensions) = request.get("extensions") {
        for extension in extensions.as_array().ok_or_else(invalid)? {
            read(&extension["file"])?;
        }
    }
    if let Some(initial) = request.pointer("/tl_lowering/cross_evaluate/initial") {
        read(initial)?;
    }
    Ok(())
}

pub(super) struct NativeOutcome {
    pub(super) id: String,
    pub(super) expected: Value,
    pub(super) outcome: Result<fsl_replay::spine::CallOutcome, Box<fsl_replay::spine::RunRefusal>>,
}

#[implements(
    "FR-563-AC-17",
    "FR-563-AC-18",
    "FR-563-AC-20",
    "FR-350-AC-78",
    "FR-350-AC-80",
    "FR-1061-AC-6",
    "FR-1062-AC-4",
    "FR-1063-AC-4"
)]
#[ix_trace_rs::string_edge]
#[implements("FR-563-AC-22")]
#[implements("FR-945-AC-5")]
pub(super) fn build(
    root: &Path,
    files: &[Value],
    id: &str,
    expected: &Value,
    inputs: &mut CaseInputs,
    cancel: &Cancel,
) -> Result<NativeCase, UnbuildableCause> {
    let mut selected = None;
    let mut listed = BTreeSet::new();
    let mut has_call = false;
    let mut duplicate_path = false;
    let mut missing_path = false;
    let mut deferred = None;
    for file in files {
        let kind = file.get("kind").and_then(Value::as_str);
        has_call |= kind == Some("call");
        let Some(path) = file.get("path").and_then(Value::as_str) else {
            if kind == Some("input") {
                deferred.get_or_insert(UnbuildableCause::MissingMember("/input/files/*/path"));
            }
            missing_path = true;
            continue;
        };
        duplicate_path |= !listed.insert(path);
        if kind != Some("input") {
            continue;
        }
        let bytes = match super::named_file(root, path) {
            Ok(bytes) => bytes,
            Err(cause) => {
                deferred.get_or_insert(cause);
                continue;
            }
        };
        let document = match crate::deep_json::DeepJson::read(&bytes) {
            Ok(document) => document,
            Err(_) => {
                deferred.get_or_insert(UnbuildableCause::InvalidCall(path.to_owned()));
                continue;
            }
        };
        if document.get("format").and_then(Value::as_str)
            == Some(fsl_foundation::wire_format::WireFormat::MonitorRequest.as_str())
        {
            let input = crate::qualification::Input {
                files: serde_json::from_value(Value::Array(files.to_vec()))
                    .map_err(|_| UnbuildableCause::MissingMember("/input/files"))?,
            };
            return if crate::qualification::admits_monitor_batch(root, &input)? {
                Ok(NativeCase::NotSelected)
            } else {
                Err(UnbuildableCause::InvalidCall(path.to_owned()))
            };
        }
        if document.get("format").and_then(Value::as_str)
            != Some(fsl_foundation::wire_format::WireFormat::RunRequest.as_str())
            && !crate::runtime_owner_input::selects(&document)
        {
            continue;
        }
        if selected.is_some() {
            return Err(UnbuildableCause::DuplicateFile);
        }
        selected = Some((path, document));
    }
    if let Some(case) = named_i11(root, files)? {
        return Ok(case);
    }
    let Some((path, document)) = selected else {
        return Ok(NativeCase::Absent);
    };
    if let Some(cause) = deferred {
        return Err(cause);
    }
    if missing_path {
        return Err(UnbuildableCause::MissingMember("/input/files/*/path"));
    }
    if has_call || duplicate_path {
        return Err(UnbuildableCause::DuplicateFile);
    }
    let invalid = || UnbuildableCause::InvalidCall(path.to_owned());
    let request = &document["request"];
    let directory = Path::new(path).parent().unwrap_or(Path::new(""));
    let read = |reference: &Value| -> Result<(String, Vec<u8>), UnbuildableCause> {
        let relative = reference.as_str().ok_or_else(invalid)?;
        if Path::new(relative)
            .components()
            .any(|part| !matches!(part, Component::Normal(_)))
        {
            return Err(UnbuildableCause::UnsafePath(relative.to_owned()));
        }
        let resolved = directory.join(relative);
        let resolved = resolved.to_str().ok_or_else(invalid)?;
        if !listed.contains(resolved) {
            return Err(UnbuildableCause::MissingMember("listed native dependency"));
        }
        Ok((resolved.to_owned(), super::named_file(root, resolved)?))
    };
    if crate::lowering_run_input::admits_subset(&document) {
        request
            .pointer("/tl_lowering/clause")
            .and_then(Value::as_str)
            .filter(|name| !name.is_empty())
            .ok_or_else(invalid)?;
        lowering_dependencies(request, path, &read)?;
        return Ok(NativeCase::NotSelected);
    }
    if crate::runtime_owner_input::selects(&document)
        || crate::specialized_run_input::admits_subset(&document)
    {
        return Ok(NativeCase::NotSelected);
    }
    if !crate::native_run_input::admits_subset(&document) {
        return Err(invalid());
    }
    inputs.native_request = true;
    if request.get("sources").is_some() {
        return Err(invalid());
    }
    if request
        .get("limits")
        .and_then(Value::as_object)
        .is_some_and(|limits| limits.contains_key("s1.work_units"))
    {
        return Err(UnbuildableCause::NamedRequestRefusal(
            "s1.work_units".to_owned(),
        ));
    }
    if let Some(package) = request.get("package") {
        if request.get("program").is_some() {
            return Err(invalid());
        }
        return run_package_outcome(path, request, package, id, expected, &read, cancel);
    }
    let source = read(&request["program"]["source"]["file"])?;
    let models = request
        .get("models")
        .and_then(Value::as_array)
        .ok_or_else(invalid)?;
    let model_bytes = models
        .iter()
        .map(|model| read(&model["source"]["file"]).map(|(_, bytes)| bytes))
        .collect::<Result<Vec<_>, _>>()?;
    for name in ["libraries", "extensions"] {
        if let Some(entries) = request.get(name) {
            for entry in entries.as_array().ok_or_else(invalid)? {
                let file = if name == "extensions" {
                    &entry["file"]
                } else {
                    &entry["source"]["file"]
                };
                read(file)?;
            }
        }
    }
    if let Some(clause) = request.get("clause") {
        let clause = clause.as_object().ok_or_else(invalid)?;
        fsl_replay_spine::spine::ClauseRunSelectionWire::deserialize(
            clause.get("selection").ok_or_else(invalid)?,
        )
        .map_err(|_| invalid())?;
        let observations = clause
            .get("observations")
            .and_then(Value::as_object)
            .ok_or_else(invalid)?;
        for reference in observations.values() {
            read(reference)?;
        }
        return Ok(NativeCase::Clause);
    }
    if request["program"]
        .as_object()
        .is_none_or(|program| program.keys().any(|name| name != "source"))
        || models.iter().any(|model| {
            model.get("format").and_then(Value::as_str)
                != Some(fsl_semantics::model::domain_package::DOMAIN_PACKAGE_PROFILE)
        })
    {
        return Err(invalid());
    }
    if expected.pointer("/value/category").and_then(Value::as_str) == Some("incomplete") {
        return run_source_outcome(path, request, id, expected, &read, cancel);
    }
    // These selections change compilation or call semantics that this parity
    // adapter does not represent. They remain findings, never exemptions.
    for name in ["integer_division", "refinement_internals"] {
        if request.get(name).is_some() {
            return Err(invalid());
        }
    }
    for name in ["libraries", "extensions"] {
        if request
            .get(name)
            .is_some_and(|value| value.as_array().is_none_or(|values| !values.is_empty()))
        {
            return Err(invalid());
        }
    }
    for name in ["clocks", "limits"] {
        if request
            .get(name)
            .is_some_and(|value| value.as_object().is_none_or(|values| !values.is_empty()))
        {
            return Err(invalid());
        }
    }
    let call = request["call"].as_object().ok_or_else(invalid)?;
    if call.keys().any(|name| {
        !matches!(
            name.as_str(),
            "function" | "arguments" | "snapshot" | "evaluation"
        )
    }) {
        return Err(invalid());
    }
    for name in ["evaluation"] {
        if call
            .get(name)
            .is_some_and(|value| value.as_object().is_none_or(|values| !values.is_empty()))
        {
            return Err(invalid());
        }
    }
    inputs.sources.push(source);
    let observations = call
        .get("snapshot")
        .map(|reference| read(reference).map(|(_, bytes)| bytes))
        .transpose()?
        .into_iter()
        .collect::<Vec<_>>();
    let function = request["call"]
        .get("function")
        .and_then(Value::as_str)
        .ok_or_else(invalid)?;
    inputs.entry = function.to_owned();
    let compiled = super::compile_sources_with_models(&inputs.sources, &model_bytes, cancel)
        .map_err(|stop| match stop {
            CompileStop::Refused => UnbuildableCause::Uncompilable,
            CompileStop::Fault => UnbuildableCause::Fault,
            CompileStop::Stopped(stop) => UnbuildableCause::Stopped(std::sync::Arc::new(stop)),
        })?;
    let signature = compiled
        .checked
        .package()
        .checked()
        .functions()
        .callable(function)
        .ok_or_else(|| UnbuildableCause::UnknownFunction(function.to_owned()))?;
    let bounds = fsl_replay_spine::route::route_bounds(
        fsl_replay_base::limits::default_value_limits(),
        cancel,
    );
    let route_ctx =
        fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    let arguments = request["call"]
        .get("arguments")
        .and_then(Value::as_array)
        .ok_or_else(invalid)?;
    let mut by_name = BTreeMap::new();
    for (index, argument) in arguments.iter().enumerate() {
        let argument = argument
            .as_object()
            .ok_or(UnbuildableCause::UndecodableArgument(index))?;
        let name = argument
            .get("parameter")
            .and_then(Value::as_str)
            .ok_or(UnbuildableCause::UndecodableArgument(index))?;
        let value = argument
            .get("value")
            .ok_or(UnbuildableCause::UndecodableArgument(index))?;
        if argument.len() != 2 || by_name.insert(name, value).is_some() {
            return Err(UnbuildableCause::UndecodableArgument(index));
        }
    }
    if arguments.len() > signature.parameters().len() {
        return Err(UnbuildableCause::ExtraArgument(
            signature.parameters().len(),
        ));
    }
    let mut mapped = Vec::new();
    for (index, (name, _)) in signature
        .parameters()
        .iter()
        .take(arguments.len())
        .enumerate()
    {
        let value = by_name
            .get(name.as_str())
            .ok_or(UnbuildableCause::UndecodableArgument(index))?;
        let mapped_value = native_argument_value(
            value,
            &compiled,
            index,
            route_ctx.bounds(),
            route_ctx.builder(),
        )?;
        mapped.push(mapped_value);
    }
    let values = mapped.iter().collect::<Vec<_>>();
    super::finish_call(compiled, function, &values, &observations, cancel)
        .map(|case| NativeCase::Function(Box::new(case)))
}

#[implements("FR-563-AC-17")]
fn run_source_outcome(
    request_path: &str,
    request: &Value,
    id: &str,
    expected: &Value,
    read: &impl Fn(&Value) -> Result<(String, Vec<u8>), UnbuildableCause>,
    cancel: &Cancel,
) -> Result<NativeCase, UnbuildableCause> {
    use fsl_replay::spine::{Call, CallSnapshot, SuppliedObservation, WireArgument};

    let function = request["call"]["function"]
        .as_str()
        .ok_or_else(|| UnbuildableCause::InvalidCall(request_path.to_owned()))?;
    let raw_arguments = request["call"]["arguments"]
        .as_array()
        .ok_or_else(|| UnbuildableCause::InvalidCall(request_path.to_owned()))?;
    let mut call = Call::new(
        function.to_owned(),
        Vec::new(),
        fsl_replay_base::limits::default_value_limits(),
        filament_semantic_value::supplied_stop::SuppliedLimits::default(),
    );
    call.wire_arguments = raw_arguments
        .iter()
        .map(|argument| {
            let parameter = argument
                .get("parameter")
                .and_then(Value::as_str)
                .ok_or_else(|| UnbuildableCause::InvalidCall(request_path.to_owned()))?;
            let value = argument
                .get("value")
                .ok_or_else(|| UnbuildableCause::InvalidCall(request_path.to_owned()))?;
            Ok(WireArgument {
                parameter: parameter.to_owned(),
                value: fsl_foundation::unique_json::Deep::new(
                    native_run_value(value)
                        .ok_or_else(|| UnbuildableCause::InvalidCall(request_path.to_owned()))?,
                ),
                selected_object: None,
            })
        })
        .collect::<Result<_, UnbuildableCause>>()?;
    if let Some(snapshot) = request["call"].get("snapshot") {
        let (snapshot_path, bytes) = read(snapshot)?;
        let observation = SuppliedObservation::from_document(&snapshot_path, bytes)
            .map_err(|_| UnbuildableCause::InvalidObservations)?;
        call.snapshot = Some(CallSnapshot {
            observation,
            limits: fsl_semantics::model::observation::ObservationLimits::default(),
            admission_limits: fsl_semantics::model::population::PopulationAdmissionLimits::default(
            ),
            relationship_selection: None,
            relationship_extents: None,
            relationship_navigation: None,
        });
    }
    let (source_path, source_bytes) = read(&request["program"]["source"]["file"])?;
    let source_path = Path::new(&source_path)
        .file_name()
        .and_then(|name| name.to_str())
        .ok_or_else(|| UnbuildableCause::InvalidCall(request_path.to_owned()))?;
    let model_bytes = request["models"]
        .as_array()
        .ok_or_else(|| UnbuildableCause::InvalidCall(request_path.to_owned()))?
        .iter()
        .map(|model| read(&model["source"]["file"]).map(|(_, bytes)| bytes))
        .collect::<Result<Vec<_>, _>>()?;
    let bounds = fsl_replay_spine::route::route_bounds(
        fsl_replay_base::limits::default_value_limits(),
        cancel,
    );
    let route_ctx =
        fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    let packages = fsl_model_intake::package_input(
        model_bytes.iter().map(Vec::as_slice),
        route_ctx.bounds(),
        route_ctx.builder(),
    )
    .map_err(|failure| match failure {
        fsl_model_intake::ReadFailure::Refused(_) => {
            UnbuildableCause::InvalidCall(request_path.to_owned())
        }
        fsl_model_intake::ReadFailure::Stopped(stop) => {
            UnbuildableCause::Stopped(std::sync::Arc::new(stop))
        }
    })?;
    let identity = fsl_foundation::SourceIdentity::new("agent-ix", source_path);
    let outcome = fsl_replay::spine::run(fsl_replay::RunRequest::new(
        fsl_replay::CompileUnit {
            source: identity,
            package_name: "parity".to_owned(),
            path: source_path,
            bytes: &source_bytes,
        },
        &packages,
        &fsl_replay::spine::DependencyInput::default(),
        fsl_replay::spine::SpineLimits::default(),
        &call,
        &fsl_semantics::model::object_environment::ObjectEnvironment::default(),
        cancel,
    ))
    .map(|execution| execution.outcome);
    Ok(NativeCase::Outcome(Box::new(NativeOutcome {
        id: id.to_owned(),
        expected: expected.clone(),
        outcome,
    })))
}

fn run_package_outcome(
    request_path: &str,
    request: &Value,
    package_reference: &Value,
    id: &str,
    expected: &Value,
    read: &impl Fn(&Value) -> Result<(String, Vec<u8>), UnbuildableCause>,
    cancel: &Cancel,
) -> Result<NativeCase, UnbuildableCause> {
    use fsl_replay::spine::{Call, DomainPackages, PackageRun, PackageViews, WireArgument};

    let invalid = || UnbuildableCause::InvalidCall(request_path.to_owned());
    let request = request.as_object().ok_or_else(invalid)?;
    if request
        .keys()
        .any(|name| !matches!(name.as_str(), "models" | "package" | "call"))
    {
        return Err(invalid());
    }
    let package_reference = package_reference
        .as_object()
        .filter(|object| object.len() == 1)
        .and_then(|object| object.get("file"))
        .ok_or_else(invalid)?;
    let (package_path, package_bytes) = read(package_reference)?;
    request
        .get("models")
        .and_then(Value::as_array)
        .filter(|models| models.is_empty())
        .ok_or_else(invalid)?;
    let call_request = request
        .get("call")
        .and_then(Value::as_object)
        .ok_or_else(invalid)?;
    if call_request
        .keys()
        .any(|name| !matches!(name.as_str(), "function" | "arguments"))
    {
        return Err(invalid());
    }
    let function = call_request
        .get("function")
        .and_then(Value::as_str)
        .ok_or_else(invalid)?;
    let arguments = call_request
        .get("arguments")
        .and_then(Value::as_array)
        .ok_or_else(invalid)?;
    let wire_arguments = arguments
        .iter()
        .map(|argument| {
            let argument = argument
                .as_object()
                .filter(|argument| argument.len() == 2)
                .ok_or_else(invalid)?;
            let parameter = argument
                .get("parameter")
                .and_then(Value::as_str)
                .ok_or_else(invalid)?;
            let value = argument.get("value").ok_or_else(invalid)?;
            let value = native_run_value(value).ok_or_else(invalid)?;
            Ok(WireArgument {
                parameter: parameter.to_owned(),
                value: fsl_foundation::unique_json::Deep::new(value),
                selected_object: None,
            })
        })
        .collect::<Result<Vec<_>, UnbuildableCause>>()?;

    let bounds = fsl_replay_spine::route::route_bounds(super::PARITY_VALUES, cancel);
    let route_ctx =
        fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    let models = fsl_model_intake::package_input(
        std::iter::empty(),
        route_ctx.bounds(),
        route_ctx.builder(),
    )
    .map_err(|_| invalid())?;
    let evidence = fsl_package::checked_package_evidence(&models, &BTreeMap::new())
        .map_err(|_| UnbuildableCause::InvalidCall(package_path.clone()))?;
    let definition_catalog = fsl_semantics::library::bundle::DefinitionCatalog::default();
    let admitted = fsl_package::admit_checked_package_with_catalog(
        &package_bytes,
        &evidence,
        &definition_catalog,
        fsl_replay::spine::SpineLimits::default().imports,
        route_ctx.bounds(),
        route_ctx.builder(),
    )
    .map_err(|_| UnbuildableCause::InvalidCall(package_path))?;
    let bare = fsl_package::BarePackage::new(&admitted).with_canonical_bytes(&package_bytes);
    let mut call = Call::new(
        function.to_owned(),
        Vec::new(),
        fsl_replay_base::limits::default_value_limits(),
        filament_semantic_value::supplied_stop::SuppliedLimits::default(),
    );
    call.wire_arguments = wire_arguments;
    let outcome = fsl_replay::spine::run_package(PackageRun::new(
        &bare,
        &call,
        &fsl_semantics::model::object_environment::ObjectEnvironment::default(),
        PackageViews::Domain(DomainPackages {
            packages: &models,
            limits: fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
        }),
        cancel,
    ))
    .outcome;
    Ok(NativeCase::Outcome(Box::new(NativeOutcome {
        id: id.to_owned(),
        expected: expected.clone(),
        outcome,
    })))
}

#[implements("FR-563-AC-17")]
pub(super) fn native_run_value(value: &Value) -> Option<Value> {
    match value.get("type").and_then(Value::as_str) {
        Some("integer") => Some(json!({"integer": value.get("value")?})),
        Some("boolean") => Some(json!({"boolean": value.get("value")?})),
        Some("rational") if value.as_object()?.len() == 3 => Some(json!({
            "kind": "rational",
            "numerator": value.get("numerator")?,
            "denominator": value.get("denominator")?
        })),
        Some("sequence") if value.as_object()?.len() == 2 => Some(json!({
            "sequence": value
                .get("elements")?
                .as_array()?
                .iter()
                .map(native_run_value)
                .collect::<Option<Vec<_>>>()?
        })),
        Some("reference") => Some(json!({"reference": {
            "universe": value.get("universe")?,
            "type": value.get("object_type")?,
            "object_identity": hex_decode(value.get("identity")?.as_str()?)?
        }})),
        None => Some(json!({"population": value.get("population")?})),
        _ => None,
    }
}

fn hex_decode(text: &str) -> Option<String> {
    fn nibble(byte: u8) -> Option<u8> {
        match byte {
            b'0'..=b'9' => Some(byte - b'0'),
            b'a'..=b'f' => Some(byte - b'a' + 10),
            b'A'..=b'F' => Some(byte - b'A' + 10),
            _ => None,
        }
    }

    let encoded = text.as_bytes();
    if !encoded.len().is_multiple_of(2) {
        return None;
    }
    encoded
        .as_chunks::<2>()
        .0
        .iter()
        .map(|pair| Some((nibble(pair[0])? << 4) | nibble(pair[1])?))
        .collect::<Option<Vec<_>>>()
        .and_then(|bytes| String::from_utf8(bytes).ok())
}

/// Map a native run argument into the shared corpus-value decoder's input.
/// Forms without an exact corpus equivalent remain unbuildable.
#[implements("FR-563-AC-17", "FR-563-AC-20")]
fn native_argument_value(
    value: &Value,
    compiled: &super::CompiledSources,
    index: usize,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Value, UnbuildableCause> {
    let undecodable = || UnbuildableCause::UndecodableArgument(index);
    let object = value.as_object().ok_or_else(undecodable)?;
    match value.get("type").and_then(Value::as_str) {
        Some("integer") if object.len() == 2 => Ok(json!({
            "kind": "integer",
            "decimal": value.get("value").and_then(Value::as_str).ok_or_else(undecodable)?
        })),
        Some("boolean") if object.len() == 2 => Ok(json!({
            "kind": "boolean",
            "value": value.get("value").and_then(Value::as_bool).ok_or_else(undecodable)?
        })),
        Some("rational") if object.len() == 3 => Ok(json!({
            "kind": "rational",
            "numerator": value
                .get("numerator")
                .and_then(Value::as_str)
                .ok_or_else(undecodable)?,
            "denominator": value
                .get("denominator")
                .and_then(Value::as_str)
                .ok_or_else(undecodable)?
        })),
        Some("sequence") if object.len() == 2 => {
            let elements = value
                .get("elements")
                .and_then(Value::as_array)
                .ok_or_else(undecodable)?
                .iter()
                .map(|element| native_argument_value(element, compiled, index, bounds, storage))
                .collect::<Result<Vec<_>, _>>()?;
            Ok(json!({"kind": "sequence", "elements": elements}))
        }
        Some("reference") if object.len() == 4 => {
            native_reference_value(value, compiled, index, bounds, storage)
        }
        None if object.len() == 3 && object.contains_key("identity") => {
            native_reference_value(value, compiled, index, bounds, storage)
        }
        None if object.len() == 1 => {
            let name = value
                .get("population")
                .and_then(Value::as_str)
                .ok_or_else(undecodable)?;
            Ok(json!({"kind": "population", "name": name}))
        }
        _ => Err(undecodable()),
    }
}

#[implements("FR-563-AC-17", "FR-563-AC-20")]
fn native_reference_value(
    value: &Value,
    compiled: &super::CompiledSources,
    index: usize,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Value, UnbuildableCause> {
    let undecodable = || UnbuildableCause::UndecodableArgument(index);
    let object = value.as_object().ok_or_else(undecodable)?;
    if value.get("type").is_some_and(|kind| kind != "reference")
        || !["identity", "object_type", "universe"]
            .iter()
            .all(|key| object.contains_key(*key))
    {
        return Err(undecodable());
    }
    let identity = value
        .get("identity")
        .and_then(Value::as_str)
        .ok_or_else(undecodable)?;
    let universe = value.get("universe").ok_or_else(undecodable)?;
    let object_type = value
        .get("object_type")
        .and_then(Value::as_object)
        .filter(|object_type| object_type.len() == 2)
        .ok_or_else(undecodable)?;
    if !object_type
        .get("owner_effective_type")
        .is_some_and(Value::is_null)
    {
        return Err(undecodable());
    }
    let original = object_type
        .get("original")
        .and_then(Value::as_object)
        .filter(|original| original.len() == 2)
        .ok_or_else(undecodable)?;
    let package = original
        .get("package")
        .and_then(Value::as_str)
        .ok_or_else(undecodable)?;
    let node = original
        .get("node")
        .and_then(Value::as_str)
        .ok_or_else(undecodable)?;
    let key = fsl_semantics::model::key::model_node_key(
        package,
        "model",
        "object_type",
        node,
        bounds,
        storage,
    )
    .map_err(|stop| UnbuildableCause::Stopped(std::sync::Arc::new(stop)))?;
    let object_type = compiled
        .wire_graph
        .wire_value(&key)
        .map_err(|_| undecodable())?;
    Ok(json!({
        "kind": "reference",
        "universe": universe,
        "type": object_type,
        "object_identity": identity
    }))
}

/// Named non-function input uses the same routing predicate as Runtime. Only
/// the native caller may decode the original descriptor or admit its references.
#[implements("FR-563-AC-9", "FR-563-AC-11", "FR-1061-AC-6")]
fn named_i11(root: &Path, files: &[Value]) -> Result<Option<NativeCase>, UnbuildableCause> {
    let selected = files.iter().any(|file| {
        file.get("kind").and_then(Value::as_str) == Some("bytes")
            && file
                .get("path")
                .and_then(Value::as_str)
                .and_then(|path| super::named_file(root, path).ok())
                .is_some_and(|bytes| crate::runtime_owner_input::selects_i11_manifest(&bytes))
    });
    if !selected {
        return Ok(None);
    }
    let mut listed = BTreeSet::new();
    let mut input_count = 0;
    for file in files {
        let kind = file
            .get("kind")
            .and_then(Value::as_str)
            .ok_or(UnbuildableCause::MissingMember("/input/files/*/kind"))?;
        let path = file
            .get("path")
            .and_then(Value::as_str)
            .ok_or(UnbuildableCause::MissingMember("/input/files/*/path"))?;
        if !listed.insert(path) || kind == "call" {
            return Err(UnbuildableCause::DuplicateFile);
        }
        super::named_file(root, path)?;
        if kind == "input" {
            input_count += 1;
            if input_count > 1 {
                return Err(UnbuildableCause::DuplicateFile);
            }
        }
    }
    if input_count == 0 {
        return Err(UnbuildableCause::MissingMember("input"));
    }
    Ok(Some(NativeCase::NotSelected))
}

#[cfg(test)]
mod corpus_subject_tests {
    use super::*;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-350-AC-78", "FR-350-AC-80", "FR-563-AC-17")]
    fn lowering_and_plan_are_unselected_beside_a_genuine_function_case() {
        let root = tempfile::tempdir().unwrap();
        std::fs::write(root.path().join("unit.native"),
            "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\nfunction f using v(): Boolean pure { true }\n").unwrap();
        let base = json!({"format":"native-run/1","request":{"models":[],
            "program":{"source":{"file":"unit.native","authority":"test","identity":"parity","document":"Parity","formal_revision":1}}}});
        std::fs::write(root.path().join("start.json"), b"{}").unwrap();
        let mut vectors = Vec::new();
        for (name, member) in [
            ("function", json!({"call":{"function":"f","arguments":[]}})),
            ("lowering", json!({"tl_lowering":{"clause":"Low"}})),
            (
                "plan",
                json!({"synthesis":{"declaration":"Reach","initial":"start.json"}}),
            ),
        ] {
            let mut request = base.clone();
            request["request"]
                .as_object_mut()
                .unwrap()
                .extend(member.as_object().unwrap().clone());
            let filename = format!("{name}.json");
            std::fs::write(
                root.path().join(&filename),
                serde_json::to_vec(&request).unwrap(),
            )
            .unwrap();
            let mut files = json!([
                {"kind":"source","path":"unit.native"},{"kind":"input","path":filename}
            ]);
            if name == "plan" {
                files
                    .as_array_mut()
                    .unwrap()
                    .push(json!({"kind":"input","path":"start.json"}));
            }
            vectors.push(
                json!({"id":name,"subject":{"consumer_type":"runtime","operation":"run"},
                "applicability":{"consumer_types":["runtime"]},"input":{"files":files},
                "expected":{"disposition":"value","value":true}}),
            );
        }
        std::fs::write(
            root.path().join("complete-v1.json"),
            serde_json::to_vec(&json!({"vectors":vectors})).unwrap(),
        )
        .unwrap();
        let cases = super::super::corpus_units(root.path(), &Cancel::new(), None).unwrap();
        assert_eq!(cases.units.len(), 1, "the function still builds");
        assert_eq!(cases.units[0].id, "function");
        assert_eq!(cases.not_selected, 2);
        assert!(
            cases.unbuildable.is_empty(),
            "no finding for non-function subjects"
        );
        assert!(
            cases.native_outcomes.is_empty(),
            "no non-function outcome comparison"
        );

        let mut mixed = base;
        mixed["request"]["call"] = json!({"function":"f","arguments":[]});
        mixed["request"]["tl_lowering"] = json!({"clause":"Low"});
        let malformed = json!({"id":"mixed","input":{"files":[
            {"kind":"source","path":"unit.native"}, {"kind":"input","path":"mixed.json"}
        ]},"expected":{"disposition":"value","value":null}});
        for bytes in [
            serde_json::to_vec(&mixed).unwrap(),
            b"{invalid-json".to_vec(),
            br#"{"format":"native-run/1","request":{"models":[],"program":{"source":{"file":"unit.native"}},"tl_lowering":null}}"#.to_vec(),
            br#"{"format":"native-run/1","request":{"models":[],"program":{"source":{"file":"unit.native"}},"tl_lowering":{}}}"#.to_vec(),
        ] {
            std::fs::write(root.path().join("mixed.json"), bytes).unwrap();
            let mut inputs = CaseInputs::default();
            assert!(super::super::build_corpus_case(
                    root.path(),
                    None,
                    &malformed,
                    &mut inputs,
                    &Cancel::new(),
                ).is_err(), "malformed or mixed input cannot become an unselected case");
        }
    }

    #[test]
    #[trace("FR-350-AC-78", "FR-563-AC-17")]
    fn lowering_parity_exclusion_requires_valid_source_and_closed_readable_dependencies() {
        let root = tempfile::tempdir().unwrap();
        std::fs::write(root.path().join("unit.native"), b"owner checks semantics").unwrap();
        std::fs::write(root.path().join("start.json"), b"{}").unwrap();
        let base = json!({"format":"native-run/1","request":{"models":[],
            "program":{"source":{"file":"unit.native","authority":"test","identity":"parity","document":"Parity","formal_revision":1}},
            "tl_lowering":{"clause":"Low","cross_evaluate":{"initial":"start.json","max_steps":1}}}});
        let files = json!([
            {"kind":"source","path":"unit.native"},{"kind":"input","path":"lowering.json"},
            {"kind":"input","path":"start.json"}
        ]);
        let construct = |document: &Value, files: Value| {
            std::fs::write(
                root.path().join("lowering.json"),
                serde_json::to_vec(document).unwrap(),
            )
            .unwrap();
            super::super::build_corpus_case(
                root.path(),
                None,
                &json!({"id":"lowering","input":{"files":files},"expected":{"disposition":"value","value":null}}),
                &mut CaseInputs::default(),
                &Cancel::new(),
            )
        };
        assert!(matches!(construct(&base, files.clone()), Ok(None)));
        for (pointer, value) in [
            ("/request/program/source", json!({})),
            ("/request/program/source/authority", json!(9)),
            ("/request/program/source/formal_revision", json!("1")),
            ("/request/program/source/file", json!("../unit.native")),
            ("/request/program/source/file", json!("/unit.native")),
            ("/request/program/source/file", json!("unlisted.native")),
            (
                "/request/tl_lowering/cross_evaluate/initial",
                json!("../start.json"),
            ),
            (
                "/request/tl_lowering/cross_evaluate/initial",
                json!("/start.json"),
            ),
            (
                "/request/tl_lowering/cross_evaluate/initial",
                json!("unlisted.json"),
            ),
            ("/request/tl_lowering/cross_evaluate/initial", json!({})),
            (
                "/request/models",
                json!([{ "format":"semantic-ir/2.0.0", "source":{} }]),
            ),
            ("/request/libraries", json!([{ "source":{} }])),
            ("/request/extensions", json!([{ "file":"unlisted.json" }])),
        ] {
            let mut document = base.clone();
            if pointer == "/request/libraries" || pointer == "/request/extensions" {
                document["request"][pointer.rsplit('/').next().unwrap()] = value;
            } else {
                *document.pointer_mut(pointer).unwrap() = value;
            }
            assert!(construct(&document, files.clone()).is_err(), "{pointer}");
        }
        let mut omitted = files.clone();
        omitted.as_array_mut().unwrap().remove(0);
        assert!(matches!(
            construct(&base, omitted),
            Err(UnbuildableCause::MissingMember("listed native dependency"))
        ));
        std::fs::remove_file(root.path().join("unit.native")).unwrap();
        assert!(matches!(
            construct(&base, files.clone()),
            Err(UnbuildableCause::UnreadableFile(_))
        ));
        std::fs::write(root.path().join("unit.native"), b"owner checks semantics").unwrap();
        std::fs::remove_file(root.path().join("start.json")).unwrap();
        assert!(matches!(
            construct(&base, files),
            Err(UnbuildableCause::UnreadableFile(_))
        ));
    }
}

#[cfg(test)]
mod i11_tests {
    use ix_trace_rs::trace;

    use super::*;

    #[test]
    #[trace("FR-1061-AC-6", "FR-563-AC-9")]
    fn named_caller_parity_selection_does_not_decode_original_input() {
        let root = tempfile::tempdir().unwrap();
        std::fs::write(root.path().join("manifest"), b"refund-fixture/1\n").unwrap();
        std::fs::write(
            root.path().join("descriptor"),
            b"opaque invalid native input",
        )
        .unwrap();
        let files = [
            json!({"kind":"bytes","path":"manifest"}),
            json!({"kind":"input","path":"descriptor"}),
        ];
        let mut inputs = CaseInputs::default();
        assert!(matches!(
            build(
                root.path(),
                &files,
                "fixture",
                &Value::Null,
                &mut inputs,
                &Cancel::new()
            ),
            Ok(NativeCase::NotSelected)
        ));
        assert!(!inputs.native_request);
        assert!(inputs.entry.is_empty());
        assert!(inputs.sources.is_empty());
    }

    #[test]
    #[trace("FR-1061-AC-6", "FR-563-AC-11", "FR-563-AC-17")]
    fn named_caller_ambiguous_missing_and_escaping_provisions_are_unbuildable() {
        let root = tempfile::tempdir().unwrap();
        for (name, bytes) in [
            ("manifest", b"refund-fixture/1".as_slice()),
            ("descriptor", b"{}"),
            (
                "second",
                br#"{"format":"native-run/1","request":{"call":{}}}"#,
            ),
            ("call", b"{}"),
        ] {
            std::fs::write(root.path().join(name), bytes).unwrap();
        }
        let marker = json!({"kind":"bytes","path":"manifest"});
        let descriptor = json!({"kind":"input","path":"descriptor"});
        let mut cases = vec![
            (
                vec![marker.clone()],
                UnbuildableCause::MissingMember("input"),
            ),
            (
                vec![
                    marker.clone(),
                    descriptor.clone(),
                    json!({"kind":"input","path":"second"}),
                ],
                UnbuildableCause::DuplicateFile,
            ),
            (
                vec![marker.clone(), descriptor.clone(), descriptor.clone()],
                UnbuildableCause::DuplicateFile,
            ),
            (
                vec![
                    marker.clone(),
                    descriptor.clone(),
                    json!({"kind":"call","path":"call"}),
                ],
                UnbuildableCause::DuplicateFile,
            ),
            (
                vec![marker.clone(), descriptor.clone(), json!({"kind":"bytes"})],
                UnbuildableCause::MissingMember("/input/files/*/path"),
            ),
            (
                vec![
                    marker.clone(),
                    descriptor.clone(),
                    json!({"kind":"bytes","path":"../escape"}),
                ],
                UnbuildableCause::UnsafePath("../escape".to_owned()),
            ),
            (
                vec![
                    marker,
                    descriptor,
                    json!({"kind":"bytes","path":"unreadable"}),
                ],
                UnbuildableCause::UnreadableFile("unreadable".to_owned()),
            ),
        ];
        for (files, expected) in cases.drain(..) {
            let mut inputs = CaseInputs::default();
            let cause = match build(
                root.path(),
                &files,
                "fixture",
                &Value::Null,
                &mut inputs,
                &Cancel::new(),
            ) {
                Err(cause) => cause,
                Ok(_) => panic!("invalid native caller provisions cannot become NotSelected"),
            };
            assert_eq!(cause, expected);
        }
    }

    #[test]
    #[trace("FR-563-AC-17")]
    fn selected_function_defects_without_named_manifest_remain_unbuildable() {
        let root = tempfile::tempdir().unwrap();
        let request = json!({"format":"native-run/1","request":{"program":{"source":{"file":"unlisted.native"}},"models":[],"call":{"function":"inc","arguments":[]}}});
        std::fs::write(
            root.path().join("function"),
            serde_json::to_vec(&request).unwrap(),
        )
        .unwrap();
        std::fs::write(
            root.path().join("second"),
            serde_json::to_vec(&request).unwrap(),
        )
        .unwrap();
        std::fs::write(root.path().join("call"), b"{}").unwrap();
        let function = json!({"kind":"input","path":"function"});
        for (files, expected) in [
            (
                vec![function.clone()],
                UnbuildableCause::MissingMember("listed native dependency"),
            ),
            (
                vec![function.clone(), json!({"kind":"input","path":"second"})],
                UnbuildableCause::DuplicateFile,
            ),
            (
                vec![function.clone(), json!({"kind":"call","path":"call"})],
                UnbuildableCause::DuplicateFile,
            ),
        ] {
            let mut inputs = CaseInputs::default();
            let cause = match build(
                root.path(),
                &files,
                "fixture",
                &Value::Null,
                &mut inputs,
                &Cancel::new(),
            ) {
                Err(cause) => cause,
                Ok(_) => panic!("selected function input cannot become NotSelected"),
            };
            assert_eq!(cause, expected);
        }
        let mut malformed = request;
        malformed["request"]["unknown"] = json!(true);
        std::fs::write(
            root.path().join("function"),
            serde_json::to_vec(&malformed).unwrap(),
        )
        .unwrap();
        let mut inputs = CaseInputs::default();
        assert!(
            matches!(build(root.path(), &[function], "fixture", &Value::Null, &mut inputs, &Cancel::new()), Err(UnbuildableCause::InvalidCall(path)) if path == "function")
        );
    }
}

#[cfg(test)]
mod back004_tests {
    use super::super::{Cancel, ParityInputs, ParityLimits, UnbuildableCause};
    use filament_eval::ExecutionBackendChoice;
    use fsl_eval::execution::Interpreter;
    use ix_trace_rs::trace;
    use serde_json::Value;
    use std::collections::BTreeSet;

    fn focused_corpus(ids: &[&str]) -> tempfile::TempDir {
        let root = tempfile::tempdir().expect("temporary corpus root");
        let corpus_path = "proposals/conformance-corpus-v1/fixtures/complete-v1.json";
        let mut corpus: Value = serde_json::from_slice(
            filament_specification::published_file(corpus_path).expect("pinned complete corpus"),
        )
        .expect("complete corpus JSON");
        let selected = ids.iter().copied().collect::<BTreeSet<_>>();
        let vectors = corpus["vectors"]
            .as_array()
            .expect("corpus vector list")
            .iter()
            .filter(|vector| {
                vector
                    .get("id")
                    .and_then(Value::as_str)
                    .is_some_and(|id| selected.contains(id))
            })
            .cloned()
            .collect::<Vec<_>>();
        assert_eq!(vectors.len(), ids.len(), "every requested vector is pinned");
        for vector in &vectors {
            for file in vector["input"]["files"].as_array().expect("input files") {
                let path = file["path"].as_str().expect("fixture path");
                let source = format!("proposals/conformance-corpus-v1/fixtures/{path}");
                let bytes = filament_specification::published_file(&source)
                    .unwrap_or_else(|| panic!("pinned fixture is published: {source}"));
                let destination = root.path().join(path);
                std::fs::create_dir_all(destination.parent().expect("fixture parent"))
                    .expect("fixture directories");
                std::fs::write(destination, bytes).expect("fixture bytes");
            }
        }
        corpus["vectors"] = serde_json::json!(vectors);
        std::fs::write(
            root.path().join("complete-v1.json"),
            serde_json::to_vec(&corpus).expect("focused corpus JSON"),
        )
        .expect("focused corpus file");
        root
    }

    fn report(ids: &[&str]) -> super::super::ParityReport {
        let root = focused_corpus(ids);
        let mut inputs = ParityInputs::new(root.path());
        inputs.count = 0;
        let interpreter = Interpreter;
        let backends = [(
            ExecutionBackendChoice::Jit,
            &interpreter as &dyn fsl_eval::execution::SuppliedBackend,
            None,
        )];
        super::super::run_parity(&backends, &inputs, &ParityLimits::default(), &Cancel::new())
            .expect("focused parity run completes")
    }

    #[test]
    #[trace("FR-563-AC-17", "FR-563-AC-20", "FR-563-AC-21", "FR-945-AC-4")]
    fn fr945_back004_positive_scalar_and_collection_vectors_match() {
        let ids = [
            "V1-BACK-004-positive-boolean-source",
            "V1-BACK-004-positive-boolean-package",
            "V1-BACK-004-positive-integer-source",
            "V1-BACK-004-positive-integer-package",
            "V1-BACK-004-positive-rational-source",
            "V1-BACK-004-positive-rational-package",
            "V1-BACK-004-positive-collection-source",
            "V1-BACK-004-positive-collection-package",
        ];
        let report = report(&ids);
        assert_eq!(report.exit_code(), 0, "{report:#?}");
        assert_eq!(
            report.units, 8,
            "four source parity units and four package outcomes are counted"
        );
        assert_eq!(report.native_outcomes.len(), 4, "all package cases execute");
        assert!(report.unbuildable.is_empty(), "{report:#?}");
        assert!(report.native_outcomes.iter().all(|outcome| outcome.matched));
    }

    #[test]
    #[trace("FR-563-AC-17", "FR-945-AC-5")]
    fn fr945_back004_zero_work_refusals_name_the_retired_setting() {
        let ids = [
            "V1-BACK-004-refusal-boolean-source",
            "V1-BACK-004-refusal-boolean-package",
            "V1-BACK-004-refusal-integer-source",
            "V1-BACK-004-refusal-integer-package",
            "V1-BACK-004-refusal-rational-source",
            "V1-BACK-004-refusal-rational-package",
            "V1-BACK-004-refusal-collection-source",
            "V1-BACK-004-refusal-collection-package",
        ];
        let report = report(&ids);
        assert_eq!(report.unbuildable.len(), 8, "{report:#?}");
        assert!(report.unbuildable.iter().all(|case| case.expected_refusal));
        assert!(report.native_outcomes.is_empty(), "{report:#?}");
        assert!(report.unbuildable.iter().all(|case| matches!(
            &case.cause,
            UnbuildableCause::NamedRequestRefusal(limit)
                if limit == "s1.work_units"
        )));
        let corpus: Value = serde_json::from_slice(
            filament_specification::published_file(
                "proposals/conformance-corpus-v1/fixtures/complete-v1.json",
            )
            .expect("pinned complete corpus"),
        )
        .expect("complete corpus JSON");
        for id in ids {
            let vector = report
                .unbuildable
                .iter()
                .find(|case| case.id == id)
                .expect("the vector is retained as a named refusal");
            assert!(vector.expected_refusal, "{id}");
            let expected = corpus["vectors"]
                .as_array()
                .expect("corpus vectors")
                .iter()
                .find(|vector| vector["id"] == id)
                .expect("pinned refusal vector")["expected"]["value"]
                .clone();
            assert_eq!(expected["category"], "refusal", "{id}");
            assert_eq!(expected["diagnostics"][0]["code"], "invalid-request", "{id}");
            assert!(
                expected["diagnostics"][0]["message"]
                    .as_str()
                    .is_some_and(|message| message.contains("s1.work_units")),
                "{id}: {expected}"
            );
            assert!(expected["result"].is_null(), "{id}");
        }
    }

    #[test]
    #[trace("FR-563-AC-17", "FR-945-AC-4")]
    fn fr945_back004_package_route_preserves_shape_and_safe_path_refusals() {
        let root = tempfile::tempdir().expect("temporary root");
        let files = [serde_json::json!({"kind": "input", "path": "request.json"})];
        for (request, expected) in [
            (
                serde_json::json!({
                    "format": "native-run/1",
                    "request": {
                        "models": [],
                        "package": {"file": "../outside.json"},
                        "call": {"function": "Flag", "arguments": []}
                    }
                }),
                UnbuildableCause::UnsafePath("../outside.json".to_owned()),
            ),
            (
                serde_json::json!({
                    "format": "native-run/1",
                    "request": {
                        "models": [],
                        "package": {"file": "values.package.json", "unexpected": true},
                        "call": {"function": "Flag", "arguments": []}
                    }
                }),
                UnbuildableCause::InvalidCall("request.json".to_owned()),
            ),
        ] {
            std::fs::write(
                root.path().join("request.json"),
                serde_json::to_vec(&request).expect("request JSON"),
            )
            .expect("write request");
            let mut inputs = super::super::CaseInputs::default();
            let actual = match super::build(
                root.path(),
                &files,
                "package-shape",
                &Value::Null,
                &mut inputs,
                &Cancel::new(),
            ) {
                Err(cause) => cause,
                Ok(_) => panic!("invalid package routes stay refused"),
            };
            assert_eq!(actual, expected);
        }
    }
}
