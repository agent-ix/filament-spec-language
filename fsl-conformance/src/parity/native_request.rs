// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native request selections in the existing parity input domain.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Component, Path};

use ix_trace_rs::implements;
use serde::Deserialize;
use serde_json::{json, Value};

use super::{BuiltCase, CallSchemas, Cancel, CaseInputs, CompileStop, UnbuildableCause};

pub(super) enum NativeCase {
    Absent,
    Clause,
    NotSelected,
    Function(Box<BuiltCase>),
}

#[implements("FR-563-AC-17", "FR-563-AC-18", "FR-1062-AC-4", "FR-1063-AC-4")]
#[ix_trace_rs::string_edge]
pub(super) fn build(
    root: &Path,
    files: &[Value],
    schemas: Option<&CallSchemas>,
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
    if crate::runtime_owner_input::selects(&document)
        || crate::specialized_run_input::admits_subset(&document)
    {
        return Ok(NativeCase::NotSelected);
    }
    if !crate::native_run_input::admits_subset(&document) {
        return Err(invalid());
    }
    inputs.native_request = true;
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
    if request.get("package").is_some() || request.get("sources").is_some() {
        return Err(invalid());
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
        fsl_replay::spine::ClauseRunSelectionWire::deserialize(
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
            "function" | "arguments" | "snapshot" | "accounting" | "evaluation"
        )
    }) {
        return Err(invalid());
    }
    for name in ["accounting", "evaluation"] {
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
        })?;
    let signature = compiled
        .checked
        .package()
        .graph()
        .callable(function)
        .ok_or_else(|| UnbuildableCause::UnknownFunction(function.to_owned()))?;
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
    if arguments.len() > signature.parameters.len() {
        return Err(UnbuildableCause::ExtraArgument(signature.parameters.len()));
    }
    let schemas = schemas.ok_or(UnbuildableCause::Fault)?;
    let mut mapped = Vec::new();
    for (index, (name, _)) in signature
        .parameters
        .iter()
        .take(arguments.len())
        .enumerate()
    {
        let value = by_name
            .get(name.as_str())
            .ok_or(UnbuildableCause::UndecodableArgument(index))?;
        let object = value
            .as_object()
            .ok_or(UnbuildableCause::UndecodableArgument(index))?;
        if object.len() != 2 {
            return Err(UnbuildableCause::UndecodableArgument(index));
        }
        let mapped_value = match value.get("type").and_then(Value::as_str) {
            Some("integer") => {
                json!({"kind":"integer", "decimal":value["value"].as_str().ok_or(UnbuildableCause::UndecodableArgument(index))?})
            }
            Some("boolean") => {
                json!({"kind":"boolean", "value":value["value"].as_bool().ok_or(UnbuildableCause::UndecodableArgument(index))?})
            }
            _ => return Err(UnbuildableCause::UndecodableArgument(index)),
        };
        if !schemas.admits_argument(&mapped_value) {
            return Err(UnbuildableCause::UndecodableArgument(index));
        }
        mapped.push(mapped_value);
    }
    let values = mapped.iter().collect::<Vec<_>>();
    super::finish_call(compiled, function, &values, &observations)
        .map(|case| NativeCase::Function(Box::new(case)))
}
