// SPDX-License-Identifier: AGPL-3.0-or-later
//! Ordered qualification of the public item-local abstraction export.

use std::collections::{BTreeMap, BTreeSet};

use fsl_foundation::identity_text::WireLimits;
use fsl_foundation::runtime_value_path_wire::OccurrenceWire;
use fsl_foundation::unique_json::{self, Deep};
use fsl_package::{BoundItem, ExportRefusal};
use fsl_replay::{spine, CallerLimits, Cancel};
use fsl_semantics::check::{
    AbstractionKey, BindingValueViews, CheckedBinding, RustReceiver, ValueView,
};
use ix_trace_rs::implements;
use serde::Serialize;

use super::{Execution, Failure, InputKind, Inputs, Partition};

#[derive(Serialize)]
struct Projection<'a> {
    items: Vec<Row<'a>>,
}

#[derive(Serialize)]
#[serde(tag = "status", rename_all = "kebab-case")]
enum Row<'a> {
    Bound {
        item: OccurrenceWire,
        bindings: Vec<Binding<'a>>,
    },
    Refused {
        item: OccurrenceWire,
        code: &'static str,
        cause: &'static str,
        kind: &'static str,
        elements: Vec<Element<'a>>,
        #[serde(skip_serializing_if = "Option::is_none")]
        operation: Option<String>,
    },
}

#[derive(Serialize)]
struct Declaration<'a> {
    package: &'a str,
    node: &'a str,
}

#[derive(Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
enum Key<'a> {
    Object {
        declaration: Declaration<'a>,
    },
    Population {
        declaration: Declaration<'a>,
    },
    Relationship {
        declaration: Declaration<'a>,
    },
    Frame {
        declaring: Declaration<'a>,
        operation: &'a str,
    },
}

#[derive(Serialize)]
struct Element<'a> {
    key: Key<'a>,
    model: &'a str,
}

#[derive(Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
enum Binding<'a> {
    Object {
        key: Declaration<'a>,
        rust_type: &'a str,
        fields: BTreeMap<&'a str, &'a str>,
        value_views: BTreeMap<&'a str, ViewExport<'a>>,
    },
    Population {
        key: Declaration<'a>,
        collection: &'a str,
    },
    Relationship {
        key: Declaration<'a>,
        collection: &'a str,
        source: &'a str,
        target: &'a str,
        source_position: Option<&'a str>,
        target_position: Option<&'a str>,
    },
    Frame {
        declaring: Declaration<'a>,
        operation: &'a str,
        function: &'a str,
        receiver: &'a str,
        parameters: BTreeMap<&'a str, &'a str>,
        parameter_views: BTreeMap<&'a str, ViewExport<'a>>,
        result_view: Option<ViewExport<'a>>,
        frame_nodes: Option<FrameNodes>,
    },
}

#[derive(Serialize)]
struct FrameNodes {
    frame: String,
    anchor: String,
}

#[derive(Serialize)]
struct ViewExport<'a> {
    value_type: String,
    members: BTreeMap<&'a str, ViewMemberExport<'a>>,
}

#[derive(Serialize)]
struct ViewMemberExport<'a> {
    rust_name: &'a str,
    view: Box<ViewExport<'a>>,
}

#[implements("FR-350-AC-81")]
#[implements("FR-350-AC-86")]
pub(super) fn execute(
    inputs: &Inputs<'_>,
    limits: &CallerLimits,
    cancel: &Cancel,
) -> Result<Execution, Failure> {
    let mut paths = BTreeSet::new();
    for (file, _) in &inputs.files {
        let path = super::safe_input_path(&file.path, "/input/files")?;
        if !paths.insert(path) {
            return Err(Failure::decode(
                "/input/files",
                "duplicate listed input path",
            ));
        }
        if !matches!(
            file.kind,
            InputKind::Source | InputKind::Model | InputKind::Input
        ) {
            return Err(Failure::decode(
                "/input/files",
                "export-bindings reads source, model and input files",
            ));
        }
    }
    let (source, bytes) = inputs.one(InputKind::Source)?;
    let (_, selectors) = inputs.one(InputKind::Input)?;
    let shape = unique_json::read(selectors).map_err(|error| Failure::decode("/input", error))?;
    let rows = shape
        .as_array()
        .ok_or_else(|| Failure::decode("/input", "selectors must be an ordered array"))?;
    for (index, row) in rows.iter().enumerate() {
        if !row.is_object() {
            return Err(Failure::decode(
                format!("/input/{index}"),
                "a selector must be an object",
            ));
        }
    }
    let bounds = fsl_replay_spine::route::route_bounds(limits.value, cancel);
    let exec = fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    let wire_limits = WireLimits::new(&bounds, exec.builder());
    let selectors: Vec<OccurrenceWire> = serde_json::from_slice(selectors)
        .map_err(|error| Failure::decode("/input", error.to_string()))?;
    let items = selectors
        .into_iter()
        .enumerate()
        .map(|(index, selector)| {
            selector
                .read(&wire_limits)
                .map_err(|error| wire_failure(&exec, format!("/input/{index}"), error))
        })
        .collect::<Result<Vec<_>, _>>()?;
    let packages = match fsl_model_intake::package_input(inputs.models(), &bounds, exec.builder()) {
        Ok(packages) => packages,
        Err(fsl_model_intake::ReadFailure::Stopped(stop)) => {
            return Err(super::kernel_stop_failure(&exec, stop));
        }
        Err(fsl_model_intake::ReadFailure::Refused(refusal)) => {
            return super::compile_refusal(&fsl_replay::ReplayRefusal::DomainPackages(Box::new(
                refusal,
            )))
        }
    };
    let source_identity = fsl_foundation::SourceIdentity::new("agent-ix", &source.path);
    let parsed = match spine::parse(
        &spine::ParseRequest {
            source: &source_identity,
            path: &source.path,
            bytes,
        },
        limits.spine.source,
        cancel,
    ) {
        Ok(parsed) => parsed.into_value(),
        Err(failure) => return super::front_end_failure(failure),
    };
    let selected = match spine::select(
        &parsed,
        &packages,
        limits.spine.model,
        &bounds,
        exec.builder(),
    ) {
        Ok(selected) => selected.into_value(),
        Err(failure) => return super::front_end_failure(failure),
    };
    let dependencies = spine::DependencyInput::default();
    let checked = match spine::check(
        &parsed,
        spine::UnitCheckOptions::new(
            "qualification".to_owned(),
            &selected,
            &dependencies,
            limits.spine,
            &bounds,
            exec.builder(),
        ),
    ) {
        Ok(checked) => checked.into_value(),
        Err(failure) => return super::front_end_failure(failure),
    };
    let _emitted = match spine::package(&checked, limits.spine.package, cancel) {
        Ok(emitted) => emitted.into_value(),
        Err(failure) => return super::front_end_failure(failure),
    };
    let results = fsl_package::export_bindings(checked.package(), &items, &bounds, exec.builder())
        .map_err(|stop| stop_failure(&exec, stop))?;
    let projection = Projection {
        items: results
            .iter()
            .map(|result| project(result, &wire_limits))
            .collect::<Result<_, _>>()
            .map_err(|error| project_failure(&exec, error))?,
    };
    let actual = serde_json::to_value(projection).map_err(|error| fault(error.to_string()))?;
    let bytes = fsl_foundation::canonical_json::encode_value(&actual)
        .map_err(|error| fault(error.to_string()))?;
    Ok(Execution {
        actual: Deep::new(actual),
        bytes: Some(bytes),
        partition: Partition::Result,
    })
}

#[implements("FR-350-AC-81")]
fn project<'a>(
    result: &'a Result<BoundItem, ExportRefusal>,
    wire: &WireLimits<'_>,
) -> Result<Row<'a>, ProjectFailure> {
    match result {
        Ok(bound) => Ok(Row::Bound {
            item: OccurrenceWire::of(&bound.item, wire).map_err(ProjectFailure::from)?,
            bindings: bound
                .bindings
                .iter()
                .map(|entry| binding(entry, &bound.value_views, wire))
                .collect::<Result<_, _>>()?,
        }),
        Err(refusal @ ExportRefusal::Unbound { item, elements }) => Ok(Row::Refused {
            item: OccurrenceWire::of(item, wire).map_err(ProjectFailure::from)?,
            code: refusal.code().as_str(),
            cause: "missing-name",
            kind: "unbound",
            elements: elements
                .iter()
                .map(|element| Element {
                    key: key(&element.key),
                    model: &element.package,
                })
                .collect(),
            operation: None,
        }),
        Err(refusal @ ExportRefusal::UnknownItem { item }) => Ok(Row::Refused {
            item: OccurrenceWire::of(item, wire).map_err(ProjectFailure::from)?,
            code: refusal.code().as_str(),
            cause: "missing-name",
            kind: "unknown-item",
            elements: Vec::new(),
            operation: None,
        }),
        Err(refusal @ ExportRefusal::ForeignOperation { item, operation }) => Ok(Row::Refused {
            item: OccurrenceWire::of(item, wire).map_err(ProjectFailure::from)?,
            code: refusal.code().as_str(),
            cause: "operation-link",
            kind: "foreign-operation",
            elements: Vec::new(),
            operation: Some(operation.clone()),
        }),
        Err(refusal @ ExportRefusal::MissingOperationFrame { item, operation }) => {
            Ok(Row::Refused {
                item: OccurrenceWire::of(item, wire).map_err(ProjectFailure::from)?,
                code: refusal.code().as_str(),
                cause: "operation-link",
                kind: "missing-operation-frame",
                elements: Vec::new(),
                operation: Some(operation.clone()),
            })
        }
        Err(ExportRefusal::Fault(error)) => Err(ProjectFailure::Fault(fault(format!("{error:?}")))),
    }
}

enum ProjectFailure {
    Stop(filament_exact::Stop),
    Fault(Failure),
}

impl From<fsl_foundation::value_wire::ValueWireError> for ProjectFailure {
    fn from(error: fsl_foundation::value_wire::ValueWireError) -> Self {
        match error {
            fsl_foundation::value_wire::ValueWireError::Stopped(stop) => Self::Stop(stop),
            error => Self::Fault(fault(error.to_string())),
        }
    }
}

impl From<filament_exact::Stop> for ProjectFailure {
    fn from(stop: filament_exact::Stop) -> Self {
        Self::Stop(stop)
    }
}

#[implements("FR-350-AC-81")]
fn declaration(key: &filament_checked::key::DeclarationKey) -> Declaration<'_> {
    Declaration {
        package: &key.package,
        node: &key.node,
    }
}

#[implements("FR-350-AC-81")]
fn key(key: &AbstractionKey) -> Key<'_> {
    match key {
        AbstractionKey::Object(key) => Key::Object {
            declaration: declaration(key),
        },
        AbstractionKey::Population(key) => Key::Population {
            declaration: declaration(key),
        },
        AbstractionKey::Relationship(key) => Key::Relationship {
            declaration: declaration(key),
        },
        AbstractionKey::Frame(key) => Key::Frame {
            declaring: declaration(&key.declaring),
            operation: key.operation.as_str(),
        },
    }
}

#[implements("FR-350-AC-81")]
fn binding<'a>(
    (key, binding): &'a (AbstractionKey, CheckedBinding),
    value_views: &'a [(AbstractionKey, BindingValueViews)],
    wire: &WireLimits<'_>,
) -> Result<Binding<'a>, ProjectFailure> {
    let views = value_views
        .iter()
        .find(|(view_key, _)| view_key == key)
        .map(|(_, views)| views);
    match (key, binding) {
        (AbstractionKey::Object(key), CheckedBinding::Object(binding)) => Ok(Binding::Object {
            key: declaration(key),
            rust_type: binding.rust_type.as_str(),
            fields: binding
                .fields
                .iter()
                .map(|(name, field)| (name.as_str(), field.as_str()))
                .collect(),
            value_views: views
                .into_iter()
                .flat_map(|views| views.fields.iter())
                .map(|(name, view)| Ok((name.as_str(), view_export(view, wire)?)))
                .collect::<Result<_, ProjectFailure>>()?,
        }),
        (AbstractionKey::Population(key), CheckedBinding::Population(binding)) => {
            Ok(Binding::Population {
                key: declaration(key),
                collection: binding.collection.as_str(),
            })
        }
        (AbstractionKey::Relationship(key), CheckedBinding::Relationship(binding)) => {
            Ok(Binding::Relationship {
                key: declaration(key),
                collection: binding.collection.as_str(),
                source: binding.source.as_str(),
                target: binding.target.as_str(),
                source_position: binding.source_position.as_ref().map(|field| field.as_str()),
                target_position: binding.target_position.as_ref().map(|field| field.as_str()),
            })
        }
        (AbstractionKey::Frame(key), CheckedBinding::Frame(checked)) => {
            let binding = checked.binding();
            let frame_nodes = checked
                .frame_nodes()
                .map(|nodes| -> Result<FrameNodes, ProjectFailure> {
                    Ok(FrameNodes {
                        frame: node_text(&nodes.frame(), wire)?,
                        anchor: node_text(&nodes.anchor(), wire)?,
                    })
                })
                .transpose()?;
            Ok(Binding::Frame {
                declaring: declaration(&key.declaring),
                operation: key.operation.as_str(),
                function: binding.function.as_str(),
                receiver: match &binding.receiver {
                    RustReceiver::SelfValue => "self",
                    RustReceiver::Parameter(parameter) => parameter.as_str(),
                },
                parameters: binding
                    .parameters
                    .iter()
                    .map(|(name, parameter)| (name.as_str(), parameter.as_str()))
                    .collect(),
                parameter_views: views
                    .into_iter()
                    .flat_map(|views| views.parameters.iter())
                    .map(|(name, view)| Ok((name.as_str(), view_export(view, wire)?)))
                    .collect::<Result<_, ProjectFailure>>()?,
                result_view: views
                    .and_then(|views| views.result.as_ref())
                    .map(|view| view_export(view, wire))
                    .transpose()?,
                frame_nodes,
            })
        }
        _ => Err(ProjectFailure::Fault(fault(
            "exported binding kind differs from its model key",
        ))),
    }
}

fn view_export<'a>(
    view: &'a ValueView,
    wire: &WireLimits<'_>,
) -> Result<ViewExport<'a>, ProjectFailure> {
    Ok(ViewExport {
        value_type: node_text(&view.type_node, wire)?,
        members: view
            .members
            .iter()
            .map(|(name, member)| {
                Ok((
                    name.as_str(),
                    ViewMemberExport {
                        rust_name: member.rust_name.as_str(),
                        view: Box::new(view_export(&member.view, wire)?),
                    },
                ))
            })
            .collect::<Result<_, ProjectFailure>>()?,
    })
}

#[implements("FR-350-AC-81")]
fn node_text(
    node: &filament_exact::NodeKey,
    wire: &WireLimits<'_>,
) -> Result<String, ProjectFailure> {
    fsl_foundation::identity_text::node_text(node, wire).map_err(ProjectFailure::from)
}

fn stop_failure(exec: &fsl_eval::context::EvalContext<'_>, stop: filament_exact::Stop) -> Failure {
    match exec.portable_stop(stop, None) {
        Ok(record) => match Failure::stopped(*record, exec.bounds(), exec.builder()) {
            Ok(failure) => failure,
            Err(stop) => Failure::unclassified_kernel_stop(stop),
        },
        Err(not_stop) => Failure::unclassified_kernel_stop(not_stop.0),
    }
}

fn wire_failure(
    exec: &fsl_eval::context::EvalContext<'_>,
    pointer: String,
    error: fsl_foundation::value_wire::ValueWireError,
) -> Failure {
    match error {
        fsl_foundation::value_wire::ValueWireError::Stopped(stop) => stop_failure(exec, stop),
        error => Failure::decode(pointer, error.to_string()),
    }
}

fn project_failure(exec: &fsl_eval::context::EvalContext<'_>, error: ProjectFailure) -> Failure {
    match error {
        ProjectFailure::Stop(stop) => stop_failure(exec, stop),
        ProjectFailure::Fault(failure) => failure,
    }
}

#[implements("FR-350-AC-81")]
fn fault(message: impl Into<String>) -> Failure {
    Failure {
        code: "qualification_fault",
        cause: Some("binding-export"),
        pointer: String::new(),
        message: message.into(),
        stopped: None,
    }
}

#[cfg(test)]
mod tests;
