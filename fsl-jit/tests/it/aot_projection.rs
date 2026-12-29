// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checked source-to-projection tests using the actual package and exact kernel.

use filament_eval::{
    result_wire, CallFailure, Evaluation, FamilyOutcome, SessionLimits, StopAtStep,
};
use filament_exact::{
    Cancel, CancelCause, LimitKind, Origin, Outcome, Role, SemanticStop, Stop, StorageBudget,
    StorageClass, Undefined, Value,
};
use filament_semantic_value::checking::CheckMode;
use filament_semantic_value::location::ExpressionLocation;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::execution::{CallLimits, PrepareLimits, PrepareSteps, PreparedCall};
use fsl_foundation::identity_text::WireLimits;
use fsl_foundation::value_wire::encode_element;
use fsl_package::contract_model::{NativeJoinLocus, NativeJoinLocusSource};
use fsl_package::input_preparation::InputPreparation;
use fsl_package::{
    AnalysisView, BarePackage, BareSupply, CheckedPackage, EmitLimits, OriginalPackageRead,
    V2ReadLimits,
};
use fsl_plan::aot::framing::{self, Binding, FrameBudget, FrameError};
use fsl_plan::aot::{
    lower_reader_function, with_embedded_function, ContentDigest, EmbeddedAuthorities,
    EmbeddedFunction, ExecutionHalt, FamilyResultOwner, FamilyResultRegistry, NativeCallCodec,
    NativeResultOwners, Projection, ProjectionError, ReaderInput, RuntimePlan, RuntimeState,
    StaticNativeResultLeafAuthorities,
};
use fsl_plan::{BlockId, CallKind, FunctionId, Instr, OpId, Rep, Terminator};
use fsl_semantics::library::bundle::DefinitionCatalog;
use fsl_semantics::library::LibraryName;
use fsl_semantics::model::intake::ModelPackageInput;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use ix_trace_rs::trace;

use crate::common::{
    bounds, int, interpreted_over, interpreted_stopping, name, package_of, package_with_mode,
    rendered, supplied_run, with_ctx, ROOMY,
};

#[path = "aot_projection/generated_fixture.rs"]
mod generated_fixture;

const BYTE_LIMIT: usize = 1 << 20;
const LITERAL: &str = "1208925819614629174706179";

fn native_result_owners<'a>(
    bounds: &'a filament_exact::Bounds,
    storage: &'a StorageBudget,
    types: &'a filament_semantic_value::declaration::TypeEnvironment,
) -> NativeResultOwners<'a, StaticNativeResultLeafAuthorities<'static>> {
    let family = FamilyResultOwner::new(
        FamilyResultRegistry::new(&[]).expect("empty fixture family registry"),
        bounds,
        storage,
        types,
    );
    let leaves = StaticNativeResultLeafAuthorities::new(&[], &[], &[], &[])
        .expect("empty fixture leaf registry");
    NativeResultOwners::new(leaves, family)
}

fn native_result_owners_with_locations<'a>(
    bounds: &'a filament_exact::Bounds,
    storage: &'a StorageBudget,
    types: &'a filament_semantic_value::declaration::TypeEnvironment,
    expression_locations: &'a [ExpressionLocation],
) -> NativeResultOwners<'a, StaticNativeResultLeafAuthorities<'a>> {
    let family = FamilyResultOwner::new(
        FamilyResultRegistry::new(&[]).expect("empty fixture family registry"),
        bounds,
        storage,
        types,
    );
    let leaves = StaticNativeResultLeafAuthorities::with_expression_locations(
        &[],
        &[],
        &[],
        &[],
        expression_locations,
    )
    .expect("fixture native leaf registry");
    NativeResultOwners::new(leaves, family)
}

fn native_result_bytes(
    result: &Result<Evaluation, CallFailure>,
    owners: &impl filament_eval::result_wire::ResultOwners,
) -> Vec<u8> {
    let mut bytes = Vec::new();
    let mut writer = filament_canonical::Writer::new(
        &mut bytes,
        filament_canonical::Limits::new(BYTE_LIMIT as u64),
    );
    result_wire::write_result(result, owners, &mut writer)
        .expect("native result uses the shared result codec");
    writer.finish().expect("complete native result");
    bytes
}

fn native_request_bytes(
    arguments: &[Value],
    live_occurrences: u64,
    request_id: u64,
    binding: &Binding,
    wire: WireLimits<'_>,
) -> Vec<u8> {
    let argument_text = arguments
        .iter()
        .map(|value| {
            encode_element(value, &wire)
                .expect("exact argument")
                .get()
                .to_owned()
        })
        .collect::<Vec<_>>();
    let mut request = Vec::new();
    let mut budget = FrameBudget::new(4096, 8192);
    framing::write_native_request(
        &mut request,
        &mut budget,
        request_id,
        framing::Kind::Call,
        binding,
        &wire,
        |writer| {
            writer.begin_array().map_err(|error| error.to_string())?;
            for argument in &argument_text {
                writer.string(argument).map_err(|error| error.to_string())?;
            }
            writer.end_array().map_err(|error| error.to_string())
        },
        |writer| {
            writer
                .integer(i128::from(live_occurrences))
                .map_err(|error| error.to_string())
        },
        |writer| writer.null().map_err(|error| error.to_string()),
    )
    .expect("canonical request frame")
    .expect("request members encode");
    request
}

fn interpreted_call_with_session(
    package: &CheckedPackage,
    argument_count: usize,
    bounds: &filament_exact::Bounds,
    live_occurrences: u64,
) -> Result<Evaluation, CallFailure> {
    let arguments = match argument_count {
        0 => Vec::new(),
        1 => vec![int(8)],
        2 => vec![int(8), int(8)],
        _ => unreachable!("fixture only constructs up to two arguments"),
    };
    let mut run = supplied_run(bounds);
    with_ctx(bounds, None, |context| {
        fsl_eval::value::call_checked_package_with_session_limits(
            package,
            &name("same"),
            arguments,
            &ObjectEnvironment::default(),
            context,
            &mut run,
            SessionLimits {
                live_occurrences,
                ..SessionLimits::default()
            },
        )
    })
}

fn original_read(package: &CheckedPackage) -> OriginalPackageRead<'_> {
    fsl_package::read_original_package(
        package,
        LibraryName::new("fixture").expect("library identity"),
        &ModelPackageInput::new(),
        V2ReadLimits::fixture(),
        EmitLimits::fixture(),
        &Cancel::new(),
    )
    .expect("strict read of the source package's original E5")
}

#[test]
#[trace("FR-1059-AC-3", "FR-1059-AC-7")]
fn aot_projection_executes_option_operations_with_interpreter_parity() {
    let package = package_of(
        "function has using v(x: Boolean): Boolean pure { \
         let option = Some(x) in if present(option) then value(option) else false }",
    );
    let original = original_read(&package);
    let graph = package.checker_record();
    let value_bounds = bounds(ROOMY);
    let storage = StorageBudget::new(StorageClass::Workspace, 1 << 24);
    let wire = WireLimits::new(&value_bounds, &storage);
    let checked = graph
        .checked()
        .functions()
        .function_state(0)
        .expect("checked function");
    let body = checked.body();
    let (node, origin, _) = graph
        .occurrences(&value_bounds, &storage)
        .expect("checked occurrences")
        .find(|(_, _, occurrence)| *occurrence == body.location())
        .expect("body occurrence");
    let occurrence = OccurrenceKey::new(node, origin);
    let prepare = PrepareLimits::default();
    let cancel = Cancel::new();
    let mut meter = PrepareSteps::new(&prepare, &cancel);
    let projection = Projection::lower_source(&[(&occurrence, 0)], &original, &wire, &mut meter)
        .expect("checked option operations are projected through the shared executor");
    assert_eq!(projection.check_embedded_function().unwrap().0, 0);
    let kernel_operations = projection
        .functions()
        .iter()
        .flat_map(|function| &function.blocks)
        .flat_map(|block| &block.instrs)
        .filter(|instruction| matches!(instruction, Instr::Kernel { .. }))
        .count();
    assert!(kernel_operations >= 2, "Some and present are both lowered");
    let runtime = RuntimePlan::bind(
        &projection,
        &original,
        WireLimits::new(&value_bounds, &storage),
    )
    .expect("bind option executor calls");
    for value in [true, false] {
        let argument = [Value::Boolean(value)];
        let expected = interpreted_stopping(&package, "has", &argument, ROOMY, None);
        let actual = run_projected_entry(&projection, &runtime, "has", &argument, &value_bounds);
        assert_eq!(actual.result, expected.result);
    }

    let missing = package_with_mode(
        "function missing using v(): Boolean pure { let option: Option<Boolean> = none in value(option) }",
        CheckMode::Kernel,
    );
    let original = original_read(&missing);
    let graph = missing.checker_record();
    let body = graph
        .checked()
        .functions()
        .function_state(0)
        .expect("checked missing-option function")
        .body();
    let (node, origin, _) = graph
        .occurrences(&value_bounds, &storage)
        .expect("checked missing-option occurrence")
        .find(|(_, _, location)| *location == body.location())
        .expect("missing-option body occurrence");
    let occurrence = OccurrenceKey::new(node, origin);
    let mut meter = PrepareSteps::new(&prepare, &cancel);
    let projection = Projection::lower_source(&[(&occurrence, 0)], &original, &wire, &mut meter)
        .expect("None payload read is projected");
    let runtime = RuntimePlan::bind(
        &projection,
        &original,
        WireLimits::new(&value_bounds, &storage),
    )
    .expect("bind None payload read");
    let expected = interpreted_over(&missing, "missing", &[], &value_bounds, None)
        .expect("interpreter returns a stopped evaluation");
    let actual = run_projected_result(&projection, &runtime, "missing", &[], &value_bounds)
        .expect("projection returns a stopped evaluation");
    assert!(matches!(
        &actual.outcome,
        FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(SemanticStop::Undefined(
            Undefined::NoneValue
        ))))
    ));
    assert!(matches!(
        &expected.outcome,
        FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(SemanticStop::Undefined(
            Undefined::NoneValue
        ))))
    ));
    assert_eq!(actual.location, expected.location);
    let actual_stop = actual.stop.as_ref().expect("projection stop record");
    let expected_stop = expected.stop.as_ref().expect("interpreter stop record");
    assert_eq!(actual_stop.location, expected_stop.location);
    assert_eq!(actual_stop.frames, expected_stop.frames);
    assert_eq!(actual_stop.depth, expected_stop.depth);
    assert_eq!(actual_stop.canonical, expected_stop.canonical);
}

fn run_projected_entry(
    projection: &Projection,
    runtime: &RuntimePlan<'_>,
    entry: &str,
    arguments: &[Value],
    bounds: &filament_exact::Bounds,
) -> crate::common::Run {
    rendered(run_projected_result(
        projection, runtime, entry, arguments, bounds,
    ))
}

fn run_projected_result(
    projection: &Projection,
    runtime: &RuntimePlan<'_>,
    entry: &str,
    arguments: &[Value],
    bounds: &filament_exact::Bounds,
) -> Result<Evaluation, CallFailure> {
    let function = &projection.functions()[projection.check_embedded_function().unwrap().0];
    let mut run = supplied_run(bounds);
    with_ctx(bounds, None, |context| {
        runtime.call_function(
            0,
            PreparedCall {
                entry: &name(entry),
                arguments,
                environment: &ObjectEnvironment::default(),
                limits: &CallLimits {
                    session: SessionLimits::default(),
                },
                ctx: context,
                run: &mut run,
                cancel: bounds.cancel(),
            },
            |_, runtime, state, words| {
                let mut slots = vec![0; function.slots.len()];
                for (index, parameter) in function.params.iter().enumerate() {
                    if let Some(parameter) = parameter {
                        slots[parameter.0] = words[index];
                    }
                }
                let mut current = BlockId(0);
                loop {
                    let block = &function.blocks[current.0];
                    for instruction in &block.instrs {
                        match instruction {
                            Instr::Const { dst, word } => slots[dst.0] = *word,
                            Instr::Kernel { dst, op, args } => {
                                let operands =
                                    (*args).map(|slot| slot.map_or(0, |slot| slots[slot.0]));
                                slots[dst.0] =
                                    runtime.invoke(*op, state, (operands[0], operands[1]))?;
                            }
                            _ => panic!("option fixture contains only checked kernel instructions"),
                        }
                    }
                    match &block.end {
                        Terminator::Return(slot) => return Ok(slots[slot.0]),
                        Terminator::Jump(edge) => {
                            transfer_edge(function, edge, &mut slots);
                            current = edge.to;
                        }
                        Terminator::Branch {
                            on,
                            then,
                            otherwise,
                            ..
                        } => {
                            let edge = if slots[on.0] != 0 { then } else { otherwise };
                            transfer_edge(function, edge, &mut slots);
                            current = edge.to;
                        }
                        _ => panic!("option fixture has no calls or tail calls"),
                    }
                }
            },
        )
    })
}

fn transfer_edge(function: &fsl_plan::Function, edge: &fsl_plan::Edge, slots: &mut [i64]) {
    let incoming = edge
        .args
        .iter()
        .map(|slot| slots[slot.0])
        .collect::<Vec<_>>();
    for (value, parameter) in incoming.iter().zip(&function.blocks[edge.to.0].params) {
        slots[parameter.0] = *value;
    }
}

#[test]
#[trace("FR-1059-AC-3", "FSpec-FR-478-AC-13")]
fn aot_malformed_text_conversion_keeps_catalog_identity_in_stop() {
    use crate::common::admitted_text;
    use filament_eval::FamilyOutcome;

    let package = package_with_mode(
        "function parse using v(x: Text[0, 8; nfc]): Int[0, 99] pure { convert<Int[0, 99]>(x) }",
        CheckMode::Kernel,
    );
    let original = original_read(&package);
    let graph = package.checker_record();
    let value_bounds = bounds(ROOMY);
    let storage = StorageBudget::new(StorageClass::Workspace, 1 << 24);
    let wire = WireLimits::new(&value_bounds, &storage);
    let body = graph
        .checked()
        .functions()
        .function_state(0)
        .expect("checked parse function")
        .body();
    let (node, origin, _) = graph
        .occurrences(&value_bounds, &storage)
        .expect("checked occurrences")
        .find(|(_, _, occurrence)| *occurrence == body.location())
        .expect("parse body occurrence");
    let occurrence = OccurrenceKey::new(node, origin);
    let prepare = PrepareLimits::default();
    let cancel = Cancel::new();
    let mut meter = PrepareSteps::new(&prepare, &cancel);
    let projection = Projection::lower_source(&[(&occurrence, 0)], &original, &wire, &mut meter)
        .expect("project text conversion");
    let runtime = RuntimePlan::bind(&projection, &original, wire).expect("bind text conversion");
    let Outcome::Completed(text) = admitted_text(b"5x") else {
        panic!("the text spelling is a valid Text value");
    };
    let arguments = [Value::Text(text)];
    let expected = interpreted_over(&package, "parse", &arguments, &value_bounds, None)
        .expect("interpreter evaluation");
    let actual = run_projected_result(&projection, &runtime, "parse", &arguments, &value_bounds)
        .expect("AOT evaluation");
    assert_eq!(actual.location, expected.location);
    for evaluation in [actual, expected] {
        assert!(matches!(
            evaluation.outcome,
            FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(SemanticStop::Undefined(
                Undefined::MalformedNumber { scalar_index: 1 }
            ))))
        ));
        assert_eq!(
            evaluation.stop.expect("stop record").operation,
            Some("filament.op.text.to_integer")
        );
    }
}

fn compiled_malformed_text(
    _: FunctionId,
    runtime: &RuntimePlan<'_>,
    state: &mut RuntimeState<'_, '_>,
    words: &[i64],
) -> Result<i64, ExecutionHalt> {
    let [text] = words else {
        return Err(ExecutionHalt::Fault("fixture-convert-text-argument-count"));
    };
    runtime.invoke(OpId(0), state, (*text, 0))
}

#[test]
#[trace("FR-1059-AC-3", "FR-1059-AC-6", "FR-1059-AC-9")]
fn aot_reader_child_round_trips_located_multibyte_malformed_text() {
    use crate::common::admitted_text;

    const OPERATIONS: &[&str] = &["filament.op.text.to_integer"];
    let package = package_with_mode(
        "function parse using v(x: Text[0, 8; nfc]): Int[0, 99] pure { convert<Int[0, 99]>(x) }",
        CheckMode::Kernel,
    );
    let original = original_read(&package);
    let read = original.admitted_read();
    let admitted = read.admitted();
    let bytes = read.canonical_bytes();
    let graph = package.checker_record();
    let value_bounds = bounds(ROOMY);
    let storage = StorageBudget::new(StorageClass::Workspace, 1 << 25);
    let wire = WireLimits::new(&value_bounds, &storage);
    let checked = graph
        .checked()
        .functions()
        .function_state(0)
        .expect("checked parse function");
    let location = checked
        .body()
        .location()
        .try_clone()
        .expect("checked conversion location");
    let identities = fsl_package::identity_rows(read.emission(), admitted, &value_bounds, &storage)
        .expect("admitted package identities");
    let equality =
        fsl_package::equality_witness(read.emission(), admitted, &value_bounds, &storage)
            .expect("admitted package equality witness");
    let bare = BarePackage::new(admitted)
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &value_bounds,
            &storage,
        )
        .expect("bind admitted package witnesses");
    let world = bare
        .world_with_source_objects(&value_bounds, &storage)
        .expect("admitted package world");
    let function = bare.value_function("parse").expect("selected function");
    let node = bare
        .node_key(&function.node, &value_bounds, &storage)
        .expect("function node key")
        .expect("function is a checked node");
    let role = Role::construct(
        function.declaration.role.as_wire().to_owned(),
        &value_bounds,
        &storage,
    )
    .expect("function declaration role");
    let origin = Origin::construct(role, function.declaration.ordinal, &value_bounds, &storage)
        .expect("function declaration origin");
    let occurrence = OccurrenceKey::new(node, origin);
    let input = ReaderInput::new(
        read.canonical_binding(),
        &bare,
        &world,
        &function,
        &occurrence,
    )
    .expect("selected function belongs to strict package read");
    let prepare_limits = PrepareLimits::default();
    let cancel = Cancel::new();
    let mut preparation = InputPreparation::new(
        &value_bounds,
        &storage,
        NativeJoinLocus {
            source: NativeJoinLocusSource::Package,
            form: "aot-reader-malformed-text",
        },
    );
    let mut meter = PrepareSteps::new(&prepare_limits, &cancel);
    let projection = lower_reader_function(&input, &mut preparation, &wire, &mut meter)
        .expect("strict package reader lowers the same text operation");
    let plan = projection.encode(BYTE_LIMIT).expect("canonical plan bytes");
    let package_digest = ContentDigest::package(bytes);
    let plan_digest = ContentDigest::plan(&plan);
    let identity_bytes = identities
        .to_bytes(admitted, &value_bounds, &storage)
        .expect("canonical package identities");
    let equality_bytes = equality
        .to_bytes(admitted, &value_bounds, &storage)
        .expect("canonical equality witness");
    let evidence =
        fsl_package::checked_package_evidence(&ModelPackageInput::new(), &Default::default())
            .expect("package has no external model authority");
    let text = match admitted_text("5é".as_bytes()) {
        Outcome::Completed(text) => text,
        other => panic!("malformed number is still admitted Text: {other:?}"),
    };
    let arguments = [Value::Text(text)];
    let expected_evaluation = interpreted_over(&package, "parse", &arguments, &value_bounds, None)
        .expect("interpreter evaluation");
    assert!(matches!(
        &expected_evaluation.outcome,
        FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(SemanticStop::Undefined(
            Undefined::MalformedNumber { scalar_index: 1 }
        ))))
    ));
    let expected: Result<Evaluation, CallFailure> = Ok(expected_evaluation);
    let expression_locations = [location];
    let binding = Binding::new(package_digest, plan_digest, &occurrence, &wire)
        .expect("checked child binding");

    let child_result = with_embedded_function(
        EmbeddedFunction {
            name: "parse",
            package: bytes,
            plan: &plan,
            identities: &identity_bytes,
            equality: Some(&equality_bytes),
            package_digest,
            plan_digest,
        },
        EmbeddedAuthorities {
            evidence: &evidence,
            extensions: &DefinitionCatalog::default(),
            dependencies: &[],
            read_limits: V2ReadLimits::fixture(),
            plan_bytes: BYTE_LIMIT,
        },
        wire,
        |runtime, actual_binding| {
            assert_eq!(actual_binding, &binding);
            let family = FamilyResultOwner::new(
                FamilyResultRegistry::new(&[]).expect("empty family registry"),
                &value_bounds,
                &storage,
                runtime.types(),
            );
            let leaves = StaticNativeResultLeafAuthorities::with_expression_locations(
                &[],
                OPERATIONS,
                &[],
                &[],
                &expression_locations,
            )
            .expect("checked operation and location owners");
            let owners = NativeResultOwners::new(leaves, family);
            let codec = NativeCallCodec::new(&owners, wire);
            let request_id = 43;
            let request = native_request_bytes(&arguments, 1 << 20, request_id, &binding, wire);
            let mut reply = Vec::new();
            codec
                .serve(
                    &mut request.as_slice(),
                    &mut reply,
                    &mut FrameBudget::new(4096, 8192),
                    &binding,
                    |kind, inputs, limits, state| {
                        if kind != framing::Kind::Call
                            || !matches!(state.node(), filament_canonical::Node::Null)
                        {
                            return Err(FrameError::Identity);
                        }
                        let filament_canonical::Node::Array(arguments) = inputs.node() else {
                            return Err(FrameError::Identity);
                        };
                        let values = arguments
                            .map(|argument| {
                                let filament_canonical::Node::String(argument) = argument.node()
                                else {
                                    return Err(FrameError::Identity);
                                };
                                runtime
                                    .decode_value(argument, wire)
                                    .map_err(|_| FrameError::UnsupportedLeaf("fixture argument"))
                            })
                            .collect::<Result<Vec<_>, _>>()?;
                        let filament_canonical::Node::Number(live_occurrences) = limits.node()
                        else {
                            return Err(FrameError::Identity);
                        };
                        let live_occurrences = live_occurrences
                            .text()
                            .parse::<u64>()
                            .map_err(|_| FrameError::Identity)?;
                        let mut run = supplied_run(&value_bounds);
                        let result = with_ctx(&value_bounds, None, |context| {
                            runtime.call_function(
                                0,
                                PreparedCall {
                                    entry: &name("parse"),
                                    arguments: &values,
                                    environment: &ObjectEnvironment::default(),
                                    limits: &CallLimits {
                                        session: SessionLimits {
                                            live_occurrences,
                                            ..SessionLimits::default()
                                        },
                                    },
                                    ctx: context,
                                    run: &mut run,
                                    cancel: value_bounds.cancel(),
                                },
                                compiled_malformed_text,
                            )
                        });
                        Ok((result, (run.admission_spent(), run.conversion_spent())))
                    },
                )
                .expect("child accepts a bound typed call");
            let retained = codec
                .receive(
                    &mut reply.as_slice(),
                    &mut FrameBudget::new(4096, 8192),
                    request_id,
                    &binding,
                )
                .expect("child returns its typed result");
            native_result_bytes(retained.as_result(), &owners)
        },
    )
    .expect("source-free child rebinds the original checked package");
    let parent_owners = NativeResultOwners::new(
        StaticNativeResultLeafAuthorities::with_expression_locations(
            &[],
            OPERATIONS,
            &[],
            &[],
            &expression_locations,
        )
        .expect("checked operation and location owners"),
        FamilyResultOwner::new(
            FamilyResultRegistry::new(&[]).expect("empty family registry"),
            &value_bounds,
            &storage,
            graph.scope().types(),
        ),
    );
    assert_eq!(child_result, native_result_bytes(&expected, &parent_owners));
}

#[test]
#[trace("FR-1059-AC-5", "FR-1059-AC-6")]
fn aot_projection_round_trips_a_checked_exact_literal_and_refuses_bad_wire() {
    let package = package_of(&format!(
        "function large using v(): Integer pure {{ {LITERAL} }}\n\
         function other using v(): Integer pure {{ 1 }}"
    ));
    let original = original_read(&package);
    let package_digest = ContentDigest::package(original.admitted_read().canonical_bytes());
    let graph = package.checker_record();
    let value_bounds = bounds(ROOMY);
    let storage = StorageBudget::new(StorageClass::Workspace, 1 << 24);
    let wire = WireLimits::new(&value_bounds, &storage);
    let checked = graph
        .checked()
        .functions()
        .function_state(0)
        .expect("function");
    let location = checked.body().location();
    let (node, origin, _) = graph
        .occurrences(&value_bounds, &storage)
        .expect("checked occurrences")
        .find(|(_, _, occurrence)| *occurrence == location)
        .expect("literal occurrence");
    let occurrence = OccurrenceKey::new(node, origin);
    let prepare = PrepareLimits::default();
    let cancel = Cancel::new();
    let mut meter = PrepareSteps::new(&prepare, &cancel);
    assert!(matches!(
        Projection::lower_source(&[(&occurrence, 1)], &original, &wire, &mut meter),
        Err(ProjectionError::Binding)
    ));
    let projected = Projection::lower_source(&[(&occurrence, 0)], &original, &wire, &mut meter)
        .expect("freeze");
    let selected = projected.entries().next().expect("covered literal body");
    let encoded = projected.encode(BYTE_LIMIT).expect("canonical bytes");
    let digest = ContentDigest::plan(&encoded);
    let decode = |encoded: &[u8], digest, package_digest| {
        Projection::read(
            encoded,
            BYTE_LIMIT,
            package_digest,
            digest,
            &[&occurrence],
            &wire,
        )
    };
    let read = decode(&encoded, digest, package_digest).expect("checked plan projection");
    assert_eq!(read.encode(BYTE_LIMIT).expect("re-encode"), encoded);
    let runtime = RuntimePlan::bind(&read, &original, wire).expect("link to shared executor");
    let block = &read.functions()[selected.0].blocks[0];
    let [Instr::Kernel { op, .. }] = block.instrs.as_slice() else {
        panic!("the literal body lowers to one kernel operation");
    };
    assert_eq!(read.check_embedded_function().unwrap(), selected);
    assert_eq!(read.operation_location(*op).as_ref(), Some(location));
    with_ctx(&value_bounds, None, |context| {
        let mut state = RuntimeState::new(context, graph, None, 1, 32);
        let Ok(handle) = runtime.invoke(*op, &mut state, (0, 0)) else {
            panic!("the exact literal kernel operation completes");
        };
        let Some(Value::Integer(integer)) = state.value(handle) else {
            panic!("a retained exact integer");
        };
        assert_eq!(wire.integer_text(integer).expect("exact digits"), LITERAL);
        assert!(matches!(
            runtime.invoke(fsl_plan::OpId(usize::MAX), &mut state, (0, 0)),
            Err(ExecutionHalt::Fault(_))
        ));
    });
    let text = std::str::from_utf8(&encoded).expect("JSON UTF-8");
    let extra = format!("{{\"unknown\":true,{}", &text[1..]);
    assert!(matches!(
        decode(
            extra.as_bytes(),
            ContentDigest::plan(extra.as_bytes()),
            package_digest
        ),
        Err(ProjectionError::Document(_))
    ));
    let padded = format!(" {text}");
    assert!(matches!(
        decode(
            padded.as_bytes(),
            ContentDigest::plan(padded.as_bytes()),
            package_digest
        ),
        Err(ProjectionError::Binding)
    ));
    assert!(matches!(
        decode(&encoded, digest, ContentDigest::package(b"wrong package")),
        Err(ProjectionError::Binding)
    ));
}

#[test]
#[trace("FR-1059-AC-3", "FR-1059-AC-5")]
fn aot_exact_division_and_direct_call_match_interpreter_and_gate_refuses_activations() {
    let mut declarations = String::from(
        "type Half = Rational[0, 1; 1, 2];\n\
         function quotient using v(): Half pure { 1 / 2 }\n\
         function countdown using v(n: Int[0, 16]): Boolean pure decreases(n) { if n = 0 then true else countdown(n - 1) }\n\
         record BoundedPair { x: Int[0, 9]; }\n\
         function boxed using v(): BoundedPair pure { BoundedPair{x: 3} }\n\
         function leaf using v(x: Int[0, 9]): Int[0, 9] pure { x }\n\
         function forward using v(pair: BoundedPair): Int[0, 9] pure { leaf(pair.x) }",
    );
    for index in 0..66 {
        let next = index + 1;
        declarations.push_str(&format!(
            "\nfunction chain_{index} using v(): Boolean pure {{ chain_{next}() }}"
        ));
    }
    declarations.push_str("\nfunction chain_66 using v(): Boolean pure { true }");
    let package = package_of(&declarations);
    let original = original_read(&package);
    let graph = package.checker_record();
    let value_bounds = bounds(ROOMY);
    let storage = StorageBudget::new(StorageClass::Workspace, 1 << 24);
    let wire = WireLimits::new(&value_bounds, &storage);
    let prepare = PrepareLimits::default();
    let cancel = Cancel::new();
    let freeze = |name: &str| {
        let callable = graph
            .checked()
            .functions()
            .callable(name)
            .expect("callable");
        let index = (0..)
            .map_while(|index| {
                graph
                    .function_identity_at(index)
                    .map(|identity| (index, identity))
            })
            .find_map(|(index, identity)| (&identity == callable.identity()).then_some(index))
            .expect("callable index");
        let checked = graph
            .checked()
            .functions()
            .function_state(index)
            .expect("function");
        let (node, origin, _) = graph
            .occurrences(&value_bounds, &storage)
            .expect("checked occurrences")
            .find(|(_, _, occurrence)| *occurrence == checked.body().location())
            .expect("body occurrence");
        let mut meter = PrepareSteps::new(&prepare, &cancel);
        Projection::lower_source(
            &[(&OccurrenceKey::new(node, origin), index)],
            &original,
            &wire,
            &mut meter,
        )
        .expect("freeze projection")
    };
    let recursive = freeze("countdown");
    let recursive_site = recursive
        .functions()
        .iter()
        .flat_map(|function| &function.blocks)
        .find_map(|block| match &block.end {
            Terminator::Call {
                kind: CallKind::Activation,
                location,
                ..
            } => Some(location),
            _ => None,
        })
        .expect("the checked recursive branch needs an activation before resuming its join");
    assert!(matches!(
        recursive.check_embedded_function(),
        Err(ProjectionError::Unsupported {
            construct: "call requiring a heap activation",
            location,
        }) if location.as_ref() == recursive_site
    ));
    let deep = freeze("chain_0");
    let tail_site = deep
        .functions()
        .iter()
        .flat_map(|function| &function.blocks)
        .find_map(|block| match &block.end {
            Terminator::TailCall { location, .. } => Some(location),
            _ => None,
        })
        .expect("the checked direct-return chain crosses the native call-height limit");
    assert!(matches!(
        deep.check_embedded_function(),
        Err(ProjectionError::Unsupported { construct: "tail call", location })
            if location.as_ref() == tail_site
    ));

    let projection = freeze("quotient");
    let entry = projection
        .check_embedded_function()
        .expect("standalone division");
    let [block] = projection.functions()[entry.0].blocks.as_slice() else {
        panic!("constant division emits one block");
    };
    let [left, right, Instr::Kernel { op, dst, .. }] = block.instrs.as_slice() else {
        panic!("constant division emits two literals and one kernel operation");
    };
    assert!(matches!(&block.end, Terminator::Return(slot) if slot == dst));
    let runtime = RuntimePlan::bind(&projection, &original, wire).expect("bind exact division");
    let expected = interpreted_stopping(&package, "quotient", &[], ROOMY, None);
    let mut run = supplied_run(&value_bounds);
    let actual = with_ctx(&value_bounds, None, |ctx| {
        runtime.call_function(
            0,
            PreparedCall {
                entry: &name("quotient"),
                arguments: &[],
                environment: &ObjectEnvironment::default(),
                limits: &CallLimits {
                    session: SessionLimits::default(),
                },
                ctx,
                run: &mut run,
                cancel: value_bounds.cancel(),
            },
            |_, runtime, state, _| {
                let mut literal = |instruction: &Instr| match instruction {
                    Instr::Const { word, .. } => Ok(*word),
                    Instr::Kernel {
                        op,
                        args: [None, None],
                        ..
                    } => runtime.invoke(*op, state, (0, 0)),
                    _ => panic!("the exact operands are checked literals"),
                };
                let left = literal(left)?;
                let right = literal(right)?;
                runtime.invoke(*op, state, (left, right))
            },
        )
    });
    assert_eq!(rendered(actual).result, expected.result);

    let projection = freeze("forward");
    let entry = projection
        .check_embedded_function()
        .expect("direct-call entry");
    let caller = &projection.functions()[entry.0];
    let Terminator::Call {
        callee,
        kind: CallKind::Native,
        resume,
        args,
        ..
    } = &caller.blocks[0].end
    else {
        panic!("the invocation uses the direct-call convention");
    };
    let [Instr::Kernel { op: field, dst, .. }] = caller.blocks[0].instrs.as_slice() else {
        panic!("the caller reads a boxed record field");
    };
    assert_eq!(args, &[*dst]);
    assert_eq!(caller.slots[dst.0], Rep::Handle);
    let target = &projection.functions()[callee.0];
    assert_eq!(
        target.slots[target.params[0].unwrap().0],
        Rep::Int { low: 0, high: 9 }
    );
    let resume = &caller.blocks[resume.0];
    assert!(matches!(
        (&resume.instrs[..], &resume.params[..], &resume.end),
        ([], [parameter], Terminator::Return(returned)) if parameter == returned
    ));
    let runtime = RuntimePlan::bind(&projection, &original, wire).expect("bind call plan");
    let boxed = interpreted_over(&package, "boxed", &[], &value_bounds, None)
        .expect("interpreter constructs the argument");
    let FamilyOutcome::Evaluated(Outcome::Completed(value)) = boxed.outcome else {
        panic!("the interpreter constructs the boxed field");
    };
    let arguments = [value];
    let expected = interpreted_stopping(&package, "forward", &arguments, ROOMY, None);
    let mut run = supplied_run(&value_bounds);
    let actual = with_ctx(&value_bounds, None, |ctx| {
        runtime.call_function(
            0,
            PreparedCall {
                entry: &name("forward"),
                arguments: &arguments,
                environment: &ObjectEnvironment::default(),
                limits: &CallLimits {
                    session: SessionLimits::default(),
                },
                ctx,
                run: &mut run,
                cancel: value_bounds.cancel(),
            },
            |entry, runtime, state, words| {
                let field = runtime.invoke(*field, state, (words[0], 0))?;
                runtime.invoke_function(
                    state,
                    entry,
                    BlockId(0),
                    &[field],
                    |id, _, state, frame| {
                        assert_eq!(id, *callee);
                        frame.argument(state, 0)
                    },
                )
            },
        )
    });
    assert_eq!(rendered(actual).result, expected.result);
}

#[test]
#[trace("FR-1059-AC-3", "FR-1059-AC-5")]
fn aot_checked_function_rebinds_equality_and_matches_interpreter() {
    let package =
        package_of("function same using v(a: Int[0, 9], b: Int[0, 9]): Boolean pure { a = b }");
    let original = original_read(&package);
    let graph = package.checker_record();
    let check = graph
        .checked()
        .functions()
        .function_state(0)
        .expect("function");
    let value_bounds = bounds(ROOMY);
    let storage = StorageBudget::new(StorageClass::Workspace, 1 << 24);
    let wire = WireLimits::new(&value_bounds, &storage);
    let (node, origin, _) = graph
        .occurrences(&value_bounds, &storage)
        .expect("checked occurrences")
        .find(|(_, _, occurrence)| *occurrence == check.body().location())
        .expect("equality occurrence");
    let occurrence = OccurrenceKey::new(node, origin);
    let prepare = PrepareLimits::default();
    let cancel = Cancel::new();
    let mut meter = PrepareSteps::new(&prepare, &cancel);
    let projection = Projection::lower_source(&[(&occurrence, 0)], &original, &wire, &mut meter)
        .expect("freeze checked operands");
    let selected = projection.entries().next().expect("covered equality");
    let runtime = RuntimePlan::bind(&projection, &original, wire).expect("bind checked equality");
    let [Instr::Kernel { op, .. }] = projection.functions()[selected.0].blocks[0]
        .instrs
        .as_slice()
    else {
        panic!("the fixture must use exactly one shared equality operation");
    };
    let stop = StopAtStep {
        step: std::num::NonZeroU64::MIN,
        cause: CancelCause::Requested,
    };
    for (arguments, at) in [
        ([int(5), int(5)], None),
        ([int(5), int(6)], None),
        ([int(5), int(5)], Some(stop)),
    ] {
        let expected = interpreted_stopping(&package, "same", &arguments, ROOMY, at);
        let mut run = supplied_run(&value_bounds);
        let actual = with_ctx(&value_bounds, at, |context| {
            runtime.call_function(
                0,
                PreparedCall {
                    entry: &name("same"),
                    arguments: &arguments,
                    environment: &ObjectEnvironment::default(),
                    limits: &CallLimits {
                        session: SessionLimits::default(),
                    },
                    ctx: context,
                    run: &mut run,
                    cancel: value_bounds.cancel(),
                },
                |_, runtime, state, words| runtime.invoke(*op, state, (words[0], words[1])),
            )
        });
        if at.is_some() {
            let stop_record = actual
                .as_ref()
                .expect("dispatch stop is an evaluation")
                .stop
                .as_ref()
                .expect("dispatch stop record")
                .canonical
                .as_ref()
                .expect("dispatch cancellation has a canonical stop");
            let encoded = framing::encode_stop(stop_record, &wire).expect("common stop wire");
            let decoded = framing::read_stop(&encoded).expect("validated common stop");
            assert_eq!(decoded.cause(), stop_record.cause);
            assert_eq!(decoded.steps(), stop_record.steps);
        }
        let actual = rendered(actual);
        if at.is_some() {
            assert!(expected.cancelled && actual.cancelled);
        } else {
            assert_eq!(actual.result, expected.result);
        }
    }
}

#[test]
#[trace("FR-1059-AC-4", "FR-1059-AC-9")]
fn aot_reader_executes_a_bound_function_without_source_authority() {
    let package =
        package_of("function same using v(a: Int[0, 9], b: Int[0, 9]): Boolean pure { a = b }");
    let graph = package.checker_record();
    let checked_function = graph
        .checked()
        .functions()
        .function_state(0)
        .expect("checked equality function");
    let expression_locations = [checked_function
        .body()
        .location()
        .try_clone()
        .expect("copy checked expression authority")];
    let original = original_read(&package);
    let read = original.admitted_read();
    let emitted = read.emission();
    let bytes = read.canonical_bytes();
    let value_bounds = bounds(ROOMY);
    let storage = StorageBudget::new(StorageClass::Workspace, 1 << 25);
    let wire = WireLimits::new(&value_bounds, &storage);
    let admitted = read.admitted();
    let identities = fsl_package::identity_rows(emitted, admitted, &value_bounds, &storage)
        .expect("admitted identity witness");
    let equality = fsl_package::equality_witness(emitted, admitted, &value_bounds, &storage)
        .expect("admitted equality witness");
    let bare = BarePackage::new(admitted)
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &value_bounds,
            &storage,
        )
        .expect("bind package witnesses");
    let function = bare
        .value_function("same")
        .expect("select actual declaration");
    let key = bare
        .node_key(&function.node, &value_bounds, &storage)
        .expect("structural key")
        .expect("known declaration key");
    let role = Role::construct(
        function.declaration.role.as_wire().to_owned(),
        &value_bounds,
        &storage,
    )
    .expect("declaration role");
    let origin = Origin::construct(role, function.declaration.ordinal, &value_bounds, &storage)
        .expect("declaration origin");
    let occurrence = OccurrenceKey::new(key, origin);
    let prepare = PrepareLimits::default();
    let cancel = Cancel::new();
    let mut meter = PrepareSteps::new(&prepare, &cancel);
    let package_digest = ContentDigest::package(bytes);
    let projection = Projection::lower_source(&[(&occurrence, 0)], &original, &wire, &mut meter)
        .expect("source fixture lower and freeze");
    let selected = projection.entries().next().expect("covered equality");
    let plan = projection.encode(BYTE_LIMIT).expect("plan bytes");
    let decoded = Projection::read(
        &plan,
        BYTE_LIMIT,
        package_digest,
        ContentDigest::plan(&plan),
        &[&occurrence],
        &wire,
    )
    .expect("read the emitted plan bytes");
    let world = bare
        .world(&value_bounds, &storage)
        .expect("admitted bare type environment");
    let different = package_of(
        "function same using v(a: Int[0, 9], b: Int[0, 9]): Boolean pure { not (a = b) }",
    );
    let other = original_read(&different);
    let wrong = other.admitted_read();
    assert_eq!(admitted.name(), wrong.admitted().name());
    assert_ne!(bytes, wrong.canonical_bytes());
    assert!(matches!(
        ReaderInput::new(
            wrong.canonical_binding(),
            &bare,
            &world,
            &function,
            &occurrence
        ),
        Err(ProjectionError::Binding)
    ));
    assert!(matches!(
        RuntimePlan::bind(&decoded, &other, wire),
        Err(ProjectionError::Binding)
    ));
    let input = ReaderInput::new(
        read.canonical_binding(),
        &bare,
        &world,
        &function,
        &occurrence,
    )
    .expect("original read, owner and function are paired");
    let reader_plan = {
        let mut reader_preparation = InputPreparation::new(
            &value_bounds,
            &storage,
            NativeJoinLocus {
                source: NativeJoinLocusSource::Package,
                form: "aot-test-reader-plan",
            },
        );
        let mut reader_meter = PrepareSteps::new(&prepare, &cancel);
        lower_reader_function(&input, &mut reader_preparation, &wire, &mut reader_meter)
            .expect("the E5 reader enters the shared lowering pass")
            .encode(BYTE_LIMIT)
            .expect("reader projection bytes")
    };
    assert_eq!(reader_plan, plan);
    let identity_bytes = identities
        .to_bytes(admitted, &value_bounds, &storage)
        .expect("crate identity witness bytes");
    let equality_bytes = equality
        .to_bytes(admitted, &value_bounds, &storage)
        .expect("crate equality witness bytes");
    let evidence =
        fsl_package::checked_package_evidence(&ModelPackageInput::new(), &Default::default())
            .expect("package has no external model or import authority");
    let [Instr::Kernel { op, .. }] = decoded.functions()[selected.0].blocks[0].instrs.as_slice()
    else {
        panic!("the equality body has one shared operation");
    };
    let binding = Binding::new(
        package_digest,
        ContentDigest::plan(&plan),
        &occurrence,
        &wire,
    )
    .expect("checked wire identity");
    let cases = [
        (2, SessionLimits::default().live_occurrences),
        (2, 2),
        (1, SessionLimits::default().live_occurrences),
    ];
    let mut expected_cases = Vec::new();
    for (argument_count, live_occurrences) in &cases {
        let expected = interpreted_call_with_session(
            &package,
            *argument_count,
            &value_bounds,
            *live_occurrences,
        );
        expected_cases.push(native_result_bytes(
            &expected,
            &native_result_owners_with_locations(
                &value_bounds,
                &storage,
                graph.scope().types(),
                &expression_locations,
            ),
        ));
    }
    assert!(matches!(
        interpreted_call_with_session(&package, cases[1].0, &value_bounds, cases[1].1),
        Ok(Evaluation {
            outcome: FamilyOutcome::Evaluated(Outcome::Stopped(Stop::ValueLimit {
                limit: LimitKind::LiveOccurrences,
                bound: 2,
                ..
            })),
            location: Some(_),
            ..
        })
    ));
    assert!(matches!(
        interpreted_call_with_session(&package, cases[2].0, &value_bounds, cases[2].1),
        Err(CallFailure::Input(
            filament_semantic_value::call::InputRefusal::Arity {
                declared: 2,
                supplied: 1
            }
        ))
    ));
    let staged_cases = with_embedded_function(
        EmbeddedFunction {
            name: "same",
            package: bytes,
            plan: &plan,
            identities: &identity_bytes,
            equality: Some(&equality_bytes),
            package_digest,
            plan_digest: ContentDigest::plan(&plan),
        },
        EmbeddedAuthorities {
            evidence: &evidence,
            extensions: &DefinitionCatalog::default(),
            dependencies: &[],
            read_limits: V2ReadLimits::fixture(),
            plan_bytes: BYTE_LIMIT,
        },
        wire,
        |runtime, actual_binding| {
            assert_eq!(&binding, actual_binding);
            let owners = native_result_owners_with_locations(
                &value_bounds,
                &storage,
                runtime.types(),
                &expression_locations,
            );
            let codec = NativeCallCodec::new(&owners, wire);
            let mut staged = Vec::new();
            for (index, ((argument_count, live_occurrences), expected)) in
                cases.iter().zip(&expected_cases).enumerate()
            {
                let arguments = match argument_count {
                    1 => vec![int(8)],
                    2 => vec![int(8), int(8)],
                    _ => unreachable!("fixture only constructs one- and two-argument calls"),
                };
                let request_id = 17 + index as u64;
                let request_bytes = native_request_bytes(
                    &arguments,
                    *live_occurrences,
                    request_id,
                    actual_binding,
                    wire,
                );
                let mut response_bytes = Vec::new();
                codec.serve(
                    &mut request_bytes.as_slice(),
                    &mut response_bytes,
                    &mut FrameBudget::new(4096, 8192),
                    actual_binding,
                    |kind, inputs, limits, state| {
                        if kind != framing::Kind::Call
                            || !matches!(state.node(), filament_canonical::Node::Null)
                        {
                            return Err(FrameError::Identity);
                        }
                        let filament_canonical::Node::Array(arguments) = inputs.node() else {
                            return Err(FrameError::Identity);
                        };
                        let filament_canonical::Node::Number(live_occurrences) = limits.node()
                        else {
                            return Err(FrameError::Identity);
                        };
                        let live_occurrences = live_occurrences
                            .text()
                            .parse::<u64>()
                            .map_err(|_| FrameError::Identity)?;
                        let values = arguments
                            .map(|argument| {
                                let filament_canonical::Node::String(argument) = argument.node()
                                else {
                                    return Err(FrameError::Identity);
                                };
                                runtime
                                    .decode_value(argument, wire)
                                    .map_err(|_| FrameError::UnsupportedLeaf("fixture argument"))
                            })
                            .collect::<Result<Vec<_>, _>>()?;
                        let mut run = supplied_run(&value_bounds);
                        let result = with_ctx(&value_bounds, None, |context| {
                            runtime.call_function(
                                0,
                                PreparedCall {
                                    entry: &name("same"),
                                    arguments: &values,
                                    environment: &ObjectEnvironment::default(),
                                    limits: &CallLimits {
                                        session: SessionLimits {
                                            live_occurrences,
                                            ..SessionLimits::default()
                                        },
                                    },
                                    ctx: context,
                                    run: &mut run,
                                    cancel: value_bounds.cancel(),
                                },
                                |_, runtime, state, words| {
                                    runtime.invoke(*op, state, (words[0], words[1]))
                                },
                            )
                        });
                        Ok((result, (run.admission_spent(), run.conversion_spent())))
                    },
                )?;
                let retained = codec.receive(
                    &mut response_bytes.as_slice(),
                    &mut FrameBudget::new(4096, 8192),
                    request_id,
                    actual_binding,
                )?;
                let actual = native_result_bytes(retained.as_result(), &owners);
                assert_eq!(&actual, expected);
                if index == 0 {
                    let duplicate = [response_bytes.as_slice(), response_bytes.as_slice()].concat();
                    assert!(matches!(
                        codec.receive(
                            &mut duplicate.as_slice(),
                            &mut FrameBudget::new(4096, 8192),
                            request_id,
                            actual_binding,
                        ),
                        Err(fsl_plan::aot::NativeCallWireError::Frame(
                            FrameError::Trailing
                        ))
                    ));
                }
                staged.push((request_bytes, expected.clone()));
            }
            Ok::<_, fsl_plan::aot::NativeCallWireError>(staged)
        },
    )
    .expect("package-only runtime binds the admitted callable")
    .expect("all fixture cases run through the package-only runtime");
    let staged_cases = staged_cases
        .iter()
        .map(|(request, expected)| generated_fixture::Case { request, expected })
        .collect::<Vec<_>>();
    generated_fixture::write_if_selected(
        generated_fixture::Files {
            package: bytes,
            plan: &plan,
            identities: &identity_bytes,
            equality: &equality_bytes,
            cases: &staged_cases,
        },
        package_digest,
        ContentDigest::plan(&plan),
        *op,
    );
}
