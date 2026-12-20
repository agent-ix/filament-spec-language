// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-390: evaluate a checked expression selected from an emitted protocol node.

use crate::support::route;
use filament_checked::key::DeclarationKey;
use filament_eval::{CallAdmissionFailure, CallAdmissionLocus, CallFailure, FamilyOutcome};
use filament_exact::{Outcome, Value, ValueType};
use filament_semantic_value::catalog::CatalogCode;
use filament_semantic_value::checking::CheckMode;
use filament_semantic_value::checking::CheckingLimits;
use filament_semantic_value::identity_limits::IdentityLimits;
use filament_semantic_value::temporal::StateClauseKind;
use fsl_eval::value::{
    AdmittedEvaluationViewEvaluation, CheckedPackageEvaluation, ProtocolReferenceOccurrence,
    ProtocolSlot, ProtocolSlotEvaluation, ProtocolSuppliedValue, ProtocolSupply, SuppliedValue,
};
use fsl_foundation::diagnostic::{Locus, RefusalRecord};
use fsl_foundation::source::provenance::SourceRegion;
use fsl_foundation::QualifiedName;
use fsl_package::CheckedPackage;
use fsl_semantics::check::{
    checked_dispatch_operation, DispatchRoot, NodeTag, OperationClauses, PackageDeclarations,
};
use fsl_semantics::model::accounting::{ModelNormalizationLimits, NormalizationMeter};
use fsl_semantics::model::dispatch::GeneralizationClosure;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use ix_trace_rs::trace;
use std::collections::BTreeSet;

const MODEL: &[u8] = include_bytes!("../../../tests/fixtures/spine-model.semantic-ir.json");
/// FR-400-AC-8's fixture model: `MODEL` with the `Gadget::reprice` operation
/// its dispatch table links.
const FR400_AC8_MODEL: &[u8] =
    include_bytes!("../../../tests/fixtures/fr400-ac8-model.semantic-ir.json");

mod acceptance;
mod behavior_boundaries;
mod capture_frames;

fn protocol_value(value: SuppliedValue) -> fsl_eval::value::ProtocolSuppliedValue {
    value.into()
}

#[path = "../../../fsl-semantics/tests/support/child_composite.rs"]
#[allow(
    clippy::duplicate_mod,
    reason = "the shared domain fixture is used by the FSL package tests too"
)]
mod compensation_model;

/// The unit selecting `MODEL` as `M` by its identity.
fn unit() -> String {
    String::from("language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.value.complete/v1\";\n\
    profile p = \"filament.protocol.finite-global/v1\";\n\
    model M = \"acme/orders\";\n\
    protocol P using p over (input: M::Gadget) on each (opened: Boolean) when ((1 + 2 = 3) and opened) {\n\
      role R on M::Gadget;\n\
      run sequence Main { check Ready using v { true }; }\n\
      finish End as (outcome: Boolean) { true };\n\
    }\n")
}

const UNLIMITED: ScalarLimits = ScalarLimits {
    integer_bits: u64::MAX,
    decimal_digits: u64::MAX,
    scale_expansion: u64::MAX,
    text_input_bytes: u64::MAX,
    text_scalars: u64::MAX,
    normalized_scalars: u64::MAX,
    unit_edges: u64::MAX,
    value_occurrences: u64::MAX,
    work_units: u64::MAX,
    result_units: u64::MAX,
    projection_bytes: u64::MAX,
};

fn package() -> CheckedPackage {
    package_from_source(&unit())
}

fn package_from_source(source: &str) -> CheckedPackage {
    CheckedPackage::link(
        declarations(source)
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_eval::value::S6aRewardEvaluator,
            )
            .expect("the package checks"),
    )
}

fn declarations(source: &str) -> PackageDeclarations {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        fsl_foundation::SourceIdentity::new("a", "u"),
        "unit.native",
        source.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the unit");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    let models = fsl_semantics::model::intake::admit_unit(
        &unit.selections().models,
        &fsl_model_intake::package_input([MODEL], &route::bounds(), &route::builder(route::STORAGE_BYTES)).unwrap(),
        fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
    )
    .expect("I1 admits the model");
    PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "fixture".to_owned(),
        unit,
        models,
        Vec::new(),
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    )
    .expect("the unit assembles")
}

/// A step read names a protocol by its declaration index, so a protocol
/// refused ahead of it must not move its step positions.
#[test]
#[trace("TC-1298", "FR-503-AC-7", "FSpec-FR-828-AC-3")]
fn a_refused_protocol_keeps_a_later_protocols_step_position() {
    let source = unit().replace(
        "protocol P ",
        "protocol Broken using p over (input: M::Gadget) on origin {\n\
           role R on M::Gadget;\n\
           run parallel Par { branch a sequence A { } branch b sequence B { } } join all [a, ghost];\n\
           finish End as (outcome: Boolean) { true };\n\
         }\n\
         protocol P ",
    );
    let package = CheckedPackage::link(
        declarations(&source)
            .check_with_protocol_results(
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_eval::value::S6aRewardEvaluator,
            )
            .expect("the unit keeps its clean protocol"),
    );
    assert_eq!(package.checker_record().protocol_order(), ["Broken", "P"]);
    assert_eq!(package.checked().protocols().len(), 1);
    let position = fsl_eval::simulation::protocol::protocol_step_position(
        &fsl_eval::simulation::model::ModelCheckInput::source(&package),
        "P",
        None,
        1024,
    )
    .expect("P has step positions");
    assert_eq!(position.protocol(), 1);
}

/// FR-400-AC-8's fixture package: `source` declares the `Reprice` body that
/// `FR400_AC8_MODEL`'s `Gadget::reprice` dispatches to, so the package holds a
/// function, a dispatch table, a model selection, a state clause and a protocol.
fn fr400_ac8_package(source: &str, mode: CheckMode) -> CheckedPackage {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        fsl_foundation::SourceIdentity::new("a", "u"),
        "unit.native",
        source.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the unit");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    let models = fsl_semantics::model::intake::admit_unit(
        &unit.selections().models,
        &fsl_model_intake::package_input([FR400_AC8_MODEL], &route::bounds(), &route::builder(route::STORAGE_BYTES)).unwrap(),
        fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
    )
    .expect("I1 admits the model");
    let acme_key = |node: &str| DeclarationKey {
        package: "acme/orders".to_owned(),
        node: node.to_owned(),
    };
    let operation = acme_key("ix://acme/orders/Gadget/reprice");
    let view = models
        .first()
        .expect("I1 selected the fixture model")
        .view
        .with_operation_bodies(&BTreeSet::from([operation.clone()]));
    let model_span = unit.selections().models[0].span;
    let mut declarations = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "fixture".to_owned(),
        unit,
        models,
        Vec::new(),
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    )
    .expect("the unit assembles");
    declarations
        .model_inputs
        .as_mut()
        .expect("the assembled package retains selected models")
        .0[0]
        .view = view.clone();

    let gadget = view
        .type_identities()
        .get(&acme_key("ix://acme/orders/Gadget"))
        .expect("the fixture model declares Gadget")
        .clone();
    let mut clauses = OperationClauses::default();
    clauses
        .member
        .insert(operation.clone(), "reprice".to_owned());
    clauses.parameters.insert(
        operation.clone(),
        vec![("self".to_owned(), ValueType::Reference(gadget.clone()))],
    );
    clauses.result.insert(operation.clone(), ValueType::Boolean);
    clauses.own_body.insert(
        operation.clone(),
        declarations
            .functions
            .iter()
            .find(|function| function.name == "Reprice")
            .expect("the fixture declares the operation body")
            .body
            .clone(),
    );
    let bridge = checked_dispatch_operation(
        &view,
        fsl_semantics::check::model_type_environment("fixture", &view, &route::bounds(), &route::builder(route::STORAGE_BYTES))
            .expect("the fixture model type environment"),
        &DispatchRoot {
            key: operation,
            closure: GeneralizationClosure::Closed,
        },
        &clauses,
        declarations.source.clone(),
        "fixture".to_owned(),
        &mut NormalizationMeter::new(ModelNormalizationLimits::default()),
        IdentityLimits::default(),
    )
    .expect("the model operation links to a dispatch table");
    let offset = declarations.functions.len();
    for mut function in bridge.functions {
        function.parameters = vec![(
            "self".to_owned(),
            fsl_forms::TypeForm::name("M::Gadget", model_span),
        )];
        function.result = fsl_forms::TypeForm::builtin(fsl_forms::BuiltinType::Boolean, model_span);
        declarations.functions.push(function);
    }
    declarations.model_clauses.extend(
        bridge
            .model_clauses
            .into_iter()
            .map(|(index, clause)| (index + offset, clause)),
    );
    declarations.dispatch_operations = bridge.dispatch_operations;
    declarations.dispatch_tables = bridge
        .dispatch_tables
        .into_iter()
        .map(|table| {
            let original = table
                .linked_for(&gadget)
                .expect("Gadget has a linked operation candidate");
            let candidate = filament_checked::construct::dispatch_candidate(
                original.body() + offset,
                original.precondition().map(|index| index + offset),
                original
                    .precondition_clauses()
                    .iter()
                    .map(|index| index + offset)
                    .collect(),
            );
            filament_checked::construct::dispatch_table(
                vec![(gadget.clone(), candidate)],
                table.candidate_count(),
            )
        })
        .collect();

    CheckedPackage::link(
        declarations
            .check(
                mode,
                CheckingLimits::default(),
                &fsl_eval::value::S6aRewardEvaluator,
            )
            .expect("the package checks"),
    )
}

/// Normalize a structural node identity as its canonical package/path/ordinal
/// spelling. Unlike `Debug`, this is the checked wire identity itself.
fn fr400_ac8_node_key(key: &filament_exact::NodeKey) -> String {
    key.to_string()
}

fn fr400_ac8_effective_id(identity: &filament_exact::EffectiveId) -> String {
    identity
        .owner_chain()
        .iter()
        .map(|declaration| format!("{}|{}", declaration.package(), declaration.node()))
        .collect::<Vec<_>>()
        .join(" > ")
}

fn fr400_ac8_location(location: &filament_semantic_value::location::ExpressionLocation) -> String {
    use filament_semantic_value::location::{ExpressionOwner, OperationClauseKind};

    let owner = match &location.origin {
        ExpressionOwner::Body { function, index } => format!("body:{function}:{index}"),
        ExpressionOwner::Measure { function, index } => format!("measure:{function}:{index}"),
        ExpressionOwner::Expression => "expression".to_owned(),
        ExpressionOwner::TypeDeclaration { name } => format!("type:{name}"),
        ExpressionOwner::StateClause { clause, index } => format!("state:{clause}:{index}"),
        ExpressionOwner::ProtocolAttempt { protocol, attempt } => {
            format!("protocol-attempt:{protocol}:{attempt}")
        }
        ExpressionOwner::ModelOperationClause {
            operation,
            kind,
            position,
        } => format!(
            "operation:{operation}:{}:{position}",
            match kind {
                OperationClauseKind::Requires => "requires",
                OperationClauseKind::Ensures => "ensures",
            }
        ),
    };
    format!(
        "owner={owner}|path={}",
        location
            .path()
            .iter()
            .map(usize::to_string)
            .collect::<Vec<_>>()
            .join("."),
    )
}

fn fr400_ac8_occurrence_location(location: &filament_exact::Location) -> String {
    format!(
        "{}|{}|{}",
        fr400_ac8_node_key(location.node()),
        location.occurrence().role().as_str(),
        location.occurrence().ordinal(),
    )
}

fn fr400_ac8_region(region: Option<&SourceRegion>) -> String {
    region.map_or_else(
        || "none".to_owned(),
        |region| {
            format!(
                "{}|{}|{}..{}",
                region.source().authority(),
                region.source().identity(),
                region.start(),
                region.end(),
            )
        },
    )
}

/// Facts for the fixture forms required by FR-400-AC-8. The values here are
/// normalized into stable scalar fields before they enter the baseline file.
fn fr400_ac8_fixture_facts(package: &CheckedPackage) -> String {
    let graph = package.checked();
    let mut facts = String::new();
    use std::fmt::Write as _;

    let function = graph
        .functions()
        .function_state(0)
        .expect("the fixture function");
    assert_eq!(function.name(), "narrow", "fixture function selection");
    writeln!(
        facts,
        "function|index=0|name={}|parameter-count={}|body-key={}|slots={}",
        function.name(),
        function.parameters().len(),
        graph
            .node_key(function.body())
            .map_or_else(|| "none".to_owned(), fr400_ac8_node_key),
        function.slots(),
    )
    .expect("writing to a string succeeds");

    assert!(
        !graph.dispatch_tables().is_empty(),
        "fixture has a dispatch table"
    );
    for (table_index, table) in graph.dispatch_tables().iter().enumerate() {
        assert!(
            table.candidate_count() > 0,
            "fixture dispatch table has a candidate"
        );
        writeln!(
            facts,
            "dispatch|table={table_index}|candidate-count={}",
            table.candidate_count(),
        )
        .expect("writing to a string succeeds");
        for (entry_index, (receiver, candidate)) in table.entries().iter().enumerate() {
            writeln!(
                facts,
                "dispatch-entry|table={table_index}|entry={entry_index}|receiver={}|body={}|precondition={}|precondition-clauses={}",
                fr400_ac8_effective_id(receiver),
                candidate.body(),
                candidate.precondition().map_or_else(|| "none".to_owned(), |index| index.to_string()),
                candidate.precondition_clauses().iter().map(usize::to_string).collect::<Vec<_>>().join(","),
            )
            .expect("writing to a string succeeds");
        }
    }

    assert!(
        !graph.model_selections().is_empty(),
        "fixture has a model selection"
    );
    for (selection_index, selection) in graph.model_selections().iter().enumerate() {
        writeln!(
            facts,
            "model-selection|index={selection_index}|identity={}",
            selection.identity,
        )
        .expect("writing to a string succeeds");
    }

    let state = graph
        .state_clause("Nonnegative")
        .expect("fixture state clause");
    writeln!(
        facts,
        "state-clause|name={}|kind={}|context={}|has-operation={}|parameter-count={}|identity={}|claim-role={}|claim-ordinal={}|body-key={}|slots={}|binds-result={}",
        state.name(),
        match state.kind() {
            StateClauseKind::Invariant => "invariant",
            StateClauseKind::Constraint => "constraint",
            StateClauseKind::Precondition => "precondition",
            StateClauseKind::Postcondition => "postcondition",
        },
        fr400_ac8_effective_id(state.context()),
        state.operation().is_some(),
        state.parameters().len(),
        fr400_ac8_node_key(state.identity()),
        state.claim().role().as_str(),
        state.claim().ordinal(),
        graph.node_key(state.body().root()).map_or_else(|| "none".to_owned(), fr400_ac8_node_key),
        state.slots(),
        state.binds_result(),
    )
    .expect("writing to a string succeeds");
    let protocol = graph.protocol("P").expect("fixture protocol");
    let keys = graph
        .protocol_node_keys("P")
        .expect("protocol identity map");
    writeln!(
        facts,
        "protocol|name={}|anchor-count={}|attempt-count={}|role-count={}|run-node-count={}",
        protocol.name(),
        protocol.resolved_anchors().len(),
        protocol.attempts().len(),
        protocol.roles().len(),
        keys.nodes().len(),
    )
    .expect("writing to a string succeeds");
    if let Some(key) = &keys.clause() {
        writeln!(
            facts,
            "protocol-key|kind=clause|key={}",
            fr400_ac8_node_key(key)
        )
        .expect("writing to a string succeeds");
    }
    for (id, key) in keys.nodes() {
        writeln!(
            facts,
            "protocol-key|kind=run-node|id={}|key={}",
            id.index(),
            fr400_ac8_node_key(key)
        )
        .expect("writing to a string succeeds");
    }
    for (name, key) in keys.roles() {
        writeln!(
            facts,
            "protocol-key|kind=role|name={name}|key={}",
            fr400_ac8_node_key(key)
        )
        .expect("writing to a string succeeds");
    }
    if let Some(key) = &keys.terminal() {
        writeln!(
            facts,
            "protocol-key|kind=terminal|key={}",
            fr400_ac8_node_key(key)
        )
        .expect("writing to a string succeeds");
    }
    facts
}

/// Every checked identity and its recorded `DeclarationKey`, including keys
/// present only in the occurrence map.
fn fr400_ac8_correspondence(package: &CheckedPackage) -> String {
    let graph = package.checker_record();
    let keys = graph
        .semantic_graph()
        .nodes()
        .map(|node| node.key())
        .chain(graph.occurrences(&route::bounds(), &route::builder(route::STORAGE_BYTES)).map(|(key, _, _)| key))
        .collect::<BTreeSet<_>>();
    let mut facts = String::new();
    use std::fmt::Write as _;

    for key in keys {
        let declaration = graph.checked().resolve_declaration(&key).map_or_else(
            || "none".to_owned(),
            |declaration| format!("{}|{}", declaration.package, declaration.node),
        );
        writeln!(
            facts,
            "node-key={}|declaration-key={declaration}",
            fr400_ac8_node_key(&key)
        )
        .expect("writing to a string succeeds");
    }
    facts
}

/// Every recorded occurrence's `Location` and the exact source region it
/// resolves to on the pre-migration checker graph.
fn fr400_ac8_locations(package: &CheckedPackage) -> String {
    let graph = package.checker_record();
    let mut facts = String::new();
    use std::fmt::Write as _;

    for (node, origin, location) in graph.occurrences(&route::bounds(), &route::builder(route::STORAGE_BYTES)) {
        let region = graph.region(location);
        writeln!(
            facts,
            "node-key={}|role={}|ordinal={}|location={}|region={}",
            fr400_ac8_node_key(&node),
            origin.role().as_str(),
            origin.ordinal(),
            fr400_ac8_location(location),
            fr400_ac8_region(region.as_ref()),
        )
        .expect("writing to a string succeeds");
    }
    facts
}

fn fr400_ac8_locus(locus: Option<&Locus>, package: &CheckedPackage) -> String {
    match locus {
        None => "none".to_owned(),
        Some(Locus::Region(region)) => format!("region:{}", fr400_ac8_region(Some(region))),
        Some(Locus::Occurrence(location)) => format!(
            "occurrence:{}|region:{}",
            fr400_ac8_occurrence_location(location),
            fr400_ac8_region(
                package
                    .checker_record()
                    .occurrence_region(location.node().clone(), location.occurrence())
                    .as_ref(),
            ),
        ),
        Some(Locus::Artifact { identity, pointer }) => format!(
            "artifact:{}|{}|{}",
            identity.authority(),
            identity.identity(),
            pointer,
        ),
        Some(Locus::Input {
            operand,
            member,
            pointer,
        }) => format!(
            "input:{}|{}|{}",
            operand,
            member.as_deref().unwrap_or("none"),
            pointer
                .as_ref()
                .map_or_else(|| "none".to_owned(), ToString::to_string),
        ),
    }
}

fn fr400_ac8_refusal(record: &RefusalRecord, package: &CheckedPackage) -> String {
    let code = record.code();
    let fields = record
        .fields()
        .iter()
        .map(|(field, value)| format!("{field}={}", value.escape_debug()))
        .collect::<Vec<_>>()
        .join(",");
    format!(
        "code={}|cause={}|prefix={}|fields=[{fields}]|locus={}",
        code.code(),
        code.cause(),
        code.prefix().unwrap_or("none"),
        fr400_ac8_locus(record.locus(), package),
    )
}

const FR400_AC8_FIXTURE_EXPECTED: &str = include_str!("fr400_ac8_fixture.expected");
const FR400_AC8_CORRESPONDENCE_EXPECTED: &str = include_str!("fr400_ac8_correspondence.expected");
const FR400_AC8_LOCATIONS_EXPECTED: &str = include_str!("fr400_ac8_locations.expected");
const FR400_AC8_REFUSAL_EXPECTED: &str = include_str!("fr400_ac8_refusal.expected");

#[test]
#[trace("FR-400-AC-8")]
fn evaluator_checked_ownership_preserves_package_facts_and_refusal() {
    let header = unit().replace(
        "model M =",
        "profile m = \"filament.model.complete/v1\";\nmodel M =",
    );
    let source = format!(
        "{}\
         object Order identity (total) {{\n\
           total: Int[0, 9];\n\
           operation size(): Integer;\n\
         }}\n\
         body Size using m on Order::size() {{ 7 }}\n\
         invariant Nonnegative using v on Order at current {{ self.total >= 0 }}\n\
         function narrow using v(x: Integer): Int[0, 9] pure {{ convert<Int[0, 9]>(x) }}\n\
         function Reprice using v(): Boolean pure {{ true }}\n",
        header,
    );
    let package = fr400_ac8_package(&source, CheckMode::Kernel);
    let fixture_facts = fr400_ac8_fixture_facts(&package);
    let correspondence = fr400_ac8_correspondence(&package);
    let locations = fr400_ac8_locations(&package);

    let evaluation = package
        .call(
            &QualifiedName::unqualified("narrow", &route::bounds(), &route::builder(route::STORAGE_BYTES)).expect("function name"),
            vec![Value::Integer(10_i64.into())],
            &ObjectEnvironment::default(),
            &mut route::root(&route::bounds()),
        )
        .expect("the refusal is a completed function call");
    let FamilyOutcome::Evaluated(Outcome::Refused(_cause)) = &evaluation.outcome else {
        panic!(
            "out-of-domain conversion must preserve its refusal: {:?}",
            evaluation.outcome
        );
    };
    let refusal_record =
        fsl_eval::value::refusal_record(&evaluation, |at| package.checker_record().region(at))
            .expect("the refusal has its code, cause, and source locus");
    let refusal = fr400_ac8_refusal(&refusal_record, &package);

    if let Some(path) = std::env::var_os("FR400_AC8_CAPTURE_PATH") {
        let path = std::path::PathBuf::from(path);
        std::fs::create_dir_all(&path).expect("create baseline capture directory");
        for (name, contents) in [
            ("fr400_ac8_fixture.expected", fixture_facts),
            ("fr400_ac8_correspondence.expected", correspondence),
            ("fr400_ac8_locations.expected", locations),
            ("fr400_ac8_refusal.expected", format!("{refusal}\n")),
        ] {
            std::fs::write(path.join(name), contents)
                .unwrap_or_else(|error| panic!("capture {name}: {error}"));
        }
        return;
    }
    assert_eq!(
        fixture_facts, FR400_AC8_FIXTURE_EXPECTED,
        "function/dispatch/model/state/protocol changed"
    );
    assert_eq!(
        correspondence, FR400_AC8_CORRESPONDENCE_EXPECTED,
        "NodeKey/DeclarationKey correspondence changed"
    );
    assert_eq!(
        locations, FR400_AC8_LOCATIONS_EXPECTED,
        "Location or SourceRegion changed"
    );
    assert_eq!(
        refusal,
        FR400_AC8_REFUSAL_EXPECTED.trim_end(),
        "FR-096 refusal code/cause/fields/locus changed"
    );
}

fn compensation_package() -> CheckedPackage {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let model = serde_json::to_vec(&compensation_model::document())
        .expect("the compensation model fixture serializes");
    let package_input = fsl_model_intake::package_input([model.as_slice()], &route::bounds(), &route::builder(route::STORAGE_BYTES)).unwrap();
    let source = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         profile p = \"filament.protocol.finite-global/v1\";\n\
         profile t = \"filament.temporal.event-position.false-extension/v1\";\n\
         model M = {:?};\n\
         protocol P using p over (input: M::Ledger) on origin {{\n\
           role R on M::Ledger;\n\
           compensate Refund for Main::Applied as (fwd: M::Money)\n\
             by R on M::Ledger::pay using t clock \"refund-clock\" {{\n\
             capture saved: M::Money = fwd;\n\
             activate first (trigger: M::Money) when {{ trigger.amount_minor < saved.amount_minor }} {{\n\
               capture activated: Boolean = trigger.amount_minor > 0;\n\
             }}\n\
             within [0,10]; attempts 1 of M::Money;\n\
             retry (earlier: M::Money, later: M::Money) {{\n\
               earlier.amount_minor < later.amount_minor and saved.amount_minor >= 0 and not activated\n\
             }};\n\
             commit never;\n\
             recover (recovered: M::Money) {{ recovered.amount_minor = saved.amount_minor and not activated }};\n\
           }}\n\
           run sequence Main {{\n\
             attempt Update by R on M::Ledger::pay contracts [] as (tried: M::Money) {{ true }};\n\
             effect Applied of Update as (applied: M::Money) {{ true }};\n\
           }}\n\
           finish End as (outcome: Boolean) {{ true }};\n\
         }}\n",
        compensation_model::PACKAGE,
    );
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        fsl_foundation::SourceIdentity::new("protocol-slots", "unit.native"),
        "unit.native",
        source.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the compensation fixture");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = fsl_forms::build_unit(&parsed).expect("S2 builds the compensation unit");
    let models = fsl_semantics::model::intake::admit_unit(
        &unit.selections().models,
        &package_input,
        fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    )
    .expect("I1 admits the compensation model");
    CheckedPackage::link(
        PackageDeclarations::assemble(
            parsed.source().reference().clone(),
            "fixture".to_owned(),
            unit,
            models,
            Vec::new(),
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .expect("the compensation unit assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .expect("the compensation unit checks"),
    )
}

fn money(package: &CheckedPackage, amount: i64) -> Value {
    let types = package.checked().scope().types();
    let declaration = types
        .composites()
        .find(|composite| composite.name() == "M::Money")
        .expect("the selected model declares Money")
        .key();
    types
        .record(
            declaration,
            vec![
                (
                    "amount_minor",
                    filament_exact::FieldValue::Present(Value::Integer(amount.into())),
                ),
                (
                    "currency",
                    filament_exact::FieldValue::Present(Value::Integer(978_i64.into())),
                ),
            ],
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .expect("the money value has every required field")
}

#[test]
#[trace("TC-1071", "FR-390-AC-3", "FR-390-AC-4", "FR-390-AC-5", "FR-049-AC-6")]
#[trace("TC-1072", "FR-390-AC-7", "FR-049-AC-6")]
fn evaluates_a_protocol_slot_and_refuses_an_unread_binder_before_charging() {
    let package = package();
    let keys = package
        .checked()
        .protocol_node_keys("P")
        .expect("the protocol's emitted identity map");
    let checked_protocol = package.checked().protocol("P").expect("checked protocol");
    let check = checked_protocol
        .controls()
        .controls()
        .iter()
        .find(|control| control.kind().label() == "check")
        .expect("checked check control");
    let node = keys
        .nodes()
        .get(&check.node())
        .expect("emitted check node")
        .clone();
    let slot = ProtocolSlot {
        node: node.clone(),
        member: "condition".to_owned(),
        index: None,
    };

    let meter_bounds = route::bounds();
    let mut meter = route::root(&meter_bounds);
    let evaluated = package
        .evaluate_protocol_slot(
            &slot,
            &ProtocolSupply {
                binders: Vec::new(),
                observation: None,
            },
            &mut meter,
        )
        .expect("the checked condition evaluates");
    let ProtocolSlotEvaluation::Evaluated(evaluation) = evaluated else {
        panic!("literal condition did not read an unavailable binder: {evaluated:?}");
    };
    assert!(matches!(
        evaluation.outcome,
        FamilyOutcome::Evaluated(filament_exact::Outcome::Completed(Value::Boolean(true)))
    ));

    let unused = keys
        .binders()
        .first()
        .expect("the protocol has a declared binder")
        .node()
        .clone();
    let failure = package.evaluate_protocol_slot(
        &slot,
        &ProtocolSupply {
            binders: vec![(
                unused.clone(),
                protocol_value(SuppliedValue::Value(Value::Boolean(true))),
            )],
            observation: None,
        },
        &mut meter,
    );
    let Err(CallFailure::Admission(payload)) = failure else {
        panic!("an unread binder must be a typed admission failure: {failure:?}");
    };
    assert!(matches!(
        payload.as_ref(),
        CallAdmissionFailure::Refused(record)
            if record.record.catalog == CatalogCode::new("invalid_runtime_input", "unknown-member")
                && record.locus == CallAdmissionLocus::Binder(unused.clone())
    ));

    let duplicate = package.evaluate_protocol_slot(
        &slot,
        &ProtocolSupply {
            binders: vec![
                (
                    unused.clone(),
                    protocol_value(SuppliedValue::Value(Value::Boolean(true))),
                ),
                (
                    unused.clone(),
                    protocol_value(SuppliedValue::Value(Value::Boolean(false))),
                ),
            ],
            observation: None,
        },
        &mut meter,
    );
    let Err(CallFailure::Admission(payload)) = duplicate else {
        panic!("a repeated source key must be typed admission: {duplicate:?}");
    };
    assert!(matches!(
        payload.as_ref(),
        CallAdmissionFailure::Refused(record)
            if record.record.catalog == CatalogCode::new("invalid_runtime_input", "duplicate-member")
                && record.locus == CallAdmissionLocus::Binder(unused.clone())
    ));

    for (invalid, expected_locus) in [
        (
            ProtocolSlot {
                node: crate::support::ids::node_key([0xA5]),
                member: "condition".to_owned(),
                index: None,
            },
            CallAdmissionLocus::Node(crate::support::ids::node_key([0xA5])),
        ),
        (
            ProtocolSlot {
                node: package
                    .checker_record()
                    .semantic_graph()
                    .nodes()
                    .find(|node| node.node_tag() != NodeTag::Protocol)
                    .expect("a non-protocol package node")
                    .key(),
                member: "condition".to_owned(),
                index: None,
            },
            CallAdmissionLocus::Node(
                package
                    .checker_record()
                    .semantic_graph()
                    .nodes()
                    .find(|node| node.node_tag() != NodeTag::Protocol)
                    .expect("a non-protocol package node")
                    .key(),
            ),
        ),
    ] {
        let result = package.evaluate_protocol_slot(
            &invalid,
            &ProtocolSupply {
                binders: Vec::new(),
                observation: None,
            },
            &mut meter,
        );
        let Err(CallFailure::Admission(payload)) = result else {
            panic!("invalid node selection must refuse: {result:?}");
        };
        assert!(matches!(
            payload.as_ref(),
            CallAdmissionFailure::Refused(record)
                if record.locus == expected_locus
        ));
    }

    let surplus_index = ProtocolSlot {
        node,
        member: "condition".to_owned(),
        index: Some(0),
    };
    let result = package.evaluate_protocol_slot(
        &surplus_index,
        &ProtocolSupply {
            binders: Vec::new(),
            observation: None,
        },
        &mut meter,
    );
    let Err(CallFailure::Admission(payload)) = result else {
        panic!("a single-valued member with an index refuses: {result:?}");
    };
    assert!(matches!(
        payload.as_ref(),
        CallAdmissionFailure::Refused(record)
            if record.record.catalog == CatalogCode::new("missing_declaration", "missing-name")
                && record.locus == CallAdmissionLocus::Member {
                    name: "condition".to_owned(), index: Some(0)
                }
    ));

    let activation = ProtocolSlot {
        node: keys.clause().cloned().expect("protocol clause key"),
        member: "activation.guard".to_owned(),
        index: None,
    };
    let opened = keys
        .binders()
        .iter()
        .find(|binder| binder.name() == "opened")
        .expect("activation binder identity")
        .node()
        .clone();
    let unavailable_cause = CatalogCode::new("incomplete_population", "incomplete-scope");
    let unavailable_meter_bounds = route::bounds();
    let mut unavailable_meter = route::root(&unavailable_meter_bounds);
    let unavailable = package
        .evaluate_protocol_slot(
            &activation,
            &ProtocolSupply {
                binders: vec![(
                    opened.clone(),
                    protocol_value(SuppliedValue::Unavailable(unavailable_cause)),
                )],
                observation: None,
            },
            &mut unavailable_meter,
        )
        .expect("unavailable is retained until its read");
    assert!(matches!(
        unavailable,
        ProtocolSlotEvaluation::Unavailable { binder, cause, .. }
            if binder == opened && cause == unavailable_cause
    ));
    assert!(
        !unavailable_meter.admitted_charges().is_empty(),
        "the arithmetic prefix was charged before the unavailable read"
    );
    let activation_meter_bounds = route::bounds();
    let mut activation_meter = route::root(&activation_meter_bounds);
    let missing = package.evaluate_protocol_slot(
        &activation,
        &ProtocolSupply {
            binders: Vec::new(),
            observation: None,
        },
        &mut activation_meter,
    );
    let Err(CallFailure::Admission(payload)) = missing else {
        panic!("the activation binder is required: {missing:?}");
    };
    assert!(matches!(
        payload.as_ref(),
        CallAdmissionFailure::Refused(record)
            if record.record.catalog == CatalogCode::new("invalid_runtime_input", "missing-member")
                && record.locus == CallAdmissionLocus::Binder(opened.clone())
    ));

    let unknown_before_missing = package.evaluate_protocol_slot(
        &activation,
        &ProtocolSupply {
            binders: vec![(
                unused.clone(),
                protocol_value(SuppliedValue::Value(Value::Boolean(true))),
            )],
            observation: None,
        },
        &mut activation_meter,
    );
    let Err(CallFailure::Admission(payload)) = unknown_before_missing else {
        panic!("unknown input precedes a missing source: {unknown_before_missing:?}");
    };
    assert!(matches!(
        payload.as_ref(),
        CallAdmissionFailure::Refused(record)
            if record.record.catalog == CatalogCode::new("invalid_runtime_input", "unknown-member")
                && record.locus == CallAdmissionLocus::Binder(unused)
    ));

    let wrong_kind = package.evaluate_protocol_slot(
        &activation,
        &ProtocolSupply {
            binders: vec![(
                opened.clone(),
                protocol_value(SuppliedValue::Value(Value::Integer(1_i64.into()))),
            )],
            observation: None,
        },
        &mut activation_meter,
    );
    let Err(CallFailure::Admission(payload)) = wrong_kind else {
        panic!("wrong binder shape must be refused: {wrong_kind:?}");
    };
    assert!(matches!(
        payload.as_ref(),
        CallAdmissionFailure::Refused(record)
            if record.record.catalog == CatalogCode::new("invalid_runtime_input", "wrong-value-kind")
                && record.locus == CallAdmissionLocus::Binder(opened.clone())
    ));

    let admitted = package
        .evaluate_protocol_slot(
            &activation,
            &ProtocolSupply {
                binders: vec![(
                    opened,
                    protocol_value(SuppliedValue::Value(Value::Boolean(true))),
                )],
                observation: None,
            },
            &mut activation_meter,
        )
        .expect("the exact activation binder evaluates");
    let ProtocolSlotEvaluation::Evaluated(evaluation) = admitted else {
        panic!("the supplied activation value was unavailable: {admitted:?}");
    };
    assert!(matches!(
        evaluation.outcome,
        FamilyOutcome::Evaluated(filament_exact::Outcome::Completed(Value::Boolean(true)))
    ));
}

#[test]
#[trace("TC-136", "FR-049-AC-4")]
#[trace("TC-1072", "FR-390-AC-7")]
fn an_unavailable_protocol_binder_is_not_observed_after_a_false_short_circuit() {
    let source = unit().replace("(1 + 2 = 3) and opened", "(1 + 2 = 4) and opened");
    let package = package_from_source(&source);
    let keys = package
        .checked()
        .protocol_node_keys("P")
        .expect("the protocol's emitted identity map");
    let slot = ProtocolSlot {
        node: keys.clause().cloned().expect("protocol clause key"),
        member: "activation.guard".to_owned(),
        index: None,
    };
    let opened = keys
        .binders()
        .iter()
        .find(|binder| binder.name() == "opened")
        .expect("activation binder identity")
        .node()
        .clone();
    let meter_bounds = route::bounds();
    let mut meter = route::root(&meter_bounds);
    let result = package
        .evaluate_protocol_slot(
            &slot,
            &ProtocolSupply {
                binders: vec![(
                    opened,
                    protocol_value(SuppliedValue::Unavailable(CatalogCode::new(
                        "incomplete_population",
                        "incomplete-scope",
                    ))),
                )],
                observation: None,
            },
            &mut meter,
        )
        .expect("the decisive false prefix completes without reading opened");
    assert!(matches!(
        result,
        ProtocolSlotEvaluation::Evaluated(
            filament_eval::Evaluation {
                outcome: FamilyOutcome::Evaluated(filament_exact::Outcome::Completed(
                    Value::Boolean(false)
                )),
                ..
            },
            _
        )
    ));
}

#[test]
// Covers only the capture, trigger, retry and recovery rows of the
// compensation matrix (rows 2-4, 6, 8 and 12); the remaining rows are not
// asserted here, so the whole matrix is not tagged.
#[trace("TC-142", "FR-049-AC-9", "FR-390-AC-1", "FR-390-AC-2")]
fn evaluates_compensation_capture_trigger_retry_and_recovery_from_checked_nodes() {
    let package = compensation_package();
    let keys = package
        .checked()
        .protocol_node_keys("P")
        .expect("the protocol's emitted identity map");
    let binder = |name: &str| {
        keys.binders()
            .iter()
            .find(|binder| binder.name() == name)
            .unwrap_or_else(|| panic!("the protocol emits binder {name}"))
            .node()
            .clone()
    };
    let meter_bounds = route::bounds();
    let mut meter = route::root(&meter_bounds);
    let saved = match package
        .evaluate_protocol_slot(
            &ProtocolSlot {
                node: keys.compensations()[&0].clone(),
                member: "registration_captures".to_owned(),
                index: Some(0),
            },
            &ProtocolSupply {
                binders: vec![(
                    binder("fwd"),
                    protocol_value(SuppliedValue::Value(money(&package, 5))),
                )],
                observation: None,
            },
            &mut meter,
        )
        .expect("the registration capture initializer evaluates")
    {
        ProtocolSlotEvaluation::Evaluated(
            filament_eval::Evaluation {
                outcome: FamilyOutcome::Evaluated(filament_exact::Outcome::Completed(value)),
                ..
            },
            _,
        ) => value,
        other => panic!("the capture returns its frozen value: {other:?}"),
    };
    assert_eq!(
        filament_exact::compare_keys(&saved, &money(&package, 5), &route::bounds(), &route::builder(route::STORAGE_BYTES)),
        Some(std::cmp::Ordering::Equal)
    );

    let trigger = package
        .evaluate_protocol_slot(
            &ProtocolSlot {
                node: keys.compensations()[&0].clone(),
                member: "trigger.guard".to_owned(),
                index: None,
            },
            &ProtocolSupply {
                binders: vec![
                    (
                        binder("trigger"),
                        protocol_value(SuppliedValue::Value(money(&package, 3))),
                    ),
                    (
                        binder("saved"),
                        protocol_value(SuppliedValue::Value(saved.clone())),
                    ),
                ],
                observation: None,
            },
            &mut meter,
        )
        .expect("the trigger guard evaluates over its exact sources");
    assert!(matches!(
        trigger,
        ProtocolSlotEvaluation::Evaluated(
            filament_eval::Evaluation {
                outcome: FamilyOutcome::Evaluated(filament_exact::Outcome::Completed(
                    Value::Boolean(true)
                )),
                ..
            },
            _
        )
    ));

    let activation = package
        .evaluate_protocol_slot(
            &ProtocolSlot {
                node: keys.compensations()[&0].clone(),
                member: "activation_captures".to_owned(),
                index: Some(0),
            },
            &ProtocolSupply {
                binders: vec![(
                    binder("trigger"),
                    protocol_value(SuppliedValue::Value(money(&package, 3))),
                )],
                observation: None,
            },
            &mut meter,
        )
        .expect("the activation capture evaluates");
    assert!(matches!(
        activation,
        ProtocolSlotEvaluation::Evaluated(
            filament_eval::Evaluation {
                outcome: FamilyOutcome::Evaluated(filament_exact::Outcome::Completed(
                    Value::Boolean(true)
                )),
                ..
            },
            _
        )
    ));

    let retry = package
        .evaluate_protocol_slot(
            &ProtocolSlot {
                node: keys.compensations()[&0].clone(),
                member: "retry.relation".to_owned(),
                index: None,
            },
            &ProtocolSupply {
                binders: vec![
                    (
                        binder("earlier"),
                        protocol_value(SuppliedValue::Value(money(&package, 1))),
                    ),
                    (
                        binder("later"),
                        protocol_value(SuppliedValue::Value(money(&package, 2))),
                    ),
                    (
                        binder("saved"),
                        protocol_value(SuppliedValue::Value(saved.clone())),
                    ),
                    (
                        binder("activated"),
                        protocol_value(SuppliedValue::Value(Value::Boolean(false))),
                    ),
                ],
                observation: None,
            },
            &mut meter,
        )
        .expect("the retry relation evaluates from supplied attempt and capture values");
    assert!(matches!(
        retry,
        ProtocolSlotEvaluation::Evaluated(
            filament_eval::Evaluation {
                outcome: FamilyOutcome::Evaluated(filament_exact::Outcome::Completed(
                    Value::Boolean(true)
                )),
                ..
            },
            _
        )
    ));

    let recovery = package
        .evaluate_protocol_slot(
            &ProtocolSlot {
                node: keys.compensations()[&0].clone(),
                member: "recovery.predicate".to_owned(),
                index: None,
            },
            &ProtocolSupply {
                binders: vec![
                    (
                        binder("recovered"),
                        protocol_value(SuppliedValue::Value(money(&package, 5))),
                    ),
                    (binder("saved"), protocol_value(SuppliedValue::Value(saved))),
                    (
                        binder("activated"),
                        protocol_value(SuppliedValue::Value(Value::Boolean(false))),
                    ),
                ],
                observation: None,
            },
            &mut meter,
        )
        .expect("the recovery predicate evaluates from its supplied capture");
    assert!(matches!(
        recovery,
        ProtocolSlotEvaluation::Evaluated(
            filament_eval::Evaluation {
                outcome: FamilyOutcome::Evaluated(filament_exact::Outcome::Completed(
                    Value::Boolean(true)
                )),
                ..
            },
            _
        )
    ));
}

#[trace("TC-1073", "FR-390-AC-9", "FR-390-AC-10", "FR-049-AC-6")]
// Exercises the `work_units` counter only: exact, one-short and zero budgets,
// fresh-meter retry and shared-meter accumulation. Per-counter accounting
// coverage and the deep-stack cases are not asserted here.
#[trace("FR-049-AC-8", "NFR-009-AC-4")]
#[test]
fn protocol_slot_calls_share_meter_usage_and_obey_work_boundaries() {
    let package = package();
    let keys = package
        .checked()
        .protocol_node_keys("P")
        .expect("the protocol's emitted identity map");
    let opened = keys
        .binders()
        .iter()
        .find(|binder| binder.name() == "opened")
        .expect("activation binder identity")
        .node()
        .clone();
    let slot = ProtocolSlot {
        node: keys.clause().cloned().expect("protocol clause key"),
        member: "activation.guard".to_owned(),
        index: None,
    };
    let supply = ProtocolSupply {
        binders: vec![(
            opened,
            protocol_value(SuppliedValue::Value(Value::Boolean(true))),
        )],
        observation: None,
    };

    let measured_bounds = route::bounds();
    let mut measured = route::root(&measured_bounds);
    let measured_result = package
        .evaluate_protocol_slot(&slot, &supply, &mut measured)
        .expect("the measured call completes");
    assert!(matches!(
        measured_result,
        ProtocolSlotEvaluation::Evaluated(
            filament_eval::Evaluation {
                outcome: FamilyOutcome::Evaluated(filament_exact::Outcome::Completed(
                    Value::Boolean(true)
                )),
                ..
            },
            _
        )
    ));
    let used = measured.consumed(filament_exact::LimitKind::WorkUnits);
    assert!(used > 0, "the arithmetic expression consumed work");

    let mut exact_limits = UNLIMITED;
    exact_limits.work_units = used;
    let mut exact = Meter::new(exact_limits);
    let exact_result = package
        .evaluate_protocol_slot(&slot, &supply, &mut exact)
        .expect("exact measured usage completes");
    assert!(matches!(
        exact_result,
        ProtocolSlotEvaluation::Evaluated(
            filament_eval::Evaluation {
                outcome: FamilyOutcome::Evaluated(filament_exact::Outcome::Completed(
                    Value::Boolean(true)
                )),
                ..
            },
            _
        )
    ));
    assert_eq!(exact.consumed(filament_exact::LimitKind::WorkUnits), used);

    let mut short_limits = UNLIMITED;
    short_limits.work_units = used - 1;
    let mut short = Meter::new(short_limits);
    let stopped = package
        .evaluate_protocol_slot(&slot, &supply, &mut short)
        .expect("an exhausted evaluator returns its typed outcome");
    assert!(matches!(
        stopped,
        ProtocolSlotEvaluation::Evaluated(filament_eval::Evaluation {
            outcome: FamilyOutcome::Evaluated(filament_exact::Outcome::Incomplete(ref record)),
            ..
        }, _) if record.limit_kind == filament_exact::LimitKind::WorkUnits
    ));
    assert_eq!(
        short.consumed(filament_exact::LimitKind::WorkUnits),
        used - 1,
        "the denied next charge does not advance the meter"
    );

    let mut zero_limits = UNLIMITED;
    zero_limits.work_units = 0;
    let mut zero = Meter::new(zero_limits);
    let stopped = package
        .evaluate_protocol_slot(&slot, &supply, &mut zero)
        .expect("zero budget is a typed incomplete outcome");
    assert!(matches!(
        stopped,
        ProtocolSlotEvaluation::Evaluated(filament_eval::Evaluation {
            outcome: FamilyOutcome::Evaluated(filament_exact::Outcome::Incomplete(ref record)),
            ..
        }, _) if record.limit_kind == filament_exact::LimitKind::WorkUnits
    ));
    assert_eq!(zero.consumed(filament_exact::LimitKind::WorkUnits), 0);

    let retry_bounds = route::bounds();
    let mut retry = route::root(&retry_bounds);
    let retried = package
        .evaluate_protocol_slot(&slot, &supply, &mut retry)
        .expect("a fresh sufficient meter completes the same immutable call");
    assert!(matches!(
        retried,
        ProtocolSlotEvaluation::Evaluated(
            filament_eval::Evaluation {
                outcome: FamilyOutcome::Evaluated(filament_exact::Outcome::Completed(
                    Value::Boolean(true)
                )),
                ..
            },
            _
        )
    ));
    assert_eq!(
        retry.consumed(filament_exact::LimitKind::WorkUnits),
        used,
        "fresh-meter retry reproduces the measured usage"
    );

    let shared_bounds = route::bounds();
    let mut shared = route::root(&shared_bounds);
    package
        .evaluate_protocol_slot(&slot, &supply, &mut shared)
        .expect("first shared-metre call completes");
    package
        .evaluate_protocol_slot(&slot, &supply, &mut shared)
        .expect("second shared-metre call completes");
    assert_eq!(
        shared.consumed(filament_exact::LimitKind::WorkUnits),
        used * 2,
        "the caller's one meter accumulates both calls"
    );
}

/// The `check` control's `condition` slot of `package`'s protocol `P`, with
/// the binder keys of the protocol.
fn check_condition(package: &CheckedPackage) -> (ProtocolSlot, filament_exact::NodeKey) {
    let keys = package
        .checked()
        .protocol_node_keys("P")
        .expect("the protocol's emitted identity map");
    let check = package
        .checked()
        .protocol("P")
        .expect("checked protocol")
        .controls()
        .controls()
        .iter()
        .find(|control| control.kind().label() == "check")
        .expect("checked check control");
    let node = keys
        .nodes()
        .get(&check.node())
        .expect("emitted check node")
        .clone();
    let opened = keys
        .binders()
        .iter()
        .find(|binder| binder.name() == "opened")
        .expect("activation binder identity")
        .node()
        .clone();
    (
        ProtocolSlot {
            node,
            member: "condition".to_owned(),
            index: None,
        },
        opened,
    )
}

/// TC-136 H4: a `ProtocolSlot` selected from another package's protocol, and
/// a slot whose supply is for a different slot, are refused before any
/// charge and leave the meter unchanged.
#[trace("TC-136", "FR-049-AC-1")]
#[test]
fn h4_a_foreign_slot_or_a_supply_for_another_slot_is_refused_before_any_charge() {
    let package = package();
    let other = package_from_source(&unit().replace("check Ready", "check Elsewhere"));
    let (own_slot, opened) = check_condition(&package);
    let (foreign_slot, _) = check_condition(&other);
    assert_ne!(
        own_slot.node, foreign_slot.node,
        "the other package's slot names a different node"
    );
    let empty = ProtocolSupply {
        binders: Vec::new(),
        observation: None,
    };
    let meter_bounds = route::bounds();
    let mut meter = route::root(&meter_bounds);
    let Err(CallFailure::Admission(payload)) =
        package.evaluate_protocol_slot(&foreign_slot, &empty, &mut meter)
    else {
        panic!("a slot of another package's protocol must be refused");
    };
    assert!(matches!(
        payload.as_ref(),
        CallAdmissionFailure::Refused(record)
            if record.locus == CallAdmissionLocus::Node(foreign_slot.node.clone())
    ));
    assert_eq!(meter, Meter::new(UNLIMITED), "refused before any charge");

    // The `condition` slot reads no binder; the supply is for `activation.guard`.
    let wrong_supply = ProtocolSupply {
        binders: vec![(
            opened.clone(),
            protocol_value(SuppliedValue::Value(Value::Boolean(true))),
        )],
        observation: None,
    };
    let Err(CallFailure::Admission(payload)) =
        package.evaluate_protocol_slot(&own_slot, &wrong_supply, &mut meter)
    else {
        panic!("a supply for a different slot must be refused");
    };
    assert!(matches!(
        payload.as_ref(),
        CallAdmissionFailure::Refused(record)
            if record.record.catalog == CatalogCode::new("invalid_runtime_input", "unknown-member")
                && record.locus == CallAdmissionLocus::Binder(opened)
    ));
    assert_eq!(meter, Meter::new(UNLIMITED), "refused before any charge");
    // `ProtocolSlot` is a public selector: this test constructs the valid
    // selection from its public fields, then confirms package admission is
    // the boundary that validates it.
    let admitted = package
        .evaluate_protocol_slot(&own_slot, &empty, &mut meter)
        .expect("a caller-constructed slot selected from this package is admitted");
    assert!(matches!(admitted, ProtocolSlotEvaluation::Evaluated(_)));
}

/// Fixture U of TC-1072: a protocol over the dispatch model's object type `A`
/// whose second protocol capture, `gate`, dispatches the query operation
/// `ready()`; `precondition` is that operation's effective precondition.
fn gated_package(precondition: bool) -> CheckedPackage {
    let (package, _) = crate::state_model_family::simulation_package_over(
        "protocol Refunds using p over (view: M::A) on origin {\n\
           capture order: Boolean = view.flag;\n\
           capture gate: Boolean = view.ready();\n\
           role R on M::A;\n\
           run sequence Main { check Ready using v { true }; }\n\
           finish End as (outcome: Boolean) { true };\n\
         }\n",
        precondition,
        false,
    );
    package
}

/// The `gate` capture slot of [`gated_package`] evaluated over the present
/// object, with the dispatched `ready()` call's precondition as given.
fn evaluate_gate(precondition: bool) -> ProtocolSlotEvaluation {
    let package = gated_package(precondition);
    let keys = package
        .checked()
        .protocol_node_keys("Refunds")
        .expect("the protocol's emitted identity map");
    let view = keys
        .binders()
        .iter()
        .find(|binder| binder.name() == "view")
        .expect("the protocol binds view")
        .node()
        .clone();
    let model_view = crate::state_model_family::view();
    let (_, present, _) = crate::state_model_family::objects(package.checker_record(), &model_view);
    let selected = fsl_semantics::model::observation::DocumentRef {
        authority: "test".to_owned(),
        identity: "now".to_owned(),
    };
    let snapshot = serde_json::json!({
        "format": "filament.state.snapshot/v1",
        "identity": {
            "authority": selected.authority.clone(),
            "identity": selected.identity.clone(),
            },
        "observation": "current",
        "model": {"identity": "test/orders"},
        "populations": [{
            "population": "ix://test/orders/pop",
            "complete": true,
            "objects": [{
                "key": "present",
                "type": "ix://test/orders/A",
                "fields": {
                    "flag": {"boolean": true},
                    "next": {"reference": {"population": "ix://test/orders/pop", "key": "present"}},
                },
            }],
        }],
    });
    let model_bytes = crate::state_model_family::model_document();
    let packages = fsl_model_intake::package_input([model_bytes.as_slice()], &route::bounds(), &route::builder(route::STORAGE_BYTES))
        .expect("the source model remains an FR-106 package input");
    let snapshots = [(selected.clone(), serde_json::to_vec(&snapshot).unwrap())]
        .into_iter()
        .collect();
    let observation = fsl_package::evaluation_view::evaluation_view(&package).admit_protocol_observation(
        &package.checked().model_selections()[0],
        &packages,
        fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
        &snapshots,
        &selected,
        fsl_semantics::model::observation::ObservationLimits::default(),
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    );
    let slot = ProtocolSlot {
        node: keys.clause().cloned().expect("protocol clause key"),
        member: "captures".to_owned(),
        index: Some(1),
    };
    let meter_bounds = route::bounds();
    let mut meter = route::root(&meter_bounds);
    package
        .evaluate_protocol_slot(
            &slot,
            &ProtocolSupply {
                binders: vec![(
                    view,
                    fsl_eval::value::ProtocolSuppliedValue {
                        value: SuppliedValue::Value(Value::Reference(present)),
                        references: vec![fsl_eval::value::ProtocolReferenceOccurrence {
                            path: Vec::new(),
                            population: filament_exact::NodeKey::new(
                                "test/orders",
                                vec![
                                    filament_exact::PathSegment::Text("relation".to_owned()),
                                    filament_exact::PathSegment::Text("population".to_owned()),
                                    filament_exact::PathSegment::Text(
                                        "ix://test/orders/pop".to_owned(),
                                    ),
                                ],
                                0,
                            )
                            .unwrap(),
                        }],
                    },
                )],
                observation: Some(&observation),
            },
            &mut meter,
        )
        .expect("the capture slot evaluates")
}

/// TC-1072 rows 7 and 8 / FR-390-AC-8: a capture initializer whose
/// dispatched call has a false precondition gives the capture slot an
/// `Undefined` result with reason `precondition-false` naming the operation
/// and no value (the category and exit status 10 follow from the
/// `FamilyResult::Undefined` variant and are not asserted separately); the same slot with the precondition true
/// completes with `true` (exit status 0).
#[trace("TC-1072", "FR-390-AC-8")]
#[test]
fn an_undefined_capture_is_precondition_false_and_a_true_precondition_completes() {
    let capture_gate = |precondition: bool| {
        let ProtocolSlotEvaluation::Evaluated(evaluation) = evaluate_gate(precondition) else {
            panic!("the view binder was supplied");
        };
        evaluation.outcome
    };

    let FamilyOutcome::FamilyEvaluated(filament_eval::FamilyResult::Undefined(cause)) =
        capture_gate(false)
    else {
        panic!("a false precondition leaves the capture undefined");
    };
    assert_eq!(
        cause.undefined_record().reason.as_str(),
        "precondition-false"
    );
    assert_eq!(cause.undefined_record().fields["operation"], "ready");

    let FamilyOutcome::Evaluated(filament_exact::Outcome::Completed(Value::Boolean(true))) =
        capture_gate(true)
    else {
        panic!("a true precondition completes the capture");
    };
}

/// A dispatched call's receiver and every charge of its body belong to the
/// binder the receiver is, in both the precondition and the body frame
/// (FR-520-AC-11).
#[trace("TC-1072", "FR-520-AC-11", "TC-1315")]
#[test]
fn a_dispatched_call_charges_its_body_to_the_binder_of_its_receiver() {
    let evaluated = evaluate_gate(true);
    let ProtocolSlotEvaluation::Evaluated(_, charges) = &evaluated else {
        panic!("the view binder was supplied: {evaluated:?}");
    };
    let package = gated_package(true);
    let keys = package
        .checked()
        .protocol_node_keys("Refunds")
        .expect("the protocol's emitted identity map");
    let view = keys
        .binders()
        .iter()
        .find(|binder| binder.name() == "view")
        .expect("the protocol binds view")
        .node()
        .clone();
    let counters = [
        filament_exact::LimitKind::IntegerBits,
        filament_exact::LimitKind::DecimalDigits,
        filament_exact::LimitKind::ScaleExpansion,
        filament_exact::LimitKind::TextInputBytes,
        filament_exact::LimitKind::TextScalars,
        filament_exact::LimitKind::NormalizedScalars,
        filament_exact::LimitKind::UnitEdges,
        filament_exact::LimitKind::ValueOccurrences,
        filament_exact::LimitKind::WorkUnits,
        filament_exact::LimitKind::ResultUnits,
    ];
    let of = |amounts: &fsl_eval::value::ChargeAmounts| counters.map(|kind| amounts.amount(kind));
    assert_eq!(
        of(charges.unattributed()),
        [0; 10],
        "every charge of the dispatch is made over the receiver"
    );
    let entry = of(charges.binder(&view).expect("the receiver binder was read"));
    assert_eq!(entry, of(&charges.total()));
    assert!(entry.iter().any(|amount| *amount > 0), "{entry:?}");
}
