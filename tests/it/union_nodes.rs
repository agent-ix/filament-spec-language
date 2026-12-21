// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-320 (TC-827, TC-828) through the public spine: a unit holding a union,
//! a construction and a `case` is compiled and emitted, recompiled from its
//! retained source, and its `case` arm's claim is a requested item of the
//! emitted package.

use filament_semantic_value::checking::CheckMode;
use std::collections::BTreeSet;

use filament_checked::model::capability::Capability;
use fsl_foundation::bound::DomainKind;
use fsl_foundation::{BackendId, Setting, SourceIdentity};
use fsl_replay::spine::DependencyInput;
use fsl_replay::{compile_package, ReplayLimits, StageLimits};
use fsl_replay_base::test_support::prelude::FixtureContext;
use fsl_route::request::items_from_requirements;
use fsl_route::{BackendDescriptor, Candidate, Mode, ProviderOrigin, Registry};
use ix_trace_rs::trace;
use serde_json::Value;

use crate::support::front_end::emitted;

const UNIT: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.value.complete/v1\";\n\
    union Shape { Empty, Circle(Integer), Rect(Integer, Integer) }\n\
    function area using v(s: Shape): Integer pure \
    { case s { Empty: 0; Circle(r): r; Rect(w, h): w * h; } }\n\
    function rect using v(): Shape pure { Shape::Rect(2, 3) }\n";

fn identity() -> SourceIdentity {
    SourceIdentity::new("test", "union-nodes")
}

/// The package's `semantic_graph` nodes.
fn nodes(wire: &Value) -> &[Value] {
    wire["semantic_graph"]["nodes"]
        .as_array()
        .expect("a node list")
}

/// TC-827 step 2: the retained source recompiles, through the facade replay
/// recompiles with, to the emitted package bytes.
#[trace("FR-320-AC-1", "TC-827")]
#[test]
fn a_union_unit_recompiles_to_its_emitted_package() {
    let original = emitted(
        identity(),
        "unit.native",
        UNIT.as_bytes(),
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        &DependencyInput::default(),
    )
    .expect("the unit compiles and emits");
    let wire: Value = serde_json::from_slice(original.package().bytes()).expect("a JSON wire");
    let forms: BTreeSet<&str> = nodes(&wire)
        .iter()
        .filter_map(|node| node["semantic_form"].as_str())
        .collect();
    for form in ["union", "union_value", "case"] {
        assert!(forms.contains(form), "the emitted package holds a {form}");
    }

    let stages: StageLimits = [(Setting::S1InputBytes, 1 << 20)].into_iter().collect();
    let fixture = FixtureContext::new();
    let recompiled = compile_package(
        fsl_replay::CompileRequest::new(
            fsl_replay::CompileUnit {
                source: identity(),
                package_name: "union-nodes".to_owned(),
                path: "unit.native",
                bytes: original.sources()[0].text().as_bytes(),
            },
            &fsl_semantics::model::intake::ModelPackageInput::new(),
            &DependencyInput::default(),
            stages,
            ReplayLimits::default(),
        ),
        &fixture.exec(),
    )
    let recompiled = compile_package(fsl_replay::CompileRequest::new(
        fsl_replay::CompileUnit {
            source: identity(),
            package_name: "union-nodes".to_owned(),
            path: "unit.native",
            bytes: original.sources()[0].text().as_bytes(),
        },
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        &DependencyInput::default(),
        stages,
        ReplayLimits::default(),
    ), &fixture.exec())
    .expect("the retained source recompiles");
    assert_eq!(recompiled.package().bytes(), original.package().bytes());
}

/// TC-828 step 1: `area`'s one claim, the multiplication in the `Rect` arm,
/// is a `value-validity` item of the emitted package, and the `case` node
/// names it. The IR and CG arms that settle such an item `unsupported` are
/// not part of this repository, so FSL's side is that it requests the item
/// and records no settlement of its own.
#[trace("FR-320-AC-3", "TC-828")]
#[test]
fn a_claim_inside_a_case_arm_is_requested_as_a_value_validity_item() {
    let original = emitted(
        identity(),
        "unit.native",
        UNIT.as_bytes(),
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        &DependencyInput::default(),
    )
    .expect("the unit compiles and emits");
    let mut wire: Value = serde_json::from_slice(original.package().bytes()).expect("a JSON wire");
    fsl_package::wire_id::resolve_operand_slots_bounded(
        &mut wire,
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
        .expect("every operand slot names a row entry");

    let descriptor = BackendDescriptor::new(
        Candidate::new(BackendId::new("kani")),
        ProviderOrigin::Linked,
        fsl_route::ProviderParty::FirstParty,
        [(Capability::ValueValidity, Mode::Bounded)],
        Some(BTreeSet::from([DomainKind::Collection])),
        None,
    )
    .expect("a well-formed descriptor");
    let mut registry = Registry::new();
    registry.register(descriptor).expect("one registration");

    // The checked package the emission was written from.
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        identity(),
        "unit.native",
        UNIT.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the unit");
    let unit = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    let graph = fsl_semantics::check::PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "union-nodes".to_string(),
        unit,
        Vec::new(),
        Vec::new(),
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .expect("the unit assembles")
    .check(
        CheckMode::Linked,
        filament_semantic_value::checking::CheckingLimits::default(),
        &crate::reward_evaluator::ZeroRewardEvaluator,
    )
    .expect("the unit checks");
    let items = items_from_requirements(graph.requirements(), &registry, None);
    let [item] = items.as_slice() else {
        panic!("area's multiplication is its one claim: {items:#?}");
    };
    assert_eq!(item.kind(), Capability::ValueValidity);

    let node = fsl_package::wire_id::WireGraph::of_package_value(
        &wire,
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .expect("the emitted graph")
    .wire_value(item.node())
    .expect("the item's node is written to the package");
    let written = nodes(&wire)
        .iter()
        .find(|candidate| candidate["node_id"] == node)
        .expect("the item's node is written to the package");
    assert_eq!(written["semantic_form"], "binary");
    let case = nodes(&wire)
        .iter()
        .find(|candidate| candidate["semantic_form"] == "case")
        .expect("the package holds the case");
    let names_it = case["dependencies"]
        .as_array()
        .expect("dependencies")
        .contains(&node);
    assert!(names_it, "the case names its arm's multiplication");
}
