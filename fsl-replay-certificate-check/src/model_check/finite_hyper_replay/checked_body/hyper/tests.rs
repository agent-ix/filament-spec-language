// SPDX-License-Identifier: AGPL-3.0-or-later
//! Real checked source and admitted-package body controls.

use super::*;
use crate::spine::{self, ComposedUnit};
use filament_eval::FamilyOutcome;
use filament_exact::{FieldValue, Outcome, UniverseId};
use filament_semantic_value::catalog::UndefinedCoded;
use filament_semantic_value::object_closure::ObjectClosure;
use fsl_eval::simulation::model::PackageModelInput;
use fsl_model_intake::package_input;
use fsl_replay_base::test_support::prelude::*;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use ix_trace_rs::trace;

const READ_HELPER: &str = "function read using v(x: Config::ConfigVersion): Integer pure { let held = x in convert<Integer>(held.versionNumber) }";

fn fixture(
    body: &str,
    helpers: &str,
) -> (
    ComposedUnit,
    fsl_semantics::model::intake::ModelPackageInput,
) {
    let root = crate::exec_fixture::Root::new();
    let context = root.ctx();
    let packages = package_input(
        [crate::reference_fixture::DOMAIN_PACKAGE.as_bytes()],
        context.bounds(),
        context.builder(),
    )
    .expect("the real ConfigVersion domain admits");
    let source = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         profile inf = \"filament.temporal.infinite-trace/v1\";\n\
         model Config = \"example/config-version\";\n\
         {helpers}\n\
         hyper Reads using inf over behaviours (v: Config::ConfigVersion) \
         forall trace a of Config forall trace b of Config {{ always holds({body}) }}\n"
    );
    let unit = spine::compose(
        crate::SourceIdentity::new("checker-body", "hyper-cursors"),
        "hyper-cursors.native",
        source.as_bytes(),
        &packages,
        &spine::DependencyInput::default(),
        spine::SpineLimits::default(),
    )
    .expect("the actual model hyper clause checks and emits");
    (unit, packages)
}

fn clause(unit: &ComposedUnit) -> &CheckedHyperClause {
    &unit.package.checked().hyper_clauses()[0]
}
fn atom(clause: &CheckedHyperClause) -> FormulaNodeId {
    let index = clause
        .formula()
        .nodes()
        .iter()
        .position(|node| matches!(node, filament_checked::model::temporal::FormulaNode::Holds))
        .expect("the actual formula has an atom");
    FormulaNodeId::from_arena_index(index)
}
fn reference(unit: &ComposedUnit, clause: &CheckedHyperClause) -> ObjectReference {
    let object_type = clause.parameters()[0].object().clone();
    let key = unit
        .package
        .checked()
        .object_type_key(&object_type)
        .expect("the actual checked object type resolves");
    let universe = fsl_semantics::model::key::object_type_node_key(
        key,
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .expect("the domain declaration has its structural universe key");
    fsl_replay_base::test_support::fixture_object_reference(
        UniverseId::construct(
            universe,
            fsl_replay_base::test_support::fixture_bounds(),
            fsl_replay_base::test_support::fixture_storage(),
        )
        .expect("the fixture universe fits"),
        object_type,
        "v",
    )
}
fn with_identity(reference: &ObjectReference, identity: &str) -> ObjectReference {
    let universe = UniverseId::construct(
        reference.universe().root_type().clone(),
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .expect("the fixture universe fits");
    fsl_replay_base::test_support::fixture_object_reference(
        universe,
        reference.object_type().clone(),
        identity,
    )
}
fn environment(unit: &ComposedUnit, key: &ObjectReference, version: i64) -> ObjectEnvironment {
    let fixture = FixtureContext::new();
    ObjectEnvironment::new(
        ObjectClosure::new(
            unit.package.checked().scope().types(),
            [(
                key.clone(),
                vec![(
                    "versionNumber",
                    FieldValue::Present(Value::Integer(fixture_integer_value(i128::from(version)))),
                )],
            )],
            &[],
            fixture.bounds(),
            fixture.storage(),
        )
        .expect("the typed model object closure admits"),
    )
}
fn bindings(clause: &CheckedHyperClause, reference: &ObjectReference) -> Vec<HyperSlot> {
    clause
        .atom_slots()
        .iter()
        .map(|_| HyperSlot::Bound(Value::Reference(reference.clone())))
        .collect()
}
fn truth(evaluation: Evaluation, expected: bool) {
    assert!(
        matches!(evaluation.outcome, FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(value))) if value==expected)
    );
}

#[test]
#[trace("FR-487-AC-3", "FR-487-AC-9")]
fn source_atom_reads_each_actual_component_with_one_shared_reference() {
    let (unit, _) = fixture("v.versionNumber @ a = v.versionNumber @ b", "");
    let clause = clause(&unit);
    let reference = reference(&unit, clause);
    let zero = environment(&unit, &reference, 0);
    let one = environment(&unit, &reference, 1);
    let root = crate::exec_fixture::Root::new();
    let mut context = root.ctx();
    let package = SubjectPackage::Source {
        package: &unit.package,
        read: None,
    };
    for (components, expected) in [([&zero, &zero], true), ([&zero, &one], false)] {
        truth(
            evaluate_hyper_atom(
                &package,
                clause,
                atom(clause),
                bindings(clause, &reference),
                &components,
                None,
                context.exec_mut(),
            )
            .expect("the real source atom evaluates"),
            expected,
        );
    }
}

#[test]
#[trace("FR-487-AC-9", "FR-049-AC-6")]
fn absent_parameter_survives_helper_argument_and_let_until_its_actual_read() {
    let (unit, _) = fixture("read(v @ a) = 0", READ_HELPER);
    let clause = clause(&unit);
    let reference = reference(&unit, clause);
    let present = environment(&unit, &reference, 1);
    let absent = ObjectEnvironment::default();
    let slots = clause
        .atom_slots()
        .iter()
        .map(|slot| {
            if slot.trace() == 0 {
                HyperSlot::Absent {
                    key: reference.clone(),
                    population: fsl_semantics::model::key::PopulationKey::decode(
                        "config_history".to_owned(),
                    ),
                }
            } else {
                HyperSlot::Bound(Value::Reference(reference.clone()))
            }
        })
        .collect();
    let root = crate::exec_fixture::Root::new();
    let mut context = root.ctx();
    let result = evaluate_hyper_atom(
        &SubjectPackage::Source {
            package: &unit.package,
            read: None,
        },
        clause,
        atom(clause),
        slots,
        &[&absent, &present],
        None,
        context.exec_mut(),
    )
    .expect("absence is a typed evaluation result");
    let FamilyOutcome::FamilyEvaluated(FamilyResult::Undefined(cause)) = result.outcome else {
        panic!("the helper read must retain the absent-key result");
    };
    assert_eq!(
        cause.undefined_record(),
        StateModelUndefined::AbsentKey {
            binding: "config_history".to_owned(),
            key: render_identity(b"v"),
        }
        .undefined_record()
    );
}

#[test]
#[trace("FR-487-AC-3", "FR-940-AC-16")]
fn admitted_package_atom_uses_its_own_projection_and_component_slots() {
    let (unit, packages) = fixture("v.versionNumber @ a = v.versionNumber @ b", "");
    let source_clause = clause(&unit);
    let reference = reference(&unit, source_clause);
    let zero = environment(&unit, &reference, 0);
    let one = environment(&unit, &reference, 1);
    let read_limits =
        fsl_package_base::V2ReadLimits::bounded(16_777_216).with_artifact_bytes(1_048_576);
    let root = crate::exec_fixture::Root::new();
    let mut context = root.ctx();
    let evidence = fsl_package_read::internal::package_admission::checked_package_evidence(
        &packages,
        &std::collections::BTreeMap::new(),
    )
    .expect("the actual selected domain supplies native admission evidence");
    let admitted =
        fsl_package_read::internal::package_admission::admit_checked_package_with_catalog(
            unit.emitted.bytes(),
            &evidence,
            &fsl_semantics::library::bundle::DefinitionCatalog::default(),
            read_limits,
            context.bounds(),
            context.builder(),
        )
        .expect("the genuine emitted package admits");
    let root = crate::exec_fixture::Root::new();
    let mut context = root.ctx();
    let identities = fsl_package_read::source_read::identity_rows(
        unit.emitted_unit.emission(),
        &admitted,
        context.bounds(),
        context.builder(),
    )
    .expect("the actual emission identity rows join");
    let equality = fsl_package_read::source_read::equality_witness(
        unit.emitted_unit.emission(),
        &admitted,
        context.bounds(),
        context.builder(),
    )
    .expect("the actual equality witness joins");
    let bare = BarePackage::new(&admitted)
        .with_canonical_bytes(unit.emitted.bytes())
        .with_supply(
            fsl_package_read::bare::BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            context.bounds(),
            context.builder(),
        )
        .expect("the actual package supplies admit");
    let input = PackageModelInput::of_bounded(
        &bare,
        &packages,
        ModelNormalizationLimits::default(),
        context.bounds(),
        context.builder(),
    )
    .expect("the original package model metadata admits");
    let claim = source_clause
        .occurrence()
        .expect("the assembled source clause has its occurrence");
    let rebuilt = input
        .hyper_clause(claim, 10000, context.bounds(), context.builder())
        .expect("the admitted clause rebuilds");
    truth(
        evaluate_hyper_atom(
            &SubjectPackage::Package(&input),
            &rebuilt,
            atom(&rebuilt),
            bindings(&rebuilt, &reference),
            &[&zero, &one],
            None,
            context.exec_mut(),
        )
        .expect("the actual bytes-only atom evaluates"),
        false,
    );
}

#[test]
#[trace("FR-487-AC-9")]
fn an_absent_reference_naming_no_absent_parameter_faults_instead_of_naming_another() {
    let (unit, _) = fixture("v.versionNumber @ a = v.versionNumber @ b", "");
    let clause = clause(&unit);
    let named = reference(&unit, clause);
    let other = with_identity(&named, "w");
    let reads = BTreeMap::new();
    let (context, _) = Context::bind(
        vec![
            HyperSlot::Absent {
                key: named,
                population: fsl_semantics::model::key::PopulationKey::decode("first".to_owned()),
            },
            HyperSlot::Absent {
                key: with_identity(&other, "x"),
                population: fsl_semantics::model::key::PopulationKey::decode("second".to_owned()),
            },
        ],
        &[],
        &reads,
        None,
    );
    assert!(context.absent(&Value::Reference(other)).is_err());
}

#[test]
#[trace("FR-487-AC-9")]
fn a_node_naming_no_component_faults_with_two_environments_and_reads_the_only_one() {
    let (unit, _) = fixture("v.versionNumber @ a = v.versionNumber @ b", "");
    let clause = clause(&unit);
    let reference = reference(&unit, clause);
    let zero = environment(&unit, &reference, 0);
    let one = environment(&unit, &reference, 1);
    let condition = clause
        .condition(atom(clause))
        .expect("the actual atom resolves");
    let node = condition.body().root();
    let reads = BTreeMap::new();

    let two = [&zero, &one];
    let (context, _) = Context::bind(Vec::new(), &two, &reads, None);
    assert!(
        matches!(context.objects(node), Err(Halt::Fault(_))),
        "a node that names no component must not read component 0 of two"
    );
    let root = crate::exec_fixture::Root::new();
    let mut execution = root.ctx();
    let reference_fault = context.reference(
        node,
        World::Source(unit.package.checker_record()),
        reference.object_type(),
        b"v",
        execution.exec_mut(),
    );
    assert!(matches!(reference_fault, Err(Halt::Fault(_))));

    let one_only = [&one];
    let (context, _) = Context::bind(Vec::new(), &one_only, &reads, None);
    match context.objects(node) {
        Ok(read) => assert!(std::ptr::eq(read, &one)),
        Err(_) => panic!("one environment is the only component to read"),
    }
}
