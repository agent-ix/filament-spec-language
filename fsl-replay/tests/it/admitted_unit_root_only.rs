// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-1092 (FR-398-AC-1): a downstream generator compiles authentic FSL
//! source declaring a dimension and two units through `compile_admitted`,
//! looks both units up through the `fsl_replay` root, and builds a kernel
//! quantity type, a quantity value that type admits and an exact conversion
//! `Quantity<m>` to `Quantity<km>` from what the context returns. This file
//! names no `fsl_replay::spine` or `fsl_semantics` item, and builds no key:
//! it decodes no digest, hashes nothing and calls no `NodeKey` or `UnitId`
//! constructor.

use filament_exact::Outcome;
use filament_exact::{Quantity, Rational, Value, ValueType};
use filament_semantic_value::declaration::{TypeEnvironment, TypeEnvironmentLimits};
use filament_semantic_value::quantity::{convert_quantity, ConvertedValue, QuantityTarget};
use fsl_replay::{
    compile_admitted, AdmittedContext, AdmittedUnit, DependencyInput, ReplayLimits, SourceIdentity,
    StageLimits,
};
use fsl_replay_base::test_support::{
    fixture_bounds, fixture_identifier, fixture_rational, fixture_storage,
};
use ix_trace_rs::trace;

const SOURCE: &str = "language \"ix:native\" edition \"1-draft\";\n\
     profile v = \"filament.value.complete/v1\";\n\
     dimension Length;\n\
     unit m : Length = rational(1, 1);\n\
     unit km : Length = rational(1000, 1) * m;\n\
     function f using v(a: Quantity<m>, b: Quantity<km>): Boolean pure { true }\n";

fn context() -> AdmittedContext {
    let fixture = fsl_replay_base::test_support::FixtureContext::new();
    let exec = fixture.exec();
    compile_admitted(
        fsl_replay::CompileRequest::new(
            fsl_replay::CompileUnit {
                source: SourceIdentity::new("a", "u"),
                package_name: "fixture".to_owned(),
                path: "unit.native",
                bytes: SOURCE.as_bytes(),
            },
            &Default::default(),
            &DependencyInput::default(),
            StageLimits::default(),
            ReplayLimits::default(),
        ),
        &exec,
    )
    .expect("the unit compiles")
    .into_parts()
    .1
}

/// The admitted unit named `name`, found by the wire node id a consumer reads
/// from the emitted package or a Contract IR document.
fn unit<'a>(context: &'a AdmittedContext, name: &str) -> &'a AdmittedUnit {
    let name = fixture_identifier(name);
    let found = context
        .units()
        .find(|unit| unit.qualified_name().last() == Some(&name))
        .expect("the unit is admitted");
    context
        .unit_declaration(&found.node().clone())
        .expect("the lookup finds it")
}

fn rational(numerator: u64, denominator: u64) -> Rational {
    fixture_rational(numerator, denominator)
}

#[trace("TC-1092", "FR-398-AC-1")]
#[test]
fn a_consumer_builds_a_quantity_conversion_from_admitted_units() {
    let context = context();
    let (m, km) = (unit(&context, "m"), unit(&context, "km"));
    assert_ne!(m.id(), km.id());
    assert!(m
        .converts_to(km, fixture_bounds(), fixture_storage())
        .expect("unit comparison completes"));

    let types = TypeEnvironment::bounded(
        Vec::new(),
        [],
        TypeEnvironmentLimits::default(),
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("an empty environment")
    .with_units(
        context
            .unit_table()
            .checked_copy(fixture_bounds(), fixture_storage())
            .expect("the fixture unit table copies"),
    );
    let metres = Quantity::new(rational(5, 1), m.id());
    assert!(types
        .admits(
            &ValueType::Quantity(m.id()),
            &Value::Quantity(Quantity::new(rational(5, 1), m.id())),
            fixture_bounds(),
            fixture_storage()
        )
        .expect("admission runs"));
    assert!(!types
        .admits(
            &ValueType::Quantity(km.id()),
            &Value::Quantity(Quantity::new(rational(5, 1), m.id())),
            fixture_bounds(),
            fixture_storage()
        )
        .expect("admission runs"));

    // `Quantity<m>` to `Quantity<km>`: the operand resolves against the
    // context's table and the target is the admitted unit's `QuantityUnit`.
    let source = context
        .unit_table()
        .resolve(&metres)
        .expect("the table holds the quantity's unit");
    let outcome = convert_quantity(
        source,
        km.quantity_unit(),
        &QuantityTarget::Exact,
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("the units share a dimension");
    let Outcome::Completed(conversion) = outcome else {
        panic!("the conversion completes");
    };
    assert_eq!(
        conversion.value(),
        &ConvertedValue::Exact(rational(5, 1000))
    );
    assert_eq!(
        conversion
            .unit()
            .id(
                filament_canonical::Limits::new(1 << 20),
                fixture_bounds(),
                fixture_storage()
            )
            .expect("identification completes")
            .expect("an id"),
        km.id()
    );
}
