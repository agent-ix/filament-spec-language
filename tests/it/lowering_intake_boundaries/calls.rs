// SPDX-License-Identifier: AGPL-3.0-or-later

use super::{identity, source};
use filament_exact::{Cancel, Value};
use fsl_replay::spine::{
    self, Call, CallArgument, CallOutcome, DependencyInput, RunRefusal, SpineLimits,
};
use fsl_semantics::model::object_environment::ObjectEnvironment;
use fsl_replay_base::test_support::prelude::fixture_integer_value;
use ix_trace_rs::trace;
use serde_json::json;

const PROGRAM: &str = "function difference using v(left: Int[0, 9], right: Int[0, 9]): Integer pure { left - right }\nfunction negateFlag using v(flag: Boolean): Boolean pure { not flag }";

fn call(
    function: &str,
    arguments: Vec<CallArgument>,
) -> Result<CallOutcome, Box<RunRefusal>> {
    let text = source(PROGRAM);
    spine::run(fsl_replay::RunRequest::new(
        fsl_replay::CompileUnit {
            source: identity(),
            package_name: "boundaries".to_owned(),
            path: "boundaries.native",
            bytes: text.as_bytes(),
        },
        &Default::default(),
        &DependencyInput::default(),
        SpineLimits::default(),
        &Call::new(
            function.to_owned(),
            arguments,
            fsl_replay_base::limits::default_value_limits(),
            Default::default(),
        ),
        &ObjectEnvironment::default(),
        &Cancel::new(),
    ))
    .map(|execution| execution.outcome)
}

fn integer(parameter: &str, value: i64) -> CallArgument {
    CallArgument {
        parameter: parameter.to_owned(),
        value: Value::Integer(fixture_integer_value(i128::from(value))),
    }
}

#[test]
#[trace("FR-100-AC-4", "FR-100-AC-7")]
fn the_named_call_binds_by_parameter_identity_instead_of_request_position() {
    for (arguments, expected) in [
        (vec![integer("right", 3), integer("left", 8)], "5"),
        (vec![integer("left", 3), integer("right", 8)], "-5"),
    ] {
        let CallOutcome::Completed(value) = call("difference", arguments).unwrap() else {
            panic!("call must complete");
        };
        assert_eq!(
            value
                .form(
                    fsl_replay_base::test_support::fixture_bounds(),
                    fsl_replay_base::test_support::fixture_storage(),
                )
                .unwrap(),
            json!({"integer":expected})
        );
    }
}

#[test]
#[trace("FR-100-AC-4", "FR-100-AC-7")]
fn missing_duplicate_and_foreign_argument_names_keep_the_offending_parameter() {
    let missing = call("difference", vec![integer("right", 3)]).unwrap_err();
    assert!(
        matches!(&*missing, RunRefusal::UnboundParameter { parameter } if parameter == "left"),
        "{missing:?}"
    );
    let duplicate = call(
        "difference",
        vec![integer("left", 3), integer("left", 4), integer("right", 1)],
    )
    .unwrap_err();
    assert!(
        matches!(&*duplicate, RunRefusal::DuplicateArgument { parameter } if parameter == "left"),
        "{duplicate:?}"
    );
    let foreign = call(
        "difference",
        vec![integer("left", 3), integer("right", 4), integer("other", 1)],
    )
    .unwrap_err();
    assert!(
        matches!(&*foreign, RunRefusal::UnknownParameter { parameter } if parameter == "other"),
        "{foreign:?}"
    );
}

#[test]
#[trace("FR-100-AC-5", "FR-100-AC-7")]
fn malformed_and_unknown_function_selections_are_typed_call_refusals() {
    for function in [
        "missing",
        "module.difference",
        "",
        "difference.",
        "7difference",
    ] {
        let refusal = call(function, vec![]).unwrap_err();
        assert!(
            matches!(&*refusal, RunRefusal::MissingDeclaration { function: found } if found == function),
            "{function}: {refusal:?}"
        );
        assert_eq!(refusal.stage(), Some("call"));
        assert_eq!(refusal.category().exit_code(), 20);
    }
}

#[test]
#[trace("FR-100-AC-6", "FR-100-AC-7")]
fn a_named_boolean_call_completes_under_bounded_execution() {
    let arguments = || {
        vec![CallArgument {
            parameter: "flag".to_owned(),
            value: Value::Boolean(false),
        }]
    };
    let CallOutcome::Completed(value) = call("negateFlag", arguments()).unwrap() else {
        panic!("the bounded call completes");
    };
    assert_eq!(
        value
            .form(
                fsl_replay_base::test_support::fixture_bounds(),
                fsl_replay_base::test_support::fixture_storage(),
            )
            .unwrap(),
        json!({"boolean":true})
    );
}
