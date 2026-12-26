// SPDX-License-Identifier: AGPL-3.0-or-later
//! Retained state-clause diagnostics across public check and compile.

use super::*;

#[trace("FR-503-AC-8")]
#[test]
fn a_later_temporal_refusal_keeps_the_state_clause_first_on_check_and_compile() {
    let unit = format!(
        "{HEADER}profile t = \"filament.temporal.event-position.false-extension/v1\";\n\
         model M = \"acme/orders\";\n{}\n\
         invariant Bad using v on M::Widget at current {{ self.absent }}\n\
         temporal Late using t over (input: M::Widget) clock \"model-steps\" on origin {{ holds(1) }}\n",
        protocol_source("W", true)
    );
    let checked = protocol_check_stage(unit.as_bytes(), CheckingLimits::default())
        .expect_err("the public check reports both defects");
    let checked = refusal_or_fault(checked).expect("check refusal");
    let CompileRefusal::Check { refusals: checked } = *checked else {
        panic!("the checker owns the refusal");
    };
    assert_eq!(checked.len(), 2, "{checked:?}");
    assert!(
        matches!(
            &checked[0].location.origin,
            filament_semantic_value::location::ExpressionOwner::StateClause { clause, index: 0 }
                if clause == "Bad"
        ),
        "{checked:?}"
    );
    assert_eq!(checked[1].cause.cause(), Some("non-boolean-root"));
    let expected_code = checked[0].cause.code();
    let expected_cause = checked[0].cause.cause();
    let packages = fsl_model_intake::package_input([MODEL_DOCUMENT], open_bounds(), storage())
        .expect("fixture packages");
    let compiled = crate::compile_package(
        crate::CompileRequest::new(
            crate::spine::compile::CompileUnit {
                source: identity(),
                package_name: "fixture".to_owned(),
                path: "unit.native",
                bytes: unit.as_bytes(),
            },
            &packages,
            &DependencyInput::default(),
            StageLimits::default(),
            ReplayLimits::default(),
        ),
        &fsl_replay_spine::route::route_exec(open_bounds()),
    )
    .expect_err("compile reaches the later temporal check");
    let refusal = match compiled {
        crate::ReplayRefusal::Recompile { refusal, .. }
        | crate::ReplayRefusal::RecompileWithProtocolResults { refusal, .. } => refusal,
        other => panic!("both checker refusals survive compile: {other:?}"),
    };
    let CompileRefusal::Check { refusals } = *refusal else {
        panic!("both checker refusals survive compile: {refusal:?}");
    };
    assert_eq!(refusals.len(), 2, "{refusals:?}");
    assert_eq!(
        (refusals[0].cause.code(), refusals[0].cause.cause()),
        (expected_code, expected_cause)
    );
    assert_eq!(refusals[0].location, checked[0].location);
    assert_eq!(
        refusals[1].cause.cause(),
        Some("non-boolean-root"),
        "{refusals:?}"
    );
}
