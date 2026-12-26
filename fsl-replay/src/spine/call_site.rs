// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg(test)]
pub(crate) use fsl_replay_spine::spine::call_site::*;

#[cfg(test)]
mod tests {
    use super::CallSiteInputs;
    use crate::test_support::{fixture_bounds, fixture_identifier};
    use filament_exact::ValueLimits;
    use fsl_foundation::SourceIdentity;
    use ix_trace_rs::trace;

    use super::{CallSite, CallSiteContext, CallSiteRefusal, FunctionSite};
    use crate::call_site;
    use crate::request::decoder::ReplayRequestWire;
    use crate::request::StateEnvironment;
    use crate::spine::DependencyInput;
    use crate::witness::CanonicalAssignment;
    use fsl_foundation::QualifiedName;
    use fsl_replay_base::result::ReplaySource;

    /// The TC-452 fixture unit `F`: one function `f` of one parameter `x`.
    const UNIT: &str = "language \"ix:native\" edition \"1-draft\";\n\
        profile v = \"filament.value.complete/v1\";\n\
        function f using v(x: Int[0, 9]): Integer pure { x + 5 }\n";

    /// A unit of one Boolean predicate `p` of one parameter `x`. `f` above
    /// returns `Integer`, which `replay` refuses `NotAPredicate` before it
    /// ever joins arguments, so it cannot exercise whether `call_site`'s
    /// node id is the one `replay` actually accepts; `p` can.
    const PREDICATE_UNIT: &str = "language \"ix:native\" edition \"1-draft\";\n\
        profile v = \"filament.value.complete/v1\";\n\
        function p using v(x: Int[0, 9]): Boolean pure { x < 5 }\n";

    fn name(segment: &str) -> QualifiedName {
        QualifiedName::new(vec![fixture_identifier(segment)]).unwrap()
    }

    /// `call_site` over `bytes`, a standalone unit with no domain package
    /// and no dependency, selecting the function `function`.
    fn function_site(
        bytes: &[u8],
        function: &str,
    ) -> Result<CallSite<FunctionSite>, Box<CallSiteRefusal>> {
        call_site(
            &fsl_cst::ParserContext::new(),
            SourceIdentity::new("a", "u"),
            crate::CallSiteUnit::new("fixture", "unit.native", bytes),
            CallSiteInputs {
                packages: &fsl_semantics::model::intake::ModelPackageInput::new(),
                dependencies: &DependencyInput::default(),
                clocks: &crate::RequestClocks::default(),
            },
            &name(function),
            &fsl_replay_spine::route::route_exec(fixture_bounds()),
        )
    }

    #[trace("NFR-141-AC-10")]
    #[test]
    fn caller_owned_context_reuses_default_tables_across_call_site_parses() {
        let bytes = UNIT.as_bytes();
        let explicit = function_site(bytes, "f").expect("explicit default parser succeeds");
        let context = CallSiteContext::new();
        let defaulted = context
            .call_site::<fsl_package::UseEmissionBudget, _>(
                SourceIdentity::new("a", "u"),
                crate::CallSiteUnit::new("fixture", "unit.native", bytes),
                CallSiteInputs {
                    packages: &fsl_semantics::model::intake::ModelPackageInput::new(),
                    dependencies: &DependencyInput::default(),
                    clocks: &crate::RequestClocks::default(),
                },
                &name("f"),
                &fsl_replay_spine::route::route_exec(fixture_bounds()),
            )
            .expect("call-site context succeeds");
        let repeated = context
            .call_site::<fsl_package::UseEmissionBudget, _>(
                SourceIdentity::new("a", "u"),
                crate::CallSiteUnit::new("fixture", "unit.native", bytes),
                CallSiteInputs {
                    packages: &fsl_semantics::model::intake::ModelPackageInput::new(),
                    dependencies: &DependencyInput::default(),
                    clocks: &crate::RequestClocks::default(),
                },
                &name("f"),
                &fsl_replay_spine::route::route_exec(fixture_bounds()),
            )
            .expect("reused call-site context succeeds");

        assert_eq!(defaulted.package, explicit.package);
        assert_eq!(defaulted.site, explicit.site);
        assert_eq!(repeated.package, defaulted.package);
        assert_eq!(repeated.site, defaulted.site);
    }

    fn value_limits(seed: u64) -> ValueLimits {
        ValueLimits {
            integer_bits: seed,
            decimal_digits: seed,
            scale_expansion: seed,
            text_input_bytes: seed,
            text_scalars: seed,
            normalized_scalars: seed,
            unit_edges: seed,
            value_occurrences: seed,
        }
    }

    /// A `ReplayRequestWire` replaying `function` over `bytes`, keyed by
    /// `assignments` -- built entirely from `call_site`'s own
    /// parameter pairs plus fixed constants, never by
    /// re-running the node lookup `call_site` itself runs.
    fn wire(
        bytes: &[u8],
        function: QualifiedName,
        declaration: filament_semantic_value::provenance::OccurrenceKey,
        assignments: Vec<CanonicalAssignment>,
    ) -> ReplayRequestWire {
        let invocation = crate::test_invocation_ref();
        let observation = filament_semantic_value::value_path::ObservationIdentity {
            authority: "test".to_owned(),
            identity: "call-site-observation".to_owned(),
        };
        let documents = crate::test_support::function_source_documents(&invocation, &observation);
        let package = crate::compile_package(
            crate::CompileRequest::new(
                crate::CompileUnit {
                    source: SourceIdentity::new("a", "u"),
                    package_name: "fixture".to_owned(),
                    path: "u",
                    bytes,
                },
                &fsl_semantics::model::intake::ModelPackageInput::new(),
                &DependencyInput::default(),
                crate::StageLimits::default(),
                crate::ReplayLimits::default(),
            ),
            &fsl_replay_spine::route::route_exec(fixture_bounds()),
        )
        .expect("actual source package");
        ReplayRequestWire {
            certificate: None,
            package: crate::ReplayPackage::read(
                package.package().bytes(),
                crate::ReplayLimits::default().input_bytes,
            )
            .unwrap(),
            profile_selections: vec![],
            dependencies: Vec::new(),
            replay_target: crate::RequestTargetWire::function(function, declaration),
            source: std::sync::Arc::new(ReplaySource::Input(assignments)),
            invocation: Some(invocation.clone()),
            observation: Some(observation),
            source_invocation: Some(invocation),
            obligation_identity: crate::ObligationIdentity::new(crate::fixture_node(0), None, 0),
            backend: "kani-backend-1".to_owned(),
            state_environment: StateEnvironment::new(vec![]),
            value_limits: value_limits(u64::MAX),
            stage_limits: std::collections::BTreeMap::new(),
            supplied_limits: None,
            object_environment: None,
            declared_domains: Vec::new(),
            byte_provision: vec![("a".to_owned(), "u".to_owned(), bytes.to_vec())],
            documents,
        }
    }

    /// `call_site` names `p`'s one parameter `x`
    /// paired with its declared name, and the node id of that pair is the
    /// one the real replay executor accepts -- proved by driving `replay`
    /// with a request keyed by that exact pair, not by re-running the same
    /// lookup `call_site` uses and comparing.
    #[trace("TC-516", "FR-121-AC-1")]
    #[test]
    fn call_site_names_the_parameter_pair_the_real_replay_executor_accepts() {
        let bytes = PREDICATE_UNIT.as_bytes();
        let site = function_site(bytes, "p").expect("the fixture unit compiles and names p");
        let [(identifier, node_id)] = &site.site.parameters[..] else {
            panic!("p declares one parameter: {site:?}");
        };
        assert_eq!(identifier.as_str(), "x");

        let request = wire(
            bytes,
            name("p"),
            site.site.declaration.clone(),
            vec![CanonicalAssignment {
                parameter: node_id.clone(),
                value: crate::witness::WitnessValue::Integer(3),
            }],
        );
        let result = crate::replay_packages::replay_with_fixture_packages(
            request,
            crate::ReplayLimits::default(),
        );
        assert!(
            result.is_ok(),
            "call_site's node id for x must be the one replay accepts: {result:?}"
        );
    }

    /// A well-formed name that resolves to nothing in the compiled package
    /// refuses `UnknownFunction`, not a panic or a silent empty result,
    /// naming the exact selection and the compiled package (TC-166 step 3,
    /// at `call_site`): an undeclared name, a name equal to `f` but for
    /// case, and a qualified name whose last segment is `f`. None of them
    /// falls back to a display-name match against `f`, which resolves.
    #[trace("TC-516", "TC-166", "FR-121-AC-2", "FR-071-AC-3")]
    #[test]
    fn call_site_refuses_an_unknown_function_name() {
        function_site(UNIT.as_bytes(), "f").expect("f names a real function of the compiled unit");
        let qualified =
            QualifiedName::new(vec![fixture_identifier("module"), fixture_identifier("f")])
                .unwrap();
        for selection in [name("nope"), name("F"), qualified] {
            let refusal = call_site(
                &fsl_cst::ParserContext::new(),
                SourceIdentity::new("a", "u"),
                crate::CallSiteUnit::new("fixture", "unit.native", UNIT.as_bytes()),
                CallSiteInputs {
                    packages: &fsl_semantics::model::intake::ModelPackageInput::new(),
                    dependencies: &DependencyInput::default(),
                    clocks: &crate::RequestClocks::default(),
                },
                &selection,
                &fsl_replay_spine::route::route_exec(fixture_bounds()),
            )
            .expect_err("the selection names no function of the compiled package");
            assert_eq!(
                refusal.to_string(),
                format!(
                    "missing_declaration/missing-name: package fixture declares no function {}",
                    selection.render_dotted()
                )
            );
            let CallSiteRefusal::UnknownFunction {
                selection: named,
                package,
            } = *refusal
            else {
                panic!(
                    "expected UnknownFunction for {}, got {refusal:?}",
                    selection.render_dotted()
                );
            };
            assert_eq!(named, selection);
            assert_eq!(package.as_str(), "fixture");
        }
    }

    /// TC-166 step 2, at `call_site`: a unit declaring `f(x)` and `F(y)`,
    /// whose names differ only by case. Each selection locates its own
    /// function: `f`'s parameter is `x`, `F`'s is `y`, at distinct node ids.
    #[trace("TC-166")]
    #[test]
    fn tc_166_call_site_locates_each_case_variant_function() {
        let unit = "language \"ix:native\" edition \"1-draft\";\n\
            profile v = \"filament.value.complete/v1\";\n\
            function f using v(x: Int[0, 9]): Integer pure { x + 5 }\n\
            function F using v(y: Int[0, 9]): Integer pure { y + 6 }\n";
        let lower = function_site(unit.as_bytes(), "f").expect("f is declared");
        let upper = function_site(unit.as_bytes(), "F").expect("F is declared");
        let [(lower_name, lower_id)] = &lower.site.parameters[..] else {
            panic!("f declares one parameter: {lower:?}");
        };
        let [(upper_name, upper_id)] = &upper.site.parameters[..] else {
            panic!("F declares one parameter: {upper:?}");
        };
        assert_eq!(lower_name.as_str(), "x");
        assert_eq!(upper_name.as_str(), "y");
        assert_ne!(lower_id, upper_id);
    }

    /// FR-121-AC-12: a `CallSite` carries the compiled package's
    /// `filament.checked-package/v2` bytes, exactly the S4 emitter's.
    #[trace("TC-516", "FR-121-AC-12")]
    #[test]
    fn call_site_returns_the_checked_package_bytes() {
        let site = function_site(UNIT.as_bytes(), "f").expect("f is a declared function");
        let wire: serde_json::Value =
            serde_json::from_slice(&site.package).expect("the package bytes are JSON");
        assert_eq!(wire["contract_version"], "filament.checked-package/v2");
    }
}

#[cfg(test)]
mod terminal_record_tests;
