// SPDX-License-Identifier: AGPL-3.0-or-later
#[cfg(test)]
use crate::spine::EmittedUnit;
#[cfg(test)]
use filament_checked::node::NodeKind;
#[cfg(test)]
use filament_eval::{Admission, BodyFactory, CallFailure, Evaluation, SessionLimits, Signature};
#[cfg(test)]
use filament_exact::{NodeKey, Presence, Value};
#[cfg(test)]
use filament_semantic_value::{declaration::CompositeShape, object_closure::ObjectClosure};
#[cfg(test)]
use fsl_package::CheckedPackage;
pub(crate) use fsl_replay_engine::application::*;
#[cfg(test)]
use fsl_semantics::library::LibraryName;
#[cfg(test)]
use fsl_semantics::model::object_environment::ObjectEnvironment;
#[cfg(test)]
use std::{collections::BTreeSet, sync::Arc};

#[cfg(test)]
mod tests {
    use super::*;
    use crate::acquire_checked_closure;
    use crate::bounds::ReplayLimits;
    use crate::limits::spine_limits::StageLimits;
    use crate::spine::{DependencyInput, SuppliedLibrary};
    use filament_eval::{Body, BodyFailure, ChildRequest, FamilyOutcome, Resume, Transition};
    use filament_exact::{
        Bounds, Cancel, CancelCause, Integer, LimitKind, Needed, Outcome, Stop, ValueType,
    };
    use filament_semantic_value::call::InputRefusal;
    use filament_semantic_value::location::ExpressionLocation as Location;
    use fsl_eval::context::EvalContext;
    use fsl_foundation::SourceIdentity;
    use fsl_replay_base::test_support::{fixture_bounds, fixture_storage, prelude::*};
    use ix_trace_rs::trace;
    use std::sync::atomic::{AtomicUsize, Ordering};

    const HEADER: &str = "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\n";
    const FUNCTIONS: &str = "function f using v(x: Int[0, 9]): Integer pure { x }\nfunction g using v(x: Int[0, 9]): Integer pure { f(x) }\n";

    fn identity(name: &str) -> SourceIdentity {
        SourceIdentity::new("a", name)
    }
    fn acquire(text: &str, dependencies: &DependencyInput) -> CheckedClosureCompilation {
        acquire_checked_closure(
            crate::CompileUnit {
                source: identity("unit"),
                package_name: "fixture".to_owned(),
                path: "unit.native",
                bytes: text.as_bytes(),
            },
            &Default::default(),
            dependencies,
            StageLimits::default(),
            ReplayLimits::default(),
            &FixtureContext::new().exec(),
        )
        .expect("checked acquisition")
    }
    fn wire(package: &CheckedPackage, name: &str) -> NodeKey {
        package
            .checker_record()
            .function_identity(name)
            .expect("function")
            .clone()
    }
    /// Generous value limits over `cancel`.
    fn bounds(cancel: &Cancel) -> Bounds {
        fsl_replay_spine::route::route_bounds(fsl_replay_spine::route::test_limits(), cancel)
    }
    /// A route-root context over `bounds`.
    fn route(bounds: &Bounds) -> EvalContext<'_> {
        fsl_replay_spine::route::route_ctx(bounds, filament_eval::StorageLimits::default())
    }
    fn int(value: u64) -> Value {
        Value::Integer(Integer::from(value))
    }
    fn completed(evaluation: &Evaluation) -> Option<u64> {
        match &evaluation.outcome {
            FamilyOutcome::Evaluated(Outcome::Completed(Value::Integer(value))) => value.to_u64(),
            _ => None,
        }
    }

    #[derive(Clone)]
    struct Host {
        begun: Arc<AtomicUsize>,
        child: Option<NodeKey>,
    }
    impl BodyFactory for Host {
        fn begin(&self) -> Box<dyn Body> {
            self.begun.fetch_add(1, Ordering::SeqCst);
            Box::new(HostBody {
                child: self.child.clone(),
            })
        }
    }
    struct HostBody {
        child: Option<NodeKey>,
    }
    impl Body for HostBody {
        fn resume(
            &mut self,
            input: Resume,
            _context: &mut filament_eval::LiveContext,
            _exec: &mut filament_eval::Exec<'_>,
        ) -> Result<Transition, BodyFailure> {
            Ok(match input {
                Resume::Start(arguments) => match self.child.clone() {
                    Some(callee) => Transition::Call(ChildRequest {
                        callee,
                        arguments,
                        site: Location::at(
                            filament_semantic_value::location::ExpressionOwner::Expression,
                            &[],
                        ),
                    }),
                    None => Transition::Done(Evaluation {
                        outcome: FamilyOutcome::Evaluated(Outcome::Completed(int(7))),
                        location: None,
                        losses: vec![],
                        stop: None,
                        peak_live_occurrences: 0,
                    }),
                },
                Resume::Child(result) => Transition::Done(*result),
                Resume::Again => Transition::Continue,
            })
        }
    }

    /// One compile yields equal public outputs and a retained owned closure.
    #[trace("TC-1263", "FR-485-AC-1", "FR-485-AC-8")]
    #[test]
    fn acquisition_retains_one_checked_closure() {
        let text =
            format!("{HEADER}import \"test/lib\" as l;\nenum Color {{ RED, BLUE }}\n{FUNCTIONS}");
        let input = DependencyInput::new([SuppliedLibrary {
            identity: "test/lib".to_owned(),
            source: identity("lib"),
            path: "lib.native".to_owned(),
            bytes: format!(
                "{HEADER}function imported using v(x: Int[0, 9]): Boolean pure {{ x < 5 }}\n"
            )
            .into_bytes(),
        }])
        .expect("dependency input");
        let expected = crate::compile_admitted(
            crate::CompileRequest::new(
                crate::CompileUnit {
                    source: identity("unit"),
                    package_name: "fixture".to_owned(),
                    path: "unit.native",
                    bytes: text.as_bytes(),
                },
                &Default::default(),
                &input,
                StageLimits::default(),
                ReplayLimits::default(),
            ),
            &FixtureContext::new().exec(),
        )
        .expect("admitted");
        let spine_runs = fsl_replay_certificate_check::execute::recompile::spine_run_count();
        let acquired = acquire(&text, &input);
        assert_eq!(
            fsl_replay_certificate_check::execute::recompile::spine_run_count(),
            spine_runs + 1
        );
        assert_eq!(
            acquired.package().package().bytes(),
            expected.package().bytes()
        );
        assert_eq!(
            acquired.context().package_name(),
            expected.context().package_name()
        );
        assert_eq!(
            format!("{:?}", acquired.context()),
            format!("{:?}", expected.context())
        );
        let own = wire(acquired.handle().fixture_package(), "f");
        let (bytes, context, handle) = acquired.into_parts();
        drop((bytes, context, text, input));
        let selection = handle
            .lookup_callable(
                handle.package_name(),
                &own,
                fixture_bounds(),
                fixture_storage(),
            )
            .expect("retained callable");
        assert_eq!(selection.key(), &own);
        assert_eq!(selection.signature().parameters().len(), 1);
        let mut registry = handle.registry();
        let environment = ApplicationEnvironment::new(ObjectClosure::default());
        let bounds = bounds(&Cancel::new());
        let mut ctx = route(&bounds);
        let result = registry
            .begin_call_default(&selection, vec![int(3)], &environment, ctx.exec_mut())
            .expect("begin")
            .run()
            .expect("run");
        assert_eq!(completed(&result), Some(3));
        use fsl_eval::value::CheckedPackageEvaluation;
        use fsl_foundation::QualifiedName;
        let reference_bounds = self::bounds(&Cancel::new());
        let mut reference_ctx = route(&reference_bounds);
        let name = QualifiedName::unqualified("f", reference_ctx.bounds(), reference_ctx.builder())
            .expect("function name");
        let reference = handle
            .fixture_package()
            .call(
                &name,
                vec![int(3)],
                &ObjectEnvironment::default(),
                &mut reference_ctx,
            )
            .expect("reference call");
        assert_eq!(format!("{result:?}"), format!("{reference:?}"));
    }

    /// NFR-130-AC-1: the public application evaluator forwards an explicit
    /// bound into its synchronous FSL machine, not only the leaf scheduler.
    #[trace("NFR-130-AC-1")]
    #[test]
    fn explicit_registry_live_occurrence_limit_stops_machine_recursion() {
        let source = format!(
            "{HEADER}function d using v(n: Int[0, 1000000]): Integer pure decreases(n) {{ if n > 0 then d(n - 1) else 0 }}\n"
        );
        let acquired = acquire(&source, &DependencyInput::default());
        let handle = acquired.handle();
        let selection = handle
            .lookup_callable(
                handle.package_name(),
                &wire(handle.fixture_package(), "d"),
                fixture_bounds(),
                fixture_storage(),
            )
            .expect("recursive function");
        let limits = SessionLimits {
            live_occurrences: 8,
            held: 0,
            held_frames: 0,
        };
        let mut registry = handle.registry();
        let environment = ApplicationEnvironment::new(ObjectClosure::default());
        let bounds = bounds(&Cancel::new());
        let mut ctx = route(&bounds);
        let evaluation = registry
            .begin_call(
                &selection,
                vec![int(1_000)],
                limits,
                &environment,
                ctx.exec_mut(),
            )
            .expect("begin checked recursion")
            .run()
            .expect("bounded evaluation");
        let FamilyOutcome::Evaluated(Outcome::Stopped(Stop::ValueLimit {
            limit: LimitKind::LiveOccurrences,
            bound,
            needed: Needed::Exact(needed),
        })) = evaluation.outcome
        else {
            panic!("explicit live-occurrence limit should stop recursion");
        };
        assert_eq!(bound, limits.live_occurrences);
        assert!(needed > limits.live_occurrences);
        assert_eq!(evaluation.peak_live_occurrences, limits.live_occurrences);
        assert!(evaluation.stop.is_some(), "the stop carries its record");
    }

    /// FR-013, NFR-130-AC-5: a host frame and its interpreted recursive child
    /// consume one live-occurrence budget and report the combined peak.
    #[trace("NFR-130-AC-5", "FR-485-AC-19")]
    #[test]
    fn host_and_fsl_recursion_share_live_occurrence_limit() {
        let source = format!(
            "{HEADER}function f using v(n: Int[0, 1000000]): Integer pure decreases(n) {{ if n > 0 then f(n - 1) else 0 }}\nfunction g using v(n: Int[0, 1000000]): Integer pure {{ f(n) }}\n"
        );
        let acquired = acquire(&source, &DependencyInput::default());
        let handle = acquired.handle();
        let f = handle
            .lookup_callable(
                handle.package_name(),
                &wire(handle.fixture_package(), "f"),
                fixture_bounds(),
                fixture_storage(),
            )
            .expect("recursive FSL function");
        let g = handle
            .lookup_callable(
                handle.package_name(),
                &wire(handle.fixture_package(), "g"),
                fixture_bounds(),
                fixture_storage(),
            )
            .expect("host root function");
        let begun = Arc::new(AtomicUsize::new(0));
        let mut registry = handle.registry();
        assert_eq!(
            registry.register(
                &g,
                g.signature(),
                Host {
                    begun: Arc::clone(&begun),
                    child: Some(f.key().clone()),
                },
            ),
            Ok(Admission::Accepted)
        );
        let limits = SessionLimits {
            live_occurrences: 10,
            held: 0,
            held_frames: 0,
        };
        let environment = ApplicationEnvironment::new(ObjectClosure::default());
        let bounds = bounds(&Cancel::new());
        let mut ctx = route(&bounds);
        let evaluation = registry
            .begin_call(&g, vec![int(100)], limits, &environment, ctx.exec_mut())
            .expect("begin bounded host call")
            .run()
            .expect("host and FSL evaluation return a stopped outcome");
        let FamilyOutcome::Evaluated(Outcome::Stopped(Stop::ValueLimit {
            limit: LimitKind::LiveOccurrences,
            bound,
            needed,
        })) = evaluation.outcome
        else {
            panic!("host and FSL frames must share the live-occurrence bound");
        };
        assert_eq!(bound, limits.live_occurrences);
        // The live count at the limit plus the denied frame's two occurrences.
        assert_eq!(needed, Needed::Exact(limits.live_occurrences + 2));
        assert_eq!(evaluation.peak_live_occurrences, limits.live_occurrences);
        assert_eq!(begun.load(Ordering::SeqCst), 1);
    }

    /// Owner selection precedes node lookup, including an imported callable.
    #[trace("TC-1263", "FR-485-AC-2")]
    #[test]
    fn owner_scoped_lookup_refuses_foreign_unknown_and_wrong_kind() {
        let library = SuppliedLibrary {
            identity: "test/lib".to_owned(),
            source: identity("lib"),
            path: "lib.native".to_owned(),
            bytes: format!(
                "{HEADER}function imported using v(x: Int[0, 9]): Boolean pure {{ x < 5 }}\n"
            )
            .into_bytes(),
        };
        let lib_acquired = acquire_checked_closure(
            crate::CompileUnit {
                source: library.source.clone(),
                package_name: "test/lib".to_owned(),
                path: &library.path,
                bytes: &library.bytes,
            },
            &Default::default(),
            &DependencyInput::default(),
            StageLimits::default(),
            ReplayLimits::default(),
            &FixtureContext::new().exec(),
        )
        .expect("library");
        let lib_wire = wire(lib_acquired.handle().fixture_package(), "imported");
        let dependencies = DependencyInput::new([library]).expect("dependency input");
        let acquired = acquire(
            &format!("{HEADER}import \"test/lib\" as l;\n{FUNCTIONS}"),
            &dependencies,
        );
        let handle = acquired.handle();
        assert_eq!(
            handle
                .lookup_callable(
                    handle.package_name(),
                    &lib_wire,
                    fixture_bounds(),
                    fixture_storage()
                )
                .err(),
            Some(CallableLookupRefusal::Foreign(
                lib_acquired.handle().package_name().clone()
            ))
        );
        let dependency = handle
            .lookup_callable(
                lib_acquired.handle().package_name(),
                &lib_wire,
                fixture_bounds(),
                fixture_storage(),
            )
            .expect("dependency callable");
        assert_eq!(
            dependency.owner_package_name(),
            lib_acquired.handle().package_name()
        );
        assert_eq!(
            handle
                .lookup_callable(
                    handle.package_name(),
                    &crate::fixture_node(9),
                    fixture_bounds(),
                    fixture_storage()
                )
                .err(),
            Some(CallableLookupRefusal::Unknown)
        );
        assert_eq!(
            handle
                .lookup_callable(
                    lib_acquired.handle().package_name(),
                    &wire(handle.fixture_package(), "f"),
                    fixture_bounds(),
                    fixture_storage()
                )
                .err(),
            Some(CallableLookupRefusal::Foreign(
                handle.package_name().clone()
            ))
        );
        assert_eq!(
            handle
                .lookup_callable(
                    &LibraryName::new("absent").unwrap(),
                    &lib_wire,
                    fixture_bounds(),
                    fixture_storage()
                )
                .err(),
            Some(CallableLookupRefusal::Unknown)
        );
        let mut registry = handle.registry();
        let environment = ApplicationEnvironment::new(ObjectClosure::default());
        let bounds = bounds(&Cancel::new());
        let mut ctx = route(&bounds);
        let result = registry
            .begin_call_default(&dependency, vec![int(4)], &environment, ctx.exec_mut())
            .expect("begin imported")
            .run()
            .expect("run imported");
        assert!(matches!(
            result.outcome,
            FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(true)))
        ));
    }

    /// The facade identity check precedes the leaf's admission and seal checks.
    #[trace("TC-1263", "FR-485-AC-4", "FR-485-AC-5", "FR-485-AC-6")]
    #[test]
    fn bindings_sessions_and_acquisition_identity_follow_leaf_order() {
        let text = format!("{HEADER}{FUNCTIONS}");
        let first = acquire(&text, &DependencyInput::default());
        let second = acquire(&text, &DependencyInput::default());
        let own = wire(first.handle().fixture_package(), "f");
        let selection = first
            .handle()
            .lookup_callable(
                first.handle().package_name(),
                &own,
                fixture_bounds(),
                fixture_storage(),
            )
            .expect("selection");
        let foreign = second
            .handle()
            .lookup_callable(
                second.handle().package_name(),
                &own,
                fixture_bounds(),
                fixture_storage(),
            )
            .expect("same key second acquisition");
        assert_eq!(selection.key(), foreign.key());
        let mut registry = first.handle().registry();
        let begun = Arc::new(AtomicUsize::new(0));
        let host = Host {
            begun: Arc::clone(&begun),
            child: None,
        };
        assert_eq!(
            registry.register(&foreign, foreign.signature(), host.clone()),
            Err(SelectionRefusal::WrongAcquisition)
        );
        let wrong = Signature::new(vec![ValueType::Boolean], ValueType::Integer);
        assert_eq!(
            registry.register(&selection, &wrong, host.clone()),
            Ok(Admission::SignatureMismatch)
        );
        assert_eq!(
            registry.register(&selection, selection.signature(), host.clone()),
            Ok(Admission::Accepted)
        );
        assert_eq!(
            registry.register(&selection, selection.signature(), host.clone()),
            Ok(Admission::DuplicateBinding)
        );
        let environment = ApplicationEnvironment::new(ObjectClosure::default());
        let bounds = bounds(&Cancel::new());
        let mut ctx = route(&bounds);
        assert!(matches!(
            registry.begin_call_default(&selection, vec![], &environment, ctx.exec_mut()),
            Err(ApplicationBeginRefusal::Call(CallFailure::Input(
                InputRefusal::Arity { .. }
            )))
        ));
        assert!(matches!(
            registry.begin_call_default(
                &selection,
                vec![Value::Boolean(true)],
                &environment,
                ctx.exec_mut()
            ),
            Err(ApplicationBeginRefusal::Call(CallFailure::Input(
                InputRefusal::WrongValueKind { parameter: 0 }
            )))
        ));
        assert!(!registry.is_sealed());
        assert!(matches!(
            registry.begin_call_default(&foreign, vec![int(3)], &environment, ctx.exec_mut()),
            Err(ApplicationBeginRefusal::WrongAcquisition)
        ));
        let session = registry
            .begin_call_default(&selection, vec![int(3)], &environment, ctx.exec_mut())
            .expect("begin");
        assert!(registry.is_sealed());
        assert_eq!(begun.load(Ordering::SeqCst), 0);
        drop(session);
        assert_eq!(begun.load(Ordering::SeqCst), 0);
        assert_eq!(
            registry.register(&foreign, foreign.signature(), host.clone()),
            Err(SelectionRefusal::WrongAcquisition)
        );
        assert!(matches!(
            registry.begin_call_default(&foreign, vec![int(3)], &environment, ctx.exec_mut()),
            Err(ApplicationBeginRefusal::WrongAcquisition)
        ));
        assert!(registry.is_sealed());
        assert_eq!(
            registry.register(&selection, selection.signature(), host),
            Ok(Admission::RegistrySealed)
        );
        let result = registry
            .begin_call_default(&selection, vec![int(4)], &environment, ctx.exec_mut())
            .expect("second begin")
            .run()
            .expect("host run");
        assert_eq!(completed(&result), Some(7));
        assert_eq!(begun.load(Ordering::SeqCst), 1);
        let later = registry
            .begin_call_default(&selection, vec![int(5)], &environment, ctx.exec_mut())
            .expect("later begin")
            .run()
            .expect("later host run");
        assert_eq!(completed(&later), Some(7));
        assert_eq!(begun.load(Ordering::SeqCst), 2);
    }

    /// Refusals and cancellation never create a handle or charge at Begin.
    #[trace("TC-1263", "FR-485-AC-6", "FR-485-AC-7")]
    #[test]
    fn compile_refusals_and_cancelled_begin_preserve_leaf_results() {
        let malformed = "not an FSL unit";
        let input = DependencyInput::default();
        let expected = crate::compile_admitted(
            crate::CompileRequest::new(
                crate::CompileUnit {
                    source: identity("unit"),
                    package_name: "fixture".to_owned(),
                    path: "unit.native",
                    bytes: malformed.as_bytes(),
                },
                &Default::default(),
                &input,
                StageLimits::default(),
                ReplayLimits::default(),
            ),
            &FixtureContext::new().exec(),
        )
        .unwrap_err();
        let actual = acquire_checked_closure(
            crate::CompileUnit {
                source: identity("unit"),
                package_name: "fixture".to_owned(),
                path: "unit.native",
                bytes: malformed.as_bytes(),
            },
            &Default::default(),
            &input,
            StageLimits::default(),
            ReplayLimits::default(),
            &FixtureContext::new().exec(),
        )
        .err()
        .expect("refusal");
        assert_eq!(
            std::mem::discriminant(&actual),
            std::mem::discriminant(&expected)
        );
        let acquired = acquire(&format!("{HEADER}{FUNCTIONS}"), &input);
        let selected = acquired
            .handle()
            .lookup_callable(
                acquired.handle().package_name(),
                &wire(acquired.handle().fixture_package(), "f"),
                fixture_bounds(),
                fixture_storage(),
            )
            .expect("selection");
        let mut registry = acquired.handle().registry();
        let environment = ApplicationEnvironment::new(ObjectClosure::default());
        let cancel = Cancel::new();
        cancel.cancel(CancelCause::Requested);
        let bounds = bounds(&cancel);
        let mut ctx = route(&bounds);
        assert!(matches!(
            registry.begin_call_default(&selected, vec![int(3)], &environment, ctx.exec_mut()),
            Err(ApplicationBeginRefusal::Call(CallFailure::Cancelled(
                CancelCause::Requested
            )))
        ));
        assert!(!registry.is_sealed());
    }

    /// A private malformed selection reaches the leaf's own callable admission.
    #[trace("TC-1263", "FR-485-AC-2", "FR-485-AC-4")]
    #[test]
    fn public_lookup_and_private_malformed_selection_have_distinct_refusals() {
        let source = format!("{HEADER}enum Color {{ RED, BLUE }}\n{FUNCTIONS}");
        let acquired = acquire(&source, &DependencyInput::default());
        let handle = acquired.handle();
        let own = handle
            .lookup_callable(
                handle.package_name(),
                &wire(handle.fixture_package(), "f"),
                fixture_bounds(),
                fixture_storage(),
            )
            .expect("own selection");
        let enum_key = acquired
            .context()
            .enums()
            .next()
            .expect("enum declaration")
            .key();
        assert_eq!(
            handle
                .lookup_callable(
                    handle.package_name(),
                    &enum_key.clone(),
                    fixture_bounds(),
                    fixture_storage()
                )
                .err(),
            Some(CallableLookupRefusal::WrongKind)
        );
        let name = crate::QualifiedName::new(vec![crate::test_support::fixture_identifier("f")])
            .expect("function name");
        let parser_context = fsl_cst::ParserContext::new();
        let site = crate::call_site(
            &parser_context,
            identity("unit"),
            crate::CallSiteUnit::new("fixture", "unit.native", source.as_bytes()),
            crate::CallSiteInputs {
                packages: &fsl_semantics::model::intake::ModelPackageInput::new(),
                dependencies: &DependencyInput::default(),
                clocks: &crate::RequestClocks::default(),
            },
            &name,
            &FixtureContext::new().exec(),
        )
        .expect("function site");
        let parameter = &site.site.parameters[0].1;
        assert_eq!(
            handle
                .lookup_callable(
                    handle.package_name(),
                    parameter,
                    fixture_bounds(),
                    fixture_storage()
                )
                .err(),
            Some(CallableLookupRefusal::WrongKind)
        );
        let unrelated = acquire(
            &format!("{HEADER}function other using v(x: Int[0, 9]): Integer pure {{ x }}\n"),
            &DependencyInput::default(),
        );
        let missing_key = unrelated
            .handle()
            .fixture_package()
            .checker_record()
            .function_identity("other")
            .expect("other");
        let missing = missing_key.clone();
        assert_eq!(
            handle
                .lookup_callable(
                    handle.package_name(),
                    &missing,
                    fixture_bounds(),
                    fixture_storage()
                )
                .err(),
            Some(CallableLookupRefusal::Unknown)
        );
        let mut malformed = own;
        malformed.replace_fixture_key(missing_key);
        let mut registry = handle.registry();
        let begun = Arc::new(AtomicUsize::new(0));
        assert_eq!(
            registry.register(
                &malformed,
                malformed.signature(),
                Host {
                    begun: Arc::clone(&begun),
                    child: None
                }
            ),
            Ok(Admission::CallableNotAdmitted)
        );
        assert_eq!(begun.load(Ordering::SeqCst), 0);
    }

    /// A registered body requests another callable through the one leaf session.
    #[trace("TC-1263", "FR-485-AC-5")]
    #[test]
    fn generated_body_child_request_uses_the_leaf_session() {
        let acquired = acquire(&format!("{HEADER}{FUNCTIONS}"), &DependencyInput::default());
        let handle = acquired.handle();
        let f = handle
            .lookup_callable(
                handle.package_name(),
                &wire(handle.fixture_package(), "f"),
                fixture_bounds(),
                fixture_storage(),
            )
            .expect("f");
        let g = handle
            .lookup_callable(
                handle.package_name(),
                &wire(handle.fixture_package(), "g"),
                fixture_bounds(),
                fixture_storage(),
            )
            .expect("g");
        let begun = Arc::new(AtomicUsize::new(0));
        let mut registry = handle.registry();
        assert_eq!(
            registry.register(
                &g,
                g.signature(),
                Host {
                    begun: Arc::clone(&begun),
                    child: Some(f.key().clone())
                }
            ),
            Ok(Admission::Accepted)
        );
        let environment = ApplicationEnvironment::new(ObjectClosure::default());
        let bounds = bounds(&Cancel::new());
        let mut ctx = route(&bounds);
        let result = registry
            .begin_call_default(&g, vec![int(3)], &environment, ctx.exec_mut())
            .expect("begin")
            .run()
            .expect("child application");
        assert_eq!(completed(&result), Some(3));
        assert_eq!(begun.load(Ordering::SeqCst), 1);
    }

    /// Cancellation after Begin is a located incomplete outcome at the denied charge.
    #[trace("TC-1263", "FR-485-AC-6")]
    #[test]
    fn cancellation_after_begin_and_work_denial_preserve_leaf_accounting() {
        let dependencies = DependencyInput::new([SuppliedLibrary {
            identity: "test/lib".to_owned(),
            source: identity("lib"),
            path: "lib.native".to_owned(),
            bytes: format!(
                "{HEADER}function imported using v(x: Int[0, 9]): Boolean pure {{ x < 5 }}\n"
            )
            .into_bytes(),
        }])
        .expect("dependency input");
        let acquired = acquire(
            &format!("{HEADER}import \"test/lib\" as l;\n{FUNCTIONS}"),
            &dependencies,
        );
        let handle = acquired.handle();
        let selection = handle
            .lookup_callable(
                handle.package_name(),
                &wire(handle.fixture_package(), "f"),
                fixture_bounds(),
                fixture_storage(),
            )
            .expect("f");
        let own_location = handle
            .fixture_package()
            .checked()
            .functions()
            .function_by_identity(&selection.key().clone())
            .expect("own checked function")
            .body()
            .location()
            .clone();
        let (imported_id, imported_package) = handle
            .fixture_package()
            .dependencies()
            .iter()
            .next()
            .expect("retained checked dependency");
        let imported = handle
            .lookup_callable(
                imported_id,
                &wire(imported_package, "imported"),
                fixture_bounds(),
                fixture_storage(),
            )
            .expect("imported function");
        let imported_location = imported_package
            .checked()
            .functions()
            .function_by_identity(&imported.key().clone())
            .expect("imported checked function")
            .body()
            .location()
            .clone();
        assert_ne!(own_location, imported_location);
        let environment = ApplicationEnvironment::new(ObjectClosure::default());
        for (callable, expected_location) in
            [(&selection, &own_location), (&imported, &imported_location)]
        {
            let cancel = Cancel::new();
            let cancelled_bounds = bounds(&cancel);
            let mut cancelled_ctx = route(&cancelled_bounds);
            let mut registry = handle.registry();
            let session = registry
                .begin_call_default(
                    callable,
                    vec![int(3)],
                    &environment,
                    cancelled_ctx.exec_mut(),
                )
                .expect("begin");
            cancel.cancel(CancelCause::Requested);
            let result = session.run().expect("located cancelled outcome");
            assert!(matches!(
                result.outcome,
                FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Cancelled {
                    cause: CancelCause::Requested
                }))
            ));
            assert_eq!(result.location.as_ref(), Some(expected_location));
            assert_eq!(cancel.tripped(), Some(CancelCause::Requested));

            // A stop at the root's first dispatch is located at the root body,
            // exactly as the cancellation observed there.
            let first_bounds = bounds(&Cancel::new());
            let mut first_ctx = route(&first_bounds).stopping_at(filament_eval::StopAtStep {
                step: std::num::NonZeroU64::MIN,
                cause: CancelCause::Deadline,
            });
            let result = handle
                .registry()
                .begin_call_default(callable, vec![int(3)], &environment, first_ctx.exec_mut())
                .expect("begin root stop")
                .run()
                .expect("located root stop");
            assert!(matches!(
                result.outcome,
                FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Cancelled {
                    cause: CancelCause::Deadline
                }))
            ));
            assert_eq!(result.location.as_ref(), Some(expected_location));
        }

        let baseline_bounds = bounds(&Cancel::new());
        let mut baseline = route(&baseline_bounds);
        let successful = handle
            .registry()
            .begin_call_default(&selection, vec![int(3)], &environment, baseline.exec_mut())
            .expect("begin baseline")
            .run()
            .expect("baseline run");
        assert_eq!(completed(&successful), Some(3));
    }

    /// Dropping a runnable session does not resume a generated body again.
    #[trace("TC-1263", "FR-485-AC-6")]
    #[test]
    fn dropping_runnable_session_abandons_later_body_transition() {
        struct YieldingHost {
            begun: Arc<AtomicUsize>,
            started: Arc<AtomicUsize>,
            continued: Arc<AtomicUsize>,
        }
        struct YieldingBody {
            started: Arc<AtomicUsize>,
            continued: Arc<AtomicUsize>,
        }
        impl BodyFactory for YieldingHost {
            fn begin(&self) -> Box<dyn Body> {
                self.begun.fetch_add(1, Ordering::SeqCst);
                Box::new(YieldingBody {
                    started: Arc::clone(&self.started),
                    continued: Arc::clone(&self.continued),
                })
            }
        }
        impl Body for YieldingBody {
            fn resume(
                &mut self,
                input: Resume,
                _context: &mut filament_eval::LiveContext,
                _exec: &mut filament_eval::Exec<'_>,
            ) -> Result<Transition, BodyFailure> {
                match input {
                    Resume::Start(_) => {
                        self.started.fetch_add(1, Ordering::SeqCst);
                        Ok(Transition::Continue)
                    }
                    Resume::Again => {
                        self.continued.fetch_add(1, Ordering::SeqCst);
                        Ok(Transition::Done(Evaluation {
                            outcome: FamilyOutcome::Evaluated(Outcome::Completed(int(9))),
                            location: None,
                            losses: vec![],
                            stop: None,
                            peak_live_occurrences: 0,
                        }))
                    }
                    Resume::Child(_) => unreachable!("this body never requests a child"),
                }
            }
        }

        let acquired = acquire(&format!("{HEADER}{FUNCTIONS}"), &DependencyInput::default());
        let handle = acquired.handle();
        let selection = handle
            .lookup_callable(
                handle.package_name(),
                &wire(handle.fixture_package(), "f"),
                fixture_bounds(),
                fixture_storage(),
            )
            .expect("f");
        let begun = Arc::new(AtomicUsize::new(0));
        let started = Arc::new(AtomicUsize::new(0));
        let continued = Arc::new(AtomicUsize::new(0));
        let mut registry = handle.registry();
        assert_eq!(
            registry.register(
                &selection,
                selection.signature(),
                YieldingHost {
                    begun: Arc::clone(&begun),
                    started: Arc::clone(&started),
                    continued: Arc::clone(&continued),
                },
            ),
            Ok(Admission::Accepted)
        );
        let environment = ApplicationEnvironment::new(ObjectClosure::default());
        let bounds = bounds(&Cancel::new());
        let mut ctx = route(&bounds);
        let session = registry
            .begin_call_default(&selection, vec![int(3)], &environment, ctx.exec_mut())
            .expect("begin");
        let session = match session.step() {
            CheckedApplicationProgress::Runnable(session) => session,
            CheckedApplicationProgress::Terminal(_) => panic!("root entry must remain runnable"),
        };
        assert_eq!(begun.load(Ordering::SeqCst), 1);
        assert_eq!(started.load(Ordering::SeqCst), 0);
        let session = match session.step() {
            CheckedApplicationProgress::Runnable(session) => session,
            CheckedApplicationProgress::Terminal(_) => panic!("yield must remain runnable"),
        };
        assert_eq!(started.load(Ordering::SeqCst), 1);
        assert_eq!(continued.load(Ordering::SeqCst), 0);
        drop(session);
        assert_eq!(continued.load(Ordering::SeqCst), 0);

        let result = registry
            .begin_call_default(&selection, vec![int(4)], &environment, ctx.exec_mut())
            .expect("second begin")
            .run()
            .expect("second run");
        assert_eq!(completed(&result), Some(9));
        assert_eq!(started.load(Ordering::SeqCst), 2);
        assert_eq!(continued.load(Ordering::SeqCst), 1);
    }

    /// Acquisition shares the exact refusal classification of compile_admitted.
    #[trace("TC-1263", "FR-485-AC-7")]
    #[test]
    fn acquisition_refusals_match_the_existing_compile_path() {
        use fsl_foundation::Setting;

        let valid = format!("{HEADER}{FUNCTIONS}");
        let same_owner = DependencyInput::new([SuppliedLibrary {
            identity: "test/same".to_owned(),
            source: SourceIdentity::new("a", "unit"),
            path: "same.native".to_owned(),
            bytes: HEADER.as_bytes().to_vec(),
        }])
        .expect("admissible input");
        let short: StageLimits = [(Setting::S1InputBytes, 4)].into_iter().collect();
        let above: StageLimits = [(Setting::S1InputBytes, 2 << 20)].into_iter().collect();
        let empty = DependencyInput::default();
        for (source, dependencies, stages) in [
            ("not an FSL unit", &empty, StageLimits::default()),
            (valid.as_str(), &same_owner, StageLimits::default()),
            (valid.as_str(), &empty, short),
            (valid.as_str(), &empty, above),
        ] {
            let expected = crate::compile_admitted(
                crate::CompileRequest::new(
                    crate::CompileUnit {
                        source: identity("unit"),
                        package_name: "fixture".to_owned(),
                        path: "unit.native",
                        bytes: source.as_bytes(),
                    },
                    &Default::default(),
                    dependencies,
                    stages.clone(),
                    ReplayLimits::default(),
                ),
                &FixtureContext::new().exec(),
            )
            .expect_err("existing refusal");
            let actual = acquire_checked_closure(
                crate::CompileUnit {
                    source: identity("unit"),
                    package_name: "fixture".to_owned(),
                    path: "unit.native",
                    bytes: source.as_bytes(),
                },
                &Default::default(),
                dependencies,
                stages,
                ReplayLimits::default(),
                &FixtureContext::new().exec(),
            )
            .err()
            .expect("facade refusal");
            assert_eq!(
                format!("{actual:?}"),
                format!("{expected:?}"),
                "source: {source}"
            );
        }
    }

    /// An absent population binding fails at Begin before any generated body runs.
    #[trace("TC-1263", "FR-485-AC-7")]
    #[test]
    fn unrecorded_population_refuses_before_application() {
        use filament_exact::PopulationId;

        let document = include_bytes!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../tests/fixtures/spine-model.semantic-ir.json"
        ));
        let source = "language \"ix:native\" edition \"1-draft\";\n\
            profile v = \"filament.model.complete/v1\";\n\
            model M = \"acme/orders\";\n\
            function h using v(p: Population<M::Widget>[3]): Boolean pure { true }\n"
            .to_string();
        let acquired = acquire_checked_closure(
            crate::CompileUnit {
                source: identity("unit"),
                package_name: "fixture".to_owned(),
                path: "unit.native",
                bytes: source.as_bytes(),
            },
            &fsl_model_intake::package_input(
                [document.as_slice()],
                fixture_bounds(),
                fixture_storage(),
            )
            .unwrap(),
            &DependencyInput::default(),
            StageLimits::default(),
            ReplayLimits::default(),
            &FixtureContext::new().exec(),
        )
        .expect("model function compiles");
        let handle = acquired.handle();
        let selection = handle
            .lookup_callable(
                handle.package_name(),
                &wire(handle.fixture_package(), "h"),
                fixture_bounds(),
                fixture_storage(),
            )
            .expect("h");
        let mut registry = handle.registry();
        let begun = Arc::new(AtomicUsize::new(0));
        assert_eq!(
            registry.register(
                &selection,
                selection.signature(),
                Host {
                    begun: Arc::clone(&begun),
                    child: None,
                }
            ),
            Ok(Admission::Accepted)
        );
        let environment = ApplicationEnvironment::new(ObjectClosure::default());
        let bounds = bounds(&Cancel::new());
        let mut ctx = route(&bounds);
        let result = registry.begin_call_default(
            &selection,
            vec![Value::Population(
                PopulationId::construct(
                    crate::fixture_node(7),
                    fixture_bounds(),
                    fixture_storage(),
                )
                .expect("fixture population"),
            )],
            &environment,
            ctx.exec_mut(),
        );
        assert!(matches!(
            result,
            Err(ApplicationBeginRefusal::Call(CallFailure::Input(
                InputRefusal::WrongValueKind { parameter: 0 }
            )))
        ));
        assert!(!registry.is_sealed());
        assert_eq!(begun.load(Ordering::SeqCst), 0);
    }

    const SITE_FUNCTIONS: &str = "function f using v(x: Int[0, 9]): Int[0, 9] pure { x }\n\
        function g using v(x: Int[0, 9]): Int[0, 9] pure { f(x) }\n\
        function twice using v(x: Int[0, 9]): Int[0, 18] pure { f(x) + f(x) }\n\
        function k using v(x: Int[0, 9]): Int[0, 9] pure { l::leaf(x) }\n";
    const SITE_LIBRARY: &str = "function leaf using v(x: Int[0, 9]): Int[0, 9] pure { x }\n\
        function outer using v(x: Int[0, 9]): Int[0, 18] pure { leaf(x) + leaf(x) }\n";

    fn site_dependencies() -> DependencyInput {
        DependencyInput::new([SuppliedLibrary {
            identity: "test/lib".to_owned(),
            source: identity("lib"),
            path: "lib.native".to_owned(),
            bytes: format!("{HEADER}{SITE_LIBRARY}").into_bytes(),
        }])
        .expect("dependency input")
    }
    fn site_source() -> String {
        format!("{HEADER}import \"test/lib\" as l;\n{SITE_FUNCTIONS}")
    }

    /// Every call node of `package` with its checked ordinal-resolved sites that
    /// the facade issues for `caller`.
    fn issued(
        handle: &CheckedClosureHandle,
        package: &CheckedPackage,
        caller: &CallableSelection,
    ) -> Vec<(NestedCallOccurrence, NestedCallSite)> {
        let mut found = Vec::new();
        for node in package.checker_record().semantic_graph().nodes() {
            if !is_call_form(node.semantic_form()) {
                continue;
            }
            let wire = node.key().clone();
            for ordinal in 0..16 {
                let occurrence = NestedCallOccurrence::new(wire.clone(), ordinal);
                if let Ok(site) = handle.nested_call_site(
                    caller,
                    occurrence.clone(),
                    fixture_bounds(),
                    fixture_storage(),
                ) {
                    found.push((occurrence.clone(), site));
                }
            }
        }
        found
    }
    /// The checked body's own call-expression locations, read without the facade.
    fn oracle(package: &CheckedPackage, callable: &CallableSelection) -> Vec<Location> {
        let mut pending = vec![package
            .checked()
            .functions()
            .function_by_identity(callable.key())
            .expect("checked caller")
            .body()];
        let mut locations = Vec::new();
        while let Some(node) = pending.pop() {
            if matches!(
                node.kind(),
                NodeKind::Call { .. } | NodeKind::ImportedCall { .. }
            ) {
                locations.push(node.location().clone());
            }
            pending.extend(node.children());
        }
        locations.sort();
        locations
    }
    fn sorted(sites: &[(NestedCallOccurrence, NestedCallSite)]) -> Vec<Location> {
        let mut locations: Vec<_> = sites
            .iter()
            .map(|(_, site)| site.location().clone())
            .collect();
        locations.sort();
        locations
    }
    fn select(
        handle: &CheckedClosureHandle,
        owner: &LibraryName,
        package: &CheckedPackage,
        name: &str,
    ) -> CallableSelection {
        handle
            .lookup_callable(
                owner,
                &wire(package, name),
                fixture_bounds(),
                fixture_storage(),
            )
            .expect("callable")
    }

    #[derive(Clone)]
    struct SitedHost {
        callee: Option<NodeKey>,
        site: Location,
    }
    impl BodyFactory for SitedHost {
        fn begin(&self) -> Box<dyn Body> {
            Box::new(SitedBody {
                callee: self.callee.clone(),
                site: self.site.clone(),
            })
        }
    }
    struct SitedBody {
        callee: Option<NodeKey>,
        site: Location,
    }
    impl Body for SitedBody {
        fn resume(
            &mut self,
            input: Resume,
            _context: &mut filament_eval::LiveContext,
            _exec: &mut filament_eval::Exec<'_>,
        ) -> Result<Transition, BodyFailure> {
            Ok(match (input, self.callee.clone()) {
                (Resume::Start(arguments), Some(callee)) => Transition::Call(ChildRequest {
                    callee,
                    arguments,
                    site: self.site.clone(),
                }),
                (Resume::Start(_), None) => Transition::Done(Evaluation {
                    outcome: FamilyOutcome::Evaluated(Outcome::Completed(int(7))),
                    location: None,
                    losses: vec![],
                    stop: None,
                    peak_live_occurrences: 0,
                }),
                (Resume::Child(result), _) => Transition::Done(*result),
                (Resume::Again, _) => Transition::Continue,
            })
        }
    }

    /// Run `caller` with a generated body requesting `callee` at `site`, with the
    /// live-occurrence limit that admits the root frame and denies the nested one.
    fn denied_nested_call(
        handle: &CheckedClosureHandle,
        caller: &CallableSelection,
        callee: &CallableSelection,
        site: &Location,
    ) -> Evaluation {
        let environment = ApplicationEnvironment::new(ObjectClosure::default());
        let root_bounds = bounds(&Cancel::new());
        let mut root_only = route(&root_bounds);
        let mut registry = handle.registry();
        assert_eq!(
            registry.register(
                caller,
                caller.signature(),
                SitedHost {
                    callee: None,
                    site: site.clone(),
                },
            ),
            Ok(Admission::Accepted)
        );
        let root = registry
            .begin_call_default(caller, vec![int(3)], &environment, root_only.exec_mut())
            .expect("begin root only")
            .run()
            .expect("root only");
        let root_peak = root.peak_live_occurrences;
        assert!(root_peak > 0);

        let limited_bounds = bounds(&Cancel::new());
        let mut limited = route(&limited_bounds);
        let limits = SessionLimits {
            live_occurrences: root_peak,
            held: 0,
            held_frames: 0,
        };
        let mut registry = handle.registry();
        assert_eq!(
            registry.register(
                caller,
                caller.signature(),
                SitedHost {
                    callee: Some(callee.key().clone()),
                    site: site.clone(),
                },
            ),
            Ok(Admission::Accepted)
        );
        let result = registry
            .begin_call(
                caller,
                vec![int(3)],
                limits,
                &environment,
                limited.exec_mut(),
            )
            .expect("begin nested")
            .run()
            .expect("denied nested call");
        assert!(matches!(
            result.outcome,
            FamilyOutcome::Evaluated(Outcome::Stopped(Stop::ValueLimit {
                limit: LimitKind::LiveOccurrences,
                bound,
                ..
            })) if bound == root_peak
        ));
        result
    }

    /// An own caller's nested own and imported calls resolve to the checked call
    /// expressions, and the leaf scheduler reports the denied nested charge there.
    #[trace("TC-1263", "FR-485-AC-9")]
    #[test]
    fn own_caller_call_sites_are_the_checked_call_expressions() {
        let acquired = acquire(&site_source(), &site_dependencies());
        let handle = acquired.handle();
        let own = handle.package_name();
        let package = Arc::clone(handle.fixture_package());
        let f = select(handle, own, &package, "f");
        let twice = select(handle, own, &package, "twice");
        let k = select(handle, own, &package, "k");

        let sites = issued(handle, &package, &twice);
        assert_eq!(sites.len(), 2, "two nested call occurrences");
        assert_eq!(sorted(&sites), oracle(&package, &twice));
        let root = package
            .checked()
            .functions()
            .function_by_identity(&twice.key().clone())
            .expect("twice")
            .body()
            .location()
            .clone();
        assert!(sites.iter().all(|(_, site)| site.location() != &root));
        assert_ne!(sites[0].1.location(), sites[1].1.location());
        for (_, site) in &sites {
            assert_eq!(site.owner_package_name(), own);
            assert!(!site.location().path().is_empty(), "a child path");
            assert!(matches!(
                &site.location().origin,
                filament_semantic_value::location::ExpressionOwner::Body { function, index: 2 } if function == "twice"
            ));
            let result = denied_nested_call(handle, &twice, &f, site.location());
            assert_eq!(result.location.as_ref(), Some(site.location()));
        }

        let imported_calls = issued(handle, &package, &k);
        assert_eq!(imported_calls.len(), 1, "the imported call node");
        assert_eq!(sorted(&imported_calls), oracle(&package, &k));
        assert!(matches!(
            &imported_calls[0].1.location().origin,
            filament_semantic_value::location::ExpressionOwner::Body { function, index: 3 } if function == "k"
        ));
    }

    /// An imported declaring caller's call site comes from the imported owner.
    #[trace("TC-1263", "FR-485-AC-10")]
    #[test]
    fn imported_caller_call_sites_come_from_the_imported_owner() {
        let acquired = acquire(&site_source(), &site_dependencies());
        let handle = acquired.handle();
        let (dependency_id, dependency) = handle
            .fixture_package()
            .dependencies()
            .iter()
            .next()
            .expect("retained dependency");
        let dependency_id = dependency_id.clone();
        let outer = select(handle, &dependency_id, dependency, "outer");
        let leaf = select(handle, &dependency_id, dependency, "leaf");

        let sites = issued(handle, dependency, &outer);
        assert_eq!(sites.len(), 2);
        assert_eq!(sorted(&sites), oracle(dependency, &outer));
        let own_functions: Vec<_> = ["f", "g", "twice", "k"]
            .iter()
            .map(|name| {
                select(
                    handle,
                    handle.package_name(),
                    handle.fixture_package(),
                    name,
                )
            })
            .collect();
        for (_, site) in &sites {
            assert_eq!(site.owner_package_name(), &dependency_id);
            assert_ne!(&dependency_id, handle.package_name());
            assert!(matches!(
                &site.location().origin,
                filament_semantic_value::location::ExpressionOwner::Body { function, index: 1 } if function == "outer"
            ));
            for own in &own_functions {
                assert!(!oracle(handle.fixture_package(), own).contains(site.location()));
            }
            let result = denied_nested_call(handle, &outer, &leaf, site.location());
            assert_eq!(result.location.as_ref(), Some(site.location()));
        }
    }

    /// Every refusal cause is distinct, typed, and made before any registry change.
    #[trace("TC-1263", "FR-485-AC-11")]
    #[test]
    fn call_site_refusals_are_distinct_and_charge_nothing() {
        let acquired = acquire(&site_source(), &site_dependencies());
        let handle = acquired.handle();
        let own = handle.package_name();
        let package = Arc::clone(handle.fixture_package());
        let (dependency_id, dependency) = package
            .dependencies()
            .iter()
            .next()
            .expect("retained dependency");
        let dependency_id = dependency_id.clone();
        let g = select(handle, own, &package, "g");
        let outer = select(handle, &dependency_id, dependency, "outer");
        let g_call = &issued(handle, &package, &g)[0].0;
        let k = select(handle, own, &package, "k");
        let k_call = &issued(handle, &package, &k)[0].0;
        let outer_call = &issued(handle, dependency, &outer)[0].0;

        let second = acquire(&site_source(), &site_dependencies());
        let other = select(second.handle(), own, second.handle().fixture_package(), "g");

        let begun = Arc::new(AtomicUsize::new(0));
        let mut registry = handle.registry();
        let environment = ApplicationEnvironment::new(ObjectClosure::default());
        let refusals = [
            handle.nested_call_site(&other, g_call.clone(), fixture_bounds(), fixture_storage()),
            handle.nested_call_site(&g, outer_call.clone(), fixture_bounds(), fixture_storage()),
            handle.nested_call_site(&outer, g_call.clone(), fixture_bounds(), fixture_storage()),
            handle.nested_call_site(&g, k_call.clone(), fixture_bounds(), fixture_storage()),
            handle.nested_call_site(
                &g,
                NestedCallOccurrence::new(wire(&package, "g"), 0),
                fixture_bounds(),
                fixture_storage(),
            ),
            handle.nested_call_site(
                &g,
                NestedCallOccurrence::new(crate::fixture_node(7), 0),
                fixture_bounds(),
                fixture_storage(),
            ),
            handle.nested_call_site(
                &g,
                NestedCallOccurrence::new(g_call.fixture_node().clone(), 99),
                fixture_bounds(),
                fixture_storage(),
            ),
        ]
        .map(|result| result.expect_err("refused"));
        assert_eq!(
            refusals,
            [
                NestedCallSiteRefusal::WrongAcquisition,
                NestedCallSiteRefusal::ForeignCall(dependency_id),
                NestedCallSiteRefusal::ForeignCall(own.clone()),
                NestedCallSiteRefusal::Unreachable,
                NestedCallSiteRefusal::WrongKind,
                NestedCallSiteRefusal::UnknownCall,
                NestedCallSiteRefusal::UnknownOccurrence,
            ]
        );
        for (index, left) in refusals.iter().enumerate() {
            assert!(refusals[index + 1..].iter().all(
                |right| right != left || matches!(left, NestedCallSiteRefusal::ForeignCall(_))
            ));
        }
        assert!(!registry.is_sealed());
        assert_eq!(
            registry.register(
                &g,
                g.signature(),
                Host {
                    begun: Arc::clone(&begun),
                    child: None
                }
            ),
            Ok(Admission::Accepted)
        );
        assert_eq!(begun.load(Ordering::SeqCst), 0);
        let after_bounds = bounds(&Cancel::new());
        let mut after = route(&after_bounds);
        registry
            .begin_call_default(&g, vec![int(3)], &environment, after.exec_mut())
            .expect("begin after refusals")
            .run()
            .expect("run");
        assert_eq!(begun.load(Ordering::SeqCst), 1);
    }

    /// The issued site does not change across registration, Begin and sealing of the same acquisition.
    #[trace("TC-1263", "FR-485-AC-12")]
    #[test]
    fn call_site_is_stable_across_registration_and_begin() {
        let acquired = acquire(&site_source(), &site_dependencies());
        let handle = acquired.handle();
        let package = Arc::clone(handle.fixture_package());
        let own = handle.package_name();
        let g = select(handle, own, &package, "g");
        let f = select(handle, own, &package, "f");
        let (occurrence, before) = issued(handle, &package, &g).remove(0);
        let mut registry = handle.registry();
        assert_eq!(
            registry.register(
                &g,
                g.signature(),
                SitedHost {
                    callee: Some(f.key().clone()),
                    site: before.location().clone(),
                },
            ),
            Ok(Admission::Accepted)
        );
        let registered = handle
            .nested_call_site(&g, occurrence.clone(), fixture_bounds(), fixture_storage())
            .expect("after register");
        let environment = ApplicationEnvironment::new(ObjectClosure::default());
        let work_bounds = bounds(&Cancel::new());
        let mut work = route(&work_bounds);
        let session = registry
            .begin_call_default(&g, vec![int(3)], &environment, work.exec_mut())
            .expect("begin");
        assert!(registry.is_sealed());
        let begun = handle
            .nested_call_site(&g, occurrence.clone(), fixture_bounds(), fixture_storage())
            .expect("after begin");
        let cloned = handle
            .clone()
            .nested_call_site(&g, occurrence, fixture_bounds(), fixture_storage())
            .expect("clone");
        drop(session);
        for later in [&registered, &begun, &cloned] {
            assert_eq!(later.location(), before.location());
            assert_eq!(later.owner_package_name(), before.owner_package_name());
        }
    }

    /// A call node several other packages own is never attributed to one of them.
    /// Node keys are owner-scoped, and two dependencies sharing an owner are refused
    /// at acquisition, so no real closure holds one node in two packages; the branch
    /// is therefore tested on its pure decision.
    #[test]
    fn a_call_node_in_several_other_packages_is_unknown() {
        let first = LibraryName::new("first").unwrap();
        let second = LibraryName::new("second").unwrap();
        assert_eq!(
            foreign_or_unknown(std::slice::from_ref(&first)),
            NestedCallSiteRefusal::ForeignCall(first.clone())
        );
        assert_eq!(
            foreign_or_unknown(&[first, second]),
            NestedCallSiteRefusal::UnknownCall
        );
        assert_eq!(foreign_or_unknown(&[]), NestedCallSiteRefusal::UnknownCall);
    }

    #[test]
    fn reachable_composites_follows_map_values_and_treats_bounded_quantity_as_a_leaf() {
        let source = format!(
            "{HEADER}tuple Pair(Boolean, Integer);\nfunction consume using v(x: Pair): Boolean pure {{ true }}\n"
        );
        let acquired = acquire(&source, &DependencyInput::default());
        let handle = acquired.handle();
        let graph = handle.fixture_package().checker_record();
        let pair = graph
            .checked()
            .checked_type_nodes()
            .find_map(|type_node| match type_node {
                filament_checked::model::type_node::CheckedTypeNode::Composite {
                    declaration,
                    ..
                } => Some(declaration.clone()),
                _ => None,
            })
            .expect("the Pair composite declaration");
        let map = ValueType::Map(
            filament_exact::StorageBox::admitted(
                filament_exact::MapType::new(
                    ValueType::String,
                    ValueType::Composite(pair.clone()),
                    None,
                )
                .expect("a leaf key"),
                fixture_bounds(),
                fixture_storage(),
            )
            .expect("fixture map"),
        );
        let bounded = ValueType::BoundedQuantity(
            filament_exact::StorageBox::admitted(
                filament_exact::BoundedQuantityType::construct(
                    filament_exact::UnitId::from_compound_terms(
                        vec![(crate::fixture_node(5), filament_exact::Integer::from(1_i64))],
                        fixture_bounds(),
                        fixture_storage(),
                    )
                    .expect("fixture unit"),
                    None,
                    None,
                    fixture_bounds(),
                    fixture_storage(),
                )
                .expect("an unbounded quantity in the unit"),
                fixture_bounds(),
                fixture_storage(),
            )
            .expect("fixture quantity"),
        );
        let through_map = reachable_composites(
            graph,
            &Signature::new(vec![map], ValueType::Boolean),
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("a map of a checked composite is consistent");
        assert_eq!(through_map, BTreeSet::from([pair]));
        let leaf = reachable_composites(
            graph,
            &Signature::new(vec![bounded], ValueType::Boolean),
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("a bounded quantity is a leaf");
        assert!(leaf.is_empty());
    }

    #[trace("TC-1263", "FR-485-AC-13", "FR-485-AC-14")]
    #[test]
    fn nominal_declaration_views_preserve_checked_members_and_identity() {
        use crate::{NominalDeclarationForm, NominalDeclarationMember};
        use filament_semantic_value::declaration::{
            CompositeDeclaration, CompositeShape, FieldDeclaration, TypeEnvironment,
            UnionMemberDeclaration,
        };

        let source = format!(
            "{HEADER}tuple Pair(Boolean, Integer);\nunion Shape {{ Empty, Circle(Integer), Boxed(Pair, Boolean) }}\nrecord Holder {{ flag: Boolean; pair: Pair; shape: Shape; }}\nfunction consume using v(x: Holder): Boolean pure {{ true }}\n"
        );
        let acquired = acquire(&source, &DependencyInput::default());
        let handle = acquired.handle();
        let graph = handle.fixture_package().checker_record();
        let selection = handle
            .lookup_callable(
                handle.package_name(),
                &wire(handle.fixture_package(), "consume"),
                fixture_bounds(),
                fixture_storage(),
            )
            .expect("the function selection is checked");
        let composite_id = |name: &str| {
            let node = graph
                .semantic_graph()
                .nodes()
                .find(|node| {
                    node.declaration()
                        .and_then(|name| name.last())
                        .is_some_and(|segment| segment.as_str() == name)
                })
                .expect("composite node");
            node.key().clone()
        };

        let holder_id = composite_id("Holder");
        let holder = handle
            .nominal_declaration(&selection, &holder_id, fixture_bounds(), fixture_storage())
            .expect("the signature's record declaration is available");
        assert_eq!(holder.package_name(), handle.package_name());
        assert_eq!(holder.node(), &holder_id);
        assert_eq!(holder.form(), NominalDeclarationForm::Record);
        assert_eq!(holder.qualified_name().last().unwrap().as_str(), "Holder");
        let [NominalDeclarationMember::RecordField {
            identifier: flag,
            value_type: ValueType::Boolean,
            presence: Presence::Required,
        }, NominalDeclarationMember::RecordField {
            identifier: pair_name,
            value_type: ValueType::Composite(pair_key),
            presence: Presence::Required,
        }, NominalDeclarationMember::RecordField {
            identifier: shape_name,
            value_type: ValueType::Composite(_),
            presence: Presence::Required,
        }] = holder.members()
        else {
            panic!("record members preserve their checked declaration order and types");
        };
        assert_eq!(flag.as_str(), "flag");
        assert_eq!(pair_name.as_str(), "pair");
        assert_eq!(shape_name.as_str(), "shape");

        let pair_id = composite_id("Pair");
        let pair = handle
            .nominal_declaration(&selection, &pair_id, fixture_bounds(), fixture_storage())
            .expect("the nested tuple is reachable through Holder");
        assert_eq!(pair.form(), NominalDeclarationForm::Tuple);
        assert_eq!(
            pair.members(),
            &[
                NominalDeclarationMember::TuplePosition {
                    position: 0,
                    value_type: ValueType::Boolean,
                },
                NominalDeclarationMember::TuplePosition {
                    position: 1,
                    value_type: ValueType::Integer,
                },
            ]
        );

        let shape_id = composite_id("Shape");
        let shape = handle
            .nominal_declaration(&selection, &shape_id, fixture_bounds(), fixture_storage())
            .expect("the nested union is reachable through Holder");
        assert_eq!(shape.form(), NominalDeclarationForm::Union);
        let [NominalDeclarationMember::UnionMember {
            member: empty_member,
            variant: empty_variant,
            payload: empty_payload,
        }, NominalDeclarationMember::UnionMember {
            member: circle_member,
            variant: circle_variant,
            payload: circle_payload,
        }, NominalDeclarationMember::UnionMember {
            member: boxed_member,
            variant: boxed_variant,
            payload: boxed_payload,
        }] = shape.members()
        else {
            panic!("union view retains each sealed member in declared order");
        };
        assert_eq!(empty_member.identifier(), "Empty");
        assert_eq!(empty_member.variant(), empty_variant);
        assert!(empty_payload.is_empty());
        assert_eq!(circle_member.identifier(), "Circle");
        assert_eq!(circle_member.variant(), circle_variant);
        assert_eq!(circle_payload, &[ValueType::Integer]);
        assert_eq!(boxed_member.identifier(), "Boxed");
        assert_eq!(boxed_member.variant(), boxed_variant);
        assert_eq!(
            boxed_payload,
            &[ValueType::Composite(pair.key().clone()), ValueType::Boolean]
        );

        // The returned checked record and tuple data is directly usable by the
        // nominal environment constructor, without inventing member data.
        let types = TypeEnvironment::bounded(
            [
                CompositeDeclaration::new(
                    pair.key().clone(),
                    "Pair",
                    CompositeShape::Tuple(
                        pair.members()
                            .iter()
                            .map(|member| match member {
                                NominalDeclarationMember::TuplePosition { value_type, .. } => {
                                    value_type
                                        .checked_copy(fixture_bounds(), fixture_storage())
                                        .expect("fixture type")
                                }
                                _ => unreachable!("tuple view has tuple members"),
                            })
                            .collect(),
                    ),
                ),
                CompositeDeclaration::new(
                    holder.key().clone(),
                    "Holder",
                    CompositeShape::Record(
                        holder
                            .members()
                            .iter()
                            .map(|member| match member {
                                NominalDeclarationMember::RecordField {
                                    identifier,
                                    value_type,
                                    presence,
                                } => FieldDeclaration::new(
                                    identifier.as_str(),
                                    value_type
                                        .checked_copy(fixture_bounds(), fixture_storage())
                                        .expect("fixture type"),
                                    *presence,
                                ),
                                _ => unreachable!("record view has record members"),
                            })
                            .collect(),
                    ),
                ),
                CompositeDeclaration::new(
                    shape.key().clone(),
                    "Shape",
                    CompositeShape::Union(
                        shape
                            .members()
                            .iter()
                            .map(|member| {
                                let NominalDeclarationMember::UnionMember {
                                    member, payload, ..
                                } = member
                                else {
                                    unreachable!("union view has union members")
                                };
                                UnionMemberDeclaration::resolved(
                                    crate::test_support::fixture_identifier(member.identifier()),
                                    payload
                                        .iter()
                                        .map(|value_type| {
                                            value_type
                                                .checked_copy(fixture_bounds(), fixture_storage())
                                                .expect("fixture payload type")
                                        })
                                        .collect(),
                                )
                            })
                            .collect(),
                    ),
                ),
            ],
            [],
            filament_semantic_value::declaration::TypeEnvironmentLimits::default(),
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("checked facade data constructs a nominal environment");
        let mut types = types;
        types
            .seal_union_verified(
                shape.key().clone(),
                shape.node().clone(),
                shape
                    .members()
                    .iter()
                    .map(|member| {
                        let NominalDeclarationMember::UnionMember { member, .. } = member else {
                            unreachable!("union view has union members")
                        };
                        member.clone()
                    })
                    .collect(),
                fixture_bounds(),
                fixture_storage(),
            )
            .expect("the retained union bindings seal the declared union");
        assert_eq!(
            types
                .composite(holder.key(), fixture_bounds(), fixture_storage())
                .expect("bounded composite lookup")
                .expect("retained composite declaration")
                .name(),
            "Holder"
        );
        assert_eq!(
            types
                .composite(shape.key(), fixture_bounds(), fixture_storage())
                .expect("bounded composite lookup")
                .expect("retained composite declaration")
                .name(),
            "Shape"
        );
        assert_eq!(*pair_key, pair.key().clone());
        assert_eq!(holder.members().len(), 3);
    }

    #[trace("TC-1263", "FR-485-AC-18")]
    #[test]
    fn record_field_views_carry_required_and_optional_presence() {
        use crate::{NominalDeclarationForm, NominalDeclarationMember};

        let source = format!(
            "{HEADER}tuple Pair(Boolean, Integer);\nrecord P {{ r: Boolean; o: Boolean?; pair: Pair; }}\nfunction consume using v(x: P): Boolean pure {{ true }}\n"
        );
        let acquired = acquire(&source, &DependencyInput::default());
        let handle = acquired.handle();
        let graph = handle.fixture_package().checker_record();
        let selection = handle
            .lookup_callable(
                handle.package_name(),
                &wire(handle.fixture_package(), "consume"),
                fixture_bounds(),
                fixture_storage(),
            )
            .expect("the function selection is checked");
        let composite_id = |name: &str| {
            graph
                .semantic_graph()
                .nodes()
                .find(|node| {
                    node.declaration()
                        .and_then(|name| name.last())
                        .is_some_and(|segment| segment.as_str() == name)
                })
                .expect("composite node")
                .key()
                .clone()
        };

        let record = handle
            .nominal_declaration(
                &selection,
                &composite_id("P"),
                fixture_bounds(),
                fixture_storage(),
            )
            .expect("the signature's record declaration is available");
        assert_eq!(record.form(), NominalDeclarationForm::Record);
        let [NominalDeclarationMember::RecordField {
            identifier: required,
            value_type: required_type,
            presence: required_presence,
        }, NominalDeclarationMember::RecordField {
            identifier: optional,
            value_type: optional_type,
            presence: optional_presence,
        }, NominalDeclarationMember::RecordField {
            presence: Presence::Required,
            ..
        }] = record.members()
        else {
            panic!("record members preserve their declared order and presence");
        };
        assert_eq!(required.as_str(), "r");
        assert_eq!(optional.as_str(), "o");
        assert_eq!(required_type, &ValueType::Boolean);
        assert_eq!(required_type, optional_type);
        assert_eq!(*required_presence, Presence::Required);
        assert_eq!(*optional_presence, Presence::Optional);

        let pair = handle
            .nominal_declaration(
                &selection,
                &composite_id("Pair"),
                fixture_bounds(),
                fixture_storage(),
            )
            .expect("the nested tuple is reachable through the record");
        assert_eq!(
            pair.members(),
            &[
                NominalDeclarationMember::TuplePosition {
                    position: 0,
                    value_type: ValueType::Boolean,
                },
                NominalDeclarationMember::TuplePosition {
                    position: 1,
                    value_type: ValueType::Integer,
                },
            ]
        );
    }

    fn owner_bytes_fixture() -> (DependencyInput, String) {
        let dependency = SuppliedLibrary {
            identity: "test/owner".to_owned(),
            source: identity("owner-lib"),
            path: "owner-lib.native".to_owned(),
            bytes: format!(
                "{HEADER}function lib_fn using v(x: Int[0, 9]): Boolean pure {{ x < 5 }}\n"
            )
            .into_bytes(),
        };
        let source = format!(
            "{HEADER}import \"test/owner\" as o;\nfunction own_fn using v(x: Int[0, 9]): Integer pure {{ x }}\n"
        );
        (
            DependencyInput::new([dependency]).expect("dependency"),
            source,
        )
    }

    #[trace("TC-1263", "FR-485-AC-16")]
    #[test]
    fn imported_owner_bytes_are_the_retained_admitted_bytes() {
        let (dependencies, source) = owner_bytes_fixture();
        let acquired = acquire(&source, &dependencies);
        let owner = LibraryName::new("test/owner".to_owned()).expect("name");
        let handle = acquired.handle();
        let bytes = acquired
            .owner_package_bytes(&owner)
            .expect("imported owner");
        let (_, dependency) = handle
            .fixture_package()
            .dependencies()
            .iter()
            .next()
            .expect("dependency package");
        let independent = fsl_package::emit(
            dependency,
            &fsl_package::EmitRequest::new(fsl_package_base::EmitLimits::fixture()),
        )
        .expect("independent emission");
        assert_eq!(bytes, independent.package().bytes());
        assert!(!bytes.is_empty());
        let clone = handle.clone();
        assert!(std::ptr::eq(
            bytes,
            clone.owner_package_bytes(&owner).expect("clone")
        ));
        let selection = handle
            .lookup_callable(
                &owner,
                &wire(dependency, "lib_fn"),
                fixture_bounds(),
                fixture_storage(),
            )
            .expect("imported callable");
        assert!(std::ptr::eq(
            bytes,
            handle
                .selection_owner_package_bytes(&selection)
                .expect("selection")
        ));
        let expected = bytes.to_vec();
        let (package, context, kept) = acquired.into_parts();
        drop((package, context));
        assert_eq!(kept.owner_package_bytes(&owner), Ok(expected.as_slice()));
    }

    #[trace("TC-1263", "FR-485-AC-17")]
    #[test]
    fn imported_owner_bytes_refuse_unknown_unit_and_foreign_acquisition() {
        let (dependencies, source) = owner_bytes_fixture();
        let acquired = acquire(&source, &dependencies);
        let other = acquire(&source, &dependencies);
        let handle = acquired.handle();
        let absent = LibraryName::new("test/absent".to_owned()).expect("name");
        assert_eq!(
            handle.owner_package_bytes(&absent),
            Err(ClosureOwnerRefusal::Unknown)
        );
        assert_eq!(
            handle.owner_package_bytes(handle.package_name()),
            Err(ClosureOwnerRefusal::OwnUnit)
        );
        let own = handle
            .lookup_callable(
                handle.package_name(),
                &wire(handle.fixture_package(), "own_fn"),
                fixture_bounds(),
                fixture_storage(),
            )
            .expect("own callable");
        assert_eq!(
            handle.selection_owner_package_bytes(&own),
            Err(ClosureOwnerRefusal::OwnUnit)
        );
        let foreign = other
            .handle()
            .lookup_callable(
                other.handle().package_name(),
                &wire(other.handle().fixture_package(), "own_fn"),
                fixture_bounds(),
                fixture_storage(),
            )
            .expect("other acquisition callable");
        assert_eq!(
            handle.selection_owner_package_bytes(&foreign),
            Err(ClosureOwnerRefusal::WrongAcquisition)
        );
    }

    #[trace("TC-1263", "FR-485-AC-13", "FR-485-AC-14")]
    #[test]
    fn nominal_declaration_views_are_acquisition_and_owner_bound() {
        let dependency = SuppliedLibrary {
            identity: "test/nominal".to_owned(),
            source: identity("nominal-lib"),
            path: "nominal-lib.native".to_owned(),
            bytes: format!(
                "{HEADER}record Imported {{ flag: Boolean; }}\nfunction imported using v(x: Imported): Boolean pure {{ true }}\n"
            )
            .into_bytes(),
        };
        let dependencies = DependencyInput::new([dependency]).expect("dependency");
        let source = format!(
            "{HEADER}import \"test/nominal\" as n;\nrecord OwnData {{ datum: Integer; }}\nfunction own_fn using v(x: OwnData): Boolean pure {{ true }}\n"
        );
        let acquired = acquire(&source, &dependencies);
        let handle = acquired.handle();
        let own_selection = handle
            .lookup_callable(
                handle.package_name(),
                &wire(handle.fixture_package(), "own_fn"),
                fixture_bounds(),
                fixture_storage(),
            )
            .expect("own callable");
        let own_id = handle
            .fixture_package()
            .checker_record()
            .semantic_graph()
            .nodes()
            .find(|node| {
                node.declaration()
                    .and_then(|name| name.last())
                    .is_some_and(|name| name.as_str() == "OwnData")
            })
            .map(|node| node.key().clone())
            .expect("own composite");
        assert!(handle
            .nominal_declaration(&own_selection, &own_id, fixture_bounds(), fixture_storage())
            .is_ok());

        let (dependency_id, dependency) = handle
            .fixture_package()
            .dependencies()
            .iter()
            .next()
            .expect("dependency package");
        let dependency_record = dependency_id.clone();
        let imported_node = dependency
            .checker_record()
            .semantic_graph()
            .nodes()
            .find(|node| {
                node.declaration()
                    .and_then(|name| name.last())
                    .is_some_and(|name| name.as_str() == "Imported")
            })
            .map(|node| node.key().clone())
            .expect("imported composite");
        assert_eq!(
            handle.nominal_declaration(
                &own_selection,
                &imported_node,
                fixture_bounds(),
                fixture_storage()
            ),
            Err(NominalDeclarationRefusal::Foreign(
                dependency_record.clone()
            ))
        );
        let imported_selection = handle
            .lookup_callable(
                &dependency_record,
                &wire(dependency, "imported"),
                fixture_bounds(),
                fixture_storage(),
            )
            .expect("imported callable selection");
        let imported_view = handle
            .nominal_declaration(
                &imported_selection,
                &imported_node,
                fixture_bounds(),
                fixture_storage(),
            )
            .expect("imported owner's declaration");
        assert_eq!(imported_view.package_name(), &dependency_record);
        assert_ne!(imported_view.package_name(), handle.package_name());

        let function_node = wire(handle.fixture_package(), "own_fn");
        assert_eq!(
            handle.nominal_declaration(
                &own_selection,
                &function_node,
                fixture_bounds(),
                fixture_storage()
            ),
            Err(NominalDeclarationRefusal::WrongKind)
        );
        assert_eq!(
            handle.nominal_declaration(
                &own_selection,
                &crate::fixture_node(0xA5),
                fixture_bounds(),
                fixture_storage()
            ),
            Err(NominalDeclarationRefusal::Unknown)
        );
        let other_acquisition = acquire(&source, &dependencies);
        assert_eq!(
            other_acquisition.handle().nominal_declaration(
                &own_selection,
                &own_id,
                fixture_bounds(),
                fixture_storage()
            ),
            Err(NominalDeclarationRefusal::WrongAcquisition)
        );
    }

    #[trace("TC-1263", "FR-485-AC-14")]
    #[test]
    fn nominal_declaration_rejects_inconsistent_checked_form() {
        assert_eq!(
            nominal_declaration_form(
                filament_checked::model::type_node::CompositeForm::Union,
                &CompositeShape::Record(vec![]),
            ),
            Err(NominalDeclarationRefusal::Inconsistent)
        );
        assert_eq!(
            nominal_declaration_form(
                filament_checked::model::type_node::CompositeForm::Record,
                &CompositeShape::Tuple(vec![]),
            ),
            Err(NominalDeclarationRefusal::Inconsistent)
        );
        assert_eq!(
            nominal_declaration_form(
                filament_checked::model::type_node::CompositeForm::Tuple,
                &CompositeShape::Union(vec![]),
            ),
            Err(NominalDeclarationRefusal::Inconsistent)
        );
    }
}

#[cfg(test)]
mod division_tests;
