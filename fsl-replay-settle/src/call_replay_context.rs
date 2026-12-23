// SPDX-License-Identifier: AGPL-3.0-or-later
//! The facade's same-run plugin replay context (FR-404): run one call as
//! [`run_with_requirements`](fsl_replay_spine::spine::call_requirements::run_with_requirements) does and return,
//! from that same compile, a [`CallReplayContext`] bound to the run.
//!
//! The context wraps a [`PluginReplayContext`] built from the run's own
//! units and limits, and names an item by the run's token and a member's
//! request index. A consumer reaches the entry
//! and the context through the `fsl_replay` root and never names
//! [`fsl_replay_spine::spine`] (FR-060 T12-A).

use filament_exact::Stop;
use filament_semantic_value::value_path::ObservationIdentity;
use fsl_foundation::bound::ProofBound;
use fsl_foundation::exec::Exec;
use fsl_foundation::{BackendId, RequestIndex};
use fsl_replay_base::identity::PackageIdExt as _;
use fsl_replay_spine::spine::call_requirements::CallRequirementsExt as _;
use fsl_semantics::library::LibraryName;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use ix_trace_rs::implements;
use std::num::NonZeroU64;
use std::sync::atomic::{AtomicU64, Ordering};

use crate::settle::plugin_replay::{
    PluginReplayContext, PluginReplayInvocation, PluginReplayRefusal, ReplayRunToken,
};
use fsl_replay_base::identity::PackageId;
use fsl_replay_base::limits::CallerLimits;
use fsl_replay_base::witness::CanonicalAssignment;
use fsl_replay_certificate_check::request::decoder::ReplayRequestWire;
use fsl_replay_engine::spine::run_reading;
use fsl_replay_spine::spine::call::{Call, CallOutcome, RunRefusal, RunRequest};
use fsl_replay_spine::spine::call_requirements::{
    associate, package_name_of, CallRequirement, CallRequirements,
};
use fsl_replay_spine::spine::compile::CompileUnit;
use fsl_replay_spine::spine::DependencyInput;

/// Monotonic token issuer. It never wraps or reissues a token: the token
/// domain is the counter's own, and is exhausted at its last value.
struct RunTokenAllocator {
    issued: AtomicU64,
}

impl RunTokenAllocator {
    /// An issuer whose next token follows `issued`.
    const fn after(issued: u64) -> Self {
        Self {
            issued: AtomicU64::new(issued),
        }
    }

    #[implements("FR-404-AC-10", "FR-404-AC-11")]
    fn next(&self) -> Option<ReplayRunToken> {
        self.issued
            .try_update(Ordering::Relaxed, Ordering::Relaxed, |issued| {
                issued.checked_add(1)
            })
            .ok()
            .and_then(|issued| issued.checked_add(1))
            .and_then(NonZeroU64::new)
            .map(ReplayRunToken::from_issued)
    }
}

static PROCESS_RUN_TOKEN_ALLOCATOR: RunTokenAllocator = RunTokenAllocator::after(0);

/// The plugin replay context of one run (FR-404): it builds a replay request
/// only for an item keyed by its own run token and call member. It has no public constructor, no
/// public field and no way to reach the wrapped [`PluginReplayContext`], so a
/// consumer obtains one only from [`run_with_replay_context`] (FR-404-AC-9).
/// None of these compiles:
///
/// ```compile_fail
/// let _ = fsl_replay_settle::call_replay_context::CallReplayContext { context: todo!(), members: todo!(), package_id: todo!(), run_token: todo!() };
/// ```
///
/// ```compile_fail
/// let _ = fsl_replay_settle::call_replay_context::CallReplayContext::new();
/// ```
///
/// ```compile_fail
/// let _ = fsl_replay_settle::call_replay_context::CallReplayContext::default();
/// ```
///
/// ```compile_fail
/// let _ = serde_json::from_str::<fsl_replay_settle::call_replay_context::CallReplayContext>("{}");
/// ```
///
/// ```compile_fail
/// let _ = fsl_replay_settle::settle::plugin_replay::ReplayRunToken(std::num::NonZeroU64::new(1).unwrap());
/// ```
///
/// ```compile_fail
/// let _ = fsl_replay_settle::settle::plugin_replay::ReplayRunToken::new();
/// ```
///
/// ```compile_fail
/// let _ = fsl_replay_settle::settle::plugin_replay::ReplayRunToken::default();
/// ```
///
/// ```compile_fail
/// let _: fsl_replay_settle::settle::plugin_replay::ReplayRunToken = serde_json::from_str("{}").unwrap();
/// ```
///
/// ```compile_fail
/// fn unbound(context: fsl_replay_settle::call_replay_context::CallReplayContext) {
///     let _: &fsl_replay_certificate_check::proof_result::plugin_read::PluginReplayContext = &*context;
/// }
/// ```
///
/// ```compile_fail
/// fn unbound(context: fsl_replay_settle::call_replay_context::CallReplayContext) {
///     let _: &fsl_replay_certificate_check::proof_result::plugin_read::PluginReplayContext = context.as_ref();
/// }
/// ```
#[derive(Clone, Debug)]
pub struct CallReplayContext {
    package_id: PackageId,
    run_token: ReplayRunToken,
    context: PluginReplayContext,
    members: Vec<CallRequirement>,
}

impl CallReplayContext {
    /// The checked package's identity and document-type contract version.
    #[implements("FR-404-AC-1", "FR-404-AC-5")]
    pub fn package_id(&self) -> PackageId {
        self.package_id.clone()
    }

    /// The opaque token that binds replay pairing keys to this run.
    #[implements("FR-404-AC-5", "FR-404-AC-10")]
    pub fn run_token(&self) -> ReplayRunToken {
        self.run_token
    }

    /// The `ReplayRequestWire` for the item keyed by this run's token and
    /// `request_index`: FR-290's [`PluginReplayContext::request`] at the member's
    /// occurrence key.
    ///
    /// # Errors
    ///
    /// The first [`PluginReplayRefusal`], in this order: `ForeignRun` when
    /// `run_token` differs; `NotACallItem` when `request_index` is no member's;
    /// then FR-290's `NotReplayable`, `UnresolvedDependency`,
    /// `DuplicateBoundKey` and `Fault`.
    #[implements(
        "FR-404-AC-2",
        "FR-404-AC-4",
        "FR-404-AC-5",
        "FR-404-AC-7",
        "FR-404-AC-10"
    )]
    pub fn request(
        &self,
        run_token: ReplayRunToken,
        request_index: RequestIndex,
        proof_bounds: &[ProofBound],
        plugin: &BackendId,
        assignments: Vec<CanonicalAssignment>,
        exec: &Exec<'_>,
    ) -> Result<ReplayRequestWire, PluginReplayRefusal> {
        if run_token != self.run_token {
            return Err(PluginReplayRefusal::ForeignRun {
                received: run_token,
                run: self.run_token,
            });
        }
        let member = self
            .members
            .iter()
            .find(|member| member.request_index() == request_index)
            .ok_or(PluginReplayRefusal::NotACallItem { request_index })?;
        self.context
            .request(member.occurrence(), proof_bounds, plugin, assignments, exec)
    }
}

/// What [`run_with_replay_context`] returns: `run`'s outcome, the selected call's [`CallRequirements`] and the run's
/// [`CallReplayContext`], all from one compile.
#[derive(Debug)]
pub struct RunWithReplayContext {
    package_name: LibraryName,
    package_id: PackageId,
    outcome: CallOutcome,
    requirements: CallRequirements,
    context: CallReplayContext,
}

impl RunWithReplayContext {
    /// The compiled package's library name: the identity of the source unit
    /// the run compiled.
    pub fn package_name(&self) -> &LibraryName {
        &self.package_name
    }

    /// The checked package's identity and document-type contract version.
    #[implements("FR-404-AC-1", "FR-404-AC-5")]
    pub fn package_id(&self) -> PackageId {
        self.package_id.clone()
    }

    /// The call's outcome, as `run` returns it for the same inputs.
    pub fn outcome(&self) -> &CallOutcome {
        &self.outcome
    }

    /// The selected call's requirement items.
    pub fn requirements(&self) -> &CallRequirements {
        &self.requirements
    }

    /// The run's replay context.
    pub fn context(&self) -> &CallReplayContext {
        &self.context
    }

    /// The outcome, the requirement items and the context.
    pub fn into_parts(self) -> (CallOutcome, CallRequirements, CallReplayContext) {
        (self.outcome, self.requirements, self.context)
    }
}

/// What one [`run_with_replay_context`] reads: the run's inputs (FR-100) and
/// what its replay context copies into each request it builds.
pub struct ReplayContextRun<'a> {
    /// The program.
    pub unit: CompileUnit<'a>,
    /// The admitted domain packages.
    pub packages: &'a fsl_semantics::model::intake::ModelPackageInput,
    /// The supplied library dependencies.
    pub dependencies: &'a DependencyInput,
    /// The run's `SpineLimits` are `limits.spine`; the context copies the
    /// rest into each request it builds.
    pub limits: CallerLimits,
    /// The source invocation document.
    pub source_invocation: filament_semantic_value::value_path::InvocationDocumentRef,
    /// The invocation document.
    pub invocation: filament_semantic_value::value_path::InvocationDocumentRef,
    /// The selected observation.
    pub observation: ObservationIdentity,
    /// The source documents the requests carry.
    pub source_documents: Vec<Vec<u8>>,
    /// The call.
    pub call: &'a Call,
    /// The call's object context.
    pub objects: &'a ObjectEnvironment,
    /// The run's route context: its bounds carry the cancel handle, and the
    /// call's argument copies are reserved from its storage.
    pub exec: &'a Exec<'a>,
}

/// [`run_with_requirements`](fsl_replay_spine::spine::call_requirements::run_with_requirements) that also returns
/// the run's [`CallReplayContext`] (FR-404). The source compiles once; the
/// outcome, members and context come from that compile. The
/// run's `SpineLimits` are `limits.spine`; the context copies the rest of
/// `limits` into each request it builds.
///
/// The refusals are `run_with_requirements`' for `limits.spine`, and a
/// refusal returns no context and no members.
#[implements(
    "FR-404-AC-1",
    "FR-404-AC-2",
    "FR-404-AC-3",
    "FR-404-AC-5",
    "FR-404-AC-6",
    "FR-404-AC-8",
    "FR-404-AC-10",
    "FR-404-AC-11"
)]
pub fn run_with_replay_context(
    request: ReplayContextRun<'_>,
) -> Result<RunWithReplayContext, Box<RunRefusal>> {
    package_name_of(&request.unit.package_name)?;
    run_with_replay_context_using_allocator(&PROCESS_RUN_TOKEN_ALLOCATOR, request)
}

#[implements("FR-404-AC-1", "FR-404-AC-2", "FR-404-AC-11")]
fn run_with_replay_context_using_allocator(
    allocator: &RunTokenAllocator,
    request: ReplayContextRun<'_>,
) -> Result<RunWithReplayContext, Box<RunRefusal>> {
    let ReplayContextRun {
        unit,
        packages,
        dependencies,
        limits,
        source_invocation,
        invocation,
        observation,
        source_documents,
        call,
        objects,
        exec,
    } = request;
    let run_token = allocator
        .next()
        .ok_or_else(|| Box::new(RunRefusal::RunTokenExhausted))?;
    let (outcome, (members, context, package_id)) = run_reading(
        RunRequest::new(
            unit,
            packages,
            dependencies,
            limits.spine,
            call,
            objects,
            exec.bounds().cancel(),
        ),
        move |checked, emitted, models| {
            let graph = checked.package().checker_record();
            let members = associate(graph.requirements(), graph, &call.function)
                .map_err(|fault| Box::new(RunRefusal::Fault(fault)))?;
            let package_id = PackageId::from_checked_package(checked.package());
            let context = PluginReplayContext::new(
                checked,
                emitted,
                models,
                limits,
                PluginReplayInvocation::new(
                    source_invocation,
                    invocation,
                    observation,
                    source_documents,
                ),
                exec,
            )
            .map_err(|stop| requirements_stop(exec, stop))?;
            Ok((members, context, package_id))
        },
    )?;
    let package_name = package_name_of(package_id.identity())?;
    Ok(RunWithReplayContext {
        package_name,
        package_id: package_id.clone(),
        outcome: outcome.outcome,
        requirements: CallRequirements::new(call, members.clone(), exec)
            .map_err(|stop| requirements_stop(exec, stop))?,
        context: CallReplayContext {
            package_id,
            run_token,
            context,
            members,
        },
    })
}

/// A kernel stop building the run's call requirements or replay context: a
/// cancellation is carried as one, every other stop as its record.
fn requirements_stop(exec: &Exec<'_>, stop: Stop) -> Box<RunRefusal> {
    Box::new(match stop {
        Stop::Cancelled { cause } => RunRefusal::Cancelled(cause),
        other => match exec.stop_record(other) {
            Ok(record) => RunRefusal::Stopped(record),
            Err(fsl_foundation::stop_record::NotAStop(stop)) => RunRefusal::KernelStop(stop),
        },
    })
}

#[cfg(test)]
mod tests {
    use filament_exact::{Cancel, Integer, NodeKey, Value};
    use filament_semantic_value::bound::DomainKey;
    use filament_semantic_value::provenance::OccurrenceKey;
    use fsl_foundation::bound::DomainKind;
    use fsl_foundation::bound::FiniteBound;
    use fsl_foundation::SourceIdentity;
    use std::collections::BTreeMap;

    use super::*;
    use crate::settle::plugin::record_plugin_replay;
    use fsl_foundation::SettingLimits;
    use fsl_replay_base::bounds::ReplayLimits;
    use fsl_replay_base::proof_result::TerminalValue;
    use fsl_replay_base::witness::WitnessValue;
    use fsl_replay_spine::spine::call_site::value_identity::callable_parameter_keys;
    use fsl_replay_spine::spine::{self, ParseRequest};
    use ix_trace_rs::trace;

    const SOURCE: &str = "language \"ix:native\" edition \"1-draft\";\n\
        profile v = \"filament.value.complete/v1\";\n\
        function p using v(x: Int[0, 9]): Boolean pure { x > 3 }\n\
        function q using v(x: Int[0, 9]): Integer pure { x + 1 }\n";

    fn plugin() -> BackendId {
        BackendId::new("acme")
    }

    fn run(source: &str, limits: CallerLimits) -> RunWithReplayContext {
        let fixture = fsl_replay_base::test_support::FixtureContext::new();
        let call = Call {
            clocks: Default::default(),
            wire_arguments: Vec::new(),
            canonical_values: false,
            snapshot: None,
            function: "q".to_owned(),
            arguments: vec![fsl_replay_spine::spine::call::CallArgument {
                parameter: "x".to_owned(),
                value: Value::Integer(Integer::from(3_i64)),
            }],
            accounting: *fixture.bounds().limits(),
            storage: filament_eval::StorageLimits::default(),
            supplied: filament_semantic_value::supplied_stop::SuppliedLimits::default(),
            backend: filament_eval::ExecutionBackendChoice::Interpreter,
            live_occurrences: fsl_replay_spine::spine::DEFAULT_LIVE_OCCURRENCES,
        };
        let source_invocation = fsl_replay_base::test_support::test_invocation_ref();
        let invocation = fsl_replay_base::test_support::test_invocation_ref();
        let observation = ObservationIdentity {
            authority: "fixture".to_owned(),
            identity: "selected-observation".to_owned(),
        };
        let source_documents = fsl_replay_base::test_support::function_source_documents(
            &source_invocation,
            &observation,
        );
        let exec = fixture.exec();
        run_with_replay_context(crate::call_replay_context::ReplayContextRun {
            unit: fsl_replay_spine::spine::compile::CompileUnit {
                source: SourceIdentity::new("a", "u"),
                package_name: "fixture".to_owned(),
                path: "unit.native",
                bytes: source.as_bytes(),
            },
            packages: &fsl_semantics::model::intake::ModelPackageInput::new(),
            dependencies: &DependencyInput::default(),
            limits,
            source_invocation,
            invocation,
            observation,
            source_documents,
            call: &call,
            objects: &ObjectEnvironment::default(),
            exec: &exec,
        })
        .expect("the call runs")
    }

    fn run_with_replay_context_kernel(
        source: &str,
        limits: CallerLimits,
        call: &Call,
    ) -> RunWithReplayContext {
        use filament_semantic_value::checking::CheckMode;

        let identity = SourceIdentity::new("agent-ix", "test:lifecycle");
        let fixture = fsl_replay_base::test_support::FixtureContext::new();
        let packages = fsl_model_intake::package_input([], fixture.bounds(), fixture.storage())
            .expect("no model packages");
        let dependencies = DependencyInput::default();
        let function_modes = BTreeMap::new();
        let modes = crate::composition_fixture::ComposeModes {
            check_mode: Some(CheckMode::Kernel),
            function_modes: &function_modes,
        };
        let composed = crate::composition_fixture::compose_in_mode(
            identity,
            "unit.native",
            source.as_bytes(),
            &packages,
            &dependencies,
            limits.spine,
            modes,
        )
        .expect("composes under Kernel");
        let checked = &composed.checked;
        let models = &composed.models;
        let emitted = &composed.emitted_unit;
        let execution_fixture =
            fsl_replay_base::test_support::FixtureContext::new().with_limits(call.accounting);
        let mut eval = fsl_eval::context::EvalContext::route_root(
            execution_fixture.bounds(),
            call.storage,
            fsl_eval::context::StorageSettings {
                builder: "storage.builder_bytes",
                pending: "storage.pending_bytes",
            },
        );
        let outcome = fsl_replay_spine::spine::call::run_compiled(
            checked,
            models,
            call,
            emitted,
            &ObjectEnvironment::default(),
            &fsl_eval::execution::SuppliedBackends::default(),
            &fsl_eval::execution::PrepareLimits::default(),
            &mut eval,
        )
        .expect("the call runs")
        .outcome;
        let library_name = package_name_of("fixture").expect("library name");
        let members = fsl_replay_spine::spine::call_requirements::associate(
            checked.package().checker_record().requirements(),
            checked.package().checker_record(),
            &call.function,
        )
        .expect("requirements associate with the call");
        let source_invocation = fsl_replay_base::test_support::test_invocation_ref();
        let invocation = fsl_replay_base::test_support::test_invocation_ref();
        let observation = ObservationIdentity {
            authority: "fixture".to_owned(),
            identity: "selected-observation".to_owned(),
        };
        let source_documents = fsl_replay_base::test_support::function_source_documents(
            &source_invocation,
            &observation,
        );
        let route_exec = fixture.exec();
        let context = PluginReplayContext::new(
            checked,
            emitted,
            models,
            limits,
            PluginReplayInvocation::new(
                source_invocation,
                invocation,
                observation,
                source_documents,
            ),
            &route_exec,
        )
        .expect("plugin context fits its execution bounds");
        let package_id = PackageId::from_checked_package(&composed.package);
        let run_token = PROCESS_RUN_TOKEN_ALLOCATOR
            .next()
            .expect("test process token space remains available");
        RunWithReplayContext {
            package_name: library_name,
            package_id: package_id.clone(),
            outcome,
            requirements: CallRequirements::new(call, members.clone(), &route_exec)
                .expect("call requirements fit their execution bounds"),
            context: CallReplayContext {
                package_id,
                run_token,
                context,
                members,
            },
        }
    }

    /// `p`'s declaration occurrence and its parameter's node, read through
    /// a separate compile of `source`.
    fn declaration(source: &str, function: &str) -> (OccurrenceKey, Vec<NodeKey>) {
        declaration_for(source, function, SourceIdentity::new("a", "u"))
    }

    fn declaration_for(
        source: &str,
        function: &str,
        identity: SourceIdentity,
    ) -> (OccurrenceKey, Vec<NodeKey>) {
        let limits = CallerLimits::default().spine;
        let fixture = fsl_replay_base::test_support::FixtureContext::new();
        let parsed = spine::parse(
            &ParseRequest {
                source: &identity,
                path: "unit.native",
                bytes: source.as_bytes(),
            },
            limits.source,
            fixture.bounds().cancel(),
        )
        .expect("parses")
        .into_value();
        let models = spine::select(
            &parsed,
            &fsl_semantics::model::intake::ModelPackageInput::new(),
            limits.model,
            fixture.bounds(),
            fixture.storage(),
        )
        .expect("selects")
        .into_value();
        let checked = fsl_replay_engine::spine::check(
            &parsed,
            fsl_replay_spine::spine::UnitCheckOptions::new(
                "fixture".to_owned(),
                &models,
                &DependencyInput::default(),
                limits,
                fixture.bounds(),
                fixture.storage(),
            ),
        )
        .expect("checks")
        .into_value();
        let callable = checked
            .package()
            .checked()
            .functions()
            .callable(function)
            .expect("declared");
        let parameters =
            callable_parameter_keys(checked.package(), &callable).expect("a function node");
        (
            OccurrenceKey::new(
                callable.identity().clone(),
                fsl_replay_base::test_support::fixture_origin("declaration", 0),
            ),
            parameters,
        )
    }

    fn kernel_declaration_for(
        source: &str,
        function: &str,
        identity: SourceIdentity,
    ) -> (OccurrenceKey, Vec<NodeKey>) {
        use filament_semantic_value::checking::CheckMode;

        let limits = CallerLimits::default().spine;
        let fixture = fsl_replay_base::test_support::FixtureContext::new();
        let packages = fsl_model_intake::package_input([], fixture.bounds(), fixture.storage())
            .expect("no model packages");
        let dependencies = DependencyInput::default();
        let function_modes = BTreeMap::new();
        let composed = crate::composition_fixture::compose_in_mode(
            identity,
            "unit.native",
            source.as_bytes(),
            &packages,
            &dependencies,
            limits,
            crate::composition_fixture::ComposeModes {
                check_mode: Some(CheckMode::Kernel),
                function_modes: &function_modes,
            },
        )
        .expect("the unit composes under Kernel");
        let callable = composed
            .checked
            .package()
            .checked()
            .functions()
            .callable(function)
            .expect("declared");
        let parameters = callable_parameter_keys(composed.checked.package(), &callable)
            .expect("a function node");
        (
            OccurrenceKey::new(
                callable.identity().clone(),
                fsl_replay_base::test_support::fixture_origin("declaration", 0),
            ),
            parameters,
        )
    }

    fn bound_at(node: NodeKey) -> ProofBound {
        let fixture = fsl_replay_base::test_support::FixtureContext::new();
        ProofBound::new(
            DomainKey::Node { node, path: vec![] },
            Some(DomainKind::Integer),
            FiniteBound::integer_range(
                Integer::from(0_i64),
                Integer::from(9_i64),
                fixture.bounds(),
                fixture.storage(),
            )
            .unwrap(),
        )
        .unwrap()
    }

    fn input(parameter: NodeKey, x: i128) -> Vec<CanonicalAssignment> {
        vec![CanonicalAssignment {
            parameter,
            value: WitnessValue::Integer(x),
        }]
    }

    /// The issuer refuses exhaustion without wrapping or reissuing, and the
    /// entry checks it before parsing the supplied source.
    #[trace("TC-1173", "FR-404-AC-11")]
    #[test]
    fn an_exhausted_token_issuer_refuses_before_compile() {
        let allocator = RunTokenAllocator::after(u64::MAX - 1);
        let issued = allocator.next().expect("the issuer has one token left");
        assert!(allocator.next().is_none(), "the issuer is exhausted");

        let call = Call {
            clocks: Default::default(),
            wire_arguments: Vec::new(),
            canonical_values: false,
            snapshot: None,
            function: "missing".to_owned(),
            arguments: Vec::new(),
            accounting: fsl_replay_base::test_support::scalar_limits(),
            storage: filament_eval::StorageLimits::default(),
            supplied: filament_semantic_value::supplied_stop::SuppliedLimits::default(),
            backend: filament_eval::ExecutionBackendChoice::Interpreter,
            live_occurrences: fsl_replay_spine::spine::DEFAULT_LIVE_OCCURRENCES,
        };
        let source_invocation = fsl_replay_base::test_support::test_invocation_ref();
        let invocation = fsl_replay_base::test_support::test_invocation_ref();
        let observation = ObservationIdentity {
            authority: "fixture".to_owned(),
            identity: "selected-observation".to_owned(),
        };
        let source_documents = fsl_replay_base::test_support::function_source_documents(
            &source_invocation,
            &observation,
        );
        let refusal = run_with_replay_context_using_allocator(
            &allocator,
            crate::call_replay_context::ReplayContextRun {
                unit: fsl_replay_spine::spine::compile::CompileUnit {
                    source: SourceIdentity::new("a", "u"),
                    package_name: "fixture".to_owned(),
                    path: "unit.native",
                    bytes: b"this is not valid source",
                },
                packages: &fsl_semantics::model::intake::ModelPackageInput::new(),
                dependencies: &DependencyInput::default(),
                limits: CallerLimits::default(),
                source_invocation,
                invocation,
                observation,
                source_documents,
                call: &call,
                objects: &ObjectEnvironment::default(),
                exec: &fsl_replay_base::test_support::FixtureContext::new().exec(),
            },
        )
        .expect_err("exhaustion refuses before parsing or selecting the missing function");
        assert!(matches!(*refusal, RunRefusal::RunTokenExhausted));
        assert_eq!(refusal.stage(), Some("call"));
        assert_eq!(refusal.code().as_str(), "run-token-exhausted");
        assert_eq!(
            refusal.category(),
            filament_semantic_value::catalog::Category::Refusal
        );
        assert!(refusal.details().is_none(), "the refusal has no payload");
        assert_eq!(issued, ReplayRunToken::from_issued(NonZeroU64::MAX));
    }

    /// A member's request carries the run's source and limits (FR-404-AC-6), and replays and settles.
    #[trace("TC-1173", "FR-404-AC-6", "FR-255-AC-24")]
    #[test]
    fn a_member_request_carries_the_run_and_replays() {
        let limits =
            CallerLimits::from_operands(["s1.tokens=200000", "library.definitions=9000"]).unwrap();
        let result = run(SOURCE, limits);
        let (_, parameters) = declaration(SOURCE, "q");
        let parameter = parameters[0].clone();
        let member = result.requirements().members()[0].clone();
        let key = member.occurrence().clone();
        let context = result.into_parts().2;
        let bounds = [bound_at(parameter.clone())];
        let wire = context
            .request(
                context.run_token(),
                member.request_index(),
                &bounds,
                &plugin(),
                input(parameter, 9),
                &fsl_replay_base::test_support::FixtureContext::new().exec(),
            )
            .expect("an application item");
        assert_eq!(wire.replay_target.occurrence_key.as_ref(), Some(&key));
        assert_eq!(wire.byte_provision[0].2, SOURCE.as_bytes());
        assert_eq!(wire.stage_limits["s1.tokens"], 200_000);
        assert_eq!(wire.stage_limits["library.definitions"], 9000);
        assert!(!wire
            .stage_limits
            .contains_key("certificate_check.max_certificate_bytes"));
        for (setting, bound) in CallerLimits::default().bounds() {
            let name = setting.name();
            if !matches!(
                name,
                "s1.tokens" | "library.definitions" | "replay.input_bytes" | "format.output_bytes"
            ) {
                // Use the same literal oracle as the plugin request test,
                // independent of the replay setting predicate.
                // Compile-request settings the replay wire refuses (FR-255).
                let refused = [
                    "output.projected_nodes",
                    "storage.checker_bytes",
                    "storage.cache_bytes",
                    "storage.session_bytes",
                    "storage.builder_bytes",
                ];
                let expected = (!crate::request_fixture::REPLAY_WIRE_OMITTED_STAGE_LIMIT_NAMES
                    .contains(&name)
                    && !refused.contains(&name))
                .then_some(&bound);
                assert_eq!(wire.stage_limits.get(name), expected, "{name}");
            }
        }
        let replayed =
            crate::replay_packages::replay_with_fixture_packages(wire, ReplayLimits::default());
        let settled = record_plugin_replay(RequestIndex::new(0), plugin(), replayed)
            .expect("the replay reaches its parity result");
        assert!(matches!(
            settled.value(),
            TerminalValue::Inconclusive(
                fsl_replay_base::proof_result::InconclusiveCause::ReplayParity(_)
            )
        ));
        assert_eq!(settled.backend(), Some(&plugin()));
    }

    /// The member's `obligation_identity` is the `process-provider` identity
    /// of its node, occurrence and proof bounds (FR-404-AC-3), and its
    /// replay finds the application undefined.
    #[trace("TC-1173", "FR-404-AC-3")]
    #[test]
    fn a_member_request_carries_the_process_provider_identity() {
        let source = "language \"ix:native\" edition \"1-draft\";\n\
            profile v = \"filament.value.complete/v1\";\n\
            profile Complete = \"filament.protocol.finite-global/v1\";\n\
            function r using v(x: Int[0, 9]): Integer pure { 10 mod x }\n"
            .to_owned();
        let call = Call {
            clocks: Default::default(),
            wire_arguments: Vec::new(),
            canonical_values: false,
            snapshot: None,
            function: "r".to_owned(),
            arguments: vec![fsl_replay_spine::spine::call::CallArgument {
                parameter: "x".to_owned(),
                value: Value::Integer(Integer::from(0_i64)),
            }],
            accounting: fsl_replay_base::test_support::scalar_limits(),
            storage: filament_eval::StorageLimits::default(),
            supplied: filament_semantic_value::supplied_stop::SuppliedLimits::default(),
            backend: filament_eval::ExecutionBackendChoice::Interpreter,
            live_occurrences: fsl_replay_spine::spine::DEFAULT_LIVE_OCCURRENCES,
        };
        let result = run_with_replay_context_kernel(&source, CallerLimits::default(), &call);
        assert!(matches!(result.outcome(), CallOutcome::Undefined { .. }));
        let (_, parameters) = kernel_declaration_for(
            &source,
            "r",
            SourceIdentity::new("agent-ix", "test:lifecycle"),
        );
        let member = result.requirements().members()[0].clone();
        let bounds = [bound_at(parameters[0].clone())];
        let wire = result
            .context()
            .request(
                result.context().run_token(),
                member.request_index(),
                &bounds,
                &plugin(),
                input(parameters[0].clone(), 0),
                &fsl_replay_base::test_support::FixtureContext::new().exec(),
            )
            .expect("an application item");
        let fixture = fsl_replay_base::test_support::FixtureContext::new();
        let copied_bounds = bounds
            .iter()
            .map(|bound| {
                bound
                    .checked_copy(fixture.bounds(), fixture.storage())
                    .expect("fixture proof bound copy is admissible")
            })
            .collect();
        let expected = fsl_replay_engine::execute::process_provider_obligation(
            member.occurrence().node(),
            member.occurrence().origin(),
            fsl_replay_engine::execute::BoundEntries::new(
                copied_bounds,
                fixture.bounds(),
                fixture.storage(),
            )
            .unwrap(),
        )
        .unwrap();
        assert_eq!(wire.obligation_identity, expected);
        let replayed =
            crate::replay_packages::replay_with_fixture_packages(wire, ReplayLimits::default());
        let refuted = record_plugin_replay(RequestIndex::new(0), plugin(), replayed)
            .expect("the replay reaches its refutation");
        assert!(matches!(refuted.value(), TerminalValue::Refuted));
        assert_eq!(refuted.backend(), Some(&plugin()));
    }

    fn kernel_member_request(
        source: &str,
        result: &RunWithReplayContext,
        function: &str,
        x: i128,
    ) -> ReplayRequestWire {
        let identity = SourceIdentity::new("agent-ix", "test:lifecycle");
        let (_, parameters) = kernel_declaration_for(source, function, identity.clone());
        let parameter = parameters[0].clone();
        let bounds = [bound_at(parameter.clone())];
        let member = &result.requirements().members()[0];
        let ours = result
            .context()
            .request(
                result.context().run_token(),
                member.request_index(),
                &bounds,
                &plugin(),
                input(parameter.clone(), x),
                &fsl_replay_base::test_support::FixtureContext::new().exec(),
            )
            .expect("a member is an application item");
        let fixture = fsl_replay_base::test_support::FixtureContext::new();
        let packages =
            fsl_model_intake::package_input([], fixture.bounds(), fixture.storage()).unwrap();
        let function_modes = BTreeMap::new();
        let composed = crate::composition_fixture::compose_in_mode(
            identity,
            "unit.native",
            source.as_bytes(),
            &packages,
            &DependencyInput::default(),
            CallerLimits::default().spine,
            crate::composition_fixture::ComposeModes {
                check_mode: Some(filament_semantic_value::checking::CheckMode::Kernel),
                function_modes: &function_modes,
            },
        )
        .expect("the oracle compiles independently under Kernel");
        let source_invocation = fsl_replay_base::test_support::test_invocation_ref();
        let invocation = fsl_replay_base::test_support::test_invocation_ref();
        let observation = ObservationIdentity {
            authority: "fixture".to_owned(),
            identity: "selected-observation".to_owned(),
        };
        let source_documents = fsl_replay_base::test_support::function_source_documents(
            &source_invocation,
            &observation,
        );
        let oracle_exec = fixture.exec();
        let oracle = PluginReplayContext::new(
            &composed.checked,
            &composed.emitted_unit,
            &composed.models,
            CallerLimits::default(),
            PluginReplayInvocation::new(
                source_invocation,
                invocation,
                observation,
                source_documents,
            ),
            &oracle_exec,
        )
        .expect("oracle replay context fits its execution bounds");
        let theirs = oracle
            .request(
                member.occurrence(),
                &bounds,
                &plugin(),
                input(parameter, x),
                &fsl_replay_base::test_support::FixtureContext::new().exec(),
            )
            .expect("the oracle builds the member request");
        assert_eq!(ours.package, theirs.package);
        assert_eq!(ours.obligation_identity, theirs.obligation_identity);
        assert_eq!(ours.replay_target, theirs.replay_target);
        assert_eq!(ours.dependencies, theirs.dependencies);
        assert_eq!(ours.backend, theirs.backend);
        assert_eq!(ours.stage_limits, theirs.stage_limits);
        assert_eq!(ours.byte_provision, theirs.byte_provision);
        assert_eq!(ours.declared_domains.len(), theirs.declared_domains.len());
        for (a, b) in ours.declared_domains.iter().zip(&theirs.declared_domains) {
            assert_eq!(format!("{a:?}"), format!("{b:?}"));
        }
        match (ours.source.as_ref(), theirs.source.as_ref()) {
            (
                fsl_replay_base::result::ReplaySource::Input(ours),
                fsl_replay_base::result::ReplaySource::Input(theirs),
            ) => {
                assert_eq!(ours.len(), theirs.len());
                for (ours, theirs) in ours.iter().zip(theirs) {
                    assert_eq!(ours.parameter, theirs.parameter);
                    match (&ours.value, &theirs.value) {
                        (WitnessValue::Integer(ours), WitnessValue::Integer(theirs)) => {
                            assert_eq!(ours, theirs);
                            assert_eq!(*ours, x);
                        }
                        _ => panic!("both requests preserve the integer input fixture"),
                    }
                }
            }
            _ => panic!("both requests preserve the canonical input source"),
        }
        assert_eq!(ours.profile_selections, theirs.profile_selections);
        assert_eq!(ours.state_environment, theirs.state_environment);
        assert_eq!(ours.supplied_limits, theirs.supplied_limits);
        assert_eq!(ours.object_environment, theirs.object_environment);
        assert_eq!(
            serde_json::from_slice::<serde_json::Value>(composed.emitted.bytes()).unwrap()["name"],
            result.package_name().as_str()
        );
        assert_eq!(
            ours.replay_target
                .members
                .function
                .as_ref()
                .map(fsl_foundation::QualifiedName::render_double_colon),
            Some(function.to_owned())
        );
        assert_eq!(
            ours.replay_target.occurrence_key.as_ref(),
            Some(member.occurrence())
        );
        ours
    }

    /// Runtime coverage of RK uses genuine Kernel preparation and the shared coordinator.
    #[trace("TC-1173", "FR-404-AC-3")]
    #[test]
    fn an_undefined_calls_member_refutes_and_an_incomplete_calls_request_is_unchanged() {
        let source = format!(
            "{SOURCE}function r using v(x: Int[0, 9]): Integer pure {{ 10 mod x }}\n\
            function s using v(x: Int[0, 9]): Integer pure {{ x + 65535 }}\n"
        );
        let call = |function: &str, x: i64| Call {
            clocks: Default::default(),
            wire_arguments: Vec::new(),
            canonical_values: false,
            snapshot: None,
            function: function.to_owned(),
            arguments: vec![fsl_replay_spine::spine::call::CallArgument {
                parameter: "x".to_owned(),
                value: Value::Integer(Integer::from(x)),
            }],
            accounting: fsl_replay_base::test_support::scalar_limits(),
            storage: filament_eval::StorageLimits::default(),
            supplied: filament_semantic_value::supplied_stop::SuppliedLimits::default(),
            backend: filament_eval::ExecutionBackendChoice::Interpreter,
            live_occurrences: fsl_replay_spine::spine::DEFAULT_LIVE_OCCURRENCES,
        };
        let undefined =
            run_with_replay_context_kernel(&source, CallerLimits::default(), &call("r", 0));
        assert!(matches!(undefined.outcome(), CallOutcome::Undefined { .. }));
        let settle = |wire| {
            record_plugin_replay(
                RequestIndex::new(0),
                plugin(),
                crate::replay_packages::replay_with_fixture_packages(wire, ReplayLimits::default()),
            )
            .expect("the replay reaches a terminal record")
        };
        let record = settle(kernel_member_request(&source, &undefined, "r", 0));
        assert!(matches!(record.value(), TerminalValue::Refuted));
        assert_eq!(record.backend(), Some(&plugin()));
        let r_x = kernel_member_request(&source, &undefined, "r", 3);
        assert!(matches!(
            settle(r_x).value(),
            TerminalValue::Inconclusive(
                fsl_replay_base::proof_result::InconclusiveCause::ReplayParity(_)
            )
        ));
        let limited_call = Call {
            accounting: filament_exact::ValueLimits {
                integer_bits: 16,
                ..fsl_replay_base::test_support::scalar_limits()
            },
            ..call("s", 3)
        };
        let incomplete =
            run_with_replay_context_kernel(&source, CallerLimits::default(), &limited_call);
        let CallOutcome::Incomplete(refusal) = incomplete.outcome() else {
            panic!("expected an incomplete outcome, got {:?}", incomplete.outcome());
        };
        assert_eq!(refusal.stop.cause.as_str(), "value-limit");
        assert_eq!(refusal.stop.setting, Some("value.integer_bits"));
        assert_eq!(refusal.stop.bound, Some(16));
        let completed =
            run_with_replay_context_kernel(&source, CallerLimits::default(), &call("s", 3));
        assert!(matches!(completed.outcome(), CallOutcome::Completed(_)));
        let expected = kernel_member_request(&source, &completed, "s", 9);
        let built = kernel_member_request(&source, &incomplete, "s", 9);
        assert_eq!(built.package, expected.package);
        assert_eq!(built.obligation_identity, expected.obligation_identity);
        assert_eq!(built.replay_target, expected.replay_target);
        assert_eq!(built.byte_provision, expected.byte_provision);
    }
}
