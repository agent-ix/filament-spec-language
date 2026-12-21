// SPDX-License-Identifier: AGPL-3.0-or-later
//! A CG-shaped external caller enters FSL only through fsl-replay.

use filament_eval::{
    Admission, Body, BodyFactory, BodyFailure, Evaluation, Exec, FamilyOutcome, Resume,
    StorageLimits, Transition,
};
use filament_exact::{Bounds, Cancel, Integer, Outcome, Value, ValueLimits};
use filament_semantic_value::object_closure::ObjectClosure;
use fsl_eval::context::{EvalContext, StorageSettings};
use fsl_replay::{
    acquire_checked_closure, call_site, AdmittedContext, ApplicationEnvironment, DependencyInput,
    EmittedUnit, QualifiedName, ReplayLimits, SourceIdentity, StageLimits,
};

const SOURCE: &str = "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\nfunction f using v(x: Int[0, 9]): Integer pure { x }\n";

struct Generated;
struct GeneratedCall;

impl BodyFactory for Generated {
    fn begin(&self) -> Box<dyn Body> {
        Box::new(GeneratedCall)
    }
}

impl Body for GeneratedCall {
    fn resume(
        &mut self,
        input: Resume,
        _context: &mut filament_eval::LiveContext,
        _exec: &mut Exec<'_>,
    ) -> Result<Transition, BodyFailure> {
        match input {
            Resume::Start(_) => Ok(Transition::Done(Evaluation {
                outcome: FamilyOutcome::Evaluated(Outcome::Completed(Value::Integer(
                    Integer::from(7_u64),
                ))),
                location: None,
                losses: vec![],
                stop: None,
                peak_live_occurrences: 0,
            })),
            Resume::Again | Resume::Child(_) => {
                unreachable!("the generated body finishes on Start")
            }
        }
    }
}

/// Exercise the complete public facade path as an external consumer.
pub fn run() {
    let source = SourceIdentity::new("a", "consumer");
    let bounds = Bounds::new(
        ValueLimits {
            integer_bits: 1000,
            decimal_digits: 1000,
            scale_expansion: 1000,
            text_input_bytes: 1000,
            text_scalars: 1000,
            normalized_scalars: 1000,
            unit_edges: 1000,
            value_occurrences: 1000,
        },
        Cancel::new(),
    );
    let storage =
        filament_exact::StorageBudget::new(filament_exact::StorageClass::Builder, 100_000);
    let exec = fsl_foundation::exec::Exec::route_root(
        &bounds,
        fsl_foundation::exec::StorageOwner::new(storage.clone(), "storage.builder_bytes"),
    );
    let name = QualifiedName::unqualified("f", &bounds, &storage).expect("name");
    let site = call_site(
        &fsl_cst::ParserContext::new(),
        source.clone(),
        fsl_replay::CallSiteUnit::new(
            "consumer.native".to_owned(),
            "consumer.native",
            SOURCE.as_bytes(),
        ),
        fsl_replay::CallSiteInputs {
            packages: &Default::default(),
            dependencies: &DependencyInput::default(),
            clocks: &fsl_replay::RequestClocks::default(),
        },
        &name,
        &exec,
    )
    .expect("function site");
    let native = filament_contract_model::NativeJoinBudget::new(1_000_000, 1_000_000);
    let compilation = acquire_checked_closure(
        fsl_replay::CompileUnit {
            source,
            package_name: "consumer.native".to_owned(),
            path: "consumer.native",
            bytes: SOURCE.as_bytes(),
        },
        &Default::default(),
        &DependencyInput::default(),
        StageLimits::default(),
        ReplayLimits::default(),
        &native,
    )
    .expect("checked closure");
    assert_eq!(site.package, compilation.package().package().bytes());
    let admitted = fsl_replay::compile_admitted(
        fsl_replay::CompileRequest::new(
            fsl_replay::CompileUnit {
                source: SourceIdentity::new("a", "consumer-admitted"),
                package_name: "consumer.native".to_owned(),
                path: "consumer.native",
                bytes: SOURCE.as_bytes(),
            },
            &Default::default(),
            &DependencyInput::default(),
            StageLimits::default(),
            ReplayLimits::default(),
        ),
        &native,
    )
    .expect("admitted compile");
    let emitted: &EmittedUnit<AdmittedContext> = &admitted;
    assert_eq!(emitted.context().package_bytes(), emitted.package().bytes());
    let (package, context) = admitted.into_parts();
    assert_eq!(package.package().bytes(), context.package_bytes());
    let selection = compilation
        .handle()
        .lookup_callable(
            compilation.handle().package_name(),
            &site.site.function,
            &bounds,
            &storage,
        )
        .expect("callable selection");
    let mut registry = compilation.handle().registry();
    assert_eq!(
        registry.register(&selection, selection.signature(), Generated),
        Ok(Admission::Accepted)
    );
    let environment = ApplicationEnvironment::new(ObjectClosure::default());
    let mut ctx = EvalContext::route_root(
        &bounds,
        StorageLimits::default(),
        StorageSettings {
            builder: "storage.builder_bytes",
            pending: "storage.pending_bytes",
        },
    );
    let session = registry
        .begin_call_default(
            &selection,
            vec![Value::Integer(Integer::from(3_u64))],
            &environment,
            ctx.exec_mut(),
        )
        .expect("admitted call");
    let result = match session.step() {
        fsl_replay::CheckedApplicationProgress::Runnable(next) => next.run().expect("run"),
        fsl_replay::CheckedApplicationProgress::Terminal(result) => result.expect("terminal"),
    };
    assert!(matches!(result.outcome,
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Integer(ref n))) if n.to_u64() == Some(7)));
}

#[cfg(test)]
mod tests {
    use ix_trace_rs::trace;

    /// The independently compiled consumer exercises the public facade path.
    #[trace("TC-1263", "FR-485-AC-3")]
    #[test]
    fn checked_closure_external_consumer_runs() {
        super::run();
    }
}
