// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-owned checked-package entry over the native B2 session scheduler.

use ix_trace_rs::implements;

use super::{admission, driver::Driver};
use filament_checked::model::expression::CheckedExpression;
use filament_checked::node::NodeKind;
use filament_eval::{
    CallAdmissionFailure, CallAdmissionLocus, CallAdmissionRecord, CallFailure, CheckedClosure,
    Evaluation, LiveContext, Registry, RequestRefusal, SessionLimits, Signature, Transition,
};
use filament_exact::{Cancel, Meter, NodeKey, Value, ValueType};
use filament_semantic_value::admission::AdmissionRecord;
use filament_semantic_value::call::InputRefusal;
use filament_semantic_value::catalog::{CatalogCode, InternalFault};
use filament_semantic_value::location::ExpressionLocation;
use fsl_package_base::CheckedPackage;
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use std::collections::{BTreeMap, BTreeSet};

#[implements(
    "FR-049-AC-1",
    "FR-049-AC-2",
    "FR-049-AC-3",
    "FR-049-AC-6",
    "FR-898-AC-6",
    "FR-403-AC-13"
)]
pub(in super::super) fn evaluate(
    package: &CheckedPackage,
    expression: &filament_checked::model::expression::ExpressionRecord,
    arguments: Vec<Value>,
    objects: &ObjectEnvironment,
    meter: &mut Meter,
    cancel: &Cancel,
) -> Result<Evaluation, CallFailure> {
    if !expression.is_from_graph(package.checked()) {
        return Err(CallFailure::Admission(Box::new(
            CallAdmissionFailure::Refused(CallAdmissionRecord {
                record: AdmissionRecord {
                    catalog: CatalogCode::new(
                        "invalid_runtime_input",
                        "foreign-checked-expression",
                    ),
                    fields: BTreeMap::new(),
                    path: Vec::new(),
                    kernel: None,
                },
                locus: CallAdmissionLocus::Member {
                    name: "checked-expression".to_owned(),
                    index: None,
                },
            }),
        )));
    }
    let expression = expression.term();
    let mut pending = vec![expression.body().root()];
    while let Some(node) = pending.pop() {
        if matches!(node.kind(), NodeKind::Pre(_)) {
            return Err(CallFailure::Fault(InternalFault::new(
                "filament-eval",
                "outside-value-family",
            )));
        }
        pending.extend(node.children());
    }
    admission::admit_arguments(
        expression.parameters(),
        &arguments,
        objects,
        package.checked().scope().types(),
        cancel,
    )?;
    // These are the native expression-session bounds of the original entry.
    // Scalar work continues on the one borrowed finite-replay meter.
    let mut registry = Registry::new(Closure { package, cancel });
    registry
        .begin_expression(
            expression,
            arguments,
            SessionLimits::default(),
            objects,
            meter,
        )?
        .run()
}

struct Closure<'a> {
    package: &'a CheckedPackage,
    cancel: &'a Cancel,
}

enum Activation<'a> {
    Expression {
        expression: &'a CheckedExpression,
        arguments: Vec<Value>,
    },
    Call {
        identity: NodeKey,
        arguments: Vec<Value>,
    },
    Finished,
}

impl Closure<'_> {
    fn declaring(&self, identity: &NodeKey) -> Option<&CheckedPackage> {
        let mut pending = vec![self.package];
        let mut seen = BTreeSet::new();
        while let Some(package) = pending.pop() {
            if !seen.insert(std::ptr::from_ref(package)) {
                continue;
            }
            if package
                .checked()
                .functions()
                .callable_by_identity(identity)
                .is_some()
            {
                return Some(package);
            }
            pending.extend(package.dependencies().values().map(|package| &**package));
        }
        None
    }

    fn graph(&self, identity: &NodeKey) -> Option<&SourceCheckedGraph> {
        self.declaring(identity).map(CheckedPackage::checker_record)
    }
}

impl<'a> CheckedClosure for Closure<'a> {
    type Expression = &'a CheckedExpression;
    type Environment = ObjectEnvironment;
    type Task = Activation<'a>;

    fn signature(&self, identity: &NodeKey) -> Option<Signature> {
        let function = self
            .graph(identity)?
            .checked()
            .functions()
            .callable_by_identity(identity)?;
        Some(Signature::new(
            function
                .parameters()
                .iter()
                .map(|(_, ty)| ty.clone())
                .collect::<Vec<_>>(),
            function.result().clone(),
        ))
    }

    fn root_call_site(&self, identity: &NodeKey) -> Option<ExpressionLocation> {
        Some(
            self.graph(identity)?
                .checked()
                .functions()
                .function_by_identity(identity)?
                .body()
                .location()
                .clone(),
        )
    }

    fn admit_call(
        &self,
        identity: &NodeKey,
        arguments: &[Value],
        environment: &ObjectEnvironment,
        _meter: &Meter,
    ) -> Result<(), CallFailure> {
        let graph = self
            .graph(identity)
            .ok_or_else(|| InputRefusal::UnknownFunction(identity.to_string()))?;
        let function = graph
            .checked()
            .functions()
            .function_by_identity(&identity.clone())
            .ok_or_else(|| InputRefusal::UnknownFunction(identity.to_string()))?;
        admission::admit_arguments(
            function.parameters(),
            arguments,
            environment,
            graph.checked().scope().types(),
            self.cancel,
        )
    }

    fn admit_request(
        &self,
        identity: &NodeKey,
        arguments: &[Value],
        environment: &ObjectEnvironment,
    ) -> Result<(), RequestRefusal> {
        let graph = self.graph(identity).ok_or(RequestRefusal::NotAdmitted)?;
        let function = graph
            .checked()
            .functions()
            .function_by_identity(&identity.clone())
            .ok_or(RequestRefusal::NotAdmitted)?;
        if function.parameters().len() != arguments.len() {
            return Err(RequestRefusal::NotAdmitted);
        }
        let types = graph.checked().scope().types();
        for (parameter, ((_, ty), argument)) in
            function.parameters().iter().zip(arguments).enumerate()
        {
            let member = match (ty, argument) {
                (ValueType::Population(maximum), Value::Population(id)) => environment
                    .resolve_population(id.clone())
                    .is_some_and(|population| population.declared_maximum() == *maximum),
                _ => types
                    .admits(ty, argument)
                    .map_err(|failure| RequestRefusal::Storage { parameter, failure })?,
            };
            if !member {
                return Err(RequestRefusal::NotAdmitted);
            }
        }
        Ok(())
    }

    fn admit_expression(
        &self,
        _expression: &&CheckedExpression,
        _arguments: &[Value],
        _environment: &ObjectEnvironment,
        _meter: &Meter,
    ) -> Result<(), CallFailure> {
        // evaluate already checked graph ownership, typed arity and the actual
        // environment. B2 Begin must not admit them under another ledger.
        Ok(())
    }

    fn bind_call(
        &self,
        identity: &NodeKey,
        arguments: Vec<Value>,
        _environment: &ObjectEnvironment,
    ) -> Result<Self::Task, InternalFault> {
        Ok(Activation::Call {
            identity: identity.clone(),
            arguments,
        })
    }

    fn bind_expression(
        &self,
        expression: &&'a CheckedExpression,
        arguments: Vec<Value>,
        _environment: &ObjectEnvironment,
    ) -> Result<Self::Task, InternalFault> {
        Ok(Activation::Expression {
            expression: *expression,
            arguments,
        })
    }

    fn advance(
        &self,
        task: &mut Self::Task,
        delivered: Option<Evaluation>,
        context: &mut LiveContext,
        environment: &ObjectEnvironment,
        meter: &mut Meter,
    ) -> Result<Transition, InternalFault> {
        if delivered.is_some() {
            return Err(InternalFault::new(
                "S6a",
                "checker-expression-frame-never-requests-a-child",
            ));
        }
        let evaluation = match std::mem::replace(task, Activation::Finished) {
            Activation::Expression {
                expression,
                arguments,
            } => Driver::run(
                self.package.checker_record(),
                expression,
                arguments,
                environment,
                meter,
                context,
            )
            .map_err(|fault| fault.identity().clone())?,
            Activation::Call {
                identity,
                arguments,
            } => {
                let graph = self.graph(&identity).ok_or_else(|| {
                    InternalFault::new("S6a", "checked-identity-not-resolved-by-package")
                })?;
                let function = graph
                    .checked()
                    .functions()
                    .function_by_identity(&identity)
                    .ok_or_else(|| InternalFault::new("S6a", "evaluation-callable-unresolved"))?;
                Driver::function(graph, function, arguments, environment, meter, context)
                    .map_err(|fault| fault.identity().clone())?
            }
            Activation::Finished => {
                return Err(InternalFault::new(
                    "S6a",
                    "checker-expression-frame-resumed-after-it-ran",
                ))
            }
        };
        Ok(Transition::Done(evaluation))
    }
}
