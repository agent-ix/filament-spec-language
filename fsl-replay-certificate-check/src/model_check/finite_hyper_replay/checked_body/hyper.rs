// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-owned hyper-body selection and component/absent-key interpretation.

use ix_trace_rs::implements;

use super::bare_cursor::{BareCursor, Cursor, World};
use super::driver::Driver;
use super::stop::{fault, Halt};
use crate::certificate::subject::SubjectPackage;
use filament_checked::model::hyper::CheckedHyperClause;
use filament_checked::model::temporal::FormulaNodeId;
use filament_eval::Exec;
use filament_eval::{
    CallAdmissionFailure, CallAdmissionLocus, CallAdmissionRecord, CallFailure, Evaluation,
    FamilyResult, LiveContext, SessionLimits, StateModelUndefined,
};
use filament_exact::{EffectiveId, ObjectReference, Value};
use filament_semantic_value::admission::AdmissionRecord;
use filament_semantic_value::catalog::{render_identity, CatalogCode, InternalFault};
use filament_semantic_value::location::ExpressionLocation;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::hyper::{HyperSlot, MatchPart};
use fsl_eval::simulation::model::{ReferenceBinding, ReferenceBindings};
use fsl_package_read::bare::BarePackage;
use fsl_package_read::bare_slot::BareSelectionFailure;
use fsl_package_read::bare_term::BareClauseRefusal;
use fsl_package_read::protocol_selection::SlotSelectionFailure;
use fsl_semantics::model::key::PopulationKey;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use std::collections::BTreeMap;

/// The actual observation and reference tables selected by the checked clause.
/// Absent parameters are tracked independently of equal ordinary references.
pub(super) struct Context<'a> {
    environments: &'a [&'a ObjectEnvironment],
    reads: &'a BTreeMap<ExpressionLocation, usize>,
    reference_bindings: Option<&'a [&'a ReferenceBindings]>,
    absent: Vec<(usize, String, ObjectReference)>,
}

impl<'a> Context<'a> {
    fn bind(
        bindings: Vec<HyperSlot>,
        environments: &'a [&'a ObjectEnvironment],
        reads: &'a BTreeMap<ExpressionLocation, usize>,
        reference_bindings: Option<&'a [&'a ReferenceBindings]>,
    ) -> (Self, Vec<Value>) {
        let mut values = Vec::with_capacity(bindings.len());
        let mut absent = Vec::new();
        for (slot, binding) in bindings.into_iter().enumerate() {
            match binding {
                HyperSlot::Bound(value) => values.push(value),
                HyperSlot::Absent { key, population } => {
                    absent.push((slot, population.as_str().to_owned(), key.clone()));
                    values.push(Value::Reference(key));
                }
            }
        }
        (
            Self {
                environments,
                reads,
                reference_bindings,
                absent,
            },
            values,
        )
    }

    pub(super) fn root_flags(&self, slots: usize, arguments: usize) -> Vec<bool> {
        let mut flags = vec![false; slots.max(arguments)];
        for (slot, _, _) in &self.absent {
            if let Some(flag) = flags.get_mut(*slot) {
                *flag = true;
            }
        }
        flags
    }

    /// The component a node reads. A node whose reads name no component is
    /// resolvable only when exactly one environment exists.
    #[implements("FR-487-AC-9")]
    fn component<C: Cursor<'a>>(&self, node: C) -> Result<usize, Halt> {
        match node
            .location()
            .and_then(|location| self.reads.get(location))
            .copied()
        {
            Some(component) => Ok(component),
            None if self.environments.len() <= 1 => Ok(0),
            None => Err(fault("node-names-component-among-several")),
        }
    }

    #[implements("FR-487-AC-9")]
    pub(super) fn objects<C: Cursor<'a>>(&self, node: C) -> Result<&'a ObjectEnvironment, Halt> {
        let component = self.component(node)?;
        self.environments
            .get(component)
            .copied()
            .ok_or_else(|| fault("component-environment-resolved"))
    }

    #[implements("FR-125-AC-17", "FR-487-AC-9")]
    pub(super) fn absent(&self, value: &Value) -> Result<Halt, Halt> {
        let Value::Reference(reference) = value else {
            return Err(fault("absent-parameter-reference-expected"));
        };
        let (_, binding, _) = self
            .absent
            .iter()
            .find(|(_, _, key)| key == reference)
            .ok_or_else(|| fault("guard-provenance-without-absent-parameter"))?;
        Ok(Halt::Family(FamilyResult::Undefined(Box::new(
            StateModelUndefined::AbsentKey {
                binding: binding.clone(),
                key: render_identity(reference.object().as_str().as_bytes()),
            },
        ))))
    }

    #[implements("FR-487-AC-9")]
    #[implements("FR-487-AC-13")]
    pub(super) fn reference<C: Cursor<'a>>(
        &self,
        node: C,
        world: World<'a>,
        object_type: &EffectiveId,
        identity: &[u8],
        exec: &Exec<'_>,
    ) -> Result<Value, Halt> {
        let component = node
            .location()
            .and_then(|location| self.reads.get(location))
            .copied()
            .or_else(|| {
                // Unindexed constants use an admitted binding. Admission
                // checks agreement across components declaring this type.
                self.reference_bindings.and_then(|bindings| {
                    bindings.iter().position(|bindings| {
                        matches!(
                            bindings.get(object_type, identity),
                            Some(ReferenceBinding::Fixed(_))
                        )
                    })
                })
            })
            .ok_or_else(|| fault("reference-literal-subject-binding-exists"))?;
        let binding = self
            .reference_bindings
            .and_then(|bindings| bindings.get(component).copied())
            .and_then(|bindings| bindings.get(object_type, identity))
            .ok_or_else(|| fault("reference-literal-subject-binding-exists"))?;
        match binding {
            ReferenceBinding::Fixed(reference) => Ok(Value::Reference(reference.clone())),
            ReferenceBinding::CreatedObject {
                object_type,
                identity,
                population,
                populations,
            } => {
                let objects = self
                    .environments
                    .get(component)
                    .copied()
                    .ok_or_else(|| fault("component-environment-resolved"))?;
                let mut found = None;
                'search: for population in populations {
                    let members = objects
                        .population_members(&PopulationKey::from_declaration(population))
                        .into_iter()
                        .flatten();
                    for reference in members {
                        if reference.object().as_str() == identity
                            && world.types().conforms(
                                reference.object_type(),
                                object_type,
                                exec.bounds(),
                                exec.builder(),
                            )?
                        {
                            found = Some(reference);
                            break 'search;
                        }
                    }
                }
                let reference = found;
                match reference {
                    Some(reference) => Ok(Value::Reference(reference.clone())),
                    None => Err(Halt::Family(FamilyResult::Undefined(Box::new(
                        StateModelUndefined::AbsentKey {
                            binding: population.node.clone(),
                            key: render_identity(identity.as_bytes()),
                        },
                    )))),
                }
            }
        }
    }
}

fn internal(invariant: &'static str) -> CallFailure {
    CallFailure::Fault(InternalFault::new("S6a", invariant))
}

/// The interpreter's native value stack and its independently derived
/// absent-parameter flags. Ordinary consumption rejects an absent parameter;
/// lets, helper arguments and lookup references explicitly forward it.
pub(super) struct Stack<'a, 'run> {
    pub(super) values: &'run mut Vec<Value>,
    pub(super) flags: &'run mut Vec<bool>,
    pub(super) context: Option<&'run Context<'a>>,
}

impl Stack<'_, '_> {
    #[implements("FR-125-AC-17", "FR-487-AC-9")]
    pub(super) fn forwarded(&mut self) -> Result<(Value, bool), Halt> {
        let value = self
            .values
            .pop()
            .ok_or_else(|| fault("evaluation-value-stack-underflow"))?;
        let flag = self
            .flags
            .pop()
            .ok_or_else(|| fault("evaluation-provenance-stack-underflow"))?;
        Ok((value, flag))
    }

    #[implements("FR-125-AC-17", "FR-487-AC-9")]
    pub(super) fn pop(&mut self) -> Result<Value, Halt> {
        let (value, flag) = self.forwarded()?;
        if flag {
            return Err(self
                .context
                .ok_or_else(|| fault("guard-provenance-without-absent-parameter"))?
                .absent(&value)?);
        }
        Ok(value)
    }

    #[implements("FR-125-AC-17", "FR-487-AC-9")]
    pub(super) fn arguments_forwarded(
        &mut self,
        count: usize,
    ) -> Result<(Vec<Value>, Vec<bool>), Halt> {
        let begin = self
            .values
            .len()
            .checked_sub(count)
            .ok_or_else(|| fault("evaluation-value-stack-underflow"))?;
        if self.flags.len() != self.values.len() {
            return Err(fault("evaluation-provenance-stack-underflow"));
        }
        Ok((self.values.split_off(begin), self.flags.split_off(begin)))
    }

    #[implements("FR-125-AC-17", "FR-487-AC-9")]
    pub(super) fn pop_many(&mut self, count: usize) -> Result<Vec<Value>, Halt> {
        let (values, flags) = self.arguments_forwarded(count)?;
        if let Some(index) = flags.iter().position(|flag| *flag) {
            return Err(self
                .context
                .ok_or_else(|| fault("guard-provenance-without-absent-parameter"))?
                .absent(&values[index])?);
        }
        Ok(values)
    }
}

/// Execute the actual selected checked body on the route's execution context.
#[implements("FR-487-AC-3", "FR-487-AC-9", "FR-487-AC-12")]
#[implements("FR-487-AC-13")]
pub(crate) fn evaluate_hyper_atom(
    package: &SubjectPackage<'_>,
    clause: &CheckedHyperClause,
    atom: FormulaNodeId,
    slots: Vec<HyperSlot>,
    components: &[&ObjectEnvironment],
    reference_bindings: Option<&[&ReferenceBindings]>,
    exec: &Exec<'_>,
) -> Result<Evaluation, CallFailure> {
    // Session live state is exactly the native direct-body setting. No root
    // call or root live-frame admission is introduced.
    let mut live = LiveContext::new(SessionLimits::default().live_occurrences);
    match package {
        SubjectPackage::Source { package, .. } => {
            let condition = clause
                .condition(atom)
                .ok_or_else(|| internal("hyper-atom-resolved-by-clause"))?;
            validate(clause, slots.len(), components.len())?;
            let first = components
                .first()
                .copied()
                .ok_or_else(|| internal("hyper-atom-observes-one-state-per-trace"))?;
            let (context, values) = Context::bind(
                slots,
                components,
                condition.components(),
                reference_bindings,
            );
            Driver::new(
                World::Source(package.checker_record()),
                first,
                exec,
                &mut live,
                Some(&context),
            )
            .cursor_root(condition.body().root(), condition.slots(), None, values)
            .map_err(|fault| CallFailure::Fault(fault.identity().clone()))
        }
        SubjectPackage::Package(input) => {
            clause
                .package_atoms()
                .get(&atom.index())
                .ok_or_else(|| internal("hyper-atom-resolved-by-clause"))?;
            validate(clause, slots.len(), components.len())?;
            let first = components
                .first()
                .copied()
                .ok_or_else(|| internal("hyper-atom-observes-one-state-per-trace"))?;
            let claim = clause
                .occurrence()
                .ok_or_else(|| internal("hyper-clause-has-an-assembled-occurrence"))?;
            let claim = OccurrenceKey::new(claim.node().clone(), claim.origin().clone());
            let package = input.package();
            let term = package
                .project_hyper_holds(&claim, atom.index(), exec.bounds(), exec.builder())
                .map_err(|failure| clause_failure(package, failure))?;
            let world = package
                .world(exec.bounds(), exec.builder())
                .map_err(|failure| selection_failure(package, failure))?;
            let (context, values) = Context::bind(
                slots,
                components,
                term.component_reads(),
                reference_bindings,
            );
            Driver::new(World::Bare(&world), first, exec, &mut live, Some(&context))
                .cursor_root(
                    BareCursor::root(term.projection()),
                    term.projection().frame_slots(),
                    None,
                    values,
                )
                .map_err(|fault| CallFailure::Fault(fault.identity().clone()))
        }
    }
}

fn validate(
    clause: &CheckedHyperClause,
    slots: usize,
    components: usize,
) -> Result<(), CallFailure> {
    if slots != clause.atom_slots().len() {
        return Err(internal("hyper-atom-binds-one-value-per-slot"));
    }
    if components != clause.quantifiers().len() {
        return Err(internal("hyper-atom-observes-one-state-per-trace"));
    }
    Ok(())
}

/// The caller selected labels and decoded the actual checked slot values.
#[implements("FR-487-AC-4", "FR-487-AC-5", "FR-487-AC-11")]
pub(crate) fn evaluate_hyper_match_condition(
    package: &SubjectPackage<'_>,
    clause: &CheckedHyperClause,
    part: MatchPart,
    index: usize,
    arguments: Vec<Value>,
    exec: &Exec<'_>,
) -> Result<Evaluation, CallFailure> {
    match package {
        SubjectPackage::Source { package, .. } => {
            let conjuncts = match part {
                MatchPart::Universal => clause.mu_universal(),
                MatchPart::Existential => clause.mu_existential(),
            };
            let predicate = conjuncts
                .get(index)
                .ok_or_else(|| internal("step-predicate-conjunct-in-range"))?;
            let (condition, count) = predicate.condition();
            let objects = ObjectEnvironment::default();
            let reads = BTreeMap::new();
            let components = [&objects];
            let context = Context {
                environments: &components,
                reads: &reads,
                reference_bindings: None,
                absent: Vec::new(),
            };
            let mut live = LiveContext::new(SessionLimits::default().live_occurrences);
            Driver::new(
                World::Source(package.checker_record()),
                &objects,
                exec,
                &mut live,
                Some(&context),
            )
            .cursor_root(condition.root(), count, None, arguments)
            .map_err(|fault| CallFailure::Fault(fault.identity().clone()))
        }
        SubjectPackage::Package(input) => {
            let steps = clause.package_steps();
            let packaged = match part {
                MatchPart::Universal => steps.mu_universal(),
                MatchPart::Existential => steps.mu_existential(),
            };
            let predicate = packaged
                .get(index)
                .ok_or_else(|| internal("step-predicate-conjunct-in-range"))?;
            let (condition, count) = predicate.condition();
            if count != arguments.len() {
                return Err(internal("step-predicate-binds-one-value-per-slot"));
            }
            let claim = clause
                .occurrence()
                .ok_or_else(|| internal("hyper-clause-has-an-assembled-occurrence"))?;
            let claim = OccurrenceKey::new(claim.node().clone(), claim.origin().clone());
            let package = input.package();
            let projection = package
                .project_hyper_match(&claim, condition, exec.bounds(), exec.builder())
                .map_err(|failure| clause_failure(package, failure))?;
            let world = package
                .world(exec.bounds(), exec.builder())
                .map_err(|failure| selection_failure(package, failure))?;
            // A step label is a transition identity: the conjunct reads no
            // state and runs over an empty object environment.
            let objects = ObjectEnvironment::default();
            let reads = BTreeMap::new();
            let components = [&objects];
            let context = Context {
                environments: &components,
                reads: &reads,
                reference_bindings: None,
                absent: Vec::new(),
            };
            let mut live = LiveContext::new(SessionLimits::default().live_occurrences);
            Driver::new(
                World::Bare(&world),
                &objects,
                exec,
                &mut live,
                Some(&context),
            )
            .cursor_root(
                BareCursor::root(&projection),
                projection.frame_slots(),
                None,
                arguments,
            )
            .map_err(|fault| CallFailure::Fault(fault.identity().clone()))
        }
    }
}

fn record(
    code: &'static str,
    cause: &'static str,
    fields: BTreeMap<&'static str, String>,
    locus: CallAdmissionLocus,
) -> CallFailure {
    CallFailure::Admission(Box::new(CallAdmissionFailure::Refused(
        CallAdmissionRecord {
            record: AdmissionRecord {
                catalog: CatalogCode::new(code, cause),
                fields: fields.into(),
                path: Vec::new(),
                kernel: None,
            },
            locus,
        },
    )))
}
fn pending(package: &BarePackage<'_>, reason: &'static str) -> CallFailure {
    record(
        "unknown_required_feature",
        "unsupported-feature",
        BTreeMap::from([
            ("package", package.package().name().to_owned()),
            ("reason", reason.to_owned()),
        ]),
        CallAdmissionLocus::Package,
    )
}
fn clause_failure(package: &BarePackage<'_>, failure: BareClauseRefusal) -> CallFailure {
    match failure {
        BareClauseRefusal::Selection(failure) => selection_failure(package, failure),
        BareClauseRefusal::Pending { fact, .. } => pending(package, fact),
        BareClauseRefusal::Stopped(stop) => super::slot_admission::call_stop(0, stop),
    }
}
fn selection_failure(package: &BarePackage<'_>, failure: BareSelectionFailure) -> CallFailure {
    match failure.into_view(package.package().name()) {
        Ok(view) => {
            let (code, cause) = view.catalog();
            let locus = match view.locus().key() {
                Some(key) => CallAdmissionLocus::Node(key.clone()),
                None => CallAdmissionLocus::Package,
            };
            record(
                code,
                cause,
                BTreeMap::from([
                    ("package", view.package().to_owned()),
                    ("reason", view.reason().name()),
                ]),
                locus,
            )
        }
        Err(failure) => match failure {
            SlotSelectionFailure::MissingNode(key) => record(
                "missing_declaration",
                "missing-name",
                BTreeMap::new(),
                CallAdmissionLocus::Node(key),
            ),
            SlotSelectionFailure::MalformedNode(key) => record(
                "invalid_model_binding",
                "malformed-declaration",
                BTreeMap::new(),
                CallAdmissionLocus::Node(key),
            ),
            SlotSelectionFailure::MissingMember { name, index } => record(
                "missing_declaration",
                "missing-name",
                BTreeMap::new(),
                CallAdmissionLocus::Member { name, index },
            ),
            SlotSelectionFailure::Fault(fault) => CallFailure::Fault(fault),
            SlotSelectionFailure::Stopped(stop) => super::slot_admission::call_stop(0, stop),
        },
    }
}

#[cfg(test)]
mod tests;
