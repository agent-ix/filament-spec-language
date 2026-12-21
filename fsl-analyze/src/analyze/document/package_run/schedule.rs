// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-850 "Equality with the source route", FR-940 (QSL-2785): a
//! `schedulability` item over a package reads its task set and claim from
//! the admitted `claim`/`schedulability` rows (FSpec FR-482) and runs the
//! item the source route runs over the same closed-form subject.

use crate::task_admission::schedule as admission;
use fsl_semantics::check::capability_wire;

use filament_checked::model::capability::Capability;
use filament_checked::model::task::{Arrival, Criticality, SchedulingPolicy, Wcet};
use filament_contract_model::{
    CheckedLiteralRead, CheckedLiteralValue, CheckedSchedulabilityKind, CheckedSchedulingPolicy,
    CheckedTaskArrival, CheckedTaskCriticality,
};
use filament_exact::{Identifier, Integer, Rational};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::context::EvalContext;
use fsl_foundation::{BackendId, RequestIndex};
use fsl_package::{BarePackage, CheckedNodeId};
use fsl_replay::{
    CheckedSchedule, ClosedFormScheduleClaim, ClosedFormTask, QualifiedName, ScheduleSubject,
    TaskSetRefusal,
};
use fsl_route::request::ExtentClassification;
use ix_trace_rs::implements;

use super::super::super::{schedule_item, AnalyzeItem, ClaimItem, ItemOptions};
use super::super::{candidate_list, invalid_kind, unknown_option, ItemSelection, ResolvedClaim};
use super::{ClaimReads, PackageRunError, Resolution};

/// What a package's rows hold for one schedulability claim.
pub(super) struct ScheduleRoute<'a> {
    pub(super) task_product: Option<fsl_eval::simulation::model::TaskProductSelection<'a>>,
    name: String,
    claim: OccurrenceKey,
    admitted: Option<CheckedSchedule>,
    read: Option<Result<(ScheduleSubject, String), TaskSetRefusal>>,
}

impl ScheduleRoute<'_> {
    /// The EN-7 item the source route builds over the same subject.
    pub(super) fn item<'a>(
        self,
        index: RequestIndex,
        max_demand_points: u64,
        limits: super::super::super::AnalyzeLimits,
    ) -> AnalyzeItem<'a> {
        match self.read {
            Some(Ok((subject, unit))) => schedule_item::subject_item(
                index,
                self.claim,
                subject,
                self.admitted,
                self.name,
                unit,
                max_demand_points,
                limits,
            ),
            Some(Err(refusal)) => schedule_item::refused_item(index, refusal),
            None => AnalyzeItem::unadapted(
                index,
                Capability::Schedulability,
                Some(filament_checked::model::capability::DeclarationFamily::RealTime),
            ),
        }
    }
}

/// Why the package's rows give no closed-form subject.
enum Unread {
    /// No claim row at the declaration and ordinal.
    Absent,
    /// A row the strict reader admits but this read cannot spell.
    Malformed,
    /// Reading the rows stopped under the route's bounds.
    Stopped(filament_exact::Stop),
}

fn rational(read: &CheckedLiteralRead<'_>, exec: &EvalContext<'_>) -> Result<Rational, Unread> {
    match &read.value {
        CheckedLiteralValue::Rational {
            numerator,
            denominator,
        } => {
            if denominator.is_zero() {
                return Err(Unread::Malformed);
            }
            Rational::from_parts(numerator, denominator, exec.bounds(), exec.builder())
                .map_err(Unread::Stopped)
        }
        CheckedLiteralValue::Integer(value) => {
            let one = Integer::from(1_i64);
            Rational::from_parts(value, &one, exec.bounds(), exec.builder())
                .map_err(Unread::Stopped)
        }
        _ => Err(Unread::Malformed),
    }
}

fn identifier(name: &str, exec: &EvalContext<'_>) -> Result<Identifier, Unread> {
    Identifier::construct(name.to_owned(), exec.bounds(), exec.builder()).map_err(|stop| match stop
    {
        filament_exact::Stop::Semantic(filament_exact::SemanticStop::InvalidIdentifier) => {
            Unread::Malformed
        }
        stop => Unread::Stopped(stop),
    })
}

/// The closed-form subject of the claim at `declaration` and `ordinal`, with
/// the claim's occurrence and the task set's time unit.
type ScheduleSubjectRead = Result<(ScheduleSubject, String), TaskSetRefusal>;
type ScheduleSubjectResult = Result<(OccurrenceKey, bool, ScheduleSubjectRead), Unread>;

#[implements("FR-246-AC-4")]
fn read(
    package: &BarePackage<'_>,
    declaration: &CheckedNodeId,
    ordinal: u64,
    exec: &EvalContext<'_>,
) -> ScheduleSubjectResult {
    let admission_exec = fsl_foundation::exec::Exec::route_root(
        exec.bounds(),
        fsl_foundation::exec::StorageOwner::new(
            exec.builder().clone(),
            fsl_foundation::Setting::StorageBuilderBytes.name(),
        ),
    );
    let roots = fsl_package::schedulability_roots(package.package(), exec.bounds(), exec.builder())
        .map_err(Unread::Stopped)?
        .map_err(|_| Unread::Malformed)?;
    let root = roots
        .iter()
        .find(|root| {
            root.claim().declaration() == declaration
                && root.claim().occurrence().ordinal == ordinal
        })
        .ok_or(Unread::Absent)?;
    let claim = root.claim();
    let release_backed = claim.release_bindings().next().is_some();
    let mut unit = String::new();
    let mut tasks = Vec::new();
    for task in claim.tasks() {
        let deadline = task
            .deadline(exec.bounds(), exec.builder())
            .map_err(Unread::Stopped)?;
        if unit.is_empty() {
            unit = unit_name(package, deadline.type_id);
        }
        let period = rational(
            &task
                .period(exec.bounds(), exec.builder())
                .map_err(Unread::Stopped)?,
            exec,
        )?;
        let wcet_hi = task
            .wcet_hi(exec.bounds(), exec.builder())
            .map_err(Unread::Stopped)?;
        let wcet = match wcet_hi {
            Some(hi) => Wcet::Dual {
                lo: rational(
                    &task
                        .wcet(exec.bounds(), exec.builder())
                        .map_err(Unread::Stopped)?,
                    exec,
                )?,
                hi: rational(&hi, exec)?,
            },
            None => Wcet::Single(rational(
                &task
                    .wcet(exec.bounds(), exec.builder())
                    .map_err(Unread::Stopped)?,
                exec,
            )?),
        };
        let priority = match task
            .priority(exec.bounds(), exec.builder())
            .map_err(Unread::Stopped)?
        {
            Some(CheckedLiteralRead {
                value: CheckedLiteralValue::Integer(value),
                ..
            }) => Some(Integer::to_u64(&value).ok_or(Unread::Malformed)?),
            Some(_) => return Err(Unread::Malformed),
            None => None,
        };
        tasks.push(ClosedFormTask {
            name: identifier(task.name(), exec)?,
            arrival: match task.arrival() {
                CheckedTaskArrival::Periodic => Arrival::Periodic { period },
                CheckedTaskArrival::Sporadic => Arrival::Sporadic {
                    min_interarrival: period,
                },
            },
            deadline: rational(&deadline, exec)?,
            wcet,
            priority,
            criticality: match task.criticality() {
                CheckedTaskCriticality::Lo => Criticality::Lo,
                CheckedTaskCriticality::Hi => Criticality::Hi,
            },
            jitter: rational(
                &task
                    .jitter(exec.bounds(), exec.builder())
                    .map_err(Unread::Stopped)?,
                exec,
            )?,
            blocking: rational(
                &task
                    .blocking(exec.bounds(), exec.builder())
                    .map_err(Unread::Stopped)?,
                exec,
            )?,
        });
    }
    let schedule = match claim.kind() {
        CheckedSchedulabilityKind::Schedulable => {
            ClosedFormScheduleClaim::Schedulable(match claim.policy() {
                CheckedSchedulingPolicy::FixedPriority => SchedulingPolicy::FixedPriority,
                CheckedSchedulingPolicy::Edf => SchedulingPolicy::Edf,
                CheckedSchedulingPolicy::Amc => SchedulingPolicy::Amc,
            })
        }
        CheckedSchedulabilityKind::Response => ClosedFormScheduleClaim::Response {
            task: identifier(claim.response_task().ok_or(Unread::Malformed)?, exec)?,
            bound: rational(
                &claim
                    .response_bound(exec.bounds(), exec.builder())
                    .map_err(Unread::Stopped)?
                    .ok_or(Unread::Malformed)?,
                exec,
            )?,
        },
    };
    // The task set's name is not a decision fact: no engine, record or
    // counterexample reads it.
    let name =
        QualifiedName::new(vec![identifier("TaskSet", exec)?]).map_err(|_| Unread::Malformed)?;
    let subject = match admission::task_set(name, tasks, &admission_exec)
        .and_then(|set| admission::subject(set, schedule, &admission_exec))
    {
        Ok(subject) => Ok((subject, unit)),
        Err(admission::Admission::Refused(refusal)) => Err(refusal),
        Err(admission::Admission::Stopped(stop)) => return Err(Unread::Stopped(stop)),
    };
    Ok((root.occurrence().clone(), release_backed, subject))
}

/// The unit's name as the source route spells it: the declaration of the
/// scalar type the task set's time values are typed with.
fn unit_name(package: &BarePackage<'_>, unit: &CheckedNodeId) -> String {
    package
        .package()
        .resolved_graph()
        .nodes
        .iter()
        .find(|node| node.node_id == *unit)
        .and_then(|node| node.declaration.as_ref())
        .map(|declaration| declaration.qualified_name.join("::"))
        .unwrap_or_default()
}

impl<'r, 'a: 'r> ClaimReads<'_, 'r, 'a> {
    /// A `schedulability` item over the claim at `declaration` and
    /// `ordinal`, as the source route's `resolve_schedule_claim` resolves it.
    #[implements("FR-246-AC-4", "FR-940-AC-76", "FR-940-AC-67")]
    pub(super) fn schedule(
        &self,
        index: RequestIndex,
        name: &str,
        declaration: &CheckedNodeId,
        ordinal: u64,
        selection: &ItemSelection,
        prepared_task: Option<fsl_eval::simulation::model::TaskProductSelection<'a>>,
    ) -> Result<Resolution<ScheduleRoute<'a>>, PackageRunError> {
        let (claim, release_backed, read) = match prepared_task {
            Some((_, claim, _, _)) => {
                let occurrence = fsl_semantics::source::schedule_claim_occurrence(
                    claim,
                    self.exec.bounds(),
                    self.exec.builder(),
                )
                .map_err(|stop| self.stopped(stop))?
                .ok_or_else(|| super::pending_declaration(index, name, declaration))?;
                (occurrence, true, None)
            }
            None => match read(self.package, declaration, ordinal, self.exec) {
                Ok((claim, backed, read)) => (claim, backed, Some(read)),
                Err(Unread::Stopped(stop)) => return Err(self.stopped(stop)),
                Err(Unread::Absent | Unread::Malformed) => {
                    return Err(super::pending_declaration(index, name, declaration))
                }
            },
        };
        if selection
            .kind
            .as_deref()
            .is_some_and(|label| label != capability_wire(Capability::Schedulability))
        {
            return Ok(Resolution::Settled(invalid_kind(
                index,
                Some(name),
                "inapplicable-kind",
            )));
        }
        let named = selection.backend.as_deref().map(BackendId::new);
        let backend_options = selection.options.clone().unwrap_or_default();
        if let Some(refused) = unknown_option(
            index,
            Some(name),
            self.registry,
            named.as_ref(),
            selection.options.as_ref().unwrap_or(&backend_options),
            selection.prove_pointer_index,
        ) {
            return Ok(Resolution::Settled(refused));
        }
        let candidates = self.registry.restrict_to_task_product(
            self.registry
                .candidates(Capability::Schedulability, named.as_ref()),
            release_backed,
        );
        let candidates = if named.is_some() {
            candidates
        } else {
            crate::tie_rule::narrow_task_product_default(candidates)
        };
        let backends = candidate_list(&candidates);
        let extent = if matches!(backends.as_slice(), [backend]
            if backend.id().as_str() == crate::schedulability::manifest::BACKEND_ID)
        {
            ExtentClassification::Unbounded {
                finite_bound_available: false,
            }
        } else {
            ExtentClassification::Bounded
        };
        let limits = selection
            .temporal
            .as_ref()
            .and_then(|temporal| temporal.limits);
        let item = ClaimItem {
            request_index: index,
            claim: claim.clone(),
            kind: Capability::Schedulability,
            extent,
            backend: named,
            candidates: backends,
            options: ItemOptions {
                required: selection.required.unwrap_or(true),
                max_cases: None,
                max_task_product_work: limits.and_then(|limits| limits.max_task_product_work),
                max_check_work: limits.and_then(|limits| limits.max_check_work),
                max_states: limits.and_then(|limits| limits.max_states),
                max_transitions: limits.and_then(|limits| limits.max_transitions),
                trace: None,
                traces: None,
                recording: None,
                assessed_root: None,
                assessed_root_draft: None,
                execution_instance: None,
                workflow_bindings: None,
                population: selection.population.clone(),
                assessment: selection.assessment,
                backend_options,
                protocol_analysis: None,
                prove_authored_options: selection.prove_option_context(),
                prove_pointer_index: selection.prove_pointer_index,
            },
            form: None,
        };
        Ok(Resolution::Claim(
            Box::new(ResolvedClaim {
                item,
                claim_name: name.to_owned(),
                candidates,
                subject: self.subject.clone(),
                unrouted: selection.unrouted(),
            }),
            ScheduleRoute {
                claim,
                task_product: prepared_task,
                name: name.to_owned(),
                admitted: if prepared_task.is_some() {
                    None
                } else {
                    match CheckedSchedule::from_package(
                        self.package,
                        declaration,
                        ordinal,
                        self.exec,
                    )
                    .map_err(|stop| self.stopped(stop))?
                    {
                        Ok(schedule) => Some(schedule),
                        Err(_) => None,
                    }
                },
                read,
            },
        ))
    }
}
