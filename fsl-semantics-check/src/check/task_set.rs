// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSL FR-246 (FSpec FR-419): S3's check of a unit's task sets and of the
//! `schedulable` and `response` claims over them.
//!
//! The grammar admits a task set with no task, a negative time value and a
//! `lo` task with a `wcet_hi`, so this stage refuses them (`invalid_timed_model`
//! / `invalid-task-set`), never the recognizer. Every defect is reported, none
//! hiding another: per task set in source order, first the task set's own
//! defects (duplicate names, an empty set, a time value of another dimension,
//! a non-positive or negative value, the budget rules), then, for each claim
//! over it in source order, that claim's own defects (priorities, `edf`'s
//! terms, `amc`'s deadline, an unknown `response` task). Within each group the
//! defects are in source order of their spans. A task set refused for its own
//! defects is still checked against each claim.
//!
//! **The unit.** The task set's unit is the unit of the first time quantity of
//! the first task, tasks taken in canonical task-name order (not source order),
//! members in the grammar's order, so that reordering the tasks leaves the unit
//! and every converted value unchanged. Every time value of the task set, and
//! the bound of every `response` claim over it, converts exactly into that
//! unit (FSpec FR-142). A task set with no time quantity (one that declares no
//! task, which is refused) has no unit; a `response` claim over it converts
//! its bound to the time dimension's root unit, and the claim is never
//! observable because the set is refused.

use filament_checked::construct;
use filament_checked::model::task::{
    Arrival, CheckedModeSwitch, CheckedRelease, CheckedScheduleClaim, CheckedTaskSet,
    CheckedTaskSets, Criticality, ScheduleClaim, SchedulingPolicy, Task, Wcet,
};
use std::collections::BTreeMap;

use filament_exact::{Bounds, NodeKey, PathSegment, Rational, Stop, StorageBudget};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_forms::{
    ArrivalForm, CriticalityForm, ModeSwitchForm, PolicyForm, ReleaseForm, ResponseForm,
    SchedulableForm, SignedQuantityForm, TaskForm, TasksetForm,
};
use fsl_foundation::Span;
use ix_trace_rs::implements;

use super::exact_ops::Exact;
use super::family::OccurrenceRole;
use super::probabilistic::{exact_value, ExactFault};
use super::refusal::{TaskSetDefect, TaskTimeMember, TemporalCause, TimeUnitCause};
use super::source_facts::TaskSetFacts;
use super::time_units::{TimeScale, TimeUnits};

mod release;
pub(super) use release::check_releases;

mod package;
pub use package::{
    package_schedule_claim, package_task_mode_switch, package_task_release, package_task_set,
    package_task_sets, PackageTask, PackageTaskRefusal,
};

mod mode_switch;
pub(super) use mode_switch::check_mode_switches;

/// One source declaration of the task-set family, kept in source order.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TaskSetDeclaration {
    /// `taskset S { task* }`.
    Taskset(Box<TasksetForm>),
    /// `schedulable N on S under P;`.
    Schedulable(Box<SchedulableForm>),
    /// `response N on S.t <= d under fixed_priority;`.
    Response(Box<ResponseForm>),
    /// `release S.t on M::o;` (FSL FR-249).
    Release(Box<ReleaseForm>),
    /// `mode S hi on M::o;` (FSL FR-249).
    ModeSwitch(Box<ModeSwitchForm>),
}

impl TaskSetDeclaration {
    /// The construct, for the facet gate.
    pub(super) const fn construct(&self) -> super::refusal::TimedConstruct {
        use super::refusal::TimedConstruct;
        match self {
            Self::Taskset(_) => TimedConstruct::Taskset,
            Self::Schedulable(_) => TimedConstruct::Schedulable,
            Self::Response(_) => TimedConstruct::Response,
            Self::Release(_) => TimedConstruct::Release,
            Self::ModeSwitch(_) => TimedConstruct::ModeSwitch,
        }
    }

    /// The declaration's span.
    pub(super) const fn span(&self) -> Span {
        match self {
            Self::Taskset(form) => form.span,
            Self::Schedulable(form) => form.span,
            Self::Response(form) => form.span,
            Self::Release(form) => form.span,
            Self::ModeSwitch(form) => form.span,
        }
    }

    /// The declared name, for the facet gate's refusal.
    pub(super) fn owner(&self) -> String {
        match self {
            Self::Taskset(form) => form.name.name.clone(),
            Self::Schedulable(form) => form.name.name.clone(),
            Self::Response(form) => form.name.name.clone(),
            Self::Release(form) => form.operation.name.clone(),
            Self::ModeSwitch(form) => form.operation.name.clone(),
        }
    }
}

/// The exact job demand selected by `task`'s bounds, when the FR-419
/// fixed-work premises hold. A `wcet` upper bound alone never selects an
/// exact demand.
pub fn task_fixed_work(task: &Task) -> Option<&Rational> {
    match (task.wcet(), task.criticality()) {
        (Wcet::Single(wcet), Criticality::Lo) if task.bcet() == wcet && is_positive(wcet) => {
            Some(wcet)
        }
        (Wcet::Dual { lo, hi }, Criticality::Hi)
            if task.bcet() == lo && lo == hi && is_positive(lo) =>
        {
            Some(lo)
        }
        _ => None,
    }
}

/// Whether `value` is greater than zero.
fn is_positive(value: &Rational) -> bool {
    !value.is_zero() && !value.numerator().is_negative()
}

/// Whether `value` is less than zero.
fn is_negative(value: &Rational) -> bool {
    value.numerator().is_negative()
}

/// The `claim` occurrence that distinguishes `claim`'s declaration from
/// another declaration with the same normalized body.
///
/// # Errors
///
/// The stop that ends forming the occurrence under `bounds` and `storage`.
pub fn schedule_claim_occurrence(
    claim: &CheckedScheduleClaim,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<OccurrenceKey>, Stop> {
    let Some(node) = claim.node() else {
        return Ok(None);
    };
    let origin = OccurrenceRole::Claim.origin(claim.occurrence(), Exact::new(bounds, storage))?;
    Ok(Some(OccurrenceKey::new(node.clone(), origin)))
}

/// The requirements FR-075's request writer routes `claim` by: the FR-290
/// kind `schedulability` over a bounded extent (a closed form decides it,
/// over no unbounded domain), with no evidence kind and no model subject.
pub fn schedule_claim_requirements(_claim: &CheckedScheduleClaim) -> crate::family::Requirements {
    crate::family::Requirements::new(
        filament_checked::model::capability::Capability::Schedulability,
        crate::family::ClaimExtent::Bounded,
    )
}

/// The unit's task sets and the claims over them (FSL FR-246), in source
/// order, before they are published: each record beside the span of its
/// declaration. [`Self::publish`] hands the provider's records to the graph
/// and the spans to its facts.
#[derive(Default)]
pub(in crate::check) struct TaskSetsDraft {
    task_sets: Vec<(CheckedTaskSet, Span)>,
    claims: Vec<(CheckedScheduleClaim, Span)>,
    releases: Vec<(CheckedRelease, Span)>,
    mode_switches: Vec<(CheckedModeSwitch, Span)>,
}

impl TaskSetsDraft {
    /// Every checked claim so far, in order.
    pub(in crate::check) fn claims(&self) -> impl Iterator<Item = &CheckedScheduleClaim> {
        self.claims.iter().map(|(claim, _)| claim)
    }

    /// Every checked release so far, in order.
    pub(in crate::check) fn releases(&self) -> impl Iterator<Item = &CheckedRelease> {
        self.releases.iter().map(|(release, _)| release)
    }

    /// Publish the records once, with the spans of their declarations.
    pub(in crate::check) fn publish(self) -> (CheckedTaskSets, TaskSetFacts) {
        let Self {
            task_sets,
            claims,
            releases,
            mode_switches,
        } = self;
        let (task_sets, task_set_spans) = task_sets.into_iter().unzip();
        let (claims, claim_spans) = claims.into_iter().unzip();
        let (releases, release_spans) = releases.into_iter().unzip();
        let (mode_switches, mode_switch_spans) = mode_switches.into_iter().unzip();
        (
            construct::checked_task_sets(task_sets, claims, releases, mode_switches),
            TaskSetFacts {
                task_sets: task_set_spans,
                claims: claim_spans,
                releases: release_spans,
                mode_switches: mode_switch_spans,
            },
        )
    }
}

/// What the stage found: the refusals it reports, each with the index of the
/// declaration it concerns among those checked, and the checked model when
/// there are none.
pub(super) struct Checked {
    pub(super) model: TaskSetsDraft,
    pub(super) findings: Vec<(usize, Finding)>,
}

/// One refusal of the stage.
#[derive(Debug)]
pub(super) enum Finding {
    /// A refusal that is a [`TemporalCause`].
    Cause(TemporalCause),
    /// A value written past the rational-bits ceiling.
    RationalBits {
        /// The value's span.
        span: Span,
        /// Its measure.
        bits: u64,
    },
}

impl Finding {
    fn span(&self) -> Span {
        match self {
            Self::Cause(cause) => cause.span(),
            Self::RationalBits { span, .. } => *span,
        }
    }
}

/// A task's values, in the task set's unit; `None` for a value absent or one
/// that did not convert (its own refusal is reported).
struct Values {
    interval: Option<Rational>,
    deadline: Option<Rational>,
    bcet: Option<Rational>,
    wcet: Option<Rational>,
    jitter: Option<Rational>,
    blocking: Option<Rational>,
    wcet_hi: Option<Rational>,
    priority: Option<u64>,
}

/// A task as the claims over its set read it.
struct TaskInfo<'f> {
    form: &'f TaskForm,
    values: Values,
}

/// A task set as the claims over it read it.
struct SetInfo<'f> {
    form: &'f TasksetForm,
    tasks: Vec<TaskInfo<'f>>,
    unit: Option<(String, TimeScale)>,
}

struct Converter<'u> {
    units: &'u TimeUnits,
    unit: Option<&'u TimeScale>,
    rational_bits: u64,
    exact: Exact<'u>,
}

impl Converter<'_> {
    /// `form` in the task set's unit, or its refusal; the stop that ended
    /// converting it under the stage's bounds.
    fn convert(&self, form: &SignedQuantityForm) -> Result<Result<Rational, Finding>, Stop> {
        let exact = self.exact;
        let quantity = &form.quantity;
        let magnitude = match exact_value(&quantity.magnitude, self.rational_bits, exact) {
            Ok(magnitude) => magnitude,
            Err(ExactFault::Stopped(stop)) => return Err(stop),
            Err(ExactFault::ZeroDenominator) => {
                return Ok(Err(Finding::Cause(TemporalCause::ZeroDenominator {
                    span: quantity.magnitude.span,
                })));
            }
            Err(ExactFault::AboveCeiling { bits }) => {
                return Ok(Err(Finding::RationalBits {
                    span: quantity.magnitude.span,
                    bits,
                }));
            }
        };
        let unit = quantity.unit.name.as_str();
        let converted = match self.unit {
            Some(target) => self.units.convert(&magnitude, unit, target, exact),
            // No time quantity of the task set resolved, so this value is not
            // one either: report why.
            None => self.units.scale(unit, exact).and_then(|scale| {
                exact
                    .rational_mul(&magnitude, scale)
                    .map_err(TimeUnitCause::Stopped)
            }),
        };
        let converted = match converted {
            Ok(converted) => converted,
            Err(TimeUnitCause::Stopped(stop)) => return Err(stop),
            Err(cause) => return Ok(Err(time_value(cause, quantity.span))),
        };
        Ok(Ok(if form.negative {
            exact.rational_neg(&converted)?
        } else {
            converted
        }))
    }
}

fn time_value(cause: TimeUnitCause, span: Span) -> Finding {
    Finding::Cause(TemporalCause::TimeQuantity {
        cause: Box::new(cause),
        span,
    })
}

fn invalid(set: &str, tasks: &[&str], defect: TaskSetDefect, span: Span) -> Finding {
    Finding::Cause(TemporalCause::InvalidTaskSet {
        task_set: set.to_owned(),
        tasks: tasks.iter().map(|task| (*task).to_owned()).collect(),
        defect,
        span,
    })
}

/// A task's time members in the grammar's order.
fn members(task: &TaskForm) -> Vec<&SignedQuantityForm> {
    [
        Some(&task.interval),
        Some(&task.deadline),
        task.bcet.as_ref(),
        Some(&task.wcet),
        task.jitter.as_ref(),
        task.blocking.as_ref(),
        task.wcet_hi.as_ref(),
    ]
    .into_iter()
    .flatten()
    .collect()
}

/// The task set's unit: the first time quantity of the first task in
/// canonical task-name order.
fn unit_of(
    set: &TasksetForm,
    units: &TimeUnits,
    exact: Exact<'_>,
) -> Result<Option<(String, TimeScale)>, Stop> {
    let mut order: Vec<&TaskForm> = set.tasks.iter().collect();
    // Stable, so equal names keep source order.
    order.sort_by(|left, right| left.name.name.cmp(&right.name.name));
    for member in order.into_iter().flat_map(members) {
        let name = member.quantity.unit.name.as_str();
        match units.target(name, exact) {
            Ok(Some(target)) => return Ok(Some((name.to_owned(), target))),
            Err(TimeUnitCause::Stopped(stop)) => return Err(stop),
            Ok(None) | Err(_) => {}
        }
    }
    Ok(None)
}

/// A copy of `value`, or zero when it is absent.
fn or_zero(value: Option<&Rational>, exact: Exact<'_>) -> Result<Rational, Stop> {
    match value {
        Some(value) => exact.copy_rational(value),
        None => exact.of_integer(&filament_exact::Integer::zero()),
    }
}

/// One task set: its checked form, its tasks' values and its own defects.
fn analyse<'f>(
    form: &'f TasksetForm,
    units: &TimeUnits,
    rational_bits: u64,
    exact: Exact<'_>,
) -> Result<(SetInfo<'f>, Vec<Finding>), Stop> {
    let unit = unit_of(form, units, exact)?;
    let converter = Converter {
        units,
        unit: unit.as_ref().map(|(_, scale)| scale),
        rational_bits,
        exact,
    };
    let set = form.name.name.as_str();
    let mut findings = Vec::new();
    if form.tasks.is_empty() {
        findings.push(invalid(set, &[], TaskSetDefect::NoTask, form.span));
    }
    let mut tasks: Vec<TaskInfo<'f>> = Vec::new();
    for task in &form.tasks {
        let name = task.name.name.as_str();
        if let Some(first) = tasks.iter().find(|seen| seen.form.name.name == name) {
            findings.push(Finding::Cause(TemporalCause::DuplicateTask {
                task_set: set.to_owned(),
                task: name.to_owned(),
                first: first.form.name.span,
                span: task.name.span,
            }));
        }
        let mut value = |form: Option<&SignedQuantityForm>| -> Result<Option<Rational>, Stop> {
            let Some(form) = form else {
                return Ok(None);
            };
            Ok(match converter.convert(form)? {
                Ok(value) => Some(value),
                Err(finding) => {
                    findings.push(finding);
                    None
                }
            })
        };
        let interval = value(Some(&task.interval))?;
        let deadline = value(Some(&task.deadline))?;
        let bcet = value(task.bcet.as_ref())?;
        let wcet = value(Some(&task.wcet))?;
        let jitter = value(task.jitter.as_ref())?;
        let blocking = value(task.blocking.as_ref())?;
        let wcet_hi = value(task.wcet_hi.as_ref())?;
        let priority = task
            .priority
            .as_ref()
            .and_then(|priority| match priority.value.to_u64() {
                Some(value) => Some(value),
                None => {
                    findings.push(invalid(
                        set,
                        &[name],
                        TaskSetDefect::PriorityOutOfRange,
                        priority.span,
                    ));
                    None
                }
            });
        for (member, quantity, positive) in [
            (TaskTimeMember::Period, &interval, true),
            (TaskTimeMember::Deadline, &deadline, true),
            (TaskTimeMember::Bcet, &bcet, false),
            (TaskTimeMember::Wcet, &wcet, true),
            (TaskTimeMember::WcetHi, &wcet_hi, true),
            (TaskTimeMember::Jitter, &jitter, false),
            (TaskTimeMember::Blocking, &blocking, false),
        ] {
            let Some(quantity) = quantity else { continue };
            let span = match member {
                TaskTimeMember::Period => task.interval.span,
                TaskTimeMember::Deadline => task.deadline.span,
                TaskTimeMember::Bcet => task.bcet.as_ref().map_or(task.span, |q| q.span),
                TaskTimeMember::Wcet => task.wcet.span,
                TaskTimeMember::WcetHi => task.wcet_hi.as_ref().map_or(task.span, |q| q.span),
                TaskTimeMember::Jitter => task.jitter.as_ref().map_or(task.span, |q| q.span),
                TaskTimeMember::Blocking => task.blocking.as_ref().map_or(task.span, |q| q.span),
            };
            if positive && !is_positive(quantity) {
                findings.push(invalid(
                    set,
                    &[name],
                    TaskSetDefect::NotPositive(member),
                    span,
                ));
            } else if !positive && is_negative(quantity) {
                findings.push(invalid(set, &[name], TaskSetDefect::Negative(member), span));
            }
        }
        match (task.criticality, &task.wcet_hi, &wcet, &wcet_hi) {
            (CriticalityForm::Lo, Some(budget), ..) => findings.push(invalid(
                set,
                &[name],
                TaskSetDefect::LoDualBudgets,
                budget.span,
            )),
            (CriticalityForm::Hi, Some(_), Some(lo), Some(hi))
                if exact.rational_less(hi, lo)? => {
                    findings.push(invalid(
                        set,
                        &[name],
                        TaskSetDefect::BudgetOrder,
                        task.wcet.span,
                    ));
                }
            _ => {}
        }
        if let Some(bcet) = &bcet {
            let upper = match task.criticality {
                CriticalityForm::Lo => wcet.as_ref(),
                CriticalityForm::Hi => wcet_hi.as_ref().or(wcet.as_ref()),
            };
            let exceeds = match upper {
                Some(upper) => exact.rational_less(upper, bcet)?,
                None => false,
            };
            if exceeds {
                findings.push(invalid(
                    set,
                    &[name],
                    TaskSetDefect::BcetExceedsBudget,
                    task.bcet.as_ref().map_or(task.span, |q| q.span),
                ));
            }
        }
        tasks.push(TaskInfo {
            form: task,
            values: Values {
                interval,
                deadline,
                bcet,
                wcet,
                jitter,
                blocking,
                wcet_hi,
                priority,
            },
        });
    }
    sort_by_span(&mut findings);
    Ok((SetInfo { form, tasks, unit }, findings))
}

/// The checked task set, when every task's values converted. A task whose
/// value did not convert has a refusal among the set's findings, and the set
/// is then not built: a task is never dropped from a set that is.
fn built(info: &SetInfo<'_>, exact: Exact<'_>) -> Result<Option<CheckedTaskSet>, Stop> {
    let mut tasks = Vec::with_capacity(info.tasks.len());
    for task in &info.tasks {
        let values = &task.values;
        let (Some(interval), Some(wcet), Some(deadline)) =
            (&values.interval, &values.wcet, &values.deadline)
        else {
            return Ok(None);
        };
        // A member that is written but did not convert is not defaulted.
        if (task.form.wcet_hi.is_some() && values.wcet_hi.is_none())
            || (task.form.bcet.is_some() && values.bcet.is_none())
            || (task.form.jitter.is_some() && values.jitter.is_none())
            || (task.form.blocking.is_some() && values.blocking.is_none())
        {
            return Ok(None);
        }
        let interval = exact.copy_rational(interval)?;
        let wcet = exact.copy_rational(wcet)?;
        let (criticality, wcet) = match task.form.criticality {
            CriticalityForm::Lo => (Criticality::Lo, Wcet::Single(wcet)),
            CriticalityForm::Hi => (
                Criticality::Hi,
                match &values.wcet_hi {
                    Some(hi) => Wcet::Dual {
                        lo: wcet,
                        hi: exact.copy_rational(hi)?,
                    },
                    None => Wcet::Single(wcet),
                },
            ),
        };
        tasks.push(construct::task(
            task.form.name.name.clone(),
            match task.form.arrival {
                ArrivalForm::Periodic => Arrival::Periodic { period: interval },
                ArrivalForm::Sporadic => Arrival::Sporadic {
                    min_interarrival: interval,
                },
            },
            exact.copy_rational(deadline)?,
            or_zero(values.bcet.as_ref(), exact)?,
            wcet,
            values.priority,
            criticality,
            or_zero(values.jitter.as_ref(), exact)?,
            or_zero(values.blocking.as_ref(), exact)?,
        ));
    }
    let unit = info.unit.as_ref();
    Ok(Some(construct::checked_task_set(
        info.form.name.name.clone(),
        unit.map(|(name, _)| name.clone()),
        unit.map(|(_, scale)| scale.unit()),
        unit.map(|(_, scale)| scale.dimension()),
        tasks,
    )))
}

fn rational_key(value: &Rational, exact: Exact<'_>) -> Result<String, Stop> {
    exact.rational_text(value)
}

/// Derive FR-482's node key from the normalized checked claim body. Claim and
/// task-set names, source order and source spans are excluded; all semantic
/// task premises are represented in fixed binding order.
fn claim_node_id(
    package: &str,
    task_set: &CheckedTaskSet,
    claim: &ScheduleClaim,
    exact: Exact<'_>,
) -> Result<Option<NodeKey>, Stop> {
    let Some(unit_node) = task_set.unit_node().cloned() else {
        return Ok(None);
    };
    let mut operands = Vec::new();
    macro_rules! text {
        ($value:expr) => {
            operands.push(PathSegment::Text($value.into()))
        };
    }
    macro_rules! quantity {
        ($value:expr) => {{
            operands.push(PathSegment::Text(rational_key($value, exact)?));
            operands.push(PathSegment::Node(unit_node.clone()));
        }};
    }
    text!("kind");
    match claim {
        ScheduleClaim::Schedulable(_) => text!("schedulable"),
        ScheduleClaim::Response { .. } => text!("response"),
    }
    text!("policy");
    text!(match claim {
        ScheduleClaim::Schedulable(SchedulingPolicy::FixedPriority)
        | ScheduleClaim::Response { .. } => "fixed-priority",
        ScheduleClaim::Schedulable(SchedulingPolicy::Edf) => "edf",
        ScheduleClaim::Schedulable(SchedulingPolicy::Amc) => "amc",
    });
    text!("task");
    match claim {
        ScheduleClaim::Response { task, .. } => text!(task.clone()),
        ScheduleClaim::Schedulable(_) => {}
    }
    text!("bound");
    match claim {
        ScheduleClaim::Response { bound, .. } => quantity!(bound),
        ScheduleClaim::Schedulable(_) => {}
    }
    text!("tasks");
    let mut tasks: Vec<_> = task_set.tasks().iter().collect();
    tasks.sort_by(|left, right| left.name().cmp(right.name()));
    for task in tasks {
        text!("task");
        text!("name");
        text!(task.name());
        text!("arrival");
        let interarrival = match task.arrival() {
            Arrival::Periodic { period } => {
                text!("periodic");
                period
            }
            Arrival::Sporadic { min_interarrival } => {
                text!("sporadic");
                min_interarrival
            }
        };
        text!("period");
        quantity!(interarrival);
        text!("deadline");
        quantity!(task.deadline());
        text!("bcet");
        quantity!(task.bcet());
        text!("wcet");
        let (wcet, wcet_hi) = match task.wcet() {
            Wcet::Single(wcet) => (wcet, None),
            Wcet::Dual { lo, hi } => (lo, Some(hi)),
        };
        quantity!(wcet);
        text!("wcet_hi");
        if let Some(wcet_hi) = wcet_hi {
            quantity!(wcet_hi);
        }
        text!("criticality");
        text!(match task.criticality() {
            Criticality::Lo => "lo",
            Criticality::Hi => "hi",
        });
        text!("priority");
        if let Some(priority) = task.priority() {
            text!(priority.to_string());
        }
        text!("jitter");
        quantity!(task.jitter());
        text!("blocking");
        quantity!(task.blocking());
    }
    super::derived_node_key(
        package,
        super::NodeTag::Claim,
        "schedulability",
        operands,
        0,
        exact.bounds(),
        exact.storage(),
    )
    .map(Some)
}

/// One claim over `info`: its checked form, when its bound converts, and its
/// defects paired with the declaration index that owns each span.
#[implements("FR-096-AC-1")]
#[allow(clippy::type_complexity)]
fn check_claim(
    claim: ClaimRef<'_>,
    claim_index: usize,
    info: &SetInfo<'_>,
    set_index: usize,
    units: &TimeUnits,
    rational_bits: u64,
    exact: Exact<'_>,
) -> Result<(Option<PendingClaim>, Vec<(usize, Finding)>), Stop> {
    let set = info.form.name.name.as_str();
    let task_defect = |tasks: &[&str], defect, span| (set_index, invalid(set, tasks, defect, span));
    let mut findings = Vec::new();
    let (policy, name, span) = match &claim {
        ClaimRef::Schedulable(form) => (
            match form.policy {
                PolicyForm::FixedPriority => SchedulingPolicy::FixedPriority,
                PolicyForm::Edf => SchedulingPolicy::Edf,
                PolicyForm::Amc => SchedulingPolicy::Amc,
            },
            &form.name.name,
            form.span,
        ),
        ClaimRef::Response(form) => (SchedulingPolicy::FixedPriority, &form.name.name, form.span),
    };
    match policy {
        SchedulingPolicy::Edf => {
            for task in &info.tasks {
                for (member, value, form) in [
                    (
                        TaskTimeMember::Jitter,
                        &task.values.jitter,
                        &task.form.jitter,
                    ),
                    (
                        TaskTimeMember::Blocking,
                        &task.values.blocking,
                        &task.form.blocking,
                    ),
                ] {
                    if let (Some(value), Some(form)) = (value, form) {
                        if !value.is_zero() {
                            findings.push(task_defect(
                                &[task.form.name.name.as_str()],
                                TaskSetDefect::EdfTerm(member),
                                form.span,
                            ));
                        }
                    }
                }
            }
        }
        SchedulingPolicy::FixedPriority | SchedulingPolicy::Amc => {
            let mut seen: Vec<(u64, &str)> = Vec::new();
            for task in &info.tasks {
                let task_name = task.form.name.name.as_str();
                match task.values.priority {
                    None if task.form.priority.is_none() => findings.push(task_defect(
                        &[task_name],
                        TaskSetDefect::MissingPriority,
                        task.form.name.span,
                    )),
                    None => {}
                    Some(priority) => {
                        if let Some((_, first)) = seen.iter().find(|(held, _)| *held == priority) {
                            findings.push(task_defect(
                                &[first, task_name],
                                TaskSetDefect::PriorityClash { priority },
                                task.form.name.span,
                            ));
                        } else {
                            seen.push((priority, task_name));
                        }
                    }
                }
                if policy == SchedulingPolicy::Amc {
                    if let (Some(interval), Some(deadline)) =
                        (&task.values.interval, &task.values.deadline)
                    {
                        if exact.rational_less(interval, deadline)? {
                            findings.push(task_defect(
                                &[task_name],
                                TaskSetDefect::AmcDeadlineBeyondPeriod,
                                task.form.deadline.span,
                            ));
                        }
                    }
                }
            }
        }
    }
    let claim = match &claim {
        ClaimRef::Schedulable(_) => Some(ScheduleClaim::Schedulable(policy)),
        ClaimRef::Response(form) => {
            if !info
                .tasks
                .iter()
                .any(|task| task.form.name.name == form.task.name)
            {
                findings.push((
                    claim_index,
                    Finding::Cause(TemporalCause::UnknownResponseTask {
                        claim: form.name.name.clone(),
                        task_set: set.to_owned(),
                        task: form.task.name.clone(),
                        span: form.task.span,
                    }),
                ));
            }
            let bound = Converter {
                units,
                unit: info.unit.as_ref().map(|(_, scale)| scale),
                rational_bits,
                exact,
            }
            .convert(&SignedQuantityForm {
                negative: false,
                quantity: form.bound.clone(),
                span: form.bound.span,
            })?;
            match bound {
                Ok(bound) => Some(ScheduleClaim::Response {
                    task: form.task.name.clone(),
                    bound,
                }),
                Err(finding) => {
                    findings.push((claim_index, finding));
                    None
                }
            }
        }
    };
    findings.sort_by_key(|(_, finding)| finding.span().start);
    Ok((
        claim.map(|claim| PendingClaim {
            name: name.clone(),
            task_set: set.to_owned(),
            claim,
            span,
        }),
        findings,
    ))
}

/// A checked claim before its node identity and occurrence are known.
struct PendingClaim {
    name: String,
    task_set: String,
    claim: ScheduleClaim,
    span: Span,
}

fn sort_by_span(findings: &mut [Finding]) {
    // Stable: defects at one span keep the order they were found in.
    findings.sort_by_key(|finding| finding.span().start);
}

enum ClaimRef<'f> {
    Schedulable(&'f SchedulableForm),
    Response(&'f ResponseForm),
}

/// Check a unit's task-set family.
pub(super) fn check(
    declarations: &[TaskSetDeclaration],
    units: &TimeUnits,
    rational_bits: u64,
    package_name: &str,
    exact: Exact<'_>,
) -> Result<Checked, Stop> {
    let mut model = TaskSetsDraft::default();
    let mut findings = Vec::new();
    let mut first_of: BTreeMap<&str, Span> = BTreeMap::new();
    let mut claim_ordinals: BTreeMap<NodeKey, u64> = BTreeMap::new();
    for (index, declaration) in declarations.iter().enumerate() {
        let TaskSetDeclaration::Taskset(form) = declaration else {
            continue;
        };
        let (info, mut own) = analyse(form, units, rational_bits, exact)?;
        let duplicate = first_of.get(form.name.name.as_str()).copied();
        if let Some(first) = duplicate {
            own.insert(
                0,
                Finding::Cause(TemporalCause::DuplicateTaskSet {
                    name: form.name.name.clone(),
                    first,
                    span: form.name.span,
                }),
            );
            sort_by_span(&mut own);
        } else {
            first_of.insert(form.name.name.as_str(), form.name.span);
        }
        findings.extend(own.into_iter().map(|finding| (index, finding)));
        let checked_set = built(&info, exact)?;
        if duplicate.is_some() {
            // Its claims resolve to the first task set of the name.
            model
                .task_sets
                .extend(checked_set.map(|checked_set| (checked_set, form.span)));
            continue;
        }
        for (claim_index, declaration) in declarations.iter().enumerate() {
            let claim = match declaration {
                TaskSetDeclaration::Schedulable(claim) if claim.task_set.name == form.name.name => {
                    ClaimRef::Schedulable(claim)
                }
                TaskSetDeclaration::Response(claim) if claim.task_set.name == form.name.name => {
                    ClaimRef::Response(claim)
                }
                TaskSetDeclaration::Taskset(_)
                | TaskSetDeclaration::Schedulable(_)
                | TaskSetDeclaration::Response(_)
                | TaskSetDeclaration::Release(_)
                | TaskSetDeclaration::ModeSwitch(_) => continue,
            };
            let (checked, defects) = check_claim(
                claim,
                claim_index,
                &info,
                index,
                units,
                rational_bits,
                exact,
            )?;
            findings.extend(defects);
            if let Some(pending) = checked {
                let mut node_id = None;
                let mut occurrence = 0;
                if let Some(task_set) = checked_set.as_ref() {
                    node_id = claim_node_id(package_name, task_set, &pending.claim, exact)?;
                    if let Some(node_id) = &node_id {
                        let ordinal = claim_ordinals.entry(node_id.clone()).or_default();
                        occurrence = *ordinal;
                        *ordinal = ordinal.saturating_add(1);
                    }
                }
                model.claims.push((
                    construct::checked_schedule_claim(
                        pending.name,
                        pending.task_set,
                        pending.claim,
                        node_id,
                        occurrence,
                    ),
                    pending.span,
                ));
            }
        }
        model
            .task_sets
            .extend(checked_set.map(|checked_set| (checked_set, form.span)));
    }
    // A claim over a task set the unit does not declare.
    for (index, declaration) in declarations.iter().enumerate() {
        let (claim, set) = match declaration {
            TaskSetDeclaration::Schedulable(claim) => (&claim.name.name, &claim.task_set),
            TaskSetDeclaration::Response(claim) => (&claim.name.name, &claim.task_set),
            TaskSetDeclaration::Taskset(_)
            | TaskSetDeclaration::Release(_)
            | TaskSetDeclaration::ModeSwitch(_) => continue,
        };
        if !first_of.contains_key(set.name.as_str()) {
            findings.push((
                index,
                Finding::Cause(TemporalCause::MissingTaskSet {
                    claim: claim.clone(),
                    name: set.name.clone(),
                    span: set.span,
                }),
            ));
        }
    }
    model.claims.sort_by_key(|(_, span)| span.start);
    Ok(Checked { model, findings })
}
