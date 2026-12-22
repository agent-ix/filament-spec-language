// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-754: bounded candidate enumeration for value synthesis.

use filament_exact::{
    Integer, IntegerArithmetic, IntegerInterval, NodeKey, Outcome, Stop, Value as ExactValue,
    ValueType,
};
use filament_semantic_value::{declaration::TypeEnvironment, enumeration::EnumMemberIndex};
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::ModelKeyExpansionError;
use fsl_foundation::stop_record::StopCause as RecordCause;
use fsl_foundation::Code;
use ix_trace_rs::implements;
use serde::Serialize;
use serde_json::Value;
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::path::Path;

use super::overrides::{admit, effective_limits, refuse_request_clocks, RequestLimits, RunRoute};

const DEFAULT_MAX_CANDIDATES: u64 = 10_000_000;

/// The candidate limit applied while enumerating a bounded domain.
#[derive(Clone, Debug)]
pub(super) struct SearchLimits {
    pub(super) max_candidates: Option<u64>,
    cancel: Option<filament_exact::Cancel>,
}

impl Default for SearchLimits {
    fn default() -> Self {
        Self {
            max_candidates: Some(DEFAULT_MAX_CANDIDATES),
            cancel: None,
        }
    }
}

impl SearchLimits {
    fn cancellation(&self) -> Option<filament_exact::CancelCause> {
        self.cancel.as_ref().and_then(filament_exact::Cancel::cause)
    }

    /// The limit that stops the search before the next candidate is evaluated.
    fn stop_before(&self, visited: u64) -> Option<StopCause> {
        if let Some(cause) = self.cancellation() {
            return Some(StopCause::Cancelled(cause));
        }
        if let Some(maximum) = self.max_candidates.filter(|maximum| visited >= *maximum) {
            return Some(StopCause::Candidates(maximum));
        }
        None
    }
}

/// Why a bounded run stopped before it finished.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum StopCause {
    /// `synthesis.max_candidates` candidates were enumerated.
    Candidates(u64),
    /// The caller-owned route was cancelled.
    Cancelled(filament_exact::CancelCause),
    /// A value, storage or live-frame bound stopped an evaluation: the stop
    /// record's cause, bound and the setting that raises it.
    Bound {
        limit: &'static str,
        value: u64,
        setting: &'static str,
    },
}

impl StopCause {
    /// FSpec FR-823's `cause` member: FR-801's `limit-reached` or the deadline.
    fn into_value(self) -> Value {
        let limit_reached = |limit: &str, value: u64, setting: String| {
            serde_json::json!({
                "kind": "limit-reached",
                "limit": limit,
                "value": value,
                "setting": setting,
            })
        };
        match self {
            Self::Candidates(value) => limit_reached(
                "max_candidates",
                value,
                "synthesis.max_candidates".to_owned(),
            ),
            Self::Cancelled(cause) => serde_json::json!({
                "kind": "cancelled",
                "cause": super::cancel_cause_name(cause),
            }),
            Self::Bound {
                limit,
                value,
                setting,
            } => limit_reached(limit, value, setting.to_owned()),
        }
    }
}

/// What stopped one evaluation.
pub(super) enum Halt {
    /// A limit stopped the run: it reports `incomplete` with this cause.
    Stop(StopCause),
    /// The request cannot be run: it is refused.
    Refuse(Box<super::RunCause>),
}

impl From<super::RunCause> for Halt {
    fn from(cause: super::RunCause) -> Self {
        Self::Refuse(Box::new(cause))
    }
}

/// Keep kernel Stops on the error path; only search caps produce incomplete
/// synthesis outcomes.
fn halt(ctx: &EvalContext<'_>, stop: Stop, at: Option<&filament_eval::StopRecord>) -> Halt {
    use filament_exact::PhysicalStop;
    match ctx.portable_stop(stop.clone(), at) {
        Ok(_) => Halt::from(super::ctx_stop(ctx, stop)),
        Err(fsl_foundation::stop_record::NotAStop(Stop::Physical(PhysicalStop::Allocation {
            requested_bytes,
        }))) => Halt::from(super::RunCause::NativeConstruction {
            requested: requested_bytes,
            location: None,
        }),
        Err(fsl_foundation::stop_record::NotAStop(refused_stop)) => Halt::from(refused(
            "/request/synthesis",
            format!("checked synthesis expression did not complete: {refused_stop:?}"),
        )),
    }
}

fn cancellation_failure(
    ctx: &EvalContext<'_>,
    cause: filament_exact::CancelCause,
) -> super::RunCause {
    super::ctx_stop(ctx, Stop::Cancelled { cause })
}

/// What a candidate construction failure does to the run: a kernel stop as
/// [`halt`]; any other construction failure refuses it.
fn key_halt(ctx: &EvalContext<'_>, error: ModelKeyExpansionError) -> Halt {
    use fsl_eval::simulation::model::ModelKeyError;
    match error {
        ModelKeyExpansionError::Key(ModelKeyError::Stopped(stop)) => halt(ctx, stop, None),
        ModelKeyExpansionError::Expansion(stop) => match stop.into_kernel_stop() {
            Ok(stop) => halt(ctx, stop, None),
            Err(stop) => Halt::from(refused(
                "/request/synthesis",
                format!("record candidate construction: {stop:?}"),
            )),
        },
        other => Halt::from(refused(
            "/request/synthesis",
            format!("record candidate construction: {other}"),
        )),
    }
}

/// The disposition of a bounded value search.
#[derive(Debug)]
enum SearchDisposition {
    /// The first satisfying candidate and its precomputed objective, if any.
    Candidate(ExactValue, Option<Integer>),
    /// Every value in the finite domain was visited without a match.
    NoCandidate,
    /// A request limit stopped the search before its finite domain was done.
    Incomplete(StopCause),
}

/// One bounded value search result, including the number of visited values.
#[derive(Debug)]
struct SearchResult {
    disposition: SearchDisposition,
    visited: u64,
}

/// The synthesis outcome's always-present `explored` object (FSpec FR-823).
#[derive(Clone, Debug, Serialize)]
struct Explored {
    visited: u64,
}

/// The synthesis outcome's always-present `limits` object (FSpec FR-823).
#[derive(Clone, Debug, Serialize)]
struct OutcomeLimits {
    #[serde(rename = "synthesis.max_candidates")]
    max_candidates: u64,
}

/// A lineage entry identifying one candidate and both in-process engines.
#[derive(Clone, Debug, Serialize)]
struct Lineage {
    node: Value,
    index: u64,
    symmetry: String,
    synthesizer: &'static str,
    checker: &'static str,
}

/// The strict value-synthesis outcome document. Optional members serialize as
/// `null`, so each status keeps FR-823's one closed key set.
#[derive(Clone, Debug, Serialize)]
pub(super) struct SynthesisOutcomeDocument {
    format: &'static str,
    package: String,
    declaration: String,
    status: String,
    check: Option<String>,
    candidate: Option<Value>,
    objective: Option<Value>,
    optimal: Option<bool>,
    explored: Explored,
    lineage: Option<Lineage>,
    counterexample: Option<Value>,
    limits: OutcomeLimits,
    cause: Option<Value>,
}

impl SynthesisOutcomeDocument {
    /// Build the common outcome envelope, including the complete limit set.
    pub(super) fn new(
        package: impl Into<String>,
        declaration: impl Into<String>,
        status: impl Into<String>,
        visited: u64,
        max_candidates: u64,
    ) -> Self {
        Self {
            format: "filament.synthesis-outcome/v1",
            package: package.into(),
            declaration: declaration.into(),
            status: status.into(),
            check: None,
            candidate: None,
            objective: None,
            optimal: None,
            explored: Explored { visited },
            lineage: None,
            counterexample: None,
            limits: OutcomeLimits { max_candidates },
            cause: None,
        }
    }

    /// Attach the independent check result and its typed candidate value.
    #[cfg(test)]
    pub(super) fn with_candidate(
        mut self,
        value: Value,
        check: impl Into<String>,
        optimal: Option<bool>,
    ) -> Self {
        self.candidate = Some(value);
        self.check = Some(check.into());
        self.optimal = optimal;
        self
    }

    /// Attach the expression and evaluated value for an authored objective.
    pub(super) fn with_objective(mut self, objective: Value) -> Self {
        self.objective = Some(objective);
        self
    }

    /// Attach the source node and deterministic candidate lineage.
    #[cfg(test)]
    pub(super) fn with_lineage(
        mut self,
        node: Value,
        index: u64,
        symmetry: impl Into<String>,
    ) -> Self {
        self.lineage = Some(Lineage {
            node,
            index,
            symmetry: symmetry.into(),
            synthesizer: "filament.synthesis.enumerate/v1",
            checker: "filament.native.value-validity/v1",
        });
        self
    }

    /// Attach a checker's replayable counterexample.
    pub(super) fn with_counterexample(mut self, value: Value) -> Self {
        self.counterexample = Some(value);
        self
    }

    /// Attach a limit, cancellation, or engine cause.
    pub(super) fn with_cause(mut self, value: Value) -> Self {
        self.cause = Some(value);
        self
    }

    /// Serialize the closed document to its JSON value.
    pub(super) fn into_value(self) -> Value {
        serde_json::to_value(self).expect("the synthesis outcome is serializable")
    }
}

/// FSpec FR-194's objective direction.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Direction {
    Minimize,
    Maximize,
}

impl Direction {
    #[ix_trace_rs::string_edge]
    pub(super) fn parse(name: &str) -> Option<Self> {
        match name {
            "minimize" => Some(Self::Minimize),
            "maximize" => Some(Self::Maximize),
            _ => None,
        }
    }

    fn as_str(self) -> &'static str {
        match self {
            Self::Minimize => "minimize",
            Self::Maximize => "maximize",
        }
    }
}

/// The authored objective of a value synthesis.
pub(super) struct ObjectiveSpec<'a> {
    pub(super) direction: Direction,
    /// The objective expression's source spelling (`objective.text`).
    pub(super) text: &'a str,
    /// Whether the objective is the candidate itself, so the candidate's own
    /// value order is the cost order and no objective is evaluated to rank.
    pub(super) is_candidate: bool,
    /// A required bounded integer field read directly from the candidate.
    field: Option<&'a str>,
}

impl<'a> ObjectiveSpec<'a> {
    fn read(projected: &'a fsl_package::BareSynthesis<ValueType>) -> super::Result<Option<Self>> {
        use filament_checked::node::NodeKind;

        let Some(objective) = projected.objective() else {
            return Ok(None);
        };
        let direction = Direction::parse(objective.direction())
            .ok_or_else(|| refused("/request/synthesis/objective", "unknown direction"))?;
        let expr = objective.expression();
        let root = expr.root();
        let field = match expr.kind(root) {
            Some(NodeKind::Field {
                operand,
                field,
                optional: false,
            }) if matches!(expr.value_type(root), Some(ValueType::Int(_)))
                && matches!(expr.kind(*operand), Some(NodeKind::Local(slot))
                        if Some(*slot) == expr.local_slot(projected.candidate())) =>
            {
                Some(field.name())
            }
            _ => None,
        };
        Ok(Some(Self {
            direction,
            text: objective.text(),
            is_candidate: objective.is_candidate(),
            field,
        }))
    }

    fn needs_ranking(&self) -> bool {
        !self.is_candidate && self.field.is_none()
    }
}

/// The two evaluations of a checked value synthesis on one candidate.
pub(super) trait CandidateEvaluator {
    /// The `satisfies` block's value.
    fn block(&mut self, candidate: &ExactValue) -> Result<ExactValue, Halt>;
    /// The objective expression's value.
    fn objective(&mut self, candidate: &ExactValue) -> Result<ExactValue, Halt>;
}

/// The domain values in ascending order, copying and advancing each integer
/// under the evaluation's bounds and storage owner.
fn ascending<'a>(
    domain: &IntegerInterval,
    ctx: &'a RefCell<EvalContext<'_>>,
) -> Result<CandidateOrder<'a>, Halt> {
    let (first, upper) = {
        let ctx = ctx.borrow();
        (
            domain
                .lower()
                .checked_copy(ctx.bounds(), ctx.builder())
                .map_err(|stop| halt(&ctx, stop, None))?,
            domain
                .upper()
                .checked_copy(ctx.bounds(), ctx.builder())
                .map_err(|stop| halt(&ctx, stop, None))?,
        )
    };
    let mut current = Some(first);
    let mut pending_stop = None;
    Ok(Box::new(std::iter::from_fn(move || {
        if let Some(stop) = pending_stop.take() {
            return Some(Err(stop));
        }
        let value = current.take()?;
        if value > upper {
            return None;
        }
        if value < upper {
            let one = Integer::one();
            let ctx = ctx.borrow();
            match filament_exact::evaluate_integer_arithmetic(
                IntegerArithmetic::Add(&value, &one),
                None,
                ctx.bounds(),
                ctx.builder(),
            ) {
                Outcome::Completed(next) => current = Some(next),
                Outcome::Stopped(stop) => pending_stop = Some(halt(&ctx, stop, None)),
            }
        }
        Some(Ok((ExactValue::Integer(value), None)))
    })))
}

/// The domain values in descending order, copying and advancing each integer
/// under the evaluation's bounds and storage owner.
fn descending<'a>(
    domain: &IntegerInterval,
    ctx: &'a RefCell<EvalContext<'_>>,
) -> Result<CandidateOrder<'a>, Halt> {
    let (first, lower) = {
        let ctx = ctx.borrow();
        (
            domain
                .upper()
                .checked_copy(ctx.bounds(), ctx.builder())
                .map_err(|stop| halt(&ctx, stop, None))?,
            domain
                .lower()
                .checked_copy(ctx.bounds(), ctx.builder())
                .map_err(|stop| halt(&ctx, stop, None))?,
        )
    };
    let mut current = Some(first);
    let mut pending_stop = None;
    Ok(Box::new(std::iter::from_fn(move || {
        if let Some(stop) = pending_stop.take() {
            return Some(Err(stop));
        }
        let value = current.take()?;
        if value < lower {
            return None;
        }
        if value > lower {
            let one = Integer::one();
            let ctx = ctx.borrow();
            match filament_exact::evaluate_integer_arithmetic(
                IntegerArithmetic::Subtract(&value, &one),
                None,
                ctx.bounds(),
                ctx.builder(),
            ) {
                Outcome::Completed(next) => current = Some(next),
                Outcome::Stopped(stop) => pending_stop = Some(halt(&ctx, stop, None)),
            }
        }
        Some(Ok((ExactValue::Integer(value), None)))
    })))
}

/// Visit `order` and evaluate each value once, stopping at the first value the
/// caller's native checked-expression path accepts. Candidate limits stop
/// before the next candidate is evaluated.
type Candidate = Result<(ExactValue, Option<Integer>), Halt>;
type CandidateOrder<'a> = Box<dyn Iterator<Item = Candidate> + 'a>;

fn integer_domain_order<'a>(
    domain: &IntegerInterval,
    ctx: &'a RefCell<EvalContext<'_>>,
    ascending: bool,
) -> CandidateOrder<'a> {
    let (first, end) = {
        let context = ctx.borrow();
        let (first, end) = if ascending {
            (domain.lower(), domain.upper())
        } else {
            (domain.upper(), domain.lower())
        };
        (
            first
                .checked_copy(context.bounds(), context.builder())
                .map_err(|stop| halt(&context, stop, None)),
            end.checked_copy(context.bounds(), context.builder())
                .map_err(|stop| halt(&context, stop, None)),
        )
    };
    let first = match first {
        Ok(value) => value,
        Err(error) => return Box::new(std::iter::once(Err(error))),
    };
    let end = match end {
        Ok(value) => value,
        Err(error) => return Box::new(std::iter::once(Err(error))),
    };
    let step = Integer::one();
    let mut next = Some(first);
    Box::new(std::iter::from_fn(move || {
        let value = next.take()?;
        if (ascending && value > end) || (!ascending && value < end) {
            return None;
        }
        if value == end {
            return Some(Ok((ExactValue::Integer(value), None)));
        }
        let context = ctx.borrow();
        next = match filament_exact::evaluate_integer_arithmetic(
            if ascending {
                filament_exact::IntegerArithmetic::Add(&value, &step)
            } else {
                filament_exact::IntegerArithmetic::Subtract(&value, &step)
            },
            None,
            context.bounds(),
            context.builder(),
        ) {
            filament_exact::Outcome::Completed(next) => Some(next),
            filament_exact::Outcome::Stopped(stop) => {
                return Some(Err(halt(&context, stop, None)));
            }
        };
        Some(Ok((ExactValue::Integer(value), None)))
    }))
}

fn search_domain(
    mut order: impl Iterator<Item = Candidate>,
    limits: SearchLimits,
    mut satisfies: impl FnMut(&ExactValue) -> Result<bool, Halt>,
) -> Result<SearchResult, super::RunCause> {
    let mut visited = 0_u64;
    let result = |disposition, visited: u64| -> Result<SearchResult, super::RunCause> {
        Ok(SearchResult {
            disposition,
            visited,
        })
    };
    loop {
        let stop = limits.stop_before(visited);
        if let Some(cause) = stop.as_ref().filter(|_| order.size_hint().0 > 0) {
            return result(SearchDisposition::Incomplete(cause.clone()), visited);
        }
        let candidate = order.next();
        if let Some(cause) = limits.cancellation() {
            return result(
                SearchDisposition::Incomplete(StopCause::Cancelled(cause)),
                visited,
            );
        }
        let Some(candidate) = candidate else {
            break;
        };
        let (candidate, objective) = match candidate {
            Ok(candidate) => candidate,
            Err(Halt::Stop(cause)) => return result(SearchDisposition::Incomplete(cause), visited),
            Err(Halt::Refuse(refusal)) => return Err(*refusal),
        };
        if let Some(cause) = stop {
            return result(SearchDisposition::Incomplete(cause), visited);
        }
        visited = visited.saturating_add(1);
        let evaluated = satisfies(&candidate);
        if let Some(cause) = limits.cancellation() {
            return result(
                SearchDisposition::Incomplete(StopCause::Cancelled(cause)),
                visited,
            );
        }
        let accepted = match evaluated {
            Ok(accepted) => accepted,
            Err(Halt::Stop(cause)) => return result(SearchDisposition::Incomplete(cause), visited),
            Err(Halt::Refuse(refusal)) => return Err(*refusal),
        };
        if accepted {
            return result(SearchDisposition::Candidate(candidate, objective), visited);
        }
    }
    result(SearchDisposition::NoCandidate, visited)
}

/// A domain value with the objective value that ranks it.
struct Ranked {
    candidate: ExactValue,
    key: Integer,
}

/// The domain in FSpec FR-194's cost order, or the candidate limit that
/// stopped ranking.
enum Ranking {
    Ordered(Vec<Ranked>),
    Stopped { cause: StopCause },
}

/// Evaluate the objective on every domain value and order the values by it:
/// nondecreasing for `minimize`, nonincreasing for `maximize`, ties by the
/// canonical value order. The candidate limit applies during enumeration.
fn rank_by_objective(
    mut domain: impl Iterator<Item = Candidate>,
    direction: Direction,
    limits: SearchLimits,
    evaluator: &mut impl CandidateEvaluator,
    ctx: &RefCell<EvalContext<'_>>,
) -> Result<Ranking, super::RunCause> {
    let mut ranked = Vec::new();
    loop {
        let done = u64::try_from(ranked.len()).unwrap_or(u64::MAX);
        let stop = limits.stop_before(done);
        if let Some(cause) = stop.as_ref().filter(|_| domain.size_hint().0 > 0) {
            return Ok(Ranking::Stopped {
                cause: cause.clone(),
            });
        }
        let candidate = domain.next();
        if let Some(cause) = limits.cancellation() {
            return Ok(Ranking::Stopped {
                cause: StopCause::Cancelled(cause),
            });
        }
        let Some(candidate) = candidate else {
            break;
        };
        let (candidate, _) = match candidate {
            Ok(candidate) => candidate,
            Err(Halt::Stop(cause)) => return Ok(Ranking::Stopped { cause }),
            Err(Halt::Refuse(refusal)) => return Err(*refusal),
        };
        if let Some(cause) = stop {
            return Ok(Ranking::Stopped { cause });
        }
        let evaluated = evaluator.objective(&candidate);
        if let Some(cause) = limits.cancellation() {
            return Ok(Ranking::Stopped {
                cause: StopCause::Cancelled(cause),
            });
        }
        match evaluated {
            Ok(filament_exact::Value::Integer(key)) => ranked.push(Ranked { candidate, key }),
            Ok(other) => {
                return Err(not_routed(
                    "/request/synthesis/objective",
                    format!(
                        "ranking candidates by the objective value {other:?} is not implemented yet"
                    ),
                ));
            }
            Err(Halt::Stop(cause)) => {
                return Ok(Ranking::Stopped { cause });
            }
            Err(Halt::Refuse(refusal)) => return Err(*refusal),
        }
    }
    ranked = match pollable_rank_sort(ranked, direction, ctx) {
        Ok(ranked) => ranked,
        Err(Halt::Stop(cause)) => return Ok(Ranking::Stopped { cause }),
        Err(Halt::Refuse(refusal)) => return Err(*refusal),
    };
    Ok(Ranking::Ordered(ranked))
}

fn poll_value_context(ctx: &RefCell<EvalContext<'_>>) -> Result<(), Halt> {
    let ctx = ctx.borrow();
    ctx.bounds().poll().map_err(|stop| halt(&ctx, stop, None))
}

fn pollable_rank_sort(
    ranked: Vec<Ranked>,
    direction: Direction,
    ctx: &RefCell<EvalContext<'_>>,
) -> Result<Vec<Ranked>, Halt> {
    let len = ranked.len();
    let mut source = Vec::with_capacity(len);
    for entry in ranked {
        poll_value_context(ctx)?;
        source.push(Some(entry));
    }
    let mut width = 1_usize;
    while width < len {
        let mut destination = Vec::with_capacity(len);
        let mut start = 0_usize;
        while start < len {
            let middle = start.saturating_add(width).min(len);
            let end = middle.saturating_add(width).min(len);
            let (mut left, mut right) = (start, middle);
            while left < middle && right < end {
                poll_value_context(ctx)?;
                let left_key = &source[left]
                    .as_ref()
                    .expect("each merge source is present")
                    .key;
                let right_key = &source[right]
                    .as_ref()
                    .expect("each merge source is present")
                    .key;
                let order = match direction {
                    Direction::Minimize => left_key.cmp(right_key),
                    Direction::Maximize => right_key.cmp(left_key),
                };
                poll_value_context(ctx)?;
                if !order.is_gt() {
                    destination.push(source[left].take());
                    left += 1;
                } else {
                    destination.push(source[right].take());
                    right += 1;
                }
            }
            while left < middle {
                poll_value_context(ctx)?;
                destination.push(source[left].take());
                left += 1;
            }
            while right < end {
                poll_value_context(ctx)?;
                destination.push(source[right].take());
                right += 1;
            }
            start = end;
        }
        source = destination;
        width = width.saturating_mul(2);
    }
    let mut sorted = Vec::with_capacity(len);
    for ranked in source {
        poll_value_context(ctx)?;
        sorted.push(ranked.expect("the merge pass retains every ranked entry"));
    }
    Ok(sorted)
}

/// One value synthesis to run, whichever route read it.
pub(super) struct ValueRun<'a, 'b> {
    pub(super) package: &'a str,
    pub(super) declaration: &'a str,
    pub(super) node: Value,
    pub(super) domain: &'a ValueType,
    pub(super) types: &'a TypeEnvironment,
    pub(super) enum_members: &'a EnumMemberIndex,
    pub(super) record_field_orders: &'a dyn Fn() -> BTreeMap<NodeKey, Vec<String>>,
    /// The search's execution context, shared with the searcher's
    /// evaluations so the search has one step counter.
    pub(super) ctx: &'a RefCell<EvalContext<'b>>,
    pub(super) limits: SearchLimits,
    pub(super) objective: Option<ObjectiveSpec<'a>>,
}

impl<'a> ValueRun<'a, '_> {
    fn candidates(&self) -> Result<CandidateOrder<'a>, Halt> {
        if let ValueType::Int(interval) = self.domain {
            return match &self.objective {
                Some(objective)
                    if objective.is_candidate && objective.direction == Direction::Maximize =>
                {
                    descending(interval, self.ctx)
                }
                _ => ascending(interval, self.ctx),
            };
        }
        if !matches!(self.domain, ValueType::Composite(_)) {
            return Err(refused(
                "/request/synthesis/declaration",
                "the value synthesis runner requires a finite integer domain or a supported finite record domain",
            ).into());
        }
        let objective = self.objective.as_ref().and_then(|objective| {
            objective
                .field
                .map(|field| (field, objective.direction == Direction::Maximize))
        });
        let mut domain = fsl_eval::simulation::model::finite_record_domain(
            self.domain,
            self.types,
            &(self.record_field_orders)(),
            objective,
            &self.ctx.borrow(),
        )
        .map_err(|error| key_halt(&self.ctx.borrow(), error))?
        .ok_or_else(|| {
            not_routed(
                "/request/synthesis/declaration",
                "record value synthesis currently supports bounded integer, Boolean, enum and bounded Text fields",
            )
        })?;
        let ctx = self.ctx;
        let order = (0..domain.count()).map(move |index| {
            let candidate = domain
                .candidate(index, &ctx.borrow())
                .map_err(|error| key_halt(&ctx.borrow(), error))?;
            candidate.ok_or_else(|| {
                refused(
                    "/request/synthesis",
                    "failed to construct an in-domain record candidate",
                )
                .into()
            })
        });
        Ok(Box::new(order))
    }
}

/// An `incomplete` best candidate whose independent check did not run.
fn unchecked(
    mut document: SynthesisOutcomeDocument,
    cause: StopCause,
) -> (SynthesisOutcomeDocument, u8) {
    document.status = "incomplete".to_owned();
    document.check = Some("unchecked".to_owned());
    document.optimal = Some(false);
    document = document.with_cause(cause.into_value());
    (document, 22)
}

/// Run the bounded search in cost order through `searcher`, check the reported
/// candidate through `checker`, and finish FSpec FR-823's outcome document and
/// exit code. Both the source and the package route end here, so one request
/// has one outcome whichever route read it. On the source route `checker` is
/// the emitted package's strict read; on the package route there is no other
/// route, so it is a second strict read of the node with its own context, a
/// re-read and re-evaluation check. A candidate is `validated` only when the
/// two evaluations agree on it.
#[implements("FSpec-FR-194-AC-4", "FSpec-FR-194-AC-5")]
fn run_value_synthesis(
    run: ValueRun<'_, '_>,
    searcher: &mut impl CandidateEvaluator,
    checker: &mut impl CandidateEvaluator,
) -> super::Result<(SynthesisOutcomeDocument, u8)> {
    let limits = run.limits.clone();
    let mut document = SynthesisOutcomeDocument::new(
        run.package,
        run.declaration,
        "",
        0,
        limits.max_candidates.unwrap_or(DEFAULT_MAX_CANDIDATES),
    );
    if let Some(cause) = limits.stop_before(0) {
        match cause {
            StopCause::Cancelled(cause) => {
                let ctx = run.ctx.borrow();
                return Err(cancellation_failure(&ctx, cause));
            }
            cause => {
                document.status = "incomplete".to_owned();
                return Ok((document.with_cause(cause.into_value()), 22));
            }
        }
    }
    let candidates = run.candidates();
    if let Some(cause) = limits.cancellation() {
        let ctx = run.ctx.borrow();
        return Err(cancellation_failure(&ctx, cause));
    }
    let candidates = match candidates {
        Ok(candidates) => candidates,
        Err(Halt::Stop(cause)) => {
            document.status = "incomplete".to_owned();
            return Ok((document.with_cause(cause.into_value()), 22));
        }
        Err(Halt::Refuse(refusal)) => return Err(*refusal),
    };
    let order: CandidateOrder<'_> = match &run.objective {
        Some(objective) if objective.needs_ranking() => {
            match rank_by_objective(
                candidates,
                objective.direction,
                limits.clone(),
                searcher,
                run.ctx,
            )? {
                Ranking::Ordered(ranked) => Box::new(
                    ranked
                        .into_iter()
                        .map(|entry| Ok((entry.candidate, Some(entry.key)))),
                ),
                Ranking::Stopped { cause } => match cause {
                    StopCause::Cancelled(cause) => {
                        let ctx = run.ctx.borrow();
                        return Err(cancellation_failure(&ctx, cause));
                    }
                    cause => {
                        document.status = "incomplete".to_owned();
                        document = document.with_cause(cause.into_value());
                        return Ok((document, 22));
                    }
                },
            }
        }
        _ => candidates,
    };
    let result = search_domain(order, limits.clone(), |candidate| {
        match searcher.block(candidate)? {
            filament_exact::Value::Boolean(holds) => Ok(holds),
            other => Err(Halt::from(refused(
                "/request/synthesis",
                format!("satisfies expression returned {other:?}"),
            ))),
        }
    })?;
    document.explored.visited = result.visited;
    let (value, ranked_key) = match result.disposition {
        SearchDisposition::NoCandidate => {
            document.status = "no-candidate".to_owned();
            return Ok((document, 10));
        }
        SearchDisposition::Incomplete(cause) => match cause {
            StopCause::Cancelled(cause) => {
                let ctx = run.ctx.borrow();
                return Err(cancellation_failure(&ctx, cause));
            }
            cause => {
                document.status = "incomplete".to_owned();
                document = document.with_cause(cause.into_value());
                return Ok((document, 22));
            }
        },
        SearchDisposition::Candidate(value, ranked_key) => (value, ranked_key),
    };
    document.status = "candidate".to_owned();
    document.candidate = Some(
        fsl_eval::simulation::model::package_value_json(&value, run.types, run.enum_members)
            .ok_or_else(|| {
                refused(
                    "/request/synthesis",
                    "candidate has no typed value encoding",
                )
            })?,
    );
    document.lineage = Some(Lineage {
        node: run.node,
        index: result.visited.saturating_sub(1),
        symmetry: "identity".to_owned(),
        synthesizer: "filament.synthesis.enumerate/v1",
        checker: "filament.native.value-validity/v1",
    });
    let searched_objective = match &run.objective {
        Some(objective) if objective.is_candidate => match &value {
            ExactValue::Integer(key) => Some(key),
            _ => {
                return Err(refused(
                    "/request/synthesis/objective",
                    "expected an integer",
                ))
            }
        },
        Some(_) => ranked_key.as_ref(),
        None => None,
    };
    if let (Some(objective), Some(key)) = (&run.objective, searched_objective) {
        let ctx = run.ctx.borrow();
        let rendered = integer_value(key, &ctx).map_err(|stop| super::ctx_stop(&ctx, stop))?;
        document = document.with_objective(serde_json::json!({
            "direction": objective.direction.as_str(),
            "expression": objective.text,
            "value": rendered,
        }));
    }
    if let Some(cause) = limits.cancellation() {
        let ctx = run.ctx.borrow();
        return Err(cancellation_failure(&ctx, cause));
    }
    let checked = {
        let ctx = run.ctx.borrow();
        check_candidate(checker, &value, searched_objective, &ctx)
    };
    if let Some(cause) = limits.cancellation() {
        let ctx = run.ctx.borrow();
        return Err(cancellation_failure(&ctx, cause));
    }
    let verdict = match checked {
        Ok(verdict) => verdict,
        Err(CheckCandidateStop::Search(cause)) => return Ok(unchecked(document, cause)),
        Err(CheckCandidateStop::Kernel(stop)) => {
            let ctx = run.ctx.borrow();
            return Err(super::ctx_stop(&ctx, stop));
        }
    };
    match verdict {
        Verdict::Agrees => {
            document.check = Some("validated".to_owned());
            if run.objective.is_some() {
                document.optimal = Some(true);
            }
            Ok((document, 0))
        }
        Verdict::Disagrees(record) => {
            document.check = Some("rejected".to_owned());
            document = document.with_counterexample(record);
            Ok((document, 30))
        }
    }
}

/// What the independent check found.
enum Verdict {
    /// The checker's evaluation agrees with the search's on every value.
    Agrees,
    /// The two evaluations differ; the record holds both values.
    Disagrees(Value),
}

enum CheckCandidateStop {
    Search(StopCause),
    Kernel(filament_exact::Stop),
}

/// Evaluate the `satisfies` block, and the objective when the search ranked by
/// one, on `candidate` through `checker` and compare with what the search
/// found. A limit stopping the checker is the only `Err`: an undefined or
/// failing checker evaluation is a disagreement with the search's defined one.
fn check_candidate(
    checker: &mut impl CandidateEvaluator,
    candidate: &ExactValue,
    searched_objective: Option<&Integer>,
    ctx: &EvalContext<'_>,
) -> Result<Verdict, CheckCandidateStop> {
    let defined = |evaluated: Result<filament_exact::Value, Halt>| match evaluated {
        Ok(value) => Ok(Ok(value)),
        Err(Halt::Stop(cause)) => Err(cause),
        Err(Halt::Refuse(refusal)) => Ok(Err(refusal)),
    };
    let block = defined(checker.block(candidate)).map_err(CheckCandidateStop::Search)?;
    let objective = searched_objective
        .map(|_| defined(checker.objective(candidate)))
        .transpose()
        .map_err(CheckCandidateStop::Search)?;
    let holds = matches!(block, Ok(filament_exact::Value::Boolean(true)));
    let same_objective = match (searched_objective, &objective) {
        (None, _) => true,
        (Some(searched), Some(Ok(filament_exact::Value::Integer(checked)))) => searched == checked,
        (Some(_), _) => false,
    };
    if holds && same_objective {
        return Ok(Verdict::Agrees);
    }
    let seen = |evaluated: &Result<filament_exact::Value, Box<super::RunCause>>| -> Result<_, CheckCandidateStop> {
        match evaluated {
            Ok(filament_exact::Value::Integer(value)) => integer_value(value, ctx)
                .map_err(CheckCandidateStop::Kernel),
            Ok(filament_exact::Value::Boolean(holds)) => Ok(serde_json::json!(holds)),
            Ok(other) => Ok(serde_json::json!({"value": format!("{other:?}")})),
            Err(fault) => Ok(serde_json::json!({"undefined": fault.to_string()})),
        }
    };
    let searched = searched_objective
        .map(|value| integer_value(value, ctx).map_err(CheckCandidateStop::Kernel))
        .transpose()?;
    let checked_block = seen(&block)?;
    let checked_objective = objective.as_ref().map(seen).transpose()?;
    Ok(Verdict::Disagrees(serde_json::json!({
        "kind": "checker-disagrees",
        "search": {
            "satisfies": true,
            "objective": searched,
        },
        "checker": {
            "satisfies": checked_block,
            "objective": checked_objective,
        },
    })))
}

fn integer_value(value: &Integer, ctx: &EvalContext<'_>) -> Result<Value, filament_exact::Stop> {
    let text = crate::bounded::integer_text(value, ctx.bounds(), ctx.builder())?;
    Ok(serde_json::json!({"type": "integer", "value": text.as_str()}))
}

/// The evaluator itself failed on a checked synthesis expression.
#[derive(Debug, thiserror::Error)]
#[error("checked synthesis expression fault: {0:?}")]
struct ExpressionFault(filament_semantic_value::catalog::InternalFault);

/// One evaluation's value, or the stop or fault that ended it.
fn completed(
    ctx: &EvalContext<'_>,
    evaluation: Result<filament_eval::Evaluation, ExpressionFault>,
) -> Result<filament_exact::Value, Halt> {
    let evaluation = match evaluation {
        Err(fault) => return Err(Halt::from(refused("/request/synthesis", fault.to_string()))),
        Ok(evaluation) => evaluation,
    };
    match evaluation.outcome {
        filament_eval::FamilyOutcome::Evaluated(filament_exact::Outcome::Completed(value)) => {
            Ok(value)
        }
        filament_eval::FamilyOutcome::Evaluated(filament_exact::Outcome::Stopped(stop)) => {
            Err(halt(ctx, stop, evaluation.stop.as_deref()))
        }
        outcome => Err(Halt::from(refused(
            "/request/synthesis",
            format!("checked synthesis expression did not complete: {outcome:?}"),
        ))),
    }
}

struct Selection {
    limits: SearchLimits,
}

/// The `synthesis` member as the caller sent it. Only the declaration is
/// read before the package is checked: the selected declaration decides
/// whether the rest is a value synthesis's members or a plan request's
/// (FSpec FR-805).
struct Requested {
    declaration: Option<String>,
    member: Value,
}

impl Requested {
    fn read(member: Value, ctx: &EvalContext<'_>) -> super::Result<Self> {
        let Some(object) = member.as_object() else {
            return Err(wrong_kind("/request/synthesis", "an object"));
        };
        let declaration = read_declaration(object)?;
        let requested = Self {
            declaration,
            member,
        };
        // Validate the closed union of request members before source intake.
        // The checked declaration, never the presence of a file member,
        // determines whether the request selects value or plan synthesis.
        let mut early = requested.member.clone();
        if let Some(limits) = early.get_mut("limits").and_then(Value::as_object_mut) {
            if limits.contains_key("max_candidates") {
                read_limit(limits, "max_candidates", DEFAULT_MAX_CANDIDATES)?;
                limits.remove("max_candidates");
            }
        }
        super::plan_request::PlanRequest::read(
            &early,
            "/request/synthesis",
            ctx.bounds(),
            ctx.builder(),
        )
        .map_err(|error| match error {
            super::plan_request::PlanRequestReadError::Refused(refusal) => {
                super::RunCause::SynthesisRequest {
                    last_stage: None,
                    reason: refusal.to_string(),
                    path: refusal.pointer,
                    code: Code::InvalidRuntimeInput,
                    cause: refusal.cause.name(),
                }
            }
            super::plan_request::PlanRequestReadError::Stopped(stop) => super::ctx_stop(ctx, stop),
        })?;
        Ok(requested)
    }

    /// Whether the member names an initial snapshot, a plan request's file.
    fn has_initial(&self) -> bool {
        self.member.get("initial").is_some()
    }

    /// The members of a value synthesis under the original route handle.
    fn value(&self, cancel: &filament_exact::Cancel) -> super::Result<Selection> {
        let (mut selection, _) = read_selection(self.member.clone())?;
        selection.limits.cancel = Some(cancel.clone());
        Ok(selection)
    }
}

/// The execution context of one synthesis evaluation route over `bounds`.
fn route_ctx(bounds: &filament_exact::Bounds) -> EvalContext<'_> {
    fsl_replay_spine::route::route_ctx(bounds, filament_eval::StorageLimits::default())
}

/// Run the native-run/1 synthesis selection when present.
#[implements("FR-255-AC-32", "FR-255-AC-33")]
#[implements("FR-755-AC-2", "FR-755-AC-4")]
#[implements("FSpec-FR-819-AC-1", "FSpec-FR-819-AC-2", "FSpec-FR-819-AC-3")]
#[implements("FR-1010-AC-3")]
#[implements("FR-1037-AC-4")]
pub(super) fn run_bytes(
    directory: &Path,
    bytes: &[u8],
    run_limits: super::RunLimits,
    overrides: &super::RequestOverrides<'_>,
    settle: &super::settle::Settle<'_>,
    deadline: &super::analyze::deadline::RouteDeadline<'_>,
    #[cfg(feature = "test-support")] plan_fault: Option<&fsl_analyze::plan_search::PlanFault>,
) -> super::Result<Option<super::RunResult>> {
    let mut document: Value = serde_json::from_slice(bytes).map_err(super::RunCause::Json)?;
    if document.get("format").and_then(Value::as_str)
        != Some(fsl_foundation::wire_format::WireFormat::RunRequest.as_str())
    {
        return Ok(None);
    }
    let Some(body) = document.get_mut("request").and_then(Value::as_object_mut) else {
        return Ok(None);
    };
    let Some(member) = body.remove("synthesis") else {
        return Ok(None);
    };
    let request_bounds = fsl_replay_spine::route::route_bounds(
        <filament_exact::ValueLimits as fsl_replay_base::limits::ValueLimitsExt>::with_entries(
            fsl_replay_base::limits::default_value_limits(),
            overrides
                .limits
                .into_iter()
                .flatten()
                .map(|(setting, bound)| (*setting, *bound)),
        ),
        settle.cancel,
    );
    let request_context = route_ctx(&request_bounds);
    let requested = Requested::read(member, &request_context)?;
    let request_bytes = serde_json::to_vec(&document).map_err(super::RunCause::Output)?;
    // The synthesis member is removed above, so this reads the rest of the
    // request, refusing clocks given by both before any file is read.
    let request: super::wire::Request = super::request_with_overrides(&request_bytes, overrides)?;
    // A caller's clocks override is refused by the route's own check below;
    // here only the request's own member is left to refuse.
    if overrides.clocks.is_none() {
        refuse_request_clocks(RunRoute::Synthesis, &request.clocks)?;
    }
    if request.package.is_some() {
        return run_package_synthesis(
            directory,
            &request,
            &requested,
            run_limits.dependent_bytes,
            overrides,
            settle.cancel,
            request_context,
            #[cfg(feature = "test-support")]
            plan_fault,
        )
        .map(Some);
    }
    let mut spine =
        effective_limits(RunRoute::Synthesis, RequestLimits::default(), overrides)?.spine;
    exclusive_member(&request)?;
    if request.integer_division.is_some()
        || request.libraries.iter().any(|library| {
            library.integer_division.is_some() || library.refinement_internals.is_some()
        })
    {
        return Err(refused(
            "/request/synthesis",
            "this synthesis runner does not admit caller-selected arithmetic laws or refinement internals",
        ));
    }
    if !request.extensions.is_empty() {
        return Err(refused(
            "/request/extensions",
            "synthesis extension inputs are not supported",
        ));
    }
    #[cfg(feature = "filament-extraction")]
    if request
        .program
        .as_ref()
        .is_some_and(|program| program.extraction.is_some())
    {
        return Err(refused(
            "/request/program/extraction",
            "synthesis requires a source program",
        ));
    }
    let program = super::required_program(&request)?;
    let counts = super::FileCounts {
        programs: request.libraries.len().saturating_add(1),
        models: request.models.len(),
        observations: usize::from(requested.has_initial()),
        extensions: 0,
    };
    let mut intake = super::intake_with_bytes(directory, counts, run_limits.dependent_bytes)?
        .with_cancel(settle.cancel);
    let source = intake.source(&program.source, "/request/program/source")?;
    super::require_native_header(source.source())?;
    let model_sources = request
        .models
        .iter()
        .map(|model| intake.source(&model.source, "/request/models"))
        .collect::<super::Result<Vec<_>>>()?;
    let library_sources = request
        .libraries
        .iter()
        .map(|library| intake.source(&library.source, "/request/libraries"))
        .collect::<super::Result<Vec<_>>>()?;
    let models = model_sources
        .iter()
        .map(|model| model.source().text().as_bytes().to_vec())
        .collect();
    let libraries = request
        .libraries
        .iter()
        .zip(&library_sources)
        .map(|(library, source)| {
            crate::package_inputs::supplied_library(
                library.identity.clone(),
                &directory.join(&library.source.file),
                source.source().text().as_bytes().to_vec(),
            )
        })
        .collect();
    let package_name = super::package_name(source.source().identity());
    let compiled = crate::package_inputs::compile_synthesis_inputs(
        intake.parser_context(),
        crate::package_inputs::Inputs {
            source_path: directory.join(&program.source.file),
            source_identity: Some(source.source().identity().clone()),
            source: source.source().text().as_bytes().to_vec(),
            models,
            libraries,
            package_name: package_name.clone(),
            points: Default::default(),
            temporal_selections: Vec::new(),
            limits: spine,
        },
        requested.declaration.as_deref(),
        settle.cancel,
    )
    .map_err(|error| match error {
        crate::package_inputs::Error::Stopped(stop) => super::RunCause::NativeStop(stop),
        crate::package_inputs::Error::Producer(producer) => match *producer {
            fsl_replay::ReplayRefusal::Stopped(record) => super::stopped(record),
            fsl_replay::ReplayRefusal::Recompile { refusal, .. } => {
                super::spine_run_failure(&source, library_sources.iter(), *refusal)
            }
            other => refused("/request/synthesis", other.to_string()),
        },
        other => refused("/request/synthesis", other.to_string()),
    })?;
    // The checked graph already says whether the named synthesis is a value
    // synthesis, so a caller override a value synthesis cannot apply is
    // refused here, before package admission and identity rows. A declaration
    // the graph does not name exactly once is decided after admission.
    if names_one_value_synthesis(
        compiled.checked.package().checker_record().syntheses(),
        requested.declaration.as_deref(),
    ) {
        admit(RunRoute::ValueSynthesis, overrides)?;
    }
    let model_documents =
        super::package_input_from_selected_models(&intake, &request.models, &model_sources)?;
    let read_limits = spine.imports;
    let evidence =
        fsl_package::checked_package_evidence(&model_documents, &std::collections::BTreeMap::new())
            .map_err(|failure| {
                refused(
                    "/request/synthesis",
                    format!("checked package evidence failed: {}", failure.label()),
                )
            })?;
    let definition_catalog = fsl_semantics::library::bundle::DefinitionCatalog::default();
    let read = super::package_read_exec(intake.bounds(), read_limits);
    let admitted = fsl_package::admit_checked_package_with_catalog(
        compiled.emitted.package().bytes(),
        &evidence,
        &definition_catalog,
        read_limits,
        read.bounds(),
        read.storage().budget(),
    )
    .map_err(|failure| {
        if let Some(stopped) = super::package_read_stopped(&failure, &read) {
            return stopped;
        }
        if let Some(fsl_package::PackageAdmissionReaderFailure::Stopped(stop)) =
            failure.reader_failure.as_deref()
        {
            return super::RunCause::NativeStop(stop.clone());
        }
        if let Some(limit) = failure.limit {
            // A reader limit is the stage-limit name the request may raise, not a malformed request.
            return super::RunCause::PackageReadLimit {
                message: format!("stage_limit_exceeded at /request/synthesis: {limit}"),
                limit,
                pointer: None,
                plan_request: true,
            };
        }
        refused(
            "/request/synthesis",
            format!("checked package admission failed: {}", failure.label()),
        )
    })?;
    let graph = compiled.checked.package().checker_record();
    let hybrid_selection = match requested.declaration.as_deref() {
        Some(name) => graph
            .hybrid_syntheses()
            .iter()
            .find(|synthesis| synthesis.name() == name),
        None if graph.syntheses().len() + graph.hybrid_syntheses().len() == 1 => {
            graph.hybrid_syntheses().first()
        }
        None => None,
    };
    if let Some(hybrid) = hybrid_selection {
        let result =
            super::hybrid_plan_synthesis::run(super::hybrid_plan_synthesis::HybridPlanRun {
                directory,
                source: &source,
                synthesis: hybrid,
                package: &package_name,
                member: &requested.member,
                models: &model_documents,
                compiled: &compiled,
                libraries: &library_sources,
                spine,
                settle,
                started: deadline.started(),
                deadline_ms: deadline.milliseconds(),
            })?;
        return Ok(Some(result));
    }
    let claim = select_claim(
        &admitted,
        requested.declaration.as_deref(),
        &request_context,
    )?;
    let checked = graph
        .syntheses()
        .iter()
        .find(|synthesis| {
            synthesis.name() == claim.name.as_ref()
                && u64::try_from(synthesis.span().start).ok()
                    == Some(claim.declaration_region.start)
                && u64::try_from(synthesis.span().end).ok() == Some(claim.declaration_region.end)
        })
        .ok_or_else(|| missing_name("the declaration is not a checked synthesis"))?;
    if checked.plan().is_some() {
        let wire = fsl_package_base::wire_id::WireGraph::read_package_bytes_bounded(
            compiled.emitted.package().bytes(),
            request_context.bounds(),
            request_context.builder(),
        )
        .map_err(|failure| match failure {
            fsl_package_base::wire_id::BoundedWireGraphError::Stop(stop) => {
                super::ctx_stop(&request_context, stop)
            }
            fsl_package_base::wire_id::BoundedWireGraphError::Graph(_) => refused(
                "/request/synthesis",
                "the emitted hybrid package has no wire graph",
            ),
        })?;
        let selected_name = claim.name.as_ref();
        let synthesis_node = graph
            .synthesis_claims()
            .iter()
            .find(|synthesis_claim| synthesis_claim.name() == selected_name)
            .map(|synthesis_claim| synthesis_claim.node())
            .ok_or_else(|| {
                refused(
                    "/request/synthesis/declaration",
                    "the synthesis node is missing",
                )
            })?;
        let (exit_code, document) = super::plan_synthesis::run(
            super::plan_synthesis::PlanRun {
                package_name: &package_name,
                declaration: claim.name.as_ref(),
                package: compiled.checked.package(),
                checked,
                engines: settle.engines,
                cancel: settle.cancel,
                wire: &wire,
                synthesis_node,
                member: &requested.member,
                packages: &model_documents,
                intake: &mut intake,
            },
            overrides,
            deadline,
            #[cfg(feature = "test-support")]
            plan_fault,
        )?;
        return Ok(Some(super::RunResult {
            exit_code,
            value: super::output::NativeResult::synthesis_document(serde_json::json!({
                "synthesis": document
            })),
            outcome: None,
            requirements: None,
            sources: crate::Sources::from_sources(intake.sources.iter().cloned()),
        }));
    }
    let selection = requested.value(settle.cancel).map_err(after_package_read)?;
    let value = effective_limits(
        RunRoute::ValueSynthesis,
        RequestLimits::default(),
        overrides,
    )?
    .value;
    if checked.slot_names().len() != 1 {
        return Err(refused(
            "/request/synthesis/declaration",
            "the checked synthesis candidate has no single evaluation slot",
        ));
    }
    let node = serde_json::to_value(&claim.declaration).map_err(super::RunCause::Output)?;
    let emission = compiled.emitted.emission();
    let (bounds, storage) = (request_context.bounds(), request_context.builder());
    let identities =
        fsl_package::identity_rows(emission, &admitted, bounds, storage).map_err(|failure| {
            match failure {
                fsl_package::IdentityFileRefusal::Stopped(stop) => {
                    super::RunCause::NativeStop(stop)
                }
                fsl_package::IdentityFileRefusal::Rows(rows) => match rows.into_stop() {
                    Ok(stop) => super::RunCause::NativeStop(stop),
                    Err(rows) => refused("/request/synthesis", format!("identity rows: {rows:?}")),
                },
                failure => refused("/request/synthesis", format!("identity rows: {failure:?}")),
            }
        })?;
    let equality =
        fsl_package::equality_witness(emission, &admitted, bounds, storage).map_err(|failure| {
            match failure.into_stop() {
                Ok(stop) => super::RunCause::NativeStop(stop),
                Err(failure) => {
                    refused("/request/synthesis", format!("equality rows: {failure:?}"))
                }
            }
        })?;
    let bare = fsl_package::BarePackage::new(&admitted)
        .with_canonical_bytes(emission.package().bytes())
        .with_supply(
            fsl_package::BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            bounds,
            storage,
        )
        .map_err(|failure| match failure.into_stop() {
            Ok(stop) => super::RunCause::NativeStop(stop),
            Err(failure) => refused(
                "/request/synthesis",
                format!("package admission: {failure:?}"),
            ),
        })?;
    let (check_world, check_projected) =
        read_value_synthesis(&bare, &claim.declaration, &request_context)?;
    let objective = ObjectiveSpec::read(&check_projected)?;
    // The search and the independent check are each a route root over the
    // request's value limits and the run's cancellation handle.
    let ctx = RefCell::new(request_context);
    let check_ctx = &ctx;
    let mut searcher = SourceEvaluator {
        package: compiled.checked.package(),
        checked,
        ctx: &ctx,
    };
    let mut checker = PackageEvaluator {
        world: &check_world,
        projected: &check_projected,
        ctx: &check_ctx,
    };
    let (outcome, exit_code) = run_value_synthesis(
        ValueRun {
            package: &package_name,
            declaration: claim.name.as_ref(),
            node,
            domain: check_projected.domain(),
            types: check_world.types(),
            enum_members: check_world.enum_members(),
            record_field_orders: &|| bare.model_record_field_orders(),
            ctx: &ctx,
            limits: selection.limits,
            objective,
        },
        &mut searcher,
        &mut checker,
    )?;
    Ok(Some(super::RunResult {
        exit_code,
        value: super::output::NativeResult::synthesis_document(serde_json::json!({
            "synthesis": outcome.into_value()
        })),
        outcome: None,
        requirements: None,
        sources: crate::Sources::from_sources(intake.sources.iter().cloned()),
    }))
}

/// The source route's evaluations over the checked package.
struct SourceEvaluator<'a, 'b> {
    package: &'a fsl_package::CheckedPackage,
    checked: &'a fsl_semantics::check::CheckedSynthesis,
    ctx: &'a RefCell<EvalContext<'b>>,
}

impl SourceEvaluator<'_, '_> {
    fn evaluate(
        &mut self,
        body: &filament_checked::CheckedBody,
        candidate: &ExactValue,
    ) -> Result<ExactValue, Halt> {
        let candidate = {
            let ctx = self.ctx.borrow();
            candidate
                .checked_copy(ctx.bounds(), ctx.builder())
                .map_err(|stop| halt(&ctx, stop, None))?
        };
        let evaluation = fsl_eval::value::evaluate_protocol_slot(
            self.package,
            body,
            vec![Some(candidate)],
            &fsl_semantics::model::object_environment::ObjectEnvironment::default(),
            &mut self.ctx.borrow_mut(),
        )
        .map_err(ExpressionFault);
        completed(&self.ctx.borrow(), evaluation)
    }
}

impl CandidateEvaluator for SourceEvaluator<'_, '_> {
    fn block(&mut self, candidate: &ExactValue) -> Result<ExactValue, Halt> {
        let body = self.checked.satisfies();
        self.evaluate(body, candidate)
    }

    fn objective(&mut self, candidate: &ExactValue) -> Result<ExactValue, Halt> {
        let body = self
            .checked
            .objective()
            .ok_or_else(|| Halt::from(refused("/request/synthesis/objective", "no objective")))?;
        self.evaluate(body, candidate)
    }
}

#[implements("FR-255-AC-32", "FR-255-AC-33", "FR-255-AC-51")]
#[implements("FR-1037-AC-4")]
fn run_package_synthesis(
    directory: &Path,
    request: &super::wire::Request,
    requested: &Requested,
    dependent_bytes: usize,
    overrides: &super::RequestOverrides<'_>,
    cancel: &filament_exact::Cancel,
    mut ctx: EvalContext<'_>,
    #[cfg(feature = "test-support")] plan_fault: Option<&fsl_analyze::plan_search::PlanFault>,
) -> super::Result<super::RunResult> {
    let route = if requested.has_initial() {
        RunRoute::PackagePlanSynthesis
    } else {
        RunRoute::PackageSynthesis
    };
    admit(route, overrides)?;
    exclusive_member(request)?;
    if !request.extensions.is_empty() {
        return Err(refused(
            "/request/extensions",
            "synthesis extension inputs are not supported",
        ));
    }
    let package_selection = request
        .package
        .as_ref()
        .ok_or_else(|| refused("/request/package", "expected a package selection"))?;
    super::package_run::validate_request(request)?;
    let spine = overrides.spine_limits();
    let (admitted, mut intake) = super::package_run::admit_files_retaining_intake(
        directory,
        request,
        package_selection,
        dependent_bytes,
        &[],
        &spine,
        None,
        cancel,
    )?;
    let mut budget = admitted.budget;
    let identities = admitted.identities.unwrap_or_else(|| {
        fsl_package::ReadIdentityRows::of_rows(
            &admitted.package,
            Vec::new(),
            Vec::new(),
            Vec::new(),
            Vec::new(),
        )
    });
    let bare = fsl_package::BarePackage::new(&admitted.package)
        .with_dependency_artifacts(&admitted.dependencies, budget.bounds(), budget.storage())
        .and_then(|package| {
            package
                .with_supply(
                    fsl_package::BareSupply {
                        identities: &identities,
                        equality: admitted.equality.as_ref(),
                    },
                    budget.bounds(),
                    budget.storage(),
                )
                .map_err(fsl_package_base::DependencyJoinRefusal::from)
        })
        .map_err(super::analyze::dependency_join_cause)?;
    let claim = select_claim(&admitted.package, requested.declaration.as_deref(), &ctx)?;
    if fsl_package::is_plan_synthesis(&admitted.package, &claim.declaration) {
        let (exit_code, document) = super::plan_synthesis::run_package(
            &bare,
            claim,
            &requested.member,
            &admitted.packages,
            budget,
            &mut intake,
            overrides,
            cancel,
            #[cfg(feature = "test-support")]
            plan_fault,
        )?;
        return Ok(super::RunResult {
            exit_code,
            value: super::output::NativeResult::synthesis_document(serde_json::json!({
                "synthesis": document,
            })),
            outcome: None,
            requirements: None,
            sources: crate::Sources::from_sources(admitted.models),
        });
    }
    let selection = requested.value(cancel).map_err(after_package_read)?;
    let value = effective_limits(
        RunRoute::PackageSynthesis,
        RequestLimits::default(),
        overrides,
    )?
    .value;
    let (world, projected) = read_value_synthesis(&bare, &claim.declaration, &ctx)?;
    let (check_world, check_projected) = read_value_synthesis(&bare, &claim.declaration, &ctx)?;
    let package_name = admitted.package.name().to_owned();
    let node = serde_json::to_value(&claim.declaration).map_err(super::RunCause::Output)?;
    let objective = ObjectiveSpec::read(&projected)?;
    // The search and the re-read check are each a route root over the
    // request's value limits and the run's cancellation handle.
    let ctx = RefCell::new(ctx);
    let check_ctx = &ctx;
    let mut searcher = PackageEvaluator {
        world: &world,
        projected: &projected,
        ctx: &ctx,
    };
    let mut checker = PackageEvaluator {
        world: &check_world,
        projected: &check_projected,
        ctx: &check_ctx,
    };
    let (outcome, exit_code) = run_value_synthesis(
        ValueRun {
            package: &package_name,
            declaration: claim.name.as_ref(),
            node,
            domain: projected.domain(),
            types: world.types(),
            enum_members: world.enum_members(),
            record_field_orders: &|| bare.model_record_field_orders(),
            ctx: &ctx,
            limits: selection.limits,
            objective,
        },
        &mut searcher,
        &mut checker,
    )?;
    Ok(super::RunResult {
        exit_code,
        value: super::output::NativeResult::synthesis_document(serde_json::json!({
            "synthesis": outcome.into_value()
        })),
        outcome: None,
        requirements: None,
        sources: crate::Sources::from_sources(admitted.models),
    })
}

/// A strict read of one value synthesis, ready to evaluate.
fn read_value_synthesis(
    bare: &fsl_package::BarePackage<'_>,
    declaration: &filament_contract_model::CheckedNodeId,
    ctx: &EvalContext<'_>,
) -> super::Result<(
    fsl_package::BareWorld,
    fsl_package::BareSynthesis<ValueType>,
)> {
    let projected = bare
        .project_value_synthesis(declaration, ctx.bounds(), ctx.builder())
        .map_err(|failure| {
            if let Some(stop) = failure.stop() {
                return super::ctx_stop(ctx, stop.clone());
            }
            refused(
                "/request/synthesis",
                format!("checked synthesis read: {failure:?}"),
            )
        })?;
    let world = bare.world(ctx.bounds(), ctx.builder()).map_err(|failure| {
        if let Some(stop) = failure.stop() {
            return super::ctx_stop(ctx, stop.clone());
        }
        refused("/request/synthesis", format!("package world: {failure:?}"))
    })?;
    Ok((world, projected))
}

/// The package route's evaluations over the admitted package's world.
struct PackageEvaluator<'a, 'b> {
    world: &'a fsl_package::BareWorld,
    projected: &'a fsl_package::BareSynthesis<ValueType>,
    ctx: &'a RefCell<EvalContext<'b>>,
}

impl PackageEvaluator<'_, '_> {
    fn evaluate(
        &mut self,
        expression: &fsl_package::ReaderProtocolProjection,
        candidate: &ExactValue,
    ) -> Result<ExactValue, Halt> {
        let slot = self.projected.candidate_slot();
        let mut frame = std::iter::repeat_with(|| None)
            .take(expression.frame_slots().max(slot.saturating_add(1)))
            .collect::<Vec<_>>();
        let candidate = {
            let ctx = self.ctx.borrow();
            candidate
                .checked_copy(ctx.bounds(), ctx.builder())
                .map_err(|stop| halt(&ctx, stop, None))?
        };
        frame[slot] = Some(candidate);
        let evaluation = {
            let mut ctx = self.ctx.borrow_mut();
            fsl_eval::bare::evaluate_bare_expression(self.world, expression, frame, &mut ctx)
                .map_err(ExpressionFault)
        };
        completed(&self.ctx.borrow(), evaluation)
    }
}

impl CandidateEvaluator for PackageEvaluator<'_, '_> {
    fn block(&mut self, candidate: &ExactValue) -> Result<ExactValue, Halt> {
        let projected = self.projected;
        self.evaluate(projected.satisfies(), candidate)
    }

    fn objective(&mut self, candidate: &ExactValue) -> Result<ExactValue, Halt> {
        let projected = self.projected;
        let objective = projected
            .objective()
            .ok_or_else(|| Halt::from(refused("/request/synthesis/objective", "no objective")))?;
        self.evaluate(objective.expression(), candidate)
    }
}

fn read_declaration(object: &serde_json::Map<String, Value>) -> super::Result<Option<String>> {
    match object.get("declaration") {
        None => Ok(None),
        Some(Value::String(name)) if !name.is_empty() => Ok(Some(name.clone())),
        Some(Value::String(_)) => Err(invalid_value(
            "/request/synthesis/declaration",
            "expected a non-empty name",
        )),
        Some(_) => Err(wrong_kind("/request/synthesis/declaration", "a name")),
    }
}

/// The members of a value synthesis (FSpec FR-823) and its deadline.
fn read_selection(member: Value) -> super::Result<(Selection, Option<u64>)> {
    let Some(object) = member.as_object() else {
        return Err(wrong_kind("/request/synthesis", "an object"));
    };
    if let Some(key) = object
        .keys()
        .find(|key| !["declaration", "limits", "deadline_ms"].contains(&key.as_str()))
    {
        return Err(unknown_member(&format!("/request/synthesis/{key}")));
    }
    read_declaration(object)?;
    let mut limits = SearchLimits::default();
    if let Some(value) = object.get("limits") {
        let Some(object) = value.as_object() else {
            return Err(wrong_kind("/request/synthesis/limits", "an object"));
        };
        if let Some(key) = object
            .keys()
            .find(|key| !["max_candidates"].contains(&key.as_str()))
        {
            return Err(unknown_member(&format!("/request/synthesis/limits/{key}")));
        }
        limits.max_candidates = Some(read_limit(
            object,
            "max_candidates",
            DEFAULT_MAX_CANDIDATES,
        )?);
    }
    let deadline_ms = match object.get("deadline_ms") {
        None => None,
        Some(value) => Some(
            value
                .as_u64()
                .filter(|value| *value <= 9_007_199_254_740_991)
                .ok_or_else(|| {
                    invalid_value(
                        "/request/synthesis/deadline_ms",
                        "expected an integer from 0 to 9007199254740991",
                    )
                })?,
        ),
    };
    Ok((Selection { limits }, deadline_ms))
}

fn read_limit(
    object: &serde_json::Map<String, Value>,
    name: &str,
    default: u64,
) -> super::Result<u64> {
    let pointer = format!("/request/synthesis/limits/{name}");
    match object.get(name) {
        None => Ok(default),
        Some(value) => match value.as_u64() {
            Some(0) => Err(invalid_value(&pointer, "expected a positive integer")),
            Some(limit) => Ok(limit),
            None => Err(wrong_kind(&pointer, "a positive integer")),
        },
    }
}

#[ix_trace_rs::string_edge]
#[implements("FR-1037-AC-3")]
fn select_claim<'p>(
    package: &'p filament_contract_model::CheckedPackageV2,
    requested: Option<&str>,
    ctx: &EvalContext<'_>,
) -> super::Result<&'p filament_contract_model::ClaimNameRow> {
    let rows = package.claim_names().unwrap_or_default();
    let graph = package.resolved_graph();
    let mut declarations = std::collections::BTreeSet::new();
    for node in &graph.nodes {
        ctx.bounds()
            .poll()
            .map_err(|stop| super::ctx_stop(ctx, stop))?;
        if package.node_kind(&node.node_id)
            == Some(filament_contract_model::CheckedNodeKind::Claim(
                filament_contract_model::ClaimForm::SynthesisRequest,
            ))
        {
            declarations.insert(&node.node_id);
        }
    }
    let mut eligible = Vec::new();
    for row in rows {
        ctx.bounds()
            .poll()
            .map_err(|stop| super::ctx_stop(ctx, stop))?;
        if declarations.contains(&row.declaration) {
            eligible.push(row);
        }
    }
    select_claim_rows(&eligible, requested, ctx).map_err(after_package_read)
}

/// Attach the completed strict read to an immediate synthesis admission refusal.
#[implements("FR-1037-AC-3", "FR-1037-AC-4")]
pub(super) fn after_package_read(mut refusal: super::RunCause) -> super::RunCause {
    if let super::RunCause::SynthesisRequest { last_stage, .. } = &mut refusal {
        *last_stage = Some(fsl_replay::OutcomeStage::S5);
    }
    refusal
}

fn select_claim_rows<'p>(
    rows: &[&'p filament_contract_model::ClaimNameRow],
    requested: Option<&str>,
    ctx: &EvalContext<'_>,
) -> super::Result<&'p filament_contract_model::ClaimNameRow> {
    let unique_declarations = |matching: &[&'p filament_contract_model::ClaimNameRow]| {
        let mut declarations = Vec::new();
        for row in matching {
            ctx.bounds()
                .poll()
                .map_err(|stop| super::ctx_stop(ctx, stop))?;
            let mut known_declaration = false;
            for known in &declarations {
                ctx.bounds()
                    .poll()
                    .map_err(|stop| super::ctx_stop(ctx, stop))?;
                if known.declaration == row.declaration {
                    known_declaration = true;
                    break;
                }
            }
            if !known_declaration {
                declarations.push(*row);
            }
        }
        Ok::<_, super::RunCause>(declarations)
    };
    let selected = match requested {
        Some(name) => {
            let mut path = Vec::new();
            for segment in name.split("::") {
                ctx.bounds()
                    .poll()
                    .map_err(|stop| super::ctx_stop(ctx, stop))?;
                path.push(segment);
            }
            for segment in &path {
                ctx.bounds()
                    .poll()
                    .map_err(|stop| super::ctx_stop(ctx, stop))?;
                if segment.is_empty() {
                    return Err(missing_name("the declaration name has an empty segment"));
                }
            }
            let mut matching = Vec::new();
            for row in rows {
                ctx.bounds()
                    .poll()
                    .map_err(|stop| super::ctx_stop(ctx, stop))?;
                let matches = if path.len() == 1 {
                    row.name.as_ref() == name
                } else {
                    let mut same_path = true;
                    let mut segments = row.qualified_name.iter();
                    for requested_segment in &path {
                        ctx.bounds()
                            .poll()
                            .map_err(|stop| super::ctx_stop(ctx, stop))?;
                        let Some(segment) = segments.next() else {
                            same_path = false;
                            break;
                        };
                        if segment.as_ref() != *requested_segment {
                            same_path = false;
                            break;
                        }
                    }
                    same_path && segments.next().is_none()
                };
                if matches {
                    matching.push(*row);
                }
            }
            match unique_declarations(&matching)?.as_slice() {
                [row] => *row,
                [] => return Err(missing_name("no synthesis declaration has this name")),
                _ => {
                    return Err(request_refusal(
                        Code::AmbiguousDeclaration,
                        "ambiguous-name",
                        "/request/synthesis/declaration",
                        "the name matches more than one synthesis declaration",
                    ));
                }
            }
        }
        None => match unique_declarations(rows)?.as_slice() {
            [row] => *row,
            [] => return Err(missing_name("the package holds no synthesis declaration")),
            _ => {
                return Err(request_refusal(
                    Code::InvalidRuntimeInput,
                    "missing-member",
                    "/request/synthesis/declaration",
                    "the package holds several synthesis declarations; name one",
                ));
            }
        },
    };
    Ok(selected)
}

/// A refusal of the synthesis run that has no catalogued cause of its own.
fn refused(member: &str, reason: impl Into<String>) -> super::RunCause {
    super::RunCause::ClauseRequest {
        member: "synthesis".to_owned(),
        reason: format!("{}: {}", member, reason.into()),
    }
}

/// A `synthesis` member refusal with its catalog code and FR-805 cause.
fn request_refusal(
    code: Code,
    cause: &'static str,
    pointer: &str,
    reason: impl Into<String>,
) -> super::RunCause {
    super::RunCause::SynthesisRequest {
        last_stage: None,
        path: pointer.to_owned(),
        code,
        cause,
        reason: reason.into(),
    }
}

fn unknown_member(pointer: &str) -> super::RunCause {
    request_refusal(
        Code::InvalidRuntimeInput,
        "unknown-member",
        pointer,
        "the member is not admitted here",
    )
}

fn wrong_kind(pointer: &str, expected: &str) -> super::RunCause {
    request_refusal(
        Code::InvalidRuntimeInput,
        "wrong-value-kind",
        pointer,
        format!("expected {expected}"),
    )
}

fn invalid_value(pointer: &str, reason: impl Into<String>) -> super::RunCause {
    request_refusal(Code::InvalidRuntimeInput, "invalid-value", pointer, reason)
}

fn missing_name(reason: &str) -> super::RunCause {
    request_refusal(
        Code::MissingDeclaration,
        "missing-name",
        "/request/synthesis/declaration",
        reason,
    )
}

fn not_routed(pointer: &str, reason: impl Into<String>) -> super::RunCause {
    request_refusal(
        Code::UnsupportedConstruct,
        "not-yet-implemented",
        pointer,
        reason,
    )
}

/// FR-1037: the `synthesis` member is the request's only run member.
fn exclusive_member(request: &super::wire::Request) -> super::Result<()> {
    if request.call.is_some()
        || request.clause.is_some()
        || request.items.is_some()
        || request.tl_lowering.is_some()
        || request.verification_plan.is_some()
    {
        return Err(refused(
            "/request/synthesis",
            "is mutually exclusive with call, clause, items, tl_lowering and verification_plan",
        ));
    }
    Ok(())
}

/// Whether the one synthesis `declaration` names, or the only synthesis when
/// no declaration is named, is a value synthesis.
#[implements("FR-255-AC-53")]
fn names_one_value_synthesis(
    syntheses: &[fsl_semantics::check::CheckedSynthesis],
    declaration: Option<&str>,
) -> bool {
    let mut named = syntheses
        .iter()
        .filter(|synthesis| declaration.is_none_or(|name| synthesis.name() == name));
    match (named.next(), named.next()) {
        (Some(synthesis), None) => !matches!(synthesis.grammar(), ValueType::Reference(_)),
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::{
        ascending, halt, route_ctx, run_value_synthesis, search_domain, select_claim_rows,
        CandidateEvaluator, Direction, Halt, ObjectiveSpec, RecordCause, SearchDisposition,
        SearchLimits, SearchResult, StopCause, SynthesisOutcomeDocument, ValueRun,
    };
    use filament_exact::{Cancel, CancelCause, IntegerInterval, Value as ExactValue, ValueType};
    use fsl_replay_base::test_support::prelude::{fixture_integer_value, FixtureContext};
    use ix_trace_rs::trace;
    use serde_json::Value;
    use std::cell::RefCell;

    #[test]
    fn expression_fault_displays_the_fault_it_wraps() {
        let fault = filament_semantic_value::catalog::InternalFault::new("S3", "synthesis-fixture");
        let expected = format!("checked synthesis expression fault: {fault:?}");
        let shown = super::ExpressionFault(fault).to_string();
        assert_eq!(shown, expected);
    }

    fn digit_domain() -> IntegerInterval {
        let fixture = FixtureContext::new();
        IntegerInterval::construct(
            fixture_integer_value(0),
            fixture_integer_value(9),
            fixture.bounds(),
            fixture.storage(),
        )
        .expect("digit range")
    }

    fn claim_row(scope: &str) -> filament_contract_model::ClaimNameRow {
        serde_json::from_value(serde_json::json!({
            "declaration": {
                "package": "pkg",
                "path": [scope, "Pick"],
                "ordinal": 0
            },
            "occurrence": {"role": "declaration", "ordinal": 0},
            "name": "Pick",
            "qualified_name": [scope, "Pick"],
            "declaration_region": {
                "source": {"authority": "test", "identity": scope},
                "start": 0,
                "end": 4
            }
        }))
        .expect("a valid claim-name row")
    }

    /// FSpec FR-823-AC-3: a bare name matching two declarations is
    /// ambiguous; a fully qualified name selects exactly one row.
    #[test]
    #[trace("TC-3017", "FR-1037-AC-2")]
    #[trace("FSpec-TC-2038", "FSpec-FR-823-AC-3")]
    fn claim_selection_refuses_ambiguous_bare_names_and_accepts_qualified_names() {
        let a = claim_row("A");
        let b = claim_row("B");
        let cancel = filament_exact::Cancel::new();
        let bounds = fsl_replay_spine::route::route_bounds(
            fsl_replay_base::limits::default_value_limits(),
            &cancel,
        );
        let ctx = route_ctx(&bounds);
        let ambiguous = select_claim_rows(&[&a, &b], Some("Pick"), &ctx)
            .expect_err("two matching declarations are ambiguous");
        assert_eq!(ambiguous.code(), fsl_foundation::Code::AmbiguousDeclaration);
        assert!(format!("{ambiguous:?}").contains("ambiguous-name"));

        let selected = select_claim_rows(&[&a, &b], Some("A::Pick"), &ctx)
            .expect("qualified name selects one declaration");
        assert_eq!(
            selected
                .qualified_name
                .iter()
                .map(|segment| segment.as_ref())
                .collect::<Vec<_>>(),
            ["A", "Pick"]
        );
    }

    fn search(
        limits: SearchLimits,
        satisfies: impl FnMut(&ExactValue) -> Result<bool, Halt>,
    ) -> SearchResult {
        let order =
            (0_i128..=9).map(|value| Ok((ExactValue::Integer(fixture_integer_value(value)), None)));
        search_domain(order, limits, 0, satisfies).expect("the search is not refused")
    }

    #[test]
    #[trace("TC-2104", "FR-754-AC-3")]
    fn visits_values_through_the_first_satisfying_integer() {
        let result = search(SearchLimits::default(), |value| {
            Ok(matches!(value, ExactValue::Integer(value) if *value == fixture_integer_value(7)))
        });
        assert!(matches!(
            result.disposition,
            SearchDisposition::Candidate(ExactValue::Integer(value), None)
                if value == fixture_integer_value(7)
        ));
        assert_eq!(result.visited, 8);
    }

    #[test]
    #[trace("TC-2104", "FR-754-AC-3")]
    fn exhausts_a_finite_integer_domain_before_reporting_no_candidate() {
        let result = search(SearchLimits::default(), |_| Ok(false));
        assert!(matches!(result.disposition, SearchDisposition::NoCandidate));
        assert_eq!(result.visited, 10);
    }

    #[test]
    #[trace("TC-2104", "FR-754-AC-3")]
    fn request_limits_stop_before_evaluating_the_next_value() {
        let result = search(
            SearchLimits {
                max_candidates: Some(3),
                cancel: None,
                ..SearchLimits::default()
            },
            |_| Ok(false),
        );
        assert!(matches!(
            result.disposition,
            SearchDisposition::Incomplete(StopCause::Candidates(3))
        ));
        assert_eq!(result.visited, 3);
    }

    /// FR-823: an elapsed request deadline stops before another candidate is
    /// evaluated and produces an incomplete result.
    #[test]
    #[trace("FSpec-TC-2038", "FSpec-FR-823-AC-2")]
    fn elapsed_deadline_stops_before_the_first_candidate() {
        let cancel = Cancel::new();
        cancel.cancel(CancelCause::Deadline);
        let result = search(
            SearchLimits {
                cancel: Some(cancel),
                ..SearchLimits::default()
            },
            |_| panic!("no candidate is evaluated after the deadline"),
        );
        assert!(matches!(
            result.disposition,
            SearchDisposition::Incomplete(StopCause::Cancelled(CancelCause::Deadline))
        ));
        assert_eq!(result.visited, 0);
    }

    /// FR-823: an evaluation that runs beyond the request deadline cannot
    /// produce a candidate result.
    #[test]
    #[trace("FSpec-TC-2038", "FSpec-FR-823-AC-2")]
    fn deadline_expiring_during_evaluation_reports_incomplete() {
        let cancel = Cancel::new();
        let result = search(
            SearchLimits {
                cancel: Some(cancel.clone()),
                ..SearchLimits::default()
            },
            |_| {
                cancel.cancel(CancelCause::Deadline);
                Ok(true)
            },
        );
        assert!(matches!(
            result.disposition,
            SearchDisposition::Incomplete(StopCause::Cancelled(CancelCause::Deadline))
        ));
        assert_eq!(result.visited, 1);
    }

    /// An evaluator over small integers: the block and the objective are
    /// plain functions of the candidate.
    #[derive(Clone, Copy)]
    struct Fake {
        block: fn(i64) -> bool,
        objective: fn(i64) -> i64,
        stop_at: Option<i64>,
    }

    /// The stop a value bound reached while evaluating a candidate reports.
    fn value_bound_stop() -> StopCause {
        StopCause::Bound {
            limit: RecordCause::ValueLimit.as_str(),
            value: 5,
            setting: fsl_foundation::stop_record::limit_setting(
                filament_exact::LimitKind::IntegerBits,
            ),
        }
    }

    fn number(candidate: &ExactValue) -> i64 {
        let ExactValue::Integer(candidate) = candidate else {
            panic!("expected an integer candidate");
        };
        (0_i64..=9_i64)
            .find(|value| *candidate == fixture_integer_value(i128::from(*value)))
            .expect("a small integer")
    }

    impl CandidateEvaluator for Fake {
        fn block(&mut self, candidate: &ExactValue) -> Result<ExactValue, Halt> {
            if self.stop_at == Some(number(candidate)) {
                return Err(Halt::Stop(value_bound_stop()));
            }
            let block = self.block;
            Ok(filament_exact::Value::Boolean(block(number(candidate))))
        }

        fn objective(&mut self, candidate: &ExactValue) -> Result<ExactValue, Halt> {
            let objective = self.objective;
            Ok(filament_exact::Value::Integer(fixture_integer_value(
                i128::from(objective(number(candidate))),
            )))
        }
    }

    fn pick(block: fn(i64) -> bool, objective: fn(i64) -> i64, stop_at: Option<i64>) -> Fake {
        Fake {
            block,
            objective,
            stop_at,
        }
    }

    /// Run `Pick` with `searcher` finding and `checker` checking.
    fn run_checked(
        limits: SearchLimits,
        direction: Option<(Direction, bool)>,
        searcher: &mut Fake,
        checker: &mut Fake,
    ) -> (Value, u8) {
        let domain = ValueType::Int(digit_domain());
        let fixture = FixtureContext::new();
        let (document, exit) = run_value_synthesis(
            ValueRun {
                package: "pkg",
                declaration: "Pick",
                node: serde_json::json!({"package": "pkg", "path": ["Pick"], "ordinal": 0}),
                domain: &domain,
                types: &Default::default(),
                enum_members: &Default::default(),
                record_field_orders: &Default::default,
                ctx: &RefCell::new(route_ctx(fixture.bounds())),
                limits,
                objective: direction.map(|(direction, is_candidate)| ObjectiveSpec {
                    direction,
                    text: "Pick",
                    is_candidate,
                    field: None,
                }),
            },
            searcher,
            checker,
        )
        .expect("the run is not refused");
        (document.into_value(), exit)
    }

    /// Run `Pick` with a checker that evaluates exactly as the searcher does.
    fn run_pick(
        limits: SearchLimits,
        direction: Option<(Direction, bool)>,
        evaluator: &mut Fake,
    ) -> (Value, u8) {
        let mut checker = Fake {
            stop_at: None,
            ..*evaluator
        };
        run_checked(limits, direction, evaluator, &mut checker)
    }

    /// FSpec FR-194-AC-7: `minimize` takes the first satisfying value in
    /// nondecreasing order and `maximize` the first in nonincreasing order.
    #[test]
    #[trace("TC-2104", "FR-754-AC-3")]
    #[trace("FSpec-TC-1602", "FSpec-FR-194-AC-7")]
    fn the_objective_orders_the_search() {
        let mut evaluator = pick(|c| c >= 3, |c| c, None);
        let (minimum, exit) = run_pick(
            SearchLimits::default(),
            Some((Direction::Minimize, true)),
            &mut evaluator,
        );
        assert_eq!(exit, 0);
        assert_eq!(minimum["candidate"]["value"], "3");
        assert_eq!(minimum["explored"]["visited"], 4);
        assert_eq!(minimum["optimal"], true);
        assert_eq!(minimum["objective"]["value"]["value"], "3");
        let (maximum, exit) = run_pick(
            SearchLimits::default(),
            Some((Direction::Maximize, true)),
            &mut evaluator,
        );
        assert_eq!(exit, 0);
        assert_eq!(maximum["candidate"]["value"], "9");
        assert_eq!(maximum["explored"]["visited"], 1);
        assert_eq!(maximum["lineage"]["index"], 0);
        assert_eq!(maximum["optimal"], true);
        assert_eq!(maximum["objective"]["direction"], "maximize");
        assert_eq!(maximum["objective"]["expression"], "Pick");
        assert_eq!(maximum["objective"]["value"]["value"], "9");
    }

    /// FSpec FR-194: an objective that is not the candidate ranks every value
    /// by it, ties broken by the canonical value order.
    #[test]
    #[trace("FSpec-TC-1602", "FSpec-FR-194-AC-7")]
    fn a_computed_objective_ranks_the_domain_with_ties_by_value() {
        let mut evaluator = pick(|c| c >= 7, |c| (c - 5) * (c - 5), None);
        let (minimum, exit) = run_pick(
            SearchLimits::default(),
            Some((Direction::Minimize, false)),
            &mut evaluator,
        );
        assert_eq!(exit, 0);
        // The order is 5, 4, 6, 3, 7: 7 is the fifth value and has objective 4.
        assert_eq!(minimum["candidate"]["value"], "7");
        assert_eq!(minimum["explored"]["visited"], 5);
        assert_eq!(minimum["lineage"]["index"], 4);
        assert_eq!(minimum["objective"]["value"]["value"], "4");
        let (maximum, exit) = run_pick(
            SearchLimits::default(),
            Some((Direction::Maximize, false)),
            &mut evaluator,
        );
        assert_eq!(exit, 0);
        // The order is 0, 1, 9, 2, 8, ...: 9 is the third value and has objective 16.
        assert_eq!(maximum["candidate"]["value"], "9");
        assert_eq!(maximum["explored"]["visited"], 3);
        assert_eq!(maximum["objective"]["value"]["value"], "16");
        assert_eq!(maximum["optimal"], true);
    }

    #[test]
    #[trace("TC-2104", "FR-754-AC-3")]
    fn outcome_carries_typed_candidate_and_limit_cause() {
        let mut evaluator = pick(|c| c == 7, |c| c, None);
        let (candidate, exit) = run_pick(SearchLimits::default(), None, &mut evaluator);
        assert_eq!(exit, 0);
        assert_eq!(candidate["status"], "candidate");
        assert_eq!(
            candidate["candidate"],
            serde_json::json!({"type": "integer", "value": "7"})
        );
        assert_eq!(candidate["check"], "validated");
        assert_eq!(candidate["lineage"]["index"], 7);
        assert_eq!(candidate["lineage"]["symmetry"], "identity");
        assert_eq!(candidate["optimal"], Value::Null);

        let (limited, exit) = run_pick(
            SearchLimits {
                max_candidates: Some(3),
                ..SearchLimits::default()
            },
            None,
            &mut pick(|_| false, |c| c, None),
        );
        assert_eq!(exit, 22);
        assert_eq!(limited["status"], "incomplete");
        assert_eq!(limited["explored"]["visited"], 3);
        assert_eq!(
            limited["cause"],
            serde_json::json!({
                "kind": "limit-reached", "limit": "max_candidates", "value": 3,
                "setting": "synthesis.max_candidates"
            })
        );
    }

    /// FSpec FR-823: a checker that disagrees with the search rejects the
    /// candidate with both evaluations in the record, exit 30.
    #[test]
    #[trace("FSpec-TC-2038", "FSpec-FR-823-AC-5")]
    fn a_checker_that_disagrees_rejects_the_candidate() {
        let mut searcher = pick(|c| c >= 3, |c| c, None);
        let mut checker = pick(|c| c >= 4, |c| c, None);
        let (outcome, exit) =
            run_checked(SearchLimits::default(), None, &mut searcher, &mut checker);
        assert_eq!(exit, 30);
        assert_eq!(outcome["status"], "candidate");
        assert_eq!(outcome["check"], "rejected");
        assert_eq!(outcome["optimal"], Value::Null);
        assert_eq!(
            outcome["counterexample"],
            serde_json::json!({
                "kind": "checker-disagrees",
                "search": {"satisfies": true, "objective": null},
                "checker": {"satisfies": false, "objective": null},
            })
        );
        let mut checker = pick(|c| c >= 3, |c| c + 1, None);
        let (outcome, exit) = run_checked(
            SearchLimits::default(),
            Some((Direction::Minimize, true)),
            &mut searcher,
            &mut checker,
        );
        assert_eq!(exit, 30);
        assert_eq!(outcome["check"], "rejected");
        assert_eq!(
            outcome["counterexample"]["search"]["objective"]["value"],
            "3"
        );
        assert_eq!(
            outcome["counterexample"]["checker"]["objective"]["value"],
            "4"
        );
        assert_eq!(outcome["counterexample"]["checker"]["satisfies"], true);
    }

    /// FSpec FR-823: a limit stopping the checker leaves the best candidate
    /// `unchecked` and the result `incomplete`.
    #[test]
    #[trace("FSpec-TC-2038", "FSpec-FR-823-AC-2")]
    fn a_checker_stop_leaves_the_candidate_unchecked() {
        let mut searcher = pick(|c| c == 7, |c| c, None);
        let mut checker = pick(|c| c == 7, |c| c, Some(7));
        let (outcome, exit) = run_checked(
            SearchLimits::default(),
            Some((Direction::Minimize, true)),
            &mut searcher,
            &mut checker,
        );
        assert_eq!(exit, 22);
        assert_eq!(outcome["status"], "incomplete");
        assert_eq!(outcome["check"], "unchecked");
        assert_eq!(outcome["optimal"], false);
        assert_eq!(outcome["objective"]["value"]["value"], "7");
        assert_eq!(outcome["cause"]["setting"], "value.integer_bits");
    }

    /// FSpec FR-823: a value bound reached while evaluating a candidate is an
    /// `incomplete` result naming the bound's setting, not a refusal.
    #[test]
    #[trace("FSpec-TC-2038", "FSpec-FR-823-AC-2")]
    fn a_value_bound_stop_reports_incomplete_with_its_setting() {
        let (outcome, exit) = run_pick(
            SearchLimits::default(),
            None,
            &mut pick(|c| c == 7, |c| c, Some(2)),
        );
        assert_eq!(exit, 22);
        assert_eq!(outcome["status"], "incomplete");
        assert_eq!(outcome["candidate"], Value::Null);
        assert_eq!(outcome["explored"]["visited"], 3);
        assert_eq!(
            outcome["cause"],
            serde_json::json!({
                "kind": "limit-reached", "limit": "value-limit", "value": 5,
                "setting": "value.integer_bits"
            })
        );
    }

    /// A kernel bound stop reaches the run as a stop naming its setting, and a
    /// deadline as a cancellation: neither is a refusal.
    #[test]
    #[trace("FSpec-FR-823-AC-2")]
    fn a_kernel_stop_halts_as_a_stop_never_a_refusal() {
        let fixture = FixtureContext::new().with_limits(
            <filament_exact::ValueLimits as fsl_replay_base::limits::ValueLimitsExt>::with_entries(
                fsl_replay_base::limits::default_value_limits(),
                [(fsl_foundation::Setting::ValueIntegerBits, 5)],
            ),
        );
        let ctx = route_ctx(fixture.bounds());
        let bound = filament_exact::Stop::ValueLimit {
            limit: filament_exact::LimitKind::IntegerBits,
            bound: 5,
            needed: filament_exact::Needed::Exact(6),
        };
        let Halt::Refuse(cause) = halt(&ctx, bound, None) else {
            panic!("a kernel bound stop remains on the refusal path");
        };
        let super::super::RunCause::SpineRun(refusal) = *cause else {
            panic!("the kernel bound stop retains its spine refusal");
        };
        let fsl_replay::spine::RunRefusal::Stopped(record) = *refusal else {
            panic!("the original kernel stop is retained as a stopped record");
        };
        assert_eq!(
            (record.cause, record.setting, record.bound),
            (
                fsl_foundation::stop_record::StopCause::ValueLimit,
                Some("value.integer_bits"),
                Some(5),
            )
        );
        assert_eq!(
            record.needed.map(|needed| needed.amount),
            Some(filament_exact::Needed::Exact(6))
        );
        let deadline = filament_exact::Stop::Cancelled {
            cause: CancelCause::Deadline,
        };
        let Halt::Refuse(cause) = halt(&ctx, deadline, None) else {
            panic!("a deadline remains on the refusal path");
        };
        assert!(matches!(
            *cause,
            super::super::RunCause::SpineRun(ref refusal)
                if matches!(refusal.as_ref(), fsl_replay::spine::RunRefusal::Cancelled(CancelCause::Deadline))
        ));
    }

    #[test]
    #[trace("TC-3017", "FR-1037-AC-1")]
    #[trace("FSpec-FR-823-AC-1")]
    fn candidate_outcome_serializes_every_fr823_member() {
        let outcome = SynthesisOutcomeDocument::new("pkg", "Pick", "candidate", 8, 10_000_000)
            .with_candidate(
                serde_json::json!({"type": "integer", "value": "7"}),
                "validated",
                None,
            )
            .with_lineage(
                serde_json::json!({"package": "pkg", "path": ["Pick"], "ordinal": 0}),
                7,
                "identity",
            )
            .into_value();
        assert_eq!(
            outcome
                .as_object()
                .unwrap()
                .keys()
                .map(String::as_str)
                .collect::<Vec<_>>(),
            [
                "candidate",
                "cause",
                "check",
                "counterexample",
                "declaration",
                "explored",
                "format",
                "limits",
                "lineage",
                "objective",
                "optimal",
                "package",
                "status"
            ]
        );
        assert_eq!(outcome["format"], "filament.synthesis-outcome/v1");
        assert_eq!(outcome["explored"], serde_json::json!({"visited": 8}));
        assert_eq!(
            outcome["limits"],
            serde_json::json!({
                "synthesis.max_candidates": 10_000_000
            })
        );
        assert_eq!(outcome["lineage"]["symmetry"], "identity");
        assert_eq!(outcome["lineage"]["index"], 7);
        assert_eq!(outcome["optimal"], Value::Null);
        assert_eq!(outcome["objective"], Value::Null);
        assert_eq!(outcome["counterexample"], Value::Null);
        assert_eq!(outcome["cause"], Value::Null);
    }
}
