// SPDX-License-Identifier: AGPL-3.0-or-later
//! Finite reset-root properness and selected-side attainment.

use filament_exact::{
    Cancel, Charge, ChargePoint, Integer, Meter, OrderedOperands, OrderingOperator, Outcome,
    Rational, RationalArithmetic,
};
use fsl_eval::simulation::model::ClauseOutcome;
use fsl_replay::ModelCheckLimit;
use ix_trace_rs::implements;

use crate::exact_probabilistic::unbounded::{Graph, UnboundedObjective};
use crate::exact_probabilistic::{ProductRefusal, ProductStop};

fn fault(invariant: &'static str) -> ProductRefusal {
    ProductRefusal::Internal(filament_semantic_value::catalog::InternalFault::new(
        "exact-probabilistic-fair-elapsed",
        invariant,
    ))
}

fn zero() -> Rational {
    Rational::from_integer(Integer::zero())
}

fn one() -> Rational {
    Rational::from_integer(Integer::one())
}

/// Borrows the item's cumulative allowance; construction must not reset it.
/// `retained` includes the caller's already retained graph and values. Scratch
/// reservations remain charged, conservatively, after this helper returns.
pub(super) struct Context<'a> {
    pub(super) meter: &'a mut Meter,
    pub(super) cancel: &'a Cancel,
    pub(super) retained: &'a mut u64,
    pub(super) max_bytes: u64,
    pub(super) max_bits: u64,
}

impl Context<'_> {
    #[implements("FR-198-AC-15")]
    pub(super) fn step(&mut self) -> Result<(), ProductRefusal> {
        if self.cancel.poll() {
            if let Some(cause) = self.cancel.tripped() {
                return Err(ProductRefusal::Stopped(ProductStop::Cancelled(cause)));
            }
        }
        self.meter
            .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::one()))
            .map_err(|error| ProductRefusal::PredicateRefused(ClauseOutcome::Incomplete(error)))
    }

    #[implements("FR-198-AC-15")]
    pub(super) fn reserve<T>(&mut self, count: usize) -> Result<(), ProductRefusal> {
        self.step()?;
        let next = count
            .checked_mul(std::mem::size_of::<T>())
            .and_then(|bytes| u64::try_from(bytes).ok())
            .and_then(|bytes| self.retained.checked_add(bytes));
        let Some(next) = next.filter(|next| *next <= self.max_bytes) else {
            return Err(ProductRefusal::Stopped(ProductStop::Limit {
                limit: ModelCheckLimit::CertificateMaxWorkingBytes,
                value: self.max_bytes,
            }));
        };
        *self.retained = next;
        Ok(())
    }

    #[implements("FR-198-AC-15")]
    pub(super) fn value(&mut self, value: &Rational) -> Result<(), ProductRefusal> {
        self.step()?;
        if value.max_part_bits() > self.max_bits {
            return Err(ProductRefusal::Stopped(ProductStop::Limit {
                limit: ModelCheckLimit::ExactProbMaxRationalBits,
                value: self.max_bits,
            }));
        }
        Ok(())
    }

    #[implements("FR-198-AC-15")]
    pub(super) fn order(
        &mut self,
        operator: OrderingOperator,
        left: &Rational,
        right: &Rational,
    ) -> Result<bool, ProductRefusal> {
        self.value(left)?;
        self.value(right)?;
        match filament_exact::order_numbers(
            operator,
            OrderedOperands::Rationals(left, right),
            self.meter,
        ) {
            Outcome::Completed(value) => Ok(value),
            Outcome::Incomplete(error) => match self.cancel.tripped() {
                Some(cause) => Err(ProductRefusal::Stopped(ProductStop::Cancelled(cause))),
                None => Err(ProductRefusal::PredicateRefused(ClauseOutcome::Incomplete(
                    error,
                ))),
            },
            Outcome::Undefined(_) | Outcome::Refused(_) => Err(fault("reset-root-ordering")),
        }
    }

    /// Eight bounded rational temporaries and their unreduced arithmetic
    /// intermediates coexist at most. The exact kernel separately admits the
    /// operand-derived integer sizes before allocating each intermediate.
    #[implements("FR-198-AC-15")]
    fn numeric_scratch(&mut self) -> Result<(), ProductRefusal> {
        self.reserve::<Rational>(8)?;
        let bytes = self
            .max_bits
            .div_ceil(64)
            .checked_mul(16)
            .and_then(|bytes| bytes.checked_mul(32))
            .and_then(|bytes| usize::try_from(bytes).ok())
            .unwrap_or(usize::MAX);
        self.reserve::<u8>(bytes)
    }

    #[implements("FR-198-AC-15")]
    pub(super) fn arithmetic(
        &mut self,
        operation: RationalArithmetic<'_>,
    ) -> Result<Rational, ProductRefusal> {
        self.step()?;
        match filament_exact::evaluate_rational_arithmetic(operation, None, self.meter) {
            Outcome::Completed(value) => {
                self.value(&value)?;
                Ok(value)
            }
            Outcome::Incomplete(error) => match self.cancel.tripped() {
                Some(cause) => Err(ProductRefusal::Stopped(ProductStop::Cancelled(cause))),
                None => Err(ProductRefusal::PredicateRefused(ClauseOutcome::Incomplete(
                    error,
                ))),
            },
            Outcome::Undefined(_) | Outcome::Refused(_) => Err(fault("reset-root-arithmetic")),
        }
    }

    #[implements("FR-198-AC-15")]
    pub(super) fn filled<T: Clone>(
        &mut self,
        count: usize,
        value: T,
    ) -> Result<Vec<T>, ProductRefusal> {
        self.reserve::<T>(count)?;
        let mut result = Vec::new();
        result
            .try_reserve_exact(count)
            .map_err(|_| allocation_refusal())?;
        result.resize(count, value);
        Ok(result)
    }
}

#[implements("FR-198-AC-15")]
fn allocation_refusal() -> ProductRefusal {
    ProductRefusal::Expansion(fsl_eval::simulation::ExpansionStop {
        cause: filament_semantic_value::catalog::CatalogCode::new(
            "resource_exhausted",
            "allocation-failed",
        ),
        limit: None,
        allocation_requested: None,
    })
}

/// Checks a complete collapsed root graph in original product indices.
///
/// The caller authenticates every identity/law/closure endpoint and all source
/// premises. Each action is one entire positive draw law, with its total
/// operation delay on every edge. Targets stop at first hit. All stored roots
/// must be reachable from `initial` before that stop; unrelated roots are an
/// invalid input, rather than a reason to certify a convenient subgraph.
///
/// `None` is failed all-policy properness, including a pretarget terminal.
/// `Some(ranks)` proves K <= n and eta >= p_min^n for n pretarget roots:
/// each action has positive mass towards a strictly lower rank. Neither an
/// exponential rational nor a selected-policy assumption is needed. An
/// initially true target needs no positive-branch minimum.
#[implements("FR-198-AC-11", "FR-198-AC-12", "FR-198-AC-15")]
pub(super) fn all_action_ranks(
    graph: &Graph<'_>,
    target: &[bool],
    initial: usize,
    cx: &mut Context<'_>,
) -> Result<Option<Vec<Option<usize>>>, ProductRefusal> {
    cx.step()?;
    let count = graph.product.states.len();
    if target.len() != count || graph.choices.len() != count || initial >= count {
        return Err(fault("reset-root-domain"));
    }
    if target[initial] {
        if count != 1 {
            return Err(fault("reset-root-unreachable-row"));
        }
        return cx.filled(1, Some(0)).map(Some);
    }
    cx.numeric_scratch()?;
    let mut reached = cx.filled(count, false)?;
    let mut queue = cx.filled(count, 0_usize)?;
    reached[initial] = true;
    queue[0] = initial;
    let mut end = 1;
    let mut cursor = 0;
    while cursor < end {
        cx.step()?;
        let state = queue[cursor];
        cursor += 1;
        if target[state] {
            continue;
        }
        for action in &graph.choices[state] {
            cx.step()?;
            if action.edges.is_empty() {
                return Err(fault("reset-root-empty-law"));
            }
            let mut mass = zero();
            for edge in &action.edges {
                cx.step()?;
                let to = edge.to.index();
                if edge.from.index() != state || to >= count {
                    return Err(fault("reset-root-edge-domain"));
                }
                cx.value(&edge.probability)?;
                if cx.order(OrderingOperator::LessOrEqual, &edge.probability, &zero())? {
                    return Err(fault("reset-root-positive-support"));
                }
                mass = cx.arithmetic(RationalArithmetic::Add(&mass, &edge.probability))?;
                if !reached[to] {
                    reached[to] = true;
                    queue[end] = to;
                    end += 1;
                }
            }
            if mass != one() {
                return Err(fault("reset-root-law-mass"));
            }
        }
    }
    if end != count {
        return Err(fault("reset-root-unreachable-row"));
    }
    let mut ranks = cx.filled(count, None)?;
    for (state, is_target) in target.iter().enumerate() {
        cx.step()?;
        if *is_target {
            ranks[state] = Some(0);
        }
    }
    // A pass reads only ranks below its own level, even if a predecessor was
    // inserted earlier in this same pass. At most n levels can add a root.
    for level in 1..=count {
        let mut changed = false;
        for state in 0..count {
            cx.step()?;
            if ranks[state].is_some() || graph.choices[state].is_empty() {
                continue;
            }
            let mut every_action = true;
            for action in &graph.choices[state] {
                cx.step()?;
                let mut progresses = false;
                for edge in &action.edges {
                    cx.step()?;
                    if ranks[edge.to.index()].is_some_and(|rank| rank < level) {
                        progresses = true;
                    }
                }
                every_action &= progresses;
            }
            if every_action {
                ranks[state] = Some(level);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    for rank in &ranks {
        cx.step()?;
        if rank.is_none() {
            return Ok(None);
        }
    }
    Ok(Some(ranks))
}

/// Greatest support-closed set admitting an included-endpoint tight action.
///
/// Call only after `all_action_ranks` succeeded on this same immutable graph.
/// `values` is the selected side's exact endpoint Bellman solution, proved by
/// the caller's solver. `included[state][choice]` authenticates whether that
/// very law's endpoint is legal; a distinct singleton law cannot legalize it.
/// The scan checks the selected Bellman inequalities and equality itself.
/// It considers every included tight action, even if the solver chose another.
#[implements("FR-922-AC-15", "FR-922-AC-16", "FR-198-AC-15")]
pub(super) fn legal_tight_attainment(
    graph: &Graph<'_>,
    target: &[bool],
    initial: usize,
    values: &[Rational],
    included: &[Vec<bool>],
    objective: UnboundedObjective,
    cx: &mut Context<'_>,
) -> Result<bool, ProductRefusal> {
    cx.step()?;
    let count = graph.product.states.len();
    if initial >= count
        || target.len() != count
        || values.len() != count
        || included.len() != count
        || graph.choices.len() != count
    {
        return Err(fault("reset-root-attainment-domain"));
    }
    if target[initial] {
        if count != 1 || !values[initial].is_zero() {
            return Err(fault("reset-root-initial-target"));
        }
        cx.value(&values[initial])?;
        return Ok(true);
    }
    cx.numeric_scratch()?;
    // Authenticate every successor value before the first arithmetic step;
    // a forward edge may refer to a row not visited by the action scan yet.
    for (state, value) in values.iter().enumerate() {
        cx.value(value)?;
        if cx.order(OrderingOperator::Less, value, &zero())? || (target[state] && !value.is_zero())
        {
            return Err(fault("reset-root-value-domain"));
        }
    }
    // Reserve all tight-action bits before creating any rows. Include Vec
    // headers because the outer and inner allocations coexist.
    cx.reserve::<Vec<bool>>(count)?;
    for (state, row) in included.iter().enumerate() {
        cx.step()?;
        if row.len() != graph.choices[state].len() {
            return Err(fault("reset-root-endpoint-domain"));
        }
        cx.reserve::<bool>(row.len())?;
    }
    let mut tight = Vec::new();
    tight
        .try_reserve_exact(count)
        .map_err(|_| allocation_refusal())?;
    for state in 0..count {
        let mut row = Vec::new();
        row.try_reserve_exact(included[state].len())
            .map_err(|_| allocation_refusal())?;
        for (choice, action) in graph.choices[state].iter().enumerate() {
            cx.step()?;
            if target[state] {
                row.push(false);
                continue;
            }
            let mut value = zero();
            for edge in &action.edges {
                cx.step()?;
                cx.value(&edge.elapsed)?;
                if cx.order(OrderingOperator::LessOrEqual, &edge.elapsed, &zero())? {
                    return Err(fault("reset-root-positive-delay"));
                }
                let continuation = values
                    .get(edge.to.index())
                    .ok_or_else(|| fault("reset-root-value-successor"))?;
                let total = cx.arithmetic(RationalArithmetic::Add(&edge.elapsed, continuation))?;
                let weighted =
                    cx.arithmetic(RationalArithmetic::Multiply(&edge.probability, &total))?;
                value = cx.arithmetic(RationalArithmetic::Add(&value, &weighted))?;
            }
            let violates = match objective {
                UnboundedObjective::Min => {
                    cx.order(OrderingOperator::Less, &value, &values[state])?
                }
                UnboundedObjective::Max => {
                    cx.order(OrderingOperator::Greater, &value, &values[state])?
                }
            };
            if violates {
                return Err(fault("reset-root-bellman-inequality"));
            }
            row.push(included[state][choice] && value == values[state]);
        }
        tight.push(row);
    }
    let mut retained = cx.filled(count, true)?;
    loop {
        let mut changed = false;
        for state in 0..count {
            cx.step()?;
            if target[state] || !retained[state] {
                continue;
            }
            let mut survives = false;
            for (choice, action) in graph.choices[state].iter().enumerate() {
                cx.step()?;
                if !tight[state][choice] {
                    continue;
                }
                let mut closed = true;
                for edge in &action.edges {
                    cx.step()?;
                    closed &= retained[edge.to.index()];
                }
                survives |= closed;
            }
            if !survives {
                retained[state] = false;
                changed = true;
            }
        }
        if !changed {
            return Ok(retained[initial]);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::exact_probabilistic::unbounded::default_refinement_meter;
    use crate::exact_probabilistic::{
        ProbEdge, ProbKey, ProbProduct, ProbStateId, ProductAction, ProductKind,
    };
    use ix_trace_rs::trace;

    fn number(value: i64) -> Rational {
        Rational::from_integer(Integer::from(value))
    }

    fn half() -> Rational {
        Rational::new(Integer::one(), Integer::from(2_i64)).expect("nonzero denominator")
    }

    fn key(state: u8) -> ProbKey {
        ProbKey {
            binding: None,
            activation_binding: None,
            model: vec![state],
            monitor: None,
            accumulator: None,
            pending: None,
            certificate_state: None,
        }
    }

    fn edge(from: usize, to: usize, action: u8, probability: Rational, delay: i64) -> ProbEdge {
        ProbEdge {
            from: ProbStateId(from),
            choice: ProductAction::PostState(Box::new(key(action))),
            action: None,
            draw: None,
            to: ProbStateId(to),
            probability,
            elapsed: number(delay),
            rewards: Vec::new(),
        }
    }

    fn product(count: u8, edges: Vec<ProbEdge>) -> ProbProduct {
        ProbProduct {
            states: (0..count).map(key).collect(),
            kind: ProductKind::Mdp,
            edges,
            initial: Vec::new(),
            decided: Vec::new(),
            labels: Vec::new(),
            fairness_operations: Vec::new(),
            fairness: Vec::new(),
        }
    }

    fn with_context<T>(run: impl FnOnce(&mut Context<'_>) -> T) -> T {
        let cancel = Cancel::new();
        let mut meter = default_refinement_meter(&cancel);
        let mut retained = 0;
        run(&mut Context {
            meter: &mut meter,
            cancel: &cancel,
            retained: &mut retained,
            max_bytes: 1_000_000,
            max_bits: 64,
        })
    }

    #[trace("FR-198-AC-12")]
    #[test]
    fn safe_selected_exit_does_not_hide_another_actions_closed_retry() {
        let product = product(2, vec![edge(0, 1, 0, one(), 1), edge(0, 0, 1, one(), 1)]);
        let graph = Graph::with_terminals(&product, &[None, Some(zero())]).expect("finite graph");
        let ranks = with_context(|cx| all_action_ranks(&graph, &[false, true], 0, cx))
            .expect("completed scan");
        assert_eq!(ranks, None);
    }

    #[trace("FR-198-AC-12", "FR-198-AC-15")]
    #[test]
    fn initial_goal_attainment_needs_no_numeric_workspace() {
        let product = product(1, Vec::new());
        let graph = Graph::with_terminals(&product, &[Some(zero())]).expect("stopped target");
        assert!(with_context(|cx| {
            cx.max_bytes = 0;
            cx.max_bits = 1;
            legal_tight_attainment(
                &graph,
                &[true],
                0,
                &[zero()],
                &[vec![]],
                UnboundedObjective::Min,
                cx,
            )
        })
        .expect("target has no arithmetic or action workspace"));
    }

    #[trace("FR-198-AC-12")]
    #[test]
    fn every_positive_exit_retry_law_supplies_a_uniform_rank() {
        let product = product(
            2,
            vec![
                edge(0, 0, 0, half(), 1),
                edge(0, 1, 0, half(), 1),
                edge(0, 0, 1, half(), 2),
                edge(0, 1, 1, half(), 2),
            ],
        );
        let graph = Graph::with_terminals(&product, &[None, Some(zero())]).expect("finite graph");
        let ranks = with_context(|cx| all_action_ranks(&graph, &[false, true], 0, cx))
            .expect("completed scan");
        assert_eq!(ranks, Some(vec![Some(1), Some(0)]));
    }

    #[trace("FR-198-AC-12")]
    #[test]
    fn initially_true_goal_requires_no_nonempty_probability_law() {
        let product = product(1, Vec::new());
        let graph = Graph::with_terminals(&product, &[Some(zero())]).expect("stopped target");
        let ranks =
            with_context(|cx| all_action_ranks(&graph, &[true], 0, cx)).expect("completed scan");
        assert_eq!(ranks, Some(vec![Some(0)]));
        assert!(with_context(|cx| legal_tight_attainment(
            &graph,
            &[true],
            0,
            &[zero()],
            &[vec![]],
            UnboundedObjective::Min,
            cx,
        ))
        .expect("zero-operation attainment"));
    }

    #[trace("FR-922-AC-16")]
    #[test]
    fn another_included_tight_identity_can_attain_an_excluded_endpoint_value() {
        let product = product(
            2,
            vec![
                edge(0, 0, 0, half(), 1),
                edge(0, 1, 0, half(), 1),
                edge(0, 0, 1, half(), 1),
                edge(0, 1, 1, half(), 1),
                edge(0, 0, 2, half(), 2),
                edge(0, 1, 2, half(), 2),
            ],
        );
        let graph = Graph::with_terminals(&product, &[None, Some(zero())]).expect("finite graph");
        with_context(|cx| {
            assert!(all_action_ranks(&graph, &[false, true], 0, cx)
                .expect("completed properness")
                .is_some());
            let values = [number(2), zero()];
            assert!(!legal_tight_attainment(
                &graph,
                &[false, true],
                0,
                &values,
                &[vec![false, false, true], vec![]],
                UnboundedObjective::Min,
                cx,
            )
            .expect("minimum scan"));
            assert!(legal_tight_attainment(
                &graph,
                &[false, true],
                0,
                &values,
                &[vec![false, true, true], vec![]],
                UnboundedObjective::Min,
                cx,
            )
            .expect("alternative included tight action"));
            assert!(legal_tight_attainment(
                &graph,
                &[false, true],
                0,
                &[number(4), zero()],
                &[vec![false, false, true], vec![]],
                UnboundedObjective::Max,
                cx,
            )
            .expect("selected maximum is independently attained"));
        });
    }

    #[trace("FR-922-AC-16")]
    #[test]
    fn a_tight_initial_action_loses_attainment_if_any_draw_cannot_attain() {
        let product = product(
            3,
            vec![
                edge(0, 1, 0, half(), 1),
                edge(0, 2, 0, half(), 1),
                edge(1, 2, 0, one(), 1),
            ],
        );
        let graph =
            Graph::with_terminals(&product, &[None, None, Some(zero())]).expect("finite graph");
        with_context(|cx| {
            assert!(all_action_ranks(&graph, &[false, false, true], 0, cx)
                .expect("proper graph")
                .is_some());
            let values = [
                Rational::new(Integer::from(3_i64), Integer::from(2_i64))
                    .expect("nonzero denominator"),
                one(),
                zero(),
            ];
            assert!(!legal_tight_attainment(
                &graph,
                &[false, false, true],
                0,
                &values,
                &[vec![true], vec![false], vec![]],
                UnboundedObjective::Min,
                cx,
            )
            .expect("support closure removes initial after its successor"));
        });
    }

    #[trace("FR-198-AC-15")]
    #[test]
    fn storage_and_cancellation_are_typed_stops_before_semantic_failure() {
        let product = product(2, vec![edge(0, 1, 0, one(), 1)]);
        let graph = Graph::with_terminals(&product, &[None, Some(zero())]).expect("finite graph");
        with_context(|cx| {
            cx.max_bytes = 0;
            assert!(matches!(
                all_action_ranks(&graph, &[false, true], 0, cx),
                Err(ProductRefusal::Stopped(ProductStop::Limit {
                    limit: ModelCheckLimit::CertificateMaxWorkingBytes,
                    value: 0,
                }))
            ));
        });
        with_context(|cx| {
            cx.cancel.cancel(filament_exact::CancelCause::Requested);
            assert!(matches!(
                all_action_ranks(&graph, &[false, true], 0, cx),
                Err(ProductRefusal::Stopped(ProductStop::Cancelled(
                    filament_exact::CancelCause::Requested,
                )))
            ));
        });
        with_context(|cx| {
            *cx.meter = Meter::new(fsl_replay::spine::default_accounting(0));
            assert!(matches!(
                all_action_ranks(&graph, &[false, true], 0, cx),
                Err(ProductRefusal::PredicateRefused(ClauseOutcome::Incomplete(
                    _
                )))
            ));
        });
    }

    #[trace("FR-198-AC-12")]
    #[test]
    fn a_pretarget_terminal_is_improper_and_an_unreachable_row_is_invalid() {
        let empty = product(1, Vec::new());
        let graph = Graph {
            product: &empty,
            choices: vec![vec![]],
        };
        assert!(with_context(|cx| all_action_ranks(&graph, &[false], 0, cx))
            .expect("completed terminal scan")
            .is_none());

        let extra = product(3, vec![edge(0, 1, 0, one(), 1), edge(2, 1, 0, one(), 1)]);
        let graph = Graph::with_terminals(&extra, &[None, Some(zero()), None])
            .expect("valid but disconnected graph");
        assert!(matches!(
            with_context(|cx| all_action_ranks(&graph, &[false, true, false], 0, cx)),
            Err(ProductRefusal::Internal(_))
        ));
    }

    #[trace("FR-198-AC-12")]
    #[test]
    fn invalid_probability_support_cannot_establish_rank_descent() {
        let product = product(2, vec![edge(0, 1, 0, zero(), 1)]);
        let graph = Graph {
            product: &product,
            choices: vec![
                vec![crate::exact_probabilistic::unbounded::Choice {
                    edges: vec![&product.edges[0]],
                }],
                vec![],
            ],
        };
        assert!(matches!(
            with_context(|cx| all_action_ranks(&graph, &[false, true], 0, cx)),
            Err(ProductRefusal::Internal(_))
        ));
    }
}
