//! FR-523: the per-call counters and the execution context they sit in front
//! of.
//!
//! [`CallCounters`] is what a temporal evidence call charges: every unit of
//! work names the counters it spends, each counter is charged before the
//! context's step counter is dispatched, and a charge any counter refuses is
//! not performed and raises nothing. One call has one [`CallCounters`], so
//! the counters are per call; the [`EvalContext`] under it is the route's and
//! its one step counter is shared by every call of the route. The thirteen
//! counters are stage-owned discrete counts: they are not the step counter and
//! no count of the step counter feeds a verdict or an identity.

use filament_exact::Needed;
use fsl_foundation::diagnostic::LimitKind;
use fsl_foundation::stop_record::{StopCause, StopNeeded, StopRecord, StopUnit};
use fsl_foundation::Setting;

use super::limits::{CounterKind, EvidenceCounter, EvidenceUsage, TemporalEvidenceLimits};
use super::work::{ClauseWork, ReachFault};
use crate::context::EvalContext;
use filament_checked::model::temporal::CheckedFormula;

/// A counter reached its ceiling: `Incomplete(LimitReached{limit, value,
/// setting})` of FR-523 "Outputs".
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LimitReached {
    /// The counter whose charge was refused.
    pub counter: EvidenceCounter,
    /// The limit kind of FR-255 for the counter's setting.
    pub limit: LimitKind,
    /// The ceiling, as the call was given it.
    pub value: u64,
    /// The counter's setting name.
    pub setting: Setting,
    /// The opaque identity of the assessed instance, when the stop is at the
    /// instance. The clause-level stops (`formula_nodes`, `history_span`
    /// and tick arithmetic) assess no instance and carry none.
    pub instance: Option<Box<[u8]>>,
}

impl LimitReached {
    /// The portable stop record of this stop: a `search-limit` against the
    /// counter's setting, which the next unit would have exceeded.
    pub fn record(&self) -> Box<StopRecord> {
        Box::new(StopRecord {
            cause: StopCause::SearchLimit,
            setting: Some(self.setting.name()),
            bound: Some(self.value),
            needed: Some(StopNeeded {
                amount: Needed::AtLeast(self.value.saturating_add(1)),
                unit: StopUnit::Count,
            }),
            location: None,
            call_stack: Vec::new(),
            position: None,
            steps: None,
        })
    }
}

/// Why a charge of the call was refused. Neither carries a truth value.
#[derive(Clone, Debug, PartialEq)]
pub enum EvidenceStop {
    /// One of the thirteen counters reached its ceiling.
    Limit(LimitReached),
    /// Every counter admitted the charge and the execution context stopped at
    /// a bound or an interruption.
    Stopped {
        /// The portable record of the stop.
        record: Box<StopRecord>,
        /// The opaque identity of the assessed instance.
        instance: Option<Box<[u8]>>,
    },
}

/// One unit of work: one dispatch of the context under the counters it spends
/// (FR-523 "Counters").
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Visit {
    /// A visit of a temporal node at a position, or the resolution of one
    /// delivery or origin: `evaluation_steps` only.
    Step,
    /// A position scanned to determine eligibility: `positions`,
    /// `evaluation_steps` and `visited`.
    Scan,
    /// An atomic `holds` lookup, including one that finds no valuation:
    /// `valuations`, `evaluation_steps` and `visited`.
    Lookup,
    /// A capture established and retained: `captures`, `evaluation_steps`
    /// and `visited`.
    Capture,
    /// An evicted record consulted (FR-524): `evaluation_steps` and
    /// `visited`.
    Evicted,
    /// An atomic lookup at a silent sample (FR-504): `valuations` and
    /// `visited`, and a dispatch of the context. A silent sample is not
    /// an observed position, so no charge made at one spends
    /// `evaluation_steps` or `positions` (FR-523).
    SilentLookup,
    /// An operator node visited at a silent sample: a dispatch of the
    /// context only (FR-523).
    SilentStep,
    /// A silent sample scanned by an operator node: a dispatch of the context
    /// only.
    SilentScan,
}

impl Visit {
    /// The counters one unit of this kind spends, in counter-table order.
    const fn spends(self) -> &'static [EvidenceCounter] {
        match self {
            Self::Step => &[EvidenceCounter::EvaluationSteps],
            Self::Scan => &[
                EvidenceCounter::Positions,
                EvidenceCounter::EvaluationSteps,
                EvidenceCounter::Visited,
            ],
            Self::Lookup => &[
                EvidenceCounter::Valuations,
                EvidenceCounter::EvaluationSteps,
                EvidenceCounter::Visited,
            ],
            Self::Capture => &[
                EvidenceCounter::Captures,
                EvidenceCounter::EvaluationSteps,
                EvidenceCounter::Visited,
            ],
            Self::Evicted => &[EvidenceCounter::EvaluationSteps, EvidenceCounter::Visited],
            Self::SilentLookup => &[EvidenceCounter::Valuations, EvidenceCounter::Visited],
            Self::SilentStep | Self::SilentScan => &[],
        }
    }
}

/// The thirteen counters of one temporal evidence call, with the ceilings they
/// are charged against.
#[derive(Debug)]
pub struct Counts {
    limits: TemporalEvidenceLimits,
    usage: EvidenceUsage,
    instance: Option<Box<[u8]>>,
}

impl Counts {
    fn reached(&self, counter: EvidenceCounter) -> LimitReached {
        LimitReached {
            counter,
            limit: counter.limit_kind(),
            value: self.limits.ceiling(counter),
            setting: counter.setting(),
            instance: self.instance.clone(),
        }
    }

    /// The usage after `charges`, or the first counter, in the order given,
    /// whose ceiling a charge exceeds. Nothing is raised on a refusal.
    fn admit(
        &self,
        charges: impl IntoIterator<Item = (EvidenceCounter, u64)>,
    ) -> Result<EvidenceUsage, LimitReached> {
        let mut next = self.usage;
        for (counter, amount) in charges {
            let proposed = match counter.kind() {
                CounterKind::Cumulative => next.get(counter).checked_add(amount),
                CounterKind::Peak => Some(next.get(counter).max(amount)),
            };
            match proposed {
                Some(value) if value <= self.limits.ceiling(counter) => {
                    next = next.with(counter, value);
                }
                Some(_) | None => return Err(self.reached(counter)),
            }
        }
        Ok(next)
    }

    /// Charge `charges`, or refuse naming the first counter that cannot
    /// take its charge.
    ///
    /// # Errors
    ///
    /// [`LimitReached`] for the first counter whose ceiling the charge
    /// exceeds; no counter is raised.
    pub fn charge(&mut self, charges: &[(EvidenceCounter, u64)]) -> Result<(), LimitReached> {
        self.usage = self.admit(charges.iter().copied())?;
        Ok(())
    }

    /// Charge the counters one unit of `visit` spends, and no dispatch of the
    /// context.
    ///
    /// # Errors
    ///
    /// [`LimitReached`] for the first counter that refuses, none raised.
    pub fn count(&mut self, visit: Visit) -> Result<(), LimitReached> {
        self.charge(
            &visit
                .spends()
                .iter()
                .map(|counter| (*counter, 1))
                .collect::<Vec<_>>(),
        )
    }

    /// The stop of a context that stopped at `record`, at the assessed
    /// instance.
    pub fn stopped(&self, record: Box<StopRecord>) -> EvidenceStop {
        EvidenceStop::Stopped {
            record,
            instance: self.instance.clone(),
        }
    }
}

/// The counters of one temporal evidence call, in front of the execution
/// context it dispatches.
pub struct CallCounters<'m, 'c> {
    counts: Counts,
    ctx: &'m mut EvalContext<'c>,
}

impl<'m, 'c> CallCounters<'m, 'c> {
    /// A call under `limits`, dispatching `ctx`.
    pub fn new(limits: TemporalEvidenceLimits, ctx: &'m mut EvalContext<'c>) -> Self {
        Self {
            counts: Counts {
                limits,
                usage: EvidenceUsage::default(),
                instance: None,
            },
            ctx,
        }
    }

    /// The ceilings of the call.
    pub const fn limits(&self) -> &TemporalEvidenceLimits {
        &self.counts.limits
    }

    /// The counters' measured values so far.
    pub const fn usage(&self) -> EvidenceUsage {
        self.counts.usage
    }

    /// The context under the call.
    pub fn ctx(&self) -> &EvalContext<'c> {
        self.ctx
    }

    /// The context under the call, for work that is not one of the counters'
    /// units.
    pub fn ctx_mut(&mut self) -> &mut EvalContext<'c> {
        self.ctx
    }

    /// The stop of the context at `record`, at the assessed instance.
    pub fn stopped(&self, record: Box<StopRecord>) -> EvidenceStop {
        self.counts.stopped(record)
    }

    /// The counters and the context apart, for a run that dispatches the
    /// context itself and counts its units here.
    pub fn parts(&mut self) -> (&mut Counts, &mut EvalContext<'c>) {
        (&mut self.counts, &mut *self.ctx)
    }

    /// The call now assesses the instance named by the opaque `identity`: a
    /// later stop names it (FR-523 "Stop scope").
    pub fn assess(&mut self, identity: impl Into<Box<[u8]>>) {
        self.counts.instance = Some(identity.into());
    }

    /// Charge `charges`, or refuse naming the first counter that cannot
    /// take its charge.
    ///
    /// # Errors
    ///
    /// [`LimitReached`] for the first counter whose ceiling the charge
    /// exceeds; no counter is raised.
    pub fn charge(&mut self, charges: &[(EvidenceCounter, u64)]) -> Result<(), LimitReached> {
        self.counts.charge(charges)
    }

    /// Charge one unit of `visit`: the counters it spends, then one
    /// dispatch of the context.
    ///
    /// # Errors
    ///
    /// [`EvidenceStop::Limit`] when a counter refuses, naming it, and
    /// [`EvidenceStop::Stopped`] when every counter admitted the unit and the
    /// context stopped. A refused unit leaves every counter as it was: the
    /// operation is not performed.
    pub fn visit(&mut self, visit: Visit) -> Result<(), EvidenceStop> {
        let next = self
            .counts
            .admit(visit.spends().iter().map(|counter| (*counter, 1)))
            .map_err(EvidenceStop::Limit)?;
        crate::temporal::visit::visit(self.ctx).map_err(|record| self.counts.stopped(record))?;
        self.counts.usage = next;
        Ok(())
    }

    /// Admit the clause before any instance is assessed (FR-523 "Tick
    /// arithmetic", "Stop scope"): the distinct formula nodes, the history
    /// span, and the sum `t0 + Hf + m` of every activation anchor `t0` in
    /// checked `u64` arithmetic. `uncertainty` is `Some(u)` under a
    /// `Counter { uncertainty: u }` cover, whose margin is `2u`, and `None`
    /// under `Exact`. No position is visited and the context is not dispatched.
    ///
    /// # Errors
    ///
    /// [`ClauseStop::Limit`] naming `formula_nodes` or `history_span`; a
    /// tick sum, a margin or a reach that does not fit in `u64` names
    /// `history_span`. [`ClauseStop::Unreadable`] for a formula whose
    /// operators carry no finite tick bound.
    pub fn admit_clause(
        &mut self,
        formula: &CheckedFormula,
        uncertainty: Option<u64>,
        anchors: impl IntoIterator<Item = u64>,
    ) -> Result<ClauseWork, ClauseStop> {
        self.admit_work(ClauseWork::of(formula), uncertainty, anchors)
    }

    /// [`Self::admit_clause`] for a clause whose formula was measured
    /// already (a [`super::ClauseFormula`] of a checked package).
    ///
    /// # Errors
    ///
    /// As [`Self::admit_clause`].
    pub fn admit_work(
        &mut self,
        work: Result<ClauseWork, ReachFault>,
        uncertainty: Option<u64>,
        anchors: impl IntoIterator<Item = u64>,
    ) -> Result<ClauseWork, ClauseStop> {
        let work = match work {
            Ok(work) => work,
            Err(ReachFault::Overflow) => {
                return Err(ClauseStop::Limit(
                    self.counts.reached(EvidenceCounter::HistorySpan),
                ));
            }
            Err(fault) => return Err(ClauseStop::Unreadable(fault)),
        };
        self.charge(&[
            (EvidenceCounter::FormulaNodes, work.formula_nodes),
            (EvidenceCounter::Visited, work.formula_nodes),
        ])
        .map_err(ClauseStop::Limit)?;
        self.charge(&[(EvidenceCounter::HistorySpan, work.history_span)])
            .map_err(ClauseStop::Limit)?;
        let margin = match uncertainty {
            None => Some(0),
            Some(uncertainty) => uncertainty.checked_mul(2),
        };
        let fits = margin.is_some_and(|margin| {
            anchors.into_iter().all(|anchor| {
                anchor
                    .checked_add(work.future_reach)
                    .and_then(|sum| sum.checked_add(margin))
                    .is_some()
            })
        });
        if fits {
            Ok(work)
        } else {
            Err(ClauseStop::Limit(
                self.counts.reached(EvidenceCounter::HistorySpan),
            ))
        }
    }
}

/// Why a clause was not admitted.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ClauseStop {
    /// A counter or the tick arithmetic stopped the call before any
    /// instance was assessed.
    Limit(LimitReached),
    /// The formula has no finite tick reach to measure.
    Unreadable(ReachFault),
}
