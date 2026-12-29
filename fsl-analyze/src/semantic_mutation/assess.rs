// SPDX-License-Identifier: AGPL-3.0-or-later

use filament_exact::{Bounds, Cancel, Stop};
use fsl_engine_mutation::{Calls, Cell, CellStop, ValueObservation, WorkerTeam};
use fsl_eval::execution::{Interpreter, InterpreterPrepared, PrepareLimits};
use ix_trace_rs::implements;

use super::budget::{WorkBudget, admit, buffer};
use super::window::{
    CheckedEntry, Screening, ScreeningResult, ScreeningWindow, WindowInput, with_parent_cancel,
};
use super::{
    BoundedCampaign, CampaignRefusal, CampaignReport, CampaignResources, CampaignStop, Disposition,
    Domain, FixedCase, Mutant, MutantReport, MutationWindow, Predicate, ScopedStop,
    SuiteDisposition, WindowFault, Witness, Witnesses,
};

#[derive(Clone, Copy, Eq, PartialEq)]
pub(super) enum Observation {
    Boolean(bool),
    Undefined,
}

impl From<&ValueObservation> for Observation {
    fn from(value: &ValueObservation) -> Self {
        match value {
            ValueObservation::Boolean(value) => Self::Boolean(*value),
            ValueObservation::Undefined { .. } => Self::Undefined,
        }
    }
}

#[derive(Clone, Copy)]
enum Direction {
    Original,
    Mutant,
    Definedness,
}

impl Direction {
    fn compare(original: Observation, mutant: Observation) -> Option<Self> {
        match (original, mutant) {
            (Observation::Boolean(true), Observation::Boolean(false)) => Some(Self::Original),
            (Observation::Boolean(false), Observation::Boolean(true)) => Some(Self::Mutant),
            (Observation::Boolean(_), Observation::Undefined)
            | (Observation::Undefined, Observation::Boolean(_)) => Some(Self::Definedness),
            _ => None,
        }
    }

    fn slot(self, set: &mut Witnesses) -> &mut Option<Witness> {
        match self {
            Self::Original => &mut set.original_only,
            Self::Mutant => &mut set.mutant_only,
            Self::Definedness => &mut set.definedness,
        }
    }
}

struct Windows {
    team: WorkerTeam,
    proposals: Vec<Option<Cell>>,
    work: WorkBudget,
}

impl Windows {
    fn new(
        resources: &CampaignResources<'_>,
        width: usize,
        possible: usize,
    ) -> Result<Self, CampaignRefusal> {
        let mut proposals = buffer(width)?;
        proposals.resize_with(width, || None);
        Ok(Self {
            team: WorkerTeam::new(resources.workers).map_err(|_| CampaignRefusal::Workers)?,
            proposals,
            work: WorkBudget::new(resources.limits, possible),
        })
    }

    fn start<'p, P: ScreeningWindow<'p>>(
        &mut self,
        range: std::ops::Range<usize>,
        domain: Domain,
        proposing: &mut P,
        native: &Calls<'_, 'p, InterpreterPrepared<'p>>,
    ) -> Result<(usize, bool), CampaignStop> {
        if let Some(cause) = native.bounds.cancel().cause() {
            return Err(CampaignStop::Cancelled(cause));
        }
        let first = range.start;
        let count = self.work.window(range.len().min(self.proposals.len()))?;
        let candidate_cancel = Cancel::new();
        let candidate_bounds =
            Bounds::new(native.bounds.limits().clone(), candidate_cancel.clone());
        let result = with_parent_cancel(native.bounds.cancel(), &candidate_cancel, || {
            proposing.fill(
                WindowInput {
                    team: &self.team,
                    predicate: native.predicate,
                    call: native.budget,
                    bounds: &candidate_bounds,
                    window: MutationWindow {
                        domain,
                        ordinals: first..first + count,
                    },
                },
                &mut self.proposals[..count],
                &mut self.work,
            )
        })?;
        if let Some(cause) = native.bounds.cancel().cause() {
            return Err(CampaignStop::Cancelled(cause));
        }
        if let ScreeningResult::Accelerator(result) = result {
            result?;
            return Ok((count, true));
        }
        Ok((count, false))
    }

    fn checked<'p>(
        &mut self,
        first: usize,
        offset: usize,
        domain: Domain,
        native: &Calls<'_, 'p, InterpreterPrepared<'p>>,
    ) -> Result<ValueObservation, CampaignStop> {
        if let Some(cause) = native.bounds.cancel().cause() {
            return Err(CampaignStop::Cancelled(cause));
        }
        self.work.native_call()?;
        let observed = native.row(domain, first + offset).map_err(cell_stop)?;
        if let Some(cause) = native.bounds.cancel().cause() {
            return Err(CampaignStop::Cancelled(cause));
        }
        let proposed = self.proposals[offset]
            .take()
            .ok_or(CampaignStop::Disagreement)?
            .map_err(|_| {
                CampaignStop::Window(WindowFault::Disagreement {
                    ordinal: first + offset,
                })
            })?;
        if observed != proposed {
            return Err(CampaignStop::Window(WindowFault::Disagreement {
                ordinal: first + offset,
            }));
        }
        Ok(observed)
    }

    fn clear(&mut self) {
        self.proposals.fill_with(|| None);
    }
}

fn cell_stop(stop: CellStop) -> CampaignStop {
    match stop {
        CellStop::Call(failure) => match *failure {
            filament_eval::CallFailure::Cancelled(cause) => CampaignStop::Cancelled(cause),
            filament_eval::CallFailure::Storage {
                stop: Stop::Cancelled { cause },
                ..
            } => CampaignStop::Cancelled(cause),
            failure => CampaignStop::Cell(CellStop::Call(Box::new(failure))),
        },
        CellStop::Evaluation(Stop::Cancelled { cause }) => CampaignStop::Cancelled(cause),
        stop => CampaignStop::Cell(stop),
    }
}

struct Subject<'a, 'p, P> {
    native: Calls<'a, 'p, InterpreterPrepared<'p>>,
    proposer: P,
}

impl<'a, 'p, P> Subject<'a, 'p, P> {
    fn new(
        predicate: Predicate<'p>,
        proposer: P,
        native: &'a InterpreterPrepared<'p>,
        resources: &CampaignResources<'a>,
    ) -> Self {
        let budget = resources.limits.call;
        let bounds = resources.bounds;
        Self {
            native: Calls {
                predicate,
                prepared: native,
                budget,
                bounds,
            },
            proposer,
        }
    }
}

pub(super) fn run<'p, B: Screening<'p>>(
    request: BoundedCampaign<'p>,
    backend: &mut B,
    resources: CampaignResources<'_>,
    accelerated: bool,
) -> Result<CampaignReport<'p>, CampaignRefusal> {
    let admission = admit(&request, &resources, accelerated)?;
    backend.allow_provider(admission.provider_scratch.is_some());
    let original = request
        .original
        .admit(request.domain)
        .ok_or(CampaignRefusal::OriginalSignature)?;
    let mut original_values = buffer(admission.rows)?;
    let mut mutants = buffer(request.mutants.len())?;
    let mut windows = Windows::new(&resources, admission.window, admission.possible)?;
    backend.after_admission(request.domain, admission.rows, resources.bounds);
    let original_stop = match prepare(
        backend,
        CheckedEntry {
            predicate: request.original,
            domain: request.domain,
            width: admission.window,
            original_resident: false,
        },
        &mut windows.work,
        resources.bounds,
    ) {
        Ok((proposer, native)) => {
            let mut source = Subject::new(request.original, proposer, &native, &resources);
            let stop = cache_original(
                &mut windows,
                &mut source,
                request.domain,
                admission.rows,
                &mut original_values,
            );
            windows.clear();
            for mutant in request.mutants {
                let scope = MutantScope {
                    domain: request.domain,
                    original_values: &original_values,
                    original: &source.native,
                    fixed: request.fixed,
                    rows: admission.rows,
                };
                mutants.push(assess_mutant(
                    mutant,
                    scope,
                    backend,
                    &resources,
                    &mut windows,
                ));
                windows.clear();
            }
            stop
        }
        Err(cause) => {
            mutants.extend(request.mutants.iter().map(fresh_report));
            Some(ScopedStop {
                ordinal: None,
                cause,
            })
        }
    };
    let eligible = |report: &&MutantReport<'_>| {
        report.disposition != Disposition::Unresolved && report.semantic.any()
    };
    let distinguishable = mutants.iter().filter(eligible).count();
    let detected = mutants
        .iter()
        .filter(eligible)
        .filter(|report| report.suite == SuiteDisposition::Detected)
        .count();
    let original_rows = original_values.len();
    let WorkBudget { work, .. } = windows.work;
    drop(windows.proposals);
    drop(windows.team);
    drop(original_values);
    drop(admission.scratch);
    Ok(CampaignReport {
        original,
        domain: request.domain,
        original_rows,
        original_stop,
        mutants,
        distinguishable,
        detected,
        sensitivity: (distinguishable > 0).then_some((detected, distinguishable)),
        work,
        _storage: admission.report,
    })
}

fn prepare<'p, B: Screening<'p>>(
    backend: &mut B,
    entry: CheckedEntry<'p>,
    work: &mut WorkBudget,
    bounds: &Bounds,
) -> Result<(B::Prepared, InterpreterPrepared<'p>), CampaignStop> {
    if let Some(cause) = bounds.cancel().cause() {
        return Err(CampaignStop::Cancelled(cause));
    }
    let predicate = entry.predicate;
    let proposer = backend.prepare(entry, work, bounds)?;
    let native = predicate
        .prepare(
            &Interpreter,
            &PrepareLimits {
                compile_steps: 0,
                code_bytes: 0,
            },
            bounds,
        )
        .map_err(CampaignStop::Prepare)?;
    Ok((proposer, native))
}

fn cache_original<'p, P: ScreeningWindow<'p>>(
    windows: &mut Windows,
    subject: &mut Subject<'_, 'p, P>,
    domain: Domain,
    rows: usize,
    values: &mut Vec<Observation>,
) -> Option<ScopedStop> {
    while values.len() < rows {
        let first = values.len();
        let (count, atomic) =
            match windows.start(first..rows, domain, &mut subject.proposer, &subject.native) {
                Ok(window) => window,
                Err(cause) => {
                    return Some(ScopedStop {
                        ordinal: Some(first),
                        cause,
                    });
                }
            };
        for offset in 0..count {
            match windows.checked(first, offset, domain, &subject.native) {
                Ok(value) => {
                    values.push(Observation::from(&value));
                    windows.work.work.committed += 1;
                }
                Err(cause) => {
                    let invalid_provider_window = atomic
                        && matches!(&cause, CampaignStop::Window(_) | CampaignStop::Disagreement);
                    if invalid_provider_window {
                        windows.work.work.committed -= values.len() - first;
                        values.truncate(first);
                    }
                    return Some(ScopedStop {
                        ordinal: Some(if invalid_provider_window {
                            first
                        } else {
                            first + offset
                        }),
                        cause,
                    });
                }
            }
        }
    }
    None
}

struct MutantScope<'a, 'p> {
    domain: Domain,
    original_values: &'a [Observation],
    original: &'a Calls<'a, 'p, InterpreterPrepared<'p>>,
    fixed: &'a [FixedCase],
    rows: usize,
}

fn fresh_report<'p>(mutant: &Mutant<'p>) -> MutantReport<'p> {
    MutantReport {
        id: mutant.id,
        operator: mutant.operator,
        occurrence: mutant.occurrence,
        checked: None,
        disposition: Disposition::Unresolved,
        semantic: Witnesses::default(),
        fixed: Witnesses::default(),
        fixed_rows: 0,
        suite: SuiteDisposition::Incomplete,
        verified_rows: 0,
        stop: None,
    }
}

#[implements("FR-1075-AC-1", "FR-1075-AC-2")]
fn assess_mutant<'p, B: Screening<'p>>(
    mutant: &Mutant<'p>,
    scope: MutantScope<'_, 'p>,
    backend: &mut B,
    resources: &CampaignResources<'_>,
    windows: &mut Windows,
) -> MutantReport<'p> {
    let mut report = fresh_report(mutant);
    report.checked = mutant.predicate.admit(scope.domain);
    if report.checked.is_none() {
        report.disposition = Disposition::Unsupported;
        return report;
    }
    if scope.original_values.is_empty() {
        return report;
    }
    match prepare(
        backend,
        CheckedEntry {
            predicate: mutant.predicate,
            domain: scope.domain,
            width: windows.proposals.len(),
            original_resident: true,
        },
        &mut windows.work,
        resources.bounds,
    ) {
        Ok((proposer, native)) => {
            let mut subject = Subject::new(mutant.predicate, proposer, &native, resources);
            complete_mutant(&mut report, scope, &mut subject, windows);
        }
        Err(cause) => {
            report.stop = Some(ScopedStop {
                ordinal: None,
                cause,
            })
        }
    }
    report
}

struct Assessment<'a, 'p> {
    scope: MutantScope<'a, 'p>,
    native: &'a Calls<'a, 'p, InterpreterPrepared<'p>>,
    comparable: bool,
    oracle_mismatch: bool,
}

impl Assessment<'_, '_> {
    fn commit(
        &mut self,
        report: &mut MutantReport<'_>,
        ordinal: usize,
        mutant: ValueObservation,
        work: &mut WorkBudget,
    ) -> Result<(), CampaignStop> {
        if let Some(cause) = self.native.bounds.cancel().cause() {
            return Err(CampaignStop::Cancelled(cause));
        }
        let original = self.scope.original_values[ordinal];
        let mutant_kind = Observation::from(&mutant);
        let direction = Direction::compare(original, mutant_kind);
        let fixed = self
            .scope
            .fixed
            .get(report.fixed_rows)
            .filter(|row| row.ordinal == ordinal);
        let oracle_agrees =
            fixed.is_some_and(|case| original == Observation::Boolean(case.expected));
        if let Some(direction) = direction {
            let semantic_slot = direction.slot(&mut report.semantic);
            let fixed_slot = direction.slot(&mut report.fixed);
            let semantic = semantic_slot
                .is_none()
                .then(|| self.replay(ordinal, original, &mutant, work))
                .transpose()?;
            let confirmed_fixed = (oracle_agrees && fixed_slot.is_none())
                .then(|| self.replay(ordinal, original, &mutant, work))
                .transpose()?;
            if semantic.is_some() {
                *semantic_slot = semantic;
            }
            if confirmed_fixed.is_some() {
                *fixed_slot = confirmed_fixed;
            }
        }
        self.comparable &= matches!(
            (original, mutant_kind),
            (Observation::Boolean(_), Observation::Boolean(_))
        );
        if fixed.is_some() {
            self.oracle_mismatch |= !oracle_agrees;
            report.fixed_rows += 1;
        }
        report.verified_rows += 1;
        work.work.committed += 1;
        Ok(())
    }

    #[implements("FR-1075-AC-1", "FR-1075-AC-2")]
    fn replay(
        &self,
        ordinal: usize,
        original: Observation,
        mutant: &ValueObservation,
        work: &mut WorkBudget,
    ) -> Result<Witness, CampaignStop> {
        work.replay_pair()?;
        let domain = self.scope.domain;
        // Execute both witnessed invocations even if one side fails so a
        // reserved replay pair accounts for both attempts.
        let first = self.scope.original.row(domain, ordinal);
        let second = self.native.row(domain, ordinal);
        let original_replay = first.map_err(cell_stop)?;
        let mutant_replay = second.map_err(cell_stop)?;
        if Observation::from(&original_replay) != original || &mutant_replay != mutant {
            return Err(CampaignStop::Disagreement);
        }
        Ok(Witness {
            ordinal,
            input: domain.input(ordinal).ok_or(CampaignStop::Disagreement)?,
            original: original_replay,
            mutant: mutant_replay,
        })
    }

    fn finish(self, report: &mut MutantReport<'_>) {
        report.suite = if report.fixed.any() {
            SuiteDisposition::Detected
        } else if self.oracle_mismatch {
            SuiteDisposition::OracleMismatch
        } else if report.fixed_rows == self.scope.fixed.len() {
            SuiteDisposition::Missed
        } else {
            SuiteDisposition::Incomplete
        };

        let complete = report.verified_rows == self.scope.rows && self.comparable;
        report.disposition = match (&report.semantic.original_only, &report.semantic.mutant_only) {
            (Some(_), Some(_)) => Disposition::Incomparable,
            (Some(_), None) if complete => Disposition::Stronger,
            (None, Some(_)) if complete => Disposition::Weaker,
            (Some(_), None) | (None, Some(_)) => Disposition::Distinguishable,
            (None, None) if report.semantic.definedness.is_some() => {
                Disposition::DefinednessDifference
            }
            (None, None) if complete => Disposition::Equivalent,
            (None, None) => Disposition::Unresolved,
        };
    }
}

fn complete_mutant<'p, P: ScreeningWindow<'p>>(
    report: &mut MutantReport<'_>,
    scope: MutantScope<'_, '_>,
    subject: &mut Subject<'_, 'p, P>,
    windows: &mut Windows,
) {
    let mut assessment = Assessment {
        scope,
        native: &subject.native,
        comparable: true,
        oracle_mismatch: false,
    };
    let end = assessment.scope.original_values.len();
    while report.verified_rows < end {
        let first = report.verified_rows;
        let (count, atomic) = match windows.start(
            first..end,
            assessment.scope.domain,
            &mut subject.proposer,
            &subject.native,
        ) {
            Ok(window) => window,
            Err(cause) => {
                report.stop = Some(ScopedStop {
                    ordinal: Some(first),
                    cause,
                });
                break;
            }
        };
        let settled_fixed = report.fixed_rows;
        let flags = (assessment.comparable, assessment.oracle_mismatch);
        for offset in 0..count {
            let result = windows
                .checked(first, offset, assessment.scope.domain, &subject.native)
                .and_then(|value| {
                    assessment.commit(report, first + offset, value, &mut windows.work)
                });
            if let Err(cause) = result {
                let invalid_provider_window = atomic
                    && matches!(&cause, CampaignStop::Window(_) | CampaignStop::Disagreement);
                report.stop = Some(ScopedStop {
                    ordinal: Some(if invalid_provider_window {
                        first
                    } else {
                        first + offset
                    }),
                    cause,
                });
                if invalid_provider_window {
                    windows.work.work.committed -= report.verified_rows - first;
                    report.verified_rows = first;
                    report.fixed_rows = settled_fixed;
                    (assessment.comparable, assessment.oracle_mismatch) = flags;
                    for set in [&mut report.semantic, &mut report.fixed] {
                        for witness in [
                            &mut set.original_only,
                            &mut set.mutant_only,
                            &mut set.definedness,
                        ] {
                            if witness
                                .as_ref()
                                .is_some_and(|witness| witness.ordinal >= first)
                            {
                                *witness = None;
                            }
                        }
                    }
                }
                break;
            }
        }
        if report.stop.is_some() {
            break;
        }
    }
    assessment.finish(report);
}
