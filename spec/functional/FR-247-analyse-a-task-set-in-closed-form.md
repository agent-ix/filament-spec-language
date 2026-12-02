---
id: FR-247
title: "Analyse a task set in closed form (EN-7)"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-026
    type: implements
  - target: ix://agent-ix/filament-spec-language/ADR-026
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-014
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-246
    type: depends_on
---
# FR-247: Analyse a task set in closed form (EN-7)

## Description

EN-7 SHALL decide schedulability and response claims in exact rational
arithmetic by fixed-priority response-time analysis, the EDF
processor-demand test with Quick Processor-demand Analysis, and AMC-rtb
for dual-criticality task sets (ADR-026 RT-4 to RT-6). Each analysis
returns its evidence for FR-248.

## Use case

An embedded engineer gets each task's exact worst-case response time, or the response-time iterates that prove a miss, from an analysis that
terminates on its own and refuses at `max_demand_points` rather than iterating without bound.

## Inputs

- A checked `TaskSet` and `ScheduleClaim` (FR-246), and
  `ScheduleLimits { max_demand_points: u64 }`, default 1_048_576 (2^20),
  and FR-276's `Cancel` handle.

## Outputs

```rust
pub enum ClosedFormOutcome {
    Schedulable(ClosedFormEvidence),
    Miss(MissEvidence),
    SufficientTestFailed(ClosedFormEvidence),
    Stopped(IncompleteCause, ScheduleLimit),
}
// ClosedFormEvidence: FixedPoints(Vec<(task, R)>) | Demand { busy_period, qpa_sequence }
// MissEvidence: FixedPriority { task, job: u64, iterates: Vec<ExactRational> } | Edf(DemandWitness)
//             | Utilization(ExactRational)
```

## Behavior

- **Analyses.** EN-7 SHALL implement FSpec FR-419's fixed-priority
  response-time analysis with the busy-period extension, its EDF
  processor-demand test with Quick Processor-demand Analysis, and its
  AMC-rtb test, in exact rationals. A fixed-priority iteration SHALL stop
  at its fixpoint or as soon as the response time exceeds the deadline.
- **Miss evidence.** For a fixed-priority miss, EN-7 SHALL return the task,
  the job `q` of its level-`i` busy period that misses (0 when `D_i <= T_i`
  and the busy period ends with the first job), and that job's RT-4
  iterates up to the first whose response time `R + J_i − q · T_i` exceeds
  `D_i`, so the evidence covers jitter, blocking and `D_i > T_i`
  (ADR-026 RT-4, RT-7).
- **EDF evidence.** EN-7 SHALL return `Miss(Utilization(U))` when the
  utilization exceeds 1, a `t` with `dbf(t) > t` for a demand miss, and
  otherwise the busy period and QPA's check sequence.
- EN-7 SHALL return `Miss` on a low-mode miss, and `SufficientTestFailed`
  when a high-mode criterion fails.
- **Response claims.** For a `response N on S.τ <= d under fixed_priority;` claim, EN-7 SHALL compare
  the computed response time of `τ` with `d`.
- EN-7 SHALL count every recurrence step (a QPA demand point, a busy-period or fixed-priority window iteration) and stop with
  `Stopped(LimitReached, MaxDemandPoints)` when the count would exceed
  `max_demand_points`, and `Stopped(Cancelled, …)` when the `Cancel` handle
  is cancelled.
- EN-7 SHALL compute every value exactly, as a function of the task set,
  the claim and the limits.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-247-AC-1 | `Ctl` under fixed priority returns `Schedulable` with fixpoints `(1, 3, 12)`, the third iterating `5, 9, 12, 12`; under EDF, utilization exactly 1, `Schedulable` with its busy period and QPA sequence. `response R on Ctl.c <= 12 ms under fixed_priority;` holds and `<= 11 ms` misses. | Test (TC-702) |
| FR-247-AC-2 | `Ctl` with the third WCET 6 returns, under fixed priority, `Miss` for the third task, job 0, iterates `6, 10, 13`. A set of `a` (`C = 1`, `T = D = 4`, priority 1) and `b` (`C = 2`, `T = D = 6`, jitter 1, blocking 3, priority 2) returns `Miss` for `b`, job 0, iterates `5, 7` (response `8 > 6`), and `check_closed_form` accepts that evidence; under EDF, `Miss(Utilization(13/12))`. | Test (TC-702) |
| FR-247-AC-3 | AMC set `Mc`: `a` `LO`, `C = 1`, `T = D = 4`, priority 1; `b` `HI`, `C(LO) = 1`, `C(HI) = 3`, `T = D = 6`, priority 2. It returns `Schedulable` with low-mode response 2 for `b` and high-mode response 4. With `C(HI) = 6` it returns `SufficientTestFailed`; with `C(LO) = C(HI) = 5` it returns `Miss` in low mode. | Test (TC-702) |
| FR-247-AC-4 | An EDF set with utilization below 1 whose QPA check sequence under the default limit has more than 3 points, run with `max_demand_points` 3, returns `Stopped(LimitReached, MaxDemandPoints)` naming the value 3. | Test (TC-702) |
| FR-247-AC-5 | `Ctl` under fixed priority with `max_demand_points` 1 returns `Stopped(LimitReached, MaxDemandPoints)` naming the value 1, and so does `Ctl` under EDF, although both are decided under the default limit: each fixed-priority window iteration, each EDF busy-period iteration and each QPA demand point costs one unit of `max_demand_points`, checked before the step it pays for. | Test (TC-702) |
| FR-247-AC-6 | Fixed-priority analysis SHALL reproduce the published response times in Buttazzo (2005), Figure 5: `(2,4,8)` for `(C,T=D)` of `(2,4),(2,8),(2,12)` in rate-monotonic order; and Burns, Wellings and Zhang (2009), Table 3: responses `(1,2,4)` in priority order `tau1,tau3,tau2`. For Buttazzo Figure 8's overloaded set `(4,8),(6,12),(5,20)`, it SHALL return a miss for the second task, job 0, with iterates `6,10,14` exceeding deadline 12. | Test |
| FR-247-AC-7 | The busy-period recurrence SHALL reproduce the synchronous busy-period length 988 published for Burns, Wellings and Zhang (2009), Table 1 and Section 4. A unit control using `tau10` and the other nine tasks as interference SHALL measure that window with bound 1500, independently of the set's fixed-priority deadline failures. | Test |
| FR-247-AC-8 | EDF SHALL accept the full Burns, Wellings and Zhang (2009), Table 1 set as stated in Section 3.2, returning busy-period horizon 988. It SHALL reject Buttazzo (2005), Figure 8's overloaded set with `Miss(Utilization(5/4))`. The hybrid EDF/FP sequence in Burns Table 4 SHALL NOT be substituted for a published pure-EDF sequence. | Test |
| FR-247-AC-9 | AMC-rtb SHALL accept Baruah, Burns and Davis (2011), Example 2 as modified in Section IV with `C2(HI)=5`, with low-mode responses `(1,2,50)` and high-mode bounds `(6,85)` for `tau2,tau3`. It SHALL return `SufficientTestFailed` for Bate, Burns and Davis (2022), Appendix A: low-mode responses `(1,2,10)`, high-mode prefix bound 6 and failing `tau3` bound 19 exceeding deadline 18. Conservative rejection of that feasible set SHALL NOT become `Miss`. | Test |

## Dependencies

- ADR-026 §12 RT-4 to RT-6; ADR-014 B-5; FSpec FR-419 (the analyses).
- [FR-246](FR-246-check-task-sets-and-schedulability-claims.md).

## References

- M. Joseph and P. Pandya, 1986; N. Audsley et al., 1993; J. Lehoczky,
  1990; S. Baruah, L. Rosier and R. Howell, 1990; F. Zhang and A. Burns,
  2009; S. Baruah, A. Burns and R. Davis, 2011 (ADR-026 References).
- G. C. Buttazzo, [Rate Monotonic vs. EDF: Judgment Day](https://retis.santannapisa.it/~giorgio/paps/2005/rtsj05-rmedf.pdf), Real-Time Systems 29, 2005, Sections 4 and 5.1, Figures 5 and 8.
- A. Burns, A. J. Wellings and F. Zhang, [Combining EDF and FP Scheduling: Analysis and Implementation in Ada 2005](https://www.cs.york.ac.uk/rts/static/papers/R%3ABurns%3A2009.pdf), 2009, Tables 1 and 3, Sections 3.2 and 4.
- S. K. Baruah, A. Burns and R. I. Davis, [Response-Time Analysis for Mixed Criticality Systems](https://www-users.york.ac.uk/~rd17/papers/MC_RTSS2011.pdf), RTSS 2011, Example 2 and Section IV.B, Equation 7. The mode-change prefix bound 6 is also given in the following source; the steady-high-mode bound 5 is a different quantity.
- I. Bate, A. Burns and R. I. Davis, [Analysis-Runtime Co-design for Adaptive Mixed Criticality Scheduling](https://eprints.whiterose.ac.uk/186541/1/AMCR_RTAS.pdf), RTAS 2022, Appendix A.
