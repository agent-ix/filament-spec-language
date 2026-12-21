// SPDX-License-Identifier: AGPL-3.0-or-later
#![allow(dead_code, reason = "shared fixture support spans split test targets")]
//! Task sets and schedulability claims written as source, checked into a
//! package, and admitted by the closed-form checker from that package
//! (FR-248-AC-6). A hand-built `ScheduleSubject` is EN-7's input only: the
//! checker never takes one, so a test that checks or settles an outcome
//! writes the claim as source and lets the checker read it.

use filament_checked::model::task::{Arrival, Criticality, SchedulingPolicy, Wcet};
use filament_exact::Rational;
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_package::CheckedPackage;
use fsl_replay::{CheckedSchedule, ClosedFormScheduleClaim, ClosedFormTask, ScheduleSubject};
use fsl_replay_base::test_support::{FixtureContext, FixtureNumberExt};

use crate::shared_world::{self, ModelDocuments, OperationClauses, UnitSource};

/// The unit and dimension every rendered source declares.
pub(crate) const HEADER: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile t = \"filament.temporal.complete/v1\";\n\
    dimension Time;\nunit ms : Time = rational(1, 1);\n";

/// The checked package of `source`.
pub(crate) fn package_of(source: &str) -> CheckedPackage {
    let graph = shared_world::declarations(
        source,
        &UnitSource {
            authority: "agent-ix",
            identity: "test:schedule-source",
            path: "schedule.native",
        },
        "fixture",
        &ModelDocuments::without_models().packages,
        OperationClauses::Unparsed,
        Vec::new(),
    )
    .expect("the unit assembles")
    .check(
        CheckMode::Linked,
        CheckingLimits::default(),
        &fsl_eval::value::S6aRewardEvaluator,
    )
    .expect("the unit checks");
    CheckedPackage::link(graph)
}

/// The occurrence of the authored schedulability claim `name`.
pub(crate) fn claim_key(package: &CheckedPackage, name: &str) -> OccurrenceKey {
    let fixture = FixtureContext::new();
    package
        .checked()
        .task_sets()
        .claims()
        .iter()
        .find(|claim| claim.name() == name)
        .and_then(|claim| {
            match fsl_semantics::source::schedule_claim_occurrence(
                claim,
                fixture.bounds(),
                fixture.storage(),
            ) {
                Ok(occurrence) => occurrence,
                Err(stop) => std::panic::panic_any(stop),
            }
        })
        .expect("an authored schedulability claim")
}

fn quantity(value: &Rational) -> String {
    let denominator = value.denominator().fixture_to_string();
    let numerator = value.numerator().fixture_to_string();
    if denominator == "1" {
        format!("{numerator} ms")
    } else {
        format!("rational({numerator}, {denominator}) ms")
    }
}

/// `taskset set { ... }` with `tasks` as members.
pub(crate) fn taskset_source(set: &str, tasks: &[ClosedFormTask]) -> String {
    let mut text = format!("taskset {set} {{\n");
    for task in tasks {
        let (arrival, interval) = match &task.arrival {
            Arrival::Periodic { period } => ("periodic", period),
            Arrival::Sporadic { min_interarrival } => ("sporadic", min_interarrival),
        };
        let (wcet, high) = match &task.wcet {
            Wcet::Single(wcet) => (wcet, None),
            Wcet::Dual { lo, hi } => (lo, Some(hi)),
        };
        text.push_str(&format!(
            "task {} {arrival} {} deadline {} wcet {}",
            task.name.as_str(),
            quantity(interval),
            quantity(&task.deadline),
            quantity(wcet),
        ));
        if let Some(priority) = task.priority {
            text.push_str(&format!(" priority {priority}"));
        }
        text.push_str(&format!(
            " jitter {} blocking {}",
            quantity(&task.jitter),
            quantity(&task.blocking)
        ));
        text.push_str(match task.criticality {
            Criticality::Lo => " lo",
            Criticality::Hi => " hi",
        });
        if let Some(high) = high {
            text.push_str(&format!(" wcet_hi {}", quantity(high)));
        }
        text.push_str(";\n");
    }
    text.push_str("}\n");
    text
}

/// The claim line `name` over `set`.
pub(crate) fn claim_source(name: &str, set: &str, claim: &ClosedFormScheduleClaim) -> String {
    match claim {
        ClosedFormScheduleClaim::Schedulable(policy) => {
            let policy = match policy {
                SchedulingPolicy::FixedPriority => "fixed_priority",
                SchedulingPolicy::Edf => "edf",
                SchedulingPolicy::Amc => "amc",
            };
            format!("schedulable {name} on {set} under {policy};\n")
        }
        ClosedFormScheduleClaim::Response { task, bound } => format!(
            "response {name} on {set}.{} <= {} under fixed_priority;\n",
            task.as_str(),
            quantity(bound)
        ),
    }
}

/// The source of `subject` as the claim `Claim` over the task set it names.
pub(crate) fn source_of(subject: &ScheduleSubject) -> String {
    let set = subject
        .task_set()
        .name()
        .segments()
        .last()
        .expect("a task set name")
        .as_str()
        .to_owned();
    let mut source = HEADER.to_owned();
    source.push_str(&taskset_source(&set, subject.task_set().tasks()));
    source.push_str(&claim_source("Claim", &set, subject.claim()));
    source
}

/// The schedule the checker admits from the source `subject` is written as.
pub(crate) fn checked_schedule(subject: &ScheduleSubject) -> CheckedSchedule {
    let package = package_of(&source_of(subject));
    let claim = claim_key(&package, "Claim");
    let fixture = fsl_replay_base::test_support::FixtureContext::new();
    let exec = fsl_replay_spine::route::route_ctx(
        fixture.bounds(),
        filament_eval::StorageLimits::default(),
    );
    CheckedSchedule::from_checked(&package, &claim, &exec)
        .expect("the checked claim fits fixture bounds")
        .expect("the checker admits the claim")
}
