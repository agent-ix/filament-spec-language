// SPDX-License-Identifier: AGPL-3.0-or-later
//! The FSL-owned evaluator corpus and its differential harness (FR-402,
//! QSL-2064): the 19 fixed cases and the 256 generated ones, FSL's std
//! admission, and the std reference and `no_std` interpreter as evaluators
//! over the same admitted input.

#![allow(dead_code)]

use std::collections::BTreeMap;
use std::path::PathBuf;

use filament_eval_corpus::{CaseMembers, CaseRecord};
use filament_exact::LimitKind;
use fsl_replay::ReplayRefusal;

pub(crate) mod admission;
pub(crate) mod fixed;
pub(crate) mod generator;
pub(crate) mod runner;

/// One case before its `package_id` is compiled.
#[derive(Clone, Debug)]
pub(crate) struct CaseSpec {
    pub(crate) case_id: String,
    pub(crate) text: String,
    pub(crate) function: String,
    pub(crate) arguments: Vec<serde_json::Value>,
    pub(crate) limits: BTreeMap<LimitKind, u64>,
}

impl CaseSpec {
    /// The case's record, with the `package_id` `compile_package` declares for
    /// its unit and `expected` `null`.
    pub(crate) fn record(&self) -> CaseRecord {
        self.try_record().unwrap_or_else(|error| match error {
            RecordFailure::Stopped(stop) => std::panic::panic_any(*stop),
            RecordFailure::Other(error) => panic!("{error}"),
        })
    }

    /// As [`Self::record`], or the case id, the compile refusal and the unit.
    pub(crate) fn try_record(&self) -> Result<CaseRecord, RecordFailure> {
        let identity = match self
            .case_id
            .strip_prefix("gen/")
            .and_then(|number| number.parse::<u64>().ok())
        {
            Some(number) => format!("generated/{number}"),
            None => format!("evaluator-corpus/{}", self.case_id),
        };
        let source = admission::source(
            "fsl",
            &identity,
            &format!("{}.native", self.case_id),
            &self.text,
        );
        let compiled = match admission::compile(&source, &[]) {
            Ok(compiled) => compiled,
            Err(admission::CompileFailure::Stopped(stop)) => {
                return Err(RecordFailure::Stopped(stop));
            }
            Err(
                admission::CompileFailure::Refused(code)
                | admission::CompileFailure::DependencyInput(code)
                | admission::CompileFailure::Artifact(code),
            ) => {
                return Err(RecordFailure::Other(format!(
                    "{}: the unit does not compile: {code}\n{}",
                    self.case_id, self.text
                )));
            }
        };
        Ok(CaseRecord::new(CaseMembers {
            case_id: self.case_id.clone(),
            source,
            dependencies: Vec::new(),
            package_id: compiled.package_id,
            function: self.function.clone(),
            arguments: self.arguments.clone(),
            object_environment: None,
            limits: self.limits.clone(),
            generated_bodies: Vec::new(),
            expected: None,
        }))
    }
}

/// A case record failure keeps a bounded compile stop typed across the test
/// helper boundary.
pub(crate) enum RecordFailure {
    Stopped(Box<ReplayRefusal>),
    Other(String),
}

/// A bundle's `cases.jsonl` bytes: each record's line, in the order given.
pub(crate) fn bundle_bytes(records: &[CaseRecord]) -> Vec<u8> {
    records
        .iter()
        .flat_map(|record| record.line().expect("a case record encodes"))
        .collect()
}

/// The 19 fixed cases' records, in `case_id` order.
pub(crate) fn fixed_records() -> Vec<CaseRecord> {
    fixed::cases()
        .iter()
        .map(|(spec, _)| spec.record())
        .collect()
}

/// The 256 generated cases' records, in `case_id` order.
pub(crate) fn generated_records() -> Vec<CaseRecord> {
    generator::cases().iter().map(CaseSpec::record).collect()
}

/// The checked-in bundle's directory.
pub(crate) fn checked_in_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/evaluator-corpus")
}
