// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-402 "The harness": the std reference and the `no_std` interpreter as
//! `CaseEvaluator`s over the same admitted input. The current external
//! `filament-eval-corpus` still requires Meter-based compared records, so its
//! evaluator-facing tests are ignored pending the bounded record API.

use std::collections::BTreeMap;
use std::path::Path;

use filament_eval::interp::clause::Regime;
use filament_eval_corpus::{
    AdmissionRefusal, Bundle, CaseAdmission, CaseEvaluator, CaseKey, CaseRecord, ComparedRecord,
    LoadRefusal, NoRecord, Report,
};

use super::admission::{Admitted, StdAdmission};

/// Every admitted case of a run, by bundle and `case_id`.
pub(crate) struct AdmittedSet {
    cases: BTreeMap<(String, String), Admitted>,
}

impl AdmittedSet {
    /// Admit every case of every bundle before any is evaluated, refusing the
    /// whole run at the first case that cannot be admitted.
    pub(crate) fn admit(bundles: &[Bundle]) -> Result<Self, AdmissionRefusal> {
        let mut cases = BTreeMap::new();
        for bundle in bundles {
            let admitted = StdAdmission.admit_all(&bundle.name, &bundle.cases)?;
            for (case, admitted) in bundle.cases.iter().zip(admitted) {
                cases.insert((bundle.name.clone(), case.case_id().to_owned()), admitted);
            }
        }
        Ok(Self { cases })
    }

    /// The admitted case of `key`.
    pub(crate) fn get(&self, key: CaseKey<'_>) -> Result<&Admitted, NoRecord> {
        self.cases
            .get(&(key.bundle.to_owned(), key.case_id.to_owned()))
            .ok_or_else(|| NoRecord {
                reason: "case was never admitted".to_owned(),
            })
    }
}

/// Why a corpus run did not reach a report.
#[derive(Debug)]
pub(crate) enum RunFailure {
    /// A bundle refused to load.
    Load(LoadRefusal),
    /// A case refused to admit.
    Admission(AdmissionRefusal),
}

/// Load each `(name, directory)` bundle, admit every case, and run both sides
/// over them: the one entry every harness test goes through.
pub(crate) fn run_bundles(
    directories: &[(&str, &Path)],
    no_std: &dyn Fn(&AdmittedSet) -> Box<dyn CaseEvaluator + '_>,
) -> Result<Report, RunFailure> {
    let bundles = directories
        .iter()
        .map(|(name, directory)| Bundle::load(name, directory))
        .collect::<Result<Vec<_>, _>>()
        .map_err(RunFailure::Load)?;
    let admitted = AdmittedSet::admit(&bundles).map_err(RunFailure::Admission)?;
    let std_side = StdSide::new(&admitted);
    let no_std_side = no_std(&admitted);
    Ok(filament_eval_corpus::run_differential(
        &bundles,
        &std_side,
        no_std_side.as_ref(),
    ))
}

/// The std reference: `CheckedPackageEvaluation::call`.
pub(crate) struct StdSide<'a> {
    admitted: &'a AdmittedSet,
}

impl<'a> StdSide<'a> {
    /// The std reference over `admitted`.
    pub(crate) fn new(admitted: &'a AdmittedSet) -> Self {
        Self { admitted }
    }
}

impl CaseEvaluator for StdSide<'_> {
    fn evaluate(&self, _key: CaseKey<'_>, _case: &CaseRecord) -> Result<ComparedRecord, NoRecord> {
        Err(NoRecord {
            reason: "QSL-4939: filament-eval-corpus has no bounded ComparedRecord API".to_owned(),
        })
    }
}

/// The `no_std` interpreter's value entry over the same admitted case.
pub(crate) struct NoStdSide<'a> {
    pub(crate) admitted: &'a AdmittedSet,
}

impl CaseEvaluator for NoStdSide<'_> {
    fn evaluate(&self, _key: CaseKey<'_>, _case: &CaseRecord) -> Result<ComparedRecord, NoRecord> {
        Err(NoRecord {
            reason: "QSL-4939: filament-eval-corpus has no bounded ComparedRecord API".to_owned(),
        })
    }
}

/// The three entries FR-406-AC-2 compares over the case's expression
/// `f(p0..pn)`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Entry {
    /// The std reference entry.
    Reference,
    /// The `no_std` value entry: `begin_expression`.
    Value,
    /// The `no_std` clause entry, expression form, in one regime.
    Clause(Regime),
}

/// One run of `entry` over the admitted case's application expression.
pub(crate) fn run_entry(_admitted: &Admitted, _entry: Entry) -> Result<ComparedRecord, NoRecord> {
    Err(NoRecord {
        reason: "QSL-4939: filament-eval-corpus has no bounded ComparedRecord API".to_owned(),
    })
}

/// A case's `Value` of the first integer result, for the hand-derived tables.
pub(crate) fn completed_integer(record: &ComparedRecord) -> Option<String> {
    let result = record.as_value().get("result")?;
    if result.get("kind")?.as_str()? != "evaluation" {
        return None;
    }
    let outcome = result.get("outcome")?;
    if outcome.get("arm")?.as_str()? != "completed" {
        return None;
    }
    Some(outcome.get("value")?.get("integer")?.as_str()?.to_owned())
}
