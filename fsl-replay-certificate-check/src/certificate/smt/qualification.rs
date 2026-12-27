// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker coverage for captured proof bytes in solver qualification tests.

use super::*;
use std::path::Path;

/// Read an exact query and the Alethe bytes extracted by the original runner.
/// The raw capture must contain the same byte slice after its UNSAT framing.
pub fn read_capture(directory: &Path, name: &str, query_suffix: &str) -> RefutedQuery {
    let read = |suffix| {
        let path = directory.join(format!("{name}.{suffix}"));
        std::fs::read(&path).unwrap_or_else(|error| panic!("reading {}: {error}", path.display()))
    };
    let query = read(query_suffix);
    let stdout = read("stdout");
    let proof = read("alethe");
    let output = stdout
        .strip_prefix(b"unsat\n(")
        .and_then(|list| list.strip_suffix(b")\n"))
        .expect("the bounded capture has UNSAT status and an outer proof list");
    assert_eq!(
        proof.as_slice(),
        output,
        "the runner retained the exact proof commands"
    );
    RefutedQuery { query, proof }
}

/// The raw query's proof check and all command rules it could not decide.
///
/// This starts at the Alethe boundary. Model certificates also go through
/// their ordinary entry point to check the independently rebuilt query.
pub fn captured_proof(
    part: QueryPart,
    original_query: &[u8],
    carried: &RefutedQuery,
    exec: &mut EvalContext<'_>,
) -> Result<(SmtProofCheck, Vec<(u64, String)>), CertificateRejection> {
    if carried.query.as_slice() != original_query {
        return Err(CertificateRejection {
            rule: CertificateRule::QueryMismatch,
            at: CertificateLocus::Query { part },
        });
    }
    let query = read_query(original_query, exec)
        .expect("the qualification query is within the surrounding budgets")
        .expect("the qualification query parses");
    let budget = Budget {
        limits: CertificateCheckLimits::default(),
        bytes: Cell::new(0),
        edges: Cell::new(0),
        exec: LentRoute::new(exec),
    };
    let part = Part {
        part,
        carried,
        query: Some(query),
    };
    let query = part.query.as_ref().expect("the qualification query parsed");
    let Reading::Read(proof) = budget
        .exec
        .read(|ctx| read_proof(&carried.proof, query, ctx))
    else {
        panic!("the captured proof must parse");
    };
    let rules = budget
        .exec
        .read(|ctx| super::super::alethe::qualification::unchecked_rules(&proof, query, ctx))
        .expect("the captured proof audit fits the qualification budgets");
    let disposition = match check_proofs(&[part], &budget) {
        Ok(check) | Err(Halt::Check(check)) => check,
        Err(Halt::Rejected(rejection)) => return Err(rejection),
    };
    Ok((disposition, rules))
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    const INDUCTION_BASE: &[u8] = include_bytes!("fixtures/ir-1707/induction-base.smt2");
    const INDUCTION_STEP: &[u8] = include_bytes!("fixtures/ir-1707/induction-step.smt2");
    const REFINEMENT_BASE: &[u8] = include_bytes!("fixtures/ir-1707/base.query.smt2");
    const REFINEMENT_STEPS: [&[u8]; 7] = [
        include_bytes!("fixtures/ir-1707/step-0.query.smt2"),
        include_bytes!("fixtures/ir-1707/step-1.query.smt2"),
        include_bytes!("fixtures/ir-1707/step-2.query.smt2"),
        include_bytes!("fixtures/ir-1707/step-3.query.smt2"),
        include_bytes!("fixtures/ir-1707/step-4.query.smt2"),
        include_bytes!("fixtures/ir-1707/step-5.query.smt2"),
        include_bytes!("fixtures/ir-1707/step-6.query.smt2"),
    ];

    fn assert_query_mismatch(
        part: QueryPart,
        original_query: &[u8],
        substituted: &RefutedQuery,
        exec: &mut EvalContext<'_>,
    ) {
        let error = captured_proof(part, original_query, substituted, exec)
            .expect_err("substitution must be rejected before checking its proof");
        assert_eq!(error.rule, CertificateRule::QueryMismatch);
        assert!(matches!(error.at, CertificateLocus::Query { part: actual } if actual == part));
    }

    #[trace("FR-314-AC-1", "FR-314-AC-22")]
    #[test]
    #[ignore = "requires the IR-33 cvc5 1.4.2 capture in FSL_CVC5_INDUCTION_CAPTURE"]
    fn cvc5_k_induction_base_and_step_both_refute_their_queries() {
        let directory =
            std::path::PathBuf::from(std::env::var_os("FSL_CVC5_INDUCTION_CAPTURE").unwrap());
        let base = read_capture(&directory, "induction-base", "smt2");
        let step = read_capture(&directory, "induction-step", "smt2");
        let root = crate::exec_fixture::Root::new();
        let mut exec = root.ctx();
        for (part, expected, capture) in [
            (QueryPart::Base, INDUCTION_BASE, &base),
            (QueryPart::Step { row: None }, INDUCTION_STEP, &step),
        ] {
            let (result, unchecked) = captured_proof(part, expected, capture, &mut exec)
                .expect("the proof is bound to the original framed induction part");
            assert!(
                matches!(result, SmtProofCheck::Verified),
                "{part:?}: {result:?}, {unchecked:?}"
            );
            assert!(unchecked.is_empty());
        }
        assert_query_mismatch(QueryPart::Base, INDUCTION_BASE, &step, &mut exec);
        assert_query_mismatch(
            QueryPart::Step { row: None },
            INDUCTION_STEP,
            &base,
            &mut exec,
        );
    }

    #[trace("FR-314-AC-4", "FR-314-AC-20", "FR-314-AC-22")]
    #[test]
    #[ignore = "requires the budgeted cvc5 1.4.2 capture in FSL_CVC5_REFINEMENT_CAPTURE"]
    fn cvc5_refinement_names_every_unchecked_command() {
        let directory =
            std::path::PathBuf::from(std::env::var_os("FSL_CVC5_REFINEMENT_CAPTURE").unwrap());
        let root = crate::exec_fixture::Root::new();
        let mut exec = root.ctx();
        let base = read_capture(&directory, "base", "query.smt2");
        let (result, unchecked) =
            captured_proof(QueryPart::Base, REFINEMENT_BASE, &base, &mut exec)
                .expect("the capture is bound to the original refinement base");
        assert!(
            matches!(result, SmtProofCheck::Verified),
            "Base: {result:?}, {unchecked:?}"
        );
        assert!(unchecked.is_empty());
        let gaps: Vec<_> = std::iter::once((13, "and_intro".to_owned()))
            .chain((15..=20).map(|index| (index, "hole (untranslated rewrite)".to_owned())))
            .collect();
        for (row, original) in REFINEMENT_STEPS.into_iter().enumerate() {
            let part = QueryPart::Step {
                row: Some(u64::try_from(row).unwrap()),
            };
            let capture = read_capture(&directory, &format!("step-{row}"), "query.smt2");
            let (result, unchecked) = captured_proof(part, original, &capture, &mut exec)
                .expect("the capture is bound to the original ordered refinement row");
            assert!(
                matches!(result, SmtProofCheck::Unverifiable { part: actual, step: 13 } if actual == part),
                "{part:?}: {result:?}, {unchecked:?}"
            );
            assert_eq!(unchecked, gaps, "{part:?}");
        }
        let row_0 = read_capture(&directory, "step-0", "query.smt2");
        let row_1 = read_capture(&directory, "step-1", "query.smt2");
        assert_query_mismatch(
            QueryPart::Step { row: Some(0) },
            REFINEMENT_STEPS[0],
            &row_1,
            &mut exec,
        );
        assert_query_mismatch(
            QueryPart::Step { row: Some(1) },
            REFINEMENT_STEPS[1],
            &row_0,
            &mut exec,
        );
    }
}
