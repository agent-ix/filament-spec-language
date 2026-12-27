// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker coverage for captured proof bytes in solver qualification tests.

use super::*;

/// The raw query's proof check and all command rules it could not decide.
///
/// This starts at the Alethe boundary. Model certificates also go through
/// their ordinary entry point to check the independently rebuilt query.
pub fn captured_proof(
    carried: &RefutedQuery,
    exec: &mut EvalContext<'_>,
) -> (SmtProofCheck, Vec<(u64, String)>) {
    let query = read_query(&carried.query, exec)
        .expect("the qualification query is within the surrounding budgets")
        .expect("the qualification query parses");
    let budget = Budget {
        limits: CertificateCheckLimits::default(),
        bytes: Cell::new(0),
        edges: Cell::new(0),
        exec: LentRoute::new(exec),
    };
    let part = Part {
        part: QueryPart::Unrolling,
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
        Err(Halt::Rejected(rejection)) => panic!("the captured proof is invalid: {rejection:?}"),
    };
    (disposition, rules)
}
