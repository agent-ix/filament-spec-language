// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-356-AC-5 (TC-902): the refinement SMT certificate checker reads a
//! deeply nested proof term on a 512 KiB stack.
//!
//! Public entry: `check_refinement_smt_proof` over ADR-020 section 8's
//! `CasRefinesCounter` and the valid certificate of its queries, with one
//! `poly_simp` step prepended to the base proof whose term is a sum nested
//! `DEPTH` levels deep, equal to the integer it adds up to. The proof reader,
//! the sort check and the polynomial normalization walk that term.

use filament_eval::StorageLimits;
use fsl_replay::{check_refinement_smt_proof, CertificateCheckLimits, SmtProofCheck};
use fsl_replay_spine::route::{route_ctx, test_bounds};
use ix_trace_rs::trace;

use crate::refinement_fixture::{cas_refines_counter, World};
use crate::refinement_proofs::{certificate, smt_request, with_request};

/// The depth is 100,000 (FR-356-AC-5). On current code the test, run alone,
/// verifies in 1.1 s with a peak RSS of 202 MB. With
/// `alethe.rs` as it was before QSL-3859 step 2 (c71bcca594^), run alone on a
/// 512 KiB stack: 100 levels verify; 125, 150 and 200 overflow (SIGABRT), so
/// the old body fails at depths far below this one; at 100,000 levels the old
/// reader refuses the text `Malformed` (past 512 levels), a limit outcome
/// there, so this depth is not run against the old code.
const DEPTH: usize = 100_000;

#[trace("FR-356-AC-5", "TC-902")]
#[test]
fn stack_safe_smt_proof_deep() {
    let depth = DEPTH;
    let checked = std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(move || {
            let world = World::new(&cas_refines_counter());
            with_request(&world, |request| {
                let mut certificate = certificate(request, 7);
                let sum = (0..depth).fold("1".to_owned(), |inner, _| format!("(+ 1 {inner})"));
                let base = std::str::from_utf8(&certificate.base.proof)
                    .expect("proof is UTF-8")
                    .to_owned();
                certificate.base.proof = format!(
                    "(step deep (cl (= {sum} {})) :rule poly_simp)\n{base}",
                    depth + 1
                )
                .into_bytes();
                let bounds = test_bounds();
                let mut ctx = route_ctx(&bounds, StorageLimits::default());
                let result = check_refinement_smt_proof(
                    &smt_request(request),
                    &certificate,
                    &CertificateCheckLimits::default(),
                    &mut ctx,
                );
                format!("{result:?}")
            })
        })
        .expect("the thread starts")
        .join()
        .expect("no overflow or panic on a 512 KiB stack");
    assert_eq!(
        checked,
        format!("{:?}", Ok::<_, ()>(SmtProofCheck::Verified))
    );
}
