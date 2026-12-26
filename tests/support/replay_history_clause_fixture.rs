// SPDX-License-Identifier: AGPL-3.0-or-later
//! The Clause history fixture exercises the state before invocation.

use crate::clause_request_fixture::{
    config_version_invocation_bytes, config_version_invocation_selection,
};

include!("replay_history_fixture.rs");

/// `MemberPre` over an `attemptUpdate` invocation whose pre and post
/// snapshots, two documents, each hold `history` (`attemptUpdate`'s frame
/// leaves `history` unchanged).
pub(crate) fn run_invocation(history: &[i64]) -> ClauseRunReport {
    let (pre_label, pre_bytes) =
        document_ref_and_bytes("member-pre", |label| snapshot(label, "pre", history));
    let (post_label, post_bytes) =
        document_ref_and_bytes("member-post", |label| snapshot(label, "post", history));
    let (invocation_label, invocation_bytes) = document_ref_and_bytes("member-call", |label| {
        config_version_invocation_bytes(label, &pre_label, &post_label, "mid")
    });
    let mut request = request(config_version_invocation_selection(
        "MemberPre",
        invocation_label.clone(),
    ));
    request.snapshots.insert(pre_label.clone(), pre_bytes);
    request.snapshots.insert(post_label.clone(), post_bytes);
    request
        .invocations
        .insert(invocation_label.clone(), invocation_bytes);
    run_clause(request).expect("a well-formed request always reports")
}
