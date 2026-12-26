// SPDX-License-Identifier: AGPL-3.0-or-later
//! The Replay outcome fixture targets history before and after invocation.

use crate::clause_request_fixture::{
    config_version_invocation_bytes, config_version_invocation_selection,
};

include!("replay_history_fixture.rs");

/// `MemberPost` over an invocation with separately supplied pre and post
/// history fields.
pub(crate) fn run_post_invocation(pre_history: &[i64], post_history: &[i64]) -> ClauseRunReport {
    let (pre_label, pre_bytes) =
        document_ref_and_bytes("member-pre", |label| snapshot(label, "pre", pre_history));
    let (post_label, post_bytes) =
        document_ref_and_bytes("member-post", |label| snapshot(label, "post", post_history));
    let (invocation_label, invocation_bytes) = document_ref_and_bytes("member-call", |label| {
        config_version_invocation_bytes(label, &pre_label, &post_label, "mid")
    });
    let mut request = request(config_version_invocation_selection(
        "MemberPost",
        invocation_label.clone(),
    ));
    request.snapshots.insert(pre_label.clone(), pre_bytes);
    request.snapshots.insert(post_label.clone(), post_bytes);
    request
        .invocations
        .insert(invocation_label.clone(), invocation_bytes);
    run_clause(request).expect("a well-formed request always reports")
}
