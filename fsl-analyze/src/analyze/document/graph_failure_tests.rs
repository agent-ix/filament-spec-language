// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use ix_trace_rs::trace;

#[trace("FR-621-AC-32")]
#[test]
fn a_cause_less_emission_failure_keeps_its_original_typed_representation() {
    let cause = super::super::GraphUnavailable::EmitRefused(Box::new(
        fsl_package::EmitRefusal::SourceMapInvariant,
    ));
    let error = unavailable_graph_record(RequestIndex::new(0), &cause)
        .expect_err("there is no published item catalog cause to invent");
    assert!(
        matches!(error, AnalyzeDocumentError::Identity(HeldIdentityError::NoGraph(original)) if original == cause)
    );
}
