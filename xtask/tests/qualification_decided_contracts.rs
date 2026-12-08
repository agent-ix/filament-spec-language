// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-4237 corpus subject dispatch for the STD-778 decided contracts.

use ix_trace_rs::trace;
use fsl_qualification::qualification::{subject_scope, SubjectScope};

#[test]
#[trace("FR-350-AC-43", "FR-350-AC-46")]
fn decided_tool_subjects_are_claimed_by_one_library_adapter() {
    for operation in ["attach-evidence", "lineage", "view"] {
        assert_eq!(
            subject_scope("tool", operation),
            SubjectScope::Handled,
            "tool/{operation} is dispatched"
        );
    }
}
