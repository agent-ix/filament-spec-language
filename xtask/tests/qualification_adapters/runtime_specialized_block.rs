// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-567: specialized Runtime requests require their production Driver host.

use fsl_qualification::qualification::specialized_test_fixture::SpecializedFixture;
use ix_trace_rs::trace;

#[test]
#[trace("FR-567-AC-14")]
fn specialized_selection_without_host_refuses_before_a_report() {
    let fixture = SpecializedFixture::new();
    let result = fixture.execute(None);
    let error = match result {
        Err(error) => error,
        Ok(execution) => panic!(
            "no part may produce a report without the required host: {}",
            execution.outcome.stdout
        ),
    };
    assert_eq!(error.exit_code(), 2);
    assert!(matches!(
        error,
        fsl_qualification::error::Error::QualificationHostRefusal { .. }
    ));
}
