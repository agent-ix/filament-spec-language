// SPDX-License-Identifier: AGPL-3.0-or-later
//! Hostless qualification refuses specialized samples before execution.
//!
//! Driver owns the full published-corpus process/byte determinism check because
//! the specialized samples require its real DriverAnalysis operation.

use ix_trace_rs::trace;

#[test]
#[trace("FR-567-AC-14")]
fn published_specialized_samples_require_driver_analysis() {
    for number in ["014", "017", "019"] {
        for refusal in [false, true] {
            let fixture =
                fsl_qualification::qualification::specialized_test_fixture::SpecializedFixture::packet(
                    number, refusal,
                );
            let error = match fixture.execute(None) {
                Err(error) => error,
                Ok(execution) => panic!(
                    "RUN{number} refusal={refusal} ran without DriverAnalysis: {}",
                    execution.outcome.stdout
                ),
            };
            assert!(
                matches!(
                    error,
                    fsl_qualification::error::Error::QualificationHostRefusal {
                        cause: fsl_qualification::error::QualificationCause::MissingAnalysisHost,
                        locus: fsl_qualification::error::QualificationLocus::AnalysisHost,
                    }
                ),
                "RUN{number} refusal={refusal}: {error:?}"
            );
            assert_eq!(error.exit_code(), 2);
        }
    }
}
