// SPDX-License-Identifier: AGPL-3.0-or-later
#[cfg(test)]
mod refusal_tests {
    use super::{require_refusal, ModelBasedTestError, ModelBasedTestResult};

    /// FR-752-AC-8: if admission accepts a refusal partition, the run exits
    /// through the API error and produces no model-based result record.
    #[test]
    fn an_admitted_refusal_returns_no_test_result() {
        let result: Result<ModelBasedTestResult, ModelBasedTestError> =
            require_refusal(true, "by".to_owned()).map(|()| unreachable!("oracle disagreement"));
        assert!(matches!(
            result,
            Err(ModelBasedTestError::OracleDisagreement { parameter }) if parameter == "by"
        ));
    }
}
