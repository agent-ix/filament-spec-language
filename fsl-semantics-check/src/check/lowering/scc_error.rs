// SPDX-License-Identifier: AGPL-3.0-or-later
fn lowering_scc_error(error: super::scc::Error<SemanticCheckRefusal>) -> SemanticCheckRefusal {
    use super::scc::Error;
    match error {
        Error::StepCounter(refusal) => refusal,
        Error::InvalidSuccessor { .. } => {
            unreachable!("lowering adjacency contains only validated member indices")
        }
        Error::Allocation(_) => fault(
            &generated_location(),
            KeyFault::StageFault(crate::check::fault::internal(
                "S3",
                "scc-work-buffer-allocation-failed",
            )),
        ),
    }
}
