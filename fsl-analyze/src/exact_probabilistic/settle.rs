#[cfg(test)]
mod tests {
    use crate::analyze::settlement::settle_product_refusal;
    use crate::exact_probabilistic::{ProductRefusal, ProductStop};
    use filament_exact::ScalarLimits;
    use filament_semantic_value::catalog::CatalogCode;
    use fsl_eval::simulation::{model::ExpansionLimits, NotSimulated};
    use fsl_replay::statistical::SubjectLimits;
    use fsl_replay::{IncompleteCause, ModelCheckLimit, TerminalValue, UnavailabilityCause};
    use ix_trace_rs::trace;

    #[trace("TC-1166", "FR-203-AC-7")]
    #[test]
    fn product_stops_settle_exact_limits_and_expansion_limits() {
        let meter = ScalarLimits {
            integer_bits: 64,
            decimal_digits: 64,
            scale_expansion: 64,
            text_input_bytes: 64,
            text_scalars: 64,
            normalized_scalars: 64,
            unit_edges: 64,
            value_occurrences: 64,
            work_units: 4_096,
            result_units: 64,
            projection_bytes: 64,
        };
        let subject = SubjectLimits {
            expansion: ExpansionLimits { max_candidates: 2 },
            meter: &meter,
        };
        let product_limit = settle_product_refusal(
            ProductRefusal::Stopped(ProductStop::Limit {
                limit: ModelCheckLimit::ExactProbMaxStates,
                value: 1_000,
            }),
            subject,
        )
        .expect("a reached budget settles");
        assert!(matches!(
            product_limit.value(),
            TerminalValue::Incomplete(IncompleteCause::LimitReached {
                limit: ModelCheckLimit::ExactProbMaxStates,
                value: 1_000,
                required: None,
            })
        ));

        let expansion = settle_product_refusal(
            ProductRefusal::Expansion(fsl_eval::simulation::ExpansionStop {
                allocation_requested: None,
                cause: CatalogCode::new("resource_exhausted", "insufficient-next-charge"),
                limit: Some(fsl_eval::simulation::ExpansionLimit::MaxCandidates),
            }),
            subject,
        )
        .expect("a named expansion budget settles");
        assert!(matches!(
            expansion.value(),
            TerminalValue::Incomplete(IncompleteCause::LimitReached {
                limit: ModelCheckLimit::MaxCandidates,
                value: 2,
                required: None,
            })
        ));
    }

    #[trace("TC-638", "FR-203-AC-2")]
    #[test]
    fn product_extent_limit_settles_as_resource_exhausted() {
        let meter = ScalarLimits {
            integer_bits: 64,
            decimal_digits: 64,
            scale_expansion: 64,
            text_input_bytes: 64,
            text_scalars: 64,
            normalized_scalars: 64,
            unit_edges: 64,
            value_occurrences: 64,
            work_units: 4_096,
            result_units: 64,
            projection_bytes: 64,
        };
        let subject = SubjectLimits {
            expansion: ExpansionLimits { max_candidates: 2 },
            meter: &meter,
        };
        let record = settle_product_refusal(
            ProductRefusal::NotSimulated(NotSimulated::Extent(
                fsl_semantics::family::ClassifyFailure::Limit(
                    fsl_foundation::diagnostic::LimitExceeded::new(
                        fsl_foundation::setting::Setting::S3Nodes,
                        1,
                        2,
                    ),
                ),
            )),
            subject,
        )
        .expect("an extent limit settles as a terminal record");

        assert!(matches!(
            record.value(),
            TerminalValue::Incomplete(IncompleteCause::ResourceExhausted)
        ));
        assert_eq!(record.diagnostic(), None);
    }

    #[trace("TC-639", "FR-204-AC-2", "FR-204-AC-4")]
    #[test]
    fn digital_product_refusals_settle_as_typed_unsupported_causes() {
        let meter = ScalarLimits {
            integer_bits: 64,
            decimal_digits: 64,
            scale_expansion: 64,
            text_input_bytes: 64,
            text_scalars: 64,
            normalized_scalars: 64,
            unit_edges: 64,
            value_occurrences: 64,
            work_units: 4_096,
            result_units: 64,
            projection_bytes: 64,
        };
        let subject = SubjectLimits {
            expansion: ExpansionLimits { max_candidates: 2 },
            meter: &meter,
        };
        let cases = [
            (
                ProductRefusal::StrictClockConstraint {
                    span: fsl_foundation::Span { start: 0, end: 1 },
                },
                UnavailabilityCause::StrictClockConstraint {
                    span: fsl_foundation::Span { start: 0, end: 1 },
                },
            ),
            (
                ProductRefusal::DelayDistribution {
                    operation: "M::Call::send".to_owned(),
                },
                UnavailabilityCause::DelayDistribution {
                    operation: "M::Call::send".to_owned(),
                },
            ),
            (
                ProductRefusal::TimedFormShape {
                    span: fsl_foundation::Span { start: 0, end: 1 },
                    claim: None,
                    member: None,
                },
                UnavailabilityCause::TimedFormShape {
                    span: fsl_foundation::Span { start: 0, end: 1 },
                    claim: None,
                    member: None,
                },
            ),
        ];

        for (refusal, cause) in cases {
            let settled = settle_product_refusal(refusal, subject)
                .expect("a recognized digital refusal settles");
            let TerminalValue::Unsupported(actual) = settled.value() else {
                panic!("the original refusal must retain its typed unsupported cause");
            };
            assert_eq!(actual, &cause);
            assert_eq!(settled.diagnostic(), None);
        }
    }

    /// FR-203-AC-16: a reachable zero-delay cycle is an unsupported timed
    /// product with the ordered canonical identities of its product states.
    #[trace("FR-203-AC-16")]
    #[test]
    fn zero_delay_cycle_settles_with_its_product_state_identities() {
        let meter = ScalarLimits {
            integer_bits: 64,
            decimal_digits: 64,
            scale_expansion: 64,
            text_input_bytes: 64,
            text_scalars: 64,
            normalized_scalars: 64,
            unit_edges: 64,
            value_occurrences: 64,
            work_units: 4_096,
            result_units: 64,
            projection_bytes: 64,
        };
        let subject = SubjectLimits {
            expansion: ExpansionLimits { max_candidates: 2 },
            meter: &meter,
        };
        let first = super::super::ProbKey {
            binding: None,
            model: vec![0x02],
            monitor: None,
            accumulator: None,
            pending: None,
            certificate_state: None,
            activation_binding: None,
        };
        let second = super::super::ProbKey {
            binding: None,
            model: vec![0x01],
            monitor: None,
            accumulator: None,
            pending: None,
            certificate_state: None,
            activation_binding: None,
        };
        let identities = vec![
            first.digital_cycle_identity(),
            second.digital_cycle_identity(),
        ];
        assert!(
            identities[0] > identities[1],
            "the input order is non-sorted"
        );

        let record = settle_product_refusal(
            ProductRefusal::ZeroDelayCycle {
                states: vec![first, second],
            },
            subject,
        )
        .expect("a recognized zero-delay cycle settles");

        let TerminalValue::Unsupported(UnavailabilityCause::ZeroDelayCycle { states }) =
            record.value()
        else {
            panic!("the original zero-delay cycle identities must remain typed");
        };
        assert_eq!(states, &identities);
        assert_eq!(record.diagnostic(), None);
    }
}
