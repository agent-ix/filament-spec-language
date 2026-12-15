// SPDX-License-Identifier: AGPL-3.0-or-later
//! Borrow retained facts through their original preparation context.
use super::*;
use ix_trace_rs::implements;

impl PackageModelInput<'_> {
    /// Borrow the original prepared claim and its same-index checker facts.
    ///
    /// # Errors
    /// Preserves the original preparation allowance and cancellation stop.
    #[implements("FR-940-AC-39", "FR-940-AC-67")]
    pub fn prepared_probability_claim(
        &self,
        occurrence: &OccurrenceKey,
    ) -> Result<
        Option<fsl_semantics::source::ClaimRef<'_>>,
        fsl_package_read::input_preparation::InputPreparationFailure,
    > {
        use fsl_package_read::input_preparation::{InputPreparation, InputPreparationFailure};
        let run = |budget| {
            let mut preparation = InputPreparation::new(
                budget,
                &self.preparation_cancel,
                filament_contract_model::NativeJoinLocus {
                    source: filament_contract_model::NativeJoinLocusSource::Package,
                    form: "probability-claim-input",
                },
            );
            for (index, claim) in self.source_probabilistic.claims().iter().enumerate() {
                preparation.work(1)?;
                let Some(candidate) = claim.occurrence() else {
                    continue;
                };
                preparation.work(
                    1 + candidate.origin().role().as_str().len() as u128
                        + occurrence.origin().role().as_str().len() as u128,
                )?;
                if candidate.origin() != occurrence.origin() {
                    continue;
                }
                if fsl_package_base::wire_id::compare_node_keys_native(
                    candidate.node(),
                    occurrence.node(),
                    &mut preparation,
                )?
                .is_eq()
                {
                    preparation.work(1)?;
                    let Some(facts) = self.probability_facts.claim(index) else {
                        return Ok(None);
                    };
                    preparation.work(1)?;
                    preparation.storage(
                        2,
                        std::mem::size_of::<fsl_semantics::source::ClaimRef<'_>>() as u128,
                    )?;
                    return Ok(Some(fsl_semantics::source::ClaimRef::new(claim, facts)));
                }
            }
            Ok(None)
        };
        match &self.reference_budget {
            Some((original, _)) => {
                let mut budget = original.lock().map_err(|_| {
                    InputPreparationFailure::Codec(
                        fsl_package_base::wire_id::WireGraphPreparationError::Denied,
                    )
                })?;
                run(Some(&mut *budget))
            }
            None if self.native_preparation_required => Err(InputPreparationFailure::Codec(
                fsl_package_base::wire_id::WireGraphPreparationError::Denied,
            )),
            None => run(None),
        }
    }

    /// Resolve an occurrence to its original unavailable source-model fact.
    ///
    /// # Errors
    /// Preserves the original cumulative preparation allowance and cancellation stop.
    #[implements("FR-940-AC-76", "FR-940-AC-77", "FR-940-AC-67")]
    pub fn source_model_refusal_for_occurrence(
        &self,
        occurrence: &OccurrenceKey,
    ) -> Result<
        Option<(&str, &fsl_package_read::source_model_read::SourceModelFault)>,
        PendingPackageForm,
    > {
        use fsl_package_read::input_preparation::{InputPreparation, InputPreparationFailure};
        let run = |budget| {
            let mut preparation = InputPreparation::new(
                budget,
                &self.preparation_cancel,
                filament_contract_model::NativeJoinLocus {
                    source: filament_contract_model::NativeJoinLocusSource::Package,
                    form: "source-model-availability",
                },
            );
            self.unavailable_sources
                .occurrence_refusal(occurrence, &mut preparation)
                .map_err(PendingPackageForm::from)
        };
        match &self.reference_budget {
            Some((original, _)) => {
                let mut budget = original.lock().map_err(|_| {
                    PendingPackageForm::Preparation(Box::new(InputPreparationFailure::Codec(
                        fsl_package_base::wire_id::WireGraphPreparationError::Denied,
                    )))
                })?;
                run(Some(&mut *budget))
            }
            None if self.native_preparation_required => Err(PendingPackageForm::Preparation(
                Box::new(InputPreparationFailure::Codec(
                    fsl_package_base::wire_id::WireGraphPreparationError::Denied,
                )),
            )),
            None => run(None),
        }
    }
}
