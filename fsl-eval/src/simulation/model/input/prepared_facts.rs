// SPDX-License-Identifier: AGPL-3.0-or-later
//! Borrow retained facts through their original preparation context.
use super::*;
use ix_trace_rs::implements;

/// The original timed source for a model read by an analysis subject.
pub enum PreparedTimedSource<'a> {
    /// The selected model has no admitted timed root.
    Untimed,
    /// The projected timed model and its time source agree on their owner.
    Available(&'a CheckedTimeSourceRef),
    /// The selected timed owner retained its original source-model refusal.
    Unavailable(
        &'a str,
        &'a fsl_package_read::source_model_read::SourceModelFault,
    ),
}

impl PackageModelInput<'_> {
    /// Select the admitted timed source by the subject's model identity.
    ///
    /// # Errors
    /// Preserves the original preparation stop or an unread timed root.
    #[implements("FR-940-AC-67", "FR-1051-AC-43")]
    pub fn prepared_timed_source(
        &self,
        identity: &str,
    ) -> Result<PreparedTimedSource<'_>, PendingPackageForm> {
        use filament_contract_model::{NativeJoinLocus, NativeJoinLocusSource};
        use fsl_package_base::wire_id::{compare_node_keys_native, WireGraphPreparationError};
        use fsl_package_read::input_preparation::{InputPreparation, InputPreparationFailure};

        let locus = NativeJoinLocus {
            source: NativeJoinLocusSource::Package,
            form: "selected-timed-model-input",
        };
        let prepare = |budget| {
            let mut preparation = InputPreparation::new(budget, &self.preparation_cancel, locus);
            preparation.work(1).map_err(InputPreparationFailure::from)?;
            let mut selected = PreparedTimedSource::Untimed;
            for root in self.unavailable_sources.timed_model_nodes() {
                let key = self
                    .timed_keys
                    .try_key_native(&root.model, &mut preparation)
                    .map_err(InputPreparationFailure::from)?;
                preparation
                    .work(1 + key.package().len() as u128 + identity.len() as u128)
                    .map_err(InputPreparationFailure::from)?;
                if key.package() != identity {
                    continue;
                }
                let unread =
                    |preparation: &mut InputPreparation<'_>| -> Result<_, InputPreparationFailure> {
                        let node = &root.metadata.node_id;
                        fsl_package_base::internal::native_row::node(preparation, locus, node)
                            .map_err(InputPreparationFailure::from)?;
                        Ok(PendingPackageForm::Form {
                            form: UnreadModelForm::TimedModel,
                            node: node.clone(),
                        })
                    };
                if !matches!(selected, PreparedTimedSource::Untimed) {
                    return Err(unread(&mut preparation)?);
                }
                let mut model = None;
                for candidate in &self.timed_models {
                    if compare_node_keys_native(candidate.model_node(), &key, &mut preparation)
                        .map_err(InputPreparationFailure::from)?
                        .is_eq()
                    {
                        model = Some(candidate);
                        break;
                    }
                }
                if let Some(model) = model {
                    for source in &self.time_sources {
                        preparation
                            .work(1 + source.model().len() as u128 + model.model().len() as u128)
                            .map_err(InputPreparationFailure::from)?;
                        if compare_node_keys_native(source.model_node(), &key, &mut preparation)
                            .map_err(InputPreparationFailure::from)?
                            .is_eq()
                            && model.is_timed_by(source)
                        {
                            selected = PreparedTimedSource::Available(source);
                            break;
                        }
                    }
                } else {
                    let occurrence = OccurrenceKey::generated(key);
                    if let Some((model, fault)) = self
                        .unavailable_sources
                        .occurrence_refusal(&occurrence, &mut preparation)?
                    {
                        selected = PreparedTimedSource::Unavailable(model, fault);
                    }
                }
                if matches!(selected, PreparedTimedSource::Untimed) {
                    return Err(unread(&mut preparation)?);
                }
            }
            Ok(selected)
        };
        let denied = || InputPreparationFailure::Codec(WireGraphPreparationError::Denied);
        match &self.reference_budget {
            Some((original, _)) => {
                let mut budget = original.lock().map_err(|_| denied())?;
                prepare(Some(&mut *budget))
            }
            None if self.native_preparation_required => Err(denied().into()),
            None => prepare(None),
        }
    }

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
