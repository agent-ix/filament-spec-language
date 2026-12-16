// SPDX-License-Identifier: AGPL-3.0-or-later
//! Producer-owned construction and inspection of a matched native protocol prefix.
//!
//! This deliberately has its own budget scope and successor walk. The replay
//! checker keeps a separate implementation in `model_check::replay::native_wire`.

use filament_exact::{EffectiveId, ObjectReference};
use fsl_eval::simulation::protocol::{
    MemoryModel, ProtocolState, ProtocolSystem, ProtocolTransition, Sc,
};
use fsl_eval::simulation::StateKey;
use fsl_replay_base::outcome::counterexample::ProtocolWireStep;
use fsl_replay_base::proof_result::native_prefix_refusal::{
    NativeProtocolPrefixMember, NativeProtocolPrefixRefusal,
};
use fsl_semantics::model::key::PopulationKey;
use ix_trace_rs::implements;
use serde_json::Value as Json;

struct ProducerPosition<M: MemoryModel> {
    state: ProtocolState<M>,
    _state_key: StateKey,
}

/// The member that could not select a concrete native successor.
#[derive(Clone, Copy)]
enum ProducerProtocolStepMismatch {
    Transition,
    SendRecord,
    RecoverySummary,
    PostState,
}

/// Match one raw step using the owner's wire writers, concrete key encoder
/// and comparison admission. The caller retains its own resource and refusal
/// policy; matching itself imports no state or transition from the document.
#[implements("FR-217-AC-11")]
#[allow(
    clippy::type_complexity,
    clippy::too_many_arguments,
    reason = "a native successor, its supplied-member mismatch, or the caller's typed refusal"
)]
#[implements("FR-217-AC-12")]
fn matching_producer_protocol_successor<M: MemoryModel, E, W>(
    step: &ProtocolWireStep,
    successors: impl IntoIterator<Item = (ProtocolTransition, ProtocolState<M>)>,
    mut before_next: impl FnMut() -> Result<(), E>,
    mut transition_wire: impl FnMut(&ProtocolTransition) -> Result<Option<W>, E>,
    mut send_record_wire: impl FnMut(&ProtocolTransition) -> Result<Option<W>, E>,
    mut state_key: impl FnMut(&ProtocolState<M>) -> Result<StateKey, E>,
    mut same_value: impl FnMut(&W, &Json) -> Result<bool, E>,
    mut same_key: impl FnMut(&StateKey, &StateKey) -> Result<bool, E>,
) -> Result<Result<(ProtocolTransition, ProtocolState<M>, StateKey), ProducerProtocolStepMismatch>, E>
{
    let mut named_transition = false;
    let mut named_record = false;
    let mut successors = successors.into_iter();
    loop {
        before_next()?;
        let Some((transition, next)) = successors.next() else {
            break;
        };
        let Some(written) = transition_wire(&transition)? else {
            continue;
        };
        if !same_value(&written, step.transition())? {
            continue;
        }
        named_transition = true;
        let record = send_record_wire(&transition)?;
        let same_record = match (record.as_ref(), step.send_record()) {
            (None, None) => true,
            (Some(written), Some(supplied)) => same_value(written, supplied)?,
            _ => false,
        };
        if !same_record {
            continue;
        }
        if transition.finished_recovery_summary() != step.recovery_summary() {
            return Ok(Err(ProducerProtocolStepMismatch::RecoverySummary));
        }
        named_record = true;
        let key = state_key(&next)?;
        if same_key(&key, step.post_state())? {
            return Ok(Ok((transition, next, key)));
        }
    }
    Ok(Err(if named_record {
        ProducerProtocolStepMismatch::PostState
    } else if named_transition {
        ProducerProtocolStepMismatch::SendRecord
    } else {
        ProducerProtocolStepMismatch::Transition
    }))
}

/// Read-only checkpoints from a fully matched native prefix. This view has
/// no constructor, decoder, mutable state, registry or caller-supplied facts.
pub struct ProducerNativeProtocolPrefixView<'p, M: MemoryModel> {
    system: &'p ProtocolSystem<'p, M>,
    positions: &'p [ProducerPosition<M>],
    transitions: &'p [ProtocolTransition],
    scope: &'p ProducerNativeProtocolPrefixScope<'p>,
}

/// Clone an immutable recording value under the producer's original controls.
#[implements("FR-895-AC-57", "FR-895-AC-58")]
pub fn clone_recording_read_json(
    original: &fsl_eval::simulation::model::ReferenceBudget,
    cancel: &filament_exact::Cancel,
    value: &Json,
    locus: filament_contract_model::NativeJoinLocus,
) -> Result<Json, NativeProtocolPrefixRefusal> {
    let scope = ProducerNativeProtocolPrefixScope {
        original,
        cancel,
        position: std::cell::Cell::new(0),
        form: std::cell::Cell::new(locus.form),
        source: locus.source,
        refused: std::cell::RefCell::new(None),
    };
    scope.key(
        fsl_replay_base::reference_codec::clone_recording_json_with_budget(
            value,
            &mut ProducerNativeProtocolPrefixModelBudget(&scope),
            cancel,
        ),
    )
}

/// Read a native node key from its original wire text using the producer's
/// reference budget and cancellation owner.
#[implements("FR-895-AC-56", "FR-895-AC-57")]
pub fn read_native_protocol_node_key<M: MemoryModel>(
    system: &ProtocolSystem<'_, M>,
    original: &fsl_eval::simulation::model::ReferenceBudget,
    cancel: &filament_exact::Cancel,
    text: &str,
    locus: filament_contract_model::NativeJoinLocus,
) -> Result<filament_exact::NodeKey, NativeProtocolPrefixRefusal> {
    let actual_cancel = verify_producer_native_protocol_owner(system, original, cancel)?;
    let scope = ProducerNativeProtocolPrefixScope {
        original,
        cancel: &actual_cancel,
        position: std::cell::Cell::new(0),
        form: std::cell::Cell::new(locus.form),
        source: locus.source,
        refused: std::cell::RefCell::new(None),
    };
    scope.work(1)?;
    if u64::try_from(text.len()).map_or(true, |bytes| bytes > original.1.input_bytes) {
        return scope.remember(Err(NativeProtocolPrefixRefusal::Key(
            fsl_eval::simulation::model::ModelKeyError::Encoding(
                fsl_foundation::diagnostic::EncodingRefusal::Limit(
                    fsl_foundation::diagnostic::LimitExceeded::new(
                        fsl_foundation::Setting::IdentityInputBytes,
                        original.1.input_bytes,
                        text.len() as u128,
                    ),
                ),
            ),
        )));
    }
    let result = fsl_foundation::node_wire::node_key_from_text_with_budget(
        text,
        &mut ProducerNativeProtocolPrefixModelBudget(&scope),
    );
    scope.poll()?;
    scope.remember(result.map_err(NativeProtocolPrefixRefusal::NodeWire))
}

/// Read and move an original native protocol step wrapper under the producer's
/// reference budget and cancellation owner.
#[implements("FR-217-AC-11", "FR-895-AC-56", "FR-895-AC-57")]
pub fn read_native_protocol_step_owned<M: MemoryModel>(
    system: &ProtocolSystem<'_, M>,
    original: &fsl_eval::simulation::model::ReferenceBudget,
    cancel: &filament_exact::Cancel,
    value: Json,
    pointer: String,
    locus: filament_contract_model::NativeJoinLocus,
) -> Result<ProtocolWireStep, NativeProtocolPrefixRefusal> {
    let actual_cancel = verify_producer_native_protocol_owner(system, original, cancel)?;
    let scope = ProducerNativeProtocolPrefixScope {
        original,
        cancel: &actual_cancel,
        position: std::cell::Cell::new(0),
        form: std::cell::Cell::new(locus.form),
        source: locus.source,
        refused: std::cell::RefCell::new(None),
    };
    scope.work(1)?;
    let step = fsl_replay_base::outcome::counterexample::read_protocol_step_owned_with_budget(
        value,
        pointer,
        fsl_replay_base::outcome::counterexample::ProtocolStepReadContext {
            identity: original.1,
            budget: &mut ProducerNativeProtocolPrefixModelBudget(&scope),
            cancel: &actual_cancel,
        },
        &mut |units| scope.work(units),
        &mut |parts, token| scope.joined_pointer(parts, token),
        &mut || scope.poll(),
    );
    scope.remember(step)
}

#[implements("FR-217-AC-11", "FR-895-AC-57")]
impl<'p, M: MemoryModel> ProducerNativeProtocolPrefixView<'p, M> {
    /// Compare a genuine native codec value with an admitted typed value under
    /// this original scope. Codec equality supplies no independent provenance.
    #[implements("FR-895-AC-56", "FR-895-AC-57")]
    pub fn supplied_value_matches<
        T: fsl_eval::simulation::protocol::ProtocolWireEncode + ?Sized,
    >(
        &self,
        actual: &T,
        supplied: &filament_exact::Value,
    ) -> Result<bool, NativeProtocolPrefixRefusal> {
        let actual = self.scope.native_wire_bytes(actual)?;
        let supplied = self.supplied_value_bytes(supplied)?;
        self.scope
            .work(actual.len().min(supplied.len()).saturating_add(1))?;
        Ok(actual == supplied)
    }

    /// Compare only an actual matched binder value. Genuine absence remains None.
    #[implements("FR-895-AC-56", "FR-895-AC-57")]
    pub fn bound_supplied_value_matches(
        &self,
        step: usize,
        supplied: &filament_exact::Value,
    ) -> Result<Option<bool>, NativeProtocolPrefixRefusal> {
        self.scope.work(1)?;
        let Some(transition) = self.transitions.get(step) else {
            return Ok(None);
        };
        let Some(actual) = self.scope.remember(self.scope.key(
            self.system.recording_bound_record_bytes_with_budget(
                transition,
                self.scope.original.1,
                &mut ProducerNativeProtocolPrefixModelBudget(self.scope),
                self.scope.cancel,
            ),
        ))?
        else {
            return Ok(None);
        };
        let supplied = self.supplied_value_bytes(supplied)?;
        self.scope
            .work(actual.len().min(supplied.len()).saturating_add(1))?;
        Ok(Some(actual == supplied))
    }

    #[implements("FR-895-AC-56", "FR-895-AC-57")]
    fn supplied_value_bytes(
        &self,
        supplied: &filament_exact::Value,
    ) -> Result<Vec<u8>, NativeProtocolPrefixRefusal> {
        self.scope.encoded(|writer| {
            self.scope
                .remember(self.scope.key(self.system.model().write_value_with_budget(
                    supplied,
                    self.scope.original.1,
                    &mut ProducerNativeProtocolPrefixModelBudget(self.scope),
                    self.scope.cancel,
                    writer,
                )))
                .map_err(|_| filament_canonical::Error::ReservationDenied { requested: 0 })
        })
    }

    /// Resolve a member through the producer's original admitted populations.
    #[implements("FR-895-AC-56", "FR-895-AC-57")]
    pub fn recording_reference(
        &self,
        population: &PopulationKey,
        key: &str,
        declared: &EffectiveId,
    ) -> Result<Option<ObjectReference>, NativeProtocolPrefixRefusal> {
        self.scope.poll()?;
        self.scope.remember(
            self.scope
                .key(self.system.model().recording_reference_with_budget(
                    population,
                    key,
                    declared,
                    self.scope.original.1,
                    &mut ProducerNativeProtocolPrefixModelBudget(self.scope),
                    self.scope.cancel,
                )),
        )
    }

    /// Compare the original matched binder record with its supplied wire form.
    #[cfg(feature = "test-support")]
    #[implements("FR-895-AC-56", "FR-895-AC-57")]
    pub fn bound_record_matches(
        &self,
        step: usize,
        supplied: &Json,
    ) -> Result<Option<bool>, NativeProtocolPrefixRefusal> {
        self.scope.work(1)?;
        let Some(transition) = self.transitions.get(step) else {
            return Ok(None);
        };
        let Some(native) = self
            .scope
            .key(self.system.recording_bound_record_bytes_with_budget(
                transition,
                self.scope.original.1,
                &mut ProducerNativeProtocolPrefixModelBudget(self.scope),
                self.scope.cancel,
            ))?
        else {
            return Ok(None);
        };
        let written = self
            .scope
            .key(fsl_replay_base::shared_wire::protocol_wire_from_native(
                &native,
                self.scope.original.1,
                &mut ProducerNativeProtocolPrefixModelBudget(self.scope),
                self.scope.cancel,
            ))?;
        self.scope.same_wire(&written, supplied).map(Some)
    }

    /// Compare the matched step's canonical FR-822 recommendation, in its
    /// written wire spelling, with a supplied record. `None` when the step
    /// recommends nothing.
    #[implements("FSpec-FR-737-AC-16")]
    pub fn recommendation_matches(
        &self,
        step: usize,
        supplied: &Json,
    ) -> Result<Option<bool>, NativeProtocolPrefixRefusal> {
        self.scope.work(1)?;
        let Some(transition) = self.transitions.get(step) else {
            return Ok(None);
        };
        let Some(document) = transition
            .recommendation_document()
            .map_err(|_| NativeProtocolPrefixRefusal::Fault("canonical recommendation writer"))?
        else {
            return Ok(None);
        };
        self.scope.work(document.len().saturating_add(1))?;
        let text = std::str::from_utf8(&document)
            .map_err(|_| NativeProtocolPrefixRefusal::Fault("canonical recommendation is UTF-8"))?;
        let written = fsl_replay_base::shared_wire::typed_value_wire(text)
            .map_err(|_| NativeProtocolPrefixRefusal::Fault("written recommendation identities"))?;
        let bytes = filament_canonical::to_vec(
            &written,
            filament_canonical::Limits::new(self.scope.original.1.input_bytes),
        )
        .map_err(|_| NativeProtocolPrefixRefusal::Fault("canonical written recommendation"))?;
        self.scope.same_wire(&bytes, supplied).map(Some)
    }

    /// Admit JSON ownership at the producer boundary before its authentic owner moves it.
    #[cfg(feature = "test-support")]
    #[implements("FR-895-AC-54", "FR-895-AC-55", "FR-895-AC-57", "FR-895-AC-58")]
    pub fn admit_json_ownership(&self, value: &Json) -> Result<(), NativeProtocolPrefixRefusal> {
        self.scope
            .key(fsl_eval::simulation::model::admit_json_payload_ownership(
                value,
                &mut ProducerNativeProtocolPrefixModelBudget(self.scope),
                self.scope.cancel,
            ))
    }

    /// Admit original work before inspecting the next native entry.
    #[implements("FR-895-AC-56", "FR-895-AC-57")]
    pub fn admit_work(&self, units: u128) -> Result<(), NativeProtocolPrefixRefusal> {
        self.scope
            .charge(filament_contract_model::NativeJoinChargeKind::Work, units)
    }
    /// Admit and reserve a retained vector's actual capacity before growth.
    #[implements("FR-895-AC-54", "FR-895-AC-57")]
    pub fn reserve_items<T>(
        &self,
        items: &mut Vec<T>,
        additional: usize,
    ) -> Result<(), NativeProtocolPrefixRefusal> {
        self.scope.work(1)?;
        self.scope.remember(self.scope.reserve(items, additional))
    }
    /// Admit logical ownership transfer, separate from already funded capacity.
    /// The caller supplies its authentic owner tariff, never a clone estimate.
    #[implements("FR-895-AC-54", "FR-895-AC-57")]
    pub fn admit_owned_storage(&self, units: u128) -> Result<(), NativeProtocolPrefixRefusal> {
        self.scope.charge(
            filament_contract_model::NativeJoinChargeKind::Storage,
            units,
        )
    }
    /// Project a borrowed checked node through its original shared codec and
    /// admitted JSON reader. Codec projection does not grant native authority.
    #[implements("FR-895-AC-56", "FR-895-AC-57")]
    pub fn node_key_json(
        &self,
        node: &filament_exact::NodeKey,
    ) -> Result<Json, NativeProtocolPrefixRefusal> {
        self.scope.work(1)?;
        let bytes = self.scope.native_wire_bytes(node)?;
        self.scope.key(
            fsl_replay_base::reference_codec::written_native_json_with_budget(
                &bytes,
                &mut ProducerNativeProtocolPrefixModelBudget(self.scope),
                self.scope.cancel,
            ),
        )
    }

    /// Compare a built-in codec value with the shared protocol wire spelling
    /// on this same original scope. This proves codec equality only: callers
    /// obtain occurrence authority separately from authenticated native views.
    #[implements("FR-895-AC-56", "FR-895-AC-57")]
    pub fn wire_value_matches<T: fsl_eval::simulation::protocol::ProtocolWireEncode + ?Sized>(
        &self,
        value: &T,
        supplied: &Json,
    ) -> Result<bool, NativeProtocolPrefixRefusal> {
        self.scope.work(1)?;
        let native = self.scope.native_wire_bytes(value)?;
        let written = self
            .scope
            .key(fsl_replay_base::shared_wire::protocol_wire_from_native(
                &native,
                self.scope.original.1,
                &mut ProducerNativeProtocolPrefixModelBudget(self.scope),
                self.scope.cancel,
            ))?;
        self.scope.same_wire(&written, supplied)
    }

    /// Compare the selected genuine business effect's thread path. None
    /// means no BEO at that step; false grants no occurrence association.
    #[implements("FR-895-AC-56", "FR-895-AC-57")]
    pub fn business_effect_path_matches(
        &self,
        step: usize,
        supplied: &Json,
    ) -> Result<Option<bool>, NativeProtocolPrefixRefusal> {
        self.scope.work(1)?;
        let Some(effect) = self
            .transitions
            .get(step)
            .and_then(ProtocolTransition::business_effect)
        else {
            return Ok(None);
        };
        self.wire_value_matches(effect.path(), supplied).map(Some)
    }

    /// Number of genuinely matched transitions.
    pub fn len(&self) -> usize {
        self.transitions.len()
    }
    /// Whether no transitions matched.
    #[cfg(feature = "test-support")]
    pub fn is_empty(&self) -> bool {
        self.transitions.is_empty()
    }
    /// Original native state at position `index`, zero being the initial root.
    pub fn checkpoint(&self, index: usize) -> Option<&'p ProtocolState<M>> {
        self.positions.get(index).map(|position| &position.state)
    }
    /// Full concrete native identity at this checkpoint.
    #[cfg(feature = "test-support")]
    pub fn state_key(&self, index: usize) -> Option<&'p StateKey> {
        self.positions
            .get(index)
            .map(|position| &position._state_key)
    }
    /// Original native transition at the supplied prefix index.
    pub fn transition(&self, index: usize) -> Option<&'p ProtocolTransition> {
        self.transitions.get(index)
    }
}

struct ProducerNativeProtocolPrefixScope<'a> {
    original: &'a fsl_eval::simulation::model::ReferenceBudget,
    cancel: &'a filament_exact::Cancel,
    position: std::cell::Cell<usize>,
    form: std::cell::Cell<&'static str>,
    source: filament_contract_model::NativeJoinLocusSource,
    refused: std::cell::RefCell<Option<NativeProtocolPrefixRefusal>>,
}
impl ProducerNativeProtocolPrefixScope<'_> {
    #[implements("FR-895-AC-57")]
    fn remember<T>(
        &self,
        result: Result<T, NativeProtocolPrefixRefusal>,
    ) -> Result<T, NativeProtocolPrefixRefusal> {
        // Candidate wire/number mismatches own admitted diagnostic strings.
        // Return them once; they are not a resource latch to clone here.
        if matches!(
            &result,
            Err(NativeProtocolPrefixRefusal::JsonRead(_)
                | NativeProtocolPrefixRefusal::NumberHintMismatch { .. })
        ) {
            return result;
        }
        if let Err(error) = &result {
            let mut first = self.refused.borrow_mut();
            if first.is_none() {
                *first = Some(error.clone());
            }
        }
        result
    }
    fn stopped(
        budget: &filament_contract_model::NativeJoinBudget,
    ) -> Option<NativeProtocolPrefixRefusal> {
        if let Some(denied) = budget.first_unpaid() {
            Some(NativeProtocolPrefixRefusal::Budget {
                denied,
                consumed: budget.consumed(),
                limits: filament_contract_model::NativeJoinCharge {
                    work: budget.work_limit(),
                    storage: budget.storage_limit(),
                },
                locus: budget.first_unpaid_locus(),
            })
        } else {
            budget.first_unpaid_read_storage().map(|attempted| {
                NativeProtocolPrefixRefusal::ReadStorage {
                    attempted,
                    consumed: budget.read_storage_consumed(),
                    limit: budget.read_storage_limit(),
                    locus: budget.first_unpaid_locus(),
                }
            })
        }
    }
    fn original_stop(&self) -> Result<(), NativeProtocolPrefixRefusal> {
        let result = {
            let budget = self
                .original
                .0
                .lock()
                .map_err(|_| NativeProtocolPrefixRefusal::Poisoned)?;
            Self::stopped(&budget).map_or(Ok(()), Err)
        };
        self.remember(result)
    }
    fn poll(&self) -> Result<(), NativeProtocolPrefixRefusal> {
        if let Some(error) = self.refused.borrow().as_ref() {
            return Err(error.clone());
        }
        self.original_stop()?;
        // No original ledger guard survives this observer callback.
        self.cancel.poll();
        self.original_stop()?;
        self.remember(self.cancel.tripped().map_or(Ok(()), |cause| {
            Err(NativeProtocolPrefixRefusal::Cancelled(cause))
        }))
    }
    fn charge(
        &self,
        kind: filament_contract_model::NativeJoinChargeKind,
        amount: u128,
    ) -> Result<(), NativeProtocolPrefixRefusal> {
        self.charge_at(
            kind,
            amount,
            filament_contract_model::NativeJoinLocus {
                source: self.source,
                form: self.form.get(),
            },
        )
    }
    fn charge_at(
        &self,
        kind: filament_contract_model::NativeJoinChargeKind,
        amount: u128,
        locus: filament_contract_model::NativeJoinLocus,
    ) -> Result<(), NativeProtocolPrefixRefusal> {
        self.poll()?;
        let result = {
            let mut budget = self
                .original
                .0
                .lock()
                .map_err(|_| NativeProtocolPrefixRefusal::Poisoned)?;
            if let Some(error) = Self::stopped(&budget) {
                Err(error)
            } else {
                budget
                    .accounted_charge(kind, amount, locus)
                    .map_err(|denied| NativeProtocolPrefixRefusal::Budget {
                        denied,
                        consumed: budget.consumed(),
                        limits: filament_contract_model::NativeJoinCharge {
                            work: budget.work_limit(),
                            storage: budget.storage_limit(),
                        },
                        locus: budget.first_unpaid_locus(),
                    })
            }
        };
        self.remember(result)?;
        self.poll()
    }
    fn work(&self, units: usize) -> Result<(), NativeProtocolPrefixRefusal> {
        self.charge(
            filament_contract_model::NativeJoinChargeKind::Work,
            units as u128,
        )
    }
    fn admit(&self, bytes: usize) -> Result<(), NativeProtocolPrefixRefusal> {
        self.charge(
            filament_contract_model::NativeJoinChargeKind::Storage,
            bytes as u128,
        )
    }
    fn reserve<T>(
        &self,
        list: &mut Vec<T>,
        extra: usize,
    ) -> Result<(), NativeProtocolPrefixRefusal> {
        let needed = list
            .len()
            .checked_add(extra)
            .ok_or(NativeProtocolPrefixRefusal::Key(
                fsl_eval::simulation::model::ModelKeyError::SizeOverflow,
            ))?;
        if needed > list.capacity() {
            let capacity = list
                .capacity()
                .checked_mul(2)
                .ok_or(NativeProtocolPrefixRefusal::Key(
                    fsl_eval::simulation::model::ModelKeyError::SizeOverflow,
                ))?
                .max(needed);
            let bytes =
                capacity
                    .checked_mul(size_of::<T>())
                    .ok_or(NativeProtocolPrefixRefusal::Key(
                        fsl_eval::simulation::model::ModelKeyError::SizeOverflow,
                    ))?;
            self.admit(bytes)?;
            list.try_reserve_exact(capacity - list.len()).map_err(|_| {
                NativeProtocolPrefixRefusal::Key(
                    fsl_eval::simulation::model::ModelKeyError::Encoding(
                        fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested: bytes },
                    ),
                )
            })?;
        }
        Ok(())
    }
    fn push<T>(&self, list: &mut Vec<T>, value: T) -> Result<(), NativeProtocolPrefixRefusal> {
        self.work(1)?;
        self.reserve(list, 1)?;
        list.push(value);
        Ok(())
    }
    fn key<T>(
        &self,
        result: Result<T, fsl_eval::simulation::model::ModelKeyError>,
    ) -> Result<T, NativeProtocolPrefixRefusal> {
        self.original_stop()?;
        if let Some(error) = self.refused.borrow().as_ref() {
            return Err(error.clone());
        }
        result.map_err(|error| match error {
            fsl_eval::simulation::model::ModelKeyError::Cancelled(cause) => {
                NativeProtocolPrefixRefusal::Cancelled(cause)
            }
            other => NativeProtocolPrefixRefusal::Key(other),
        })
    }
    fn expansion<T>(
        &self,
        result: Result<T, fsl_eval::simulation::model::ModelKeyExpansionError>,
    ) -> Result<T, NativeProtocolPrefixRefusal> {
        self.original_stop()?;
        if let Some(error) = self.refused.borrow().as_ref() {
            return Err(error.clone());
        }
        result.map_err(|error| match error {
            fsl_eval::simulation::model::ModelKeyExpansionError::Key(
                fsl_eval::simulation::model::ModelKeyError::Cancelled(cause),
            ) => NativeProtocolPrefixRefusal::Cancelled(cause),
            other => NativeProtocolPrefixRefusal::Expansion(other),
        })
    }
    fn native_wire_bytes<T: fsl_eval::simulation::protocol::ProtocolWireEncode + ?Sized>(
        &self,
        value: &T,
    ) -> Result<Vec<u8>, NativeProtocolPrefixRefusal> {
        self.encoded(|writer| {
            value.encode_protocol_wire_into(writer, &mut |reason| {
                let _ = self.remember::<()>(Err(NativeProtocolPrefixRefusal::Key(
                    fsl_eval::simulation::model::ModelKeyError::Unsupported(reason),
                )));
                filament_canonical::Error::ReservationDenied { requested: 0 }
            })
        })
    }
    #[implements("FR-895-AC-56", "FR-895-AC-57")]
    fn encoded(
        &self,
        encode: impl FnOnce(
            &mut filament_canonical::Writer<'_, ProducerNativeProtocolPrefixOutput<'_, '_>>,
        ) -> Result<(), filament_canonical::Error>,
    ) -> Result<Vec<u8>, NativeProtocolPrefixRefusal> {
        self.poll()?;
        let mut output = ProducerNativeProtocolPrefixOutput {
            scope: self,
            bytes: Vec::new(),
        };
        let mut reservation = ProducerNativeProtocolPrefixReservation(self);
        let mut writer = filament_canonical::Writer::with_reservation(
            &mut output,
            filament_canonical::Limits::new(self.original.1.input_bytes),
            &mut reservation,
        );
        let result = encode(&mut writer).and_then(|()| writer.finish());
        if let Some(first) = self.refused.borrow().as_ref() {
            return Err(first.clone());
        }
        match result {
            Ok(_) => {
                self.poll()?;
                Ok(output.bytes)
            }
            Err(error) => self.remember(Err(match error {
                filament_canonical::Error::Allocation { .. }
                | filament_canonical::Error::Limit(_) => NativeProtocolPrefixRefusal::Key(
                    fsl_eval::simulation::model::ModelKeyError::Encoding(
                        fsl_foundation::diagnostic::EncodingRefusal::of(&error, self.original.1),
                    ),
                ),
                filament_canonical::Error::ReservationDenied { .. } => {
                    NativeProtocolPrefixRefusal::Key(
                        fsl_eval::simulation::model::ModelKeyError::Denied,
                    )
                }
                _ => NativeProtocolPrefixRefusal::Fault(
                    "the original built-in protocol codec encodes",
                ),
            })),
        }
    }

    #[implements("FR-895-AC-57")]
    fn joined_pointer(
        &self,
        parts: &[&str],
        token: Option<&str>,
    ) -> Result<String, NativeProtocolPrefixRefusal> {
        let pointer = fsl_replay_base::shared_wire::join_pointer_with(
            parts,
            token,
            &mut |units| self.work(units),
            &mut |bytes| {
                self.admit(bytes)?;
                let mut text = String::new();
                text.try_reserve_exact(bytes).map_err(|_| {
                    NativeProtocolPrefixRefusal::Key(
                        fsl_eval::simulation::model::ModelKeyError::Encoding(
                            fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested: bytes },
                        ),
                    )
                })?;
                Ok(text)
            },
            &mut || {
                NativeProtocolPrefixRefusal::Key(
                    fsl_eval::simulation::model::ModelKeyError::SizeOverflow,
                )
            },
        )?;
        self.poll()?;
        Ok(pointer)
    }

    fn same_key(
        &self,
        written: &StateKey,
        supplied: &StateKey,
    ) -> Result<bool, NativeProtocolPrefixRefusal> {
        self.work(1)?;
        let written = written.as_bytes();
        let supplied = supplied.as_bytes();
        self.work(written.len().min(supplied.len()).saturating_add(1))?;
        Ok(written == supplied)
    }

    // Compare the genuine wire spelling with the supplied raw JSON through
    // the shared canonical reader. No supplied State or transition is imported.
    fn same_wire(
        &self,
        written: &[u8],
        supplied: &Json,
    ) -> Result<bool, NativeProtocolPrefixRefusal> {
        let maximum = u64::try_from(written.len()).map_err(|_| {
            NativeProtocolPrefixRefusal::Key(
                fsl_eval::simulation::model::ModelKeyError::SizeOverflow,
            )
        })?;
        let read = filament_canonical::read_with_reservation(
            written,
            maximum,
            &mut ProducerNativeProtocolPrefixReservation(self),
        );
        let document = match read {
            Ok(document) => document,
            Err(error) => {
                if let Some(first) = self.refused.borrow().as_ref() {
                    return Err(first.clone());
                }
                return Err(match error {
                    filament_canonical::ReadError::Allocation { requested } => {
                        NativeProtocolPrefixRefusal::Key(
                            fsl_eval::simulation::model::ModelKeyError::Encoding(
                                fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested },
                            ),
                        )
                    }
                    _ => NativeProtocolPrefixRefusal::Fault(
                        "original protocol writer produces canonical JSON",
                    ),
                });
            }
        };
        let mut pending = Vec::new();
        self.push(&mut pending, (document.root(), supplied))?;
        loop {
            self.work(1)?;
            let Some((native, supplied)) = pending.pop() else {
                break;
            };
            match (native.node(), supplied) {
                (filament_canonical::Node::Null, Json::Null) => {}
                (filament_canonical::Node::Bool(native), Json::Bool(supplied))
                    if native == *supplied => {}
                (filament_canonical::Node::String(native), Json::String(supplied)) => {
                    self.work(native.len().min(supplied.len()).saturating_add(1))?;
                    if native != supplied {
                        return Ok(false);
                    }
                }
                (filament_canonical::Node::Number(native), Json::Number(supplied)) => {
                    // serde_json's declared arbitrary_precision feature
                    // retains the original number text. Compare that exact
                    // spelling, as the legacy Value equality does; never
                    // normalize a caller's float/exponent into an integer.
                    self.work(1)?;
                    let supplied = supplied.as_str();
                    self.work(native.text().len().min(supplied.len()).saturating_add(1))?;
                    if native.text() != supplied {
                        return Ok(false);
                    }
                }
                (filament_canonical::Node::Array(native), Json::Array(supplied)) => {
                    if native.len() != supplied.len() {
                        return Ok(false);
                    }
                    for (native, supplied) in native.zip(supplied) {
                        self.push(&mut pending, (native, supplied))?;
                    }
                }
                (filament_canonical::Node::Object(native), Json::Object(supplied)) => {
                    if native.len() != supplied.len() {
                        return Ok(false);
                    }
                    let height = (usize::BITS - supplied.len().leading_zeros()) as usize;
                    for (name, value) in native {
                        self.work(
                            name.len()
                                .saturating_add(1)
                                .saturating_mul(height.saturating_mul(2).saturating_add(1)),
                        )?;
                        let Some(supplied) = supplied.get(name) else {
                            return Ok(false);
                        };
                        self.push(&mut pending, (value, supplied))?;
                    }
                }
                _ => return Ok(false),
            }
        }
        self.poll()?;
        Ok(true)
    }
}

// Built-in codecs write through the same original prefix admission. The
// shared wire owner subsequently applies its original identity respelling.
struct ProducerNativeProtocolPrefixOutput<'s, 'a> {
    scope: &'s ProducerNativeProtocolPrefixScope<'a>,
    bytes: Vec<u8>,
}
impl filament_canonical::Sink for ProducerNativeProtocolPrefixOutput<'_, '_> {
    fn write_bytes(&mut self, bytes: &[u8]) -> Result<(), filament_canonical::Error> {
        let result = self
            .scope
            .work(bytes.len())
            .and_then(|()| self.scope.reserve(&mut self.bytes, bytes.len()));
        if let Err(error) = result {
            let _ = self.scope.remember::<()>(Err(error));
            return Err(filament_canonical::Error::ReservationDenied { requested: 0 });
        }
        self.bytes.extend_from_slice(bytes);
        Ok(())
    }
}

struct ProducerNativeProtocolPrefixModelBudget<'s, 'a>(&'s ProducerNativeProtocolPrefixScope<'a>);
impl filament_exact::Reservation for ProducerNativeProtocolPrefixModelBudget<'_, '_> {
    fn reserve(&mut self, bytes: usize) -> Result<(), filament_exact::ReservationDenied> {
        self.0
            .admit(bytes)
            .map_err(|_| filament_exact::ReservationDenied)
    }
}
impl filament_exact::IntegerDecimalBudget for ProducerNativeProtocolPrefixModelBudget<'_, '_> {
    fn work(&mut self, units: u64) -> Result<(), filament_exact::ReservationDenied> {
        self.0
            .charge(
                filament_contract_model::NativeJoinChargeKind::Work,
                u128::from(units),
            )
            .map_err(|_| filament_exact::ReservationDenied)
    }
}
impl fsl_eval::simulation::model::ModelKeyBudget
    for ProducerNativeProtocolPrefixModelBudget<'_, '_>
{
    fn owned_storage(
        &mut self,
        units: u128,
    ) -> Result<(), fsl_eval::simulation::model::ModelKeyError> {
        self.0
            .charge(
                filament_contract_model::NativeJoinChargeKind::Storage,
                units,
            )
            .map_err(|_| fsl_eval::simulation::model::ModelKeyError::Denied)
    }

    fn integer(
        &mut self,
        _: &filament_exact::Integer,
    ) -> Result<(), filament_exact::ReservationDenied> {
        self.0
            .work(1)
            .map_err(|_| filament_exact::ReservationDenied)
    }
}
struct ProducerNativeProtocolPrefixReservation<'s, 'a>(&'s ProducerNativeProtocolPrefixScope<'a>);
impl filament_canonical::Reservation for ProducerNativeProtocolPrefixReservation<'_, '_> {
    fn reserve(&mut self, bytes: usize) -> Result<(), filament_canonical::ReservationDenied> {
        self.0
            .admit(bytes)
            .map_err(|_| filament_canonical::ReservationDenied)
    }
    fn request(
        &mut self,
        request: filament_canonical::ReservationRequest,
    ) -> Result<(), filament_canonical::ReservationDenied> {
        let result = match request {
            filament_canonical::ReservationRequest::Work { units, .. } => self.0.work(units),
            filament_canonical::ReservationRequest::Capacity { bytes }
            | filament_canonical::ReservationRequest::Initialized { bytes, .. } => {
                self.0.admit(bytes)
            }
            _ => self.0.remember(Err(NativeProtocolPrefixRefusal::Key(
                fsl_eval::simulation::model::ModelKeyError::Unsupported(
                    "canonical admission request",
                ),
            ))),
        };
        result.map_err(|_| filament_canonical::ReservationDenied)
    }
}

/// Establish a supplied raw prefix over its original borrowed native system.
///
/// The numeric selector is resolved lazily by the actual initial owner. Each
/// transition, optional send record and full concrete post-state is matched
/// against actual successors. No formula, counterexample, fairness shell,
/// imported state, fresh allowance or cancellation handle is constructed.
///
/// The view cannot outlive the callback; the original ledger's guards are
/// dropped before initial/expansion/writer/callback calls. Engine-internal
/// allocation/evaluation retains its existing model/scalar/candidate bounds.
///
/// # Errors
/// Returns the exact original ownership, representation, resource or typed
/// cancellation refusal before exposing any checkpoint view.
#[implements("FR-895-AC-54", "FR-895-AC-56", "FR-895-AC-57")]
#[implements("FR-217-AC-12")]
pub fn with_producer_native_protocol_prefix<M: MemoryModel + 'static, R>(
    system: &ProtocolSystem<'_, M>,
    original: &fsl_eval::simulation::model::ReferenceBudget,
    initial_state: usize,
    steps: &[ProtocolWireStep],
    cancel: &filament_exact::Cancel,
    visit: impl for<'p> FnOnce(ProducerNativeProtocolPrefixView<'p, M>) -> R,
) -> Result<R, NativeProtocolPrefixRefusal> {
    let actual_cancel = verify_producer_native_protocol_owner(system, original, cancel)?;
    let scope = ProducerNativeProtocolPrefixScope {
        original,
        cancel: &actual_cancel,
        position: std::cell::Cell::new(0),
        form: std::cell::Cell::new("protocol-native-prefix-initial"),
        source: filament_contract_model::NativeJoinLocusSource::Package,
        refused: std::cell::RefCell::new(None),
    };
    scope.work(1)?;
    // Only the actual selected Sc owner has the supported shallow component.
    // Refuse before invoking another owner's initial, codec or evaluator.
    if (system.memory() as &dyn std::any::Any)
        .downcast_ref::<Sc>()
        .is_none()
    {
        return Err(NativeProtocolPrefixRefusal::Key(
            fsl_eval::simulation::model::ModelKeyError::Unsupported(
                "native prefix memory ownership",
            ),
        ));
    }
    let mut positions = Vec::new();
    let mut transitions = Vec::new();
    scope.reserve(&mut positions, 1)?;
    let initial = scope
        .expansion(system.initial_at_for_prefix_with_budget(
            initial_state,
            &mut ProducerNativeProtocolPrefixModelBudget(&scope),
            &actual_cancel,
        ))?
        .ok_or(NativeProtocolPrefixRefusal::Initial {
            index: initial_state,
        })?;
    let key = scope.key(system.concrete_key_with_budget(
        &initial,
        original.1,
        &mut ProducerNativeProtocolPrefixModelBudget(&scope),
        &actual_cancel,
    ))?;
    admit_producer_native_prefix_transfer(system, &initial, None, &scope)?;
    scope.push(
        &mut positions,
        ProducerPosition {
            state: initial,
            _state_key: key,
        },
    )?;
    for (index, step) in steps.iter().enumerate() {
        scope.position.set(index);
        scope.form.set("protocol-native-prefix-expansion");
        scope.work(1)?;
        scope.reserve(&mut positions, 1)?;
        scope.reserve(&mut transitions, 1)?;
        let current = positions.last().ok_or(NativeProtocolPrefixRefusal::Fault(
            "native prefix retains its initial checkpoint",
        ))?;
        let (expansion, cut) =
            scope.expansion(system.concrete_successors_for_prefix_with_budget(
                &current.state,
                original.1,
                &mut ProducerNativeProtocolPrefixModelBudget(&scope),
                &actual_cancel,
            ))?;
        let matched = matching_producer_protocol_successor(
            step,
            expansion.successors,
            || scope.work(1),
            |transition| {
                scope.form.set("protocol-native-prefix-transition");
                scope
                    .key(
                        fsl_replay_base::shared_wire::protocol_transition_wire_with_budget(
                            transition,
                            original.1,
                            &mut ProducerNativeProtocolPrefixModelBudget(&scope),
                            &actual_cancel,
                        ),
                    )
                    .map(Some)
            },
            |transition| {
                scope.form.set("protocol-native-prefix-send");
                transition
                    .send_record()
                    .map(|record| {
                        scope.key(
                            fsl_replay_base::shared_wire::protocol_send_record_wire_with_budget(
                                record,
                                original.1,
                                &mut ProducerNativeProtocolPrefixModelBudget(&scope),
                                &actual_cancel,
                            ),
                        )
                    })
                    .transpose()
            },
            |state| {
                scope.form.set("protocol-native-prefix-key");
                scope.key(system.concrete_key_with_budget(
                    state,
                    original.1,
                    &mut ProducerNativeProtocolPrefixModelBudget(&scope),
                    &actual_cancel,
                ))
            },
            |native: &Vec<u8>, supplied| scope.same_wire(native, supplied),
            |native, supplied| scope.same_key(native, supplied),
        )?;
        let (transition, next, key) = match matched {
            Ok(matched) => matched,
            Err(_) if cut.memory || cut.messages || cut.instances => {
                return Err(NativeProtocolPrefixRefusal::Limited {
                    step: index,
                    memory: cut.memory,
                    messages: cut.messages,
                    instances: cut.instances,
                });
            }
            Err(member) => {
                return Err(NativeProtocolPrefixRefusal::Mismatch {
                    step: index,
                    member: match member {
                        ProducerProtocolStepMismatch::Transition => {
                            NativeProtocolPrefixMember::Transition
                        }
                        ProducerProtocolStepMismatch::SendRecord => {
                            NativeProtocolPrefixMember::SendRecord
                        }
                        ProducerProtocolStepMismatch::RecoverySummary => {
                            NativeProtocolPrefixMember::RecoverySummary
                        }
                        ProducerProtocolStepMismatch::PostState => {
                            NativeProtocolPrefixMember::PostState
                        }
                    },
                });
            }
        };
        scope.form.set("protocol-native-prefix-retention");
        admit_producer_native_prefix_transfer(system, &next, Some(&transition), &scope)?;
        scope.work(1)?;
        scope.reserve(&mut transitions, 1)?;
        transitions.push(transition);
        scope.push(
            &mut positions,
            ProducerPosition {
                state: next,
                _state_key: key,
            },
        )?;
    }
    scope.form.set("protocol-native-prefix-callback");
    scope.poll()?;
    let result = visit(ProducerNativeProtocolPrefixView {
        system,
        positions: &positions,
        transitions: &transitions,
        scope: &scope,
    });
    scope.poll()?;
    Ok(result)
}

#[implements("FR-895-AC-54", "FR-895-AC-55", "FR-895-AC-59")]
fn admit_producer_native_prefix_transfer<M: MemoryModel + 'static>(
    system: &ProtocolSystem<'_, M>,
    state: &ProtocolState<M>,
    transition: Option<&ProtocolTransition>,
    scope: &ProducerNativeProtocolPrefixScope<'_>,
) -> Result<(), NativeProtocolPrefixRefusal> {
    scope.key(system.admit_prefix_ownership(
        state,
        transition,
        &mut ProducerNativeProtocolPrefixModelBudget(scope),
        scope.cancel,
    ))
}

fn verify_producer_native_protocol_owner<M: MemoryModel>(
    system: &ProtocolSystem<'_, M>,
    original: &fsl_eval::simulation::model::ReferenceBudget,
    cancel: &filament_exact::Cancel,
) -> Result<filament_exact::Cancel, NativeProtocolPrefixRefusal> {
    let Some((actual, identity)) = system.model().input().reference_budget() else {
        return Err(NativeProtocolPrefixRefusal::MissingBudget);
    };
    if !std::sync::Arc::ptr_eq(actual, &original.0) {
        return Err(NativeProtocolPrefixRefusal::ForeignBudget);
    }
    if identity != original.1 || system.identity_limits() != original.1 {
        return Err(NativeProtocolPrefixRefusal::IdentityPolicy {
            expected: original.1,
            input: identity,
            system: system.identity_limits(),
        });
    }
    let actual_cancel = system
        .model()
        .plan_cancel_handle()
        .ok_or(NativeProtocolPrefixRefusal::MissingCancellation)?;
    if actual_cancel != *cancel {
        return Err(NativeProtocolPrefixRefusal::ForeignCancellation);
    }
    Ok(actual_cancel)
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;
    use std::sync::{Arc, Mutex};

    #[trace("FR-895-AC-56", "FR-895-AC-57")]
    #[test]
    fn producer_wire_match_uses_the_written_native_value() {
        let original = (
            Arc::new(Mutex::new(fsl_package::NativeJoinBudget::new(4096, 4096))),
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        );
        let cancel = filament_exact::Cancel::new();
        let scope = ProducerNativeProtocolPrefixScope {
            original: &original,
            cancel: &cancel,
            position: std::cell::Cell::new(0),
            form: std::cell::Cell::new("producer-wire-match-test"),
            source: filament_contract_model::NativeJoinLocusSource::Package,
            refused: std::cell::RefCell::new(None),
        };
        let written = br#"{"answer":42,"nested":[true,null]}"#;
        assert!(scope
            .same_wire(
                written,
                &serde_json::json!({"answer": 42, "nested": [true, null]}),
            )
            .expect("the producer writer's canonical value is admitted"));
        assert!(!scope
            .same_wire(
                written,
                &serde_json::json!({"answer": 43, "nested": [true, null]}),
            )
            .expect("a well-formed different value is an ordinary mismatch"));
    }
}
