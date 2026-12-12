// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native certificate key materialization on the original producer accounting view.

use super::*;

impl<N: ProbabilityOperations> Builder<'_, '_, '_, '_, N> {
    /// The source walk has no objective binding, monitor or tied lattice
    /// control. Only its private progress clock extends the ordinary region.
    #[implements("FR-196-AC-6", "FR-877-AC-12", "FR-877-AC-17", "FR-204-AC-45")]
    pub(super) fn admitted_source_key(&self, state: &DState) -> Step<ProbabilityProductKey> {
        if !self.source_mode
            || self.lattice_elapsed
            || !state.tied.is_empty()
            || !matches!(self.form, Form::Labels(_))
            || self.subdivisions == 1
        {
            return Err(fault("admitted-source-is-an-ordinary-dense-source").into());
        }
        let admission = self
            .caller_admission
            .as_ref()
            .ok_or_else(|| fault("source-caller-admission-exists"))?;
        let dimensions = self.caps.len().saturating_add(1);
        self.reserve_working_bytes(
            u64::try_from(dimensions)
                .unwrap_or(u64::MAX)
                .saturating_mul(
                    u64::try_from(
                        std::mem::size_of::<RegionClock>()
                            + std::mem::size_of::<ClaimClock>()
                            + 4 * std::mem::size_of::<u64>()
                            + std::mem::size_of::<(JsonValue, u64, u64)>(),
                    )
                    .unwrap_or(u64::MAX),
                ),
        )?;
        let clocks = state
            .clocks
            .iter()
            .zip(&self.caps)
            .map(|(value, cap)| (JsonValue::Null, *value, *cap))
            .collect();
        let deadline = state.deadline.map(|elapsed| (self.subdivisions, elapsed));
        let (clocks, claim_clocks) = self.region_places(clocks, deadline, None, &[])?;
        let model = self.model_key(&state.model)?;
        let key = RegionKey {
            binding: None,
            discrete: JsonValue::Null,
            unit: JsonValue::Null,
            scale: self.base_scale,
            clocks,
            claim_clocks,
            tail: match state.tail {
                Tail::Running => DigitalTail::Running,
                Tail::IdleReady => DigitalTail::IdleReady,
                Tail::IdleDelayed => DigitalTail::IdleDelayed,
                Tail::IdleEntry => DigitalTail::IdleEntry,
            },
            monitor: None,
            accumulator: None,
            pending: None,
            corner: None,
        };
        let mut admission = admission.borrow_mut();
        key.encode_from_canonical_with_budget(
            &model,
            &self.source_clock_identities,
            None,
            &self.timed.source().unit_node(),
            IdentityLimits::default(),
            &mut *admission,
            self.cancel,
        )
        .map_err(|error| admission_error(admission.refusal(error)))
    }

    #[implements("FR-196-AC-6", "FR-196-AC-10")]
    #[implements("FR-201-AC-81")]
    #[implements("FR-877-AC-9", "FR-877-AC-10")]
    #[implements("FR-204-AC-55", "FR-204-AC-56")]
    #[implements("FR-196-AC-32", "FR-920-AC-15")]
    pub(super) fn key_of(
        &self,
        state: &DState,
        binding: usize,
        monitor: Option<MonitorState>,
        pending: Option<Pending>,
    ) -> Step<ProbKey> {
        if self.symbolic_elapsed
            && (self.timed.live_clocks(&state.model)
                != u64::try_from(self.caps.len()).unwrap_or(u64::MAX)
                || self
                    .timed
                    .places()
                    .iter()
                    .any(|place| !self.timed.live(place, &state.model)))
        {
            return Err(ProductRefusal::TimedFormShape {
                span: self.claim.facts().span(),
                claim: self.claim.claim().occurrence().cloned(),
                member: fsl_semantics::check::timed_form_member_path(self.claim.claim()),
            }
            .into());
        }
        let certificate_state = self.certificate_key(state, binding, monitor, pending.as_ref())?;
        if self.caller_admission.is_some() {
            self.reserve_working_bytes(
                u64::try_from(certificate_state.as_bytes().len()).unwrap_or(u64::MAX),
            )?;
        }
        // A window fraction keeps its exact sums in the product key, read as
        // its terminal value `t/T` (FR-920).
        let accumulator = match (&self.form, &state.window) {
            (Form::Window(window), Some(WindowControl::Interval { phase, amount })) => {
                let activated =
                    !matches!(phase, IntervalPhase::Inactive | IntervalPhase::Unactivated);
                let amount = if *phase == IntervalPhase::Censored {
                    fsl_eval::probabilistic::Amount::Censored
                } else {
                    match amount {
                        super::super::window::Amount::Exact(value) => {
                            fsl_eval::probabilistic::Amount::Exact(value.clone())
                        }
                        super::super::window::Amount::AboveBound => {
                            fsl_eval::probabilistic::Amount::AboveBound
                        }
                    }
                };
                Some(match &window.measure {
                    WindowMeasure::Steps { .. } => {
                        super::super::Accumulator::Steps { activated, amount }
                    }
                    WindowMeasure::Accumulate { .. } => {
                        super::super::Accumulator::Reward { activated, amount }
                    }
                    WindowMeasure::Fraction { .. } => {
                        return Err(fault("window-interval-control-is-no-fraction").into());
                    }
                })
            }
            (
                Form::Window(_),
                Some(WindowControl::Fraction {
                    weighted, total, ..
                }),
            ) => Some(super::super::Accumulator::WeightedFraction {
                true_sum: weighted.clone(),
                total_sum: total.clone(),
            }),
            _ => None,
        };
        Ok(ProbKey {
            binding: self.bindings[binding].instance.clone(),
            activation_binding: self.bindings[binding].activation_binding.clone(),
            model: certificate_state.as_bytes().to_vec(),
            monitor,
            accumulator,
            pending,
            certificate_state: Some(certificate_state),
        })
    }

    #[implements("FR-196-AC-6", "FR-196-AC-10", "FR-922-AC-5")]
    #[implements("FR-920-AC-1", "FR-920-AC-2")]
    #[implements("FR-201-AC-81")]
    #[implements("FR-877-AC-9", "FR-877-AC-10")]
    #[implements("FR-204-AC-35")]
    #[implements("FR-196-AC-32", "FR-920-AC-15", "FR-204-AC-59")]
    #[implements("FR-196-AC-25", "FR-196-AC-28")]
    pub(super) fn certificate_key(
        &self,
        state: &DState,
        binding_index: usize,
        monitor: Option<MonitorState>,
        pending: Option<&Pending>,
    ) -> Step<ProbabilityProductKey> {
        if self.caller_admission.is_some() {
            return self.certificate_metadata(
                self.admitted_source_key(state)?,
                state,
                binding_index,
                pending,
            );
        }
        let (discrete, _) = self
            .system
            .state_key(
                &state.model,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            )
            .map_err(|_| fault("certificate-discrete-state-key-encodes"))?;
        let discrete: JsonValue = serde_json::from_slice(&discrete)
            .map_err(|_| fault("certificate-discrete-state-key-is-json"))?;
        let binding = self.bindings[binding_index]
            .reference
            .as_ref()
            .map(|reference| {
                let text = fsl_eval::simulation::model::reference_canonical_text(reference)
                    .map_err(|_| fault("certificate-binding-encodes"))?;
                serde_json::from_str(&text).map_err(|_| fault("certificate-binding-is-json"))
            })
            .transpose()?;
        let binding = if self.bindings[binding_index].each.is_none()
            && matches!(&self.form, Form::Window(window) if window.on_each)
        {
            None
        } else {
            binding
        };
        let unit = json!([
            "declared",
            fsl_foundation::node_wire::node_key_to_json(&self.timed.source().unit_node())
                .map_err(|_| fault("certificate-time-unit-encodes"))?
        ]);
        let clocks = self
            .timed
            .places()
            .iter()
            .zip(&state.clocks)
            .zip(&self.caps)
            .map(|((place, value), cap)| {
                let field = self
                    .timed
                    .model()
                    .clock(place.clock())
                    .ok_or_else(|| fault("certificate-clock-field-exists"))?;
                let owner = field.owner();
                let owner = owner.original();
                let declaring = fsl_semantics::model::key::model_node_key(
                    owner.package(),
                    "model",
                    "object_type",
                    owner.node(),
                )
                .map_err(|_| fault("certificate-clock-type-encodes"))?;
                let declaring = fsl_foundation::node_wire::node_key_to_json(&declaring)
                    .map_err(|_| fault("certificate-clock-type-encodes"))?;
                let receiver =
                    fsl_eval::simulation::model::reference_canonical_text(place.object())
                        .map_err(|_| fault("certificate-clock-receiver-encodes"))?;
                let receiver: JsonValue = serde_json::from_str(&receiver)
                    .map_err(|_| fault("certificate-clock-receiver-is-json"))?;
                let identity = json!([declaring, field.name(), receiver]);
                Ok((identity, *value, *cap))
            })
            .collect::<Result<Vec<_>, ProductRefusal>>()?;
        let measure = match (&self.form, self.deadline_bound()?) {
            (Form::Elapsed { .. }, Some(limit)) => Some((limit, state.deadline)),
            _ => None,
        };
        // FR-920: a time-window measure keys its window clock in the claim
        // clock slot, with its own monitor and accumulator members.
        let window_key = match (&self.form, &state.window) {
            (Form::Window(window), Some(control)) => {
                if self.subdivisions != 1 {
                    return Err(fault("a-window-key-is-digital").into());
                }
                let elapsed = window
                    .horizon
                    .elapsed()
                    .map(|horizon| {
                        self.bound_units(horizon)
                            .map(|limit| (limit, state.deadline.unwrap_or(0)))
                    })
                    .transpose()?;
                let remaining = window
                    .horizon
                    .positions()
                    .then(|| window.remaining(state.deadline.unwrap_or(0)));
                let (monitor, accumulator) = window_members(
                    control,
                    &window.measure,
                    self.window_reward.as_ref(),
                    remaining,
                )?;
                Some((monitor, accumulator, elapsed))
            }
            _ => None,
        };
        let deadline = match state
            .deadline
            .filter(|_| measure.is_none() && window_key.is_none())
        {
            Some(elapsed) => {
                let limit = self
                    .deadline_bound()?
                    .ok_or_else(|| fault("certificate-deadline-bound-exists"))?;
                Some((limit, elapsed))
            }
            None => None,
        };
        let monitor = monitor.map(|monitor| match monitor {
            MonitorState::Deadline { kind, phase } => json!([
                "deadline",
                match kind {
                    DeadlineKind::Eventually => "eventually",
                    DeadlineKind::Always => "always",
                    DeadlineKind::Until => "until",
                },
                match phase {
                    DeadlinePhase::Pending => "pending",
                    DeadlinePhase::Accept => "accept",
                    DeadlinePhase::Reject => "reject",
                }
            ]),
            MonitorState::Measure { phase, .. } => json!([
                "measure",
                null,
                match phase {
                    MeasurePhase::Inactive => "inactive",
                    MeasurePhase::Active => "active",
                    MeasurePhase::Complete => "complete",
                    MeasurePhase::Censored => "censored",
                    MeasurePhase::Unactivated => "unactivated",
                }
            ]),
            _ => JsonValue::Null,
        });
        // The residual's monitor member is built last, after every step that can
        // refuse, and handed to a consumer that drops it from a heap stack: a
        // deep member is not stack-safe to drop (QSL-3996).
        let with_residual = |monitor: Option<JsonValue>| match &state.residual {
            Some(residual) => Some(residual::monitor_key(residual)),
            None => monitor,
        };
        let tail = match state.tail {
            Tail::Running => DigitalTail::Running,
            Tail::IdleReady => DigitalTail::IdleReady,
            Tail::IdleDelayed => DigitalTail::IdleDelayed,
            Tail::IdleEntry => DigitalTail::IdleEntry,
        };
        let key = if self.subdivisions == 1 {
            let tied_pending = self.tied_pending(&state.tied)?;
            let input = DigitalProductKeyInput {
                binding,
                discrete,
                unit,
                scale: self.base_scale,
                clocks: clocks
                    .into_iter()
                    .map(|(identity, value, cap)| DigitalClockKey {
                        identity,
                        value,
                        cap,
                    })
                    .collect(),
                deadline: deadline
                    .filter(|_| window_key.is_none())
                    .map(|(limit, elapsed)| DigitalDeadlineKey { limit, elapsed }),
                tail,
                monitor: match &window_key {
                    Some((monitor, _, _)) => Some(monitor.clone().into()),
                    None => with_residual(monitor).map(Into::into),
                },
                accumulator: window_key.as_ref().and_then(|(_, accumulator, _)| {
                    (!accumulator.is_null()).then(|| accumulator.clone())
                }),
                pending: tied_pending,
                elapsed: measure,
                window: window_key.as_ref().and_then(|(_, _, clock)| *clock),
            };
            if let (
                true,
                Some(WindowControl::Fraction {
                    weighted, total, ..
                }),
            ) = (
                matches!(&self.form, Form::Window(window) if matches!(window.measure, WindowMeasure::Fraction { weight: FractionWeight::Delay, .. })),
                &state.window,
            )
            {
                self.poll()?;
                let mut meter = self.system.fresh_meter();
                let scale = Rational::from_integer(Integer::from(self.base_scale));
                let true_sum = super::super::window::duration_arithmetic(
                    filament_exact::RationalArithmetic::Divide(weighted, &scale),
                    &mut meter,
                )?;
                let total_sum = super::super::window::duration_arithmetic(
                    filament_exact::RationalArithmetic::Divide(total, &scale),
                    &mut meter,
                )?;
                let working_bytes = self
                    .working_bytes
                    .as_ref()
                    .ok_or_else(|| fault("legacy-working-storage-exists"))?;
                let mut used = working_bytes.get();
                let mut admission = self.operations.admission(
                    &mut meter,
                    &mut used,
                    self.max_working_bytes,
                    self.cancel,
                );
                let result = admission.digital_key_with_delay(
                    input,
                    &self.timed.source().unit_node(),
                    &true_sum,
                    &total_sum,
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                )
                .and_then(|key| self.certificate_metadata_with_budget(key, state, binding_index, pending, &mut admission))
                .map_err(|error| ProductRefusal::Document(Box::new(admission.refusal(error))));
                drop(admission);
                working_bytes.set(used);
                return result.map_err(Halt::from);
            }
            super::super::product_key::digital(input)
        } else {
            let boundary_region = matches!(&self.form, Form::MeanTime { .. });
            let obligations = self.obligation_fractions(state);
            let (clocks, claim_clocks) =
                self.region_places(clocks, deadline, measure, &obligations)?;
            self.check_window_key(state, &clocks)?;
            let pending = self.tied_pending(&state.tied)?;
            super::super::product_key::region(RegionKey {
                binding,
                discrete,
                unit,
                scale: self.base_scale,
                corner: boundary_region.then(|| Corner {
                    coordinates: state.corner.clone().unwrap_or_else(|| state.clocks.clone()),
                    ticks_per_unit: self.subdivisions,
                }),
                clocks,
                claim_clocks,
                tail,
                monitor: with_residual(monitor).map(Into::into),
                accumulator: None,
                pending,
            })
        }
        .map_err(|_| fault("certificate-timed-product-key-encodes"))?;
        self.certificate_metadata(key, state, binding_index, pending)
    }

    /// Set native instance/phase and public draw slots using the same caller.
    #[implements("FR-196-AC-25", "FR-196-AC-28")]
    pub(super) fn certificate_metadata(
        &self,
        key: ProbabilityProductKey,
        state: &DState,
        binding: usize,
        pending: Option<&Pending>,
    ) -> Step<ProbabilityProductKey> {
        if pending.is_none() && state.activation.is_none() {
            return Ok(key);
        }
        self.with_key_budget(|budget| {
            self.certificate_metadata_with_budget(key, state, binding, pending, budget)
        })
    }

    /// Borrow the original key caller and retain its spent storage on failure.
    #[implements("FR-196-AC-25", "FR-204-AC-45")]
    pub(super) fn with_key_budget<T>(
        &self,
        apply: impl FnOnce(&mut dyn ModelKeyBudget) -> Result<T, ModelKeyError>,
    ) -> Step<T> {
        if let Some(admission) = &self.caller_admission {
            let mut admission = admission.borrow_mut();
            return apply(&mut *admission)
                .map_err(|error| admission_error(admission.refusal(error)));
        }
        let mut meter = self.system.fresh_meter();
        let working_bytes = self
            .working_bytes
            .as_ref()
            .ok_or_else(|| fault("legacy-working-storage-exists"))?;
        let mut used = working_bytes.get();
        let mut admission =
            self.operations
                .admission(&mut meter, &mut used, self.max_working_bytes, self.cancel);
        let result = apply(&mut admission)
            .map_err(|error| ProductRefusal::Document(Box::new(admission.refusal(error))));
        drop(admission);
        working_bytes.set(used);
        result.map_err(Halt::from)
    }

    /// The metadata operations share their caller with the native base-key encoder.
    #[implements("FR-196-AC-25", "FR-196-AC-28")]
    pub(super) fn certificate_metadata_with_budget(
        &self,
        key: ProbabilityProductKey,
        state: &DState,
        binding: usize,
        pending: Option<&Pending>,
        budget: &mut dyn ModelKeyBudget,
    ) -> Result<ProbabilityProductKey, ModelKeyError> {
        let key = match pending {
            Some(pending) => fsl_replay::pending_product_key_with_budget(
                &key,
                &pending.identity_bytes,
                IdentityLimits::default(),
                budget,
                self.cancel,
            )?,
            None => key,
        };
        match state.activation {
            Some(phase) => {
                let instance = self.bindings[binding]
                    .each
                    .as_ref()
                    .or_else(|| {
                        matches!(&self.form, Form::Window(window) if window.on_each)
                            .then_some(self.bindings[binding].reference.as_ref())
                            .flatten()
                    })
                    .ok_or(ModelKeyError::Unsupported("original activation instance"))?;
                fsl_replay::activated_product_key_with_budget(
                    &key,
                    instance,
                    phase,
                    IdentityLimits::default(),
                    budget,
                    self.cancel,
                )
            }
            None => Ok(key),
        }
    }
}
