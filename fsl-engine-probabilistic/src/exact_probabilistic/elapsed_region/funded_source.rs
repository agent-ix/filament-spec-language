// SPDX-License-Identifier: AGPL-3.0-or-later
//! Source continuation construction using the original caller's native operations.

use super::*;

impl SourceGraph {
    /// Build the existing model-only private-tick source for an Every subject
    /// with no owned Given delay, sharing original work, storage and cancellation.
    /// Clock carries, changing live-clock families and duplicate legacy clock
    /// identities retain the symbolic source owner's form-shape refusal.
    /// The source derives its own model-only grid. General region keys require
    /// a separately established projection into that grid before querying it.
    #[allow(
        clippy::too_many_arguments,
        reason = "Borrow the existing source and original accounting owners directly."
    )]
    #[implements("FR-877-AC-12", "FR-877-AC-17", "FR-204-AC-45")]
    pub fn build_admitted<N: ProbabilityOperations>(
        system: &ModelSystem<'_>,
        claim: fsl_semantics::source::ClaimRef<'_>,
        limits: &ExactProbLimits,
        work: &WorkScope,
        storage: &mut u64,
        storage_bound: u64,
        cancel: &Cancel,
        operations: N,
    ) -> Result<Self, ProductRefusal> {
        let mut meter = work.meter();
        let mut admission = operations.admission(
            &mut meter,
            storage,
            storage_bound.min(limits.document.storage_bytes),
            cancel,
        );
        admission.work(1).map_err(|_| {
            super::super::source_admission_refusal(
                admission.refusal(fsl_eval::simulation::model::ModelKeyError::Denied),
            )
        })?;
        admission
            .reserve_storage(
                u64::try_from(
                    std::mem::size_of::<Builder<'_, '_, '_, '_, N>>()
                        + std::mem::size_of::<SourceGraph>()
                        + std::mem::size_of::<RefCell<N::Admission<'_>>>()
                        + 2 * std::mem::size_of::<usize>(),
                )
                .unwrap_or(u64::MAX),
            )
            .map_err(|_| {
                super::super::source_admission_refusal(
                    admission.refusal(fsl_eval::simulation::model::ModelKeyError::Denied),
                )
            })?;
        let delay_class =
            super::super::super::route::delay_class_with_admission(system, claim, &mut admission)?;
        if !matches!(
            claim.scheduler(),
            filament_checked::model::probabilistic::ProbScheduler::Every
        ) || !matches!(
            delay_class,
            Some(fsl_eval::simulation::model::DelayClass::Free)
        ) {
            return Err(ProductRefusal::TimedFormShape {
                span: claim.facts().span(),
                claim: claim.claim().occurrence().cloned(),
                member: fsl_semantics::check::timed_form_member_path(claim.claim()),
            });
        }
        let scoped = system
            .scoped_probability_worker(work.clone(), cancel)
            .map_err(|failure| match failure {
                fsl_eval::simulation::model::ProbabilityAdmissionFailure::NativeConstruction(
                    stop,
                ) => ProductRefusal::Expansion(stop),
                fsl_eval::simulation::model::ProbabilityAdmissionFailure::Admission(failure) => {
                    ProductRefusal::Admission(failure)
                }
                fsl_eval::simulation::model::ProbabilityAdmissionFailure::Evaluation(error) => {
                    ProductRefusal::predicate_refused(
                        fsl_eval::simulation::model::ClauseOutcome::Incomplete(error),
                    )
                }
            })?;
        let timed = TimedSystem::for_subject(&scoped, claim.subject())
            .map_err(|_| fault("elapsed-source-timed-system"))?;
        if timed.carries_clocks() {
            return Err(ProductRefusal::TimedFormShape {
                span: claim.facts().span(),
                claim: claim.claim().occurrence().cloned(),
                member: fsl_semantics::check::timed_form_member_path(claim.claim()),
            });
        }
        // The existing source cap owner converts every model bound to an
        // unsigned tick count. General's grid can discard negative bounds,
        // but that distinct source-cap premise has not been implemented here.
        let constraints = timed
            .compared_constraints_with_budget(&mut admission, cancel)
            .map_err(|error| super::super::source_admission_refusal(admission.refusal(error)))?;
        admission
            .work(u64::try_from(constraints.len()).unwrap_or(u64::MAX))
            .map_err(|_| {
                super::super::source_admission_refusal(
                    admission.refusal(fsl_eval::simulation::model::ModelKeyError::Denied),
                )
            })?;
        if constraints
            .iter()
            .any(|constraint| constraint.bound().numerator().is_negative())
        {
            return Err(ProductRefusal::TimedFormShape {
                span: claim.facts().span(),
                claim: claim.claim().occurrence().cloned(),
                member: fsl_semantics::check::timed_form_member_path(claim.claim()),
            });
        }
        let form = Form::Labels(Vec::new());
        let (base_scale, model_subdivisions) =
            super::super::scale_of_in(&scoped, &timed, &form, true, Some(&mut admission))?;
        // The source's one private progress clock takes the same extra joint
        // fractional rank as the elapsed objective clock in the legacy build.
        let subdivisions = model_subdivisions
            .checked_add(1)
            .ok_or_else(|| fault("elapsed-source-rank-count-fits"))?;
        let scale = base_scale
            .checked_mul(subdivisions)
            .ok_or_else(|| fault("elapsed-source-scale-fits"))?;
        let caps = super::super::caps_of_in(&timed, &form, &scale, Some(&mut admission))?;
        super::super::region_preflight(limits, &timed, &form, base_scale, subdivisions, &caps)?;
        if u64::try_from(timed.places().len())
            .unwrap_or(u64::MAX)
            .saturating_add(1)
            > limits.max_clocks
        {
            return Err(ProductRefusal::Stopped(super::super::ProductStop::Limit {
                limit: fsl_replay_base::result::terminal_data::ModelCheckLimit::ExactProbMaxClocks,
                value: limits.max_clocks,
            }));
        }
        let result = Self::source(
            &scoped,
            timed,
            claim,
            None,
            base_scale,
            subdivisions,
            caps,
            limits.max_clocks,
            limits.model.limits.max_states,
            limits.model.limits.max_transitions,
            Budget::from_settings(limits, system.meter_limits(), cancel),
            cancel,
            false,
            None,
            limits.document.storage_bytes,
            Some(admission),
            operations,
        )
        .and_then(Self::finish_source);
        result.map_err(|halt| match halt {
            Halt::Refusal(refusal) => refusal,
            Halt::Undefined(_) => fault("source-only-graph-has-no-claim-predicates"),
        })
    }

    /// A projection without fresh source membership is unavailable, rather
    /// than a source lock.
    #[implements("FR-877-AC-12", "FR-877-AC-17", "FR-204-AC-45")]
    pub fn is_locked_admitted<'fund>(
        &self,
        key: &ProbKey,
        admission: &mut impl FundedProbability<'fund>,
    ) -> Result<Option<bool>, ProductRefusal> {
        let projected = project_admitted(key, admission)?;
        admission
            .work(
                u64::try_from(self.keys.len())
                    .unwrap_or(u64::MAX)
                    .saturating_mul(
                        u64::try_from(projected.len())
                            .unwrap_or(u64::MAX)
                            .saturating_add(1),
                    ),
            )
            .map_err(|_| {
                super::super::source_admission_refusal(
                    admission.refusal(fsl_eval::simulation::model::ModelKeyError::Denied),
                )
            })?;
        let fresh = self
            .keys
            .iter()
            .zip(&self.fresh)
            .any(|(key, fresh)| *fresh && *key == projected);
        if !fresh {
            return Ok(None);
        }
        let found = self
            .divergent
            .get_by(&projected, &mut |left, right| {
                admission
                    .work(
                        u64::try_from(left.len().min(right.len()))
                            .unwrap_or(u64::MAX)
                            .saturating_add(1),
                    )
                    .map_err(|_| {
                        super::super::source_admission_refusal(
                            admission.refusal(fsl_eval::simulation::model::ModelKeyError::Denied),
                        )
                    })?;
                Ok::<_, ProductRefusal>(left.cmp(right))
            })?
            .is_some();
        Ok(Some(!found))
    }

    #[implements("FR-877-AC-12", "FR-877-AC-17")]
    pub(in crate::exact_probabilistic::digital) fn is_locked(
        &self,
        key: &ProbKey,
    ) -> Result<Option<bool>, ProductRefusal> {
        let projected = project(key)?;
        if !self
            .keys
            .iter()
            .zip(&self.fresh)
            .any(|(key, fresh)| *fresh && *key == projected)
        {
            return Ok(None);
        }
        Ok(Some(!self.divergent.contains(&projected)))
    }

    #[implements("FR-877-AC-12", "FR-877-AC-17", "FR-877-AC-21")]
    pub(super) fn build<N: ProbabilityOperations>(
        builder: &Builder<'_, '_, '_, '_, N>,
    ) -> super::super::Step<Self> {
        let timed = TimedSystem::for_subject(builder.system, builder.claim.subject())
            .map_err(|_| Halt::from(fault("elapsed-source-timed-system")))?;
        // Continuation is genuinely dense even for a digitally admitted
        // objective. Its private progress clock needs the joint rank cells,
        // not the objective's integer representative lattice.
        let (base_scale, subdivisions) =
            super::super::scale_of(builder.system, &timed, &builder.form, true)?;
        let scale = base_scale
            .checked_mul(subdivisions)
            .ok_or_else(|| fault("elapsed-source-scale-fits"))?;
        let form = Form::Labels(Vec::new());
        let caps = super::super::caps_of(&timed, &form, &scale)?;
        let source = Self::source(
            builder.system,
            timed,
            builder.claim,
            builder.workload,
            base_scale,
            subdivisions,
            caps,
            builder.max_clocks,
            builder.max_states,
            builder.max_transitions,
            builder.budget.clone(),
            builder.cancel,
            builder.lattice_elapsed,
            builder.working_bytes.clone(),
            builder.max_working_bytes,
            None,
            builder.operations,
        )?;
        Self::finish_source(source)
    }

    #[allow(
        clippy::too_many_arguments,
        reason = "Initialize the one existing source builder for both admission paths."
    )]
    #[implements("FR-877-AC-12", "FR-877-AC-17", "FR-204-AC-45")]
    pub(super) fn source<'r, 'a, 'c, 'fund, N: ProbabilityOperations>(
        system: &'r ModelSystem<'a>,
        timed: TimedSystem<'r, 'a>,
        claim: fsl_semantics::source::ClaimRef<'c>,
        workload: Option<&'r filament_checked::model::task::Workload>,
        base_scale: u64,
        subdivisions: u64,
        caps: Vec<u64>,
        max_clocks: u64,
        max_states: usize,
        max_transitions: usize,
        budget: Budget,
        cancel: &'r Cancel,
        lattice_elapsed: bool,
        working_bytes: Option<Rc<Cell<u64>>>,
        max_working_bytes: u64,
        admission: Option<N::Admission<'fund>>,
        operations: N,
    ) -> super::super::Step<Builder<'r, 'a, 'c, 'fund, N>> {
        let scale = base_scale
            .checked_mul(subdivisions)
            .ok_or_else(|| fault("elapsed-source-scale-fits"))?;
        let mut source_clock_identities = Vec::new();
        let caller_admission = if let Some(mut admission) = admission {
            admission
                .reserve_storage(
                    u64::try_from(caps.len())
                        .unwrap_or(u64::MAX)
                        .saturating_mul(
                            u64::try_from(std::mem::size_of::<Vec<u8>>()).unwrap_or(u64::MAX),
                        ),
                )
                .map_err(|_| super::super::admission_denied(&mut admission))?;
            source_clock_identities.reserve_exact(caps.len());
            for at in 0..caps.len() {
                source_clock_identities.push(
                    timed
                        .ordinary_clock_place_identity_bytes_with_budget(
                            at,
                            IdentityLimits::default(),
                            &mut admission,
                            cancel,
                        )
                        .map_err(|error| super::super::admission_error(admission.refusal(error)))?,
                );
            }
            // The ordinary source identity has no collection-slot component.
            // Keep its original distinct-identity premise; do not silently use
            // the General clock-place identity as a replacement.
            for (at, identity) in source_clock_identities.iter().enumerate() {
                for earlier in &source_clock_identities[..at] {
                    admission
                        .work(
                            u64::try_from(identity.len().min(earlier.len()))
                                .unwrap_or(u64::MAX)
                                .saturating_add(1),
                        )
                        .map_err(|_| super::super::admission_denied(&mut admission))?;
                    if identity == earlier {
                        return Err(ProductRefusal::TimedFormShape {
                            span: claim.facts().span(),
                            claim: claim.claim().occurrence().cloned(),
                            member: fsl_semantics::check::timed_form_member_path(claim.claim()),
                        }
                        .into());
                    }
                }
            }
            admission
                .reserve_storage(
                    u64::try_from(std::mem::size_of::<(
                        Option<fsl_eval::model_subject::ModelInstance>,
                        Option<filament_exact::ObjectReference>,
                    )>())
                    .unwrap_or(u64::MAX),
                )
                .map_err(|_| super::super::admission_denied(&mut admission))?;
            Some(Rc::new(RefCell::new(admission)))
        } else {
            None
        };
        Ok(Builder {
            operations,
            claim,
            system,
            timed,
            workload,
            form: Form::Labels(Vec::new()),
            scale,
            base_scale,
            subdivisions,
            caps,
            bindings: vec![super::super::ProductBinding {
                instance: None,
                reference: None,
                each: None,
                activation_binding: None,
            }],
            plain_tail: false,
            maximise: false,
            max_states,
            max_transitions,
            budget,
            cancel,
            locals: SourceMap::new(caller_admission.is_some()),
            nodes: Vec::new(),
            index: SourceMap::new(caller_admission.is_some()),
            pending_keys: SourceSet::new(caller_admission.is_some()),
            readings: BTreeMap::new(),
            edges: Vec::new(),
            zero_delay: Vec::new(),
            queue: VecDeque::new(),
            decisions: false,
            time_locked: Vec::new(),
            window_reward: None,
            step_weights: None,
            race_residual: None,
            window_formula: None,
            max_clocks,
            partial: false,
            omitted: Vec::new(),
            observed_goals: Vec::new(),
            start_states: None,
            activation_frontier: false,
            symbolic_elapsed: true,
            lattice_elapsed,
            lattice_probe: false,
            source_mode: true,
            source_graph: None,
            working_bytes,
            caller_admission,
            source_clock_identities,
            max_working_bytes,
            largest_key_bytes: 0,
        })
    }

    #[implements("FR-877-AC-12", "FR-877-AC-17", "FR-877-AC-21", "FR-204-AC-45")]
    pub(super) fn finish_source<N: ProbabilityOperations>(
        mut source: Builder<'_, '_, '_, '_, N>,
    ) -> super::super::Step<Self> {
        let lattice_elapsed = source.lattice_elapsed;
        source.explore()?;
        if source.caller_admission.is_some() {
            let key_bytes = source.nodes.iter().fold(0_u64, |sum, node| {
                sum.saturating_add(u64::try_from(node.key.model.len()).unwrap_or(u64::MAX))
            });
            let nodes = u64::try_from(source.nodes.len()).unwrap_or(u64::MAX);
            let edges = u64::try_from(source.edges.len()).unwrap_or(u64::MAX);
            source.reserve_working_bytes(
                key_bytes
                    .saturating_mul(4)
                    .saturating_add(nodes.saturating_mul(
                        64 * u64::try_from(std::mem::size_of::<usize>()).unwrap_or(u64::MAX),
                    ))
                    .saturating_add(
                        edges.saturating_mul(
                            16 * u64::try_from(
                                std::mem::size_of::<Choice>() + std::mem::size_of::<Rational>(),
                            )
                            .unwrap_or(u64::MAX),
                        ),
                    ),
            )?;
        }
        let mut keys = source.source_buffer::<SourceKey>(source.nodes.len())?;
        let mut fresh = source.source_buffer::<bool>(source.nodes.len())?;
        for node in &source.nodes {
            keys.push(match &source.caller_admission {
                Some(admission) => project_admitted(&node.key, &mut *admission.borrow_mut())?,
                None => project(&node.key)?,
            });
            fresh.push(lattice_elapsed || node.state.deadline == Some(0));
        }
        let mut ticks = SourceSet::new(source.caller_admission.is_some());
        for edge in &source.edges {
            super::super::source_collection_work(source.caller_admission.as_ref(), Some(1))?;
            let tick = if lattice_elapsed {
                !edge.elapsed.is_zero()
            } else {
                matches!(edge.choice, ProductAction::TerminalStutter)
                    && source.nodes[edge.from.index()]
                        .state
                        .deadline
                        .is_some_and(|clock| clock >= source.subdivisions)
                    && source.nodes[edge.to.index()].state.deadline == Some(0)
            };
            if tick {
                let admission = source.caller_admission.as_ref();
                ticks.insert_by(
                    (edge.from.index(), edge.to.index()),
                    (),
                    admission,
                    &mut |left, right| {
                        super::super::source_collection_work(admission, Some(2))?;
                        Ok(left.cmp(right))
                    },
                )?;
            }
        }
        let mut states = source.source_buffer::<ProbKey>(source.nodes.len())?;
        states.extend(source.nodes.iter().map(|node| node.key.clone()));
        let product = ProbProduct {
            states,
            kind: super::super::ProductKind::Mdp,
            edges: std::mem::take(&mut source.edges),
            initial: Vec::new(),
            decided: Vec::new(),
            labels: Vec::new(),
            fairness_operations: Vec::new(),
            fairness: Vec::new(),
        };
        // The admitted model-only source is qualified Free and has no row
        // kernels. Legacy mixed sources retain the original row evaluation.
        let evaluation = if source.caller_admission.is_none() {
            Some(
                crate::exact_probabilistic::rows::Evaluation::of(&product)
                    .map_err(|_| fault("elapsed-source-row-kernels"))?,
            )
        } else {
            None
        };
        let (keys, fresh) = if let Some(evaluation) = &evaluation {
            (
                evaluation
                    .extend(&keys)
                    .ok_or_else(|| fault("elapsed-source-row-projection"))?,
                evaluation
                    .extend(&fresh)
                    .ok_or_else(|| fault("elapsed-source-row-progress"))?,
            )
        } else {
            (keys, fresh)
        };
        let evaluated = evaluation
            .as_ref()
            .map_or(&product, |view| view.product.as_ref());
        let choices = if let Some(admission) = &source.caller_admission {
            let mut reserve = |bytes: Option<usize>| -> super::super::Step<()> {
                let mut admission = admission.borrow_mut();
                let bytes = bytes
                    .and_then(|bytes| u64::try_from(bytes).ok())
                    .ok_or_else(|| {
                        super::super::admission_error(
                            admission
                                .refusal(fsl_eval::simulation::model::ModelKeyError::SizeOverflow),
                        )
                    })?;
                admission
                    .work(bytes)
                    .map_err(|_| super::super::admission_denied(&mut *admission))?;
                admission
                    .reserve_storage(bytes)
                    .map_err(|_| super::super::admission_denied(&mut *admission))
            };
            choices_with(
                evaluated,
                &mut |left, right| source.same_source_action(left, right),
                &mut |action| source.copy_source_action(action),
                &mut |probability| source.copy_rational(probability),
                Some((&mut reserve, &mut |error| {
                    super::super::admission_error(admission.borrow_mut().refusal(error))
                })),
            )?
        } else {
            choices(evaluated)
        };
        let mut adjacency = source.source_buffer::<Vec<usize>>(choices.len())?;
        for actions in &choices {
            let mut successors = Vec::new();
            for choice in actions {
                super::super::reserve_source_capacity(
                    source.caller_admission.as_ref(),
                    &mut successors,
                    choice.edges.len(),
                )?;
                successors.extend(choice.edges.iter().map(|(to, _)| *to));
            }
            adjacency.push(successors);
        }
        let admission = source.caller_admission.as_ref();
        let mut accepting = traversal_buffer(admission, keys.len())?;
        traversal_work(admission, Some(keys.len()))?;
        accepting.resize(keys.len(), false);
        let mut poll = || source.poll().map_err(traversal_refusal);
        for component in components_in(
            &adjacency,
            0..keys.len(),
            &mut |_| true,
            &mut poll,
            admission,
        )? {
            let mut has_tick = false;
            for &(from, to) in ticks.keys() {
                traversal_work(admission, Some(1))?;
                if traversal_sorted_find(admission, &component, from)?.is_ok()
                    && traversal_sorted_find(admission, &component, to)?.is_ok()
                {
                    has_tick = true;
                    break;
                }
            }
            if has_tick {
                for state in component {
                    traversal_work(admission, Some(1))?;
                    accepting[state] = true;
                }
            }
        }
        let reached = backwards_in(
            &adjacency,
            0..accepting.len(),
            &mut |state| accepting[state],
            &mut poll,
            admission,
        )?;
        let mut divergent = SourceSet::new(admission.is_some());
        for (state, reached) in reached.into_iter().enumerate() {
            traversal_work(admission, Some(1))?;
            if !reached {
                continue;
            }
            let mut key = source.source_buffer::<u8>(keys[state].len())?;
            key.extend_from_slice(&keys[state]);
            divergent.insert_by(key, (), admission, &mut |left, right| {
                super::super::source_bytes_compare(admission, left, right)
            })?;
        }
        let source_grid = if source.caller_admission.is_some() {
            for cap in &mut source.caps {
                *cap = cap.div_ceil(source.subdivisions);
            }
            Some(long_run::Grid {
                scale: source.base_scale,
                caps: std::mem::take(&mut source.caps),
            })
        } else {
            None
        };
        let clock_identities = std::mem::take(&mut source.source_clock_identities);
        if source.caller_admission.is_some() {
            source.poll()?;
        }
        Ok(Self {
            lattice: lattice_elapsed,
            product_states: product.states.len(),
            keys,
            fresh,
            choices,
            ticks,
            divergent,
            source_grid,
            clock_identities,
        })
    }

    #[implements("FR-877-AC-16", "FR-877-AC-17")]
    pub(super) fn can_stay(
        &self,
        domain_keys: &BTreeSet<SourceKey>,
        poll: &mut dyn FnMut() -> Result<(), ProductRefusal>,
    ) -> Result<bool, ProductRefusal> {
        let domain: BTreeSet<_> = self
            .keys
            .iter()
            .enumerate()
            .filter_map(|(state, key)| domain_keys.contains(key).then_some(state))
            .collect();
        let mut graph = self.choices.clone();
        for (state, choices) in graph.iter_mut().enumerate() {
            poll()?;
            if !domain.contains(&state) {
                choices.clear();
                continue;
            }
            choices.retain(|choice| choice.edges.iter().all(|(to, _)| domain.contains(to)));
        }
        let mut accepting = BTreeSet::new();
        for component in mecs(&graph, domain.clone(), poll)? {
            let members: BTreeSet<_> = component.iter().copied().collect();
            if self.ticks.keys().any(|(from, to)| {
                members.contains(from)
                    && members.contains(to)
                    && graph[*from].iter().any(|choice| {
                        choice.edges.iter().all(|(to, _)| members.contains(to))
                            && choice.edges.iter().any(|(target, _)| target == to)
                    })
            }) {
                accepting.extend(component);
            }
        }
        let mut winning = domain;
        loop {
            poll()?;
            let adjacency: Vec<Vec<usize>> = graph
                .iter()
                .enumerate()
                .map(|(state, choices)| {
                    if !winning.contains(&state) {
                        return Vec::new();
                    }
                    choices
                        .iter()
                        .filter(|choice| choice.edges.iter().all(|(to, _)| winning.contains(to)))
                        .flat_map(|choice| choice.edges.iter().map(|(to, _)| *to))
                        .collect()
                })
                .collect();
            let targets = accepting.intersection(&winning).copied().collect();
            let next = backwards(&adjacency, &targets, poll)?
                .intersection(&winning)
                .copied()
                .collect();
            if next == winning {
                break;
            }
            winning = next;
        }
        let fresh_winning: BTreeSet<_> = winning
            .into_iter()
            .filter(|state| *state < self.product_states && self.fresh[*state])
            .map(|state| self.keys[state].clone())
            .collect();
        Ok(domain_keys.is_subset(&fresh_winning))
    }
}
