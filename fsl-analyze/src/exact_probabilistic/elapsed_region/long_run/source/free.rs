// SPDX-License-Identifier: AGPL-3.0-or-later
//! Finite causal completion of virtual Free accounting prefixes.

use super::*;

/// Positive-support reverse closure under a caller-authenticated source relation.
#[implements("FR-196-AC-16", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
pub(crate) fn support_predecessors(
    product: &ProbProduct,
    mut reached: Vec<bool>,
    keep: impl Fn(&ProbEdge) -> bool,
    admission: &mut ProbabilityKeyAdmission<'_>,
) -> Result<Vec<bool>, ProbabilityDocumentError> {
    if reached.len() != product.states.len() {
        return Err(ProbabilityDocumentError::MalformedMember("state"));
    }
    loop {
        let mut changed = false;
        for edge in &product.edges {
            admission
                .work(1)
                .map_err(|_| admission.refusal(ModelKeyError::Denied))?;
            if edge.probability > zero()
                && keep(edge)
                && reached[edge.to.index()]
                && !reached[edge.from.index()]
            {
                reached[edge.from.index()] = true;
                changed = true;
            }
        }
        if !changed {
            return Ok(reached);
        }
    }
}

impl<'b, 's, 'm, 'a, K> Builder<'b, 's, 'm, 'a, K>
where
    K: FnMut(
        &Position,
        &mut ProbabilityKeyAdmission<'a>,
    ) -> Result<ProbabilityProductKey, ProbabilityDocumentError>,
{
    /// Under every scheduler a free identity's window may close unfired, so
    /// waiting past an earlier free proposal is a legal behaviour. The
    /// source races draw one proposal per enabled free identity and cannot
    /// continue past it. A lawful wait that is dropped although some free
    /// identity of its original Ready is still legal there is therefore a
    /// dead corner behind a mandatory proposal: the source is incomplete,
    /// and no lock or payoff may be derived from it (FR-204-AC-44).
    /// With a free racer in the original Ready, a dropped wait that ends
    /// where no wait or step remains under a strict upper bound, which time
    /// only approaches, is such a corner too: it is no lock, and dropping it
    /// would leave the zero-time cycle with no delay exit, read as a lock
    /// paying 0. Workload races fix every identity's delay and are not
    /// affected.
    #[implements("FR-204-AC-44", "FR-204-AC-45", "FR-921-AC-33")]
    fn refuse_dead_corner_behind_mandatory_proposal(
        &mut self,
        eligible: &[bool],
    ) -> Result<(), Error> {
        if matches!(self.claim.scheduler, ProbScheduler::Workload(_)) {
            return Ok(());
        }
        for at in 0..self.source.positions.len() {
            self.work(1)?;
            let position = &self.source.positions[at];
            let GeneralLongRunControl::Free { ready, .. } = &position.control else {
                continue;
            };
            if eligible[at] || position.tail != DigitalTail::Running {
                continue;
            }
            let ready = Self::known_id(&self.known, &mut self.admission, ready.as_bytes())?
                .ok_or(ProbabilityDocumentError::MalformedMember("state"))?;
            // A Free position carries the commit timer as one extra entry; the
            // windows are regions of the live clocks alone.
            let region = self.source.positions[at].geometry.region.without_timer();
            let windows = self.current_windows(ready)?;
            // The same rule as the checker's `qualify_with`: a free racer in
            // the original Ready (non-empty windows) and a dropped wait with no
            // outgoing edge that ends at a time-lock whose binding bound is
            // strict. `time_lock_attained` reads the dead position's own point,
            // so a strict bound on a clock far from its bound does not count.
            if !windows.is_empty() && self.source.dead.contains(&ProbStateId(at)) {
                let model = Rc::clone(&self.source.positions[at].model);
                let mut geometry = self.cloned_geometry(at)?;
                geometry.region = geometry.region.without_timer();
                let point = self.representative_of(&model, &geometry)?;
                if self.timed.time_lock_attained(&point)? == Some(false) {
                    return Err(
                        crate::exact_probabilistic::reset_long_run::BuildError::OutsideStage
                            .into(),
                    );
                }
            }
            for window in windows.iter() {
                self.work(1)?;
                let declared = self
                    .system
                    .input()
                    .probabilistic
                    .delays()
                    .iter()
                    .any(|declaration| {
                        let operation = declaration.operation();
                        self.system
                            .operation_text(operation.declaring().clone(), operation.name())
                            == Some(window.identity.operation.as_str())
                    });
                if !declared && window.regions.iter().any(|legal| legal == &region) {
                    return Err(
                        crate::exact_probabilistic::reset_long_run::BuildError::OutsideStage
                            .into(),
                    );
                }
            }
        }
        Ok(())
    }

    /// A Free prefix is a part of an ORIGINAL complete race, or a qualified
    /// idle interval. Accounting past every possible finish is not a new
    /// scheduler action and supplies neither a lock nor a terminal payoff.
    #[implements("FR-196-AC-28", "FR-204-AC-45", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
    pub(super) fn qualify_free_prefixes(&mut self) -> Result<(), Error> {
        let count = self.source.positions.len();
        let mut eligible = Vec::new();
        Self::reserve_capacity(&mut self.admission, &mut eligible, count)?;
        Self::collection_work(&mut self.admission, Some(count))?;
        eligible.resize(count, false);
        for at in 0..count {
            self.work(1)?;
            eligible[at] = !matches!(
                self.source.positions[at].control,
                GeneralLongRunControl::Free { .. }
            );
        }
        for (state, _) in &self.source.product.decided {
            eligible[state.index()] = true;
        }
        for index in 0..self.source.product.edges.len() {
            self.work(1)?;
            let edge = &self.source.product.edges[index];
            let position = &self.source.positions[edge.from.index()];
            let GeneralLongRunControl::Free { ready, .. } = &position.control else {
                continue;
            };
            let target = &self.source.positions[edge.to.index()];
            let completes = match &target.control {
                GeneralLongRunControl::Fire {
                    ready: target_ready,
                    ..
                } => {
                    position.tail == DigitalTail::Running
                        && ready == target_ready
                        && position.phase == target.phase
                        && position.control.held() == target.control.held()
                }
                GeneralLongRunControl::Ready { .. } => {
                    matches!(edge.choice, ProductAction::IdleObserve)
                        && {
                            let admission = &mut self.admission;
                            self.source
                                .observations
                                .get_by(&index, &mut |left, right| {
                                    Self::collection_work(admission, Some(1))?;
                                    Ok::<_, Error>(left.cmp(right))
                                })?
                                .is_some()
                        }
                        && position.tail == DigitalTail::IdleDelayed
                        && target.tail == DigitalTail::IdleReady
                }
                _ => false,
            };
            if completes && edge.probability > zero() {
                eligible[edge.from.index()] = true;
            }
        }
        let positions = &self.source.positions;
        let eligible = support_predecessors(
            &self.source.product,
            eligible,
            |edge| {
                let left = &positions[edge.from.index()];
                let right = &positions[edge.to.index()];
                match (&left.control, &right.control) {
                    (
                        GeneralLongRunControl::Free { ready: a, .. },
                        GeneralLongRunControl::Free { ready: b, .. },
                    ) => {
                        a == b
                            && left.phase == right.phase
                            && left.control.held() == right.control.held()
                    }
                    _ => false,
                }
            },
            &mut self.admission,
        )?;
        self.refuse_dead_corner_behind_mandatory_proposal(&eligible)?;
        let mut reachable = Vec::new();
        Self::reserve_capacity(&mut self.admission, &mut reachable, count)?;
        Self::collection_work(&mut self.admission, Some(count))?;
        reachable.resize(count, false);
        for (_, _, root) in &self.source.product.initial {
            reachable[root.index()] = true;
        }
        loop {
            let mut changed = false;
            for index in 0..self.source.product.edges.len() {
                self.work(1)?;
                let edge = &self.source.product.edges[index];
                if reachable[edge.from.index()]
                    && eligible[edge.to.index()]
                    && edge.probability > zero()
                    && !reachable[edge.to.index()]
                {
                    reachable[edge.to.index()] = true;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        for at in 0..count {
            self.work(1)?;
            if !reachable[at]
                && !matches!(
                    self.source.positions[at].control,
                    GeneralLongRunControl::Free { .. }
                )
            {
                return Err(
                    crate::exact_probabilistic::reset_long_run::BuildError::OutsideStage.into(),
                );
            }
        }
        let mut mapped = Vec::new();
        Self::reserve_capacity(&mut self.admission, &mut mapped, count)?;
        Self::collection_work(&mut self.admission, Some(count))?;
        mapped.resize(count, None);
        let mut positions = Vec::new();
        Self::reserve_capacity(&mut self.admission, &mut positions, count)?;
        let old = std::mem::replace(&mut self.source.positions, positions);
        for (index, position) in old.into_iter().enumerate() {
            self.work(1)?;
            if reachable[index] {
                mapped[index] = Some(ProbStateId(self.source.positions.len()));
                self.source.positions.push(position);
            }
        }
        let mut enabled = Vec::new();
        Self::reserve_capacity(&mut self.admission, &mut enabled, count)?;
        let old = std::mem::replace(&mut self.source.enabled, enabled);
        for (index, enabled) in old.into_iter().enumerate() {
            self.work(1)?;
            if reachable[index] {
                self.source.enabled.push(enabled);
            }
        }
        let mut states = Vec::new();
        Self::reserve_capacity(&mut self.admission, &mut states, count)?;
        let old = std::mem::replace(&mut self.source.product.states, states);
        for (index, state) in old.into_iter().enumerate() {
            self.work(1)?;
            if reachable[index] {
                self.source.product.states.push(state);
            }
        }
        let mut labels = Vec::new();
        Self::reserve_capacity(&mut self.admission, &mut labels, count)?;
        let old = std::mem::replace(&mut self.source.product.labels, labels);
        for (index, labels) in old.into_iter().enumerate() {
            self.work(1)?;
            if reachable[index] {
                self.source.product.labels.push(labels);
            }
        }
        let observed = std::mem::replace(&mut self.source.observations, SourceSet::new(true));
        let capacity = self.source.product.edges.len();
        let mut edges = Vec::new();
        Self::reserve_capacity(&mut self.admission, &mut edges, capacity)?;
        let old = std::mem::replace(&mut self.source.product.edges, edges);
        for (index, mut edge) in old.into_iter().enumerate() {
            self.work(1)?;
            let (Some(from), Some(to)) = (mapped[edge.from.index()], mapped[edge.to.index()])
            else {
                continue;
            };
            edge.from = from;
            edge.to = to;
            if observed
                .get_by(&index, &mut |left, right| {
                    Self::collection_work(&mut self.admission, Some(1))?;
                    Ok::<_, Error>(left.cmp(right))
                })?
                .is_some()
            {
                self.source.observations.insert_by_with(
                    self.source.product.edges.len(),
                    (),
                    &mut self.admission,
                    Self::collection_work,
                    Self::reserve_capacity,
                    |admission, left, right| {
                        Self::collection_work(admission, Some(1))?;
                        Ok::<_, Error>(left.cmp(right))
                    },
                )?;
            }
            self.source.product.edges.push(edge);
        }
        for (_, _, root) in &mut self.source.product.initial {
            Self::collection_work(&mut self.admission, Some(1))?;
            *root =
                mapped[root.index()].ok_or(ProbabilityDocumentError::MalformedMember("state"))?;
        }
        let old = std::mem::take(&mut self.source.product.decided);
        for (state, value) in old {
            self.work(1)?;
            if let Some(at) = mapped[state.index()] {
                Self::reserve_capacity(&mut self.admission, &mut self.source.product.decided, 1)?;
                self.source.product.decided.push((at, value));
            }
        }
        self.source.dead.clear();
        for at in 0..self.source.product.states.len() {
            self.work(1)?;
            let state = ProbStateId(at);
            if self.source.product.outgoing(state).is_empty()
                && !self
                    .source
                    .product
                    .decided
                    .iter()
                    .any(|(decided, _)| *decided == state)
            {
                Self::reserve_capacity(&mut self.admission, &mut self.source.dead, 1)?;
                self.source.dead.push(state);
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod retention_tests {
    use super::*;
    use filament_exact::{CancelCause, Charge, ChargePoint, LimitKind, WorkScope};
    use ix_trace_rs::trace;

    fn exercise(case: u8) {
        let waiting = case == 4;
        let world = if waiting {
            crate::timed_world::general_workload_waiting_lock_with_branch_delay_world(
                0,
                ">= rational(3,4)",
                "<= rational(3,4)",
            )
        } else {
            crate::timed_world::world(
                &crate::timed_world::document(&["x"], &[("a", &["phase"])]),
                "profile inf = \"filament.temporal.infinite-trace/v1\";\n",
                &format!("{}\n\
                    pre A using v on M::Call::a {{ self.phase = 0 and self.x = 1 ms }}\n\
                    post APost using v on M::Call::a {{ self.phase = 1 }}\n\
                    time invariant Original when {{ self.phase = 0 }} {{ self.x <= 2 ms }}\n\
                    time invariant Locked when {{ self.phase = 1 }} {{ self.x <= 1 ms }}\n\
                    probabilistic Q using inf on M over (c: M::Call) under every scheduler on origin {{\
                    long_run_fraction holds(c.x <= 1 ms) weighted by delay <= rational(1,2) }}\n", crate::timed_world::DENSE),
            )
        };
        let cancel = Cancel::new();
        let work = WorkScope::new(crate::timed_world::METER);
        let system =
            ModelSystem::new_probability_worker(world.request(), work.clone(), &cancel).unwrap();
        let claim = world
            .package
            .graph()
            .probabilistic_model()
            .claim(if waiting { "Lower" } else { "Q" })
            .unwrap();
        let ProbForm::LongRunFraction { predicate, .. } = &claim.form else {
            panic!("native delay fraction");
        };
        let timed = TimedSystem::for_subject(&system, &claim.subject).unwrap();
        let reference = world.reference("c");
        let instance = system
            .claim_bindings(&claim.over.as_ref().unwrap().value_type)
            .unwrap()
            .into_instances()
            .pop()
            .unwrap();
        let limits = ProbabilityDocumentLimits::for_exact(
            &crate::exact_probabilistic::ExactProbLimits::default(),
            system.meter_limits(),
        );
        let mut meter = work.meter().with_cancel(cancel.clone());
        let mut storage = 23;
        let mut admission =
            ProbabilityKeyAdmission::new(&mut meter, &mut storage, limits.storage_bytes, &cancel);
        let grid = super::super::super::grid::derive(
            &timed,
            claim,
            &crate::exact_probabilistic::ExactProbLimits::default(),
            &cancel,
            &mut admission,
        )
        .unwrap();
        assert_eq!(grid.scale, 1, "the native fixture uses whole milliseconds");
        assert_eq!(timed.places().len(), 1);
        let activation = waiting.then_some(&reference);
        let keys = key::NativeKeys::new(
            &timed,
            &grid.caps,
            grid.scale,
            Some(&reference),
            activation,
            IdentityLimits::default(),
            &mut admission,
            &cancel,
        )
        .unwrap();
        let source = Source {
            product: ProbProduct {
                states: Vec::new(),
                kind: ProductKind::Mdp,
                edges: Vec::new(),
                initial: Vec::new(),
                decided: Vec::new(),
                labels: Vec::new(),
                fairness_operations: Vec::new(),
                fairness: Vec::new(),
            },
            positions: Vec::new(),
            enabled: Vec::new(),
            observations: SourceSet::new(true),
            dead: Vec::new(),
            residual_choice: !waiting,
            physical_locks: Vec::new(),
            continuation: None,
        };
        let mut builder = Builder {
            system: &system,
            timed: &timed,
            predicate,
            claim,
            activation,
            binding: Some(&reference),
            instance: Some(instance.clone()),
            caps: &grid.caps,
            scale: grid.scale,
            limits,
            cancel: &cancel,
            admission,
            key: |position: &Position, budget: &mut ProbabilityKeyAdmission<'_>| {
                keys.key(&timed, position, budget, &cancel)
            },
            source,
            known: SourceMap::new(true),
            pending: VecDeque::new(),
            windows: Vec::new(),
        };
        let mut initial = timed
            .initial_with_budget(IdentityLimits::default(), &mut builder.admission, &cancel)
            .unwrap();
        assert_eq!(initial.len(), 1);
        let initial = initial.remove(0);
        assert!(initial.clocks().values().iter().all(Rational::is_zero));
        let (phase, held) = builder
            .observe(&initial, activation.map(|_| ActivationPhase::Waiting))
            .unwrap();
        let geometry = Geometry {
            live: (0..timed.places().len()).collect(),
            region: crate::exact_probabilistic::region::Region::of(
                &grid.caps,
                &vec![fsl_replay::ClockPlace::Integer(0); grid.caps.len()],
            )
            .unwrap(),
            corner: vec![0; grid.caps.len()],
        };
        let (model, _) = initial.into_parts();
        let root = builder
            .intern(Position {
                model: Rc::new(model),
                geometry,
                phase,
                control: GeneralLongRunControl::Ready { held },
                tail: DigitalTail::Running,
                selected: None,
                pending: None,
            })
            .unwrap();
        builder
            .source
            .product
            .initial
            .push((0, Some(instance), ProbStateId(root)));
        // This is the ONE original production expansion loop, before qualification.
        builder.expand_pending().unwrap();
        assert!(builder.pending.is_empty());
        assert!(!builder.source.observations.is_empty());

        if matches!(case, 1..=3) {
            let states = builder
                .source
                .product
                .states
                .iter()
                .map(|state| state.model.clone())
                .collect::<Vec<_>>();
            let position_ptr = builder.source.positions.as_ptr();
            let edges_ptr = builder.source.product.edges.as_ptr();
            let edge_count = builder.source.product.edges.len();
            let observations = builder
                .source
                .observations
                .keys()
                .copied()
                .collect::<Vec<_>>();
            // Reborrow the SAME native caller's meter and spent storage, changing
            // only this bounded phase's allowance/token state.
            let Builder {
                source,
                known,
                pending,
                windows,
                key,
                admission,
                instance,
                ..
            } = builder;
            drop(admission);
            let prefix = storage;
            if case == 2 {
                let remaining = limits.accounting.work_units - work.consumed_work();
                work.meter()
                    .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(remaining)))
                    .unwrap();
            }
            if case == 3 {
                cancel.cancel(CancelCause::Deadline);
                cancel.cancel(CancelCause::Requested);
            }
            let admission = ProbabilityKeyAdmission::new(&mut meter, &mut storage, prefix, &cancel);
            let mut builder = Builder {
                system: &system,
                timed: &timed,
                predicate,
                claim,
                activation,
                binding: Some(&reference),
                instance,
                caps: &grid.caps,
                scale: grid.scale,
                limits,
                cancel: &cancel,
                admission,
                key,
                source,
                known,
                pending,
                windows,
            };
            match (case, builder.qualify_free_prefixes()) {
                (
                    1,
                    Err(Error::Document(ProbabilityDocumentError::Limit {
                        limit: ProbabilityDocumentLimit::StorageBytes,
                        bound,
                        ..
                    })),
                ) => assert_eq!(bound, prefix),
                (2, Err(Error::Document(ProbabilityDocumentError::Accounting(error)))) => {
                    assert_eq!(error.limit_kind, LimitKind::WorkUnits)
                }
                (
                    3,
                    Err(Error::Document(ProbabilityDocumentError::Cancelled(
                        CancelCause::Deadline,
                    ))),
                ) => {}
                (_, other) => panic!("concrete capacity owner first stop changed: {other:?}"),
            }
            assert_eq!(builder.source.positions.as_ptr(), position_ptr);
            assert_eq!(builder.source.product.edges.as_ptr(), edges_ptr);
            assert_eq!(builder.source.product.edges.len(), edge_count);
            assert_eq!(
                builder
                    .source
                    .product
                    .states
                    .iter()
                    .map(|state| state.model.clone())
                    .collect::<Vec<_>>(),
                states
            );
            assert_eq!(
                builder
                    .source
                    .observations
                    .keys()
                    .copied()
                    .collect::<Vec<_>>(),
                observations
            );
            drop(builder);
            assert_eq!(storage, prefix);
            if case == 2 {
                assert_eq!(work.consumed_work(), limits.accounting.work_units);
            }
            return;
        }

        if case == 4 {
            builder.qualify_free_prefixes().unwrap();
            let observed = builder
                .source
                .observations
                .keys()
                .find_map(|index| {
                    let edge = &builder.source.product.edges[*index];
                    let target = &builder.source.positions[edge.to.index()];
                    (target.phase == Some(ActivationPhase::Waiting)
                        && matches!(
                            target.control,
                            GeneralLongRunControl::Ready { .. }
                                | GeneralLongRunControl::Tied { .. }
                        )
                        && !builder
                            .source
                            .product
                            .initial
                            .iter()
                            .any(|(_, _, root)| *root == edge.to))
                    .then_some(edge.to)
                })
                .expect("a native actual post remains Waiting before later activation");
            assert!(builder
                .source
                .waiting_end_position(observed, &mut builder.admission)
                .unwrap());
            let virtual_state = builder
                .source
                .positions
                .iter()
                .position(|position| {
                    position.phase == Some(ActivationPhase::Waiting)
                        && matches!(position.control, GeneralLongRunControl::Given { .. })
                })
                .expect("the native waiting source has unobserved Given bookkeeping");
            assert!(!builder
                .source
                .waiting_end_position(ProbStateId(virtual_state), &mut builder.admission)
                .unwrap());
            let source_work = work.consumed_work();
            let mut numeric_limits = crate::timed_world::METER;
            numeric_limits.work_units = 1;
            let numeric_work = WorkScope::new(numeric_limits);
            let mut numeric_meter = numeric_work.meter();
            let numeric_cancel = Cancel::new();
            assert!(matches!(
                builder
                    .source
                    .accepting_components(&mut numeric_meter, &numeric_cancel),
                Err(crate::exact_probabilistic::FairProductError::Product(
                    crate::exact_probabilistic::unbounded::UnboundedError::WorkLimit
                ))
            ));
            assert_eq!(
                numeric_work.consumed_work(),
                1,
                "original numeric outer visit precedes its borrowed membership comparison"
            );
            assert_eq!(
                work.consumed_work(),
                source_work,
                "numeric query has no fabricated source storage/meter scope"
            );
            let canceled_work = WorkScope::new(crate::timed_world::METER);
            let mut canceled_meter = canceled_work.meter();
            numeric_cancel.cancel(CancelCause::Deadline);
            numeric_cancel.cancel(CancelCause::Requested);
            assert!(matches!(
                builder
                    .source
                    .accepting_components(&mut canceled_meter, &numeric_cancel),
                Err(crate::exact_probabilistic::FairProductError::Product(
                    crate::exact_probabilistic::unbounded::UnboundedError::Cancelled(
                        CancelCause::Deadline
                    )
                ))
            ));
            assert_eq!(canceled_work.consumed_work(), 0);
            let remaining = limits.accounting.work_units - work.consumed_work();
            work.meter()
                .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(remaining)))
                .unwrap();
            assert!(
                matches!(builder.source.waiting_end_position(observed, &mut builder.admission),
                Err(Error::Document(ProbabilityDocumentError::Accounting(error))) if error.limit_kind == LimitKind::WorkUnits)
            );
            return;
        }

        let original_model = system
            .state_key(
                &builder.source.positions[root].model,
                IdentityLimits::default(),
            )
            .unwrap()
            .0;
        let removed: Vec<_> = builder
            .source
            .positions
            .iter()
            .map(|position| {
                let beyond = match position.geometry.region.places()[0] {
                    fsl_replay::ClockPlace::Integer(value) => value > 1,
                    fsl_replay::ClockPlace::Open { integer, .. } => integer >= 1,
                    fsl_replay::ClockPlace::Saturated => true,
                };
                system
                    .state_key(&position.model, IdentityLimits::default())
                    .unwrap()
                    .0
                    == original_model
                    && position.tail == DigitalTail::Running
                    && matches!(position.control, GeneralLongRunControl::Free { .. })
                    && beyond
            })
            .collect();
        assert!(
            removed.iter().any(|removed| *removed),
            "the native graph expanded accounting past A's sole legal instant1"
        );
        assert!(
            !builder.source.product.decided.is_empty(),
            "the native post at phase1/x1 is a real clock lock"
        );
        assert!(
            !builder.source.dead.is_empty(),
            "expired native virtual prefixes have no completed race"
        );
        let old_keys = builder
            .source
            .product
            .states
            .iter()
            .map(|state| state.model.clone())
            .collect::<Vec<_>>();
        let payloads = builder
            .source
            .positions
            .iter()
            .enumerate()
            .filter(|(index, _)| !removed[*index])
            .map(|(index, position)| {
                (
                    index,
                    Rc::clone(&position.model),
                    position.geometry.live.as_ptr(),
                    position.geometry.corner.as_ptr(),
                    builder.source.product.states[index].model.as_ptr(),
                    builder.source.product.labels[index].as_ptr(),
                    builder.source.enabled[index].as_ptr(),
                )
            })
            .collect::<Vec<_>>();
        assert!(builder
            .source
            .enabled
            .iter()
            .any(|enabled| !enabled.is_empty()));
        let edges = builder
            .source
            .product
            .edges
            .iter()
            .enumerate()
            .filter(|(_, edge)| !removed[edge.from.index()] && !removed[edge.to.index()])
            .map(|(index, edge)| (index, edge.clone()))
            .collect::<Vec<_>>();
        let initial = builder.source.product.initial.clone();
        let decided = builder.source.product.decided.clone();
        let observed = builder
            .source
            .observations
            .keys()
            .copied()
            .collect::<Vec<_>>();
        builder.qualify_free_prefixes().unwrap();
        let kept = old_keys
            .iter()
            .enumerate()
            .filter(|(index, _)| !removed[*index])
            .map(|(_, key)| key.clone())
            .collect::<Vec<_>>();
        assert_eq!(
            builder
                .source
                .product
                .states
                .iter()
                .map(|state| state.model.clone())
                .collect::<Vec<_>>(),
            kept
        );
        assert!(
            payloads
                .iter()
                .enumerate()
                .any(|(mapped, (old, ..))| mapped != *old),
            "fixture exercises nontrivial index mapping"
        );
        for (mapped, (_, model, live, corner, key, label, enabled)) in payloads.iter().enumerate() {
            let position = &builder.source.positions[mapped];
            assert!(Rc::ptr_eq(&position.model, model));
            assert_eq!(position.geometry.live.as_ptr(), *live);
            assert_eq!(position.geometry.corner.as_ptr(), *corner);
            assert_eq!(builder.source.product.states[mapped].model.as_ptr(), *key);
            assert_eq!(builder.source.product.labels[mapped].as_ptr(), *label);
            assert_eq!(builder.source.enabled[mapped].as_ptr(), *enabled);
        }
        let map = |old: ProbStateId| {
            ProbStateId(
                kept.iter()
                    .position(|key| key == &old_keys[old.index()])
                    .unwrap(),
            )
        };
        for ((_, _, actual), (_, _, old)) in builder.source.product.initial.iter().zip(&initial) {
            assert_eq!(*actual, map(*old));
        }
        assert_eq!(
            builder.source.product.decided,
            decided
                .iter()
                .filter(|(state, _)| !removed[state.index()])
                .map(|(state, verdict)| (map(*state), *verdict))
                .collect::<Vec<_>>()
        );
        assert!(
            builder.source.dead.is_empty(),
            "expired virtual dead ends do not become physical dead rows"
        );
        assert_eq!(builder.source.product.edges.len(), edges.len());
        for (actual, (_, old)) in builder.source.product.edges.iter().zip(&edges) {
            assert_eq!((actual.from, actual.to), (map(old.from), map(old.to)));
            assert!(crate::exact_probabilistic::unbounded::same_action(
                &actual.choice,
                &old.choice
            ));
            assert_eq!(actual.action, old.action);
            match (&actual.draw, &old.draw) {
                (Some(actual), Some(old)) => {
                    assert!(fsl_eval::simulation::model::same_values(actual, old))
                }
                (None, None) => {}
                _ => panic!("draw metadata was changed during a MOVE"),
            }
            assert_eq!(actual.probability, old.probability);
            assert_eq!(actual.elapsed, old.elapsed);
            assert!(fsl_eval::simulation::model::same_rewards(
                &actual.rewards,
                &old.rewards
            ));
        }
        let expected = edges
            .iter()
            .enumerate()
            .filter(|(_, (old, _))| observed.contains(old))
            .map(|(index, _)| index)
            .collect::<Vec<_>>();
        assert_eq!(
            builder
                .source
                .observations
                .keys()
                .copied()
                .collect::<Vec<_>>(),
            expected
        );
        assert!(edges.iter().enumerate().any(|(new, (old, _))| new != *old));
    }

    #[trace(
        "FR-196-AC-28",
        "FR-196-AC-29",
        "FR-196-AC-30",
        "FR-204-AC-45",
        "FSpec-FR-725-AC-16"
    )]
    #[test]
    fn free_retention_maps_real_expired_prefixes_and_moves_native_payloads() {
        exercise(0);
    }

    #[trace("FR-204-AC-45")]
    #[test]
    fn free_retention_concrete_buffers_preserve_original_first_work_storage_and_deadline() {
        for case in 1..=3 {
            exercise(case);
        }
    }

    #[trace(
        "FR-196-AC-15",
        "FR-196-AC-16",
        "FR-924-AC-10",
        "FR-204-AC-45",
        "FSpec-FR-725-AC-16"
    )]
    #[test]
    fn edge_index_waiting_and_numeric_queries_use_their_original_callers() {
        exercise(4);
    }
}
