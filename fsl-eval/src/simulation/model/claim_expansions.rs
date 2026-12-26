// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-126 "Expansions shared by claims": the state expansions one request
//! keeps for its later claims. The claims of a request usually read one model
//! from one initial state, and each builds its own [`ModelSystem`]; without
//! this, each claim expands every reachable state again.
//!
//! The engine and the certificate checker keep separate expansions. The
//! checker reads only what a checker's own system generated, so an engine's
//! wrong successor cannot reach it.

use std::collections::BTreeMap;
use std::sync::{Arc, Mutex, OnceLock, PoisonError};

use filament_exact::{length_amount, IntegerInterval, StorageBudget, StorageLease, ValueLimits};
use filament_semantic_value::bound::DomainKey;
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_semantics::model::observation::{DocumentRef, SelectedAnchor};
use ix_trace_rs::implements;

use super::{ModelExpansion, ModelFinding, ModelSimState, ModelSystem, SubjectRunLimits};
use crate::context::EvalContext;
use crate::simulation::expansion::ExpansionFailure;
use crate::simulation::{StateKey, StateKeyError, StateKeyMap};

/// The bytes one reader's kept expansions may hold. A state past the bound is
/// expanded by each claim.
const KEPT_BYTES: u64 = 64 * 1024 * 1024;

/// Which part of an analysis a system expands for.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ExpansionReader {
    /// An engine searching for a verdict.
    Engine,
    /// A certificate checker, which shares nothing with an engine.
    CertificateChecker,
}

/// The expansions one request keeps, one set for each [`ExpansionReader`].
#[derive(Default)]
pub(super) struct ClaimExpansions {
    engine: OnceLock<Kept>,
    checker: OnceLock<Kept>,
}

/// Everything besides the package that an expansion of a state reads. Two
/// systems with equal subjects expand a state alike.
#[derive(PartialEq)]
struct ExpansionSubject {
    packages: usize,
    snapshots: usize,
    initial: Vec<DocumentRef>,
    universes: Vec<super::PopulationUniverse>,
    limits: SubjectRunLimits,
    session: filament_eval::SessionLimits,
    values: ValueLimits,
    identity: IdentityLimits,
    proof_ranges: Arc<BTreeMap<DomainKey, IntegerInterval>>,
}

struct Kept {
    subject: ExpansionSubject,
    cache: StorageBudget,
    states: Mutex<KeptStates>,
}

#[derive(Default)]
struct KeptStates {
    by_key: StateKeyMap<Vec<(Option<SelectedAnchor>, Arc<ModelExpansion>)>>,
    /// The bytes of `by_key`, released with it.
    lease: Option<StorageLease>,
}

/// One system's use of its request's kept expansions.
pub(super) struct SharedExpansions {
    claims: Arc<ClaimExpansions>,
    reader: ExpansionReader,
}

impl ClaimExpansions {
    fn slot(&self, reader: ExpansionReader) -> &OnceLock<Kept> {
        match reader {
            ExpansionReader::Engine => &self.engine,
            ExpansionReader::CertificateChecker => &self.checker,
        }
    }
}

impl ModelSystem<'_> {
    /// This system reading and adding to the expansions its request keeps for
    /// `reader`. A system over another subject than the first of that reader,
    /// or one whose expansions are charged or observed one by one, keeps
    /// expanding on its own.
    #[must_use]
    #[implements("FR-126-AC-36")]
    pub fn sharing_expansions(mut self, reader: ExpansionReader, ctx: &EvalContext<'_>) -> Self {
        let Some(claims) = self.input.claim_expansions.clone() else {
            return self;
        };
        #[cfg(feature = "engine-probe")]
        if self.input.work_observer.is_some() {
            return self;
        }
        if self.diagnostic_budget.is_some()
            || self.replay_denial.is_some()
            || self.probability_worker
            || !self.clock_size_places.is_empty()
        {
            return self;
        }
        let subject = ExpansionSubject {
            packages: std::ptr::from_ref(self.worker_request.packages).addr(),
            snapshots: std::ptr::from_ref(self.worker_request.snapshots).addr(),
            initial: self.worker_request.initial.clone(),
            universes: self.worker_request.universes.clone(),
            limits: self.worker_request.limits,
            session: self.input.session_limits,
            values: *ctx.bounds().limits(),
            identity: self.identity,
            proof_ranges: Arc::clone(&self.proof_integer_ranges),
        };
        let slot = claims.slot(reader);
        if let Some(kept) = slot.get() {
            if kept.subject != subject {
                return self;
            }
        } else {
            let kept = Kept {
                subject,
                cache: StorageBudget::new(filament_exact::StorageClass::Cache, KEPT_BYTES),
                states: Mutex::default(),
            };
            // Another system set the slot first: this one expands alone.
            if slot.set(kept).is_err() {
                return self;
            }
        }
        self.shared_expansions = Some(SharedExpansions { claims, reader });
        self
    }

    /// `expand`'s expansion of `state`, or the one an earlier claim's system
    /// kept for its key and anchor.
    ///
    /// # Errors
    ///
    /// The stop of `expand`, or of a cancelled context. No stop is kept.
    #[implements("FR-126-AC-36")]
    pub(super) fn expansion_kept(
        &self,
        state: &ModelSimState,
        ctx: &mut EvalContext<'_>,
        expand: impl FnOnce(&mut EvalContext<'_>) -> Result<ModelExpansion, ExpansionFailure>,
    ) -> Result<ModelExpansion, ExpansionFailure> {
        let Some(kept) = self
            .shared_expansions
            .as_ref()
            .and_then(|shared| shared.claims.slot(shared.reader).get())
        else {
            return expand(ctx);
        };
        let key = match self.canonical_state_key_ref(state, ctx) {
            Ok(key) => key,
            Err(StateKeyError::Encoding(_)) => return expand(ctx),
            Err(StateKeyError::Stopped(stop)) => return Err(ExpansionFailure::Stopped(stop)),
            Err(StateKeyError::NotAStop(stop)) => return Err(ExpansionFailure::from_stop(stop.0)),
        };
        if let Some(found) = kept.find(key, state.anchor()) {
            ctx.bounds().poll().map_err(ExpansionFailure::from_stop)?;
            return Ok(ModelExpansion::clone(&found));
        }
        let expanded = expand(ctx)?;
        kept.keep(key, state.anchor(), &expanded);
        Ok(expanded)
    }
}

impl Kept {
    fn find(&self, key: &StateKey, anchor: Option<&SelectedAnchor>) -> Option<Arc<ModelExpansion>> {
        let states = self.states.lock().unwrap_or_else(PoisonError::into_inner);
        let (_, found) = states
            .by_key
            .get(key)?
            .iter()
            .find(|(held, _)| held.as_ref() == anchor)?;
        Some(Arc::clone(found))
    }

    /// Keep `expanded` when it is a fact of the state and there is room for
    /// it. A finding with no verdict may name a stop of this claim's run.
    fn keep(&self, key: &StateKey, anchor: Option<&SelectedAnchor>, expanded: &ModelExpansion) {
        let settled = expanded
            .findings
            .iter()
            .all(|finding| matches!(finding, ModelFinding::InvariantViolated { .. }));
        if !settled {
            return;
        }
        // A successor holds its state, its key once written and its transition.
        let bytes = length_amount(key.as_bytes().len())
            .saturating_mul(2)
            .saturating_add(1024)
            .saturating_mul(
                length_amount(expanded.successors.len())
                    .saturating_add(length_amount(expanded.findings.len()))
                    .saturating_add(1),
            );
        let Ok(lease) = self.cache.reserve(bytes) else {
            return;
        };
        let mut states = self.states.lock().unwrap_or_else(PoisonError::into_inner);
        let admitted = match states.lease.as_mut() {
            Some(held) => held.merge(lease).is_ok(),
            None => {
                states.lease = Some(lease);
                true
            }
        };
        if !admitted {
            return;
        }
        let entry = (anchor.cloned(), Arc::new(expanded.clone()));
        if let Some(anchors) = states.by_key.get_mut(key) {
            anchors.push(entry);
        } else {
            states.by_key.insert(key.clone(), vec![entry]);
        }
    }
}

#[cfg(test)]
mod tests {
    use std::cell::Cell;

    use ix_trace_rs::trace;
    use serde_json::json;

    use super::*;
    use crate::simulation::sampled::world::{initial, Model, Operation, World};
    use crate::simulation::test_route::with_ctx;
    use crate::simulation::TransitionSystem;

    /// A counter that `set(to)` writes: four successors in every state.
    fn counter() -> World {
        const NAME: &str = "test/counter";
        let level = format!("ix://{NAME}/Level");
        World::new(&Model {
            package: NAME,
            object: "Counter",
            population: "counters",
            key: "c1",
            integers: vec![("Level", 0, 3)],
            fields: vec![("level", level.clone())],
            operations: vec![Operation {
                name: "set",
                parameters: vec![("to", level)],
                modifies: vec!["level"],
            }],
            body: "post Put using v on M::Counter::set { self.level = to }\n".to_owned(),
            initial: json!({"level": {"integer": "0"}}),
        })
    }

    /// Whether `system` asks for its initial state's expansion to be generated,
    /// which `plain` then does, and that expansion's successor keys.
    fn expands(system: &ModelSystem<'_>, plain: &ModelSystem<'_>) -> (bool, Vec<StateKey>) {
        let generated = Cell::new(false);
        let state = initial(system);
        let expansion = with_ctx(|ctx| {
            system.expansion_kept(&state, ctx, |ctx| {
                generated.set(true);
                super::super::walk::expand_state(plain, &state, None, ctx)
            })
        })
        .expect("the counter expands");
        let keys = expansion
            .successors
            .iter()
            .map(|(_, next)| {
                with_ctx(|ctx| system.canonical_state_key(next, ctx)).expect("a bounded key")
            })
            .collect();
        (generated.get(), keys)
    }

    /// FR-126-AC-36, FR-169-AC-20: a later claim's engine reads the expansion
    /// an earlier claim's engine generated. A checker, and an engine under
    /// another candidate limit, generate their own.
    #[trace("FR-126-AC-36", "FR-169-AC-20")]
    #[test]
    fn claims_share_an_engines_expansions_and_no_checker_reads_them() {
        let world = counter();
        let plain = world.system();
        let input = plain.input().clone();
        let shared = input.clone().with_claim_expansions();
        let system = |input, reader, max_candidates| {
            let system = world
                .admit_input(input, max_candidates)
                .expect("the counter admits");
            with_ctx(|ctx| system.sharing_expansions(reader, ctx))
        };
        let engine = ExpansionReader::Engine;
        let checker = ExpansionReader::CertificateChecker;

        let (generated, keys) = expands(&system(shared.clone(), engine, 100), &plain);
        assert!(generated);
        assert_eq!(keys.len(), 4);
        for (input, reader, max_candidates, generates) in [
            (&shared, engine, 100, false),
            (&shared, checker, 100, true),
            (&shared, checker, 100, false),
            (&shared, engine, 101, true),
            (&input, engine, 100, true),
        ] {
            let found = expands(&system(input.clone(), reader, max_candidates), &plain);
            assert_eq!(
                found,
                (generates, keys.clone()),
                "{reader:?} {max_candidates}"
            );
        }
    }
}
