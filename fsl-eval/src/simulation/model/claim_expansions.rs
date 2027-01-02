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
use std::sync::{Arc, Mutex, PoisonError};

use filament_exact::{length_amount, IntegerInterval, StorageBudget, StorageLease, ValueLimits};
use filament_semantic_value::bound::DomainKey;
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_semantics::model::intake::ModelPackageInput;
use fsl_semantics::model::observation::{DocumentProvision, DocumentRef, SelectedAnchor};
use ix_trace_rs::implements;

use super::{
    ModelCheckInput, ModelExpansion, ModelFinding, ModelSimState, ModelSystem, SubjectRunLimits,
};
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

/// The expansions one request keeps, one set for each [`ExpansionReader`]. The
/// request's documents are borrowed for as long as any holder of the set, so
/// their addresses stand for them.
#[derive(Clone)]
pub(super) struct ClaimExpansions<'a> {
    packages: &'a ModelPackageInput,
    snapshots: &'a DocumentProvision,
    /// `None` for a set handed to a certificate checker alone.
    engine: Option<Arc<ReaderExpansions>>,
    checker: Arc<ReaderExpansions>,
    preparation: Option<Arc<super::claim_preparation::SubjectPreparation>>,
}

/// A request's expansions as its certificate checkers hold them: those of
/// earlier checkers, with no way to an engine's. The default holds none, and
/// each checker then expands alone.
#[derive(Clone, Default)]
pub struct CheckerExpansions<'a>(Option<ClaimExpansions<'a>>);

/// Everything besides the package and the request's documents that an expansion
/// of a state reads. Two systems with equal subjects expand a state alike.
#[derive(PartialEq)]
struct ExpansionSubject {
    initial: Vec<DocumentRef>,
    universes: Vec<super::PopulationUniverse>,
    limits: SubjectRunLimits,
    session: filament_eval::SessionLimits,
    values: ValueLimits,
    identity: IdentityLimits,
    proof_ranges: Arc<BTreeMap<DomainKey, IntegerInterval>>,
}

/// The expansions of one [`ExpansionReader`], by subject.
struct ReaderExpansions {
    cache: StorageBudget,
    subjects: Mutex<Vec<Arc<Kept>>>,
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
    kept: Arc<Kept>,
    #[cfg(feature = "test-support")]
    reader: ExpansionReader,
}

/// How many expansions the sharing systems of this thread generated and how
/// many they read from an earlier claim's.
#[cfg(feature = "test-support")]
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct ExpansionCounts {
    /// Expansions the engines generated.
    pub engine_generated: u64,
    /// Expansions an engine read from an earlier engine.
    pub engine_read: u64,
    /// Expansions the certificate checkers generated.
    pub checker_generated: u64,
    /// Expansions a certificate checker read from an earlier checker.
    pub checker_read: u64,
}

#[cfg(feature = "test-support")]
thread_local! {
    static COUNTS: std::cell::Cell<ExpansionCounts> =
        const { std::cell::Cell::new(ExpansionCounts {
            engine_generated: 0,
            engine_read: 0,
            checker_generated: 0,
            checker_read: 0,
        }) };
}

/// This thread's counts since the last call.
#[cfg(feature = "test-support")]
pub fn take_expansion_counts() -> ExpansionCounts {
    COUNTS.take()
}

impl SharedExpansions {
    #[cfg(feature = "test-support")]
    fn count(&self, read: bool) {
        let mut counts = COUNTS.get();
        *match (self.reader, read) {
            (ExpansionReader::Engine, false) => &mut counts.engine_generated,
            (ExpansionReader::Engine, true) => &mut counts.engine_read,
            (ExpansionReader::CertificateChecker, false) => &mut counts.checker_generated,
            (ExpansionReader::CertificateChecker, true) => &mut counts.checker_read,
        } += 1;
        COUNTS.set(counts);
    }
}

impl<'a> ClaimExpansions<'a> {
    pub(super) fn new(packages: &'a ModelPackageInput, snapshots: &'a DocumentProvision) -> Self {
        Self {
            packages,
            snapshots,
            engine: Some(Arc::default()),
            checker: Arc::default(),
            preparation: Some(Arc::default()),
        }
    }

    fn of(&self, reader: ExpansionReader) -> Option<&Arc<ReaderExpansions>> {
        match reader {
            ExpansionReader::Engine => self.engine.as_ref(),
            ExpansionReader::CertificateChecker => Some(&self.checker),
        }
    }

    pub(super) fn preparation(
        &self,
        request: &super::ModelSimulationRequest<'_>,
    ) -> Option<&super::claim_preparation::SubjectPreparation> {
        if std::ptr::eq(self.packages, request.packages)
            && std::ptr::eq(self.snapshots, request.snapshots)
        {
            self.preparation.as_deref()
        } else {
            None
        }
    }
}

impl<'a> ModelCheckInput<'a> {
    /// Let systems built from this input and its clones over `packages` and
    /// `snapshots` reuse compatible root admission and keep expansions for
    /// each other. Checkers have their own admission and expansion custody.
    #[must_use]
    #[implements("FR-126-AC-36")]
    pub fn with_claim_expansions(
        mut self,
        packages: &'a ModelPackageInput,
        snapshots: &'a DocumentProvision,
    ) -> Self {
        self.claim_expansions = Some(ClaimExpansions::new(packages, snapshots));
        self
    }

    /// The part of this input's shared expansions a certificate checker holds.
    #[must_use]
    #[implements("FR-169-AC-20")]
    pub fn checker_expansions(&self) -> CheckerExpansions<'a> {
        CheckerExpansions(self.claim_expansions.clone().map(|claims| ClaimExpansions {
            engine: None,
            preparation: None,
            ..claims
        }))
    }

    /// This input, which a checker built from its own package, sharing the
    /// expansions of the request's other checkers.
    #[must_use]
    #[implements("FR-169-AC-20")]
    pub fn with_checker_expansions(mut self, expansions: CheckerExpansions<'a>) -> Self {
        self.claim_expansions = expansions.0;
        self
    }
}

impl ModelSystem<'_> {
    /// This system reading and adding to the expansions its request keeps for
    /// `reader` and this system's subject. A system over other documents than
    /// the request's, or one whose expansions are charged or observed one by
    /// one, keeps expanding on its own.
    #[must_use]
    #[implements("FR-126-AC-36")]
    pub fn sharing_expansions(mut self, reader: ExpansionReader, ctx: &EvalContext<'_>) -> Self {
        let Some(claims) = self.input.claim_expansions.as_ref().filter(|claims| {
            std::ptr::eq(claims.packages, self.worker_request.packages)
                && std::ptr::eq(claims.snapshots, self.worker_request.snapshots)
        }) else {
            return self;
        };
        let Some(expansions) = claims.of(reader).map(Arc::clone) else {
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
            initial: self.worker_request.initial.clone(),
            universes: self.worker_request.universes.clone(),
            limits: self.worker_request.limits,
            session: self.input.session_limits,
            values: *ctx.bounds().limits(),
            identity: self.identity,
            proof_ranges: Arc::clone(&self.proof_integer_ranges),
        };
        self.shared_expansions = Some(SharedExpansions {
            kept: expansions.kept_for(subject),
            #[cfg(feature = "test-support")]
            reader,
        });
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
        let Some(shared) = &self.shared_expansions else {
            return expand(ctx);
        };
        let key = match self.canonical_state_key_ref(state, ctx) {
            Ok(key) => key,
            Err(StateKeyError::Encoding(_)) => return expand(ctx),
            Err(StateKeyError::Stopped(stop)) => return Err(ExpansionFailure::Stopped(stop)),
            Err(StateKeyError::NotAStop(stop)) => return Err(ExpansionFailure::from_stop(stop.0)),
        };
        if let Some(found) = shared.kept.find(key, state.anchor()) {
            ctx.bounds().poll().map_err(ExpansionFailure::from_stop)?;
            #[cfg(feature = "test-support")]
            shared.count(true);
            return Ok(ModelExpansion::clone(&found));
        }
        #[cfg(feature = "test-support")]
        shared.count(false);
        let expanded = expand(ctx)?;
        shared.kept.keep(key, state.anchor(), &expanded);
        Ok(expanded)
    }
}

impl Default for ReaderExpansions {
    fn default() -> Self {
        Self {
            cache: StorageBudget::new(filament_exact::StorageClass::Cache, KEPT_BYTES),
            subjects: Mutex::default(),
        }
    }
}

impl ReaderExpansions {
    /// The expansions of `subject`, none yet when it is the first over it.
    fn kept_for(&self, subject: ExpansionSubject) -> Arc<Kept> {
        let mut subjects = self.subjects.lock().unwrap_or_else(PoisonError::into_inner);
        if let Some(kept) = subjects.iter().find(|kept| kept.subject == subject) {
            return Arc::clone(kept);
        }
        let kept = Arc::new(Kept {
            subject,
            cache: self.cache.clone(),
            states: Mutex::default(),
        });
        subjects.push(Arc::clone(&kept));
        kept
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

    /// A counter that `set(n)` writes: four successors in every state.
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
                parameters: vec![("n", level)],
                modifies: vec!["level"],
            }],
            body: "post Put using v on M::Counter::set { self.level = n }\n".to_owned(),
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

    #[test]
    #[trace("FR-125-AC-9", "FR-940-AC-61", "FR-169-AC-20")]
    fn root_admission_is_shared_only_within_the_original_request() {
        fn check(plain: ModelSystem<'_>) {
            use super::super::claim_preparation::{take_preparation_counts, PreparationCounts};

            let _ = take_preparation_counts();
            let mut request = plain.worker_request.clone();
            request.input = request
                .input
                .with_claim_expansions(request.packages, request.snapshots);
            let admit = |request| with_ctx(|ctx| ModelSystem::new(request, ctx));
            let first = admit(request.clone()).unwrap();
            let next = admit(request.clone()).unwrap();
            let first_root = initial(&first);
            let next_root = initial(&next);
            let members = |state: &ModelSimState| {
                state.state().populations.values().next().unwrap().clone()
            };
            assert!(Arc::ptr_eq(&members(&first_root), &members(&next_root)));
            assert!(first_root.admitted_by(&first.observation_owner));
            assert!(next_root.admitted_by(&next.observation_owner));
            assert!(!first_root.admitted_by(&next.observation_owner));
            assert!(first.c4_observation(&first_root).is_ok());
            assert!(first.c4_observation(&next_root).is_err());
            assert!(next.c4_observation(&first_root).is_err());

            with_ctx(|ctx| {
                let layout = first.native_packed_layout(ctx).unwrap().unwrap();
                let next_layout = next.native_packed_layout(ctx).unwrap().unwrap();
                assert_ne!(layout, next_layout, "each layout has its own row authority");
                let facts = next.prepared_model_facts.as_ref().unwrap();
                let references = facts
                    .layout_references(ctx.bounds(), ctx.builder(), || {
                        panic!("the original packed reference catalog was retained")
                    })
                    .unwrap()
                    .unwrap();
                assert_eq!(references.values().map(Vec::len).sum::<usize>(), 1);
            });

            let declared = &first.populations()[0].member_types[0];
            let parameter = first.model.type_identity(declared).unwrap();
            let over = filament_exact::ValueType::Reference(parameter);
            let bindings = |system: &ModelSystem<'_>| {
                with_ctx(|ctx| system.instances(&over, ctx.bounds(), ctx.builder())).unwrap()
            };
            let original = bindings(&first);
            assert_eq!(original.len(), 1);
            assert_eq!(bindings(&next), original);
            assert_eq!(
                take_preparation_counts(),
                PreparationCounts {
                    root_sets_admitted: 1,
                    root_sets_reused: 1,
                    bindings_enumerated: 1,
                    bindings_reused: 1,
                }
            );

            let mut checker_request = request.clone();
            checker_request.input = plain
                .input()
                .clone()
                .with_checker_expansions(request.input.checker_expansions());
            let checker = admit(checker_request).unwrap();
            assert!(!Arc::ptr_eq(&members(&first_root), &members(&initial(&checker))));

            request.limits.observation.document_bytes -= 1;
            let other = admit(request.clone()).unwrap();
            let other_hit = admit(request.clone()).unwrap();
            let other_members = members(&initial(&other));
            assert!(!Arc::ptr_eq(&members(&first_root), &other_members));
            assert!(Arc::ptr_eq(&other_members, &members(&initial(&other_hit))));

            request.limits.observation.document_bytes = 1;
            assert!(admit(request).is_err());
        }

        let world = counter();
        check(world.system());
        world.with_package_system(check);
    }

    #[test]
    #[trace("FR-125-AC-13", "FR-940-AC-61")]
    fn suppressed_reference_admission_cannot_seed_a_later_claim() {
        use super::super::claim_preparation::{AdmittedRoots, SubjectPreparation};

        let world = counter();
        let system = world.system();
        let request = &system.worker_request;
        let normalized = request.input.normalized_models().unwrap();
        let preparation = SubjectPreparation::default();
        let visits = Cell::new(0);
        for reusable in [false, true, true] {
            with_ctx(|ctx| {
                preparation.get_or_admit(
                    request,
                    &request.input,
                    normalized,
                    &[],
                    ctx.bounds(),
                    ctx.builder(),
                    || {
                        visits.set(visits.get() + 1);
                        Ok(AdmittedRoots {
                            populations: Vec::new(),
                            universes: BTreeMap::new(),
                            initial: Vec::new(),
                            admitted_types: BTreeMap::new(),
                            split_identities: BTreeMap::new(),
                            reference_bindings: Default::default(),
                            facts: None,
                            reusable,
                        })
                    },
                )
            })
            .unwrap();
        }
        assert_eq!(visits.get(), 2);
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
        let request = &plain.worker_request;
        let shared = input
            .clone()
            .with_claim_expansions(request.packages, request.snapshots);
        let checked = input
            .clone()
            .with_checker_expansions(shared.checker_expansions());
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
            (&checked, checker, 100, true),
            (&checked, checker, 100, false),
            (&checked, engine, 100, true),
            (&shared, engine, 101, true),
            (&shared, engine, 101, false),
            (&shared, engine, 100, false),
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
