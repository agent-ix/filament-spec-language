// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-126 Inputs and FR-338 Inputs: the item an EN-1 run decides and the
//! core's closure checker checks, and the canonical safety translation of
//! each of its instances (ADR-018 LA-2).
//!
//! A TP-1 clause binds one instance per key of each population of the
//! subject that admits its `over` type, derived from the subject's universes
//! at request time (FR-125 Instancing). Each instance has its own
//! translation, under a key context that binds the typed reference of its
//! key: two admitting populations that hold the same key give two instances
//! with one key context. The deadlock-freedom and race-freedom items have one
//! instance with the binding `[]`.
//!
//! A clause's key contexts name its identity, which the item does not carry:
//! [`ClauseIdentity::resolve`] reads it from the request's package
//! (FR-337-AC-5), so no caller names an occurrence or an `over` node.

use filament_checked::model::protocol::ProtocolNodeId;
use filament_checked::model::state_clause::CheckedStateClause;
use filament_checked::model::temporal::Activation;
use filament_checked::model::temporal::CheckedTemporalClause;
use filament_exact::ValueType;
use filament_semantic_value::catalog::CatalogCode;
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::fairness::PropertyForm;
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::automaton::{
    closure_shape, invariant_atom, is_safety_translated, translate, translate_counted,
    AutomatonError, AutomatonKind, BoundedTranslation, BuchiStates, ContextBinding, NotTranslated,
    PropertyAutomaton, SafetyStates, SafetyTranslation, StateContext, SubjectKind,
    TranslationRefusal, MAX_ATOMS,
};
use fsl_eval::model_subject::{ModelInstance, ModelLetters, ModelSubject};
use fsl_eval::simulation::model::ModelSystem;
use fsl_eval::simulation::NotSimulated;
use ix_trace_rs::implements;

use crate::limits::model_check_limits::ModelCheckLimits;
use crate::model_check::identity::{ClauseIdentity, ClauseRootRefusal, ProvidePackage};

/// What an EN-1 run decides (FR-126 Inputs) and a certificate request
/// checks (FR-338 Inputs).
#[derive(Clone, Copy)]
pub enum ModelCheckItem<'a> {
    /// An authored clause with its property form, its atoms read through
    /// `letters`.
    Clause {
        /// The checked clause.
        clause: &'a CheckedTemporalClause,
        /// The seam to the one clause evaluator for its `holds` atoms.
        letters: &'a dyn ModelLetters,
    },
    /// FR-124's derived deadlock-freedom item.
    DeadlockFreedom,
    /// FR-224's derived race-freedom item, `always holds(not raced)`, over a
    /// protocol subject with a weak `parallel`.
    RaceFreedom,
    /// FR-951's invariant item: the `invariant` state clause `clause` holds
    /// at every reachable state of a model subject.
    Invariant {
        /// The `invariant` state clause, by name and claim occurrence.
        clause: InvariantClause<'a>,
    },
    /// FR-730's invariant obligation for one checked protocol repeat.
    LoopInvariant {
        /// The checked repeat node.
        repeat: ProtocolNodeId,
    },
    /// FR-730's termination obligation for one checked protocol repeat.
    LoopTermination {
        /// The checked repeat node.
        repeat: ProtocolNodeId,
    },
}

/// The item a check entry checks (FR-338 Inputs, FR-1051 "No producer
/// objects"): [`ModelCheckItem`] without letters or names. A clause or an
/// invariant is named by its claim occurrence alone; the checker reads the
/// clause, builds its letters and reads the invariant's name from the
/// checked package with its own code.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[implements("FR-1051-AC-4")]
pub enum CheckItemData<C, N, O> {
    /// An authored temporal clause, by its `claim` occurrence.
    Clause {
        /// The clause node's `claim` occurrence.
        claim: C,
    },
    /// FR-124's derived deadlock-freedom item.
    DeadlockFreedom,
    /// FR-224's derived race-freedom item.
    RaceFreedom,
    /// FR-951's invariant item, by the invariant's node and `claim`
    /// occurrence.
    Invariant {
        /// The `invariant` state clause's `state_clause` node.
        node: N,
        /// The declaration's `claim` occurrence of the node.
        claim: O,
    },
    /// FR-730's invariant obligation for one checked protocol repeat.
    LoopInvariant {
        /// The checked repeat node.
        repeat: ProtocolNodeId,
    },
    /// FR-730's termination obligation for one checked protocol repeat.
    LoopTermination {
        /// The checked repeat node.
        repeat: ProtocolNodeId,
    },
}

/// A model certificate request's borrowed item identity.
pub type CheckItem<'a> = CheckItemData<
    &'a filament_semantic_value::provenance::OccurrenceKey,
    &'a filament_exact::NodeKey,
    &'a filament_exact::Origin,
>;

/// A protocol certificate request's owned item identity.
pub type OwnedCheckItem = CheckItemData<
    filament_semantic_value::provenance::OccurrenceKey,
    filament_exact::NodeKey,
    filament_exact::Origin,
>;

impl CheckItem<'_> {
    /// Retain the same identity without borrowing its caller's claim storage.
    pub fn into_owned(self) -> OwnedCheckItem {
        match self {
            Self::Clause { claim } => OwnedCheckItem::Clause {
                claim: claim.clone(),
            },
            Self::Invariant { node, claim } => OwnedCheckItem::Invariant {
                node: node.clone(),
                claim: claim.clone(),
            },
            Self::DeadlockFreedom => OwnedCheckItem::DeadlockFreedom,
            Self::RaceFreedom => OwnedCheckItem::RaceFreedom,
            Self::LoopInvariant { repeat } => OwnedCheckItem::LoopInvariant { repeat },
            Self::LoopTermination { repeat } => OwnedCheckItem::LoopTermination { repeat },
        }
    }
}

impl OwnedCheckItem {
    /// Borrow the identity's stored members.
    pub fn as_ref(&self) -> CheckItem<'_> {
        match self {
            Self::Clause { claim } => CheckItem::Clause { claim },
            Self::Invariant { node, claim } => CheckItem::Invariant { node, claim },
            Self::DeadlockFreedom => CheckItem::DeadlockFreedom,
            Self::RaceFreedom => CheckItem::RaceFreedom,
            Self::LoopInvariant { repeat } => CheckItem::LoopInvariant { repeat: *repeat },
            Self::LoopTermination { repeat } => CheckItem::LoopTermination { repeat: *repeat },
        }
    }
}

/// The `invariant` state clause an invariant item decides (FR-951): its
/// declared name, which keys its evaluation, and its node and `claim`
/// occurrence, which key the proof's key-context root. The source route
/// reads them from its checked clause, the package route from the clause's
/// `claim_names` row (FR-940).
#[derive(Clone, Copy, Debug)]
pub struct InvariantClause<'a> {
    /// The declared name.
    pub name: &'a str,
    /// The clause's `state_clause` node.
    pub node: &'a filament_exact::NodeKey,
    /// The declaration's `claim` occurrence of the node.
    pub claim: &'a filament_exact::Origin,
}

impl<'a> InvariantClause<'a> {
    /// The source route's invariant clause.
    pub fn of(clause: &'a CheckedStateClause) -> Self {
        Self {
            name: clause.name(),
            node: clause.identity(),
            claim: clause.claim(),
        }
    }
}

/// One instance of an item: the bound population key, `None` for the
/// deadlock-freedom item, and the translation under its context.
#[derive(Debug)]
pub struct Instance {
    /// The population key the instance binds.
    pub binding: Option<ModelInstance>,
    /// The instance's canonical translation.
    pub translation: Translation,
}

/// The canonical translation of one instance (FR-338): a safety item's, a
/// bounded clause's, or a safety monitor's.
#[derive(Debug)]
pub enum Translation {
    /// A TP-1 clause or the deadlock-freedom item.
    Safety(SafetyTranslation),
    /// A TP-3 clause over an ordinary subject whose product states are the
    /// bad-prefix monitor's `["safety", branches]` keys: obligations, past
    /// memory, interval windows and acceptance membership.
    Monitored(SafetyStates),
    /// A bounded `eventually[0,u]` or `always[0,u]` clause on origin (TP-2).
    Bounded(BoundedTranslation),
    /// A TP-4 liveness clause, built only for the closure checker.
    Liveness(Box<LivenessTranslation>),
}

/// The TP-4 engine automaton and its FR-338 state-key context.
#[derive(Debug)]
pub struct LivenessTranslation {
    #[expect(
        dead_code,
        reason = "TP-4 translation is fallible and charged before retention; this owned field preserves the public derived Debug."
    )]
    pub(crate) automaton: PropertyAutomaton,
    pub(crate) keys: BuchiStates,
}

impl LivenessTranslation {
    /// The key context of the instance's automaton states: it gives the
    /// canonical key of the structural state (`PropertyAutomaton::buchi_state`)
    /// of any automaton over the same clause.
    pub const fn keys(&self) -> &BuchiStates {
        &self.keys
    }
}

impl Translation {
    /// Whether `octets` are a key of this translation's context, admitted
    /// before the key is used for membership.
    pub fn admits(&self, octets: &[u8]) -> bool {
        self.admit(octets).is_ok()
    }

    /// Admit a key while preserving canonical resource failures.
    #[implements("FR-259-AC-7")]
    pub fn admit(&self, octets: &[u8]) -> Result<(), fsl_eval::automaton::KeyRefusal> {
        match self {
            Self::Safety(translation) => translation.admit(octets).map(|_| ()),
            Self::Monitored(states) => states.admit(octets).map(|_| ()),
            Self::Bounded(translation) => translation.admit(octets).map(|_| ()),
            Self::Liveness(translation) => translation.keys.admit(octets).map(|_| ()),
        }
    }
}

/// The TP-4 request of a closure check: the subject's key algebra and the
/// automaton state bound.
#[derive(Clone, Copy)]
struct Tp4 {
    subject_kind: SubjectKind,
    max_automaton_states: u64,
}

/// Why an item has no canonical translation.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum ItemRefusal {
    /// The clause is neither a TP-1 `always holds(A)` under infinite-trace
    /// nor a bounded single-interval clause with a canonical translation.
    #[error(transparent)]
    Translation(#[from] TranslationRefusal),
    /// The clause binds more instances than one letter holds atoms.
    #[error("the clause binds {count} instances; a letter holds at most {max}")]
    TooManyBindings {
        /// The number of instances.
        count: usize,
        /// The atoms one letter holds.
        max: usize,
    },
    /// The package gives the clause no root (`clause-root-unresolved`).
    #[error(transparent)]
    ClauseRoot(#[from] ClauseRootRefusal),
    /// The deadlock-freedom item's context did not encode.
    #[error("the deadlock-freedom context does not encode")]
    DeadlockContext,
    /// The race-freedom item's context did not encode.
    #[error("the race-freedom context does not encode")]
    RaceContext,
    /// The invariant item's context did not encode.
    #[error("the invariant context does not encode")]
    InvariantContext,
    /// A loop-proof item was sent to a model subject.
    #[error("a loop-proof item is decided over a protocol subject only")]
    LoopProofOverModel,
    /// A protocol loop-proof item's context did not encode.
    #[error("the protocol loop-proof context does not encode")]
    LoopProofContext,
    /// FR-125: a population that admits the `over` type has no universe
    /// (`RequiresBound`), or that check could not classify it.
    #[error("the clause's instances are not finite: {0:?}")]
    Unbounded(NotSimulated),
    /// An invariant of the subject broke.
    #[error("instancing broke invariant {0:?}")]
    Fault(InternalFault),
    /// The kernel reported a non-stop fault during bounded instancing.
    #[error("instancing kernel fault: {0}")]
    KernelFault(CatalogCode),
    /// Native allocation refused the requested instancing buffer.
    #[error("instancing allocation failed for {requested_bytes} bytes")]
    Allocation { requested_bytes: usize },
    /// The requested TP-4 property automaton could not be materialized.
    #[error(transparent)]
    Automaton(#[from] AutomatonError),
    /// The route's bounds stopped instancing: a stop is the caller's, never a
    /// refusal of the item.
    #[error("instancing stopped")]
    Stopped(fsl_foundation::stop_record::StopRecord),
}

/// Original admitted owners used to translate item instances.
pub struct ModelCheckInstanceContext<'call, 'subject, 'system> {
    /// The admitted subject whose package resolves the clause identity.
    pub subject: &'call ModelSubject<'subject>,
    /// The admitted model system whose universes supply instances.
    pub system: &'call ModelSystem<'system>,
    /// The caller's existing temporal clock selections.
    pub temporal_clock_selections: &'call [fsl_package_base::TemporalClockSelection],
    /// The route's bounds, whose cancellation handle stops the run.
    pub bounds: &'call filament_exact::Bounds,
    /// The route's storage budget.
    pub storage: &'call filament_exact::StorageBudget,
}

impl ModelCheckItem<'_> {
    /// Each instance of the item with its translation, in FR-125's
    /// canonical instance order, derived from `system`'s universes. A
    /// clause's identity is resolved from `subject`'s package; `system` is
    /// `subject`'s admitted model system.
    ///
    /// # Errors
    ///
    /// [`ItemRefusal`] when an admitting population has no universe, the
    /// package gives the clause no root, or the item has no canonical
    /// translation.
    pub fn instances(
        &self,
        provide: ProvidePackage,
        subject: &ModelSubject<'_>,
        system: &ModelSystem<'_>,
        temporal_clock_selections: &[fsl_package_base::TemporalClockSelection],
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Vec<Instance>, ItemRefusal> {
        self.build_instances(
            provide,
            ModelCheckInstanceContext {
                subject,
                system,
                temporal_clock_selections,
                bounds,
                storage,
            },
            None,
            IdentityLimits::default(),
        )
    }

    /// Instances whose TP-4 liveness clauses carry a subject-specific key
    /// algebra of `subject_kind` and an automaton of at most
    /// `max_automaton_states` states: the closure checker's, and the key
    /// contexts EN-1 writes a component certificate's product states in
    /// (FR-339).
    ///
    /// # Errors
    ///
    /// [`ItemRefusal`] as [`Self::instances`] returns it.
    pub fn instances_for(
        &self,
        provide: ProvidePackage,
        context: ModelCheckInstanceContext<'_, '_, '_>,
        subject_kind: SubjectKind,
        max_automaton_states: u64,
    ) -> Result<Vec<Instance>, ItemRefusal> {
        self.instances_for_with_limits(
            provide,
            context,
            subject_kind,
            &ModelCheckLimits {
                max_automaton_states,
                ..Default::default()
            },
        )
    }

    /// Instance translations using the caller canonical identity allowance.
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    pub fn instances_for_with_limits(
        &self,
        provide: ProvidePackage,
        context: ModelCheckInstanceContext<'_, '_, '_>,
        subject_kind: SubjectKind,
        limits: &ModelCheckLimits,
    ) -> Result<Vec<Instance>, ItemRefusal> {
        self.build_instances(
            provide,
            context,
            Some(Tp4 {
                subject_kind,
                max_automaton_states: limits.max_automaton_states,
            }),
            limits.identity,
        )
    }

    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    fn build_instances(
        &self,
        provide: ProvidePackage,
        context: ModelCheckInstanceContext<'_, '_, '_>,
        tp4: Option<Tp4>,
        identity: IdentityLimits,
    ) -> Result<Vec<Instance>, ItemRefusal> {
        let ModelCheckInstanceContext {
            subject,
            system,
            temporal_clock_selections,
            bounds,
            storage,
        } = context;
        match self {
            Self::DeadlockFreedom => Ok(vec![Instance {
                binding: None,
                translation: Translation::Safety(
                    SafetyTranslation::deadlock_freedom_with_limits(identity).map_err(|error| {
                        ItemRefusal::Translation(TranslationRefusal::Key(error))
                    })?,
                ),
            }]),
            Self::RaceFreedom => Ok(vec![Instance {
                binding: None,
                translation: Translation::Safety(
                    SafetyTranslation::race_freedom_with_limits(identity).map_err(|error| {
                        ItemRefusal::Translation(TranslationRefusal::Key(error))
                    })?,
                ),
            }]),
            Self::Invariant { clause } => {
                // The source route checks the root against its own checked
                // clauses; the package route's root is the clause's
                // `claim_names` row, which only an invariant row selects
                // (FR-940).
                let occurrence = match subject.simulation.source_package() {
                    Some(package) => invariant_root(package, *clause)?,
                    None => filament_semantic_value::provenance::OccurrenceKey::new(
                        clause.node.clone(),
                        clause.claim.clone(),
                    ),
                };
                Ok(vec![Instance {
                    binding: None,
                    translation: Translation::Safety(
                        SafetyTranslation::state_invariant_with_limits(occurrence, identity)
                            .map_err(|error| {
                                ItemRefusal::Translation(TranslationRefusal::Key(error))
                            })?,
                    ),
                }])
            }
            Self::LoopInvariant { repeat } if tp4.is_some() => Ok(vec![Instance {
                binding: None,
                translation: Translation::Safety(
                    SafetyTranslation::loop_invariant_with_limits(*repeat, identity).map_err(
                        |error| ItemRefusal::Translation(TranslationRefusal::Key(error)),
                    )?,
                ),
            }]),
            Self::LoopTermination { repeat } if tp4.is_some() => Ok(vec![Instance {
                binding: None,
                translation: Translation::Safety(
                    SafetyTranslation::loop_termination_with_limits(*repeat, identity).map_err(
                        |error| ItemRefusal::Translation(TranslationRefusal::Key(error)),
                    )?,
                ),
            }]),
            Self::LoopInvariant { .. } | Self::LoopTermination { .. } => {
                Err(ItemRefusal::LoopProofOverModel)
            }
            Self::Clause { clause, letters } => {
                // The source route reads the clause's identity from its own
                // emission, the package route from its admitted bytes (FR-940).
                let clause_identity = match (
                    subject.simulation.source_package(),
                    subject.simulation.admitted_package(),
                ) {
                    (Some(package), _) => ClauseIdentity::resolve_for_run(
                        provide,
                        &subject.simulation,
                        package,
                        clause,
                        temporal_clock_selections,
                        bounds,
                        storage,
                    )?,
                    (None, Some(admitted)) => ClauseIdentity::of_admitted(
                        &fsl_package_read::BarePackage::new(admitted),
                        clause,
                        bounds,
                        storage,
                    )?,
                    (None, None) => {
                        return Err(ItemRefusal::Fault(InternalFault::new(
                            "model-check-item",
                            "the-item-reads-a-package",
                        )))
                    }
                };
                let over = &clause.over().1;
                let evaluator_clause = clause;
                // FR-125: the one derive of the claim's instances. A claim
                // with none lists none here; the engine settles the typed
                // empty case (`NoInitialState`, `NoInstance`) itself.
                let bindings = system
                    .claim_bindings(over, bounds, storage)
                    .map_err(ItemRefusal::unbounded)?
                    .into_instances();
                if bindings.len() > MAX_ATOMS {
                    return Err(ItemRefusal::TooManyBindings {
                        count: bindings.len(),
                        max: MAX_ATOMS,
                    });
                }
                bindings
                    .into_iter()
                    .map(|instance| {
                        let binding = match (clause_identity.over(), over) {
                            (Some(parameter), ValueType::Reference(object_type)) => {
                                system
                                    .bound_reference(
                                        object_type.clone(),
                                        &instance,
                                        bounds,
                                        storage,
                                    )?
                                    .map_err(ItemRefusal::Fault)?;
                                vec![ContextBinding::instance(parameter, instance.key.clone())]
                            }
                            _ => Vec::new(),
                        };
                        let context = StateContext::clause(
                            evaluator_clause,
                            clause_identity.occurrence().clone(),
                            binding,
                        );
                        let capture_reads = letters.captured_reads();
                        let translation = if !capture_reads.is_empty() {
                            let capture_nodes = capture_reads
                                .iter()
                                .map(|index| {
                                    clause_identity
                                        .captures()
                                        .get(*index)
                                        .and_then(Clone::clone)
                                        .ok_or(ItemRefusal::Fault(InternalFault::new(
                                            "model-check-item",
                                            "a-read-capture-has-a-parameter-node",
                                        )))
                                })
                                .collect::<Result<Vec<_>, _>>()?;
                            Translation::Monitored(
                                SafetyStates::clause_with_limits(
                                    evaluator_clause,
                                    &context,
                                    tp4.map_or(SubjectKind::Ordinary, |tp4| tp4.subject_kind),
                                    identity,
                                )?
                                .with_capture_nodes(capture_nodes),
                            )
                        } else if closure_shape(evaluator_clause).is_some() {
                            // FR-338: a protocol subject's steps do not all
                            // count, so its bounded `on each` has no
                            // canonical translation (the producer refuses it
                            // too); its `Idle` key is no state there.
                            if matches!(clause.activation(), Activation::Each { .. })
                                && tp4.is_some_and(|tp4| tp4.subject_kind == SubjectKind::Protocol)
                            {
                                return Err(TranslationRefusal::NotTranslated(NotTranslated).into());
                            }
                            Translation::Bounded(BoundedTranslation::clause_with_limits(
                                evaluator_clause,
                                &context,
                                identity,
                            )?)
                        } else if let Some(tp4) =
                            tp4.filter(|_| clause.property_form() == Some(PropertyForm::Liveness))
                        {
                            let automaton = match tp4.subject_kind {
                                SubjectKind::Ordinary => translate(
                                    evaluator_clause,
                                    tp4.max_automaton_states,
                                    bounds.cancel().clone(),
                                ),
                                SubjectKind::Protocol => translate_counted(
                                    evaluator_clause,
                                    tp4.max_automaton_states,
                                    bounds.cancel().clone(),
                                ),
                            }
                            .map_err(ItemRefusal::Automaton)?;
                            if automaton.kind() == AutomatonKind::Liveness {
                                let keys = BuchiStates::clause_with_limits(
                                    evaluator_clause,
                                    &context,
                                    tp4.subject_kind,
                                    identity,
                                )
                                .map_err(ItemRefusal::Translation)?;
                                Translation::Liveness(Box::new(LivenessTranslation {
                                    automaton,
                                    keys,
                                }))
                            } else {
                                // Counted protocol progress can lower a
                                // liveness-form formula into the safety
                                // fragment; its replay form is the safety one.
                                Translation::Safety(
                                    SafetyTranslation::reachable_invariant_with_limits(
                                        evaluator_clause,
                                        &context,
                                        identity,
                                    )?,
                                )
                            }
                        } else if let Some(tp4) = tp4.filter(|_| {
                            invariant_atom(evaluator_clause).is_none()
                                && is_safety_translated(evaluator_clause)
                        }) {
                            // An infinite-trace TP-3 clause under either
                            // activation, over either subject kind.
                            Translation::Monitored(
                                SafetyStates::clause_with_limits(
                                    evaluator_clause,
                                    &context,
                                    tp4.subject_kind,
                                    identity,
                                )
                                .map_err(ItemRefusal::Translation)?,
                            )
                        } else {
                            Translation::Safety(SafetyTranslation::reachable_invariant_with_limits(
                                evaluator_clause,
                                &context,
                                identity,
                            )?)
                        };
                        Ok(Instance {
                            binding: Some(instance),
                            translation,
                        })
                    })
                    .collect()
            }
        }
    }
}

/// FR-338's invariant root of `clause` in `package`: its `state`/
/// `state_clause` node and `claim` occurrence, resolved to a checked state
/// clause of kind `invariant` with the same node and occurrence. A node that
/// is no such clause, a clause of another kind (a `constraint` included) or a
/// foreign occurrence is refused as a foreign clause root is refused.
///
/// # Errors
///
/// [`ClauseRootRefusal::Undeclared`] naming the clause.
pub(crate) fn invariant_root(
    package: &fsl_package_base::CheckedPackage,
    clause: InvariantClause<'_>,
) -> Result<filament_semantic_value::provenance::OccurrenceKey, ClauseRootRefusal> {
    package
        .checked()
        .state_clauses()
        .iter()
        .find(|candidate| {
            candidate.is_invariant()
                && candidate.identity() == clause.node
                && candidate.claim() == clause.claim
        })
        .map(|found| {
            filament_semantic_value::provenance::OccurrenceKey::new(
                found.identity().clone(),
                found.claim().clone(),
            )
        })
        .ok_or_else(|| ClauseRootRefusal::Undeclared {
            name: clause.name.to_owned(),
        })
}

impl From<filament_exact::Stop> for ItemRefusal {
    fn from(stop: filament_exact::Stop) -> Self {
        match fsl_eval::simulation::ExpansionFailure::from_stop(stop) {
            fsl_eval::simulation::ExpansionFailure::Stopped(record) => Self::Stopped(record),
            fsl_eval::simulation::ExpansionFailure::Allocation { requested_bytes } => {
                Self::Allocation { requested_bytes }
            }
            failure @ (fsl_eval::simulation::ExpansionFailure::Fault(_)
            | fsl_eval::simulation::ExpansionFailure::NativePredicateProvider(_)) => {
                Self::KernelFault(failure.catalog_code())
            }
        }
    }
}

impl From<fsl_foundation::stop_record::StopRecord> for ItemRefusal {
    fn from(stop: fsl_foundation::stop_record::StopRecord) -> Self {
        Self::Stopped(stop)
    }
}

impl ItemRefusal {
    /// An instancing refusal, carrying a stop as the route's stop rather than
    /// as an unbounded population.
    pub fn unbounded(refusal: NotSimulated) -> Self {
        match refusal {
            NotSimulated::Stopped(stop) => Self::Stopped(stop),
            other => Self::Unbounded(other),
        }
    }
}
