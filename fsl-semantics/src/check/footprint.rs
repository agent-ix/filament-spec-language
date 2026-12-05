// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-155 "Derivation": the symbolic read, write and enabling footprints of a
//! model operation, derived from its checked `pre` and `post` clause bodies
//! and its frame with the receiver and the parameters left symbolic.
//!
//! The locations and their derivation are FSpec FR-383's. A location here
//! names an object by its role in the operation ([`FootprintObject`]); the
//! engine instantiates the roles per transition identity.

use std::collections::{BTreeMap, BTreeSet};

use filament_exact::{EffectiveId, NodeKey, ValueType};
use filament_semantic_value::declaration::TypeEnvironment;
use filament_semantic_value::location::ExpressionLocation as Location;
use ix_trace_rs::implements;

use crate::check::observation::Observations;
use crate::check::{CheckedNode, CheckedStateClause, FslCheckedGraph};
use crate::model::clause_observation::Observation;
use crate::model::operation::OperationDeclaration;
use crate::model::state::StateModel;
use filament_checked::key::DeclarationKey;
use filament_checked::node::NodeKind;
use fsl_foundation::walk::{fold, Entered, Flow, Fold, Kids};

mod read_node;

pub use read_node::{
    derive_constraint_reads_over, derive_guard_reads_over, derive_node_reads_over,
    derive_selected_footprint_over, derive_slot_reads_over, pre_observed_locations,
    reference_literals_of, ClauseBody, PackageOperation, ReadNode,
};

/// The populations each created reference literal of a subject names, by the
/// literal's object type and identity.
pub type ReferenceLiterals = BTreeMap<(EffectiveId, Vec<u8>), Vec<DeclarationKey>>;

/// The object a symbolic location is about: the operation's receiver or the
/// argument bound to one of its parameters.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum FootprintObject {
    /// The operation's receiver (`self`).
    Receiver,
    /// The argument bound to the named reference parameter.
    Param(String),
}

/// One symbolic location (FSpec FR-383 "Locations").
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum SymbolicLocation {
    /// The field of one object.
    Field {
        /// The object.
        object: FootprintObject,
        /// The field's declaration key.
        field: DeclarationKey,
    },
    /// The field on any object.
    AnyField {
        /// The field's declaration key.
        field: DeclarationKey,
    },
    /// Whether one object is a member of a population.
    Membership {
        /// The population's declaration key.
        population: DeclarationKey,
        /// The object.
        object: FootprintObject,
    },
    /// Whether any object is a member of a population.
    AnyMembership {
        /// The population's declaration key.
        population: DeclarationKey,
    },
}

impl SymbolicLocation {
    /// Whether this location, as a write, fixes the value of `read` for the
    /// step: the step chooses what it writes, so a post-state read inside its
    /// own write footprint is not an input to it.
    fn covers(&self, read: &Self) -> bool {
        match (self, read) {
            (Self::AnyField { field: written }, Self::Field { field, .. })
            | (Self::AnyField { field: written }, Self::AnyField { field }) => written == field,
            (
                Self::AnyMembership {
                    population: written,
                },
                Self::Membership { population, .. },
            ) => written == population,
            _ => self == read,
        }
    }
}

/// The symbolic footprints of one operation (FR-155 "Outputs").
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct SymbolicFootprint {
    /// `R`: what the operation's enabledness and post-state read.
    pub reads: BTreeSet<SymbolicLocation>,
    /// `W`: what the operation's frame lets it write.
    pub writes: BTreeSet<SymbolicLocation>,
    /// What enabledness reads: all of `R` for a model transition.
    pub enabling: BTreeSet<SymbolicLocation>,
}

/// Why an operation has no derivable footprint.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum FootprintRefusal {
    /// A clause body holds a form whose reads FSpec FR-383 does not state.
    #[error("clause `{clause}` holds a {form} whose reads have no footprint rule")]
    UnsupportedForm {
        /// The clause's name.
        clause: String,
        /// The form.
        form: &'static str,
    },
    /// The package names a type or a field the selected model does not
    /// declare.
    #[error("the {what} has no declaration in the selected model")]
    Unresolved {
        /// What was named.
        what: &'static str,
    },
}

/// Derive the symbolic footprints of `operation`, declared by `declaring` and
/// applied to a receiver of the object type `receiver_type`, which is
/// `declaring` or a type conforming to it: the receiver's membership and the
/// objects a deletion of it affects follow the receiver's own type. `arguments`
/// gives the object type of each reference parameter's bound argument; a
/// parameter with no entry has no argument, and contributes no location.
///
/// # Errors
///
/// [`FootprintRefusal::UnsupportedForm`] when a clause of the operation reads
/// through a form FSpec FR-383 gives no rule for, and
/// [`FootprintRefusal::Unresolved`] when the model does not declare a type
/// the derivation needs.
pub fn derive_footprint(
    graph: &FslCheckedGraph,
    model: &StateModel,
    receiver_type: EffectiveId,
    declaring: EffectiveId,
    operation: &OperationDeclaration,
    arguments: &[(String, EffectiveId)],
) -> Result<SymbolicFootprint, FootprintRefusal> {
    derive_selected_footprint(
        graph,
        model,
        receiver_type,
        declaring,
        operation,
        arguments,
        &|_| true,
    )
}

/// [`derive_footprint`] over the clauses of the operation that `select`
/// admits by their checked identity: a protocol attempt applies only the
/// clauses its `contracts` select, so only their bodies are read (ADR-027
/// FT-1).
///
/// # Errors
///
/// As [`derive_footprint`].
pub fn derive_selected_footprint(
    graph: &FslCheckedGraph,
    model: &StateModel,
    receiver_type: EffectiveId,
    declaring: EffectiveId,
    operation: &OperationDeclaration,
    arguments: &[(String, EffectiveId)],
    select: &dyn Fn(NodeKey) -> bool,
) -> Result<SymbolicFootprint, FootprintRefusal> {
    derive_selected_footprint_with_reference_literals(
        graph,
        model,
        receiver_type,
        declaring,
        operation,
        arguments,
        &BTreeMap::new(),
        select,
    )
}

/// [`derive_selected_footprint`] with the subject-bound created reference
/// literals. Fixed literals are constants; each created literal reads the
/// membership of the population selected during FR-120 subject admission.
#[allow(
    clippy::too_many_arguments,
    reason = "the plain variant's arguments plus the subject-bound literals and the population selector"
)]
pub fn derive_selected_footprint_with_reference_literals(
    graph: &FslCheckedGraph,
    model: &StateModel,
    receiver_type: EffectiveId,
    declaring: EffectiveId,
    operation: &OperationDeclaration,
    arguments: &[(String, EffectiveId)],
    reference_literals: &ReferenceLiterals,
    select: &dyn Fn(NodeKey) -> bool,
) -> Result<SymbolicFootprint, FootprintRefusal> {
    derive_from(
        graph.scope().types(),
        graph.state_clauses(),
        model,
        Some(graph),
        Some(reference_literals),
        Operation {
            receiver_type,
            declaring,
            operation,
            arguments,
        },
        select,
    )
}

/// FR-882's attempt fallback: derive the operation frame and selected
/// contract reads when a local pure helper is called from a contract. Scalar
/// helper bodies add no model reads; helper bodies that read fields are mapped
/// back to the call's receiver or arguments. Reads in call arguments remain in
/// the caller's checked body.
pub fn derive_attempt_footprint_fallback(
    graph: &FslCheckedGraph,
    model: &StateModel,
    receiver_type: EffectiveId,
    declaring: EffectiveId,
    operation: &OperationDeclaration,
    arguments: &[(String, EffectiveId)],
    select: &dyn Fn(NodeKey) -> bool,
) -> Result<SymbolicFootprint, FootprintRefusal> {
    derive_attempt_footprint_fallback_with_reference_literals(
        graph,
        model,
        receiver_type,
        declaring,
        operation,
        arguments,
        &BTreeMap::new(),
        select,
    )
}

/// [`derive_attempt_footprint_fallback`] with the subject-bound created
/// reference literals.
#[allow(
    clippy::too_many_arguments,
    reason = "the plain variant's arguments plus the subject-bound literals and the population selector"
)]
pub fn derive_attempt_footprint_fallback_with_reference_literals(
    graph: &FslCheckedGraph,
    model: &StateModel,
    receiver_type: EffectiveId,
    declaring: EffectiveId,
    operation: &OperationDeclaration,
    arguments: &[(String, EffectiveId)],
    reference_literals: &ReferenceLiterals,
    select: &dyn Fn(NodeKey) -> bool,
) -> Result<SymbolicFootprint, FootprintRefusal> {
    let derivation = Derivation {
        reader: Reader::for_graph_with_reference_literals(graph, model, reference_literals)?,
        clauses: source_clauses(graph.state_clauses()),
        receiver_type,
        declaring,
        operation,
        arguments,
        select,
    };
    derivation.run()
}

/// The state clauses of a checked package as a derivation reads them.
fn source_clauses(clauses: &[CheckedStateClause]) -> Vec<DerivationClause<'_, CheckedNode<'_>>> {
    clauses
        .iter()
        .map(|clause| DerivationClause {
            identity: clause.identity.clone(),
            owner: clause
                .operation()
                .map(|owner| (owner.declaring.clone(), owner.declaration.name().to_owned())),
            scope: BodyScope::of_clause(clause),
            root: clause.body(),
        })
        .collect()
}

/// The operation a derivation reads: its receiver's type, its declaring
/// type, its declaration and the object type of each bound reference
/// argument.
pub(crate) struct Operation<'a> {
    pub(crate) receiver_type: EffectiveId,
    pub(crate) declaring: EffectiveId,
    pub(crate) operation: &'a OperationDeclaration,
    pub(crate) arguments: &'a [(String, EffectiveId)],
}

/// [`derive_footprint`] over the type environment and checked state clauses
/// of a package that is still being checked.
pub(crate) fn derive_from(
    types: &TypeEnvironment,
    clauses: &[CheckedStateClause],
    model: &StateModel,
    graph: Option<&FslCheckedGraph>,
    reference_literals: Option<&ReferenceLiterals>,
    operation: Operation<'_>,
    select: &dyn Fn(NodeKey) -> bool,
) -> Result<SymbolicFootprint, FootprintRefusal> {
    let Operation {
        receiver_type,
        declaring,
        operation,
        arguments,
    } = operation;
    let derivation = Derivation {
        reader: match (graph, reference_literals) {
            (Some(graph), Some(reference_literals)) => {
                Reader::for_graph_with_reference_literals(graph, model, reference_literals)?
            }
            (Some(graph), None) => Reader::for_graph(graph, model)?,
            _ => Reader::new(types, model)?,
        },
        clauses: source_clauses(clauses),
        receiver_type,
        declaring,
        operation,
        arguments,
        select,
    };
    derivation.run()
}

/// A population and the identities of its member types.
struct PopulationTypes {
    key: DeclarationKey,
    members: Vec<EffectiveId>,
}

fn populations(model: &StateModel) -> Result<Vec<PopulationTypes>, FootprintRefusal> {
    model
        .populations()
        .into_iter()
        .map(|population| {
            let members = population
                .member_types
                .iter()
                .map(|member| {
                    model
                        .type_identity(member)
                        .ok_or(FootprintRefusal::Unresolved {
                            what: "population member type",
                        })
                })
                .collect::<Result<Vec<_>, _>>()?;
            Ok(PopulationTypes {
                key: population.key,
                members,
            })
        })
        .collect()
}

/// The object types a value of `value_type` can refer to, through options and
/// collections. A reference held inside a record or tuple (`Composite`) is not
/// followed, so a delete-blocking read of such a field is not derived.
fn referenced_types(value_type: &ValueType, found: &mut Vec<EffectiveId>) {
    // Each level has one child (the Map key is a leaf and is not followed), so
    // at most one reference is found, at the bottom, and its push order is the
    // recursive order. The fold keeps the native stack constant.
    let target = value_type.fold(|node, children: &[Option<EffectiveId>]| match node {
        ValueType::Reference(target) => Some(target.clone()),
        ValueType::Option(_) | ValueType::Collection(_) | ValueType::Map(_) => {
            children.first().cloned().flatten()
        }
        ValueType::Boolean
        | ValueType::Integer
        | ValueType::Int(_)
        | ValueType::Rational(_)
        | ValueType::Decimal(_)
        | ValueType::Float(_)
        | ValueType::Quantity(_)
        | ValueType::BoundedQuantity(_)
        | ValueType::CarriedQuantity(_)
        | ValueType::Text(_)
        | ValueType::String
        | ValueType::Uuid
        | ValueType::Timestamp
        | ValueType::Bytes
        | ValueType::JsonObject
        | ValueType::Enum(_)
        | ValueType::Composite(_)
        // A clock place is not an object: nothing to delete-block.
        | ValueType::ClockReference
        | ValueType::Population(_) => None,
    });
    found.extend(target);
}

/// The object type a reference or optional-reference parameter binds.
pub(crate) fn parameter_target(value_type: &ValueType) -> Option<EffectiveId> {
    let mut current = value_type;
    loop {
        match current {
            ValueType::Reference(target) => return Some(target.clone()),
            ValueType::Option(payload) => {
                let inner: &ValueType = payload;
                current = inner;
            }
            _ => return None,
        }
    }
}

/// FR-156 "Atom footprints": the locations the `holds` atom whose checked
/// condition is `condition` reads, with the `over` parameter (slot 0)
/// symbolic as [`FootprintObject::Receiver`]; the engine replaces it with
/// each instance's object.
///
/// # Errors
///
/// [`FootprintRefusal::UnsupportedForm`] when the condition reads through a
/// form FSpec FR-383 gives no rule for, and [`FootprintRefusal::Unresolved`]
/// when the model does not declare a type the derivation needs.
#[implements("FR-156-AC-6")]
pub fn derive_atom_reads(
    graph: &FslCheckedGraph,
    model: &StateModel,
    over: &(String, ValueType),
    condition: CheckedNode<'_>,
) -> Result<BTreeSet<SymbolicLocation>, FootprintRefusal> {
    let reader = Reader::for_graph(graph, model)?;
    let scope = BodyScope {
        name: "holds",
        receivers: &[0],
        binds_result: false,
        parameters: std::slice::from_ref(over),
        observed: Observed::None,
        observation: Observation::Current,
    };
    Ok(reader
        .body_reads(&scope, condition)?
        .into_iter()
        .map(|(location, _)| location)
        .collect())
}

/// FR-125-AC-18, FR-156: the locations the `when` guard of an `on each`
/// activation reads. `parameters` are the `over` parameter (slot 0) and the
/// trigger binder (slot 1), which alias the one object the activation names,
/// so a read through either is a read of the receiver.
///
/// # Errors
///
/// As [`derive_atom_reads`].
#[implements("FR-337-AC-14")]
pub fn derive_guard_reads(
    graph: &FslCheckedGraph,
    model: &StateModel,
    parameters: &[(String, ValueType)],
    condition: CheckedNode<'_>,
) -> Result<BTreeSet<SymbolicLocation>, FootprintRefusal> {
    let reader = Reader::for_graph(graph, model)?;
    let scope = BodyScope {
        name: "guard",
        receivers: &[0],
        binds_result: false,
        parameters,
        observed: Observed::None,
        observation: Observation::Current,
    };
    let alias = |object: FootprintObject| match object {
        FootprintObject::Param(_) => FootprintObject::Receiver,
        receiver @ FootprintObject::Receiver => receiver,
    };
    Ok(reader
        .body_reads(&scope, condition)?
        .into_iter()
        .map(|(location, _)| match location {
            SymbolicLocation::Field { object, field } => SymbolicLocation::Field {
                object: alias(object),
                field,
            },
            SymbolicLocation::Membership { population, object } => SymbolicLocation::Membership {
                population,
                object: alias(object),
            },
            other => other,
        })
        .collect())
}

/// ADR-027 FT-1, FT-3: the locations a protocol expression `body` reads,
/// typed over the binders `parameters` in slot order, such as an `activation
/// on each` guard or a replicated role's `until` predicate. A field read is
/// a read on any object, since the binders it reads through hold different
/// objects at different steps; membership reads are the body's own.
///
/// # Errors
///
/// As [`derive_atom_reads`].
#[implements("FR-216-AC-6")]
pub fn derive_slot_reads(
    graph: &FslCheckedGraph,
    model: &StateModel,
    name: &str,
    parameters: &[(String, ValueType)],
    body: CheckedNode<'_>,
) -> Result<BTreeSet<SymbolicLocation>, FootprintRefusal> {
    let reader = Reader::for_graph(graph, model)?;
    let scope = BodyScope {
        name,
        receivers: &[0],
        binds_result: false,
        parameters,
        observed: Observed::None,
        observation: Observation::Current,
    };
    Ok(reader
        .body_reads(&scope, body)?
        .into_iter()
        .map(|(location, _)| match location {
            SymbolicLocation::Field { field, .. } => SymbolicLocation::AnyField { field },
            other => other,
        })
        .collect())
}

/// ADR-025 MA-1: the locations the body of a protocol node (an `event`,
/// `effect`, `commit`, `send` or `receive` constraint) reads, typed over the
/// binders `parameters` in slot order, slot 0 being the protocol's `over`
/// input. A field read of the `over` input stays a read of the receiver
/// (the one object the input is bound to); a field read through any other
/// binder is a read on any object, since that binder holds different objects
/// at different steps. Membership reads are the body's own.
///
/// # Errors
///
/// As [`derive_atom_reads`].
#[implements("FR-216-AC-5")]
pub fn derive_node_reads(
    graph: &FslCheckedGraph,
    model: &StateModel,
    name: &str,
    parameters: &[(String, ValueType)],
    body: CheckedNode<'_>,
) -> Result<BTreeSet<SymbolicLocation>, FootprintRefusal> {
    let reader = Reader::for_graph(graph, model)?;
    let scope = BodyScope {
        name,
        receivers: &[0],
        binds_result: false,
        parameters,
        observed: Observed::None,
        observation: Observation::Current,
    };
    Ok(reader
        .body_reads(&scope, body)?
        .into_iter()
        .map(|(location, _)| match location {
            SymbolicLocation::Field {
                object: FootprintObject::Param(_),
                field,
            } => SymbolicLocation::AnyField { field },
            other => other,
        })
        .collect())
}

/// FR-156 "Visibility": the locations the state constraint `clause` reads.
/// The constraint holds for every object of its context type, so the
/// context's `self` reads are reads on any object, and the membership of
/// every population that can hold such an object is read.
///
/// # Errors
///
/// As [`derive_atom_reads`].
#[implements("FR-940-AC-6")]
pub fn derive_constraint_reads(
    graph: &FslCheckedGraph,
    model: &StateModel,
    clause: &CheckedStateClause,
) -> Result<BTreeSet<SymbolicLocation>, FootprintRefusal> {
    let reader = Reader::for_graph(graph, model)?;
    constraint_reads_of(
        &reader,
        &BodyScope::of_clause(clause),
        clause.body(),
        &clause.context(),
    )
}

/// The reads of a state constraint whose body is `root`: the context's
/// `self` reads are reads on any object, and the membership of every
/// population that can hold such an object is read.
fn constraint_reads_of<'a, N: ReadNode<'a>>(
    reader: &Reader<'a>,
    scope: &BodyScope<'_>,
    root: N,
    context: &EffectiveId,
) -> Result<BTreeSet<SymbolicLocation>, FootprintRefusal> {
    let mut reads = BTreeSet::new();
    for (location, _) in reader.body_reads(scope, root)? {
        reads.insert(match location {
            SymbolicLocation::Field {
                object: FootprintObject::Receiver,
                field,
            } => SymbolicLocation::AnyField { field },
            other => other,
        });
    }
    for population in &reader.populations {
        if population
            .members
            .iter()
            .any(|member| reader.conforms(member.clone(), context.clone()))
        {
            reads.insert(SymbolicLocation::AnyMembership {
                population: population.key.clone(),
            });
        }
    }
    Ok(reads)
}

/// What a body read derivation consults of the clause around the body: its
/// name for a refusal, the slots its parameters occupy, and the instant each
/// model read observes.
struct BodyScope<'c> {
    name: &'c str,
    /// The local slots that read as the receiver: `self`, or the `over`
    /// parameter. A package term lays its slots out by the binders it reads,
    /// so the slot is the term's own, not always 0.
    receivers: &'c [usize],
    binds_result: bool,
    parameters: &'c [(String, ValueType)],
    observed: Observed<'c>,
    observation: Observation,
}

/// Where a body's per-read observations come from: a source clause's own
/// walk, the locations a package projection reads under `pre(..)`, or none.
#[derive(Clone, Copy)]
enum Observed<'c> {
    None,
    Clause(&'c Observations),
    Pre(&'c BTreeSet<Location>),
}

impl<'c> BodyScope<'c> {
    fn of_clause(clause: &'c CheckedStateClause) -> Self {
        Self {
            name: clause.name(),
            receivers: &[0],
            binds_result: clause.binds_result(),
            parameters: clause.parameters(),
            observed: Observed::Clause(&clause.observations),
            observation: clause.observation(),
        }
    }

    fn observation_of(&self, location: Option<&Location>) -> Observation {
        let found = match (self.observed, location) {
            (Observed::Clause(observations), Some(location)) => observations.of_read(location),
            (Observed::Pre(pre), Some(location)) => {
                pre.contains(location).then_some(Observation::Pre)
            }
            _ => None,
        };
        found.unwrap_or(self.observation)
    }
}

/// The type environment, the model and the populations a read derivation
/// resolves types against.
struct Reader<'a> {
    types: &'a TypeEnvironment,
    model: &'a StateModel,
    populations: Vec<PopulationTypes>,
    graph: Option<&'a FslCheckedGraph>,
    reference_literals: Option<&'a ReferenceLiterals>,
}

impl<'a> Reader<'a> {
    fn new(types: &'a TypeEnvironment, model: &'a StateModel) -> Result<Self, FootprintRefusal> {
        Ok(Self {
            types,
            model,
            populations: populations(model)?,
            graph: None,
            reference_literals: None,
        })
    }

    fn over(
        types: &'a TypeEnvironment,
        model: &'a StateModel,
        graph: Option<&'a FslCheckedGraph>,
        reference_literals: Option<&'a ReferenceLiterals>,
    ) -> Result<Self, FootprintRefusal> {
        Ok(Self {
            types,
            model,
            populations: populations(model)?,
            graph,
            reference_literals,
        })
    }

    fn for_graph(
        graph: &'a FslCheckedGraph,
        model: &'a StateModel,
    ) -> Result<Self, FootprintRefusal> {
        Ok(Self {
            types: graph.scope().types(),
            model,
            populations: populations(model)?,
            graph: Some(graph),
            reference_literals: None,
        })
    }

    fn for_graph_with_reference_literals(
        graph: &'a FslCheckedGraph,
        model: &'a StateModel,
        reference_literals: &'a ReferenceLiterals,
    ) -> Result<Self, FootprintRefusal> {
        Ok(Self {
            types: graph.scope().types(),
            model,
            populations: populations(model)?,
            graph: Some(graph),
            reference_literals: Some(reference_literals),
        })
    }

    fn conforms(&self, sub: EffectiveId, sup: EffectiveId) -> bool {
        self.types.conforms(sub, sup)
    }

    /// Whether the callee body of `call` reads no model state, following the
    /// calls it makes. The walk is a fold over the call graph (FR-356-AC-9):
    /// the native stack does not grow with the call depth.
    fn call_reads_no_model_state<N: ReadNode<'a>>(
        &self,
        call: N,
        index: usize,
        visiting: &mut BTreeSet<usize>,
    ) -> bool {
        let mut site = CallReads {
            reader: self,
            visiting,
            node: std::marker::PhantomData,
        };
        match fold(&mut site, (call, index)) {
            Ok(safe) => safe,
            Err(never) => match never {},
        }
    }

    #[implements("FR-155-AC-2", "FR-156-AC-6")]
    fn walk_reads<N: ReadNode<'a>>(
        &self,
        scope: &BodyScope<'_>,
        root: N,
        bindings: &[Holder],
        visiting: &mut BTreeSet<(usize, Vec<Holder>)>,
        reads: &mut Vec<(SymbolicLocation, Observation)>,
    ) -> Result<(), FootprintRefusal> {
        // One frame per function body being read, on the heap: the native
        // stack does not grow with the call depth (FR-356-AC-9).
        let mut frames = vec![ReadFrame {
            pending: vec![ReadWork::Node(root)],
            bindings: bindings.to_vec(),
        }];
        let result = self.read_frames(scope, &mut frames, visiting, reads);
        if result.is_err() {
            // The recursive walk released each open call's key as the error
            // unwound; release the same keys.
            for frame in frames.drain(..).rev() {
                for work in frame.pending {
                    if let ReadWork::Leave(key) = work {
                        visiting.remove(&key);
                    }
                }
            }
        }
        result
    }

    fn read_frames<N: ReadNode<'a>>(
        &self,
        scope: &BodyScope<'_>,
        frames: &mut Vec<ReadFrame<N>>,
        visiting: &mut BTreeSet<(usize, Vec<Holder>)>,
        reads: &mut Vec<(SymbolicLocation, Observation)>,
    ) -> Result<(), FootprintRefusal> {
        while let Some(frame) = frames.last_mut() {
            let Some(work) = frame.pending.pop() else {
                frames.pop();
                continue;
            };
            let node = match work {
                ReadWork::Leave(key) => {
                    visiting.remove(&key);
                    continue;
                }
                ReadWork::Enter {
                    call,
                    function,
                    bindings,
                } => {
                    let key = (function, bindings.clone());
                    if visiting.insert(key.clone()) {
                        frame.pending.push(ReadWork::Leave(key));
                        let Some(body) = call.callee(self.graph, function) else {
                            return Err(FootprintRefusal::UnsupportedForm {
                                clause: scope.name.to_owned(),
                                form: "function call",
                            });
                        };
                        frames.push(ReadFrame {
                            pending: vec![ReadWork::Node(body)],
                            bindings,
                        });
                    }
                    continue;
                }
                ReadWork::Node(node) => node,
            };
            let ReadFrame { pending, bindings } = frame;
            let observation = scope.observation_of(node.location());
            let unsupported = |form| FootprintRefusal::UnsupportedForm {
                clause: scope.name.to_owned(),
                form,
            };
            match node.kind() {
                NodeKind::Attribute {
                    reference, field, ..
                } => {
                    let field = self.field_key(field.owner.clone(), &field.name)?;
                    reads.push((
                        match self.holder(scope, node.at(*reference), bindings) {
                            Holder::Receiver => SymbolicLocation::Field {
                                object: FootprintObject::Receiver,
                                field,
                            },
                            Holder::Parameter(name) => SymbolicLocation::Field {
                                object: FootprintObject::Param(name),
                                field,
                            },
                            Holder::Other => SymbolicLocation::AnyField { field },
                        },
                        observation,
                    ));
                }
                NodeKind::Reaches { edge, .. } => reads.push((
                    SymbolicLocation::AnyField {
                        field: self.field_key(edge.owner.clone(), &edge.name)?,
                    },
                    observation,
                )),
                NodeKind::ReferenceLiteral {
                    object_type,
                    identity,
                } => {
                    if let Some(populations) = self
                        .reference_literals
                        .and_then(|literals| literals.get(&(object_type.clone(), identity.clone())))
                    {
                        reads.extend(populations.iter().map(|population| {
                            (
                                SymbolicLocation::AnyMembership {
                                    population: population.clone(),
                                },
                                observation,
                            )
                        }));
                    }
                }
                NodeKind::Navigate { relationship, .. } => {
                    reads.push((
                        SymbolicLocation::AnyField {
                            field: relationship.clone(),
                        },
                        observation,
                    ));
                    let mut targets = Vec::new();
                    referenced_types(node.value_type(), &mut targets);
                    for target in targets {
                        reads.extend(self.populations_relating(target).map(|population| {
                            (
                                SymbolicLocation::AnyMembership {
                                    population: population.clone(),
                                },
                                observation,
                            )
                        }));
                    }
                }
                NodeKind::Call { function, .. } => {
                    if self.call_reads_no_model_state(node, *function, &mut BTreeSet::new()) {
                        pending.extend(node.children().map(ReadWork::Node));
                        continue;
                    }
                    let NodeKind::Call { arguments, .. } = node.kind() else {
                        unreachable!()
                    };
                    let call_bindings = arguments
                        .iter()
                        .map(|argument| self.holder(scope, node.at(*argument), bindings))
                        .collect::<Vec<_>>();
                    pending.extend(
                        arguments
                            .iter()
                            .map(|argument| ReadWork::Node(node.at(*argument))),
                    );
                    // The callee body is read before the operands and
                    // children below, so its entry is pushed last.
                    pending.extend(node.children().map(ReadWork::Node));
                    pending.push(ReadWork::Enter {
                        call: node,
                        function: *function,
                        bindings: call_bindings,
                    });
                    continue;
                }
                NodeKind::Dispatch {
                    receiver,
                    arguments,
                    ..
                } => {
                    let mut actuals = Vec::with_capacity(arguments.len() + 1);
                    actuals.push(*receiver);
                    actuals.extend(arguments.iter().copied());
                    pending.extend(
                        actuals
                            .iter()
                            .map(|actual| ReadWork::Node(node.at(*actual))),
                    );
                    let Some(functions) = node.dispatch_functions(self.graph) else {
                        return Err(unsupported("dispatched call"));
                    };
                    pending.extend(node.children().map(ReadWork::Node));
                    // Each function body is read in order before the
                    // operands and children, so the first is pushed last.
                    for function in functions.into_iter().rev() {
                        let call_bindings = actuals
                            .iter()
                            .map(|argument| self.holder(scope, node.at(*argument), bindings))
                            .collect::<Vec<_>>();
                        pending.push(ReadWork::Enter {
                            call: node,
                            function,
                            bindings: call_bindings,
                        });
                    }
                    continue;
                }
                NodeKind::AllInstances { population } | NodeKind::Lookup { population, .. }
                    if let NodeKind::NamedPopulation { population, .. } =
                        node.at(*population).kind() =>
                {
                    reads.push((
                        SymbolicLocation::AnyMembership {
                            population: population.clone(),
                        },
                        observation,
                    ));
                }
                NodeKind::AllInstances { .. } | NodeKind::Lookup { .. } => {
                    let mut targets = Vec::new();
                    referenced_types(node.value_type(), &mut targets);
                    for target in targets {
                        reads.extend(self.populations_relating(target).map(|population| {
                            (
                                SymbolicLocation::AnyMembership {
                                    population: population.clone(),
                                },
                                observation,
                            )
                        }));
                    }
                }
                NodeKind::Local(slot)
                    if bindings.is_empty() && scope.binds_result && *slot == 1 =>
                {
                    let mut targets = Vec::new();
                    referenced_types(node.value_type(), &mut targets);
                    for target in targets {
                        reads.extend(self.populations_relating(target).map(|population| {
                            (
                                SymbolicLocation::AnyMembership {
                                    population: population.clone(),
                                },
                                Observation::Post,
                            )
                        }));
                    }
                }
                NodeKind::ImportedCall { .. } => return Err(unsupported("function call")),
                NodeKind::ReachesEnd { .. } => {
                    return Err(unsupported("relationship reachability"))
                }
                NodeKind::ProtocolReference { .. } => {
                    return Err(unsupported("protocol reference"))
                }
                // FSpec FR-828: a step identity read reads the step into the
                // position, not a model location, so it adds no location. The
                // arm only documents that choice; `_ => {}` below still takes
                // any other kind. The engine makes every protocol step visible
                // to a claim that reads one (`protocol_anchor_reads`).
                NodeKind::StepRead { .. } => {}
                _ => {}
            }
            pending.extend(node.children().map(ReadWork::Node));
        }
        Ok(())
    }

    /// The populations that can hold an object of `target` or of a subtype
    /// of it.
    fn populations_relating(&self, target: EffectiveId) -> impl Iterator<Item = &DeclarationKey> {
        self.populations
            .iter()
            .filter(move |population| {
                population.members.iter().any(|member| {
                    self.conforms(target.clone(), member.clone())
                        || self.conforms(member.clone(), target.clone())
                })
            })
            .map(|population| &population.key)
    }

    fn field_key(
        &self,
        owner: EffectiveId,
        name: &str,
    ) -> Result<DeclarationKey, FootprintRefusal> {
        let owner = self
            .model
            .type_key(owner)
            .ok_or(FootprintRefusal::Unresolved {
                what: "field owner",
            })?;
        Ok(DeclarationKey {
            package: owner.package.clone(),
            node: format!("{}/{name}", owner.node),
        })
    }

    /// Every location the body at `root` reads, with the instant it reads
    /// it at.
    #[implements("FR-155-AC-2", "FR-156-AC-6")]
    fn body_reads<N: ReadNode<'a>>(
        &self,
        scope: &BodyScope<'_>,
        root: N,
    ) -> Result<Vec<(SymbolicLocation, Observation)>, FootprintRefusal> {
        let mut reads = Vec::new();
        self.walk_reads(scope, root, &[], &mut BTreeSet::new(), &mut reads)?;
        Ok(reads)
    }

    /// Which object a field read is taken from.
    fn holder<N: ReadNode<'a>>(
        &self,
        scope: &BodyScope<'_>,
        mut node: N,
        bindings: &[Holder],
    ) -> Holder {
        loop {
            match node.kind() {
                NodeKind::Value(operand) | NodeKind::Coerce(operand, _) => {
                    node = node.at(*operand);
                }
                NodeKind::Local(slot) if !bindings.is_empty() => {
                    return bindings.get(*slot).cloned().unwrap_or(Holder::Other);
                }
                NodeKind::Local(slot) if scope.receivers.contains(slot) => return Holder::Receiver,
                NodeKind::Local(slot) => {
                    let first = 1 + usize::from(scope.binds_result);
                    return match scope.parameters.get(*slot) {
                        Some((name, value_type))
                            if *slot >= first && parameter_target(value_type).is_some() =>
                        {
                            Holder::Parameter(name.clone())
                        }
                        _ => Holder::Other,
                    };
                }
                _ => return Holder::Other,
            }
        }
    }
}

/// The fold of [`Reader::call_reads_no_model_state`]: a node is a call and
/// the function it calls; a call is safe when its callee's body holds no
/// forbidden node kind and every call before the first forbidden node is safe.
struct CallReads<'r, 'a, 'v, N> {
    reader: &'r Reader<'a>,
    visiting: &'v mut BTreeSet<usize>,
    node: std::marker::PhantomData<fn() -> N>,
}

/// An open call: the function it entered and whether its body is unsafe.
struct CallFrame {
    index: usize,
    unsafe_body: bool,
}

impl<'a, N: ReadNode<'a>> Fold for CallReads<'_, 'a, '_, N> {
    type Node = (N, usize);
    type Frame = CallFrame;
    type Out = bool;
    type Err = std::convert::Infallible;

    fn enter(
        &mut self,
        (call, index): (N, usize),
        kids: &mut Kids<'_, '_, (N, usize)>,
    ) -> Result<Entered<CallFrame, bool>, Self::Err> {
        if !self.visiting.insert(index) {
            return Ok(Entered::Done(false));
        }
        let Some(body) = call.callee(self.reader.graph, index) else {
            self.visiting.remove(&index);
            return Ok(Entered::Done(false));
        };
        let mut unsafe_body = false;
        for node in std::iter::once(body).chain(descendants(body)) {
            match node.kind() {
                NodeKind::Attribute { .. }
                | NodeKind::Reaches { .. }
                | NodeKind::AllInstances { .. }
                | NodeKind::Lookup { .. }
                | NodeKind::ReferenceLiteral { .. }
                | NodeKind::Navigate { .. }
                | NodeKind::ReachesEnd { .. }
                | NodeKind::ProtocolReference { .. }
                | NodeKind::StepRead { .. }
                | NodeKind::ImportedCall { .. }
                | NodeKind::Dispatch { .. } => {
                    unsafe_body = true;
                    break;
                }
                NodeKind::Call { function, .. } => kids.push((node, *function)),
                _ => {}
            }
        }
        Ok(Entered::Open(CallFrame { index, unsafe_body }))
    }

    fn after_child(&mut self, frame: &mut CallFrame, child: &bool) -> Result<Flow, Self::Err> {
        if *child {
            return Ok(Flow::Continue);
        }
        frame.unsafe_body = true;
        Ok(Flow::Skip)
    }

    fn exit(&mut self, frame: CallFrame, _kids: &mut [bool]) -> Result<bool, Self::Err> {
        self.visiting.remove(&frame.index);
        Ok(!frame.unsafe_body)
    }
}

/// One function body a read derivation is walking: what is left to read, and
/// the holders its parameters were bound to.
struct ReadFrame<N> {
    pending: Vec<ReadWork<N>>,
    bindings: Vec<Holder>,
}

/// An item of a [`ReadFrame`]'s stack.
enum ReadWork<N> {
    /// Read this node.
    Node(N),
    /// Read the body of `function`, called at `call` with these holders,
    /// unless the same call is already being read.
    Enter {
        call: N,
        function: usize,
        bindings: Vec<Holder>,
    },
    /// The body of this call is read: release its key.
    Leave((usize, Vec<Holder>)),
}

/// One clause body a derivation reads, with the operation it is anchored on.
struct DerivationClause<'a, N> {
    identity: NodeKey,
    owner: Option<(EffectiveId, String)>,
    scope: BodyScope<'a>,
    root: N,
}

struct Derivation<'a, N> {
    reader: Reader<'a>,
    clauses: Vec<DerivationClause<'a, N>>,
    receiver_type: EffectiveId,
    declaring: EffectiveId,
    operation: &'a OperationDeclaration,
    arguments: &'a [(String, EffectiveId)],
    select: &'a dyn Fn(NodeKey) -> bool,
}

impl<'a, N: ReadNode<'a>> Derivation<'a, N> {
    /// The populations whose member type `object` conforms to.
    fn populations_holding(&self, object: EffectiveId) -> impl Iterator<Item = &DeclarationKey> {
        self.reader
            .populations
            .iter()
            .filter(move |population| {
                population
                    .members
                    .iter()
                    .any(|member| self.reader.conforms(object.clone(), member.clone()))
            })
            .map(|population| &population.key)
    }

    /// The populations with a member type that conforms to `supertype`.
    fn populations_of_subtypes(
        &self,
        supertype: EffectiveId,
    ) -> impl Iterator<Item = &DeclarationKey> {
        self.reader
            .populations
            .iter()
            .filter(move |population| {
                population
                    .members
                    .iter()
                    .any(|member| self.reader.conforms(member.clone(), supertype.clone()))
            })
            .map(|population| &population.key)
    }

    /// The object type of the argument bound to the parameter `name`.
    fn argument_type(&self, name: &str) -> Option<EffectiveId> {
        self.arguments
            .iter()
            .find(|(parameter, _)| parameter == name)
            .map(|(_, object_type)| object_type.clone())
    }

    fn run(&self) -> Result<SymbolicFootprint, FootprintRefusal> {
        let effect = self.operation.effect();
        let mut writes = BTreeSet::new();
        let mut reads = BTreeSet::new();

        for field in &effect.receiver_modifies {
            writes.insert(SymbolicLocation::Field {
                object: FootprintObject::Receiver,
                field: field.clone(),
            });
        }
        for field in &effect.modifies {
            writes.insert(SymbolicLocation::AnyField {
                field: field.clone(),
            });
        }
        let mut deleted_types: Vec<EffectiveId> = Vec::new();
        if effect.deletes_receiver {
            deleted_types.push(self.receiver_type.clone());
            for population in self.populations_holding(self.receiver_type.clone()) {
                writes.insert(SymbolicLocation::Membership {
                    population: population.clone(),
                    object: FootprintObject::Receiver,
                });
            }
        }
        for name in &effect.deletes_arguments {
            let Some(target) = self.argument_type(name) else {
                continue;
            };
            deleted_types.push(target.clone());
            for population in self.populations_holding(target) {
                writes.insert(SymbolicLocation::Membership {
                    population: population.clone(),
                    object: FootprintObject::Param(name.clone()),
                });
            }
        }
        for deleted in &effect.deletes {
            let deleted = self.type_of(deleted)?;
            deleted_types.push(deleted.clone());
            for population in self.populations_of_subtypes(deleted) {
                writes.insert(SymbolicLocation::AnyMembership {
                    population: population.clone(),
                });
            }
        }
        let mut created_types: Vec<EffectiveId> = Vec::new();
        for created in &effect.creates {
            let created = self.type_of(created)?;
            created_types.push(created.clone());
            for population in self.populations_of_subtypes(created) {
                writes.insert(SymbolicLocation::AnyMembership {
                    population: population.clone(),
                });
            }
        }

        // The receiver's and each reference argument's membership.
        for population in self.populations_holding(self.receiver_type.clone()) {
            reads.insert(SymbolicLocation::Membership {
                population: population.clone(),
                object: FootprintObject::Receiver,
            });
        }
        for (name, _) in self.operation.parameters() {
            if let Some(target) = self.argument_type(name) {
                for population in self.populations_holding(target) {
                    reads.insert(SymbolicLocation::Membership {
                        population: population.clone(),
                        object: FootprintObject::Param(name.clone()),
                    });
                }
            }
        }

        // Every field that could name a deleted object blocks its deletion.
        for (field, targets) in self.reference_fields(None)? {
            if targets.iter().any(|target| {
                deleted_types
                    .iter()
                    .any(|deleted| self.reader.conforms(deleted.clone(), target.clone()))
            }) {
                reads.insert(SymbolicLocation::AnyField { field });
            }
        }

        // A creation reads the membership of the populations it adds to and
        // of the populations its reference fields name; so does a write to a
        // reference-valued field.
        for created in &created_types {
            for population in self.populations_of_subtypes(created.clone()) {
                reads.insert(SymbolicLocation::AnyMembership {
                    population: population.clone(),
                });
            }
            for (_, targets) in self.reference_fields(Some(created.clone()))? {
                self.read_target_memberships(&targets, &mut reads);
            }
        }
        let written: BTreeSet<&DeclarationKey> = effect
            .modifies
            .iter()
            .chain(&effect.receiver_modifies)
            .collect();
        for (field, targets) in self.reference_fields(None)? {
            if written.contains(&field) {
                self.read_target_memberships(&targets, &mut reads);
            }
        }

        // The clause bodies.
        for clause in &self.clauses {
            let Some((declaring, name)) = &clause.owner else {
                continue;
            };
            if *declaring != self.declaring
                || name != self.operation.name()
                || !(self.select)(clause.identity.clone())
            {
                continue;
            }
            for (location, observation) in self.reader.body_reads(&clause.scope, clause.root)? {
                // A post-state read inside the write footprint reads a value
                // the step itself chooses.
                let chosen = observation == Observation::Post
                    && writes.iter().any(|written| written.covers(&location));
                if !chosen {
                    reads.insert(location);
                }
            }
        }

        Ok(SymbolicFootprint {
            enabling: reads.clone(),
            reads,
            writes,
        })
    }

    fn read_target_memberships(
        &self,
        targets: &[EffectiveId],
        reads: &mut BTreeSet<SymbolicLocation>,
    ) {
        for target in targets {
            for population in self.reader.populations_relating(target.clone()) {
                reads.insert(SymbolicLocation::AnyMembership {
                    population: population.clone(),
                });
            }
        }
    }

    fn type_of(&self, key: &DeclarationKey) -> Result<EffectiveId, FootprintRefusal> {
        self.reader
            .model
            .type_identity(key)
            .ok_or(FootprintRefusal::Unresolved { what: "frame type" })
    }

    /// Every reference-valued field of the object types `holder` conforms to,
    /// or of every object type when `holder` is `None`, with the object types
    /// each can refer to.
    fn reference_fields(
        &self,
        holder: Option<EffectiveId>,
    ) -> Result<Vec<(DeclarationKey, Vec<EffectiveId>)>, FootprintRefusal> {
        let mut found = Vec::new();
        for declaration in self.reader.types.object_types() {
            let identity = declaration.key();
            if holder
                .clone()
                .is_some_and(|holder| !self.reader.conforms(identity.clone(), holder))
            {
                continue;
            }
            let Some(type_key) = self.reader.model.type_key(identity) else {
                continue;
            };
            let fields = self
                .reader
                .model
                .fields(type_key)
                .map_err(|_| FootprintRefusal::Unresolved {
                    what: "object type fields",
                })?
                .unwrap_or_default();
            for field in fields {
                let mut targets = Vec::new();
                referenced_types(&field.value_type, &mut targets);
                if !targets.is_empty() {
                    found.push((field.key, targets));
                }
            }
        }
        found.sort();
        found.dedup();
        Ok(found)
    }
}

/// The object a field read is taken from.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum Holder {
    Receiver,
    Parameter(String),
    Other,
}

/// What an atom-footprint derivation reads of one expression node: only the
/// forms FSpec FR-383 gives a read rule, so a tree of either node source (a
/// checked body, or the package route's reader projection) derives the
/// reads it would on the other.
pub enum AtomForm<'a, N> {
    /// A field read through `reference`.
    Attribute {
        /// The reference operand.
        reference: N,
        /// The field's owner type.
        owner: &'a EffectiveId,
        /// The field's name.
        name: &'a str,
    },
    /// Reachability through an edge field.
    Reaches {
        /// The edge field's owner type.
        owner: &'a EffectiveId,
        /// The edge field's name.
        name: &'a str,
    },
    /// `all instances` or a lookup: the population it names, if one.
    Population {
        /// The named population (`M::P`), when the operand names one.
        named: Option<&'a DeclarationKey>,
        /// The node's static type.
        value_type: &'a ValueType,
    },
    /// A local slot.
    Local(usize),
    /// A node that reads through its operand without changing it.
    Wrap(N),
    /// A form with no footprint rule.
    Unsupported(&'static str),
    /// A form that reads nothing of its own.
    Other,
}

/// A node of an expression tree an atom footprint is derived from.
pub trait AtomNode<'a>: Copy {
    /// The allocation-free child iterator for this node.
    type Children: DoubleEndedIterator<Item = Self> + ExactSizeIterator;

    /// What the node reads.
    fn form(self) -> AtomForm<'a, Self>;
    /// The node's operands.
    #[implements("NFR-141-AC-6")]
    fn children(self) -> Self::Children;
}

impl<'a> AtomNode<'a> for CheckedNode<'a> {
    type Children = super::ir::CheckedChildren<'a>;

    fn form(self) -> AtomForm<'a, Self> {
        atom_form(
            self.kind(),
            self.value_type(),
            |child| self.at(child),
            |child| self.at(child).kind(),
        )
    }

    #[implements("NFR-141-AC-6")]
    fn children(self) -> Self::Children {
        CheckedNode::children_iter(self)
    }
}

/// FR-156 "Atom footprints" over any [`ReadNode`] tree: [`derive_atom_reads`]
/// and the package route's derivation for a state-graph predicate's reader
/// projection are this one function.
///
/// # Errors
///
/// As [`derive_atom_reads`].
#[implements("FR-156-AC-6")]
pub fn derive_atom_reads_over<'a, N: ReadNode<'a>>(
    types: &'a TypeEnvironment,
    model: &'a StateModel,
    receivers: &[usize],
    root: N,
) -> Result<BTreeSet<SymbolicLocation>, FootprintRefusal> {
    let reader = Reader::new(types, model)?;
    let scope = BodyScope {
        name: "holds",
        receivers,
        binds_result: false,
        parameters: &[],
        observed: Observed::None,
        observation: Observation::Current,
    };
    Ok(reader
        .body_reads(&scope, root)?
        .into_iter()
        .map(|(location, _)| location)
        .collect())
}

/// What a node of kind `kind` reads, for any tree whose children are `Child`
/// handles: `at` makes a node of a child and `kind_of` is the kind of a
/// child, so the one rule serves every [`AtomNode`] source.
pub fn atom_form<'a, C: Copy, L, N>(
    kind: &'a NodeKind<C, L>,
    value_type: &'a ValueType,
    at: impl Fn(C) -> N,
    kind_of: impl Fn(C) -> &'a NodeKind<C, L>,
) -> AtomForm<'a, N> {
    match kind {
        NodeKind::Attribute {
            reference, field, ..
        } => AtomForm::Attribute {
            reference: at(*reference),
            owner: &field.owner,
            name: &field.name,
        },
        NodeKind::Reaches { edge, .. } => AtomForm::Reaches {
            owner: &edge.owner,
            name: &edge.name,
        },
        NodeKind::AllInstances { population } | NodeKind::Lookup { population, .. } => {
            AtomForm::Population {
                named: match kind_of(*population) {
                    NodeKind::NamedPopulation { population, .. } => Some(population),
                    _ => None,
                },
                value_type,
            }
        }
        NodeKind::Local(slot) => AtomForm::Local(*slot),
        NodeKind::Value(operand) | NodeKind::Coerce(operand, _) => AtomForm::Wrap(at(*operand)),
        NodeKind::Navigate { .. } => AtomForm::Unsupported("relationship navigation"),
        NodeKind::ReachesEnd { .. } => AtomForm::Unsupported("relationship reachability"),
        NodeKind::Call { .. } | NodeKind::ImportedCall { .. } => {
            AtomForm::Unsupported("function call")
        }
        NodeKind::Dispatch { .. } => AtomForm::Unsupported("dispatched call"),
        NodeKind::ProtocolReference { .. } => AtomForm::Unsupported("protocol reference"),
        _ => AtomForm::Other,
    }
}

/// Every node under `root`, root excluded, in pre-order.
#[implements("FR-356-AC-11")]
fn descendants<'a, N: ReadNode<'a>>(root: N) -> Vec<N> {
    let mut found = Vec::new();
    let mut pending: Vec<N> = root.children().rev().collect();
    while let Some(node) = pending.pop() {
        found.push(node);
        pending.extend(node.children().rev());
    }
    found
}

/// FR-356-AC-9, FR-356-AC-11, TC-902: the callee-body walks of the footprint
/// derivation keep the native stack constant. The old recursive bodies stay
/// here as the oracles.
#[cfg(test)]
mod stack_safe {
    use super::*;
    use crate::model::accounting::ModelNormalizationLimits;
    use crate::small_stack::on_small_stack;
    use ix_trace_rs::trace;

    type Kind = NodeKind<usize, ()>;

    /// A call-graph fixture: a flat arena of nodes and the root node of each
    /// function body, so building and dropping it never recurses.
    struct Arena {
        kinds: Vec<Kind>,
        value_type: ValueType,
        bodies: Vec<usize>,
        tables: Vec<Vec<usize>>,
    }

    impl Arena {
        fn new() -> Self {
            Self {
                kinds: Vec::new(),
                value_type: ValueType::Boolean,
                bodies: Vec::new(),
                tables: Vec::new(),
            }
        }

        fn push(&mut self, kind: Kind) -> usize {
            self.kinds.push(kind);
            self.kinds.len() - 1
        }

        fn call(&mut self, function: usize) -> usize {
            self.push(NodeKind::Call {
                function,
                arguments: Vec::new(),
            })
        }

        fn named_population(&mut self) -> usize {
            self.push(NodeKind::NamedPopulation {
                population: DeclarationKey {
                    package: "t".to_owned(),
                    node: "Pop".to_owned(),
                },
                members: Vec::new(),
            })
        }
    }

    #[derive(Clone, Copy)]
    struct Tree<'a> {
        arena: &'a Arena,
        at: usize,
    }

    impl<'a> ReadNode<'a> for Tree<'a> {
        type Child = usize;
        type Literal = ();
        type Children = std::vec::IntoIter<Self>;

        fn kind(self) -> &'a Kind {
            &self.arena.kinds[self.at]
        }

        fn at(self, child: usize) -> Self {
            Self {
                arena: self.arena,
                at: child,
            }
        }

        fn value_type(self) -> &'a ValueType {
            &self.arena.value_type
        }

        fn location(self) -> Option<&'a Location> {
            None
        }

        fn children(self) -> Self::Children {
            let children: Vec<usize> = match self.kind() {
                NodeKind::Value(child) | NodeKind::Not(child) => vec![*child],
                NodeKind::Call { arguments, .. } => arguments.clone(),
                NodeKind::AllInstances { population } => vec![*population],
                NodeKind::Dispatch {
                    receiver,
                    arguments,
                    ..
                } => std::iter::once(*receiver)
                    .chain(arguments.iter().copied())
                    .collect(),
                _ => Vec::new(),
            };
            children
                .into_iter()
                .map(|child| self.at(child))
                .collect::<Vec<_>>()
                .into_iter()
        }

        fn callee(self, _graph: Option<&'a FslCheckedGraph>, function: usize) -> Option<Self> {
            self.arena.bodies.get(function).map(|root| self.at(*root))
        }

        fn dispatch_functions(self, _graph: Option<&'a FslCheckedGraph>) -> Option<Vec<usize>> {
            match self.kind() {
                NodeKind::Dispatch { table, .. } => self.arena.tables.get(*table).cloned(),
                _ => None,
            }
        }
    }

    fn scope() -> BodyScope<'static> {
        BodyScope {
            name: "t",
            receivers: &[0],
            binds_result: false,
            parameters: &[],
            observed: Observed::None,
            observation: Observation::Current,
        }
    }

    fn with_reader<R>(run: impl FnOnce(&Reader<'_>) -> R) -> R {
        let types = TypeEnvironment::default();
        let model = StateModel::from_views(
            std::iter::empty(),
            &types,
            ModelNormalizationLimits::default(),
        );
        let reader = Reader::new(&types, &model).expect("an empty model has no populations");
        run(&reader)
    }

    impl<'a> Reader<'a> {
        fn call_reads_recursive<N: ReadNode<'a>>(
            &self,
            call: N,
            index: usize,
            visiting: &mut BTreeSet<usize>,
        ) -> bool {
            if !visiting.insert(index) {
                return false;
            }
            let Some(body) = call.callee(self.graph, index) else {
                visiting.remove(&index);
                return false;
            };
            let safe =
                std::iter::once(body)
                    .chain(descendants(body))
                    .all(|node| match node.kind() {
                        NodeKind::Attribute { .. }
                        | NodeKind::Reaches { .. }
                        | NodeKind::AllInstances { .. }
                        | NodeKind::Lookup { .. }
                        | NodeKind::ReferenceLiteral { .. }
                        | NodeKind::Navigate { .. }
                        | NodeKind::ReachesEnd { .. }
                        | NodeKind::ProtocolReference { .. }
                        | NodeKind::ImportedCall { .. }
                        | NodeKind::Dispatch { .. } => false,
                        NodeKind::Call { function, .. } => {
                            self.call_reads_recursive(node, *function, visiting)
                        }
                        _ => true,
                    });
            visiting.remove(&index);
            safe
        }

        fn function_body_reads_recursive<N: ReadNode<'a>>(
            &self,
            scope: &BodyScope<'_>,
            call: N,
            index: usize,
            call_bindings: Vec<Holder>,
            visiting: &mut BTreeSet<(usize, Vec<Holder>)>,
            reads: &mut Vec<(SymbolicLocation, Observation)>,
        ) -> Result<(), FootprintRefusal> {
            let unsupported = || FootprintRefusal::UnsupportedForm {
                clause: scope.name.to_owned(),
                form: "function call",
            };
            let Some(body) = call.callee(self.graph, index) else {
                return Err(unsupported());
            };
            self.walk_reads_recursive(scope, body, &call_bindings, visiting, reads)
        }

        fn walk_reads_recursive<N: ReadNode<'a>>(
            &self,
            scope: &BodyScope<'_>,
            root: N,
            bindings: &[Holder],
            visiting: &mut BTreeSet<(usize, Vec<Holder>)>,
            reads: &mut Vec<(SymbolicLocation, Observation)>,
        ) -> Result<(), FootprintRefusal> {
            let mut pending = vec![root];
            while let Some(node) = pending.pop() {
                let observation = scope.observation_of(node.location());
                let unsupported = |form| FootprintRefusal::UnsupportedForm {
                    clause: scope.name.to_owned(),
                    form,
                };
                match node.kind() {
                    NodeKind::Attribute {
                        reference, field, ..
                    } => {
                        let field = self.field_key(field.owner.clone(), &field.name)?;
                        reads.push((
                            match self.holder(scope, node.at(*reference), bindings) {
                                Holder::Receiver => SymbolicLocation::Field {
                                    object: FootprintObject::Receiver,
                                    field,
                                },
                                Holder::Parameter(name) => SymbolicLocation::Field {
                                    object: FootprintObject::Param(name),
                                    field,
                                },
                                Holder::Other => SymbolicLocation::AnyField { field },
                            },
                            observation,
                        ));
                    }
                    NodeKind::Reaches { edge, .. } => reads.push((
                        SymbolicLocation::AnyField {
                            field: self.field_key(edge.owner.clone(), &edge.name)?,
                        },
                        observation,
                    )),
                    NodeKind::ReferenceLiteral {
                        object_type,
                        identity,
                    } => {
                        if let Some(populations) = self.reference_literals.and_then(|literals| {
                            literals.get(&(object_type.clone(), identity.clone()))
                        }) {
                            reads.extend(populations.iter().map(|population| {
                                (
                                    SymbolicLocation::AnyMembership {
                                        population: population.clone(),
                                    },
                                    observation,
                                )
                            }));
                        }
                    }
                    NodeKind::Navigate { relationship, .. } => {
                        reads.push((
                            SymbolicLocation::AnyField {
                                field: relationship.clone(),
                            },
                            observation,
                        ));
                        let mut targets = Vec::new();
                        referenced_types(node.value_type(), &mut targets);
                        for target in targets {
                            reads.extend(self.populations_relating(target).map(|population| {
                                (
                                    SymbolicLocation::AnyMembership {
                                        population: population.clone(),
                                    },
                                    observation,
                                )
                            }));
                        }
                    }
                    NodeKind::Call { function, .. } => {
                        if self.call_reads_recursive(node, *function, &mut BTreeSet::new()) {
                            pending.extend(node.children());
                            continue;
                        }
                        let NodeKind::Call { arguments, .. } = node.kind() else {
                            unreachable!()
                        };
                        let call_bindings = arguments
                            .iter()
                            .map(|argument| self.holder(scope, node.at(*argument), bindings))
                            .collect::<Vec<_>>();
                        pending.extend(arguments.iter().map(|argument| node.at(*argument)));
                        let key = (*function, call_bindings.clone());
                        if visiting.insert(key.clone()) {
                            let result = self.function_body_reads_recursive(
                                scope,
                                node,
                                *function,
                                call_bindings,
                                visiting,
                                reads,
                            );
                            visiting.remove(&key);
                            result?;
                        }
                    }
                    NodeKind::Dispatch {
                        receiver,
                        arguments,
                        ..
                    } => {
                        let mut actuals = Vec::with_capacity(arguments.len() + 1);
                        actuals.push(*receiver);
                        actuals.extend(arguments.iter().copied());
                        pending.extend(actuals.iter().map(|actual| node.at(*actual)));
                        let Some(functions) = node.dispatch_functions(self.graph) else {
                            return Err(unsupported("dispatched call"));
                        };
                        for function in functions {
                            let call_bindings = actuals
                                .iter()
                                .map(|argument| self.holder(scope, node.at(*argument), bindings))
                                .collect::<Vec<_>>();
                            let key = (function, call_bindings.clone());
                            if visiting.insert(key.clone()) {
                                let result = self.function_body_reads_recursive(
                                    scope,
                                    node,
                                    function,
                                    call_bindings,
                                    visiting,
                                    reads,
                                );
                                visiting.remove(&key);
                                result?;
                            }
                        }
                    }
                    NodeKind::AllInstances { population } | NodeKind::Lookup { population, .. }
                        if let NodeKind::NamedPopulation { population, .. } =
                            node.at(*population).kind() =>
                    {
                        reads.push((
                            SymbolicLocation::AnyMembership {
                                population: population.clone(),
                            },
                            observation,
                        ));
                    }
                    NodeKind::AllInstances { .. } | NodeKind::Lookup { .. } => {
                        let mut targets = Vec::new();
                        referenced_types(node.value_type(), &mut targets);
                        for target in targets {
                            reads.extend(self.populations_relating(target).map(|population| {
                                (
                                    SymbolicLocation::AnyMembership {
                                        population: population.clone(),
                                    },
                                    observation,
                                )
                            }));
                        }
                    }
                    NodeKind::Local(slot)
                        if bindings.is_empty() && scope.binds_result && *slot == 1 =>
                    {
                        let mut targets = Vec::new();
                        referenced_types(node.value_type(), &mut targets);
                        for target in targets {
                            reads.extend(self.populations_relating(target).map(|population| {
                                (
                                    SymbolicLocation::AnyMembership {
                                        population: population.clone(),
                                    },
                                    Observation::Post,
                                )
                            }));
                        }
                    }
                    NodeKind::ImportedCall { .. } => return Err(unsupported("function call")),
                    NodeKind::ReachesEnd { .. } => {
                        return Err(unsupported("relationship reachability"))
                    }
                    NodeKind::ProtocolReference { .. } => {
                        return Err(unsupported("protocol reference"))
                    }
                    _ => {}
                }
                pending.extend(node.children());
            }
            Ok(())
        }
    }

    /// One function body shape of the enumeration, calling `target`.
    fn body(arena: &mut Arena, shape: usize, target: usize) -> usize {
        match shape {
            0 => arena.push(NodeKind::Local(0)),
            1 => {
                let call = arena.call(target);
                arena.push(NodeKind::Value(call))
            }
            2 => {
                let named = arena.named_population();
                arena.push(NodeKind::AllInstances { population: named })
            }
            3 => {
                let argument = arena.push(NodeKind::Local(0));
                arena.push(NodeKind::Call {
                    function: target,
                    arguments: vec![argument],
                })
            }
            4 => {
                let call = arena.call(target);
                arena.push(NodeKind::AllInstances { population: call })
            }
            5 => arena.push(NodeKind::ProtocolReference { protocol: 0 }),
            6 => {
                let receiver = arena.push(NodeKind::Local(0));
                arena.tables.push(vec![target, (target + 1) % 3]);
                arena.push(NodeKind::Dispatch {
                    receiver,
                    table: arena.tables.len() - 1,
                    operation: 0,
                    arguments: Vec::new(),
                })
            }
            // A dispatch whose table names no functions: the refusal.
            8 => {
                let receiver = arena.push(NodeKind::Local(0));
                arena.push(NodeKind::Dispatch {
                    receiver,
                    table: usize::MAX,
                    operation: 0,
                    arguments: Vec::new(),
                })
            }
            _ => {
                let call = arena.call(target);
                let named = arena.named_population();
                let all = arena.push(NodeKind::AllInstances { population: named });
                arena.push(NodeKind::Connective(
                    filament_checked::node::Connective::And,
                    filament_checked::node::ConnectiveOrigin::Authored,
                    call,
                    all,
                ))
            }
        }
    }

    /// Every three-function call graph over the body shapes and targets (the
    /// fourth target names no function, and one shape dispatches through a
    /// table of none, so both refusals and the `visiting` release after the
    /// first are compared),
    /// with a root call of function 0, run through the new walks and the old
    /// recursive bodies: same result, same reads in the same order, same
    /// `visiting` afterwards, and the same answer of the call scan for each
    /// function.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_call_reads_matches_recursive() {
        const SHAPES: usize = 9;
        let options = SHAPES * 4;
        let mut checked = 0_usize;
        with_reader(|reader| {
            for code in 0..options.pow(3) {
                let mut arena = Arena::new();
                let mut rest = code;
                for _ in 0..3 {
                    let (shape, target) = ((rest % options) % SHAPES, (rest % options) / SHAPES);
                    rest /= options;
                    let root = body(&mut arena, shape, target);
                    arena.bodies.push(root);
                }
                let root = arena.call(0);
                let tree = Tree {
                    arena: &arena,
                    at: root,
                };
                for function in 0..3 {
                    assert_eq!(
                        reader.call_reads_no_model_state(tree, function, &mut BTreeSet::new()),
                        reader.call_reads_recursive(tree, function, &mut BTreeSet::new()),
                        "call scan of function {function}, graph {code}"
                    );
                }
                let (mut new_visiting, mut old_visiting) = (BTreeSet::new(), BTreeSet::new());
                let (mut new_reads, mut old_reads) = (Vec::new(), Vec::new());
                let new = reader.walk_reads(&scope(), tree, &[], &mut new_visiting, &mut new_reads);
                let old = reader.walk_reads_recursive(
                    &scope(),
                    tree,
                    &[],
                    &mut old_visiting,
                    &mut old_reads,
                );
                assert_eq!(new, old, "walk result, graph {code}");
                assert_eq!(new_reads, old_reads, "reads, graph {code}");
                assert_eq!(new_visiting, old_visiting, "visiting, graph {code}");
                checked += 1;
            }
        });
        assert_eq!(checked, options.pow(3));
    }

    const DEPTH: usize = 100_000;

    /// A chain of `DEPTH` function bodies, each calling the next, ending in
    /// `bottom`: the call scan descends the whole chain, and so does the read
    /// walk, whose bodies lead with a forbidden node so each level's scan
    /// stops at once (a scan of the whole remaining chain per level would be
    /// quadratic).
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_call_reads_deep() {
        on_small_stack(|| {
            with_reader(|reader| {
                // The call scan: `Value(Call next)` per level.
                for forbidden_bottom in [false, true] {
                    let mut arena = Arena::new();
                    for function in 0..DEPTH {
                        let call = arena.call(function + 1);
                        let root = arena.push(NodeKind::Value(call));
                        arena.bodies.push(root);
                    }
                    let bottom = if forbidden_bottom {
                        arena.push(NodeKind::ProtocolReference { protocol: 0 })
                    } else {
                        arena.push(NodeKind::Local(0))
                    };
                    arena.bodies.push(bottom);
                    let root = arena.call(0);
                    let tree = Tree {
                        arena: &arena,
                        at: root,
                    };
                    assert_eq!(
                        reader.call_reads_no_model_state(tree, 0, &mut BTreeSet::new()),
                        !forbidden_bottom
                    );
                }
                // The read walk: `AllInstances(Call next)` per level, a
                // named population read at the bottom.
                let mut arena = Arena::new();
                for function in 0..DEPTH {
                    let call = arena.call(function + 1);
                    let root = arena.push(NodeKind::AllInstances { population: call });
                    arena.bodies.push(root);
                }
                let named = arena.named_population();
                let bottom = arena.push(NodeKind::AllInstances { population: named });
                arena.bodies.push(bottom);
                let root = arena.call(0);
                let tree = Tree {
                    arena: &arena,
                    at: root,
                };
                let mut visiting = BTreeSet::new();
                let mut reads = Vec::new();
                reader
                    .walk_reads(&scope(), tree, &[], &mut visiting, &mut reads)
                    .expect("the chain reads");
                assert_eq!(reads.len(), 1, "the one read at the bottom of the chain");
                assert!(visiting.is_empty());
            });
        });
    }

    fn object(name: &str) -> EffectiveId {
        EffectiveId::new(None, filament_exact::OriginalDeclarationKey::new("p", name))
    }

    /// `wrapper` (0 option, 1 sequence, 2 map) around `inner`.
    fn wrap(wrapper: usize, inner: ValueType) -> ValueType {
        match wrapper {
            0 => ValueType::Option(std::sync::Arc::new(inner)),
            1 => ValueType::collection(filament_exact::CollectionType::new(
                filament_exact::CollectionKind::Sequence,
                inner,
                None,
            )),
            _ => ValueType::Map(std::sync::Arc::new(
                filament_exact::MapType::new(ValueType::String, inner, None).expect("a leaf key"),
            )),
        }
    }

    /// The old recursive body of `referenced_types`.
    fn referenced_types_recursive(value_type: &ValueType, found: &mut Vec<EffectiveId>) {
        match value_type {
            ValueType::Reference(target) => found.push(target.clone()),
            ValueType::Option(payload) => referenced_types_recursive(payload, found),
            ValueType::Collection(collection) => {
                referenced_types_recursive(collection.element(), found);
            }
            ValueType::Map(map) => referenced_types_recursive(map.values(), found),
            _ => {}
        }
    }

    /// The old recursive body of `parameter_target`.
    fn parameter_target_recursive(value_type: &ValueType) -> Option<EffectiveId> {
        match value_type {
            ValueType::Reference(target) => Some(target.clone()),
            ValueType::Option(payload) => parameter_target_recursive(payload),
            _ => None,
        }
    }

    /// Every wrapper stack up to four levels over a reference and over a
    /// non-reference base.
    fn shapes() -> Vec<ValueType> {
        let mut found = vec![ValueType::Reference(object("A")), ValueType::Integer];
        let mut frontier = found.clone();
        for _ in 0..4 {
            frontier = frontier
                .iter()
                .flat_map(|inner| (0..3).map(|wrapper| wrap(wrapper, inner.clone())))
                .collect();
            found.extend(frontier.iter().cloned());
        }
        found
    }

    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_referenced_types_matches_recursive() {
        let shapes = shapes();
        assert!(shapes.len() > 200);
        for shape in &shapes {
            let (mut new, mut old) = (Vec::new(), Vec::new());
            referenced_types(shape, &mut new);
            referenced_types_recursive(shape, &mut old);
            assert_eq!(new, old, "{shape:?}");
        }
        // The found list is appended to, in order.
        let mut found = vec![object("Before")];
        referenced_types(&shapes[0], &mut found);
        assert_eq!(found, vec![object("Before"), object("A")]);
    }

    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_referenced_types_deep() {
        on_small_stack(|| {
            let mut deep = ValueType::Reference(object("A"));
            for level in 0..DEPTH {
                deep = wrap(level % 3, deep);
            }
            let mut found = Vec::new();
            referenced_types(&deep, &mut found);
            assert_eq!(found, vec![object("A")]);
        });
    }

    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_parameter_target_matches_recursive() {
        for shape in shapes() {
            assert_eq!(
                parameter_target(&shape),
                parameter_target_recursive(&shape),
                "{shape:?}"
            );
        }
    }

    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_parameter_target_deep() {
        on_small_stack(|| {
            let mut deep = ValueType::Reference(object("A"));
            for _ in 0..DEPTH {
                deep = wrap(0, deep);
            }
            assert_eq!(parameter_target(&deep), Some(object("A")));
        });
    }
}
