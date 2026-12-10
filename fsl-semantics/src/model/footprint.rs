// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-155 "Derivation": the symbolic read, write and enabling footprints of a
//! model operation, derived from its checked `pre` and `post` clause bodies
//! and its frame with the receiver and the parameters left symbolic.
//!
//! The locations and their derivation are FSpec FR-383's. A location here
//! names an object by its role in the operation ([`FootprintObject`]); the
//! engine instantiates the roles per transition identity.

use filament_checked::model::state_clause::CheckedStateClause;
use std::collections::{BTreeMap, BTreeSet};

use filament_exact::{EffectiveId, NodeKey, ValueType};
use filament_semantic_value::declaration::TypeEnvironment;
use filament_semantic_value::location::ExpressionLocation as Location;
use ix_trace_rs::implements;

use crate::model::state::StateModel;
use filament_checked::key::DeclarationKey;
use filament_checked::model::observation::Observation;
use filament_checked::model::operation::OperationDeclaration;
use filament_checked::node::NodeKind;
use filament_checked::CheckedNode;

mod observation;
mod read_node;

pub use observation::admit_location_match_with_work;
pub(crate) use observation::{
    location_equal_with_work, observation_of_read_with_work, observed_reads,
    observed_reads_with_budget, observations_of,
};

pub use read_node::{
    derive_constraint_reads_over, derive_guard_reads_over, derive_node_reads_over,
    derive_node_reads_over_with_budget, derive_selected_footprint_over, derive_slot_reads_over,
    pre_observed_locations, reference_literals_of, reference_literals_of_with_budget, ClauseBody,
    ClauseParameters, PackageOperation, ReadNode,
};
pub use read_node::{
    derive_footprint_over_selecting_with_budget, derive_selected_footprint_over_with_budget,
};
pub use read_node::{pre_observed_locations_with_budget, PreReadLocations};

/// Checked source data needed by the model-owned footprint derivation.
/// Implementations remain in the checking layer, which owns checked graphs.
pub trait FootprintGraph {
    /// The type environment used to check the graph.
    fn footprint_types(&self) -> &TypeEnvironment;
    /// The checked state clauses in source order.
    fn footprint_state_clauses(&self) -> &[CheckedStateClause];
    /// The body of a checked function by its stable index.
    fn footprint_function_body(&self, index: usize) -> Option<CheckedNode<'_>>;
    /// The dispatched bodies and preconditions linked to this application.
    fn footprint_dispatch_functions(&self, application: CheckedNode<'_>) -> Option<Vec<usize>>;
    /// The same dispatch lookup with the original caller's work admission.
    fn footprint_dispatch_functions_with_budget(
        &self,
        application: CheckedNode<'_>,
        budget: &mut dyn FootprintBudget,
    ) -> Result<Option<Vec<usize>>, FootprintDerivationError>;
}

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

/// The actual caller's primitive admission plus native-node comparison work.
/// This capability creates no grant or counters. `count` comes from the next
/// original lookup/order operation's actual key pairs, not a byte-size claim.
#[implements("FR-226-AC-13")]
pub trait FootprintBudget: filament_exact::IntegerDecimalBudget {
    /// Admit native comparison work before original collection/comparator code.
    ///
    /// # Errors
    /// The caller retains the first original typed refusal before this marker.
    fn admit_node_comparisons(
        &mut self,
        left: &NodeKey,
        right: &NodeKey,
        count: usize,
    ) -> Result<(), filament_exact::ReservationDenied>;
}

/// A checked graph lookup's budget (FR-400 "Graph lookups and work charges")
/// over a caller's [`FootprintBudget`]: its work is that budget's work and its
/// key comparisons are that budget's node comparisons.
#[derive(Debug)]
pub struct GraphFootprint<'a, B: ?Sized>(pub &'a mut B);

impl<B: FootprintBudget + ?Sized> filament_checked::budget::GraphBudget for GraphFootprint<'_, B> {
    type Error = filament_exact::ReservationDenied;

    fn work(&mut self, units: u64) -> Result<(), Self::Error> {
        self.0.work(units)
    }

    #[implements("FR-226-AC-13")]
    fn compare(&mut self, left: &NodeKey, right: &NodeKey, count: u64) -> Result<(), Self::Error> {
        let count = usize::try_from(count).map_err(|_| filament_exact::ReservationDenied)?;
        self.0.admit_node_comparisons(left, right, count)
    }
}

/// A caller-funded static derivation stopped before its next operation.
/// The original owner retains the detailed budget denial; it is never turned
/// into a semantic footprint refusal or a replacement model verdict.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum FootprintDerivationError {
    /// The original static FR-155/FR-383 footprint refusal.
    #[error(transparent)]
    Refused(#[from] FootprintRefusal),
    /// The actual caller reservation/work hook denied; its cause stays there.
    #[error("footprint admission denied")]
    Denied,
    /// The actual native temporary/output reservation failed.
    #[error("footprint allocation of {requested} bytes failed")]
    Allocation {
        /// Requested allocation size in bytes.
        requested: usize,
    },
    /// A planned logical length/work amount is not representable.
    #[error("footprint size overflow")]
    SizeOverflow,
}

/// Borrows the actual caller adapter. It owns no allowance or counters.
pub(crate) struct FootprintAdmission<'budget> {
    budget: std::cell::RefCell<&'budget mut dyn FootprintBudget>,
}

impl<'budget> FootprintAdmission<'budget> {
    #[implements("FR-226-AC-13")]
    pub(crate) fn new(budget: &'budget mut dyn FootprintBudget) -> Self {
        Self {
            budget: std::cell::RefCell::new(budget),
        }
    }

    pub(crate) fn into_budget(self) -> &'budget mut dyn FootprintBudget {
        self.budget.into_inner()
    }

    #[implements("FR-226-AC-13")]
    pub(crate) fn work(&self, units: usize) -> Result<(), FootprintDerivationError> {
        let units = u64::try_from(units).map_err(|_| FootprintDerivationError::SizeOverflow)?;
        self.visit(units)
    }

    pub(crate) fn visit(&self, units: u64) -> Result<(), FootprintDerivationError> {
        self.budget
            .borrow_mut()
            .work(units)
            .map_err(|_| FootprintDerivationError::Denied)
    }

    pub(crate) fn admit_node_comparisons(
        &self,
        left: &NodeKey,
        right: &NodeKey,
        count: usize,
    ) -> Result<(), FootprintDerivationError> {
        self.budget
            .borrow_mut()
            .admit_node_comparisons(left, right, count)
            .map_err(|_| FootprintDerivationError::Denied)
    }

    #[implements("FR-226-AC-13")]
    pub(super) fn reserve(&self, bytes: usize) -> Result<(), FootprintDerivationError> {
        self.budget
            .borrow_mut()
            .reserve(bytes)
            .map_err(|_| FootprintDerivationError::Denied)
    }

    #[implements("FR-226-AC-13")]
    pub(crate) fn push<T>(
        &self,
        values: &mut Vec<T>,
        value: T,
    ) -> Result<(), FootprintDerivationError> {
        self.work(1)?;
        let requested = values
            .len()
            .checked_add(1)
            .and_then(|n| n.checked_mul(std::mem::size_of::<T>()))
            .ok_or(FootprintDerivationError::SizeOverflow)?;
        // Logical storage is the new owned slot, not allocator spare capacity.
        // Every real reservation happens after the same caller admits it.
        self.reserve(std::mem::size_of::<T>())?;
        values
            .try_reserve_exact(1)
            .map_err(|_| FootprintDerivationError::Allocation { requested })?;
        values.push(value);
        Ok(())
    }

    #[implements("FR-226-AC-13")]
    fn text(&self, value: &str) -> Result<String, FootprintDerivationError> {
        self.work(value.len())?;
        self.reserve(value.len())?;
        let mut output = String::new();
        output.try_reserve_exact(value.len()).map_err(|_| {
            FootprintDerivationError::Allocation {
                requested: value.len(),
            }
        })?;
        output.push_str(value);
        Ok(output)
    }

    #[implements("FR-226-AC-13")]
    fn effective(&self, value: &EffectiveId) -> Result<EffectiveId, FootprintDerivationError> {
        for part in value.owner_chain() {
            self.work(1)?;
            self.work(part.package().len())?;
            self.work(part.node().len())?;
        }
        value
            .try_clone_with(&mut |bytes| self.budget.borrow_mut().reserve(bytes))
            .map_err(|error| match error {
                filament_exact::IdentityCopyError::Policy(_) => FootprintDerivationError::Denied,
                filament_exact::IdentityCopyError::Allocation { requested }
                | filament_exact::IdentityCopyError::Capacity { requested } => {
                    FootprintDerivationError::Allocation { requested }
                }
            })
    }

    #[implements("FR-226-AC-13")]
    fn declaration(
        &self,
        value: &DeclarationKey,
    ) -> Result<DeclarationKey, FootprintDerivationError> {
        Ok(DeclarationKey {
            package: self.text(&value.package)?,
            node: self.text(&value.node)?,
        })
    }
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
    graph: &dyn FootprintGraph,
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
    graph: &dyn FootprintGraph,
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
    graph: &dyn FootprintGraph,
    model: &StateModel,
    receiver_type: EffectiveId,
    declaring: EffectiveId,
    operation: &OperationDeclaration,
    arguments: &[(String, EffectiveId)],
    reference_literals: &ReferenceLiterals,
    select: &dyn Fn(NodeKey) -> bool,
) -> Result<SymbolicFootprint, FootprintRefusal> {
    derive_from(
        graph.footprint_types(),
        graph.footprint_state_clauses(),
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
    graph: &dyn FootprintGraph,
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
    graph: &dyn FootprintGraph,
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
        clauses: source_clauses(graph.footprint_state_clauses())?,
        receiver_type,
        declaring,
        operation,
        arguments,
    };
    derivation.run(select)
}

/// The state clauses of a checked package as a derivation reads them.
fn source_clauses(
    clauses: &[CheckedStateClause],
) -> Result<Vec<DerivationClause<'_, CheckedNode<'_>>>, FootprintRefusal> {
    source_clauses_using(clauses, &LegacyFootprint)
}

fn source_clauses_using<'clause, P: FootprintProvision>(
    clauses: &'clause [CheckedStateClause],
    provision: &P,
) -> Result<Vec<DerivationClause<'clause, CheckedNode<'clause>>>, P::Error> {
    let mut found = Vec::new();
    for clause in clauses {
        provision.visit(1)?;
        provision.push(
            &mut found,
            DerivationClause {
                identity: &clause.identity(),
                owner: clause
                    .operation()
                    .map(|owner| (owner.declaring(), owner.declaration().name())),
                scope: BodyScope::of_clause(clause),
                root: clause.body().root(),
            },
        )?;
    }
    Ok(found)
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
    graph: Option<&dyn FootprintGraph>,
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
        clauses: source_clauses(clauses)?,
        receiver_type,
        declaring,
        operation,
        arguments,
    };
    derivation.run(select)
}

/// Admission/copy policy for the same original metadata derivation. The
/// ordinary route has its existing allocation behavior, not another grant.
trait FootprintProvision {
    type Error: From<FootprintRefusal>;
    fn visit(&self, units: u64) -> Result<(), Self::Error>;
    fn push<T>(&self, values: &mut Vec<T>, value: T) -> Result<(), Self::Error>;
    fn text(&self, value: &str) -> Result<String, Self::Error>;
    fn field_path(&self, owner: &str, name: &str) -> Result<String, Self::Error>;
    fn declaration(&self, value: &DeclarationKey) -> Result<DeclarationKey, Self::Error>;
    fn effective(&self, value: &EffectiveId) -> Result<EffectiveId, Self::Error>;
    fn bytes(&self, value: &[u8]) -> Result<Vec<u8>, Self::Error>;
    fn insert(
        &self,
        set: &mut BTreeSet<SymbolicLocation>,
        value: SymbolicLocation,
    ) -> Result<(), Self::Error>;

    fn conforms(
        &self,
        types: &TypeEnvironment,
        sub: &EffectiveId,
        sup: &EffectiveId,
    ) -> Result<bool, Self::Error>;
    fn observation(
        &self,
        scope: &BodyScope<'_>,
        location: Option<&Location>,
    ) -> Result<Observation, Self::Error>;
    fn dispatch<'a, N: ReadNode<'a>>(
        &self,
        node: N,
        graph: Option<&'a dyn FootprintGraph>,
    ) -> Result<Option<Vec<usize>>, Self::Error>;

    fn population_order(
        &self,
        rows: &mut [(&DeclarationKey, &[DeclarationKey])],
    ) -> Result<(), Self::Error>;
}

struct LegacyFootprint;

impl FootprintProvision for LegacyFootprint {
    type Error = FootprintRefusal;
    fn visit(&self, _: u64) -> Result<(), Self::Error> {
        Ok(())
    }
    fn push<T>(&self, values: &mut Vec<T>, value: T) -> Result<(), Self::Error> {
        values.push(value);
        Ok(())
    }
    fn text(&self, value: &str) -> Result<String, Self::Error> {
        Ok(value.to_owned())
    }
    fn field_path(&self, owner: &str, name: &str) -> Result<String, Self::Error> {
        Ok(format!("{owner}/{name}"))
    }
    fn declaration(&self, value: &DeclarationKey) -> Result<DeclarationKey, Self::Error> {
        Ok(value.clone())
    }
    fn effective(&self, value: &EffectiveId) -> Result<EffectiveId, Self::Error> {
        Ok(value.clone())
    }
    fn bytes(&self, value: &[u8]) -> Result<Vec<u8>, Self::Error> {
        Ok(value.to_vec())
    }
    fn insert(
        &self,
        set: &mut BTreeSet<SymbolicLocation>,
        value: SymbolicLocation,
    ) -> Result<(), Self::Error> {
        set.insert(value);
        Ok(())
    }
    fn conforms(
        &self,
        types: &TypeEnvironment,
        sub: &EffectiveId,
        sup: &EffectiveId,
    ) -> Result<bool, Self::Error> {
        Ok(types.conforms(sub.clone(), sup.clone()))
    }
    fn observation(
        &self,
        scope: &BodyScope<'_>,
        location: Option<&Location>,
    ) -> Result<Observation, Self::Error> {
        Ok(scope.observation_of(location))
    }
    fn dispatch<'a, N: ReadNode<'a>>(
        &self,
        node: N,
        graph: Option<&'a dyn FootprintGraph>,
    ) -> Result<Option<Vec<usize>>, Self::Error> {
        Ok(node.dispatch_functions(graph))
    }
    fn population_order(
        &self,
        rows: &mut [(&DeclarationKey, &[DeclarationKey])],
    ) -> Result<(), Self::Error> {
        rows.sort_by(|left, right| left.0.cmp(right.0));
        Ok(())
    }
}

impl FootprintProvision for FootprintAdmission<'_> {
    type Error = FootprintDerivationError;
    fn visit(&self, units: u64) -> Result<(), Self::Error> {
        self.budget
            .borrow_mut()
            .work(units)
            .map_err(|_| FootprintDerivationError::Denied)
    }
    fn push<T>(&self, values: &mut Vec<T>, value: T) -> Result<(), Self::Error> {
        FootprintAdmission::push(self, values, value)
    }
    fn text(&self, value: &str) -> Result<String, Self::Error> {
        FootprintAdmission::text(self, value)
    }
    fn field_path(&self, owner: &str, name: &str) -> Result<String, Self::Error> {
        let bytes = owner
            .len()
            .checked_add(1)
            .and_then(|n| n.checked_add(name.len()))
            .ok_or(FootprintDerivationError::SizeOverflow)?;
        self.work(bytes)?;
        self.reserve(bytes)?;
        let mut found = String::new();
        found
            .try_reserve_exact(bytes)
            .map_err(|_| FootprintDerivationError::Allocation { requested: bytes })?;
        found.push_str(owner);
        found.push('/');
        found.push_str(name);
        Ok(found)
    }
    fn declaration(&self, value: &DeclarationKey) -> Result<DeclarationKey, Self::Error> {
        FootprintAdmission::declaration(self, value)
    }
    fn effective(&self, value: &EffectiveId) -> Result<EffectiveId, Self::Error> {
        FootprintAdmission::effective(self, value)
    }
    fn bytes(&self, value: &[u8]) -> Result<Vec<u8>, Self::Error> {
        self.work(value.len())?;
        self.reserve(value.len())?;
        let mut found = Vec::new();
        found
            .try_reserve_exact(value.len())
            .map_err(|_| FootprintDerivationError::Allocation {
                requested: value.len(),
            })?;
        found.extend_from_slice(value);
        Ok(found)
    }
    fn insert(
        &self,
        set: &mut BTreeSet<SymbolicLocation>,
        value: SymbolicLocation,
    ) -> Result<(), Self::Error> {
        for previous in set.iter() {
            symbolic_comparison(previous, &value, self)?;
            if *previous == value {
                return Ok(());
            }
        }
        // Equality above does not fund a later native ordering lookup.
        for previous in set.iter() {
            symbolic_comparison(previous, &value, self)?;
        }
        self.reserve(256)?;
        set.insert(value);
        Ok(())
    }
    fn conforms(
        &self,
        types: &TypeEnvironment,
        sub: &EffectiveId,
        sup: &EffectiveId,
    ) -> Result<bool, Self::Error> {
        types.conforms_with_work_ref(sub, sup, &mut || self.work(1))
    }
    fn observation(
        &self,
        scope: &BodyScope<'_>,
        location: Option<&Location>,
    ) -> Result<Observation, Self::Error> {
        scope.observation_of_with_budget(location, self)
    }
    fn dispatch<'a, N: ReadNode<'a>>(
        &self,
        node: N,
        graph: Option<&'a dyn FootprintGraph>,
    ) -> Result<Option<Vec<usize>>, Self::Error> {
        node.dispatch_functions_with_budget(graph, &mut **self.budget.borrow_mut())
    }
    fn population_order(
        &self,
        rows: &mut [(&DeclarationKey, &[DeclarationKey])],
    ) -> Result<(), Self::Error> {
        // Stable original declaration-key order, including duplicate keys in
        // original view/record order. Only borrowed references move.
        for at in 1..rows.len() {
            let mut next = at;
            while next > 0 {
                let left = rows[next - 1].0;
                let right = rows[next].0;
                let bytes = left
                    .package
                    .len()
                    .checked_add(left.node.len())
                    .and_then(|n| n.checked_add(right.package.len()))
                    .and_then(|n| n.checked_add(right.node.len()))
                    .and_then(|n| n.checked_add(2))
                    .ok_or(FootprintDerivationError::SizeOverflow)?;
                self.work(bytes)?;
                if !left.cmp(right).is_gt() {
                    break;
                }
                self.work(1)?;
                rows.swap(next - 1, next);
                next -= 1;
            }
        }
        Ok(())
    }
}

/// Admit the actual symbolic key components before an original native Eq/Ord.
/// Symbolic locations contain only fixed variants and owned UTF-8 text, not
/// native node identities; no comparison is reimplemented here.
fn symbolic_comparison<P: FootprintProvision>(
    left: &SymbolicLocation,
    right: &SymbolicLocation,
    provision: &P,
) -> Result<(), P::Error> {
    for location in [left, right] {
        provision.visit(1)?;
        let (key, object) = match location {
            SymbolicLocation::Field { field, object } => (field, Some(object)),
            SymbolicLocation::Membership { population, object } => (population, Some(object)),
            SymbolicLocation::AnyField { field } => (field, None),
            SymbolicLocation::AnyMembership { population } => (population, None),
        };
        for _ in 0..key.package.len() {
            provision.visit(1)?;
        }
        for _ in 0..key.node.len() {
            provision.visit(1)?;
        }
        if let Some(object) = object {
            provision.visit(1)?;
            if let FootprintObject::Param(name) = object {
                for _ in 0..name.len() {
                    provision.visit(1)?;
                }
            }
        }
    }
    Ok(())
}

fn symbolic_copy<P: FootprintProvision>(
    location: &SymbolicLocation,
    provision: &P,
) -> Result<SymbolicLocation, P::Error> {
    let object = |object: &FootprintObject| -> Result<FootprintObject, P::Error> {
        provision.visit(1)?;
        Ok(match object {
            FootprintObject::Receiver => FootprintObject::Receiver,
            FootprintObject::Param(name) => FootprintObject::Param(provision.text(name)?),
        })
    };
    Ok(match location {
        SymbolicLocation::Field {
            field,
            object: holder,
        } => SymbolicLocation::Field {
            field: provision.declaration(field)?,
            object: object(holder)?,
        },
        SymbolicLocation::AnyField { field } => SymbolicLocation::AnyField {
            field: provision.declaration(field)?,
        },
        SymbolicLocation::Membership {
            population,
            object: holder,
        } => SymbolicLocation::Membership {
            population: provision.declaration(population)?,
            object: object(holder)?,
        },
        SymbolicLocation::AnyMembership { population } => SymbolicLocation::AnyMembership {
            population: provision.declaration(population)?,
        },
    })
}

/// One population's ORIGINAL declaration and effective member identities.
/// Borrowed keys/ids remain owned by the same admitted StateModel; this is
/// the existing Reader metadata, not a copied state-model/population table.
struct PopulationTypes<'model> {
    key: &'model DeclarationKey,
    members: Vec<&'model EffectiveId>,
}

#[implements("FR-155-AC-7", "FR-226-AC-13")]
fn populations_using<'model, P: FootprintProvision>(
    model: &'model StateModel,
    provision: &P,
) -> Result<Vec<PopulationTypes<'model>>, P::Error> {
    let mut rows = Vec::new();
    model.try_for_each_population_with_work(
        &mut |units| provision.visit(units),
        &mut |key, members, _symmetric| provision.push(&mut rows, (key, members)),
    )?;
    provision.population_order(&mut rows)?;
    let mut found = Vec::new();
    for (key, member_keys) in rows {
        provision.visit(1)?;
        let mut members = Vec::new();
        for member in member_keys {
            provision.visit(1)?;
            let effective = model
                .type_identity_with_work(member, &mut |units| provision.visit(units))?
                .ok_or(FootprintRefusal::Unresolved {
                    what: "population member type",
                })?;
            provision.push(&mut members, effective)?;
        }
        provision.push(&mut found, PopulationTypes { key, members })?;
    }
    Ok(found)
}

#[implements("FR-155-AC-7")]
fn populations(model: &StateModel) -> Result<Vec<PopulationTypes<'_>>, FootprintRefusal> {
    populations_using(model, &LegacyFootprint)
}

#[implements("FR-155-AC-7", "FR-226-AC-13")]
#[cfg(test)]
fn populations_with_budget<'model>(
    model: &'model StateModel,
    admission: &FootprintAdmission<'_>,
) -> Result<Vec<PopulationTypes<'model>>, FootprintDerivationError> {
    populations_using(model, admission)
}

/// The object types a value of `value_type` can refer to, through options and
/// collections. A reference held inside a record or tuple (`Composite`) is not
/// followed, so a delete-blocking read of such a field is not derived.
fn referenced_types(value_type: &ValueType, found: &mut Vec<EffectiveId>) {
    if let Some(target) = referenced_type(value_type) {
        found.push(target.clone());
    }
}

/// The original rule follows one element/value path and never descends into
/// Composite, so one borrowed target suffices; no temporary target Vec or
/// copied EffectiveId is necessary for an admitted read traversal.
fn referenced_type(value_type: &ValueType) -> Option<&EffectiveId> {
    match referenced_type_using(value_type, &mut || Ok::<(), std::convert::Infallible>(())) {
        Ok(target) => target,
        Err(never) => match never {},
    }
}

fn referenced_type_using<'value, E>(
    mut value_type: &'value ValueType,
    visit: &mut impl FnMut() -> Result<(), E>,
) -> Result<Option<&'value EffectiveId>, E> {
    loop {
        visit()?;
        match value_type {
            ValueType::Reference(target) => return Ok(Some(target)),
            ValueType::Option(payload) => value_type = payload,
            ValueType::Collection(collection) => value_type = collection.element(),
            ValueType::Map(map) => value_type = map.values(),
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
            | ValueType::ClockReference
            | ValueType::Population(_) => return Ok(None),
        }
    }
}

/// The object type a reference or optional-reference parameter binds.
pub(crate) fn parameter_target(value_type: &ValueType) -> Option<EffectiveId> {
    parameter_target_borrowed(value_type).cloned()
}

fn parameter_target_borrowed(value_type: &ValueType) -> Option<&EffectiveId> {
    match parameter_target_using(value_type, &mut || Ok::<(), std::convert::Infallible>(())) {
        Ok(target) => target,
        Err(never) => match never {},
    }
}

fn parameter_target_using<'value, E>(
    mut value_type: &'value ValueType,
    visit: &mut impl FnMut() -> Result<(), E>,
) -> Result<Option<&'value EffectiveId>, E> {
    loop {
        visit()?;
        match value_type {
            ValueType::Reference(target) => return Ok(Some(target)),
            ValueType::Option(payload) => value_type = payload,
            _ => return Ok(None),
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
    graph: &dyn FootprintGraph,
    model: &StateModel,
    over: &(String, ValueType),
    condition: CheckedNode<'_>,
) -> Result<BTreeSet<SymbolicLocation>, FootprintRefusal> {
    let reader = Reader::for_graph(graph, model)?;
    let scope = BodyScope {
        name: "holds",
        receivers: &[0],
        binds_result: false,
        parameters: Parameters::Owned(std::slice::from_ref(over)),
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
    graph: &dyn FootprintGraph,
    model: &StateModel,
    parameters: &[(String, ValueType)],
    condition: CheckedNode<'_>,
) -> Result<BTreeSet<SymbolicLocation>, FootprintRefusal> {
    let reader = Reader::for_graph(graph, model)?;
    let scope = BodyScope {
        name: "guard",
        receivers: &[0],
        binds_result: false,
        parameters: Parameters::Owned(parameters),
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
    graph: &dyn FootprintGraph,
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
        parameters: Parameters::Owned(parameters),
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
    graph: &dyn FootprintGraph,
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
        parameters: Parameters::Owned(parameters),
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
    graph: &dyn FootprintGraph,
    model: &StateModel,
    clause: &CheckedStateClause,
) -> Result<BTreeSet<SymbolicLocation>, FootprintRefusal> {
    let reader = Reader::for_graph(graph, model)?;
    constraint_reads_of(
        &reader,
        &BodyScope::of_clause(clause),
        clause.body().root(),
        clause.context(),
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
            .copied()
            .any(|member| reader.conforms(member.clone(), context.clone()))
        {
            reads.insert(SymbolicLocation::AnyMembership {
                population: DeclarationKey::clone(population.key),
            });
        }
    }
    Ok(reads)
}

#[derive(Clone, Copy)]
enum Parameters<'parameter> {
    Owned(&'parameter [(String, ValueType)]),
    Borrowed(&'parameter [(&'parameter str, &'parameter ValueType)]),
    Projected(&'parameter dyn ClauseParameters),
}
impl<'parameter> Parameters<'parameter> {
    fn get(self, index: usize) -> Option<(&'parameter str, &'parameter ValueType)> {
        match self {
            Self::Owned(values) => values
                .get(index)
                .map(|(name, value_type)| (name.as_str(), value_type)),
            Self::Borrowed(values) => values.get(index).copied(),
            Self::Projected(values) => values.parameter(index),
        }
    }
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
    parameters: Parameters<'c>,
    observed: Observed<'c>,
    observation: Observation,
}

/// Where a body's per-read observations come from: a source clause's own
/// walk, the locations a package projection reads under `pre(..)`, or none.
#[derive(Clone, Copy)]
enum Observed<'c> {
    None,
    Clause(&'c BTreeMap<Location, Observation>),
    Pre(&'c dyn PreReadLocations),
}

impl<'c> BodyScope<'c> {
    fn of_clause(clause: &'c CheckedStateClause) -> Self {
        Self {
            name: clause.name(),
            receivers: &[0],
            binds_result: clause.binds_result(),
            parameters: Parameters::Owned(clause.parameters()),
            observed: Observed::Clause(clause.read_observations()),
            observation: clause.observation(),
        }
    }

    fn observation_of(&self, location: Option<&Location>) -> Observation {
        let found = match (self.observed, location) {
            (Observed::Clause(observations), Some(location)) => observations.get(location).copied(),
            (Observed::Pre(pre), Some(location)) => {
                pre.contains(location).then_some(Observation::Pre)
            }
            _ => None,
        };
        found.unwrap_or(self.observation)
    }
    /// Same source/package observation policy, with work before each actual
    /// borrowed native equality scan and no private ordinal/path materialization.
    #[implements("FR-155-AC-5", "FR-226-AC-13")]
    fn observation_of_with_budget(
        &self,
        location: Option<&Location>,
        admission: &FootprintAdmission<'_>,
    ) -> Result<Observation, FootprintDerivationError> {
        let mut work = |units| admission.visit(units);
        let found = match (self.observed, location) {
            (Observed::Clause(observations), Some(location)) => {
                observation_of_read_with_work(
                    observations,
                    location,
                    &mut work,
                )?
            }
            (Observed::Pre(pre), Some(location)) => pre
                .contains_with_work(location, &mut work)?
                .then_some(Observation::Pre),
            _ => None,
        };
        Ok(found.unwrap_or(self.observation))
    }
}

/// The type environment, the model and the populations a read derivation
/// resolves types against.
struct Reader<'a> {
    types: &'a TypeEnvironment,
    model: &'a StateModel,
    populations: Vec<PopulationTypes<'a>>,
    graph: Option<&'a dyn FootprintGraph>,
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
        graph: Option<&'a dyn FootprintGraph>,
        reference_literals: Option<&'a ReferenceLiterals>,
    ) -> Result<Self, FootprintRefusal> {
        Self::over_using(types, model, graph, reference_literals, &LegacyFootprint)
    }

    fn over_using<P: FootprintProvision>(
        types: &'a TypeEnvironment,
        model: &'a StateModel,
        graph: Option<&'a dyn FootprintGraph>,
        reference_literals: Option<&'a ReferenceLiterals>,
        provision: &P,
    ) -> Result<Self, P::Error> {
        Ok(Self {
            types,
            model,
            populations: populations_using(model, provision)?,
            graph,
            reference_literals,
        })
    }

    fn for_graph(
        graph: &'a dyn FootprintGraph,
        model: &'a StateModel,
    ) -> Result<Self, FootprintRefusal> {
        Ok(Self {
            types: graph.footprint_types(),
            model,
            populations: populations(model)?,
            graph: Some(graph),
            reference_literals: None,
        })
    }

    fn for_graph_with_reference_literals(
        graph: &'a dyn FootprintGraph,
        model: &'a StateModel,
        reference_literals: &'a ReferenceLiterals,
    ) -> Result<Self, FootprintRefusal> {
        Ok(Self {
            types: graph.footprint_types(),
            model,
            populations: populations(model)?,
            graph: Some(graph),
            reference_literals: Some(reference_literals),
        })
    }

    fn conforms(&self, sub: EffectiveId, sup: EffectiveId) -> bool {
        self.types.conforms(sub, sup)
    }

    fn unsupported<P: FootprintProvision>(
        &self,
        scope: &BodyScope<'_>,
        form: &'static str,
        provision: &P,
    ) -> Result<P::Error, P::Error> {
        Ok(FootprintRefusal::UnsupportedForm {
            clause: provision.text(scope.name)?,
            form,
        }
        .into())
    }

    fn call_reads_no_model_state<N: ReadNode<'a>>(
        &self,
        call: N,
        index: usize,
        visiting: &mut BTreeSet<usize>,
    ) -> bool {
        match self.call_reads_using(call, index, &mut LegacyCalls(visiting)) {
            Ok(safe) => safe,
            Err(never) => match never {},
        }
    }

    fn call_reads_no_model_state_with<'n, N: ReadNode<'n>, P: FootprintProvision>(
        &self,
        call: N,
        index: usize,
        visiting: &mut Vec<usize>,
        provision: &P,
    ) -> Result<bool, P::Error>
    where
        'a: 'n,
    {
        let held = visiting.len();
        let result = {
            let mut calls = PaidCalls {
                visiting,
                provision,
            };
            self.call_reads_using(call, index, &mut calls)
        };
        visiting.truncate(held);
        result
    }

    /// The original call fold's enter, short-circuit and exit schedule. Both
    /// routes keep open calls on this heap stack rather than the native stack.
    fn call_reads_using<'n, N: ReadNode<'n>, P: CallProvision>(
        &self,
        call: N,
        index: usize,
        provision: &mut P,
    ) -> Result<bool, P::Error>
    where
        'a: 'n,
    {
        let mut frames: Vec<CallFrame<N>> = Vec::new();
        let mut next = Some((call, index));
        let mut returned = None;
        loop {
            if let Some((call, index)) = next.take() {
                if !provision.enter(index)? {
                    returned = Some(false);
                } else {
                    provision.visit(1)?;
                    let Some(body) = call.callee(self.graph, index) else {
                        provision.leave(index);
                        returned = Some(false);
                        continue;
                    };
                    let nodes = descendants_using(
                        body,
                        &mut |list, child| provision.push(list, child),
                        &mut |length| {
                            for _ in 0..length {
                                provision.visit(1)?;
                            }
                            Ok(())
                        },
                        &mut || provision.visit(1),
                    )?;
                    let mut children = Vec::new();
                    let mut unsafe_body = false;
                    for node in std::iter::once(body).chain(nodes) {
                        provision.visit(1)?;
                        match node.kind() {
                            NodeKind::Attribute { .. }
                            | NodeKind::Reaches { .. }
                            | NodeKind::AllInstances { .. }
                            | NodeKind::Lookup { .. }
                            | NodeKind::ReferenceLiteral { .. }
                            | NodeKind::Navigate { .. }
                            | NodeKind::ReachesEnd { .. }
                            | NodeKind::ProtocolReference { .. }
                            | NodeKind::ImportedCall { .. }
                            | NodeKind::Dispatch { .. } => {
                                unsafe_body = true;
                                break;
                            }
                            NodeKind::Call { function, .. } => {
                                provision.push(&mut children, (node, *function))?;
                            }
                            _ => {}
                        }
                    }
                    provision.push(
                        &mut frames,
                        CallFrame {
                            index,
                            unsafe_body,
                            children,
                            next: 0,
                        },
                    )?;
                }
            }
            if let Some(safe) = returned.take() {
                let Some(frame) = frames.last_mut() else {
                    return Ok(safe);
                };
                if !safe {
                    frame.unsafe_body = true;
                    frame.next = frame.children.len();
                }
            }
            let Some(frame) = frames.last_mut() else {
                continue;
            };
            provision.visit(1)?;
            if let Some(child) = frame.children.get(frame.next).copied() {
                frame.next += 1;
                next = Some(child);
            } else {
                let frame = frames.pop().expect("the inspected frame exists");
                provision.leave(frame.index);
                returned = Some(!frame.unsafe_body);
            }
        }
    }

    fn holder_copy<P: FootprintProvision>(
        &self,
        holder: &Holder,
        provision: &P,
    ) -> Result<Holder, P::Error> {
        provision.visit(1)?;
        Ok(match holder {
            Holder::Receiver => Holder::Receiver,
            Holder::Other => Holder::Other,
            Holder::Parameter(name) => Holder::Parameter(provision.text(name)?),
        })
    }

    fn call_key_equal<P: FootprintProvision>(
        &self,
        left: &(usize, Vec<Holder>),
        function: usize,
        bindings: &[Holder],
        provision: &P,
    ) -> Result<bool, P::Error> {
        provision.visit(1)?;
        if left.0 != function || left.1.len() != bindings.len() {
            return Ok(false);
        }
        for (left, right) in left.1.iter().zip(bindings) {
            provision.visit(1)?;
            match (left, right) {
                (Holder::Parameter(left), Holder::Parameter(right)) => {
                    if !crate::model::key::text_equal_with_work(left, right, &mut |units| {
                        provision.visit(units)
                    })? {
                        return Ok(false);
                    }
                }
                (Holder::Receiver, Holder::Receiver) | (Holder::Other, Holder::Other) => {}
                _ => return Ok(false),
            }
        }
        Ok(true)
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
        self.walk_read_frames(
            scope,
            (root, bindings),
            &mut ReadVisiting::Legacy(visiting),
            reads,
            &LegacyFootprint,
        )
    }

    fn walk_reads_using<N: ReadNode<'a>, P: FootprintProvision>(
        &self,
        scope: &BodyScope<'_>,
        root: N,
        bindings: &[Holder],
        visiting: &mut Vec<(usize, Vec<Holder>)>,
        reads: &mut Vec<(SymbolicLocation, Observation)>,
        provision: &P,
    ) -> Result<(), P::Error> {
        let held = visiting.len();
        let result = self.walk_read_frames(
            scope,
            (root, bindings),
            &mut ReadVisiting::Paid(visiting),
            reads,
            provision,
        );
        visiting.truncate(held);
        result
    }

    fn walk_read_frames<N: ReadNode<'a>, P: FootprintProvision>(
        &self,
        scope: &BodyScope<'_>,
        input: (N, &[Holder]),
        visiting: &mut ReadVisiting<'_>,
        reads: &mut Vec<(SymbolicLocation, Observation)>,
        provision: &P,
    ) -> Result<(), P::Error> {
        let (root, bindings) = input;
        let mut held = Vec::new();
        for binding in bindings {
            let binding = self.holder_copy(binding, provision)?;
            provision.push(&mut held, binding)?;
        }
        let mut pending = Vec::new();
        provision.push(&mut pending, ReadWork::Node(root))?;
        let mut frames = Vec::new();
        provision.push(
            &mut frames,
            ReadFrame {
                pending,
                bindings: held,
            },
        )?;
        let result = self.read_frames(scope, &mut frames, visiting, reads, provision);
        if result.is_err() {
            for frame in frames.into_iter().rev() {
                for work in frame.pending {
                    if let ReadWork::Leave(key) = work {
                        visiting.leave(key);
                    }
                }
            }
        }
        result
    }

    fn read_frames<N: ReadNode<'a>, P: FootprintProvision>(
        &self,
        scope: &BodyScope<'_>,
        frames: &mut Vec<ReadFrame<N>>,
        visiting: &mut ReadVisiting<'_>,
        reads: &mut Vec<(SymbolicLocation, Observation)>,
        provision: &P,
    ) -> Result<(), P::Error> {
        while let Some(frame) = frames.last_mut() {
            provision.visit(1)?;
            let Some(work) = frame.pending.pop() else {
                frames.pop();
                continue;
            };
            let node = match work {
                ReadWork::Leave(key) => {
                    visiting.leave(key);
                    continue;
                }
                ReadWork::Enter {
                    call,
                    function,
                    bindings,
                } => {
                    let mut seen = false;
                    match visiting {
                        ReadVisiting::Legacy(keys) => {
                            seen = keys.contains(&(function, bindings.clone()))
                        }
                        ReadVisiting::Paid(keys) => {
                            for key in keys.iter() {
                                if self.call_key_equal(key, function, &bindings, provision)? {
                                    seen = true;
                                    break;
                                }
                            }
                        }
                    }
                    if seen {
                        continue;
                    }
                    let mut held = Vec::new();
                    for binding in &bindings {
                        let binding = self.holder_copy(binding, provision)?;
                        provision.push(&mut held, binding)?;
                    }
                    let key = match visiting {
                        ReadVisiting::Legacy(keys) => {
                            let key = (function, held);
                            keys.insert(key.clone());
                            ReadLeave::Legacy(key)
                        }
                        ReadVisiting::Paid(keys) => {
                            let position = keys.len();
                            provision.push(keys, (function, held))?;
                            ReadLeave::Paid(position)
                        }
                    };
                    provision.push(&mut frame.pending, ReadWork::Leave(key))?;
                    provision.visit(1)?;
                    let Some(body) = call.callee(self.graph, function) else {
                        return Err(self.unsupported(scope, "function call", provision)?);
                    };
                    let mut pending = Vec::new();
                    provision.push(&mut pending, ReadWork::Node(body))?;
                    provision.push(frames, ReadFrame { pending, bindings })?;
                    continue;
                }
                ReadWork::Node(node) => node,
            };
            let ReadFrame { pending, bindings } = frame;
            let observation = provision.observation(scope, node.location())?;
            match node.kind() {
                NodeKind::Attribute {
                    reference, field, ..
                } => {
                    let field = self.field_key_using(&field.owner, &field.name, provision)?;
                    let location =
                        match self.holder_using(scope, node.at(*reference), bindings, provision)? {
                            Holder::Receiver => SymbolicLocation::Field {
                                object: FootprintObject::Receiver,
                                field,
                            },
                            Holder::Parameter(name) => SymbolicLocation::Field {
                                object: FootprintObject::Param(name),
                                field,
                            },
                            Holder::Other => SymbolicLocation::AnyField { field },
                        };
                    provision.push(reads, (location, observation))?;
                }
                NodeKind::Reaches { edge, .. } => {
                    let field = self.field_key_using(&edge.owner, &edge.name, provision)?;
                    provision.push(reads, (SymbolicLocation::AnyField { field }, observation))?;
                }
                NodeKind::ReferenceLiteral {
                    object_type,
                    identity,
                } => {
                    if let Some(literals) = self.reference_literals {
                        for ((candidate_type, candidate_identity), populations) in literals {
                            provision.visit(1)?;
                            if !crate::model::key::effective_equal_with_work(
                                candidate_type,
                                object_type,
                                &mut |units| provision.visit(units),
                            )? {
                                continue;
                            }
                            for _ in 0..candidate_identity.len() {
                                provision.visit(1)?;
                            }
                            for _ in 0..identity.len() {
                                provision.visit(1)?;
                            }
                            if candidate_identity != identity {
                                continue;
                            }
                            for population in populations {
                                let population = provision.declaration(population)?;
                                provision.push(
                                    reads,
                                    (SymbolicLocation::AnyMembership { population }, observation),
                                )?;
                            }
                            break;
                        }
                    }
                }
                NodeKind::Navigate { relationship, .. } => {
                    let field = provision.declaration(relationship)?;
                    provision.push(reads, (SymbolicLocation::AnyField { field }, observation))?;
                    self.read_type_memberships(node.value_type(), observation, reads, provision)?;
                }
                NodeKind::Call {
                    function,
                    arguments,
                    ..
                } => {
                    let safe = match visiting {
                        ReadVisiting::Legacy(_) => {
                            self.call_reads_no_model_state(node, *function, &mut BTreeSet::new())
                        }
                        ReadVisiting::Paid(_) => self.call_reads_no_model_state_with(
                            node,
                            *function,
                            &mut Vec::new(),
                            provision,
                        )?,
                    };
                    if safe {
                        node.try_for_each_child(&mut |child| {
                            provision.push(pending, ReadWork::Node(child))
                        })?;
                        continue;
                    }
                    let mut actual = Vec::new();
                    for argument in arguments {
                        let holder =
                            self.holder_using(scope, node.at(*argument), bindings, provision)?;
                        provision.push(&mut actual, holder)?;
                    }
                    for argument in arguments {
                        provision.push(pending, ReadWork::Node(node.at(*argument)))?;
                    }
                    node.try_for_each_child(&mut |child| {
                        provision.push(pending, ReadWork::Node(child))
                    })?;
                    provision.push(
                        pending,
                        ReadWork::Enter {
                            call: node,
                            function: *function,
                            bindings: actual,
                        },
                    )?;
                    continue;
                }
                NodeKind::Dispatch {
                    receiver,
                    arguments,
                    ..
                } => {
                    let mut actuals = Vec::new();
                    provision.push(&mut actuals, *receiver)?;
                    for argument in arguments {
                        provision.push(&mut actuals, *argument)?;
                    }
                    for actual in &actuals {
                        provision.push(pending, ReadWork::Node(node.at(*actual)))?;
                    }
                    let Some(functions) = provision.dispatch(node, self.graph)? else {
                        return Err(self.unsupported(scope, "dispatched call", provision)?);
                    };
                    node.try_for_each_child(&mut |child| {
                        provision.push(pending, ReadWork::Node(child))
                    })?;
                    for function in functions.into_iter().rev() {
                        let mut bound = Vec::new();
                        for actual in &actuals {
                            let holder =
                                self.holder_using(scope, node.at(*actual), bindings, provision)?;
                            provision.push(&mut bound, holder)?;
                        }
                        provision.push(
                            pending,
                            ReadWork::Enter {
                                call: node,
                                function,
                                bindings: bound,
                            },
                        )?;
                    }
                    continue;
                }
                NodeKind::AllInstances { population } | NodeKind::Lookup { population, .. }
                    if let NodeKind::NamedPopulation { population, .. } =
                        node.at(*population).kind() =>
                {
                    let population = provision.declaration(population)?;
                    provision.push(
                        reads,
                        (SymbolicLocation::AnyMembership { population }, observation),
                    )?;
                }
                NodeKind::AllInstances { .. } | NodeKind::Lookup { .. } => {
                    self.read_type_memberships(node.value_type(), observation, reads, provision)?
                }
                NodeKind::Local(slot)
                    if bindings.is_empty() && scope.binds_result && *slot == 1 =>
                {
                    self.read_type_memberships(
                        node.value_type(),
                        Observation::Post,
                        reads,
                        provision,
                    )?;
                }
                NodeKind::ImportedCall { .. } => {
                    return Err(self.unsupported(scope, "function call", provision)?)
                }
                NodeKind::ReachesEnd { .. } => {
                    return Err(self.unsupported(scope, "relationship reachability", provision)?)
                }
                NodeKind::ProtocolReference { .. } => {
                    return Err(self.unsupported(scope, "protocol reference", provision)?)
                }
                _ => {}
            }
            node.try_for_each_child(&mut |child| provision.push(pending, ReadWork::Node(child)))?;
        }
        Ok(())
    }

    fn read_type_memberships<P: FootprintProvision>(
        &self,
        value_type: &ValueType,
        observation: Observation,
        reads: &mut Vec<(SymbolicLocation, Observation)>,
        provision: &P,
    ) -> Result<(), P::Error> {
        let target = referenced_type_using(value_type, &mut || provision.visit(1))?;
        let Some(target) = target else {
            return Ok(());
        };
        for population in &self.populations {
            provision.visit(1)?;
            let mut matches = false;
            for member in &population.members {
                provision.visit(1)?;
                if provision.conforms(self.types, target, member)?
                    || provision.conforms(self.types, member, target)?
                {
                    matches = true;
                    break;
                }
            }
            if matches {
                let population = provision.declaration(population.key)?;
                provision.push(
                    reads,
                    (SymbolicLocation::AnyMembership { population }, observation),
                )?;
            }
        }
        Ok(())
    }

    /// The populations that can hold an object of `target` or of a subtype
    /// of it.
    #[cfg(test)]
    fn populations_relating(&self, target: EffectiveId) -> impl Iterator<Item = &DeclarationKey> {
        self.populations
            .iter()
            .filter(move |population| {
                population.members.iter().copied().any(|member| {
                    self.conforms(target.clone(), member.clone())
                        || self.conforms(member.clone(), target.clone())
                })
            })
            .map(|population| population.key)
    }

    #[cfg(test)]
    fn field_key(
        &self,
        owner: EffectiveId,
        name: &str,
    ) -> Result<DeclarationKey, FootprintRefusal> {
        self.field_key_using(&owner, name, &LegacyFootprint)
    }

    fn field_key_using<P: FootprintProvision>(
        &self,
        owner: &EffectiveId,
        name: &str,
        provision: &P,
    ) -> Result<DeclarationKey, P::Error> {
        let owner = self
            .model
            .declaration_key_with_work(owner, &mut |units| provision.visit(units))?
            .ok_or(FootprintRefusal::Unresolved {
                what: "field owner",
            })?;
        Ok(DeclarationKey {
            package: provision.text(&owner.package)?,
            node: provision.field_path(&owner.node, name)?,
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
    fn holder_using<N: ReadNode<'a>, P: FootprintProvision>(
        &self,
        scope: &BodyScope<'_>,
        mut node: N,
        bindings: &[Holder],
        provision: &P,
    ) -> Result<Holder, P::Error> {
        loop {
            provision.visit(1)?;
            match node.kind() {
                NodeKind::Value(operand) | NodeKind::Coerce(operand, _) => node = node.at(*operand),
                NodeKind::Local(slot) if !bindings.is_empty() => {
                    return match bindings.get(*slot) {
                        Some(holder) => self.holder_copy(holder, provision),
                        None => Ok(Holder::Other),
                    }
                }
                NodeKind::Local(slot) => {
                    for receiver in scope.receivers {
                        provision.visit(1)?;
                        if receiver == slot {
                            return Ok(Holder::Receiver);
                        }
                    }
                    let first = 1 + usize::from(scope.binds_result);
                    return match scope.parameters.get(*slot) {
                        Some((name, value_type))
                            if *slot >= first
                                && parameter_target_using(value_type, &mut || {
                                    provision.visit(1)
                                })?
                                .is_some() =>
                        {
                            Ok(Holder::Parameter(provision.text(name)?))
                        }
                        _ => Ok(Holder::Other),
                    };
                }
                _ => return Ok(Holder::Other),
            }
        }
    }
}

trait CallProvision {
    type Error;
    fn visit(&self, units: u64) -> Result<(), Self::Error>;
    fn push<T>(&self, values: &mut Vec<T>, value: T) -> Result<(), Self::Error>;
    fn enter(&mut self, index: usize) -> Result<bool, Self::Error>;
    fn leave(&mut self, index: usize);
}

struct LegacyCalls<'a>(&'a mut BTreeSet<usize>);
impl CallProvision for LegacyCalls<'_> {
    type Error = std::convert::Infallible;
    fn visit(&self, _: u64) -> Result<(), Self::Error> {
        Ok(())
    }
    fn push<T>(&self, values: &mut Vec<T>, value: T) -> Result<(), Self::Error> {
        values.push(value);
        Ok(())
    }
    fn enter(&mut self, index: usize) -> Result<bool, Self::Error> {
        Ok(self.0.insert(index))
    }
    fn leave(&mut self, index: usize) {
        self.0.remove(&index);
    }
}

struct PaidCalls<'a, P> {
    visiting: &'a mut Vec<usize>,
    provision: &'a P,
}
impl<P: FootprintProvision> CallProvision for PaidCalls<'_, P> {
    type Error = P::Error;
    fn visit(&self, units: u64) -> Result<(), Self::Error> {
        self.provision.visit(units)
    }
    fn push<T>(&self, values: &mut Vec<T>, value: T) -> Result<(), Self::Error> {
        self.provision.push(values, value)
    }
    fn enter(&mut self, index: usize) -> Result<bool, Self::Error> {
        for current in self.visiting.iter() {
            self.provision.visit(1)?;
            if *current == index {
                return Ok(false);
            }
        }
        self.provision.push(self.visiting, index)?;
        Ok(true)
    }
    fn leave(&mut self, index: usize) {
        let removed = self.visiting.pop();
        debug_assert_eq!(removed, Some(index));
    }
}

struct CallFrame<N> {
    index: usize,
    unsafe_body: bool,
    children: Vec<(N, usize)>,
    next: usize,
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
    Leave(ReadLeave),
}

enum ReadVisiting<'a> {
    Legacy(&'a mut BTreeSet<(usize, Vec<Holder>)>),
    Paid(&'a mut Vec<(usize, Vec<Holder>)>),
}

enum ReadLeave {
    Legacy((usize, Vec<Holder>)),
    Paid(usize),
}

impl ReadVisiting<'_> {
    fn leave(&mut self, key: ReadLeave) {
        match (self, key) {
            (Self::Legacy(keys), ReadLeave::Legacy(key)) => {
                keys.remove(&key);
            }
            (Self::Paid(keys), ReadLeave::Paid(position)) => keys.truncate(position),
            _ => unreachable!("a read continuation retains its original visiting policy"),
        }
    }
}

/// One clause body a derivation reads, with the operation it is anchored on.
struct DerivationClause<'a, N> {
    identity: &'a NodeKey,
    owner: Option<(&'a EffectiveId, &'a str)>,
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
}

impl<'a, N: ReadNode<'a>> Derivation<'a, N> {
    fn populations_holding_using<'reader, P: FootprintProvision>(
        &'reader self,
        object: &EffectiveId,
        subtypes: bool,
        provision: &P,
    ) -> Result<Vec<&'reader DeclarationKey>, P::Error> {
        let mut found = Vec::new();
        for population in &self.reader.populations {
            provision.visit(1)?;
            for member in &population.members {
                provision.visit(1)?;
                let matches = if subtypes {
                    provision.conforms(self.reader.types, member, object)?
                } else {
                    provision.conforms(self.reader.types, object, member)?
                };
                if matches {
                    provision.push(&mut found, population.key)?;
                    break;
                }
            }
        }
        Ok(found)
    }

    fn argument_type_using<P: FootprintProvision>(
        &self,
        name: &str,
        provision: &P,
    ) -> Result<Option<&EffectiveId>, P::Error> {
        for (parameter, object_type) in self.arguments {
            provision.visit(1)?;
            if crate::model::key::text_equal_with_work(parameter, name, &mut |units| {
                provision.visit(units)
            })? {
                return Ok(Some(object_type));
            }
        }
        Ok(None)
    }

    fn run(&self, select: &dyn Fn(NodeKey) -> bool) -> Result<SymbolicFootprint, FootprintRefusal> {
        self.run_using(
            &LegacyFootprint,
            &mut |holder| self.reference_fields(holder.cloned()),
            &mut |identity, _provision| Ok(select(NodeKey::clone(identity))),
        )
    }

    /// One original static derivation core. The native field-query owner is
    /// supplied locally so its real funded implementation can be composed
    /// without inventing an FSL registry or changing the footprint rules.
    fn run_using<P: FootprintProvision>(
        &self,
        provision: &P,
        reference_fields: &mut impl FnMut(
            Option<&EffectiveId>,
        )
            -> Result<Vec<(DeclarationKey, Vec<EffectiveId>)>, P::Error>,
        select: &mut impl FnMut(&NodeKey, &P) -> Result<bool, P::Error>,
    ) -> Result<SymbolicFootprint, P::Error> {
        let effect = self.operation.effect();
        let mut writes = BTreeSet::new();
        let mut reads = BTreeSet::new();
        for field in &effect.receiver_modifies {
            provision.visit(1)?;
            provision.insert(
                &mut writes,
                SymbolicLocation::Field {
                    object: FootprintObject::Receiver,
                    field: provision.declaration(field)?,
                },
            )?;
        }
        for field in &effect.modifies {
            provision.visit(1)?;
            provision.insert(
                &mut writes,
                SymbolicLocation::AnyField {
                    field: provision.declaration(field)?,
                },
            )?;
        }
        let mut deleted_types = Vec::new();
        if effect.deletes_receiver {
            provision.push(&mut deleted_types, &self.receiver_type)?;
            for population in
                self.populations_holding_using(&self.receiver_type, false, provision)?
            {
                provision.insert(
                    &mut writes,
                    SymbolicLocation::Membership {
                        population: provision.declaration(population)?,
                        object: FootprintObject::Receiver,
                    },
                )?;
            }
        }
        for name in &effect.deletes_arguments {
            provision.visit(1)?;
            let Some(target) = self.argument_type_using(name, provision)? else {
                continue;
            };
            provision.push(&mut deleted_types, target)?;
            for population in self.populations_holding_using(target, false, provision)? {
                provision.insert(
                    &mut writes,
                    SymbolicLocation::Membership {
                        population: provision.declaration(population)?,
                        object: FootprintObject::Param(provision.text(name)?),
                    },
                )?;
            }
        }
        for deleted in &effect.deletes {
            provision.visit(1)?;
            let deleted = self.type_of_using(deleted, provision)?;
            provision.push(&mut deleted_types, deleted)?;
            for population in self.populations_holding_using(deleted, true, provision)? {
                provision.insert(
                    &mut writes,
                    SymbolicLocation::AnyMembership {
                        population: provision.declaration(population)?,
                    },
                )?;
            }
        }
        let mut created_types = Vec::new();
        for created in &effect.creates {
            provision.visit(1)?;
            let created = self.type_of_using(created, provision)?;
            provision.push(&mut created_types, created)?;
            for population in self.populations_holding_using(created, true, provision)? {
                provision.insert(
                    &mut writes,
                    SymbolicLocation::AnyMembership {
                        population: provision.declaration(population)?,
                    },
                )?;
            }
        }
        for population in self.populations_holding_using(&self.receiver_type, false, provision)? {
            provision.insert(
                &mut reads,
                SymbolicLocation::Membership {
                    population: provision.declaration(population)?,
                    object: FootprintObject::Receiver,
                },
            )?;
        }
        for (name, _) in self.operation.parameters() {
            provision.visit(1)?;
            if let Some(target) = self.argument_type_using(name, provision)? {
                for population in self.populations_holding_using(target, false, provision)? {
                    provision.insert(
                        &mut reads,
                        SymbolicLocation::Membership {
                            population: provision.declaration(population)?,
                            object: FootprintObject::Param(provision.text(name)?),
                        },
                    )?;
                }
            }
        }
        // Preserve the original unconditional reference-field query and its
        // failure order, even when the operation deletes no object.
        for (field, targets) in reference_fields(None)? {
            provision.visit(1)?;
            let mut matched = false;
            'targets: for target in &targets {
                provision.visit(1)?;
                for deleted in &deleted_types {
                    provision.visit(1)?;
                    if provision.conforms(self.reader.types, deleted, target)? {
                        matched = true;
                        break 'targets;
                    }
                }
            }
            if matched {
                provision.insert(&mut reads, SymbolicLocation::AnyField { field })?;
            }
        }
        for created in &created_types {
            provision.visit(1)?;
            for population in self.populations_holding_using(created, true, provision)? {
                provision.insert(
                    &mut reads,
                    SymbolicLocation::AnyMembership {
                        population: provision.declaration(population)?,
                    },
                )?;
            }
            for (_, targets) in reference_fields(Some(created))? {
                self.read_target_memberships_using(&targets, &mut reads, provision)?;
            }
        }
        for (field, targets) in reference_fields(None)? {
            provision.visit(1)?;
            let mut written = false;
            for candidate in effect.modifies.iter().chain(&effect.receiver_modifies) {
                provision.visit(1)?;
                if crate::model::key::declaration_equal_with_work(
                    candidate,
                    &field,
                    &mut |units| provision.visit(units),
                )? {
                    written = true;
                    break;
                }
            }
            if written {
                self.read_target_memberships_using(&targets, &mut reads, provision)?;
            }
        }
        for clause in &self.clauses {
            provision.visit(1)?;
            let Some((declaring, name)) = clause.owner else {
                continue;
            };
            if !crate::model::key::effective_equal_with_work(
                declaring,
                &self.declaring,
                &mut |units| provision.visit(units),
            )? || !crate::model::key::text_equal_with_work(
                name,
                self.operation.name(),
                &mut |units| provision.visit(units),
            )? || !select(clause.identity, provision)?
            {
                continue;
            }
            let mut body_reads = Vec::new();
            self.reader.walk_reads_using(
                &clause.scope,
                clause.root,
                &[],
                &mut Vec::new(),
                &mut body_reads,
                provision,
            )?;
            for (location, observation) in body_reads {
                provision.visit(1)?;
                let mut chosen = false;
                if observation == Observation::Post {
                    for written in &writes {
                        symbolic_comparison(written, &location, provision)?;
                        if written.covers(&location) {
                            chosen = true;
                            break;
                        }
                    }
                }
                if !chosen {
                    provision.insert(&mut reads, location)?;
                }
            }
        }
        let mut enabling = BTreeSet::new();
        for location in &reads {
            provision.visit(1)?;
            provision.insert(&mut enabling, symbolic_copy(location, provision)?)?;
        }
        Ok(SymbolicFootprint {
            enabling,
            reads,
            writes,
        })
    }

    fn read_target_memberships_using<P: FootprintProvision>(
        &self,
        targets: &[EffectiveId],
        reads: &mut BTreeSet<SymbolicLocation>,
        provision: &P,
    ) -> Result<(), P::Error> {
        for target in targets {
            provision.visit(1)?;
            for population in &self.reader.populations {
                provision.visit(1)?;
                let mut matched = false;
                for member in &population.members {
                    provision.visit(1)?;
                    if provision.conforms(self.reader.types, target, member)?
                        || provision.conforms(self.reader.types, member, target)?
                    {
                        matched = true;
                        break;
                    }
                }
                if matched {
                    provision.insert(
                        reads,
                        SymbolicLocation::AnyMembership {
                            population: provision.declaration(population.key)?,
                        },
                    )?;
                }
            }
        }
        Ok(())
    }

    fn type_of_using<P: FootprintProvision>(
        &self,
        key: &DeclarationKey,
        provision: &P,
    ) -> Result<&EffectiveId, P::Error> {
        self.reader
            .model
            .type_identity_with_work(key, &mut |units| provision.visit(units))?
            .ok_or_else(|| FootprintRefusal::Unresolved { what: "frame type" }.into())
    }

    fn reference_fields_with_budget(
        &self,
        holder: Option<&EffectiveId>,
        fields: &BTreeMap<DeclarationKey, std::sync::Arc<Vec<crate::model::state::StateField>>>,
        admission: &FootprintAdmission<'_>,
    ) -> Result<Vec<(DeclarationKey, Vec<EffectiveId>)>, FootprintDerivationError> {
        let mut found = Vec::new();
        for declaration in self.reader.types.object_types() {
            admission.work(1)?;
            let identity = declaration.key_ref();
            if let Some(holder) = holder {
                if !admission.conforms(self.reader.types, identity, holder)? {
                    continue;
                }
            }
            let Some(type_key) = self
                .reader
                .model
                .declaration_key_with_work(identity, &mut |units| admission.visit(units))?
            else {
                continue;
            };
            let mut actual = None;
            for (candidate, declared) in fields {
                admission.work(1)?;
                if crate::model::key::declaration_equal_with_work(
                    candidate,
                    type_key,
                    &mut |units| admission.visit(units),
                )? {
                    actual = Some(declared);
                    break;
                }
            }
            // The trusted cache is populated from the same original
            // StateModel.fields query for every resolvable native type.
            let actual = actual.ok_or(FootprintRefusal::Unresolved {
                what: "prepared object type fields",
            })?;
            for field in actual.iter() {
                admission.work(1)?;
                let target = referenced_type_using(&field.value_type, &mut || admission.work(1))?;
                if let Some(target) = target {
                    let mut targets = Vec::new();
                    admission.push(&mut targets, admission.effective(target)?)?;
                    let field = admission.declaration(&field.key)?;
                    admission.push(&mut found, (field, targets))?;
                }
            }
        }
        for position in 1..found.len() {
            let mut at = position;
            while at > 0 {
                reference_field_comparison(&found[at - 1], &found[at], admission)?;
                if !found[at - 1].cmp(&found[at]).is_gt() {
                    break;
                }
                admission.work(1)?;
                found.swap(at - 1, at);
                at -= 1;
            }
        }
        let mut unique = Vec::new();
        for field in found {
            if let Some(previous) = unique.last() {
                reference_field_comparison(previous, &field, admission)?;
                if *previous == field {
                    continue;
                }
            }
            admission.push(&mut unique, field)?;
        }
        Ok(unique)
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

fn reference_field_comparison(
    left: &(DeclarationKey, Vec<EffectiveId>),
    right: &(DeclarationKey, Vec<EffectiveId>),
    admission: &FootprintAdmission<'_>,
) -> Result<(), FootprintDerivationError> {
    for (key, targets) in [left, right] {
        admission.work(1)?;
        admission.work(key.package.len())?;
        admission.work(key.node.len())?;
        for target in targets {
            admission.work(1)?;
            for part in target.owner_chain() {
                admission.work(1)?;
                admission.work(part.package().len())?;
                admission.work(part.node().len())?;
            }
        }
    }
    Ok(())
}

#[implements("FR-155-AC-2", "FR-155-AC-4", "FR-226-AC-13")]
fn select_with_budget(
    selected: Option<&BTreeSet<NodeKey>>,
    identity: &NodeKey,
    admission: &FootprintAdmission<'_>,
) -> Result<bool, FootprintDerivationError> {
    let Some(selected) = selected else {
        return Ok(true);
    };
    for candidate in selected {
        admission.work(1)?;
        admission
            .budget
            .borrow_mut()
            .admit_node_comparisons(candidate, identity, 1)
            .map_err(|_| FootprintDerivationError::Denied)?;
        if candidate == identity {
            return Ok(true);
        }
    }
    Ok(false)
}

/// The original source static operation derivation, borrowing the exact
/// native field cache retained by this model's actual admission.
///
/// # Errors
/// Original static refusal, actual caller denial, or native allocation/size failure.
#[allow(
    clippy::too_many_arguments,
    reason = "original native derivation inputs and their exact prepared owner cache"
)]
#[implements("FR-155-AC-2", "FR-155-AC-4", "FR-226-AC-13")]
pub fn derive_selected_footprint_with_budget<'source>(
    graph: &'source dyn FootprintGraph,
    model: &'source StateModel,
    fields: &BTreeMap<DeclarationKey, std::sync::Arc<Vec<crate::model::state::StateField>>>,
    operation: PackageOperation<'source>,
    reference_literals: &'source ReferenceLiterals,
    selected: &BTreeSet<NodeKey>,
    budget: &mut dyn FootprintBudget,
) -> Result<SymbolicFootprint, FootprintDerivationError> {
    derive_footprint_selecting_with_budget(
        graph,
        model,
        fields,
        operation,
        reference_literals,
        Some(selected),
        budget,
    )
}

/// Original source derivation with an explicit optional clause selection.
/// `Some(empty)` selects no clauses; `None` retains all native operation clauses.
///
/// # Errors
/// The same original refusal, caller denial and storage/size failures.
#[allow(
    clippy::too_many_arguments,
    reason = "original native derivation inputs and optional borrowed selection"
)]
#[implements("FR-155-AC-2", "FR-155-AC-4", "FR-226-AC-13")]
pub fn derive_footprint_selecting_with_budget<'source>(
    graph: &'source dyn FootprintGraph,
    model: &'source StateModel,
    fields: &BTreeMap<DeclarationKey, std::sync::Arc<Vec<crate::model::state::StateField>>>,
    operation: PackageOperation<'source>,
    reference_literals: &'source ReferenceLiterals,
    selected: Option<&BTreeSet<NodeKey>>,
    budget: &mut dyn FootprintBudget,
) -> Result<SymbolicFootprint, FootprintDerivationError> {
    let admission = FootprintAdmission::new(budget);
    let reader = Reader::over_using(
        graph.footprint_types(),
        model,
        Some(graph),
        Some(reference_literals),
        &admission,
    )?;
    let clauses = source_clauses_using(graph.footprint_state_clauses(), &admission)?;
    let PackageOperation {
        receiver_type,
        declaring,
        operation,
        arguments,
    } = operation;
    let derivation = Derivation {
        reader,
        clauses,
        receiver_type,
        declaring,
        operation,
        arguments,
    };
    derivation.run_using(
        &admission,
        &mut |holder| derivation.reference_fields_with_budget(holder, fields, &admission),
        &mut |identity, _| select_with_budget(selected, identity, &admission),
    )
}

fn node_reads_using<'node, N: ReadNode<'node>, P: FootprintProvision>(
    reader: &Reader<'node>,
    scope: &BodyScope<'_>,
    body: N,
    provision: &P,
) -> Result<BTreeSet<SymbolicLocation>, P::Error> {
    let mut rows = Vec::new();
    reader.walk_reads_using(scope, body, &[], &mut Vec::new(), &mut rows, provision)?;
    let mut found = BTreeSet::new();
    for (location, _) in rows {
        provision.visit(1)?;
        let location = match location {
            SymbolicLocation::Field {
                object: FootprintObject::Param(_),
                field,
            } => SymbolicLocation::AnyField { field },
            other => other,
        };
        provision.insert(&mut found, location)?;
    }
    Ok(found)
}

fn reference_literals_using<'node, N: ReadNode<'node>, P: FootprintProvision>(
    root: N,
    provision: &P,
) -> Result<Vec<(EffectiveId, Vec<u8>)>, P::Error> {
    let nodes = descendants_using(
        root,
        &mut |list, node| provision.push(list, node),
        &mut |count| {
            for _ in 0..count {
                provision.visit(1)?;
            }
            Ok(())
        },
        &mut || provision.visit(1),
    )?;
    let mut found = Vec::new();
    for node in std::iter::once(root).chain(nodes) {
        provision.visit(1)?;
        if let NodeKind::ReferenceLiteral {
            object_type,
            identity,
        } = node.kind()
        {
            let object_type = provision.effective(object_type)?;
            let identity = provision.bytes(identity)?;
            provision.push(&mut found, (object_type, identity))?;
        }
    }
    Ok(found)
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
    type Children = filament_checked::node::CheckedChildren<'a>;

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
        parameters: Parameters::Owned(&[]),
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
#[implements("FR-155-AC-2")]
#[implements("FR-356-AC-11")]
#[cfg(test)]
fn descendants<'a, N: ReadNode<'a>>(root: N) -> Vec<N> {
    let result = descendants_using(
        root,
        &mut |values: &mut Vec<N>, node| {
            values.push(node);
            Ok::<(), std::convert::Infallible>(())
        },
        &mut |_| Ok::<(), std::convert::Infallible>(()),
        &mut || Ok::<(), std::convert::Infallible>(()),
    );
    match result {
        Ok(found) => found,
        Err(never) => match never {},
    }
}

/// One original pre-order traversal, shared by ordinary and paid derivation.
/// The callback admits actual pending/output slots before any Vec growth.
#[implements("FR-155-AC-2", "FR-226-AC-13")]
fn descendants_using<'a, N: ReadNode<'a>, E>(
    root: N,
    push: &mut impl FnMut(&mut Vec<N>, N) -> Result<(), E>,
    reverse: &mut impl FnMut(usize) -> Result<(), E>,
    visit: &mut impl FnMut() -> Result<(), E>,
) -> Result<Vec<N>, E> {
    let mut found = Vec::new();
    let mut pending = Vec::new();
    visit()?;
    root.try_for_each_child(&mut |node| push(&mut pending, node))?;
    reverse(pending.len())?;
    pending.reverse();
    while let Some(node) = pending.pop() {
        visit()?;
        push(&mut found, node)?;
        let start = pending.len();
        node.try_for_each_child(&mut |child| push(&mut pending, child))?;
        reverse(pending.len() - start)?;
        pending[start..].reverse();
    }
    Ok(found)
}

#[cfg(test)]
mod funded_population_tests {
    use super::*;
    use filament_exact::{
        Cancel, Charge, ChargePoint, Integer, IntegerDecimalBudget, ReservationDenied, ScalarLimits,
    };
    use fsl_foundation::budget::{BudgetStop, DiagnosticBudget, DiagnosticUsage};
    use fsl_foundation::Setting;
    use ix_trace_rs::trace;

    /// A native semantic-IR model with deliberately unsorted population rows.
    /// Its ordinary StateModel output is the independent ordering oracle.
    fn model() -> StateModel {
        let mut document: serde_json::Value = serde_json::from_str(include_str!(
            "../../../examples/config-version/model.semantic-ir.json"
        ))
        .expect("real native semantic-IR fixture");
        let rows = document["populations"]
            .as_array_mut()
            .expect("native populations");
        let later = serde_json::from_str(
            &serde_json::to_string(&rows[0])
                .unwrap()
                .replace("config_history", "z_history"),
        )
        .unwrap();
        rows.insert(0, later);
        let bytes = serde_json::to_vec(&document).unwrap();
        let packages = crate::test_package_input([bytes.as_slice()]).unwrap();
        let (selection, document) = crate::model::intake::admit(
            "example/config-version",
            &packages,
            fsl_foundation::IntakeLimits::default(),
        )
        .unwrap();
        let package = crate::model::intake::read_domain_package(selection, &document).unwrap();
        let limits = crate::model::accounting::ModelNormalizationLimits::default();
        let crate::model::normalize::NormalizeOutcome::Completed(view) =
            crate::model::normalize::normalize(&package, limits)
        else {
            panic!("real model fixture normalizes");
        };
        let types = crate::check::model_type_environment("M", &view).unwrap();
        StateModel::from_views([view], &types, limits)
    }

    fn limits(work: u64) -> ScalarLimits {
        ScalarLimits {
            integer_bits: 64,
            decimal_digits: 64,
            scale_expansion: 64,
            text_input_bytes: 64,
            text_scalars: 64,
            normalized_scalars: 64,
            unit_edges: 64,
            value_occurrences: 64,
            work_units: work,
            result_units: 64,
            projection_bytes: 1_000_000,
        }
    }

    /// Borrows this test's actual request owner; no synthetic success meter.
    struct Admission<'owner> {
        owner: &'owner DiagnosticBudget,
        first: Option<BudgetStop>,
    }

    impl Admission<'_> {
        fn admitted(&mut self, result: Result<(), BudgetStop>) -> Result<(), ReservationDenied> {
            if self.first.is_some() {
                return Err(ReservationDenied);
            }
            match result {
                Ok(()) => Ok(()),
                Err(stop) => {
                    self.first = Some(stop);
                    Err(ReservationDenied)
                }
            }
        }
    }

    impl filament_exact::Reservation for Admission<'_> {
        fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
            if self.first.is_some() {
                return Err(ReservationDenied);
            }
            let result = self
                .owner
                .retain(u64::try_from(bytes).expect("native fixture length fits u64"));
            self.admitted(result)
        }
    }

    impl IntegerDecimalBudget for Admission<'_> {
        fn work(&mut self, units: u64) -> Result<(), ReservationDenied> {
            if self.first.is_some() {
                return Err(ReservationDenied);
            }
            let result = self
                .owner
                .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(units)));
            self.admitted(result)
        }
    }

    impl FootprintBudget for Admission<'_> {
        fn admit_node_comparisons(
            &mut self,
            _left: &NodeKey,
            _right: &NodeKey,
            _count: usize,
        ) -> Result<(), ReservationDenied> {
            unreachable!("population metadata uses actual declaration text, not opaque nodes")
        }
    }

    fn collect<'model>(
        model: &'model StateModel,
        retained: u64,
        work: u64,
    ) -> (
        Result<Vec<PopulationTypes<'model>>, FootprintDerivationError>,
        DiagnosticUsage,
        Option<BudgetStop>,
    ) {
        let request = Cancel::new();
        let owner = DiagnosticBudget::new(retained, limits(work), &request);
        let mut admission = Admission {
            owner: &owner,
            first: None,
        };
        let result = populations_with_budget(model, &FootprintAdmission::new(&mut admission));
        (result, owner.usage(), admission.first)
    }

    fn assert_owner_rows(model: &StateModel, actual: &[PopulationTypes<'_>]) {
        let expected = model.populations();
        assert_eq!(actual.len(), expected.len());
        for (actual, expected) in actual.iter().zip(&expected) {
            assert_eq!(actual.key, &expected.key);
            assert_eq!(actual.members.len(), expected.member_types.len());
            for (actual, expected) in actual.members.iter().zip(&expected.member_types) {
                let owner = model
                    .type_identity_with_work(expected, &mut |_| Ok::<(), ()>(()))
                    .unwrap()
                    .unwrap();
                assert!(std::ptr::eq(*actual, owner));
            }
            let mut borrowed_original = false;
            model
                .try_for_each_population_with_work(&mut |_| Ok::<(), ()>(()), &mut |key, _, _| {
                    borrowed_original |= std::ptr::eq(actual.key, key);
                    Ok(())
                })
                .unwrap();
            assert!(
                borrowed_original,
                "reader keeps the original admitted declaration"
            );
        }
    }

    /// Metadata component control, not complete producer/H acceptance.
    #[trace("FR-226-AC-13", "FR-155-AC-7")]
    #[test]
    fn population_metadata_retains_original_ids_and_ordinary_order_at_exact_storage_bound() {
        let model = model();
        let (result, usage, stopped) = collect(&model, 1_000_000, 1_000_000);
        let actual = result.expect("sufficient real diagnostic owner");
        assert!(stopped.is_none());
        assert_owner_rows(&model, &actual);
        assert!(actual[0].key.node.ends_with("/config_history"));
        assert!(actual[1].key.node.ends_with("/z_history"));
        assert!(usage.retained_bytes > 0);
        for bound in [
            0,
            usage.retained_bytes - 1,
            usage.retained_bytes,
            usage.retained_bytes + 1,
        ] {
            let (result, used, stopped) = collect(&model, bound, 1_000_000);
            if bound < usage.retained_bytes {
                assert!(matches!(result, Err(FootprintDerivationError::Denied)));
                let Some(BudgetStop::Limit(stop)) = stopped else {
                    panic!("original retained-byte stop");
                };
                assert_eq!(stop.setting(), Setting::AnalysisRetainedBytes);
                assert_eq!(stop.configured_bound(), bound);
                assert!(used.retained_bytes <= bound);
            } else {
                assert_owner_rows(
                    &model,
                    &result.expect("exact storage admits native metadata"),
                );
                assert!(stopped.is_none());
                assert_eq!(used, usage);
            }
        }
    }

    /// Work is independently bounded on the same native metadata derivation.
    #[trace("FR-226-AC-13", "FR-155-AC-7")]
    #[test]
    fn population_metadata_work_denial_preserves_the_original_owner_record() {
        let model = model();
        let (_, usage, _) = collect(&model, 1_000_000, 1_000_000);
        assert!(usage.work_units > 0);
        for bound in [
            0,
            usage.work_units - 1,
            usage.work_units,
            usage.work_units + 1,
        ] {
            let (result, used, stopped) = collect(&model, 1_000_000, bound);
            if bound < usage.work_units {
                assert!(matches!(result, Err(FootprintDerivationError::Denied)));
                let Some(BudgetStop::Accounting(original)) = stopped else {
                    panic!("original native work denial");
                };
                assert_eq!(original.limit, bound);
                assert!(used.work_units <= bound);
            } else {
                assert_owner_rows(&model, &result.expect("exact work admits native metadata"));
                assert!(stopped.is_none());
                assert_eq!(used, usage);
            }
        }
    }
    /// Native expression-location equality is checked independently from its
    /// old Ord implementation, including distinct but equal parent chains.
    #[trace("FR-226-AC-13", "FR-155-AC-5")]
    #[test]
    fn native_observation_location_lookup_is_funded_without_path_materialization() {
        use filament_semantic_value::location::ExpressionOwner;
        let owner = || ExpressionOwner::StateClause {
            clause: "step/post".repeat(8),
            index: 7,
        };
        let left = Location::at(owner(), &[4, 2, 9, 1]);
        let equal = Location::at(owner(), &[4, 2, 9, 1]);
        let unequal = Location::at(owner(), &[4, 2, 8, 1]);
        assert!(!left.shares_chain_with(&equal));
        let run = |right: &Location, bound| {
            let request = Cancel::new();
            let budget = DiagnosticBudget::new(1_000_000, limits(bound), &request);
            let mut admission = Admission {
                owner: &budget,
                first: None,
            };
            let result =
                location_equal_with_work(&left, right, &mut |units| {
                    admission.work(units)
                });
            (result, budget.usage(), admission.first)
        };
        let (actual, usage, stopped) = run(&equal, 1_000_000);
        assert_eq!(actual, Ok(left == equal));
        assert!(stopped.is_none());
        assert!(usage.work_units > 0);
        assert_eq!(run(&unequal, 1_000_000).0, Ok(left == unequal));
        for bound in [
            0,
            usage.work_units - 1,
            usage.work_units,
            usage.work_units + 1,
        ] {
            let (result, used, stopped) = run(&equal, bound);
            if bound < usage.work_units {
                assert!(result.is_err());
                let Some(BudgetStop::Accounting(original)) = stopped else {
                    panic!("original native diagnostic work denial");
                };
                assert_eq!(original.limit, bound);
                assert!(used.work_units <= bound);
            } else {
                assert_eq!(result, Ok(true));
                assert!(stopped.is_none());
                assert_eq!(used, usage);
            }
        }
    }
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
                NodeKind::Connective(_, _, left, right) => vec![*left, *right],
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

        fn callee(self, _graph: Option<&'a dyn FootprintGraph>, function: usize) -> Option<Self> {
            self.arena.bodies.get(function).map(|root| self.at(*root))
        }

        fn dispatch_functions(self, _graph: Option<&'a dyn FootprintGraph>) -> Option<Vec<usize>> {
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
            parameters: Parameters::Borrowed(&[]),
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
                            match self.holder_using(
                                scope,
                                node.at(*reference),
                                bindings,
                                &LegacyFootprint,
                            )? {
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
                            .map(|argument| {
                                self.holder_using(
                                    scope,
                                    node.at(*argument),
                                    bindings,
                                    &LegacyFootprint,
                                )
                            })
                            .collect::<Result<Vec<_>, _>>()?;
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
                                .map(|argument| {
                                    self.holder_using(
                                        scope,
                                        node.at(*argument),
                                        bindings,
                                        &LegacyFootprint,
                                    )
                                })
                                .collect::<Result<Vec<_>, _>>()?;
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
