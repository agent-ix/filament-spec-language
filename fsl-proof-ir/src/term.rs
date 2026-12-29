// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original occurrences, private arena identifiers and the shared program.

use std::collections::HashSet;
use std::sync::atomic::{AtomicU64, Ordering};

use filament_contract_model::{
    CheckedAbstractionFrame, CheckedNodeId, CheckedOccurrence, CheckedPackageV2,
    CheckedSemanticNodeV2, CheckedTerm, RequirementItemRow,
};
use filament_exact::{
    Bounds as ExecutionBounds, Stop, StopRecord, StorageBudget, StorageLease, Value, ValueType,
};
use ix_trace_rs::implements;

use crate::goal::{Goal, GoalRecord};
use crate::inventory::ProofTool;
use crate::law::Law;
use crate::product::{Lane, Product, ProductDraft, ProductSubject};
use crate::rule::RuleKind;
use crate::shape::{Field, FieldInput, ScalarLaw, Shape, Size};

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) struct Arena(u64);

impl Arena {
    fn allocate() -> Result<Self, Diagnostic<'static>> {
        static NEXT: AtomicU64 = AtomicU64::new(1);
        NEXT.try_update(Ordering::Relaxed, Ordering::Relaxed, |value| {
            value.checked_add(1)
        })
        .map(Self)
        .map_err(|_| Diagnostic::new(DiagnosticCode::Capacity))
    }
}

macro_rules! ids {
    ($($(#[$doc:meta])* $name:ident),+ $(,)?) => {
        $(
            $(#[$doc])*
            #[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
            pub struct $name {
                pub(crate) arena: Arena,
                pub(crate) index: u32,
            }

            impl $name {
                /// The ordinal within its owning arena.
                pub const fn ordinal(self) -> u32 { self.index }
            }
        )+
    };
}

ids! {
    /// An inline shape in its originating program.
    ShapeId,
    /// One typed read site.
    SiteId,
    /// One field identity in an ordered declaration.
    FieldId,
    /// One admitted law.
    LawId,
    /// A typed block with one ordered entry signature.
    BlockId,
    /// An original invocation member.
    CallId,
    /// One bound in the original scope.
    BoundId,
    /// One exact constant.
    ValueId,
    /// One mandatory proof goal.
    GoalId,
    /// A transition product.
    ProductId,
    /// One retained environment binding.
    BindingId,
    /// A physical ABI type selected by the layout owner.
    TypeId,
    /// An immutable program in its own arena.
    ProgramId,
}

/// An SSA slot owned by a single proof program.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct Slot {
    arena: Arena,
    index: u32,
    site: Option<SiteId>,
}

impl Slot {
    /// The ordinal within the owning arena.
    pub const fn ordinal(self) -> u32 {
        self.index
    }

    /// The original checked value site, when this is a source-backed slot.
    pub const fn site(self) -> Option<SiteId> {
        self.site
    }
}

/// The original occurrence with its package closure, node, role and ordinal.
#[derive(Clone, Copy, Debug)]
pub struct Occurrence<'a> {
    package: &'a CheckedPackageV2,
    node: &'a CheckedSemanticNodeV2,
    site: &'a CheckedOccurrence,
}

impl<'a> Occurrence<'a> {
    /// Borrow an occurrence only when the admitted package owns its node and role.
    #[implements("FSpec-FR-840-AC-6")]
    pub fn from_checked(
        package: &'a CheckedPackageV2,
        node: &CheckedNodeId,
        site: &CheckedOccurrence,
    ) -> Option<Self> {
        let original = package
            .resolved_graph()
            .nodes
            .iter()
            .zip(package.structural_keys())
            .find_map(|(original, structural)| {
                (&original.node_id == node || structural.as_ref() == node).then_some(original)
            })?;
        let site = original
            .occurrences
            .iter()
            .find(|original| *original == site)?;
        Some(Self {
            package,
            node: original,
            site,
        })
    }

    /// The original admitted package.
    pub const fn package(self) -> &'a CheckedPackageV2 {
        self.package
    }
    /// The original checked node.
    pub const fn node(self) -> &'a CheckedNodeId {
        &self.node.node_id
    }
    /// The occurrence role and its checked ordinal.
    pub const fn site(self) -> &'a CheckedOccurrence {
        self.site
    }

    /// The original graph node and its checked term and semantic type.
    pub const fn original(self) -> &'a CheckedSemanticNodeV2 {
        self.node
    }

    pub(crate) fn same(self, other: Self) -> bool {
        std::ptr::eq(self.package, other.package)
            && std::ptr::eq(self.node, other.node)
            && std::ptr::eq(self.site, other.site)
    }
}

mod control;
mod invariant_members;
mod lower;
mod producer;
mod site_bindings;
pub(crate) mod storage;
mod validate;
pub use invariant_members::{invariant_members, InvariantProofMember, InvariantProofMembers};
pub(crate) use producer::{admit_requirement, checked_rule};
#[cfg(test)]
mod tests;
pub use producer::{
    checked_function_parts, checked_operation, original_operation, original_reads, prepare_member,
    CallResult, CallSite, CheckedOperation, MemberOrigin, ReadBinding, ReadCensus, ReadCondition,
};
pub use site_bindings::SiteInstruction;

/// A declaration represented by its original checked declaration occurrence.
pub type Declaration<'a> = Occurrence<'a>;

/// The original type arguments, in declaration order.
pub type Instantiation<'a> = &'a [ShapeId];

/// A digest of a checked subject, policy or artifact.
pub type Digest = [u8; 32];

/// The original checked evaluation profile.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Profile(pub Digest);

/// The phase of a value read.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum Phase {
    /// The state and arguments on entry.
    Entry,
    /// The state reached at the site.
    Current,
    /// The return value and resulting observable state.
    Result,
}

/// A kind of refusal at an original proof locus.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Cause {
    /// A value was outside the indicated law's domain.
    Domain(LawId),
    /// The semantic reason retained by a reached checked law.
    Semantic(LawId, filament_exact::SemanticStop),
    /// The checked collection operation reached an unavailable source occurrence.
    UnavailableOccurrence(LawId, usize),
    /// The checked site has no matching implementation binding.
    Binding(SiteId),
    /// The original checked occurrence has no supported reading in this route.
    Unsupported,
    /// The original bound was reached.
    Limit(BoundId),
    /// Required evidence is missing or does not match.
    Evidence(Digest),
}

/// The first reached result of an evaluation.
#[derive(Debug)]
pub enum Eval<T, Observations> {
    /// A value and its retained observations.
    Val(T, Observations),
    /// Definedness failed at the reached site.
    Undefined(SiteId, Cause),
    /// A checked operation refused at the reached site.
    Refused(SiteId, Cause),
    /// Evidence is incomplete at the reached site.
    Incomplete(SiteId, Cause),
    /// The original owner signalled a terminal stop.
    Stop(StopRecord),
}

/// The semantic widths, extents and transition allowance in the original scope.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Bounds {
    widths: Box<[u32]>,
    sizes: Box<[Size]>,
    depth: u32,
    steps: Option<u64>,
}

fn declared_size(shape: &Shape<'_>) -> Option<Size> {
    match shape {
        Shape::Seq { size, .. } | Shape::Map { size, .. } | Shape::Population { cap: size, .. } => {
            Some(*size)
        }
        _ => None,
    }
}

impl Bounds {
    /// Retain the admitted widths, size bounds and requested depth and steps.
    pub fn admit(
        widths: Box<[u32]>,
        sizes: Box<[Size]>,
        depth: u32,
        steps: Option<u64>,
    ) -> Option<Self> {
        (!widths.contains(&0)
            && sizes.iter().all(|size| match size {
                Size::Finite(bound) => bound.minimum() <= bound.maximum(),
                Size::Mathematical => true,
            }))
        .then_some(Self {
            widths,
            sizes,
            depth,
            steps,
        })
    }
    /// The original fixed widths in positional order.
    pub fn widths(&self) -> &[u32] {
        &self.widths
    }
    /// The original declared size bounds.
    pub fn sizes(&self) -> &[Size] {
        &self.sizes
    }
    /// The applicable structural depth.
    pub const fn depth(&self) -> u32 {
        self.depth
    }
    /// The explicit transition bound, when one was supplied.
    pub const fn steps(&self) -> Option<u64> {
        self.steps
    }
}

/// An original checked selection projected for a proof consumer.
/// Concrete preparation and ownership remain with the checked package reader.
///
/// ```compile_fail,E0616
/// use fsl_proof_ir::term::Selected;
/// fn change_request<M, B, S>(mut selected: Selected<'_, M, B, S>) {
///     selected.request_index = 2;
/// }
/// ```
#[derive(Debug)]
pub struct Selected<'a, Members: ?Sized, Bindings: ?Sized, Scope: ?Sized> {
    occurrence: Occurrence<'a>,
    members: &'a Members,
    inputs: &'a [Occurrence<'a>],
    bindings: &'a Bindings,
    scope: &'a Scope,
    request_index: u32,
}

impl<'a, Members: ?Sized, Bindings: ?Sized, Scope: ?Sized> Selected<'a, Members, Bindings, Scope> {
    /// Borrow the checked package reader's concrete members, bindings and limits.
    ///
    /// This projection preserves the supplied authority and order. The reader
    /// must have resolved the scope, member census and imported closure before
    /// issuing its concrete checked job.
    pub const fn project(
        occurrence: Occurrence<'a>,
        members: &'a Members,
        inputs: &'a [Occurrence<'a>],
        bindings: &'a Bindings,
        scope: &'a Scope,
        request_index: u32,
    ) -> Self {
        Self {
            occurrence,
            members,
            inputs,
            bindings,
            scope,
            request_index,
        }
    }

    /// The original checked item.
    pub const fn occurrence(&self) -> Occurrence<'a> {
        self.occurrence
    }
    /// The original ordered member projection.
    pub const fn members(&self) -> &Members {
        self.members
    }
    /// The required input sites in declaration order.
    pub const fn inputs(&self) -> &[Occurrence<'a>] {
        self.inputs
    }
    /// The original bindings.
    pub const fn bindings(&self) -> &Bindings {
        self.bindings
    }
    /// The checked extent and proof scope.
    pub const fn scope(&self) -> &Scope {
        self.scope
    }
    /// The request-local position.
    pub const fn request_index(&self) -> u32 {
        self.request_index
    }
}

/// The original occurrence and the adapter's typed borrows for an evaluation site.
#[derive(Clone, Copy, Debug)]
pub struct ReadSite<'a> {
    occurrence: Occurrence<'a>,
    binding: Option<ReadBinding<'a>>,
    call_result: Option<CallResult<'a>>,
    phase: Phase,
    lane: u32,
    path: &'a CheckedTerm,
    domain: ReadDomain<'a>,
    population_type: Option<ValueType>,
}

/// The Exact type borrowed by an original read, including census-owned
/// population bounds that have no standalone package type node.
#[derive(Clone, Copy, Debug)]
pub enum ReadDomain<'a> {
    /// A checked Exact type borrowed from the admitted package.
    Exact(&'a ValueType),
    /// A cardinality limit carried by the original checked clause census.
    Population(u64),
}

impl<'a> ReadDomain<'a> {
    /// Borrow the package-owned type, when this read is not a census domain.
    pub fn exact(self) -> Option<&'a ValueType> {
        match self {
            Self::Exact(domain) => Some(domain),
            Self::Population(_) => None,
        }
    }

    /// Visit the exact value type, materializing a population bound only for
    /// the duration of the call.
    pub fn with_type<R>(self, use_type: impl FnOnce(&ValueType) -> R) -> R {
        match self {
            Self::Exact(domain) => use_type(domain),
            Self::Population(maximum) => {
                let domain = ValueType::Population(Some(maximum));
                use_type(&domain)
            }
        }
    }

    pub(crate) fn same(self, other: Self) -> bool {
        match (self, other) {
            (Self::Exact(left), Self::Exact(right)) => std::ptr::eq(left, right),
            (Self::Population(left), Self::Population(right)) => left == right,
            _ => false,
        }
    }

    pub(crate) fn try_eq_bounded(
        self,
        other: Self,
        bounds: &ExecutionBounds,
        storage: &StorageBudget,
    ) -> Result<bool, Stop> {
        self.with_type(|left| {
            other.with_type(|right| left.try_eq_bounded(right, bounds, storage))
        })
    }

    pub(crate) fn try_eq_value(
        self,
        other: &ValueType,
        bounds: &ExecutionBounds,
        storage: &StorageBudget,
    ) -> Result<bool, Stop> {
        self.with_type(|domain| domain.try_eq_bounded(other, bounds, storage))
    }

    pub(crate) fn admits(
        self,
        value: &Value,
        bounds: &ExecutionBounds,
        storage: &StorageBudget,
    ) -> Result<bool, Stop> {
        self.with_type(|domain| domain.admits(value, bounds, storage))
    }
}

impl<'a> ReadSite<'a> {
    /// Retain the exact access term and positional domain supplied by the checked reader.
    pub const fn project(
        occurrence: Occurrence<'a>,
        phase: Phase,
        lane: u32,
        path: &'a CheckedTerm,
        domain: &'a ValueType,
    ) -> Self {
        Self {
            occurrence,
            binding: None,
            call_result: None,
            phase,
            lane,
            path,
            domain: ReadDomain::Exact(domain),
            population_type: None,
        }
    }

    fn for_binding(binding: ReadBinding<'a>, path: &'a CheckedTerm, domain: &'a ValueType) -> Self {
        Self {
            occurrence: binding.original(),
            binding: Some(binding),
            call_result: None,
            phase: Phase::Entry,
            lane: 0,
            path,
            domain: ReadDomain::Exact(domain),
            population_type: None,
        }
    }

    /// Retain an input's exact census-owned population domain.
    pub(super) fn for_population_binding(
        binding: ReadBinding<'a>,
        path: &'a CheckedTerm,
    ) -> Option<Self> {
        Some(Self {
            occurrence: binding.original(),
            binding: Some(binding),
            call_result: None,
            phase: Phase::Entry,
            lane: 0,
            path,
            domain: ReadDomain::Population(binding.population_cap()?),
            population_type: Some(ValueType::Population(Some(binding.population_cap()?))),
        })
    }

    fn for_call_result(result: CallResult<'a>, domain: &'a ValueType) -> Self {
        Self {
            occurrence: result.original(),
            binding: None,
            call_result: Some(result),
            phase: Phase::Result,
            lane: 0,
            path: result.path(),
            domain: ReadDomain::Exact(domain),
            population_type: None,
        }
    }

    /// The selected occurrence for this access, or the owner of a binding read.
    pub const fn occurrence(&self) -> Occurrence<'a> {
        self.occurrence
    }
    /// The original input binding, independent of its use occurrences.
    pub const fn binding(&self) -> Option<ReadBinding<'a>> {
        self.binding
    }
    /// The exact checked operation result that owns this typed site.
    pub const fn call_result(&self) -> Option<CallResult<'a>> {
        self.call_result
    }
    /// The evaluation phase.
    pub const fn phase(&self) -> Phase {
        self.phase
    }
    /// The original named execution lane.
    pub const fn lane(&self) -> u32 {
        self.lane
    }
    /// The original checked access path.
    pub const fn path(&self) -> &'a CheckedTerm {
        self.path
    }
    /// The checked Exact type at the site.
    ///
    /// Population reads return their effective population type. Use
    /// [`Self::read_domain`] when the census-owned population distinction matters.
    pub fn domain(&self) -> &ValueType {
        match self.domain {
            ReadDomain::Exact(domain) => domain,
            ReadDomain::Population(_) => self
                .population_type
                .as_ref()
                .expect("population reads retain their effective type"),
        }
    }

    /// The original read's domain, including census-owned populations.
    pub const fn read_domain(&self) -> ReadDomain<'a> {
        self.domain
    }

    fn same(&self, other: &Self) -> bool {
        let same_binding = match (self.binding, other.binding) {
            (None, None) => true,
            (Some(left), Some(right)) => left.same(right),
            _ => false,
        };
        let same_domain = self.domain.same(other.domain);
        self.occurrence.same(other.occurrence)
            && same_binding
            && match (self.call_result, other.call_result) {
                (None, None) => true,
                (Some(left), Some(right)) => left.same(right),
                _ => false,
            }
            && self.phase == other.phase
            && self.lane == other.lane
            && std::ptr::eq(self.path, other.path)
            && same_domain
    }
}

/// A source site whose original accessed value has one semantic shape.
#[derive(Debug)]
pub struct Site<'a> {
    read: ReadSite<'a>,
    shape: ShapeId,
    abi: TypeId,
}

/// One original value access or invocation action in the shared site arena.
#[derive(Debug)]
pub enum SiteEntry<'a> {
    /// A checked value site with its exact shape.
    Value(Site<'a>),
    /// A checked invocation action without a value representation.
    Call(CallSite<'a>),
}

impl<'a> SiteEntry<'a> {
    /// The typed site when this entry owns a value.
    pub const fn value(&self) -> Option<&Site<'a>> {
        match self {
            Self::Value(site) => Some(site),
            Self::Call(_) => None,
        }
    }

    /// The original invocation when this entry owns an action.
    pub const fn call(&self) -> Option<CallSite<'a>> {
        match self {
            Self::Value(_) => None,
            Self::Call(site) => Some(*site),
        }
    }
}

impl<'a> Site<'a> {
    /// The original typed path, domain and observation context.
    pub const fn read(&self) -> ReadSite<'a> {
        self.read
    }

    /// The semantic shape of the original site.
    pub const fn shape(&self) -> ShapeId {
        self.shape
    }
}

/// The resolved Rust call's original definition, ABI and frame.
#[derive(Debug)]
pub struct Resolved<'a, Abi> {
    pub(crate) item: &'a [String],
    pub(crate) module: &'a [String],
    pub(crate) args: &'a [ValueType],
    pub(crate) abi: &'a Abi,
    pub(crate) frame: &'a CheckedAbstractionFrame,
    pub(crate) adapter: Digest,
    pub(crate) closure: Digest,
}

impl<'a, Abi> Resolved<'a, Abi> {
    /// Borrow the result of the original source resolver.
    pub const fn project(
        item: &'a [String],
        module: &'a [String],
        args: &'a [ValueType],
        abi: &'a Abi,
        frame: &'a CheckedAbstractionFrame,
        adapter: Digest,
        closure: Digest,
    ) -> Self {
        Self {
            item,
            module,
            args,
            abi,
            frame,
            adapter,
            closure,
        }
    }

    /// The original function or method definition.
    pub const fn item(&self) -> &'a [String] {
        self.item
    }
    /// The original source module.
    pub const fn module(&self) -> &'a [String] {
        self.module
    }
    /// The original concrete type arguments, available before shape interning.
    pub const fn args(&self) -> &'a [ValueType] {
        self.args
    }
    /// The binding owner's resolved ABI.
    pub const fn abi(&self) -> &'a Abi {
        self.abi
    }
    /// The original checked effect frame.
    pub const fn frame(&self) -> &'a CheckedAbstractionFrame {
        self.frame
    }
    /// The binding adapter's identity.
    pub const fn adapter(&self) -> Digest {
        self.adapter
    }
    /// The source closure's identity.
    pub const fn closure(&self) -> Digest {
        self.closure
    }
}

/// Whether this member owes an actual independent implementation invocation.
#[derive(Debug)]
pub enum Invocation<'a, Snapshot, Abi> {
    /// The semantic evaluator reads named inputs.
    InputsOnly,
    /// The implementation path reads the original immutable source snapshot.
    Call(&'a Snapshot, Resolved<'a, Abi>),
}

/// Read-only projection supplied by the adapter for the one original checked
/// member and its resolved invocation. A production consumer specifies that
/// adapter's concrete type as its source.
pub trait MemberSource<'a, Snapshot, Abi> {
    /// The concrete checked domain adapter retained by this source.
    type Declarations: crate::shape::Declarations<'a>;
    /// The original selected member occurrence.
    fn original(&self) -> Occurrence<'a>;
    /// The checked selection retained by this source.
    fn selection(&self) -> Option<MemberOrigin<'a>> {
        None
    }
    /// The same declaration and observation projections used by this source.
    fn declarations(&'a self) -> &'a Self::Declarations;
    /// The original execution owners, when preparation already retained them.
    fn execution_scope(&self) -> Option<(&'a ExecutionBounds, &'a StorageBudget)> {
        None
    }
    /// The original selected semantic rule.
    fn kind(&self) -> RuleKind;
    /// The complete scoped semantic widths, sizes and trace bounds.
    fn bounds(&self) -> &Bounds;
    /// The complete ordered checked census of original read paths and domains.
    fn reads(&self) -> &[ReadSite<'a>];
    /// The original input-only or resolved code invocation for this member.
    fn invocation(&self) -> &Invocation<'a, Snapshot, Abi>;
    /// The retained Exact domain of this original checked invocation result.
    fn call_result_domain(&self, _result: CallResult<'a>) -> Option<&'a ValueType> {
        None
    }
    /// Whether this concrete original source carries its admitted observation.
    fn has_observation(&self) -> bool {
        false
    }
}

/// The effect comparison sites in their original order.
#[derive(Debug)]
pub struct EffectSet {
    pub(crate) sites: Box<[SiteId]>,
}

impl EffectSet {
    /// Every observed effect site in the original program.
    pub fn sites(&self) -> &[SiteId] {
        &self.sites
    }
}

/// A selected checked member and its immutable invocation context.
///
/// ```compile_fail,E0616
/// use fsl_proof_ir::term::PreparedMember;
/// fn replace_job<'a, J, S, A>(
///     mut member: PreparedMember<'a, J, S, A>,
///     job: &'a J,
/// ) {
///     member.job = job;
/// }
/// ```
///
/// ```compile_fail,E0308
/// use fsl_proof_ir::term::PreparedMember;
/// #[repr(transparent)]
/// struct OtherSource<J>(J);
/// fn change_owner<'a, J, S, A>(
///     member: PreparedMember<'a, OtherSource<J>, S, A>,
/// ) -> PreparedMember<'a, J, S, A> {
///     member
/// }
/// ```
///
/// ```compile_fail,E0599
/// use fsl_proof_ir::term::{PreparedMember, Program};
/// fn pair_with_another_job<J>(job: &J, program: &Program<'_>) {
///     let _ = PreparedMember::<J, (), ()>::project(job, program);
/// }
/// ```
#[derive(Debug)]
pub struct PreparedMember<'a, Job, Snapshot, Abi> {
    job: &'a Job,
    invocation: &'a Invocation<'a, Snapshot, Abi>,
    program: Program<'a>,
}

impl<'a, Job, Snapshot, Abi> PreparedMember<'a, Job, Snapshot, Abi> {
    /// The reader-owned checked job.
    pub const fn job(&self) -> &'a Job {
        self.job
    }
    /// The source adapter's original invocation projection. The concrete
    /// backend planner admits its own retained resolver loan before execution.
    pub const fn invocation(&self) -> &Invocation<'a, Snapshot, Abi> {
        self.invocation
    }
    /// The original checked reads in evaluation order.
    pub fn reads(&self) -> impl ExactSizeIterator<Item = &Site<'a>> + '_ {
        self.program.reads()
    }
    /// The sealed semantic program used by this member.
    pub const fn program(&self) -> &Program<'a> {
        &self.program
    }

    /// The exact checked operation joined to this member's resolved call.
    pub const fn operation(&self) -> Option<CheckedOperation<'a>> {
        self.program.operation()
    }
    /// The original effect comparisons.
    pub const fn effects(&self) -> &EffectSet {
        &self.program.effects
    }

    /// Join the concrete plan to this exact program and its original source.
    #[implements("FSpec-FR-840-AC-6")]
    pub fn material<Plan: PhysicalPlan<Source = Job>>(
        &self,
        plan: Plan,
    ) -> Result<Material<'_, 'a, Plan>, Diagnostic<'a>> {
        self.program.admit_material(&plan)?;
        Ok(Material {
            program: &self.program,
            source: self.job,
            plan,
        })
    }
}

/// The identity of one admitted evidence dependency.
///
/// ```compile_fail,E0616
/// use fsl_proof_ir::term::Receipt;
/// fn replace_subject(mut receipt: Receipt) {
///     receipt.subject = [0; 32];
/// }
/// ```
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Receipt {
    pub(crate) subject: Digest,
    pub(crate) policy: Digest,
    pub(crate) artifact: Digest,
    pub(crate) dependencies: Box<[Digest]>,
}

impl Receipt {
    /// The exact subject authenticated by this evidence.
    pub const fn subject(&self) -> Digest {
        self.subject
    }
    /// The exact policy under which the evidence was admitted.
    pub const fn policy(&self) -> Digest {
        self.policy
    }
    /// The exact evidence artifact.
    pub const fn artifact(&self) -> Digest {
        self.artifact
    }
    /// The original evidence dependency closure in order.
    pub fn dependencies(&self) -> &[Digest] {
        &self.dependencies
    }
}

/// A classified refusal from program admission or emission.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DiagnosticCode {
    /// A bound or arena index could not be represented.
    Capacity,
    /// An identifier did not belong to the original arena or package.
    ForeignOwner,
    /// A required shape, site, block, or obligation is absent.
    MissingMember,
    /// A required member was supplied twice.
    DuplicateMember,
    /// A typed control-flow edge or operand is inconsistent.
    InvalidProgram,
}

/// The original locus of a typed proof refusal.
#[derive(Clone, Copy, Debug)]
pub struct Diagnostic<'a> {
    pub(crate) code: DiagnosticCode,
    pub(crate) original: Option<Occurrence<'a>>,
    pub(crate) inner: Option<Occurrence<'a>>,
}

impl<'a> Diagnostic<'a> {
    pub(crate) const fn new(code: DiagnosticCode) -> Self {
        Self {
            code,
            original: None,
            inner: None,
        }
    }
    /// Report the checked occurrence that owns this refusal.
    pub const fn at(code: DiagnosticCode, original: Occurrence<'a>) -> Self {
        Self {
            code,
            original: Some(original),
            inner: None,
        }
    }
    /// The classification used by the requesting command.
    pub const fn code(self) -> DiagnosticCode {
        self.code
    }
    /// The original selected occurrence, when available.
    pub const fn original(self) -> Option<Occurrence<'a>> {
        self.original
    }
    /// The failing inner site, when available.
    pub const fn inner(self) -> Option<Occurrence<'a>> {
        self.inner
    }
}

/// Checked proof preparation or value reification could not complete.
#[derive(Debug)]
pub enum ProofRefusal<'a> {
    /// The original checked input disagreed at the given locus.
    Admission(Diagnostic<'a>),
    /// The original owner stopped the operation.
    Stopped(Stop),
}

impl<'a> From<Diagnostic<'a>> for ProofRefusal<'a> {
    fn from(value: Diagnostic<'a>) -> Self {
        Self::Admission(value)
    }
}

impl From<Stop> for ProofRefusal<'_> {
    fn from(value: Stop) -> Self {
        Self::Stopped(value)
    }
}

/// The coverage obligation attached to the original checked value.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CoverRole {
    /// The original precondition holds for an admitted input.
    PremiseTruth,
    /// Evaluation reaches this assertion after its ordered premises and value.
    AssertionReached(GoalId),
}

/// One instruction in the shared typed SSA program.
#[derive(Debug)]
pub enum Op {
    /// Materialize an admitted value.
    Const(ValueId),
    /// Read the original site in its owning phase.
    Read,
    /// Construct one typed product or sum value.
    Construct(ShapeId),
    /// Select a checked field.
    Select(FieldId),
    /// Apply the original admitted law.
    Apply(LawId),
    /// Evaluate one child region selected by a Boolean.
    Branch,
    /// Evaluate one alternative selected by a checked tag.
    Switch(Box<[crate::shape::Tag]>),
    /// Traverse the admitted extent with its original cardinality, law and body.
    Iterate(BoundId, LawId),
    /// Invoke the original selected call.
    Call(CallId),
    /// Project one observation at its original phase.
    Observe(Phase),
    /// Prove the premise defined before restricting the domain.
    Require,
    /// Report the selected kind of coverage in the original domain.
    Cover(CoverRole),
    /// Check a mandatory goal.
    Assert(GoalId),
    /// Return the region results.
    Return,
    /// Preserve the first reached undefined outcome.
    Undefined(Cause),
    /// Preserve the first reached refusal.
    Refused(Cause),
    /// Evaluate the selected checked transition product.
    RunProduct(ProductId),
}

/// An ordered typed output slot.
pub type TypedSlot = (Slot, ShapeId);

/// A child block with its captured arguments in the declared entry order.
/// An iteration's formal element follows these arguments in the child block.
pub type Child = (BlockId, Box<[Slot]>);

#[derive(Debug)]
enum Constant<'a> {
    Borrowed(&'a Value),
    Owned(Value),
}

impl Constant<'_> {
    fn as_value(&self) -> &Value {
        match self {
            Self::Borrowed(value) => value,
            Self::Owned(value) => value,
        }
    }
}

/// A checked instruction and its original source custody.
#[derive(Debug)]
pub struct Instruction<'a> {
    operation: Op,
    inputs: Box<[Slot]>,
    outputs: Box<[TypedSlot]>,
    children: Box<[Child]>,
    site: SiteId,
    origin: Occurrence<'a>,
    checked_operands: Option<&'a [CheckedTerm]>,
    checked_application: Option<&'a filament_contract_model::CheckedApplicationOperation>,
    synthesized_control: Option<&'a filament_contract_model::CheckedApplicationOperation>,
    constructor_tag: Option<crate::shape::Tag>,
}

impl<'a> Instruction<'a> {
    /// The closed operation.
    pub const fn operation(&self) -> &Op {
        &self.operation
    }
    /// Inputs in original evaluation order.
    pub fn inputs(&self) -> &[Slot] {
        &self.inputs
    }
    /// The ordered typed output slots.
    pub fn outputs(&self) -> &[TypedSlot] {
        &self.outputs
    }
    /// The declared regions and entry arguments.
    pub fn children(&self) -> &[Child] {
        &self.children
    }
    /// The original evaluated site.
    pub const fn site(&self) -> SiteId {
        self.site
    }
    /// The original occurrence.
    pub const fn origin(&self) -> Occurrence<'a> {
        self.origin
    }

    /// Original application arguments in authored order, including lazy operands.
    pub const fn checked_operands(&self) -> Option<&'a [CheckedTerm]> {
        self.checked_operands
    }

    /// Original checked operation whose demand or computation this instruction implements.
    pub const fn checked_application(
        &self,
    ) -> Option<&'a filament_contract_model::CheckedApplicationOperation> {
        self.checked_application
    }

    /// The original declared arm selected by a checked sum construction.
    pub const fn constructor_tag(&self) -> Option<crate::shape::Tag> {
        self.constructor_tag
    }

    /// The original control law that generated this decisive arm value.
    ///
    /// A synthesized arm value does not introduce another authored decision.
    pub const fn synthesized_control(
        &self,
    ) -> Option<&'a filament_contract_model::CheckedApplicationOperation> {
        self.synthesized_control
    }

    pub(crate) fn binding_body(&self, law: &crate::law::CatalogLaw<'a>) -> Option<&Child> {
        let [initializer] = self.inputs() else {
            return None;
        };
        let [child] = self.children() else {
            return None;
        };
        let original = self.checked_application()?;
        let [CheckedTerm::Binding {
            binder: Some(_), ..
        }, _] = self.checked_operands()?
        else {
            return None;
        };
        (std::ptr::eq(original, law.checked())
            && child.1.last() == Some(initializer)
            && self.outputs().len() == 1)
            .then_some(child)
    }
}

/// A typed region with one ordered parameter list and exit.
#[derive(Debug)]
pub struct Block<'a> {
    params: Box<[TypedSlot]>,
    body: Box<[Instruction<'a>]>,
    exit: Instruction<'a>,
}

impl<'a> Block<'a> {
    /// The declared entry slots.
    pub fn params(&self) -> &[TypedSlot] {
        &self.params
    }
    /// The original instruction order.
    pub fn body(&self) -> &[Instruction<'a>] {
        &self.body
    }
    /// The region's single exit.
    pub const fn exit(&self) -> &Instruction<'a> {
        &self.exit
    }
}

/// A draft instruction checked by the program builder before insertion.
pub struct InstructionInput<'a> {
    /// The original typed operation.
    pub operation: Op,
    /// Operand slots.
    pub inputs: Box<[Slot]>,
    /// Declared result slots and shapes.
    pub outputs: Box<[TypedSlot]>,
    /// Child regions and their ordered arguments.
    pub children: Box<[Child]>,
    /// Checked evaluation site.
    pub site: SiteId,
    /// Checked source occurrence.
    pub origin: Occurrence<'a>,
}

/// One semantic proof program. Construction is restricted to the checked builder.
///
/// ```compile_fail,E0423
/// use fsl_proof_ir::term::ProgramId;
/// let forged = ProgramId(1);
/// ```
///
/// ```compile_fail,E0616
/// use fsl_proof_ir::{rule::RuleKind, term::Program};
/// fn forge(mut checked: Program<'_>) {
///     checked.kind = RuleKind::Value;
/// }
/// ```
#[derive(Debug)]
pub struct Program<'a> {
    id: ProgramId,
    original: Occurrence<'a>,
    requirement: Option<&'a RequirementItemRow>,
    invariant_member: Option<InvariantProofMember<'a>>,
    operation: Option<CheckedOperation<'a>>,
    shapes: Box<[Shape<'a>]>,
    shape_domains: Box<[Option<&'a ValueType>]>,
    sites: Box<[SiteEntry<'a>]>,
    reads: Box<[SiteId]>,
    fields: Box<[FieldInput<'a>]>,
    laws: Box<[Law<'a>]>,
    blocks: Box<[Block<'a>]>,
    entry: BlockId,
    kind: RuleKind,
    calls: Box<[Occurrence<'a>]>,
    dependencies: Box<[Receipt]>,
    goals: Box<[GoalRecord<'a>]>,
    products: Box<[Product<'a>]>,
    constants: Box<[Constant<'a>]>,
    bounds: &'a Bounds,
    slots: Box<[ShapeId]>,
    effects: EffectSet,
    pub(crate) evaluation: Option<(&'a ExecutionBounds, &'a StorageBudget)>,
    original_observation: bool,
    _shape_storage: Option<StorageLease>,
}

impl<'a> Program<'a> {
    /// This program's internal identity.
    pub const fn id(&self) -> ProgramId {
        self.id
    }
    /// The original checked occurrence retained by this program.
    pub const fn original(&self) -> Occurrence<'a> {
        self.original
    }

    /// Check the exact execution owners supplied to program preparation.
    pub fn uses_execution_scope(&self, bounds: &ExecutionBounds, storage: &StorageBudget) -> bool {
        self.evaluation.is_some_and(|(held_bounds, held_storage)| {
            std::ptr::eq(held_bounds, bounds) && std::ptr::eq(held_storage, storage)
        })
    }

    /// The original requirement row, when the program was prepared from one.
    pub const fn requirement(&self) -> Option<&'a RequirementItemRow> {
        self.requirement
    }

    /// A generated invariant member, retaining its exact ordered census loan.
    pub const fn invariant_member(&self) -> Option<InvariantProofMember<'a>> {
        self.invariant_member
    }

    /// The semantic operation owed by this program. Rust execution custody
    /// is the concrete backend plan's own resolver loan.
    pub const fn operation(&self) -> Option<CheckedOperation<'a>> {
        self.operation
    }
    /// The source rule that owns these obligations.
    pub const fn kind(&self) -> RuleKind {
        self.kind
    }
    /// The single typed entry block.
    pub const fn entry(&self) -> BlockId {
        self.entry
    }
    /// The member's requested scope. The checked cardinalities used by
    /// physical planning are available through [Self::bound].
    pub const fn bounds(&self) -> &Bounds {
        self.bounds
    }

    /// Borrow an original checked size in the program's bound arena.
    pub fn bound(&self, position: u32) -> Option<(BoundId, Size)> {
        self.indexed_bounds().nth(position as usize)
    }

    /// All checked size bounds in the original shape arena order.
    pub fn indexed_bounds(&self) -> impl Iterator<Item = (BoundId, Size)> + '_ {
        self.shapes
            .iter()
            .filter_map(declared_size)
            .enumerate()
            .map(|(index, size)| {
                (
                    BoundId {
                        arena: self.id.arena,
                        index: index as u32,
                    },
                    size,
                )
            })
    }
    /// Every interned shape in arena order.
    pub fn shapes(&self) -> &[Shape<'a>] {
        &self.shapes
    }
    /// Every original shape together with its sealed arena ID, in order.
    pub fn indexed_shapes(&self) -> impl ExactSizeIterator<Item = (ShapeId, &Shape<'a>)> + '_ {
        self.shapes.iter().enumerate().map(|(index, shape)| {
            (
                ShapeId {
                    arena: self.id.arena,
                    index: index as u32,
                },
                shape,
            )
        })
    }
    /// The original Exact type of a projected shape, when it has one.
    ///
    /// Internal children of native Text, Bytes and JSON do not have separate
    /// Exact value types.
    pub fn shape_domain(&self, id: ShapeId) -> Option<&'a ValueType> {
        self.shape(id)?;
        self.shape_domains[id.index as usize]
    }

    /// Whether physical planning needs the concrete original observation.
    pub fn requires_observation(&self) -> bool {
        self.shapes
            .iter()
            .any(|shape| matches!(shape, Shape::Ref(_) | Shape::Population { .. }))
    }

    pub(crate) fn declared_widths(&self) -> impl Iterator<Item = u32> + '_ {
        self.shapes.iter().filter_map(|shape| match shape {
            Shape::Scalar(ScalarLaw::Ieee(float)) => Some(match float.width() {
                filament_exact::IeeeWidth::Binary32 => 32,
                filament_exact::IeeeWidth::Binary64 => 64,
            }),
            _ => None,
        })
    }
    /// Every site entry in contiguous arena order.
    pub fn site_entries(&self) -> &[SiteEntry<'a>] {
        &self.sites
    }
    /// Every typed value site, skipping invocation actions in arena order.
    pub fn sites(&self) -> impl Iterator<Item = &Site<'a>> + '_ {
        self.sites.iter().filter_map(SiteEntry::value)
    }
    /// The original read IDs, in checked order.
    pub fn read_site_ids(&self) -> &[SiteId] {
        &self.reads
    }
    /// The complete original read census, in checked order.
    pub fn reads(&self) -> impl ExactSizeIterator<Item = &Site<'a>> + '_ {
        self.reads.iter().map(|id| {
            self.site(*id)
                .expect("sealed read census has typed value sites")
        })
    }
    /// The backed original name, owner and position of a field.
    pub fn field_identity(&self, id: FieldId) -> Option<FieldInput<'a>> {
        owns(self.id.arena, id.arena, id.index, self.fields.len())
            .then(|| self.fields[id.index as usize])
    }
    /// Every used law in arena order.
    pub fn laws(&self) -> &[Law<'a>] {
        &self.laws
    }
    /// Borrow this program's original application law.
    pub fn law(&self, id: LawId) -> Option<&Law<'a>> {
        owns(self.id.arena, id.arena, id.index, self.laws.len())
            .then(|| &self.laws[id.index as usize])
    }
    /// Every typed region in arena order.
    pub fn blocks(&self) -> &[Block<'a>] {
        &self.blocks
    }
    /// Every owed invocation in checked order.
    pub fn calls(&self) -> &[Occurrence<'a>] {
        &self.calls
    }
    /// The sealed evidence dependencies in their original order.
    pub fn dependencies(&self) -> &[Receipt] {
        &self.dependencies
    }
    /// Every mandatory assertion in its original obligation order.
    pub fn goals(&self) -> impl ExactSizeIterator<Item = Goal<'_, 'a>> {
        self.goals.iter().map(|record| Goal::new(self, record))
    }
    /// Borrow one assertion only from this original semantic program.
    pub fn goal(&self, id: GoalId) -> Option<Goal<'_, 'a>> {
        owns(self.id.arena, id.arena, id.index, self.goals.len())
            .then(|| Goal::new(self, &self.goals[id.index as usize]))
    }
    /// The original shape of a program slot.
    pub fn slot_shape(&self, slot: Slot) -> Option<ShapeId> {
        owns(self.id.arena, slot.arena, slot.index, self.slots.len())
            .then(|| self.slots[slot.index as usize])
    }
    /// The analyzed products in arena order.
    pub fn products(&self) -> &[Product<'a>] {
        &self.products
    }
    /// Every exact constant in arena order.
    pub fn constants(&self) -> impl ExactSizeIterator<Item = &Value> {
        self.constants.iter().map(Constant::as_value)
    }
    /// Borrow this program's original checked constant.
    pub fn constant(&self, id: ValueId) -> Option<&Value> {
        owns(self.id.arena, id.arena, id.index, self.constants.len())
            .then(|| self.constants[id.index as usize].as_value())
    }

    pub(crate) fn slot_count(&self) -> usize {
        self.slots.len()
    }
    /// Borrow one shape only within this original program.
    pub fn shape(&self, id: ShapeId) -> Option<&Shape<'a>> {
        owns(self.id.arena, id.arena, id.index, self.shapes.len())
            .then(|| &self.shapes[id.index as usize])
    }

    /// Borrow a typed value site only within this original program.
    pub fn site(&self, id: SiteId) -> Option<&Site<'a>> {
        self.site_entry(id)?.value()
    }

    /// Borrow a typed value site or a checked action within this original program.
    pub fn site_entry(&self, id: SiteId) -> Option<&SiteEntry<'a>> {
        owns(self.id.arena, id.arena, id.index, self.sites.len())
            .then(|| &self.sites[id.index as usize])
    }

    /// Join a backend representation to its original semantic site.
    pub fn representation(
        &self,
        site: SiteId,
        slots: Box<[Slot]>,
        validity: RepresentationValidity,
    ) -> Result<Representation, Diagnostic<'a>> {
        let read = self
            .site(site)
            .ok_or_else(|| Diagnostic::at(DiagnosticCode::ForeignOwner, self.original))?;
        if slots
            .iter()
            .any(|slot| !owns(self.id.arena, slot.arena, slot.index, self.slots.len()))
        {
            return Err(Diagnostic::at(DiagnosticCode::ForeignOwner, self.original));
        }
        if slots.iter().collect::<HashSet<_>>().len() != slots.len() {
            return Err(Diagnostic::at(
                DiagnosticCode::DuplicateMember,
                self.original,
            ));
        }
        let matches_domain = match validity {
            RepresentationValidity::ExactDomain => matches!(slots.as_ref(), [slot]
                if slot.site() == Some(site) && self.slot_shape(*slot) == Some(read.shape())),
            RepresentationValidity::Block(id) => {
                if !owns(self.id.arena, id.arena, id.index, self.blocks.len()) {
                    return Err(Diagnostic::at(DiagnosticCode::ForeignOwner, self.original));
                }
                let block = &self.blocks[id.index as usize];
                matches!(block.exit().operation(), Op::Return)
                    && matches!(block.exit().inputs(), [slot] if self.slot_shape(*slot)
                        .is_some_and(|shape| matches!(self.shape(shape), Some(Shape::Bool))))
                    && block
                        .params()
                        .iter()
                        .map(|(_, shape)| *shape)
                        .eq(slots.iter().map(|slot| self.slots[slot.index as usize]))
            }
        };
        if !matches_domain {
            return Err(Diagnostic::at(
                DiagnosticCode::InvalidProgram,
                self.original,
            ));
        }
        Ok(Representation {
            site,
            shape: read.shape(),
            abi: read.abi,
            slots,
            validity,
        })
    }

    fn admit_material(&self, plan: &impl PhysicalPlan) -> Result<(), Diagnostic<'a>> {
        if self.id() != plan.program() {
            return Err(Diagnostic::at(DiagnosticCode::ForeignOwner, self.original));
        }
        if plan.encodings().len() != self.laws.len() {
            return Err(Diagnostic::at(DiagnosticCode::MissingMember, self.original));
        }
        if plan.lemmas() != &*self.dependencies {
            return Err(Diagnostic::at(DiagnosticCode::MissingMember, self.original));
        }
        let expects_call = plan.backend() != ProofTool::Lean && self.operation.is_some();
        match (expects_call, self.operation, plan.invocation()) {
            (true, Some(original), Some((operation, _))) if original.same(operation) => {}
            (false, _, None) => {}
            _ => return Err(Diagnostic::at(DiagnosticCode::MissingMember, self.original)),
        }
        if self.requires_observation() && !self.original_observation {
            return Err(Diagnostic::at(DiagnosticCode::MissingMember, self.original));
        }
        if plan
            .layout()
            .iter()
            .any(|layout| self.site(layout.site()).is_none())
            || plan.unwind().iter().any(|bound| {
                self.bound(bound.index)
                    .is_none_or(|(original, _)| original != *bound)
            })
        {
            return Err(Diagnostic::at(DiagnosticCode::ForeignOwner, self.original));
        }
        if plan
            .layout()
            .iter()
            .map(Representation::site)
            .collect::<HashSet<_>>()
            .len()
            != plan.layout().len()
        {
            return Err(Diagnostic::at(
                DiagnosticCode::DuplicateMember,
                self.original,
            ));
        }
        Ok(())
    }
}

fn owns(expected: Arena, actual: Arena, index: u32, length: usize) -> bool {
    actual == expected && (index as usize) < length
}

/// A plan for one physical representation, kept distinct from the semantic shape.
#[derive(Debug)]
pub struct Representation {
    pub(crate) site: SiteId,
    pub(crate) shape: ShapeId,
    pub(crate) abi: TypeId,
    pub(crate) slots: Box<[Slot]>,
    pub(crate) validity: RepresentationValidity,
}

/// The validity check retained by a plan for its original semantic site.
#[derive(Clone, Copy, Debug)]
pub enum RepresentationValidity {
    /// Use the saturated Exact site's original domain and single value slot.
    ExactDomain,
    /// An explicitly typed independent predicate over encoded slots.
    Block(BlockId),
}

impl Representation {
    /// The original semantic site that uses this representation.
    pub const fn site(&self) -> SiteId {
        self.site
    }
    /// The original semantic shape.
    pub const fn shape(&self) -> ShapeId {
        self.shape
    }
    /// The concrete ABI type.
    pub const fn abi(&self) -> TypeId {
        self.abi
    }
    /// The storage or symbolic slots in physical order.
    pub fn slots(&self) -> &[Slot] {
        &self.slots
    }
    /// The independent representation-validity block.
    pub const fn validity(&self) -> RepresentationValidity {
        self.validity
    }
}

/// An encoding selection made by a physical planner.
#[derive(Debug)]
pub enum Encoding<'a, Agreement> {
    /// The executable exact law.
    Exact,
    /// A proposed specialized representation and its planner-owned row.
    /// Only the concrete backend planner can admit its row as qualification.
    Qualified(&'a Agreement),
}

/// The physical plan borrowed by its matching syntax emitter.
///
/// Each emitter specifies its concrete plan type. A backend that consumes
/// qualification uses its own admitted plan and Agreement types as that
/// authority. An implementation for another type cannot enter that emitter.
pub trait PhysicalPlan {
    /// The concrete original member adapter this plan consumes.
    type Source;
    /// The backend's concrete agreement row type.
    type Agreement;
    /// The concrete planner's immutable admitted invocation loan.
    type Invocation;
    /// Which original program the backend admitted.
    fn program(&self) -> ProgramId;
    /// The selected tool.
    fn backend(&self) -> ProofTool;
    /// The checked semantic operation and concrete resolver-owned execution
    /// loan. Lean's model plan has no Rust invocation loan.
    fn invocation(&self) -> Option<(CheckedOperation<'_>, &Self::Invocation)>;
    /// The plan's encoding selections, in law order.
    fn encodings(&self) -> &[Encoding<'_, Self::Agreement>];
    /// Physical representations of original semantic sites.
    fn layout(&self) -> &[Representation];
    /// Original bounds used for unwind.
    fn unwind(&self) -> &[BoundId];
    /// Evidence dependencies of this concrete plan.
    fn lemmas(&self) -> &[Receipt];
}

/// Physical material admitted for one immutable semantic program.
///
/// ```compile_fail,E0616
/// use fsl_proof_ir::term::{Material, PhysicalPlan};
/// fn replace_plan<P: PhysicalPlan>(mut material: Material<'_, '_, P>, plan: P) {
///     material.plan = plan;
/// }
/// ```
#[derive(Debug)]
pub struct Material<'program, 'source, Plan: PhysicalPlan> {
    program: &'program Program<'source>,
    source: &'program Plan::Source,
    plan: Plan,
}

impl<'program, 'source, Plan: PhysicalPlan> Material<'program, 'source, Plan> {
    /// The exact original immutable program.
    pub const fn program(&self) -> &'program Program<'source> {
        self.program
    }
    /// The concrete planner's admitted physical material.
    pub const fn plan(&self) -> &Plan {
        &self.plan
    }
    /// The exact source of the prepared member, including its observation
    /// when the concrete adapter admitted one.
    pub const fn source(&self) -> &'program Plan::Source {
        self.source
    }
}

/// The one syntax-emitter interface shared by Kani, Verus and Lean.
///
/// ```compile_fail,E0061
/// use fsl_proof_ir::term::{Emit, Material, Program};
/// fn emit_with_other_program<E: Emit>(
///     emitter: &mut E,
///     program: &Program<'_>,
///     material: &Material<'_, '_, E::Plan>,
/// ) {
///     let _ = emitter.emit(program, material);
/// }
/// ```
///
/// ```compile_fail,E0308
/// use fsl_proof_ir::term::{Emit, Material, PhysicalPlan};
/// fn use_another_owners_plan<E: Emit, Other: PhysicalPlan>(
///     emitter: &mut E,
///     material: &Material<'_, '_, Other>,
/// ) {
///     let _ = emitter.emit(material);
/// }
/// ```
pub trait Emit {
    /// The syntax artifact of this emitter.
    type Out;
    /// The backend-owned concrete plan accepted by this emitter.
    type Plan: PhysicalPlan;

    /// Emit from the checked program and its matching physical material.
    /// A resource stop retains the original budget's typed cause.
    fn emit<'a>(
        &mut self,
        material: &Material<'_, 'a, Self::Plan>,
    ) -> Result<Self::Out, ProofRefusal<'a>>;
}

/// One original checked arena under construction. Only its sealed program
/// can reach an emitter.
///
/// ```compile_fail,E0624
/// use fsl_proof_ir::term::{BlockId, ProgramBuilder};
/// fn seal_outside_lowerer<J, S, A>(builder: ProgramBuilder<'_, J, S, A>, entry: BlockId) {
///     let _ = builder.seal(entry);
/// }
/// ```
pub struct ProgramBuilder<'a, Job, Snapshot, Abi> {
    arena: Arena,
    member: &'a Job,
    invocation: &'a Invocation<'a, Snapshot, Abi>,
    original: Occurrence<'a>,
    requirement: Option<&'a RequirementItemRow>,
    invariant_member: Option<InvariantProofMember<'a>>,
    operation: Option<CheckedOperation<'a>>,
    bounds: &'a Bounds,
    kind: RuleKind,
    shapes: Vec<Option<Shape<'a>>>,
    shape_domains: Vec<Option<&'a ValueType>>,
    sites: Vec<SiteEntry<'a>>,
    reads: Vec<SiteId>,
    expected_reads: &'a [ReadSite<'a>],
    laws: Vec<Law<'a>>,
    blocks: Vec<Option<Block<'a>>>,
    calls: Vec<Occurrence<'a>>,
    dependencies: Vec<Receipt>,
    products: Vec<Product<'a>>,
    constants: Vec<Constant<'a>>,
    slots: Vec<ShapeId>,
    fields: Vec<FieldInput<'a>>,
    goals: u32,
    abi_types: u32,
    effects: Vec<SiteId>,
    evaluation: Option<(&'a ExecutionBounds, &'a StorageBudget)>,
    original_observation: bool,
    computed_goal: Option<ReadSite<'a>>,
    pub(crate) shape_storage: Option<StorageLease>,
}

impl<'a, Job, Snapshot, Abi> ProgramBuilder<'a, Job, Snapshot, Abi> {
    /// Begin a draft for the checked reader's original item and admitted imports.
    pub fn new(member: &'a Job) -> Result<Self, Diagnostic<'a>>
    where
        Job: MemberSource<'a, Snapshot, Abi>,
    {
        Ok(Self {
            arena: Arena::allocate()?,
            member,
            invocation: member.invocation(),
            original: member.original(),
            requirement: None,
            invariant_member: None,
            operation: None,
            kind: member.kind(),
            bounds: member.bounds(),
            shapes: Vec::new(),
            shape_domains: Vec::new(),
            sites: Vec::new(),
            reads: Vec::new(),
            expected_reads: member.reads(),
            laws: Vec::new(),
            blocks: Vec::new(),
            calls: Vec::new(),
            dependencies: Vec::new(),
            products: Vec::new(),
            constants: Vec::new(),
            slots: Vec::new(),
            fields: Vec::new(),
            goals: 0,
            abi_types: 0,
            effects: Vec::new(),
            evaluation: member.execution_scope(),
            original_observation: member.has_observation(),
            computed_goal: None,
            shape_storage: None,
        })
    }

    /// Reserve the original shape position before visiting by-value children.
    pub fn reserve_shape(&mut self) -> Result<ShapeId, Diagnostic<'a>> {
        let index = self.next(self.shapes.len())?;
        self.shapes.push(None);
        self.shape_domains.push(None);
        Ok(ShapeId {
            arena: self.arena,
            index,
        })
    }

    pub(crate) fn define_projected_shape(
        &mut self,
        id: ShapeId,
        domain: ReadDomain<'a>,
        shape: Shape<'a>,
    ) -> Result<(), Diagnostic<'a>> {
        self.define_shape(id, shape)?;
        self.shape_domains[id.index as usize] = domain.exact();
        Ok(())
    }

    /// Complete a reserved semantic shape, preserving the original arena topology.
    pub fn define_shape(&mut self, id: ShapeId, shape: Shape<'a>) -> Result<(), Diagnostic<'a>> {
        self.require(id.arena, id.index, self.shapes.len())?;
        let mut edges = crate::visit::Edges::default();
        while let Some((_, child)) = edges.next(&shape) {
            if let Some(child) = child {
                self.require(child.arena, child.index, self.shapes.len())?;
            }
        }
        if let Shape::Sum { arms, declaration } = &shape {
            let family = matches!(declaration, crate::shape::SumDeclaration::RecordFamily(_));
            if family && arms.len() < 2 {
                return Err(self.diagnostic(DiagnosticCode::InvalidProgram));
            }
            for (position, arm) in arms.iter().enumerate() {
                if arm.tag().position() as usize != position || family != arm.record().is_some() {
                    return Err(self.diagnostic(DiagnosticCode::InvalidProgram));
                }
            }
        }
        let slot = &mut self.shapes[id.index as usize];
        if slot.is_some() {
            return Err(self.diagnostic(DiagnosticCode::DuplicateMember));
        }
        *slot = Some(shape);
        Ok(())
    }

    /// Associate a field with one original child shape.
    pub fn field(
        &mut self,
        original: FieldInput<'a>,
        shape: ShapeId,
        presence: crate::shape::Presence,
    ) -> Result<Field, Diagnostic<'a>> {
        self.require(shape.arena, shape.index, self.shapes.len())?;
        match original {
            FieldInput::Named { declaration, .. }
            | FieldInput::Position { declaration, .. }
            | FieldInput::ObjectAttribute { declaration, .. } => {
                self.require_origin(declaration)?;
            }
            FieldInput::BuiltinPayload(_) => {}
        }
        let index = self.next(self.fields.len())?;
        self.fields.push(original);
        Ok(Field {
            name: FieldId {
                arena: self.arena,
                index,
            },
            shape,
            presence,
        })
    }

    /// Construct one arm of an original ordered sum.
    pub fn arm(
        &self,
        position: u32,
        payload: Box<[Field]>,
    ) -> Result<crate::shape::Arm, Diagnostic<'a>> {
        for field in &payload {
            self.require(field.name.arena, field.name.index, self.fields.len())?;
        }
        Ok(crate::shape::Arm {
            tag: crate::shape::Tag(position),
            payload,
            member: None,
            record: None,
            clock_places: Box::new([]),
        })
    }

    /// Allocate a typed slot inside this program only.
    pub fn slot(&mut self, shape: ShapeId) -> Result<Slot, Diagnostic<'a>> {
        self.allocate_slot(shape, None)
    }

    /// Allocate a source-backed slot at its exact checked site.
    #[implements("FSpec-FR-840-AC-6")]
    pub fn slot_at(&mut self, shape: ShapeId, site: SiteId) -> Result<Slot, Diagnostic<'a>> {
        self.require(site.arena, site.index, self.sites.len())?;
        if self.sites[site.index as usize].value().map(Site::shape) != Some(shape) {
            return Err(self.diagnostic(DiagnosticCode::InvalidProgram));
        }
        self.allocate_slot(shape, Some(site))
    }

    fn allocate_slot(
        &mut self,
        shape: ShapeId,
        site: Option<SiteId>,
    ) -> Result<Slot, Diagnostic<'a>> {
        self.require(shape.arena, shape.index, self.shapes.len())?;
        let index = self.next(self.slots.len())?;
        self.slots.push(shape);
        Ok(Slot {
            arena: self.arena,
            index,
            site,
        })
    }

    /// Preserve one original typed site and its phase and lane.
    pub fn site(&mut self, read: ReadSite<'a>, shape: ShapeId) -> Result<SiteId, Diagnostic<'a>> {
        self.require_origin(read.occurrence())?;
        self.require(shape.arena, shape.index, self.shapes.len())?;
        let arena = self.arena;
        let index = self.next(self.sites.len())?;
        let abi = self.abi_type()?;
        self.sites.push(SiteEntry::Value(Site { read, shape, abi }));
        Ok(SiteId { arena, index })
    }

    /// Record an original read in the checked member's census.
    pub fn record_read(&mut self, site: SiteId) -> Result<(), Diagnostic<'a>> {
        self.require(site.arena, site.index, self.sites.len())?;
        if !self.sites[site.index as usize]
            .value()
            .is_some_and(|site| site.read().call_result().is_none())
        {
            return Err(self.diagnostic(DiagnosticCode::InvalidProgram));
        }
        if self.reads.contains(&site) {
            return Err(self.diagnostic(DiagnosticCode::DuplicateMember));
        }
        self.reads.push(site);
        Ok(())
    }

    /// Record an effect comparison in the checked operation's order.
    pub fn effect(&mut self, site: SiteId) -> Result<(), Diagnostic<'a>> {
        self.require(site.arena, site.index, self.sites.len())?;
        if self.sites[site.index as usize].value().is_none() {
            return Err(self.diagnostic(DiagnosticCode::InvalidProgram));
        }
        if self.effects.contains(&site) {
            return Err(self.diagnostic(DiagnosticCode::DuplicateMember));
        }
        self.effects.push(site);
        Ok(())
    }

    /// Retain the exact originally selected value.
    pub fn constant(&mut self, value: &'a Value) -> Result<ValueId, Diagnostic<'a>> {
        self.retain_constant(Constant::Borrowed(value))
    }

    fn retain_constant(&mut self, value: Constant<'a>) -> Result<ValueId, Diagnostic<'a>> {
        let index = self.next(self.constants.len())?;
        self.constants.push(value);
        Ok(ValueId {
            arena: self.arena,
            index,
        })
    }

    /// Retain the original rule's ordered application law.
    pub fn law(&mut self, law: Law<'a>) -> Result<LawId, Diagnostic<'a>> {
        match &law {
            Law::Builtin(_, _) | Law::Catalog(_) => {}
            Law::Declaration(original, arguments) => {
                self.require_origin(*original)?;
                for shape in *arguments {
                    self.require(shape.arena, shape.index, self.shapes.len())?;
                }
            }
            Law::Equality(shape) => self.require(shape.arena, shape.index, self.shapes.len())?,
            Law::EqualityPair(from, to) | Law::Transport(from, to) => {
                self.require(from.arena, from.index, self.shapes.len())?;
                self.require(to.arena, to.index, self.shapes.len())?;
            }
        }
        let index = self.next(self.laws.len())?;
        self.laws.push(law);
        Ok(LawId {
            arena: self.arena,
            index,
        })
    }

    /// Retain one original call in the required invocation order.
    pub fn call(&mut self, occurrence: Occurrence<'a>) -> Result<CallId, Diagnostic<'a>> {
        self.require_origin(occurrence)?;
        let index = self.next(self.calls.len())?;
        self.calls.push(occurrence);
        Ok(CallId {
            arena: self.arena,
            index,
        })
    }

    /// Select a declared cardinality bound from the original bounds.
    pub fn bound(&self, index: u32) -> Option<BoundId> {
        self.shapes
            .iter()
            .flatten()
            .filter_map(declared_size)
            .nth(index as usize)?;
        Some(BoundId {
            arena: self.arena,
            index,
        })
    }

    fn shape_bound(&self, shape: ShapeId) -> Option<BoundId> {
        if shape.arena != self.arena {
            return None;
        }
        let source = self.shapes.get(shape.index as usize)?.as_ref()?;
        declared_size(source)?;
        let index = self.shapes[..shape.index as usize]
            .iter()
            .flatten()
            .filter_map(declared_size)
            .count();
        Some(BoundId {
            arena: self.arena,
            index: u32::try_from(index).ok()?,
        })
    }

    /// Allocate the identity of one mandatory goal.
    pub fn goal(&mut self) -> Result<GoalId, Diagnostic<'a>> {
        let index = self.goals;
        self.goals = self
            .goals
            .checked_add(1)
            .ok_or_else(|| self.diagnostic(DiagnosticCode::Capacity))?;
        Ok(GoalId {
            arena: self.arena,
            index,
        })
    }

    /// Allocate a physical ABI type identity for this program's binding owner.
    pub fn abi_type(&mut self) -> Result<TypeId, Diagnostic<'a>> {
        let index = self.abi_types;
        self.abi_types = self
            .abi_types
            .checked_add(1)
            .ok_or_else(|| self.diagnostic(DiagnosticCode::Capacity))?;
        Ok(TypeId {
            arena: self.arena,
            index,
        })
    }

    /// Bind one lane to its five ordered slots and original invocation census.
    pub fn lane(
        &self,
        slots: [Slot; 5],
        operations: Box<[CallId]>,
    ) -> Result<Lane, Diagnostic<'a>> {
        let mut distinct = HashSet::new();
        for slot in slots {
            self.check_slot(slot)?;
            if !distinct.insert(slot) {
                return Err(self.diagnostic(DiagnosticCode::DuplicateMember));
            }
        }
        for call in &operations {
            self.require(call.arena, call.index, self.calls.len())?;
        }
        let [state, image, history, environment, cursor] = slots;
        Ok(Lane {
            state,
            image,
            history,
            environment,
            cursor,
            operations,
        })
    }

    /// Admit just the typed product driven by the original check.
    pub fn product(
        &mut self,
        subject: ProductSubject<'a>,
        input: ProductDraft,
    ) -> Result<ProductId, Diagnostic<'a>> {
        if !self.original.same(subject.original()) || self.kind != subject.rule() {
            return Err(self.diagnostic(DiagnosticCode::ForeignOwner));
        }
        for block in [input.initial, input.monitor, input.closure]
            .iter()
            .chain(input.choices.iter())
            .chain(input.goals.iter())
        {
            self.require(block.arena, block.index, self.blocks.len())?;
        }
        for slot in &input.captures {
            self.check_slot(*slot)?;
        }
        let mut lane_slots = HashSet::new();
        for lane in &input.lanes {
            for slot in [
                lane.state,
                lane.image,
                lane.history,
                lane.environment,
                lane.cursor,
            ] {
                self.check_slot(slot)?;
                if !lane_slots.insert(slot) {
                    return Err(self.diagnostic(DiagnosticCode::DuplicateMember));
                }
            }
        }
        self.require(
            input.bound.arena,
            input.bound.index,
            self.bounds.sizes.len(),
        )?;
        let index = self.next(self.products.len())?;
        self.products.push(Product {
            subject,
            lanes: input.lanes,
            initial: input.initial,
            choices: input.choices,
            captures: input.captures,
            monitor: input.monitor,
            closure: input.closure,
            goals: input.goals,
            bound: input.bound,
        });
        Ok(ProductId {
            arena: self.arena,
            index,
        })
    }

    /// Reserve a region so explicit forward edges can keep their original order.
    pub fn reserve_block(&mut self) -> Result<BlockId, Diagnostic<'a>> {
        let index = self.next(self.blocks.len())?;
        self.blocks.push(None);
        Ok(BlockId {
            arena: self.arena,
            index,
        })
    }

    /// Admit an instruction's scoped inputs, typed outputs and child arguments.
    pub fn instruction(
        &self,
        input: InstructionInput<'a>,
    ) -> Result<Instruction<'a>, Diagnostic<'a>> {
        self.instruction_with_constructor(input, None)
    }

    fn instruction_with_constructor(
        &self,
        input: InstructionInput<'a>,
        constructor_tag: Option<crate::shape::Tag>,
    ) -> Result<Instruction<'a>, Diagnostic<'a>> {
        self.require_origin(input.origin)?;
        self.require(input.site.arena, input.site.index, self.sites.len())?;
        for slot in &input.inputs {
            self.check_slot(*slot)?;
        }
        for &(slot, shape) in &input.outputs {
            self.check_typed_slot(slot, shape)?;
        }
        if matches!(
            &input.operation,
            Op::Construct(_) | Op::Select(_) | Op::Call(_) | Op::Observe(_)
        ) {
            let missing_output_site = input.outputs.iter().any(|(slot, _)| slot.site().is_none());
            // Checked union payloads may be owned by region parameters. The
            // lowerer validates their exact types and the block checks dominance.
            let requires_input_sites = constructor_tag.is_none();
            if missing_output_site
                || (requires_input_sites && input.inputs.iter().any(|slot| slot.site().is_none()))
            {
                return Err(self.diagnostic(DiagnosticCode::MissingMember));
            }
        }
        for (block, arguments) in &input.children {
            self.require(block.arena, block.index, self.blocks.len())?;
            for argument in arguments {
                self.check_slot(*argument)?;
            }
        }
        self.check_operation(&input)?;
        Ok(Instruction {
            operation: input.operation,
            inputs: input.inputs,
            outputs: input.outputs,
            children: input.children,
            site: input.site,
            origin: input.origin,
            checked_operands: None,
            checked_application: None,
            synthesized_control: None,
            constructor_tag,
        })
    }

    fn check_slot(&self, slot: Slot) -> Result<(), Diagnostic<'a>> {
        self.require(slot.arena, slot.index, self.slots.len())
    }

    fn check_typed_slot(&self, slot: Slot, shape: ShapeId) -> Result<(), Diagnostic<'a>> {
        self.check_slot(slot)?;
        if self.slots[slot.index as usize] != shape {
            return Err(self.diagnostic(DiagnosticCode::InvalidProgram));
        }
        Ok(())
    }

    fn check_operation(&self, input: &InstructionInput<'a>) -> Result<(), Diagnostic<'a>> {
        let children = input.children.len();
        let operand = if let [slot] = input.inputs.as_ref() {
            self.shapes[self.slots[slot.index as usize].index as usize].as_ref()
        } else {
            None
        };
        let boolean = matches!(operand, Some(Shape::Bool));
        let effect_only = input.outputs.is_empty() && children == 0;
        let entry = &self.sites[input.site.index as usize];
        let site = entry.value();
        if matches!(input.operation, Op::Call(_)) != entry.call().is_some() {
            return Err(self.diagnostic(DiagnosticCode::InvalidProgram));
        }
        match &input.operation {
            Op::Const(id) => self.require(id.arena, id.index, self.constants.len()),
            Op::Construct(id) => self.require(id.arena, id.index, self.shapes.len()),
            Op::Select(id) => self.require(id.arena, id.index, self.fields.len()),
            Op::Apply(id) => self.require(id.arena, id.index, self.laws.len()),
            Op::Call(id) => self.check_call(*id, entry, input),
            Op::Iterate(bound, law) => {
                self.require(law.arena, law.index, self.laws.len())?;
                let Law::Catalog(law) = &self.laws[law.index as usize] else {
                    return Err(self.diagnostic(DiagnosticCode::InvalidProgram));
                };
                let [source, seed @ ..] = input.inputs.as_ref() else {
                    return Err(self.diagnostic(DiagnosticCode::InvalidProgram));
                };
                let expected_seeds =
                    usize::from(law.operation() == crate::law::OperationId::CollectionFold);
                let source_shape = self.slots[source.index as usize];
                if children == 1
                    && input.outputs.len() == 1
                    && seed.len() == expected_seeds
                    && matches!(
                        self.shapes[source_shape.index as usize].as_ref(),
                        Some(Shape::Seq { .. })
                    )
                    && self.shape_bound(source_shape) == Some(*bound)
                    && (law.collection_visit().is_some() || law.accumulation())
                {
                    Ok(())
                } else {
                    Err(self.diagnostic(DiagnosticCode::InvalidProgram))
                }
            }
            Op::Assert(id)
                if effect_only && (boolean || self.kind.completion_goal() && operand.is_some()) =>
            {
                self.require(id.arena, id.index, self.goals as usize)
            }
            Op::RunProduct(id) => self.require(id.arena, id.index, self.products.len()),
            Op::Branch if boolean && children == 2 => Ok(()),
            Op::Switch(tags) if tags.len() == children => {
                let alternatives = match operand {
                    Some(Shape::Sum { arms, .. }) => arms.len(),
                    Some(Shape::Tag(declaration)) => declaration.variants().count(),
                    _ => return Err(self.diagnostic(DiagnosticCode::InvalidProgram)),
                };
                let positions: HashSet<_> = tags.iter().map(|tag| tag.position()).collect();
                if positions.len() != alternatives
                    || tags.len() != alternatives
                    || positions
                        .iter()
                        .any(|position| *position as usize >= alternatives)
                {
                    return Err(self.diagnostic(DiagnosticCode::InvalidProgram));
                }
                Ok(())
            }
            Op::Observe(phase)
                if children == 0 && site.is_some_and(|site| *phase == site.read().phase()) =>
            {
                Ok(())
            }
            Op::Read
                if input.inputs.is_empty()
                    && children == 0
                    && matches!(input.outputs.as_ref(), [(_, shape)] if site.is_some_and(|site| {
                        *shape == site.shape && site.read().call_result().is_none()
                    })) =>
            {
                Ok(())
            }
            Op::Require if boolean && effect_only => Ok(()),
            Op::Cover(CoverRole::PremiseTruth)
                if boolean && effect_only && self.kind == RuleKind::Precondition =>
            {
                Ok(())
            }
            Op::Cover(CoverRole::AssertionReached(goal)) if operand.is_some() && effect_only => {
                self.require(goal.arena, goal.index, self.goals as usize)
            }
            Op::Return | Op::Undefined(_) | Op::Refused(_) if effect_only => Ok(()),
            Op::Assert(_)
            | Op::Read
            | Op::Require
            | Op::Cover(_)
            | Op::Return
            | Op::Undefined(_)
            | Op::Refused(_)
            | Op::Branch
            | Op::Switch(_)
            | Op::Observe(_) => Err(self.diagnostic(DiagnosticCode::InvalidProgram)),
        }
    }

    pub(crate) fn require_origin(&self, occurrence: Occurrence<'a>) -> Result<(), Diagnostic<'a>> {
        let root = self.original.package();
        if std::ptr::eq(root, occurrence.package()) {
            return Ok(());
        }
        let mut reached = HashSet::new();
        let mut pending: Vec<_> = root.direct_dependencies().collect();
        while let Some(package) = pending.pop() {
            if std::ptr::eq(package, occurrence.package()) {
                return Ok(());
            }
            if reached.insert(std::ptr::from_ref(package)) {
                pending.extend(package.direct_dependencies());
            }
        }
        let mut diagnostic = self.diagnostic(DiagnosticCode::ForeignOwner);
        diagnostic.inner = Some(occurrence);
        Err(diagnostic)
    }

    fn require(&self, arena: Arena, index: u32, length: usize) -> Result<(), Diagnostic<'a>> {
        if owns(self.arena, arena, index, length) {
            Ok(())
        } else {
            Err(self.diagnostic(DiagnosticCode::ForeignOwner))
        }
    }

    fn next(&self, length: usize) -> Result<u32, Diagnostic<'a>> {
        u32::try_from(length).map_err(|_| self.diagnostic(DiagnosticCode::Capacity))
    }

    fn diagnostic(&self, code: DiagnosticCode) -> Diagnostic<'a> {
        Diagnostic {
            code,
            original: Some(self.original),
            inner: None,
        }
    }
}
