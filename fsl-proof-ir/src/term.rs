// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original occurrences, private arena identifiers and the shared program.

use std::collections::HashSet;
use std::sync::atomic::{AtomicU64, Ordering};

use filament_contract_model::{
    CheckedAbstractionFrame, CheckedNodeId, CheckedOccurrence, CheckedPackageV2,
};
use filament_exact::{StopRecord, Value};

use crate::inventory::ProofTool;
use crate::law::Law;
use crate::product::{Lane, Product, ProductDraft};
use crate::rule::RuleKind;
use crate::shape::{Field, Shape, Size};

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) struct Arena(u64);

impl Arena {
    fn allocate() -> Result<Self, Diagnostic<'static>> {
        static NEXT: AtomicU64 = AtomicU64::new(1);
        NEXT.fetch_update(Ordering::Relaxed, Ordering::Relaxed, |value| {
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
    /// A checked access path.
    PathId,
    /// One semantic domain.
    DomainId,
    /// One physical representation of a known semantic shape.
    ReprId,
    /// A physical ABI type selected by the layout owner.
    TypeId,
    /// A resolved Rust definition or module in its source snapshot.
    DefId,
    /// An immutable program in its own arena.
    ProgramId,
    /// An SSA slot owned by a single proof program.
    Slot,
}

/// The original occurrence with its package closure, node, role and ordinal.
#[derive(Clone, Copy, Debug)]
pub struct Occurrence<'a> {
    package: &'a CheckedPackageV2,
    node: &'a CheckedNodeId,
    site: &'a CheckedOccurrence,
}

impl<'a> Occurrence<'a> {
    /// Borrow an occurrence only when the admitted package owns its node and role.
    pub fn from_checked(
        package: &'a CheckedPackageV2,
        node: &CheckedNodeId,
        site: &CheckedOccurrence,
    ) -> Option<Self> {
        let original = package
            .resolved_graph()
            .nodes
            .iter()
            .find(|original| &original.node_id == node)?;
        let site = original
            .occurrences
            .iter()
            .find(|original| *original == site)?;
        Some(Self {
            package,
            node: &original.node_id,
            site,
        })
    }

    /// The original admitted package.
    pub const fn package(self) -> &'a CheckedPackageV2 {
        self.package
    }
    /// The original checked node.
    pub const fn node(self) -> &'a CheckedNodeId {
        self.node
    }
    /// The occurrence role and its checked ordinal.
    pub const fn site(self) -> &'a CheckedOccurrence {
        self.site
    }
}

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

impl Bounds {
    /// Retain the admitted widths, size bounds and requested depth and steps.
    pub fn admit(
        widths: Box<[u32]>,
        sizes: Box<[Size]>,
        depth: u32,
        steps: Option<u64>,
    ) -> Option<Self> {
        (!widths.contains(&0)).then_some(Self {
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
pub struct Selected<'a, Members, Bindings, Scope> {
    occurrence: Occurrence<'a>,
    members: Members,
    inputs: &'a [SiteId],
    bindings: Bindings,
    scope: Scope,
    request_index: u32,
}

impl<'a, Members, Bindings, Scope> Selected<'a, Members, Bindings, Scope> {
    /// The original checked item.
    pub const fn occurrence(&self) -> Occurrence<'a> {
        self.occurrence
    }
    /// The original ordered member projection.
    pub const fn members(&self) -> &Members {
        &self.members
    }
    /// The required input sites in declaration order.
    pub const fn inputs(&self) -> &[SiteId] {
        self.inputs
    }
    /// The original bindings.
    pub const fn bindings(&self) -> &Bindings {
        &self.bindings
    }
    /// The checked extent and proof scope.
    pub const fn scope(&self) -> &Scope {
        &self.scope
    }
    /// The request-local position.
    pub const fn request_index(&self) -> u32 {
        self.request_index
    }
}

/// One original typed access, with its complete resolution context.
#[derive(Debug)]
pub struct Site<'a> {
    pub(crate) occurrence: Occurrence<'a>,
    pub(crate) phase: Phase,
    pub(crate) lane: u32,
    pub(crate) path: PathId,
    pub(crate) shape: ShapeId,
    pub(crate) representation: ReprId,
    pub(crate) domain: DomainId,
}

impl<'a> Site<'a> {
    /// The selected occurrence for this access.
    pub const fn occurrence(&self) -> Occurrence<'a> {
        self.occurrence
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
    pub const fn path(&self) -> PathId {
        self.path
    }
    /// The semantic shape.
    pub const fn shape(&self) -> ShapeId {
        self.shape
    }
    /// The projected physical representation.
    pub const fn representation(&self) -> ReprId {
        self.representation
    }
    /// The checked domain at the site.
    pub const fn domain(&self) -> DomainId {
        self.domain
    }
}

/// The resolved Rust call's original definition, ABI and frame.
#[derive(Debug)]
pub struct Resolved<'a, Abi> {
    pub(crate) item: DefId,
    pub(crate) module: DefId,
    pub(crate) args: Instantiation<'a>,
    pub(crate) abi: &'a Abi,
    pub(crate) frame: &'a CheckedAbstractionFrame,
    pub(crate) adapter: Digest,
    pub(crate) closure: Digest,
}

impl<'a, Abi> Resolved<'a, Abi> {
    /// The original function or method definition.
    pub const fn item(&self) -> DefId {
        self.item
    }
    /// The original source module.
    pub const fn module(&self) -> DefId {
        self.module
    }
    /// The original concrete type arguments.
    pub const fn args(&self) -> Instantiation<'a> {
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
#[derive(Debug)]
pub struct PreparedMember<'a, Job, Snapshot, Abi> {
    pub(crate) job: &'a Job,
    pub(crate) invocation: Invocation<'a, Snapshot, Abi>,
    pub(crate) reads: Box<[Site<'a>]>,
    pub(crate) program: ProgramId,
    pub(crate) effects: EffectSet,
}

impl<'a, Job, Snapshot, Abi> PreparedMember<'a, Job, Snapshot, Abi> {
    /// The reader-owned checked job.
    pub const fn job(&self) -> &'a Job {
        self.job
    }
    /// The one owed invocation or input-only reading.
    pub const fn invocation(&self) -> &Invocation<'a, Snapshot, Abi> {
        &self.invocation
    }
    /// The original checked reads in evaluation order.
    pub fn reads(&self) -> &[Site<'a>] {
        &self.reads
    }
    /// The sealed semantic program used by this member.
    pub const fn program(&self) -> ProgramId {
        self.program
    }
    /// The original effect comparisons.
    pub const fn effects(&self) -> &EffectSet {
        &self.effects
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

/// An evidence dependency after its owner authenticated the original digests.
pub struct ReceiptInput {
    /// The subject identity.
    pub subject: Digest,
    /// The checked policy identity.
    pub policy: Digest,
    /// The authenticated artifact identity.
    pub artifact: Digest,
    /// The ordered dependency identities.
    pub dependencies: Box<[Digest]>,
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
    /// Traverse the admitted extent with explicit body and exit.
    Iterate(BoundId),
    /// Invoke the original selected call.
    Call(CallId),
    /// Project one observation at its original phase.
    Observe(Phase),
    /// Prove the premise defined before restricting the domain.
    Require,
    /// Check feasibility in the original domain.
    Cover,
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

/// A child block with its arguments in the declared entry order.
pub type Child = (BlockId, Box<[Slot]>);

/// A checked instruction and its original source custody.
#[derive(Debug)]
pub struct Instruction<'a> {
    operation: Op,
    inputs: Box<[Slot]>,
    outputs: Box<[TypedSlot]>,
    children: Box<[Child]>,
    site: SiteId,
    origin: Occurrence<'a>,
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

/// The checked site information given by the original declaration and observation owner.
pub struct SiteInput<'a> {
    /// Original occurrence.
    pub occurrence: Occurrence<'a>,
    /// Evaluation phase.
    pub phase: Phase,
    /// The declared execution lane.
    pub lane: u32,
    /// The original checked access path.
    pub path: PathId,
    /// The admitted semantic shape.
    pub shape: ShapeId,
    /// The selected physical representation.
    pub representation: ReprId,
    /// The checked domain.
    pub domain: DomainId,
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
    shapes: Box<[Shape<'a>]>,
    sites: Box<[Site<'a>]>,
    laws: Box<[Law<'a>]>,
    blocks: Box<[Block<'a>]>,
    entry: BlockId,
    kind: RuleKind,
    calls: Box<[Occurrence<'a>]>,
    dependencies: Box<[Receipt]>,
    products: Box<[Product]>,
    constants: Box<[&'a Value]>,
    bounds: Bounds,
    slots: Box<[ShapeId]>,
    abi_types: u32,
}

impl<'a> Program<'a> {
    /// This program's internal identity.
    pub const fn id(&self) -> ProgramId {
        self.id
    }
    /// The source rule that owns these obligations.
    pub const fn kind(&self) -> RuleKind {
        self.kind
    }
    /// The single typed entry block.
    pub const fn entry(&self) -> BlockId {
        self.entry
    }
    /// The original semantic bounds.
    pub const fn bounds(&self) -> &Bounds {
        &self.bounds
    }
    /// Every interned shape in arena order.
    pub fn shapes(&self) -> &[Shape<'a>] {
        &self.shapes
    }
    /// Every typed site in arena order.
    pub fn sites(&self) -> &[Site<'a>] {
        &self.sites
    }
    /// Every used law in arena order.
    pub fn laws(&self) -> &[Law<'a>] {
        &self.laws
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
    /// The analyzed products in arena order.
    pub fn products(&self) -> &[Product] {
        &self.products
    }
    /// Every exact constant in arena order.
    pub fn constants(&self) -> &[&'a Value] {
        &self.constants
    }
    /// Borrow one shape only within this original program.
    pub fn shape(&self, id: ShapeId) -> Option<&Shape<'a>> {
        owns(self.id.arena, id.arena, id.index, self.shapes.len())
            .then(|| &self.shapes[id.index as usize])
    }

    /// Borrow a site only within this original program.
    pub fn site(&self, id: SiteId) -> Option<&Site<'a>> {
        owns(self.id.arena, id.arena, id.index, self.sites.len())
            .then(|| &self.sites[id.index as usize])
    }

    /// Plan one concrete representation against an existing semantic shape.
    pub fn representation(
        &self,
        shape: ShapeId,
        abi: TypeId,
        slots: Box<[Slot]>,
        validity: BlockId,
    ) -> Result<Representation, Diagnostic<'a>> {
        if self.shape(shape).is_none()
            || !owns(self.id.arena, abi.arena, abi.index, self.abi_types as usize)
            || !owns(
                self.id.arena,
                validity.arena,
                validity.index,
                self.blocks.len(),
            )
            || slots
                .iter()
                .any(|slot| !owns(self.id.arena, slot.arena, slot.index, self.slots.len()))
        {
            return Err(Diagnostic::new(DiagnosticCode::ForeignOwner));
        }
        Ok(Representation {
            shape,
            abi,
            slots,
            validity,
        })
    }

    /// Admit a backend plan only for this program's exact arena and law census.
    pub fn material<'agreement, Agreement>(
        &self,
        plan: MaterialInput<'agreement, Agreement>,
    ) -> Result<Material<'agreement, Agreement>, Diagnostic<'a>> {
        if plan.encodings.len() != self.laws.len() {
            return Err(Diagnostic::new(DiagnosticCode::MissingMember));
        }
        if plan
            .layout
            .iter()
            .any(|layout| self.shape(layout.shape).is_none())
            || plan.unwind.iter().any(|bound| {
                !owns(
                    self.id.arena,
                    bound.arena,
                    bound.index,
                    self.bounds.sizes.len(),
                )
            })
        {
            return Err(Diagnostic::new(DiagnosticCode::ForeignOwner));
        }
        Ok(Material {
            backend: plan.backend,
            program: self.id,
            encodings: plan.encodings,
            layout: plan.layout,
            unwind: plan.unwind,
            lemmas: plan.lemmas,
            seal: plan.seal,
        })
    }
}

fn owns(expected: Arena, actual: Arena, index: u32, length: usize) -> bool {
    actual == expected && (index as usize) < length
}

/// A plan for one physical representation, kept distinct from the semantic shape.
#[derive(Debug)]
pub struct Representation {
    pub(crate) shape: ShapeId,
    pub(crate) abi: TypeId,
    pub(crate) slots: Box<[Slot]>,
    pub(crate) validity: BlockId,
}

impl Representation {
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
    pub const fn validity(&self) -> BlockId {
        self.validity
    }
}

/// A physical encoding with optional backend-owned agreement evidence.
#[derive(Debug)]
pub enum Encoding<'a, Agreement> {
    /// The executable exact law.
    Exact,
    /// A specialized representation covered by a current agreement row.
    Qualified(&'a Agreement),
}

/// Physical material admitted for one immutable semantic program.
///
/// ```compile_fail,E0616
/// use fsl_proof_ir::term::Material;
/// fn replace_seal<A>(mut material: Material<'_, A>) {
///     material.seal = [0; 32];
/// }
/// ```
#[derive(Debug)]
pub struct Material<'a, Agreement> {
    pub(crate) backend: ProofTool,
    pub(crate) program: ProgramId,
    pub(crate) encodings: Box<[Encoding<'a, Agreement>]>,
    pub(crate) layout: Box<[Representation]>,
    pub(crate) unwind: Box<[BoundId]>,
    pub(crate) lemmas: Box<[Receipt]>,
    pub(crate) seal: Digest,
}

/// A backend owner's draft plan, checked against the original program on admission.
pub struct MaterialInput<'a, Agreement> {
    /// The selected target.
    pub backend: ProofTool,
    /// One encoding per original law.
    pub encodings: Box<[Encoding<'a, Agreement>]>,
    /// The physical layouts for the selected reads.
    pub layout: Box<[Representation]>,
    /// The original proof bounds used for unwind.
    pub unwind: Box<[BoundId]>,
    /// The original lemma and qualification receipts.
    pub lemmas: Box<[Receipt]>,
    /// The plan owner's authenticated seal.
    pub seal: Digest,
}

impl<'a, Agreement> Material<'a, Agreement> {
    /// The chosen emitter.
    pub const fn backend(&self) -> ProofTool {
        self.backend
    }
    /// The original immutable program identifier.
    pub const fn program(&self) -> ProgramId {
        self.program
    }
    /// The selected representation of each law.
    pub fn encodings(&self) -> &[Encoding<'a, Agreement>] {
        &self.encodings
    }
    /// The selected physical layout.
    pub fn layout(&self) -> &[Representation] {
        &self.layout
    }
    /// Required finite unwind amounts in source order.
    pub fn unwind(&self) -> &[BoundId] {
        &self.unwind
    }
    /// The qualified lemmas and original receipts.
    pub fn lemmas(&self) -> &[Receipt] {
        &self.lemmas
    }
    /// The seal over the exact plan and proof identity.
    pub const fn seal(&self) -> Digest {
        self.seal
    }
}

/// The one syntax-emitter interface shared by Kani, Verus and Lean.
pub trait Emit<Agreement> {
    /// The syntax artifact of this emitter.
    type Out;

    /// Emit from the checked program and its matching physical material.
    fn emit<'a>(
        &mut self,
        checked: &Program<'a>,
        plan: &Material<'_, Agreement>,
    ) -> Result<Self::Out, Diagnostic<'a>>;
}

/// One original checked arena under construction. Only its sealed program
/// can reach an emitter.
pub struct ProgramBuilder<'a> {
    arena: Arena,
    original: Occurrence<'a>,
    packages: &'a [&'a CheckedPackageV2],
    bounds: Bounds,
    kind: RuleKind,
    shapes: Vec<Option<Shape<'a>>>,
    sites: Vec<Site<'a>>,
    laws: Vec<Law<'a>>,
    blocks: Vec<Option<Block<'a>>>,
    calls: Vec<Occurrence<'a>>,
    dependencies: Vec<Receipt>,
    products: Vec<Product>,
    constants: Vec<&'a Value>,
    slots: Vec<ShapeId>,
    fields: u32,
    goals: u32,
    abi_types: u32,
}

impl<'a> ProgramBuilder<'a> {
    /// Begin one program for the checked reader's original item and admitted imports.
    pub fn new(
        original: Occurrence<'a>,
        packages: &'a [&'a CheckedPackageV2],
        kind: RuleKind,
        bounds: Bounds,
    ) -> Result<Self, Diagnostic<'a>> {
        Ok(Self {
            arena: Arena::allocate()?,
            original,
            packages,
            kind,
            bounds,
            shapes: Vec::new(),
            sites: Vec::new(),
            laws: Vec::new(),
            blocks: Vec::new(),
            calls: Vec::new(),
            dependencies: Vec::new(),
            products: Vec::new(),
            constants: Vec::new(),
            slots: Vec::new(),
            fields: 0,
            goals: 0,
            abi_types: 0,
        })
    }

    /// Reserve the original shape position before visiting by-value children.
    pub fn reserve_shape(&mut self) -> Result<ShapeId, Diagnostic<'a>> {
        let index = self.next(self.shapes.len())?;
        self.shapes.push(None);
        Ok(ShapeId {
            arena: self.arena,
            index,
        })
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
        if let Shape::Sum { arms, .. } = &shape {
            for (position, arm) in arms.iter().enumerate() {
                if arm.tag().position() as usize != position {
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
        shape: ShapeId,
        presence: crate::shape::Presence,
    ) -> Result<Field, Diagnostic<'a>> {
        self.require(shape.arena, shape.index, self.shapes.len())?;
        let index = self.fields;
        self.fields = self
            .fields
            .checked_add(1)
            .ok_or_else(|| self.diagnostic(DiagnosticCode::Capacity))?;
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
            self.require(field.name.arena, field.name.index, self.fields as usize)?;
        }
        Ok(crate::shape::Arm {
            tag: crate::shape::Tag(position),
            payload,
        })
    }

    /// Allocate a typed slot inside this program only.
    pub fn slot(&mut self, shape: ShapeId) -> Result<Slot, Diagnostic<'a>> {
        self.require(shape.arena, shape.index, self.shapes.len())?;
        let index = self.next(self.slots.len())?;
        self.slots.push(shape);
        Ok(Slot {
            arena: self.arena,
            index,
        })
    }

    /// Preserve one original read site and its phase and lane.
    pub fn site(
        &mut self,
        occurrence: Occurrence<'a>,
        phase: Phase,
        lane: u32,
        shape: ShapeId,
    ) -> Result<SiteId, Diagnostic<'a>> {
        self.require_origin(occurrence)?;
        self.require(shape.arena, shape.index, self.shapes.len())?;
        let arena = self.arena;
        let index = self.next(self.sites.len())?;
        self.sites.push(Site {
            occurrence,
            phase,
            lane,
            shape,
            path: PathId { arena, index },
            representation: ReprId { arena, index },
            domain: DomainId { arena, index },
        });
        Ok(SiteId { arena, index })
    }

    /// Retain the exact originally selected value.
    pub fn constant(&mut self, value: &'a Value) -> Result<ValueId, Diagnostic<'a>> {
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
            Law::Transport(from, to) => {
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
        self.bounds.sizes.get(index as usize)?;
        Some(BoundId {
            arena: self.arena,
            index,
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

    /// Retain an evidence dependency and its exact checked closure.
    pub fn dependency(&mut self, input: ReceiptInput) -> Result<(), Diagnostic<'a>> {
        if self
            .dependencies
            .iter()
            .any(|receipt| receipt.artifact() == input.artifact)
        {
            return Err(self.diagnostic(DiagnosticCode::DuplicateMember));
        }
        self.dependencies.push(Receipt {
            subject: input.subject,
            policy: input.policy,
            artifact: input.artifact,
            dependencies: input.dependencies,
        });
        Ok(())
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
    pub fn product(&mut self, input: ProductDraft) -> Result<ProductId, Diagnostic<'a>> {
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
        self.require_origin(input.origin)?;
        self.require(input.site.arena, input.site.index, self.sites.len())?;
        for slot in &input.inputs {
            self.check_slot(*slot)?;
        }
        for &(slot, shape) in &input.outputs {
            self.check_typed_slot(slot, shape)?;
        }
        for (block, arguments) in &input.children {
            self.require(block.arena, block.index, self.blocks.len())?;
            for argument in arguments {
                self.check_slot(*argument)?;
            }
        }
        self.check_operation(&input.operation, input.site, input.children.len())?;
        Ok(Instruction {
            operation: input.operation,
            inputs: input.inputs,
            outputs: input.outputs,
            children: input.children,
            site: input.site,
            origin: input.origin,
        })
    }

    /// Define a reserved block, checking dominance and single assignment in region order.
    pub fn define_block(
        &mut self,
        block: BlockId,
        params: Box<[TypedSlot]>,
        body: Box<[Instruction<'a>]>,
        exit: Instruction<'a>,
    ) -> Result<(), Diagnostic<'a>> {
        self.require(block.arena, block.index, self.blocks.len())?;
        let mut defined = HashSet::new();
        for &(slot, shape) in &params {
            self.check_typed_slot(slot, shape)?;
            if !defined.insert(slot) {
                return Err(self.diagnostic(DiagnosticCode::DuplicateMember));
            }
        }
        for instruction in body.iter().chain(std::iter::once(&exit)) {
            self.require(
                instruction.site.arena,
                instruction.site.index,
                self.sites.len(),
            )?;
            if instruction
                .inputs
                .iter()
                .chain(
                    instruction
                        .children
                        .iter()
                        .flat_map(|(_, args)| args.iter()),
                )
                .any(|slot| !defined.contains(slot))
            {
                return Err(self.diagnostic(DiagnosticCode::InvalidProgram));
            }
            for (slot, _) in &instruction.outputs {
                if !defined.insert(*slot) {
                    return Err(self.diagnostic(DiagnosticCode::DuplicateMember));
                }
            }
        }
        if !matches!(
            exit.operation,
            Op::Return | Op::Undefined(_) | Op::Refused(_)
        ) || body.iter().any(|instruction| {
            matches!(
                instruction.operation,
                Op::Return | Op::Undefined(_) | Op::Refused(_)
            )
        }) {
            return Err(self.diagnostic(DiagnosticCode::InvalidProgram));
        }
        let slot = &mut self.blocks[block.index as usize];
        if slot.is_some() {
            return Err(self.diagnostic(DiagnosticCode::DuplicateMember));
        }
        *slot = Some(Block { params, body, exit });
        Ok(())
    }

    /// Seal the original program after every member and join has been checked.
    pub fn seal(self, entry: BlockId) -> Result<Program<'a>, Diagnostic<'a>> {
        self.require(entry.arena, entry.index, self.blocks.len())?;
        let missing = self.diagnostic(DiagnosticCode::MissingMember);
        let invalid = self.diagnostic(DiagnosticCode::InvalidProgram);
        let duplicate = self.diagnostic(DiagnosticCode::DuplicateMember);
        let shapes = self
            .shapes
            .into_iter()
            .collect::<Option<Box<[_]>>>()
            .ok_or(missing)?;
        let blocks = self
            .blocks
            .into_iter()
            .collect::<Option<Box<[_]>>>()
            .ok_or(missing)?;
        let mut definitions = HashSet::new();
        for block in &blocks {
            for (slot, _) in block
                .params
                .iter()
                .chain(block.body.iter().flat_map(|op| op.outputs.iter()))
            {
                if !definitions.insert(*slot) {
                    return Err(duplicate);
                }
            }
            for instruction in block.body.iter().chain(std::iter::once(&block.exit)) {
                for (child, arguments) in &instruction.children {
                    let parameters = blocks[child.index as usize].params();
                    if parameters.len() != arguments.len()
                        || !parameters
                            .iter()
                            .zip(arguments.iter())
                            .all(|((_, shape), argument)| {
                                self.slots[argument.index as usize] == *shape
                            })
                    {
                        return Err(invalid);
                    }
                }
            }
        }
        Ok(Program {
            id: ProgramId {
                arena: self.arena,
                index: 0,
            },
            shapes,
            sites: self.sites.into(),
            laws: self.laws.into(),
            blocks,
            entry,
            kind: self.kind,
            calls: self.calls.into(),
            dependencies: self.dependencies.into(),
            products: self.products.into(),
            constants: self.constants.into(),
            bounds: self.bounds,
            slots: self.slots.into(),
            abi_types: self.abi_types,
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

    fn check_operation(
        &self,
        operation: &Op,
        site: SiteId,
        children: usize,
    ) -> Result<(), Diagnostic<'a>> {
        match operation {
            Op::Const(id) => self.require(id.arena, id.index, self.constants.len()),
            Op::Construct(id) => self.require(id.arena, id.index, self.shapes.len()),
            Op::Select(id) => self.require(id.arena, id.index, self.fields as usize),
            Op::Apply(id) => self.require(id.arena, id.index, self.laws.len()),
            Op::Call(id) => self.require(id.arena, id.index, self.calls.len()),
            Op::Iterate(id) => self.require(id.arena, id.index, self.bounds.sizes.len()),
            Op::Assert(id) => self.require(id.arena, id.index, self.goals as usize),
            Op::RunProduct(id) => self.require(id.arena, id.index, self.products.len()),
            Op::Branch if children == 2 => Ok(()),
            Op::Switch(tags) if !tags.is_empty() && tags.len() == children => Ok(()),
            Op::Observe(phase) if *phase == self.sites[site.index as usize].phase => Ok(()),
            Op::Read | Op::Require | Op::Cover | Op::Return | Op::Undefined(_) | Op::Refused(_)
                if children == 0 =>
            {
                Ok(())
            }
            Op::Read
            | Op::Require
            | Op::Cover
            | Op::Return
            | Op::Undefined(_)
            | Op::Refused(_)
            | Op::Branch
            | Op::Switch(_)
            | Op::Observe(_) => Err(self.diagnostic(DiagnosticCode::InvalidProgram)),
        }
    }

    fn require_origin(&self, occurrence: Occurrence<'a>) -> Result<(), Diagnostic<'a>> {
        if std::ptr::eq(self.original.package(), occurrence.package())
            || self
                .packages
                .iter()
                .any(|package| std::ptr::eq(*package, occurrence.package()))
        {
            Ok(())
        } else {
            let mut diagnostic = self.diagnostic(DiagnosticCode::ForeignOwner);
            diagnostic.inner = Some(occurrence);
            Err(diagnostic)
        }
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
