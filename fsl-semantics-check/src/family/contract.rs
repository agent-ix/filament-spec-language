// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-062-AC-1, ADR-012 §2: the static `FamilyContract` trait and the
//! mutable typing context (`CheckContext`) every family's `check` receives.
//! Its S6a subtrait, `ReferenceEvaluation`, is layer 5's
//! (`value::expression::s6a`, ADR-011 §6.2 `family` row).

use super::outcome::CheckOutcome;
use crate::check::stage_exec::StageExec;
use fsl_foundation::diagnostic::LimitExceeded;
use fsl_foundation::Setting;

/// A diagnostic a family's `check` records against the scope it was raised
/// in. The shared layer defines no family-specific diagnostic content; this
/// is the sink's own record shape (a message plus the scope name active when
/// it was raised), independent of any one family's `Cause` enum.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct FamilyDiagnostic {
    pub(crate) scope: String,
    pub(crate) message: String,
}

/// The only mutable diagnostic sink `check` may write through
/// (FR-062-AC-3): an ordinary append-only log, read back for assertions.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(crate) struct DiagnosticSink {
    entries: Vec<FamilyDiagnostic>,
    /// The predicate calls resolved while one package is checked, appended
    /// through the same explicit stage state and drained once the package's
    /// clauses are all typed.
    dependency_references: Vec<crate::check::PendingDependencyReference>,
}

impl DiagnosticSink {
    pub(crate) fn record_dependency_reference(
        &mut self,
        reference: crate::check::PendingDependencyReference,
    ) {
        self.dependency_references.push(reference);
    }

    pub(crate) fn take_dependency_references(
        &mut self,
    ) -> Vec<crate::check::PendingDependencyReference> {
        std::mem::take(&mut self.dependency_references)
    }

    pub(crate) fn record(&mut self, scope: &ScopeStack, message: impl Into<String>) {
        self.entries.push(FamilyDiagnostic {
            scope: scope.path(),
            message: message.into(),
        });
    }

    /// Read back for test assertions only (PR #262 review, coordinator
    /// round 3): this crate's one non-test caller was a fabricated
    /// coherence check, deleted (`value/expression/mod.rs`'s own doc at
    /// its former call site). `#[cfg(test)]`, not `#[allow(dead_code)]`:
    /// this is genuinely test-only infrastructure -- `check`'s real
    /// production callers never need to read the sink back, only write
    /// through it -- so the compiler is told that directly rather than
    /// having the lint silenced over a real (non-test) reader that does
    /// not exist. `test-support` makes it reachable from the layer-5
    /// evaluator's tests across the `fsl-semantics` crate boundary.
    #[cfg(any(test, feature = "test-support"))]
    pub(crate) fn entries(&self) -> &[FamilyDiagnostic] {
        &self.entries
    }
}

/// The only mutable scope stack `check` may push/pop through
/// (FR-062-AC-3). Named scopes only -- no family-specific payload.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(crate) struct ScopeStack {
    frames: Vec<String>,
}

impl ScopeStack {
    pub(crate) fn enter(&mut self, name: impl Into<String>) {
        self.frames.push(name.into());
    }

    pub(crate) fn leave(&mut self) {
        self.frames.pop();
    }

    /// Every frame from the outermost, joined with `/` (`<root>` when
    /// empty), so a diagnostic names the whole stack it was raised under.
    pub(crate) fn path(&self) -> String {
        if self.frames.is_empty() {
            "<root>".to_owned()
        } else {
            self.frames.join("/")
        }
    }
}

/// Explicit stage-entry limits (FR-062 "Explicit resource limits bound
/// every stage entry, at any depth"; ADR-013 T-4): one declaration's input
/// bytes, and the node ceiling a family classifies its claims under. No
/// limit bounds nesting depth (ADR-030 D-1, FR-258): every walk `check`
/// makes runs over an explicit heap stack whose growth these limits, the
/// stage context and `Typer`'s node counter charge.
///
/// - **Producer**: `crate::check::family::measure_declaration`'s preimage
///   pass builds a length-prefixed byte buffer over the declaration's
///   structure. `input_bytes` is that buffer's own logical byte length
///   (accumulated as the pass writes; see `DeclarationMeter`'s own doc).
/// - **Consumer**: `CheckContext::check_input_bytes` compares that metric
///   against `input_bytes` and returns `LimitKind::InputBytes` when it is
///   exceeded. `ValueFunctionFamily::check` (`crate::check::family`) calls
///   it before minting succeeds. `node_count` is not compared against any
///   measured count at stage entry: it is the ceiling claim classification
///   walks under, and a family's `check` reads it from
///   `CheckContext::limits`.
///
/// **The work budget is not a field here.** `LimitKind::WorkBudget` is
/// produced through `CheckContext::exec`, the stage context every
/// family's `check` receives (FR-062 "checked input"):
/// `ValueFunctionFamily::check` charges it the declaration's field-write
/// count as discrete work, sized by the same preimage pass,
/// and maps a denied charge to `Limit{WorkBudget}` naming the stage's own
/// configured `work_units` bound. `input_bytes` bounds one declaration's own
/// shape; the work budget bounds the checking stage's total spend.
///
/// **The node count has no stage-entry check.** The package-wide node limit
/// is charged by `Typer`, at the node whose entry crosses it, against
/// `CheckingLimits::nodes`.
///
/// `input_bytes`/`node_count`'s one production call site
/// (`crate::check::mod::PackageDeclarations::check`) reads both from the
/// caller's `CheckingLimits`, whose defaults are NFR-011's finite ceilings
/// (`CheckingLimits::with_input_bytes` and `CheckingLimits::new` set them);
/// the mechanism is exercised directly against tight fixtures
/// (`fsl-eval/src/value/expression/family.rs`'s `family_contract_tests`).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct FamilyContractStageLimits {
    /// Maximum length-prefixed preimage byte count for one checked
    /// declaration.
    pub(crate) input_bytes: u64,
    /// The node ceiling a family classifies a declaration's claims under.
    pub(crate) node_count: u64,
}

/// The mutable typing context every family's `check` receives (ADR-012 §2,
/// FR-062 "checked input"). `declarations` and `limits` are read-only
/// through it; `exec`, `diagnostics` and `scopes` are the only mutable
/// parts. `check` reads no global or thread-local state -- everything it can
/// observe or mutate is reachable only through this one `&mut` parameter.
///
/// `D` is the family's own read-only resolved-declarations/type-environment
/// type; the shared contract takes no position on its shape.
pub struct CheckContext<'a, D> {
    declarations: &'a D,
    source_owner: Option<fsl_foundation::source::provenance::RawSourceRef>,
    limits: FamilyContractStageLimits,
    pub(crate) exec: &'a mut StageExec,
    pub(crate) diagnostics: &'a mut DiagnosticSink,
    pub(crate) scopes: &'a mut ScopeStack,
}

impl<'a, D> CheckContext<'a, D> {
    pub(crate) fn new(
        declarations: &'a D,
        limits: FamilyContractStageLimits,
        exec: &'a mut StageExec,
        diagnostics: &'a mut DiagnosticSink,
        scopes: &'a mut ScopeStack,
    ) -> Self {
        Self {
            declarations,
            source_owner: None,
            limits,
            exec,
            diagnostics,
            scopes,
        }
    }

    /// Read-only resolved declarations and type environment.
    pub(crate) fn declarations(&self) -> &'a D {
        self.declarations
    }

    /// Resolve source-local imports against the authored declaration's unit.
    pub(crate) fn with_source_owner(
        mut self,
        source_owner: Option<fsl_foundation::source::provenance::RawSourceRef>,
    ) -> Self {
        self.source_owner = source_owner;
        self
    }

    pub(crate) fn source_owner(&self) -> Option<&fsl_foundation::source::provenance::RawSourceRef> {
        self.source_owner.as_ref()
    }

    /// Reborrow the same mutable stage state under nested declarations.
    /// The exact arithmetic of this context's bounds and storage.
    pub(crate) fn exact(&self) -> crate::check::exact_ops::Exact<'_> {
        crate::check::exact_ops::Exact::new(self.exec.bounds(), self.exec.storage())
    }

    pub(crate) fn reborrow<'b, E>(&'b mut self, declarations: &'b E) -> CheckContext<'b, E> {
        CheckContext::new(
            declarations,
            self.limits,
            self.exec,
            self.diagnostics,
            self.scopes,
        )
        .with_source_owner(self.source_owner.clone())
    }

    /// Read-only stage-entry limits.
    pub(crate) fn limits(&self) -> FamilyContractStageLimits {
        self.limits
    }

    /// Refuse `amount` (a declaration's own preimage byte length,
    /// `FamilyContractStageLimits`'s own doc) once it exceeds `limits.input_bytes`
    /// (restoring the deleted `input_bytes` field with a real
    /// consumer).
    pub(crate) fn check_input_bytes(&self, amount: u64) -> Result<(), LimitExceeded> {
        if amount > self.limits.input_bytes {
            return Err(LimitExceeded::new(
                Setting::S3InputBytes,
                self.limits.input_bytes,
                u128::from(amount),
            ));
        }
        Ok(())
    }
}

/// ADR-012 §2's design-level `FamilyContract`: `check` and `requirements`,
/// each required by the trait's own associated-function signature, so a
/// family that omits either fails to compile. `requirements` (the
/// contract's sixth part, FR-062-AC-4) moved with ADR-014 §11;
/// see [`crate::family::requirements`]'s module doc.
///
/// **No `package` part (ADR-012 §2 "Packaging").** A family's
/// packaging is its `check` lowering to the checked semantic graph
/// (FR-093); `fsl_package::emit` writes every family's nodes, one
/// arm per node tag, and is all-or-nothing over the nodes a node names
/// (FR-062-AC-9). History: an earlier
/// version of this trait also required `package(checked: &Self::Checked,
/// out: &mut Vec<u8>)`. `ValueFunctionFamily`'s implementation emitted v2
/// bytes into `out`, but `CheckedPackage::emit_function_package_v2` (the
/// one real caller, deleted itself along with the second
/// `filament.checked-function-package/v2` producer it and `family::emit_v2`/
/// `decode_v2` made up) passed it a scratch `Vec` that it never read back,
/// then built its actual returned bytes independently through
/// `family::emit_v2` -- gut `package`'s body and
/// `emit_function_package_v2`'s output was byte-identical, so PR #262
/// review deleted it as a hook nothing consumed (findings F1/F2).
///
/// **FR-062-AC-1 (TC-160 step 1).** A family implements the whole set once;
/// the control below, with `check` taking the checked-input parameter and
/// `requirements`, compiles.
///
/// ```
/// use fsl_foundation::diagnostic::Staged;
/// use fsl_semantics_check::family::{CheckContext, CheckOutcome, FamilyContract};
///
/// struct Complete;
/// impl FamilyContract for Complete {
///     type Form = ();
///     type Checked = ();
///     type Cause = ();
///     type Declarations<'a> = ();
///     type Claim = ();
///     fn check<'a>(
///         _form: &(),
///         _cx: &mut CheckContext<'a, ()>,
///     ) -> CheckOutcome<(), ()> {
///         Ok(Staged::new(()))
///     }
///     fn requirements(_checked: &()) -> Vec<()> {
///         Vec::new()
///     }
/// }
/// ```
///
/// Omitting the `requirements` method does not compile:
///
/// ```compile_fail,E0046
/// use fsl_foundation::diagnostic::Staged;
/// use fsl_semantics_check::family::{CheckContext, CheckOutcome, FamilyContract};
///
/// struct NoRequirements;
/// impl FamilyContract for NoRequirements {
///     type Form = ();
///     type Checked = ();
///     type Cause = ();
///     type Declarations<'a> = ();
///     type Claim = ();
///     fn check<'a>(
///         _form: &(),
///         _cx: &mut CheckContext<'a, ()>,
///     ) -> CheckOutcome<(), ()> {
///         Ok(Staged::new(()))
///     }
/// }
/// ```
///
/// Nor does a `check` that omits the checked-input parameter (the typing
/// context):
///
/// ```compile_fail,E0050
/// use fsl_foundation::diagnostic::Staged;
/// use fsl_semantics_check::family::{CheckOutcome, FamilyContract};
///
/// struct NoTypingContext;
/// impl FamilyContract for NoTypingContext {
///     type Form = ();
///     type Checked = ();
///     type Cause = ();
///     type Declarations<'a> = ();
///     type Claim = ();
///     fn check<'a>(_form: &()) -> CheckOutcome<(), ()> {
///         Ok(Staged::new(()))
///     }
///     fn requirements(_checked: &()) -> Vec<()> {
///         Vec::new()
///     }
/// }
/// ```
pub trait FamilyContract {
    /// This family's parsed semantic form (typed subnodes; ADR-012 §4).
    type Form;
    /// This family's checked payload, carrying identity and provenance.
    type Checked;
    /// This family's typed refusal cause (ADR-012 §5.1 S4), returned through
    /// [`fsl_foundation::diagnostic::StageFailure::Refused`] -- see that variant's own
    /// doc for why #214 shipped with no way to construct one and
    /// `Value`'s function family is the first real instance.
    type Cause;
    /// This family's read-only resolved declarations and type environment.
    /// A GAT (`Declarations<'a>`, not a plain associated type): a family
    /// whose declarations genuinely borrow from the caller's own package
    /// state for the one `check` call (`Value`'s does -- scope, signatures
    /// and dispatch tables it does not own) ties that borrow to `check`'s
    /// own `'a`, the same way `value::expression`'s `ReferenceEvaluation::Env` does for
    /// `evaluate`.
    type Declarations<'a>;

    /// Check `form` against `cx`, returning the checked node, a typed
    /// refusal or a limit outcome (FR-062 "structured outcome", per
    /// [`fsl_foundation::diagnostic::StageFailure`]'s own doc). `check` reads nothing
    /// outside `cx` and `form`, and is given no way to mutate anything except
    /// `cx`'s stage context, diagnostic sink and scope stack (FR-062-AC-3, PR #303
    /// review finding N3) -- `Self::Declarations` is read-only through
    /// `cx.declarations()`, with no interior-mutability side door for a
    /// family to reach past that.
    ///
    /// `form` is a reference (PR #262 review, finding F9): `check` and
    /// everything it calls only ever read `form`, never need to own or move
    /// out of it, and the caller (`PackageDeclarations::check`) needs its
    /// own copy afterward for provenance bookkeeping -- taking `Self::Form`
    /// by value forced that caller to `.clone()` a deep AST purely to
    /// satisfy this signature.
    fn check<'a>(
        form: &Self::Form,
        cx: &mut CheckContext<'a, Self::Declarations<'a>>,
    ) -> CheckOutcome<Self::Checked, Self::Cause>;

    /// One claim of a checked item: its capability kind and classified
    /// extent, paired with the checked site it covers (ADR-012 §2). A
    /// family whose sites carry their own occurrence data names it here;
    /// `check` keys each claim by the occurrence recorded at its site.
    type Claim;

    /// The claims of one checked item (ADR-012 §2, FR-062-AC-4): one per
    /// claim site whose form has an FR-057 capability kind, and none for a
    /// form that has no kind. Pure and total: it reads only `checked`,
    /// which carries the extents `check` classified, and two calls on the
    /// same node return equal values.
    fn requirements(checked: &Self::Checked) -> Vec<Self::Claim>;
}
