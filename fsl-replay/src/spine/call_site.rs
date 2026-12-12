// SPDX-License-Identifier: AGPL-3.0-or-later
//! A thin CG-facing cut of the front-end operations in [`crate::spine`]: the facts a client
//! needs to key a `ReplayRequestWire` or a frame or state-clause
//! counterexample by node id
//! and package name (ADR-013 O-25, C-11), without reaching
//! `fsl_replay::spine` itself, which CG may not call (ADR-011 §3 FB-05,
//! T-12 rule (a): `spine` is public only for `command`).
//!
//! [`call_site`] compiles one unit against the supplied domain package
//! documents and dependency input, under the default spine stage limits,
//! and locates one selection in the result: the compiled package's own
//! package name and a named function's parameters, each paired with its own
//! node id, a named operation's anchor, frame and state clause identities,
//! or a named state clause's identities, or a named state field's or
//! population's domain key (ADR-012 §15.4, §15.7). It also returns the compiled package's own
//! `filament.checked-package/v2` bytes. Every node id is the same
//! `NodeKey` a `CanonicalAssignment`, a witness transcript or a
//! counterexample names, joined by declared identity, never by position (ADR-013 O-25).
//! It builds no [`crate::execute::replay`] call and no
//! [`crate::spine::Call`]; it names a call site, it does not make one.

use filament_checked::model::function::CallableFunction;
use filament_checked::model::operation::CheckedOperationFrame;
use filament_checked::model::state_clause::CheckedStateClause;
use filament_exact::{Cancel, Identifier, NodeKey, ValueType};
use filament_semantic_value::bound::DomainKey;
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::{PopulationRef, SourceIdentity};
use fsl_package::CheckedPackage;
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::library::LibraryName;
use fsl_semantics::model::intake::ModelPackageInput;
use ix_trace_rs::implements;

pub use crate::outcome::call_site_refusal::{
    CallSiteRefusal, ClauseName, FieldName, ImportedFunctionName,
};
use crate::spine::{self, DependencyInput, OperationName};
use crate::FrameOperation;
use fsl_foundation::QualifiedName;
use fsl_package::{ModelIdentity, ObligationIdentity};
use value_identity::{
    callable_parameter_keys, declaration_occurrence, value_parity_obligation,
    value_parity_preimage, ValueParityPreimage,
};

/// The package identity and source bytes used to locate a call site.
///
/// Construct this value with [`CallSiteUnit::new`] to keep the package's
/// declared identity, source path, and bytes together for compilation.
pub struct CallSiteUnit<'a> {
    package_name: String,
    path: &'a str,
    bytes: &'a [u8],
}

impl<'a> CallSiteUnit<'a> {
    /// Creates source input for call-site selection.
    pub fn new(package_name: impl Into<String>, path: &'a str, bytes: &'a [u8]) -> Self {
        Self {
            package_name: package_name.into(),
            path,
            bytes,
        }
    }
}

/// A reusable default parser context for call-site selection.
///
/// Construct one context at each process entry point and reuse it for parses
/// that use the default grammar. This keeps the grammar tables caller-owned
/// without requiring a direct dependency on `fsl-cst`.
#[implements("NFR-141-AC-10")]
pub struct CallSiteContext {
    parser: fsl_cst::ParserContext,
}

impl CallSiteContext {
    /// Creates one default parser context. Reuse it across call-site parses.
    #[must_use]
    #[implements("NFR-141-AC-10")]
    pub fn new() -> Self {
        Self {
            parser: fsl_cst::ParserContext::new(),
        }
    }

    /// Locates a call site using this context's reused default grammar tables.
    #[implements("NFR-141-AC-10")]
    pub fn call_site<S: CallSiteSelection>(
        &self,
        source: SourceIdentity,
        unit: CallSiteUnit<'_>,
        packages: &ModelPackageInput,
        dependencies: &DependencyInput,
        clocks: &spine::RequestClocks,
        selection: &S,
    ) -> Result<CallSite<S::Site>, Box<CallSiteRefusal>> {
        call_site(
            &self.parser,
            source,
            unit,
            packages,
            dependencies,
            clocks,
            selection,
        )
    }
}

impl Default for CallSiteContext {
    fn default() -> Self {
        Self::new()
    }
}

/// What [`call_site`] can locate in the compiled package, and what it
/// answers for each:
/// - a [`QualifiedName`] selects a function, by the one-segment name
///   FR-098's selection resolves, and locates a [`FunctionSite`];
/// - an [`OperationName`] `M::T::op` selects an operation, resolved as
///   FR-115's `Frame` selection resolves it, and locates an
///   [`OperationSite`];
/// - a [`ClauseName`] selects a state clause -- an invariant, a
///   precondition or a postcondition -- by its declared name, as FR-106's
///   `ClauseSelection` names it, and locates a [`ClauseSite`];
/// - a [`FieldName`] `M::T.f` selects a state field of an object type and
///   locates a [`FieldSite`], its ADR-012 §15.4 domain key;
/// - a [`PopulationRef`] `M::P` selects a population of a model and
///   locates a [`PopulationSite`], its ADR-012 §15.7 domain key;
/// - an [`ImportedFunctionName`] selects a function a direct import of the
///   unit declares and locates an [`ImportedFunctionSite`] in the library's
///   checked package from the unit's own compile (FR-121).
///
/// Sealed: these six are the selections.
pub trait CallSiteSelection: sealed::Locate {}

impl CallSiteSelection for QualifiedName {}
impl CallSiteSelection for OperationName {}
impl CallSiteSelection for ClauseName {}
impl CallSiteSelection for FieldName {}
impl CallSiteSelection for PopulationRef {}
impl CallSiteSelection for ImportedFunctionName {}

pub(crate) mod value_identity;

mod sealed {
    use std::collections::BTreeMap;

    use fsl_package::{CheckedPackage, EmittedPackage};
    use fsl_semantics::library::LibraryName;

    use super::CallSiteRefusal;

    /// The unit one compile produced: its checked package, its name, and the
    /// v2 bytes the same compile emitted for each library it resolved.
    pub struct CompiledCallSiteUnit<'a> {
        /// The unit's checked package.
        pub package: &'a CheckedPackage,
        /// The unit's package name.
        pub package_name: &'a LibraryName,
        /// The emitted v2 bytes of every resolved library.
        pub libraries: &'a BTreeMap<LibraryName, EmittedPackage>,
    }

    /// How a selection locates itself in a compiled package.
    pub trait Locate {
        /// What the selection locates.
        type Site;

        /// Locate `self` in `package`, whose name is `package_name`.
        fn locate(
            &self,
            unit: &CompiledCallSiteUnit<'_>,
        ) -> Result<Self::Site, Box<CallSiteRefusal>>;
    }
}

/// What [`call_site`] returns: the compiled package's lowered bytes, and
/// what the selection located, a
/// [`FunctionSite`], an [`OperationSite`], a [`ClauseSite`], a
/// [`FieldSite`], a [`PopulationSite`] or an [`ImportedFunctionSite`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CallSite<S> {
    /// FSpec FR-322 package identity, copied exactly from the checked
    /// package's `name` member.
    pub package_id: LibraryName,
    /// The compiled package's `filament.checked-package/v2` bytes, exactly as
    /// the S4 emitter wrote them.
    pub package: Vec<u8>,
    /// The located function or operation.
    pub site: S,
}

/// A function's parameters in the compiled package.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FunctionSite {
    /// The compiled graph's `function` node whose `declaration` is the
    /// selected function: the function node id member of the function
    /// contract obligation's ADR-013 O-09 preimage (FR-121-AC-15).
    pub function: NodeKey,
    /// The function node's `declaration` occurrence at ordinal 0, the
    /// declaration occurrence member of that preimage. Its source span is
    /// not part of it.
    pub declaration: OccurrenceKey,
    /// The function-contract obligation at the declaration occurrence,
    /// issued by this compilation for a consumer to carry unchanged.
    obligation_identity: ObligationIdentity,
    /// The parameters, in declared order. Each pair is the parameter's
    /// declared name and the `NodeKey` a `CanonicalAssignment::parameter`
    /// or a witness transcript names to bind that parameter's argument --
    /// joined by declared identity, never by position (ADR-013 O-25, C-11).
    pub parameters: Vec<(Identifier, NodeKey)>,
    /// FR-484: the function-value parity claim's preimage and the
    /// obligation identity FSL mints from it; `Some` exactly when the
    /// function's declared result is not `Boolean`. A claim producer takes
    /// the identity from here and computes none of it.
    pub value_parity: Option<ValueParitySite>,
}

/// FR-484: a non-`Boolean` function's value-parity obligation, minted by
/// [`call_site`] and recomputed by [`crate::replay_value_parity`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ValueParitySite {
    /// The preimage: the function node and one argument per declared
    /// parameter, in declared order.
    pub preimage: ValueParityPreimage,
    /// The claim's obligation identity.
    pub obligation_identity: ObligationIdentity,
}

impl FunctionSite {
    /// The FSL-issued function-contract obligation identity for this site.
    pub fn obligation_identity(&self) -> &ObligationIdentity {
        &self.obligation_identity
    }
}

/// An operation's identities in the compiled package (FR-104, FR-105): the
/// members a frame counterexample carries (FR-116) and the node and
/// occurrence each state clause naming the operation is recorded under.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OperationSite {
    /// The FSpec FR-323 `frame_operation` replay target of this operation
    /// (the [`FrameOperation`] a frame counterexample names): the declaring
    /// object as `<model alias>::<artifact id>` and the operation, found through the selected
    /// type's effective view (AD-006), never the selected type itself.
    pub frame_operation: FrameOperation,
    /// The operation's `state`/`operation_anchor` node.
    pub anchor: NodeKey,
    /// The operation's `state`/`frame` node.
    pub frame: NodeKey,
    /// The frame node's own `generated` occurrence (FR-104-AC-5): the key
    /// the frame's `operation-contract` requirement is recorded under and
    /// a frame counterexample names.
    pub frame_occurrence: OccurrenceKey,
    /// The operation-contract obligation at the frame occurrence, issued
    /// by this compilation for a consumer to carry unchanged.
    obligation_identity: ObligationIdentity,
    /// Every `pre` and `post` clause of the unit whose operation resolves
    /// to this operation, in declaration order.
    pub clauses: Vec<ClauseSite>,
}

impl OperationSite {
    /// The FSL-issued operation-frame obligation identity for this site.
    pub fn obligation_identity(&self) -> &ObligationIdentity {
        &self.obligation_identity
    }
}

/// A state field's domain in the compiled package (ADR-012 §15.4).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FieldSite {
    /// The field's domain key, always a [`DomainKey::Node`]: the
    /// `model`/`object_type` node of the type that declares the field, and
    /// the path `[0, f]`, `f` the field's ordinal among that type's own field
    /// declarations in ascending field-name UTF-8 byte order. A domain
    /// inside the field's type extends this path with the child-index path
    /// into that type. The key a `DeclaredDomain` bounding the field names.
    pub domain: DomainKey,
}

/// A function a direct import of the unit declares, located in the
/// library's checked package from the unit's own compile (FR-121).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ImportedFunctionSite {
    /// The declaring library: the `package` of the `dependency_reference`
    /// term every call of the function in the unit lowers to.
    pub library: LibraryName,
    /// Identity of the declaring checked package.
    pub package_id: LibraryName,
    /// The library's `filament.checked-package/v2` bytes exactly as the S4
    /// emitter wrote them in the unit's compile.
    pub package: Vec<u8>,
    /// The function located in the library's package, derived as a
    /// [`QualifiedName`] selection derives it over the library alone.
    pub function: FunctionSite,
}

/// A population's domain in the compiled package (ADR-012 §15.7).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PopulationSite {
    /// The population's domain key, always a [`DomainKey::Population`]:
    /// its canonical member type's `model`/`object_type` node and its
    /// ordinal among the package's population declarations in ascending
    /// `DeclarationKey` order -- the key the package's own requirement
    /// records carry for it, and the one a `DeclaredDomain` bounding it
    /// names.
    pub domain: DomainKey,
}

/// One state clause's identities in the compiled package.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ClauseSite {
    /// The clause's declared name.
    pub name: Identifier,
    /// The clause's `state_clause` node.
    pub node: NodeKey,
    /// The clause's `claim` occurrence of its node (ADR-013 O-07).
    pub occurrence: OccurrenceKey,
}

/// Compile `bytes` (labelled `source`, displayed as `path`) through S1 to S4
/// under the default spine stage limits, with `packages` -- each a domain
/// package document, keyed by its package identity as `replay` keys the
/// documents of its byte provision -- as I1's package input and
/// `dependencies` as the dependency input, and locate `selection` in the
/// result.
///
/// # Clocks (FR-121, FR-640)
///
/// `clocks` selects the clock configuration of every `temporal` clause on a
/// named clock, in the unit and in its libraries, so the located package
/// carries the `temporal_bindings` rows a replay recompiles under. An empty
/// `clocks` selects nothing: a clause that needs a configuration refuses with
/// the emitter's missing-selection error.
///
/// # Function selection (TC-166)
///
/// A function is selected by a typed [`QualifiedName`]; a name that
/// resolves to no function refuses [`CallSiteRefusal::UnknownFunction`].
/// No selection takes a bare `&str`: this call, which differs from the one
/// after it only in its last argument, does not compile.
///
/// ```compile_fail,E0277
/// # use fsl_replay::{call_site, CallSiteUnit, DependencyInput, Identifier, QualifiedName, SourceIdentity};
/// # let unit = "language \"ix:native\" edition \"1-draft\";\n\
/// #     profile v = \"filament.value.complete/v1\";\n\
/// #     function f using v(x: Int[0, 9]): Integer pure { x + 5 }\n";
/// let f = QualifiedName::new(vec![Identifier::new("f").unwrap()]).unwrap();
/// let parser = fsl_cst::ParserContext::new();
/// let site = call_site(
///     &parser,
///     SourceIdentity::new("a", "u"),
///     CallSiteUnit::new("fixture", "u", unit.as_bytes()),
///     &fsl_semantics::model::intake::ModelPackageInput::new(),
///     &DependencyInput::default(),
///     &fsl_replay::RequestClocks::default(),
///     "f",
/// )
/// .unwrap();
/// assert_eq!(site.site.parameters[0].0.as_str(), "x");
/// ```
///
/// The same call selecting `f` by its `QualifiedName` compiles and locates
/// `f`'s parameter:
///
/// ```
/// # use fsl_replay::{call_site, CallSiteUnit, DependencyInput, Identifier, QualifiedName, SourceIdentity};
/// # let unit = "language \"ix:native\" edition \"1-draft\";\n\
/// #     profile v = \"filament.value.complete/v1\";\n\
/// #     function f using v(x: Int[0, 9]): Integer pure { x + 5 }\n";
/// let f = QualifiedName::new(vec![Identifier::new("f").unwrap()]).unwrap();
/// let parser = fsl_cst::ParserContext::new();
/// let site = call_site(
///     &parser,
///     SourceIdentity::new("a", "u"),
///     CallSiteUnit::new("fixture", "u", unit.as_bytes()),
///     &fsl_semantics::model::intake::ModelPackageInput::new(),
///     &DependencyInput::default(),
///     &fsl_replay::RequestClocks::default(),
///     &f,
/// )
/// .unwrap();
/// assert_eq!(site.site.parameters[0].0.as_str(), "x");
/// ```
#[implements("NFR-141-AC-10")]
pub fn call_site<S: CallSiteSelection>(
    parser: &fsl_cst::ParserContext,
    source: SourceIdentity,
    unit: CallSiteUnit<'_>,
    packages: &ModelPackageInput,
    dependencies: &DependencyInput,
    clocks: &spine::RequestClocks,
    selection: &S,
) -> Result<CallSite<S::Site>, Box<CallSiteRefusal>> {
    let CallSiteUnit {
        package_name,
        path,
        bytes,
    } = unit;
    LibraryName::new(&package_name).map_err(|_| {
        Box::new(CallSiteRefusal::Fault(InternalFault::new(
            "call-site",
            "package-name-is-a-library-name",
        )))
    })?;
    let cancel = Cancel::new();
    let refusal = |failure| match spine::refusal_or_fault(failure) {
        Ok(refusal) => Box::new(CallSiteRefusal::from(*refusal)),
        Err(fault) => Box::new(CallSiteRefusal::Fault(fault)),
    };
    let limits = spine::SpineLimits::default();
    let parsed = spine::parse_with_context(
        &spine::ParseRequest {
            source: &source,
            path,
            bytes,
        },
        limits.source,
        &cancel,
        parser,
    )
    .map_err(refusal)?
    .into_value();
    let models = spine::select(&parsed, packages, limits.model, &cancel)
        .map_err(refusal)?
        .into_value();
    // FR-640: a library clause on a clock compiles under the `clocks` the
    // caller selects; with none, the unit and its libraries need no
    // selection, and a clause that does need one refuses as emission does.
    let check_selections = spine::request_check_selections(clocks, &parsed);
    let checked = spine::check(
        crate::spine::CheckSubject {
            parsed: &parsed,
            execution_points: Some(&Default::default()),
        },
        crate::spine::UnitCheckOptions {
            temporal_selections: &check_selections,
            clocks: (!clocks.is_empty()).then_some(clocks),
            ..crate::spine::UnitCheckOptions::new(
                package_name.clone(),
                &models,
                dependencies,
                limits,
                &cancel,
            )
        },
    )
    .map_err(refusal)?
    .into_value();
    let emitted = if clocks.is_empty() {
        spine::package(&checked, limits.package, &cancel)
    } else {
        let selections = spine::request_package_selections(clocks, &checked, &[&parsed])
            .map_err(|failure| Box::new(CallSiteRefusal::from(*failure)))?;
        spine::package_with_temporal_selections(&checked, &selections, limits.package, &cancel)
    }
    .map_err(refusal)?
    .into_value();
    let package_id = LibraryName::new(emitted.package().name().to_owned()).map_err(|_| {
        Box::new(CallSiteRefusal::Fault(InternalFault::new(
            "call-site",
            "emitted-package-name-is-a-library-identity",
        )))
    })?;
    let site = locate_in_checked(&checked, &package_name, selection)?;
    Ok(CallSite {
        package_id,
        package: emitted.package().bytes().to_vec(),
        site,
    })
}

/// Locate `selection` in a unit that is already checked, named `package_name`
/// (FR-121, FR-027): the location [`call_site`] makes after its own compile,
/// with no parse, selection, check or emission of its own. A caller whose
/// compile ran under its own inputs and limits locates over that compile's
/// [`CheckedUnit`](spine::CheckedUnit) instead of compiling the unit again. A
/// `package_name` that is not a library name is
/// [`CallSiteRefusal::Fault`].
pub fn locate_in_checked<S: CallSiteSelection>(
    checked: &spine::CheckedUnit,
    package_name: &str,
    selection: &S,
) -> Result<S::Site, Box<CallSiteRefusal>> {
    let library_name = LibraryName::new(package_name).map_err(|_| {
        Box::new(CallSiteRefusal::Fault(InternalFault::new(
            "call-site",
            "package-name-is-a-library-name",
        )))
    })?;
    selection.locate(&sealed::CompiledCallSiteUnit {
        package: checked.package(),
        package_name: &library_name,
        libraries: checked.shared_library_packages(),
    })
}

impl sealed::Locate for QualifiedName {
    type Site = FunctionSite;

    /// `self`'s parameters in `package`, each paired with its own node id,
    /// by the one-segment name lookup and node-key derivation `replay`'s own
    /// selection uses.
    fn locate(
        &self,
        unit: &sealed::CompiledCallSiteUnit<'_>,
    ) -> Result<FunctionSite, Box<CallSiteRefusal>> {
        let unknown = || {
            Box::new(CallSiteRefusal::UnknownFunction {
                selection: self.clone(),
                package: unit.package_name.clone(),
            })
        };
        let [segment] = self.segments() else {
            return Err(unknown());
        };
        let callable = unit
            .package
            .checked()
            .functions()
            .callable(segment.as_str())
            .ok_or_else(unknown)?;
        function_site(unit.package, &callable)
    }
}

impl sealed::Locate for ImportedFunctionName {
    type Site = ImportedFunctionSite;

    /// `self.function` in the checked package of `self.library`, one of the
    /// unit's direct imports (`CheckedPackage::dependencies` holds only those), from the unit's own compile: no second compile
    /// and no same-named function of the unit.
    fn locate(
        &self,
        unit: &sealed::CompiledCallSiteUnit<'_>,
    ) -> Result<ImportedFunctionSite, Box<CallSiteRefusal>> {
        let no_import = || {
            Box::new(CallSiteRefusal::UnknownImport {
                selection: self.clone(),
                package: unit.package_name.clone(),
            })
        };
        let library = unit
            .package
            .dependencies()
            .get(&self.library)
            .ok_or_else(no_import)?;
        let callable = library
            .checked()
            .functions()
            .callable(self.function.as_str())
            .ok_or_else(|| {
                Box::new(CallSiteRefusal::UnknownImportedFunction {
                    selection: self.clone(),
                    package: self.library.clone(),
                })
            })?;
        if !callable.is_importable() {
            return Err(Box::new(CallSiteRefusal::NotImportable {
                selection: self.clone(),
                package: self.library.clone(),
            }));
        }
        let emitted = unit.libraries.get(&self.library).ok_or_else(|| {
            Box::new(CallSiteRefusal::Fault(InternalFault::new(
                "call_site",
                "direct-import-has-emitted-bytes",
            )))
        })?;
        let package_id = LibraryName::new(emitted.name().to_owned()).map_err(|_| {
            Box::new(CallSiteRefusal::Fault(InternalFault::new(
                "call-site",
                "emitted-library-name-is-a-library-identity",
            )))
        })?;
        Ok(ImportedFunctionSite {
            library: self.library.clone(),
            package_id,
            package: emitted.bytes().to_vec(),
            function: function_site(library, &callable)?,
        })
    }
}

/// The [`FunctionSite`] of `callable`, a function of `package`: its node,
/// declaration occurrence and obligation identity, each parameter paired with
/// its node key, and its value parity.
fn function_site(
    package: &CheckedPackage,
    callable: &CallableFunction<'_>,
) -> Result<FunctionSite, Box<CallSiteRefusal>> {
    let keys = callable_parameter_keys(package, callable)
        .map_err(|fault| Box::new(CallSiteRefusal::Fault(fault)))?;
    let parameters = callable
        .parameters()
        .iter()
        .zip(keys.iter().cloned())
        .map(|((name, _value_type), key)| {
            Ok((
                identifier(name, "declared-parameter-name-is-a-valid-identifier")?,
                key,
            ))
        })
        .collect::<Result<Vec<_>, Box<CallSiteRefusal>>>()?;
    let function = callable.identity().clone();
    let value_parity = if *callable.result() == ValueType::Boolean {
        None
    } else {
        let preimage = value_parity_preimage(package, callable.identity().clone(), &keys)
            .map_err(|fault| Box::new(CallSiteRefusal::Fault(fault)))?;
        let obligation_identity = value_parity_obligation(&preimage).map_err(|error| {
            Box::new(CallSiteRefusal::Fault(
                InternalFault::new("call_site", "value-parity-preimage-encodes")
                    .with_named(vec![("cause", error.to_string())]),
            ))
        })?;
        Some(ValueParitySite {
            preimage,
            obligation_identity,
        })
    };
    Ok(FunctionSite {
        function: function.clone(),
        declaration: declaration_occurrence(function.clone()),
        obligation_identity: ObligationIdentity::new(function, None, 0),
        parameters,
        value_parity,
    })
}

impl sealed::Locate for OperationName {
    type Site = OperationSite;

    /// `self`'s frame in `package`, resolved as FR-115's `Frame` selection
    /// resolves it, with its identities.
    fn locate(
        &self,
        unit: &sealed::CompiledCallSiteUnit<'_>,
    ) -> Result<OperationSite, Box<CallSiteRefusal>> {
        let (package, package_name) = (unit.package, unit.package_name);
        let graph = package.checker_record();
        let refuse = |build: fn(OperationName, LibraryName) -> CallSiteRefusal| {
            Box::new(build(self.clone(), package_name.clone()))
        };
        if graph.names_non_owner_declaration(&self.model, &self.object) {
            return Err(refuse(|selection, package| {
                CallSiteRefusal::NotAnOperationOwner { selection, package }
            }));
        }
        let unknown = || {
            refuse(|selection, package| CallSiteRefusal::UnknownOperation { selection, package })
        };
        let selection = graph
            .resolve_operation(&self.model, &self.object, &self.operation)
            .ok_or_else(unknown)?;
        if graph.operation_is_ambiguous(&selection) {
            return Err(refuse(|selection, package| {
                CallSiteRefusal::AmbiguousOperation { selection, package }
            }));
        }
        let (_, frame) = graph.operation_frame(&selection).ok_or_else(unknown)?;
        operation_site(graph, &self.model, frame)
    }
}

impl sealed::Locate for ClauseName {
    type Site = ClauseSite;

    /// The state clause of `package` declared `self`, with its identities.
    fn locate(
        &self,
        unit: &sealed::CompiledCallSiteUnit<'_>,
    ) -> Result<ClauseSite, Box<CallSiteRefusal>> {
        let (package, package_name) = (unit.package, unit.package_name);
        let clause = package
            .checked()
            .state_clause(self.0.as_str())
            .ok_or_else(|| {
                Box::new(CallSiteRefusal::UnknownClause {
                    selection: self.clone(),
                    package: package_name.clone(),
                })
            })?;
        clause_site(clause)
    }
}

impl sealed::Locate for FieldName {
    type Site = FieldSite;

    /// `self`'s domain key in `package` (ADR-012 §15.4).
    fn locate(
        &self,
        unit: &sealed::CompiledCallSiteUnit<'_>,
    ) -> Result<FieldSite, Box<CallSiteRefusal>> {
        let (package, package_name) = (unit.package, unit.package_name);
        package
            .checker_record()
            .field_domain(&self.model, &self.object, &self.field)
            .map_err(|fault| Box::new(CallSiteRefusal::Fault(fault)))?
            .map(|domain| FieldSite { domain })
            .ok_or_else(|| {
                Box::new(CallSiteRefusal::UnknownField {
                    selection: self.clone(),
                    package: package_name.clone(),
                })
            })
    }
}

impl sealed::Locate for PopulationRef {
    type Site = PopulationSite;

    /// `self`'s domain key in `package` (ADR-012 §15.7).
    fn locate(
        &self,
        unit: &sealed::CompiledCallSiteUnit<'_>,
    ) -> Result<PopulationSite, Box<CallSiteRefusal>> {
        let (package, package_name) = (unit.package, unit.package_name);
        package
            .checker_record()
            .population_domain(&self.model, &self.population)
            .map_err(|fault| Box::new(CallSiteRefusal::Fault(fault)))?
            .map(|domain| PopulationSite { domain })
            .ok_or_else(|| {
                Box::new(CallSiteRefusal::UnknownPopulation {
                    selection: self.clone(),
                    package: package_name.clone(),
                })
            })
    }
}

/// `frame`'s identities in `graph`, with every state clause whose operation
/// is `frame`'s operation -- the same (declaring type, operation) identity
/// [`SourceCheckedGraph::operation_frame`] selects the frame by.
fn operation_site(
    graph: &SourceCheckedGraph,
    model: &Identifier,
    frame: &CheckedOperationFrame,
) -> Result<OperationSite, Box<CallSiteRefusal>> {
    let clauses = graph
        .checked()
        .state_clauses()
        .iter()
        .filter(|clause| clause.operation() == Some(frame.operation()))
        .map(clause_site)
        .collect::<Result<Vec<_>, Box<CallSiteRefusal>>>()?;
    let frame_node = frame.frame().clone();
    let operation = frame.operation();
    let fault = |invariant| {
        Box::new(CallSiteRefusal::Fault(InternalFault::new(
            "replay", invariant,
        )))
    };
    let object = graph
        .declaring_object(model, operation.declaring().clone())
        .ok_or_else(|| fault("declaring-object-is-a-declaration-of-the-selected-model"))?;
    let object = QualifiedName::new(vec![model.clone(), object.clone()])
        .map_err(|_| fault("frame-operation-object-has-segments"))?;
    let model_identity = graph
        .checked()
        .model_package_identity(model.as_str())
        .ok_or_else(|| fault("frame-model-has-a-package-selection"))?;
    let ordinal = u32::try_from(frame.frame_origin().ordinal())
        .map_err(|_| fault("frame-occurrence-ordinal-fits-obligation-identity"))?;
    Ok(OperationSite {
        frame_operation: FrameOperation {
            object,
            operation: identifier(
                operation.declaration().name(),
                "declared-operation-name-is-a-valid-identifier",
            )?,
        },
        anchor: frame.anchor().clone(),
        frame: frame_node.clone(),
        frame_occurrence: OccurrenceKey::new(frame_node.clone(), frame.frame_origin().clone()),
        obligation_identity: ObligationIdentity::new(
            frame_node,
            Some(ModelIdentity::new(model_identity)),
            ordinal,
        ),
        clauses,
    })
}

/// `clause`'s declared name, `state_clause` node and `claim` occurrence.
fn clause_site(clause: &CheckedStateClause) -> Result<ClauseSite, Box<CallSiteRefusal>> {
    let node = clause.identity().clone();
    Ok(ClauseSite {
        name: identifier(clause.name(), "declared-clause-name-is-a-valid-identifier")?,
        occurrence: OccurrenceKey::new(node.clone(), clause.claim().clone()),
        node,
    })
}

/// A declared name as an `Identifier`; a checked declaration's name always
/// is one, so a refusal is the broken `invariant`.
fn identifier(name: &str, invariant: &'static str) -> Result<Identifier, Box<CallSiteRefusal>> {
    Identifier::new(name).map_err(|_| {
        Box::new(CallSiteRefusal::Fault(InternalFault::new(
            "replay", invariant,
        )))
    })
}

#[cfg(test)]
mod tests {
    use filament_exact::{Identifier, ScalarLimits};
    use fsl_foundation::SourceIdentity;
    use ix_trace_rs::trace;

    use super::{call_site, CallSite, CallSiteContext, CallSiteRefusal, FunctionSite};
    use crate::request::decoder::ReplayRequestWire;
    use crate::request::StateEnvironment;
    use crate::spine::DependencyInput;
    use crate::witness::{CanonicalAssignment, ReplaySource};
    use fsl_foundation::QualifiedName;

    /// The TC-452 fixture unit `F`: one function `f` of one parameter `x`.
    const UNIT: &str = "language \"ix:native\" edition \"1-draft\";\n\
        profile v = \"filament.value.complete/v1\";\n\
        function f using v(x: Int[0, 9]): Integer pure { x + 5 }\n";

    /// A unit of one Boolean predicate `p` of one parameter `x`. `f` above
    /// returns `Integer`, which `replay` refuses `NotAPredicate` before it
    /// ever joins arguments, so it cannot exercise whether `call_site`'s
    /// node id is the one `replay` actually accepts; `p` can.
    const PREDICATE_UNIT: &str = "language \"ix:native\" edition \"1-draft\";\n\
        profile v = \"filament.value.complete/v1\";\n\
        function p using v(x: Int[0, 9]): Boolean pure { x < 5 }\n";

    fn name(segment: &str) -> QualifiedName {
        QualifiedName::new(vec![Identifier::new(segment).unwrap()]).unwrap()
    }

    /// `call_site` over `bytes`, a standalone unit with no domain package
    /// and no dependency, selecting the function `function`.
    fn function_site(
        bytes: &[u8],
        function: &str,
    ) -> Result<CallSite<FunctionSite>, Box<CallSiteRefusal>> {
        call_site(
            &fsl_cst::ParserContext::new(),
            SourceIdentity::new("a", "u"),
            crate::CallSiteUnit::new("fixture", "unit.native", bytes),
            &fsl_semantics::model::intake::ModelPackageInput::new(),
            &DependencyInput::default(),
            &crate::RequestClocks::default(),
            &name(function),
        )
    }

    #[trace("NFR-141-AC-10")]
    #[test]
    fn caller_owned_context_reuses_default_tables_across_call_site_parses() {
        let bytes = UNIT.as_bytes();
        let explicit = function_site(bytes, "f").expect("explicit default parser succeeds");
        let context = CallSiteContext::new();
        let defaulted = context
            .call_site(
                SourceIdentity::new("a", "u"),
                crate::CallSiteUnit::new("fixture", "unit.native", bytes),
                &fsl_semantics::model::intake::ModelPackageInput::new(),
                &DependencyInput::default(),
                &crate::RequestClocks::default(),
                &name("f"),
            )
            .expect("call-site context succeeds");
        let repeated = context
            .call_site(
                SourceIdentity::new("a", "u"),
                crate::CallSiteUnit::new("fixture", "unit.native", bytes),
                &fsl_semantics::model::intake::ModelPackageInput::new(),
                &DependencyInput::default(),
                &crate::RequestClocks::default(),
                &name("f"),
            )
            .expect("reused call-site context succeeds");

        assert_eq!(defaulted.package, explicit.package);
        assert_eq!(defaulted.site, explicit.site);
        assert_eq!(repeated.package, defaulted.package);
        assert_eq!(repeated.site, defaulted.site);
    }

    fn scalar_limits(seed: u64) -> ScalarLimits {
        ScalarLimits {
            integer_bits: seed,
            decimal_digits: seed,
            scale_expansion: seed,
            text_input_bytes: seed,
            text_scalars: seed,
            normalized_scalars: seed,
            unit_edges: seed,
            value_occurrences: seed,
            work_units: seed,
            result_units: seed,
            projection_bytes: seed,
        }
    }

    /// A `ReplayRequestWire` replaying `function` over `bytes`, keyed by
    /// `assignments` -- built entirely from `call_site`'s own
    /// parameter pairs plus fixed constants, never by
    /// re-running the node lookup `call_site` itself runs.
    fn wire(
        bytes: &[u8],
        function: QualifiedName,
        declaration: filament_semantic_value::provenance::OccurrenceKey,
        assignments: Vec<CanonicalAssignment>,
    ) -> ReplayRequestWire {
        let invocation = crate::test_invocation_ref();
        let observation = filament_semantic_value::value_path::ObservationIdentity {
            authority: "test".to_owned(),
            identity: "call-site-observation".to_owned(),
        };
        let documents = crate::test_support::function_source_documents(&invocation, &observation);
        let package = crate::compile_package(crate::CompileRequest::new(
            crate::CompileUnit {
                source: SourceIdentity::new("a", "u"),
                package_name: "fixture".to_owned(),
                path: "u",
                bytes,
            },
            &fsl_semantics::model::intake::ModelPackageInput::new(),
            &DependencyInput::default(),
            crate::StageLimits::default(),
            crate::ReplayLimits::default(),
        ))
        .expect("actual source package");
        ReplayRequestWire {
            certificate: None,
            package: crate::ReplayPackage::read(
                package.package().bytes(),
                crate::ReplayLimits::default().input_bytes,
            )
            .unwrap(),
            profile_selections: vec![],
            dependencies: Vec::new(),
            replay_target: crate::RequestTargetWire::function(function, declaration),
            source: ReplaySource::Input(assignments),
            invocation: Some(invocation.clone()),
            observation: Some(observation),
            source_invocation: Some(invocation),
            obligation_identity: crate::ObligationIdentity::new(crate::fixture_node(0), None, 0),
            backend: "kani-backend-1".to_owned(),
            state_environment: StateEnvironment::new(vec![]),
            accounting_limits: scalar_limits(u64::MAX),
            stage_limits: std::collections::BTreeMap::new(),
            supplied_limits: None,
            object_environment: None,
            declared_domains: Vec::new(),
            byte_provision: vec![("a".to_owned(), "u".to_owned(), bytes.to_vec())],
            documents,
        }
    }

    /// `call_site` names `p`'s one parameter `x`
    /// paired with its declared name, and the node id of that pair is the
    /// one the real replay executor accepts -- proved by driving `replay`
    /// with a request keyed by that exact pair, not by re-running the same
    /// lookup `call_site` uses and comparing.
    #[trace("TC-516", "FR-121-AC-1")]
    #[test]
    fn call_site_names_the_parameter_pair_the_real_replay_executor_accepts() {
        let bytes = PREDICATE_UNIT.as_bytes();
        let site = function_site(bytes, "p").expect("the fixture unit compiles and names p");
        let [(identifier, node_id)] = &site.site.parameters[..] else {
            panic!("p declares one parameter: {site:?}");
        };
        assert_eq!(identifier.as_str(), "x");

        let request = wire(
            bytes,
            name("p"),
            site.site.declaration.clone(),
            vec![CanonicalAssignment {
                parameter: node_id.clone(),
                value: crate::witness::WitnessValue::Integer(3),
            }],
        );
        let result = crate::replay_with_fixture_packages(request, crate::ReplayLimits::default());
        assert!(
            result.is_ok(),
            "call_site's node id for x must be the one replay accepts: {result:?}"
        );
    }

    /// A well-formed name that resolves to nothing in the compiled package
    /// refuses `UnknownFunction`, not a panic or a silent empty result,
    /// naming the exact selection and the compiled package (TC-166 step 3,
    /// at `call_site`): an undeclared name, a name equal to `f` but for
    /// case, and a qualified name whose last segment is `f`. None of them
    /// falls back to a display-name match against `f`, which resolves.
    #[trace("TC-516", "TC-166", "FR-121-AC-2", "FR-071-AC-3")]
    #[test]
    fn call_site_refuses_an_unknown_function_name() {
        function_site(UNIT.as_bytes(), "f").expect("f names a real function of the compiled unit");
        let qualified = QualifiedName::new(vec![
            Identifier::new("module").unwrap(),
            Identifier::new("f").unwrap(),
        ])
        .unwrap();
        for selection in [name("nope"), name("F"), qualified] {
            let refusal = call_site(
                &fsl_cst::ParserContext::new(),
                SourceIdentity::new("a", "u"),
                crate::CallSiteUnit::new("fixture", "unit.native", UNIT.as_bytes()),
                &fsl_semantics::model::intake::ModelPackageInput::new(),
                &DependencyInput::default(),
                &crate::RequestClocks::default(),
                &selection,
            )
            .expect_err("the selection names no function of the compiled package");
            assert_eq!(
                refusal.to_string(),
                format!(
                    "missing_declaration/missing-name: package fixture declares no function {}",
                    selection.render_dotted()
                )
            );
            let CallSiteRefusal::UnknownFunction {
                selection: named,
                package,
            } = *refusal
            else {
                panic!(
                    "expected UnknownFunction for {}, got {refusal:?}",
                    selection.render_dotted()
                );
            };
            assert_eq!(named, selection);
            assert_eq!(package.as_str(), "fixture");
        }
    }

    /// TC-166 step 2, at `call_site`: a unit declaring `f(x)` and `F(y)`,
    /// whose names differ only by case. Each selection locates its own
    /// function: `f`'s parameter is `x`, `F`'s is `y`, at distinct node ids.
    #[trace("TC-166")]
    #[test]
    fn tc_166_call_site_locates_each_case_variant_function() {
        let unit = "language \"ix:native\" edition \"1-draft\";\n\
            profile v = \"filament.value.complete/v1\";\n\
            function f using v(x: Int[0, 9]): Integer pure { x + 5 }\n\
            function F using v(y: Int[0, 9]): Integer pure { y + 6 }\n";
        let lower = function_site(unit.as_bytes(), "f").expect("f is declared");
        let upper = function_site(unit.as_bytes(), "F").expect("F is declared");
        let [(lower_name, lower_id)] = &lower.site.parameters[..] else {
            panic!("f declares one parameter: {lower:?}");
        };
        let [(upper_name, upper_id)] = &upper.site.parameters[..] else {
            panic!("F declares one parameter: {upper:?}");
        };
        assert_eq!(lower_name.as_str(), "x");
        assert_eq!(upper_name.as_str(), "y");
        assert_ne!(lower_id, upper_id);
    }

    /// FR-121-AC-12: a `CallSite` carries the compiled package's
    /// `filament.checked-package/v2` bytes, exactly the S4 emitter's.
    #[trace("TC-516", "FR-121-AC-12")]
    #[test]
    fn call_site_returns_the_checked_package_bytes() {
        let site = function_site(UNIT.as_bytes(), "f").expect("f is a declared function");
        let wire: serde_json::Value =
            serde_json::from_slice(&site.package).expect("the package bytes are JSON");
        assert_eq!(wire["contract_version"], "filament.checked-package/v2");
    }
}

#[cfg(test)]
mod terminal_record_tests;
