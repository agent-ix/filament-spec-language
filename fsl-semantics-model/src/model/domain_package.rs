// SPDX-License-Identifier: AGPL-3.0-or-later
//! The domain package: FR-150's normalization input.
//!
//! The shape below is the `model-effective-declaration.schema.json`/
//! `model-complete.md` domain package exactly as FR-154 defines it. This
//! module owns no registry: a [`DomainPackage`] is a value the caller passes
//! in and [`crate::model::normalize`] consumes; nothing here is reachable
//! except through that value. [`crate::model::intake`] admits Semantic IR
//! 2.0.0 document bytes against a selection and reads an admitted
//! document's IR nodes into these records.

use std::collections::{BTreeMap, BTreeSet};

use crate::model::normalize::ModelRefusal;
use crate::model::origin::JsonValue;
use filament_checked::key::DeclarationKey;
use filament_checked::model::domain_package::DomainPackageRef;
use filament_checked::model::domain_package::OperationEffect;
use filament_exact::{
    Bounds, DecimalType, Integer, Presence, Rational, RationalDomain, Stop, StorageBox, StorageBudget,
    TextType, ValueType,
};
use filament_semantic_value::location::OperationClauseKind;
use fsl_forms::Expression;
use ix_trace_rs::implements;

/// `Model.profile` of a domain-package model: the Semantic IR contract its
/// document is admitted under (FR-056). The one supported domain-package
/// wire `format`.
pub const DOMAIN_PACKAGE_PROFILE: &str = "semantic-ir/2.0.0";

/// A field or association-end multiplicity (FCD FR-113).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Multiplicity {
    /// Lower bound, inclusive.
    pub lower: u64,
    /// Upper bound, inclusive; `None` is unbounded.
    pub upper: Option<u64>,
    /// Whether membership order is significant.
    pub ordered: bool,
    /// Whether membership is unique.
    pub unique: bool,
}

impl Multiplicity {
    /// Exactly one value, with no collection ordering or uniqueness contract.
    pub const fn one() -> Self {
        Self {
            lower: 1,
            upper: Some(1),
            ordered: false,
            unique: true,
        }
    }
}

/// An object type export: `{key, interfaceFeatures, abstract, supertypes}`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ObjectTypeRecord {
    /// This type's original declaration key.
    pub key: DeclarationKey,
    /// `Some(features)` when the producer supplies `interfaceFeatures`
    /// (FR-152's Interface kind), `None` when it does not. `Some(vec![])`
    /// is a real, valid interface with zero declared features; the
    /// distinction from `None` is the capability itself, not emptiness.
    pub interface_features: Option<Vec<DeclarationKey>>,
    /// D05 (`model-complete.md:156`): an abstract type has no direct
    /// instances. A population member whose most-specific type is abstract
    /// is refused (`invalid_runtime_input`/`abstract-instance`), and
    /// dispatch covers only concrete subtypes. Named `abstract_type`, not
    /// `abstract`, since the latter is a reserved Rust keyword.
    pub abstract_type: bool,
    /// This type's declared `supertypes[]` (`model-complete.md`:155/159/160
    /// and :270/271): every entry names an object type of the package this
    /// type directly generalizes to. An inline property of the object type
    /// itself -- there is no producer key of its own for one generalization
    /// edge.
    pub supertypes: Vec<DeclarationKey>,
}

/// A record value type (FR-208 `filament.meaning.model.record-value-type/v1`):
/// a named record of one or more fields, none an identity field. Its values
/// have no object identity: two are equal exactly when they have one
/// most-specific type and every field is equal. Its fields are
/// [`FieldMemberRecord`]s owned by this type.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RecordValueTypeRecord {
    /// This type's own original declaration key.
    pub key: DeclarationKey,
    /// Authored identity fields, retained until the charged FR-208 binder
    /// rejects this record meaning. A record value type has no identity field.
    pub identity_fields: Vec<DeclarationKey>,
    /// Declared ancestors of this same business meaning.
    pub supertypes: Vec<DeclarationKey>,
}

/// A closed, identity-free ordered tuple value type (FR-208).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TupleValueTypeRecord {
    /// This type's own original declaration key.
    pub key: DeclarationKey,
}

/// One position of a tuple value type, identified only by its ordinal.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TuplePositionRecord {
    /// This position's original declaration key (`<tuple>/pN`).
    pub key: DeclarationKey,
    /// The tuple that owns this position.
    pub owner: DeclarationKey,
    /// Its zero-based position in the product.
    pub ordinal: usize,
    /// The admitted value type of the position.
    pub value_type: ValueTypeRef,
}

/// An event type (FR-208): an identity-free type whose occurrence field
/// resolves to native Timestamp. Event subtypes retain the occurrence field
/// and other effective members through their authored `supertypes`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EventTypeRecord {
    /// This type's own original declaration key.
    pub key: DeclarationKey,
    /// Authored identity fields, retained so normalization can refuse them
    /// at the business-meaning boundary rather than erasing the input.
    pub identity_fields: Vec<DeclarationKey>,
    /// The authored occurrence field's original declaration key.
    pub occurrence_field: Option<DeclarationKey>,
    /// Declared event-type ancestors.
    pub supertypes: Vec<DeclarationKey>,
}

/// A state declared by an FR-208 state machine.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StateMachineStateRecord {
    /// The state's original declaration key.
    pub key: DeclarationKey,
    /// The authored local state name.
    pub name: String,
}

/// A transition declared by an FR-208 state machine.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StateMachineTransitionRecord {
    /// The transition's original declaration key.
    pub key: DeclarationKey,
    /// The transition's source state.
    pub from: DeclarationKey,
    /// The transition's target state.
    pub to: DeclarationKey,
    /// The operation serving as its trigger.
    pub trigger: DeclarationKey,
    /// The optional authored guard clause id.
    pub guard: Option<String>,
    /// Emitted event-type identities in authored order.
    pub emits: Vec<DeclarationKey>,
    /// Original JSON document pointer to this transition.
    pub path: String,
    /// The transition's exact FCD origin value.
    pub origin: serde_json::Value,
}

/// A state-machine meaning (FR-208). Its fields, operations, and clauses
/// remain ordinary owner-linked records alongside this type.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StateMachineRecord {
    /// This type's original declaration key.
    pub key: DeclarationKey,
    /// Declared state-machine ancestors.
    pub supertypes: Vec<DeclarationKey>,
    /// States in source order.
    pub states: Vec<StateMachineStateRecord>,
    /// Transitions in source order.
    pub transitions: Vec<StateMachineTransitionRecord>,
}

/// One process step, retained as structural process data rather than a
/// declaration/member in the domain package.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProcessStepRecord {
    /// The step's authored identity.
    pub key: DeclarationKey,
    /// The authored step name.
    pub name: String,
    /// The closed process step-kind vocabulary.
    pub step_kind: ProcessStepKind,
    /// Event types consumed by this step.
    pub consumes: Vec<DeclarationKey>,
    /// Event types emitted by this step.
    pub emits: Vec<DeclarationKey>,
}

/// The closed step-kind vocabulary defined by FR-208.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ProcessStepKind {
    /// A command step.
    Command,
    /// An event step.
    Event,
    /// A decision step.
    Decision,
    /// A compensation step.
    Compensation,
    /// A wait step.
    Wait,
}

/// A process declaration: an identified run type and its ordered steps.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProcessRecord {
    /// The original process declaration key.
    pub key: DeclarationKey,
    /// The process correlation key fields.
    pub identity_fields: Vec<DeclarationKey>,
    /// Whether the source supplied `identityFields`. A subtype may supply an
    /// empty list to inherit its process identity; omission remains a
    /// normalization diagnostic.
    pub identity_fields_declared: bool,
    /// Declared process ancestors.
    pub supertypes: Vec<DeclarationKey>,
    /// Authored steps, preserving declaration order.
    pub steps: Vec<ProcessStepRecord>,
}

/// An authored clause member. Its language and text are retained verbatim;
/// retaining a clause does not parse or evaluate it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ClauseRecord {
    /// The clause's original member key.
    pub key: DeclarationKey,
    /// The original declaration owning this clause.
    pub owner: DeclarationKey,
    /// The authored language identifier.
    pub language: String,
    /// The exact authored expression text.
    pub text: String,
}

/// One authored namespace vocabulary entry, in declaration order.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct NamespaceTerm {
    /// The authored term.
    pub term: String,
    /// Its authored documentation.
    pub doc: String,
    /// The exact FCD origin, including generated or source provenance.
    pub origin: serde_json::Value,
}

/// A namespace is one original declaration, never an effective type or an
/// object universe. Membership and vocabulary are data, not declarations.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct NamespaceRecord {
    /// The original namespace node key.
    pub key: DeclarationKey,
    /// Declared members, preserving authored order.
    pub members: Vec<DeclarationKey>,
    /// Declared vocabulary, preserving authored order.
    pub vocabulary: Vec<NamespaceTerm>,
}

/// A persistence interface declaration: the original storage contract and
/// the object types whose values it persists. Its operation members remain
/// ordinary [`OperationMemberRecord`]s owned by this key.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PersistenceInterfaceRecord {
    /// The original persistence-interface declaration key.
    pub key: DeclarationKey,
    /// The object types named by the declaration's `persists` list.
    pub persists: Vec<DeclarationKey>,
}

/// FSL's own closed native value-type vocabulary: the unparameterized
/// value-type keywords a `typeRef` may name directly, under
/// `ix://filament/native/<Name>`, without naming a node of any package. It
/// includes shared-grammar.md's keywords plus `Timestamp`, required by
/// FR-056-AC-17/19. `Boolean`, `Integer`, `Float32`, `Float64` and
/// `Timestamp` take no parameters. `Integer`'s own optional inline bound
/// (`Int[lo,hi]`) is a constraint fact about the field, not a distinct
/// value-type reference. `Rational`, `Decimal` and `Text` are parameterized
/// in the grammar (`Rational[lo,hi;dmin,dmax]`, `Decimal[lo,hi;dmin,dmax]`,
/// `Text[min,max;profile]`); named bare, each is admitted with no checked
/// type and refused where used (FR-056-AC-43).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NativeValueType {
    /// `UUID`.
    Uuid,
    /// `Boolean`.
    Boolean,
    /// `Integer`.
    Integer,
    /// `Rational`.
    Rational,
    /// `Decimal`.
    Decimal,
    /// `Float32`.
    Float32,
    /// `Float64`.
    Float64,
    /// `Text`.
    Text,
    /// `String`.
    String,
    /// `Timestamp`.
    Timestamp,
    /// `Duration`, the quantity over the compiling unit's `s`.
    Duration,
    /// `Bytes`.
    Bytes,
    /// `JsonObject`.
    JsonObject,
}

impl NativeValueType {
    /// The `<Name>` past `ix://filament/native/`.
    pub fn as_str(&self) -> &'static str {
        match self {
            Self::Uuid => "UUID",
            Self::Boolean => "Boolean",
            Self::Integer => "Integer",
            Self::Rational => "Rational",
            Self::Decimal => "Decimal",
            Self::Float32 => "Float32",
            Self::Float64 => "Float64",
            Self::Text => "Text",
            Self::String => "String",
            Self::Timestamp => "Timestamp",
            Self::Duration => "Duration",
            Self::Bytes => "Bytes",
            Self::JsonObject => "JsonObject",
        }
    }
}

impl std::str::FromStr for NativeValueType {
    type Err = ();

    #[ix_trace_rs::string_edge]
    fn from_str(name: &str) -> Result<Self, Self::Err> {
        match name {
            "UUID" => Ok(Self::Uuid),
            "Boolean" => Ok(Self::Boolean),
            "Integer" => Ok(Self::Integer),
            "Rational" => Ok(Self::Rational),
            "Decimal" => Ok(Self::Decimal),
            "Float32" => Ok(Self::Float32),
            "Float64" => Ok(Self::Float64),
            "Text" => Ok(Self::Text),
            "String" => Ok(Self::String),
            "Timestamp" => Ok(Self::Timestamp),
            "Duration" => Ok(Self::Duration),
            "Bytes" => Ok(Self::Bytes),
            "JsonObject" => Ok(Self::JsonObject),
            _ => Err(()),
        }
    }
}

/// A field, parameter or result's resolved type: a `Clock` place, FSL's own
/// closed native value vocabulary, no node of any package, a node of some
/// package, or a unit of the compiling unit. Clock is represented separately
/// because it is not a value in FSL's ordinary data algebra.
///
/// filament:canonical
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ValueTypeRef {
    /// A clock place: `ix://filament/native/Clock`. Clock is a place in a timed
    /// model, not a value type in FSL's ordinary data algebra.
    Clock,
    /// A native value type: `ix://filament/native/<Name>`.
    Native(NativeValueType),
    /// A node of a package: `ix://<package>/<artifact id>`.
    Package(DeclarationKey),
    /// A unit of the compiling FSL unit: `ix://filament/unit/<name>`.
    Unit(String),
    /// A source declaration's fully resolved value type. Source object
    /// members are normalized before the unit's type namespace is complete;
    /// assembly replaces their temporary model refs with this exact type
    /// before model conformance reads the retained view.
    Resolved(StorageBox<ValueType>),
}

impl ValueTypeRef {
    /// This value type's own declaration key, when it names a node of a
    /// package; `None` for Clock, native value types and units, which name no
    /// package node.
    pub fn as_package(&self) -> Option<&DeclarationKey> {
        match self {
            Self::Clock | Self::Native(_) | Self::Unit(_) | Self::Resolved(_) => None,
            Self::Package(key) => Some(key),
        }
    }

    /// The value type's own identity string, exactly as a `typeRef`
    /// resolving to it would spell it on the wire. A resolved value type
    /// is rendered under the caller's `bounds` and `storage`.
    pub fn identity(&self, bounds: &Bounds, storage: &StorageBudget) -> Result<String, Stop> {
        Ok(match self {
            Self::Clock => "ix://filament/native/Clock".to_owned(),
            Self::Native(native) => format!("ix://filament/native/{}", native.as_str()),
            Self::Package(key) => key.node.clone(),
            Self::Unit(name) => format!("ix://filament/unit/{name}"),
            Self::Resolved(value_type) => {
                super::spelling::identity_spelling(value_type, bounds, storage)?
            }
        })
    }
}

/// A field member of an object type: `{key, owner, value_type, multiplicity,
/// presence, subsets, redefines}`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FieldMemberRecord {
    /// This member's own original declaration key.
    pub key: DeclarationKey,
    /// The owning object type's original declaration key.
    pub owner: DeclarationKey,
    /// The declared value type.
    pub value_type: ValueTypeRef,
    /// The declared multiplicity.
    pub multiplicity: Multiplicity,
    /// This field's declared `presence` (`model-complete.md`'s Presence
    /// row): `Required` when every object carries the field, `Optional`
    /// when it may be absent. Independent of `multiplicity`'s lower bound --
    /// a lower bound of `0` makes an empty collection legal and never makes
    /// a field optional; only this carries that.
    pub presence: Presence,
    /// This field's declared `subsets[]` (`model-complete.md`:161): every
    /// entry names a field of the owning type or of a supertype whose
    /// runtime values this field's are a subset of. An inline property of
    /// the field itself.
    pub subsets: Vec<DeclarationKey>,
    /// This field's declared `redefines` (`model-complete.md`:162): the
    /// inherited field or operation this member redefines, or `None` when
    /// it declares no redefinition. An inline property of the field itself.
    pub redefines: Option<DeclarationKey>,
    /// This field's position in its owner's `fields` array: its declaration
    /// order, which orders a record's components in an enumerated value
    /// domain (FR-120, FR-215). Data only: slot order and keys
    /// stay name-sorted.
    pub position: usize,
}

/// The value domain carried by a scalar type declaration.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ScalarValueDomain {
    /// A closed integer interval (FR-151's `model.Count`/`model.Small`
    /// fixtures).
    Integer {
        /// Inclusive lower bound.
        lower: i128,
        /// Inclusive upper bound.
        upper: i128,
    },
    /// A bounded text `Text[min, max; profile]` (FR-056's Text value type).
    Text(TextType),
    /// A Text value type bound with a profile outside FSpec FR-141's six or
    /// with bounds outside `0 <= min <= max`. The document reads; the value
    /// type gives a member it types no checked type, which refuses
    /// `ill_typed`/`operator-ineligible` at field typing (FSpec FR-322-AC-44,
    /// TC-280 MA-14 and MA-15).
    UncheckedText {
        /// The declared `minLength`.
        min: u64,
        /// The declared `maxLength`.
        max: u64,
        /// The declared profile name, as written.
        profile: String,
    },
    /// An exact bounded Decimal value type from a filament-core-data policy
    /// and the constraints on its resolution walk (FR-056).
    Decimal(StorageBox<DecimalType>),
    /// A bounded or unbounded exact Rational value type (FR-505), optionally
    /// carrying a nominal unit. An absent domain is the unbounded Rational.
    Rational {
        /// Exact numerator and positive-denominator bounds, when bounded.
        domain: Option<StorageBox<RationalDomain>>,
        /// Unit name in the package's unit namespace, when authored.
        unit: Option<String>,
    },
    /// An alias for a native value type.
    Native(NativeValueType),
}

/// A scalar type export. Integer bounds support FR-146 interval containment;
/// native aliases preserve the target's distinct value-type identity.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ScalarTypeRecord {
    /// This type's own original declaration key.
    pub key: DeclarationKey,
    /// This type's value domain.
    pub domain: ScalarValueDomain,
}

/// A package `sequence` type (FCD's core kind `sequence`, FSpec FR-154): the
/// unbounded sequence of its `items`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SequenceTypeRecord {
    /// This type's own original declaration key.
    pub key: DeclarationKey,
    /// The element type.
    pub items: ValueTypeRef,
}

/// A package option value type (FSpec FR-154): its values are either absent
/// or carry one value of `inner`. Presence on a field remains a separate
/// member property.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OptionTypeRecord {
    /// This type's own original declaration key.
    pub key: DeclarationKey,
    /// The value type carried when the option is present.
    pub inner: ValueTypeRef,
}

/// A package map type (FSpec FR-154 "Map types"): `Map<keys, values>[lower,
/// upper]`. It declares its key type, its value type and its entry-count bound,
/// each required; intake assumes no default key and no default bound.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MapTypeRecord {
    /// This type's own original declaration key.
    pub key: DeclarationKey,
    /// The key type: a scalar key type of the package (FR-154 "Map types").
    pub keys: ValueTypeRef,
    /// The value type held by each map entry.
    pub values: ValueTypeRef,
    /// The least number of entries the map holds.
    pub lower: u64,
    /// The most entries the map holds; `None` when it has no maximum (and
    /// then `lower` is `0`).
    pub upper: Option<u64>,
}

/// A package `alias` of a clock, a unit, or an `Option<T>` value type (FCD's
/// core kind `alias`, FCD #315 / #333): the type its `target` names, under its
/// own name (FSL FR-230 "Clocks and resets", FR-230-AC-17; FSpec FR-154).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AliasTypeRecord {
    /// This type's own original declaration key.
    pub key: DeclarationKey,
    /// The aliased type: `Clock`, a unit, or an option value type.
    pub target: ValueTypeRef,
}

/// A package constraint `min` or `max` on clocks or on a unit (FCD #315,
/// FSL FR-230 "Clock constraints on a type", FSpec FR-154 "Unit bounds"):
/// on the alias it names, or on every member of `Clock` or of the unit.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ValueBoundRecord {
    /// The constraint's own original declaration key.
    pub key: DeclarationKey,
    /// The type that declares the constraint.
    pub owner: DeclarationKey,
    /// The alias it applies to; `None` for every member of `target`.
    pub alias: Option<DeclarationKey>,
    /// What it bounds: [`ValueTypeRef::Clock`] or a [`ValueTypeRef::Unit`].
    pub target: ValueTypeRef,
    /// `max`, an upper bound, or `min`, a lower bound.
    pub upper: bool,
    /// The bound, an exact rational number: of the model's time unit for a
    /// clock, never negative; of the unit for a unit.
    pub value: StorageBox<Rational>,
}

/// The type `value_type` names through the package's aliases and sequence
/// types (FSpec FR-154): the type it ends at, and how many sequences it
/// passes on the way. `None` for a chain that returns to a type it passed.
pub fn unaliased<'r>(
    mut value_type: &'r ValueTypeRef,
    record: impl Fn(&DeclarationKey) -> Option<&'r DomainPackageRecord>,
) -> Option<(&'r ValueTypeRef, usize)> {
    let mut passed: Vec<&DeclarationKey> = Vec::new();
    let mut sequences = 0;
    while let ValueTypeRef::Package(key) = value_type {
        let next = match record(key) {
            Some(DomainPackageRecord::SequenceType(sequence)) => {
                sequences += 1;
                &sequence.items
            }
            Some(DomainPackageRecord::AliasType(alias)) => &alias.target,
            _ => break,
        };
        if passed.contains(&key) {
            return None;
        }
        passed.push(key);
        value_type = next;
    }
    Some((value_type, sequences))
}

/// One operation parameter: `{key, value_type, multiplicity, presence}`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OperationParameterRecord {
    /// This parameter's own original declaration key.
    pub key: DeclarationKey,
    /// The declared parameter value type.
    pub value_type: ValueTypeRef,
    /// The declared parameter multiplicity.
    pub multiplicity: Multiplicity,
    /// Whether the parameter may be absent at a call site.
    pub presence: Presence,
}

/// An operation's declared result: `{value_type, multiplicity}`; absent
/// entirely when the operation has no result.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OperationResult {
    /// The declared result value type.
    pub value_type: ValueTypeRef,
    /// The declared result multiplicity.
    pub multiplicity: Multiplicity,
}

/// One `requires` or `ensures` clause of a domain-package operation, kept
/// verbatim with its source identity (FR-103). Keeping it does not parse it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OperationContractClause {
    /// The operation whose contract this clause belongs to.
    pub operation: DeclarationKey,
    /// Position in the operation's `pre` (for `requires`) or `post` (for
    /// `ensures`) list.
    pub position: usize,
    /// The owning type's clause the operation's `pre` or `post` names.
    pub clause: DeclarationKey,
    /// The authored language identifier.
    pub language: String,
    /// The exact authored expression text.
    pub text: String,
    /// The clause's source artifact id, when its origin names one.
    pub artifact: Option<String>,
    /// The clause's source span, when its origin carries one.
    pub span: Option<fsl_foundation::SourceCoordinates>,
}

impl OperationContractClause {
    /// Whether the contract is authored in the native clause language.
    #[ix_trace_rs::string_edge]
    pub fn is_filament(&self) -> bool {
        self.language == "filament"
    }
}

/// One kept `requires` or `ensures` clause of a domain-package operation,
/// parsed by the compile driver (FR-103).
#[derive(Clone, Debug)]
pub struct ParsedOperationClause {
    /// Original selected-model clause declaration, the clause-text source unit.
    pub(crate) clause: DeclarationKey,
    /// The operation whose contract the clause belongs to.
    pub operation: DeclarationKey,
    /// Whether the clause is a `requires` or an `ensures`.
    pub kind: OperationClauseKind,
    /// The clause's position in the operation's list of that kind.
    pub position: usize,
    /// The original source artifact identity, separate from the clause-text unit.
    pub artifact: Option<String>,
    /// Original authored coordinates, absent for generated origins.
    pub span: Option<fsl_foundation::SourceCoordinates>,
    /// The parsed clause text.
    pub expression: Expression,
    /// Genuine native parser expression spans, still in its clause wrapper.
    pub(crate) spans: Option<fsl_forms::ExpressionSpans>,
    /// Exact decoded selected-model clause text; wrapper bytes are excluded.
    pub(crate) text: String,
}

impl ParsedOperationClause {
    /// Original selected-model declaration naming the clause-text source unit.
    #[implements("FR-105-AC-21")]
    pub fn source_declaration(&self) -> &DeclarationKey {
        &self.clause
    }

    /// Genuine expression spans in the native clause wrapper, when captured.
    #[implements("FR-105-AC-21")]
    pub fn source_spans(&self) -> Option<&fsl_forms::ExpressionSpans> {
        self.spans.as_ref()
    }

    /// Exact decoded selected-model clause text, without wrapper bytes.
    #[implements("FR-105-AC-21")]
    pub fn source_text(&self) -> &str {
        &self.text
    }
}

/// One type-level clause classified `Invariant` or `Guard` (FR-366),
/// parsed by the compile driver.
#[derive(Clone, Debug)]
pub struct ParsedTypeInvariant {
    /// The clause's declaration key.
    pub clause: DeclarationKey,
    /// The type that owns the clause.
    pub owner: DeclarationKey,
    /// The clause's position among its owner's clauses in the package, the
    /// `k` of `TypeDefinition.clauses[k]`.
    pub position: usize,
    /// The parsed clause text.
    pub expression: Expression,
}

/// An operation member of an object type, state machine, or persistence interface.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OperationMemberRecord {
    /// This member's own original declaration key.
    pub key: DeclarationKey,
    /// The owning declaration's original key (the receiver type when it has one).
    pub owner: DeclarationKey,
    /// Declared parameters, in signature order.
    pub parameters: Vec<OperationParameterRecord>,
    /// Declared result, or `None` when the operation has no result.
    pub result: Option<OperationResult>,
    /// Declared effect frame.
    pub effect: OperationEffect,
    /// The domain package's `pre` entries of this operation, kept as its
    /// `requires` clauses in declared order (FR-103). Distinct from a unit
    /// `pre` `StateClauseForm`.
    pub requires: Vec<OperationContractClause>,
    /// The domain package's `post` entries of this operation, kept as its
    /// `ensures` clauses in declared order (FR-103). Its postcondition text;
    /// distinct from a unit `post` `StateClauseForm`.
    pub ensures: Vec<OperationContractClause>,
    /// Whether an `operation-body` declaration supplies this member's body.
    /// A domain package never does: the assembler sets it on the compiled
    /// unit's selected view from the unit's `operation-body` declarations
    /// (`EffectiveView::with_operation_bodies`), and intake leaves it false.
    /// FR-151's dispatch family (`crate::model::dispatch`) is the original
    /// declaration together with every redefining operation reaching a
    /// subtype; only family members with a body are dispatch candidates. A
    /// member without a body (an abstract redefinition) is still a real
    /// family member for redefinition-conformance checking, just never a
    /// candidate.
    pub has_body: bool,
    /// This operation's declared `redefines` (`model-complete.md`:162): the
    /// inherited operation this member redefines, or `None` when it
    /// declares no redefinition. An inline property of the operation itself.
    pub redefines: Option<DeclarationKey>,
}

/// FCD FR-114 component record: FR-152's Part candidate.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ComponentRecord {
    /// This component's own original declaration key.
    pub key: DeclarationKey,
    /// The owning composite type's original declaration key
    /// (`owningTypeIdentity`).
    pub owning_type: DeclarationKey,
    /// The declared part type's original declaration key (`typeIdentity`).
    pub value_type: DeclarationKey,
    /// The declared multiplicity.
    pub multiplicity: Multiplicity,
    /// Whether the producer supplies the `part-signature` capability
    /// (FR-152's Part kind requires it).
    pub has_part_signature: bool,
}

/// FCD FR-114 endpoint direction (`port-direction`).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PortDirection {
    /// `in`.
    In,
    /// `out`.
    Out,
    /// `inout`.
    InOut,
}

/// FCD FR-114 endpoint record: FR-152's Port candidate.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EndpointRecord {
    /// This endpoint's own original declaration key.
    pub key: DeclarationKey,
    /// The owning component's original declaration key
    /// (`owningComponentIdentity`).
    pub owning_component: DeclarationKey,
    /// The declared interface type's original declaration key (`typeIdentity`).
    pub value_type: DeclarationKey,
    /// `Some(direction)` when the producer supplies the `port-direction`
    /// capability (FR-152's Port kind requires it); `None` when it does not.
    pub direction: Option<PortDirection>,
    /// The declared multiplicity.
    pub multiplicity: Multiplicity,
}

/// One end of a [`RelationshipRecord`]: `{type_identity, role, multiplicity}`.
/// `type_identity` names whatever the end's `typeIdentity` names in the
/// correspondence — an endpoint, a component, an operation member or an
/// object type — which [`crate::model::systems`] resolves by kind.
///
/// `role` (model-complete.md's Relationships row: "each end has a role and
/// a multiplicity") is `Some` when the producer's own end shape carries one
/// -- a type's inline `relationships[]` entry always does on its source end
/// and may on its target end -- and `None` when the end's own producer
/// shape carries no role concept at all, as a Connection node's
/// `sourceEnd`/`targetEnd` never do (`ConnectionEnd` has no `role` member).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RelationshipEnd {
    /// The named producer key.
    pub type_identity: DeclarationKey,
    /// `Some(role)` when the producer's own end shape carries a role;
    /// `None` when it does not.
    pub role: Option<String>,
    /// The declared multiplicity; `None` when the end declares none, which
    /// is retained as absent and never defaulted (FR-085-AC-2).
    pub multiplicity: Option<Multiplicity>,
}

/// Where a record sits in its declaring type's array (`relationships[i]`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DeclaredSlot {
    /// The declaring type.
    pub owner: DeclarationKey,
    /// The zero-based position in that type's array.
    pub index: usize,
}

/// FCD FR-115 relationship traversal direction (`semantics.direction`).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RelationshipDirection {
    /// `source-to-target`.
    SourceToTarget,
    /// `target-to-source`.
    TargetToSource,
    /// `bidirectional`.
    Bidirectional,
    /// `undirected`.
    Undirected,
}

/// A connection or navigation relationship, retaining its producer meaning.
/// An allocation has its own source/target shape and is never folded here.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RelationshipRecord {
    /// This relationship's own original declaration key.
    pub key: DeclarationKey,
    /// The declaring type and the position in its `relationships` array the
    /// reader read this from; `None` for a relationship that has no such
    /// array slot (a systems connection, or a record built in memory).
    pub declared_at: Option<DeclaredSlot>,
    /// The source end.
    pub source: RelationshipEnd,
    /// The target end.
    pub target: RelationshipEnd,
    /// The producer's `semantics.direction`.
    pub direction: RelationshipDirection,
    /// Whether this inline relationship is a composite ownership edge.
    /// Systems connections have no ownership declaration and are always false.
    pub(crate) composite: bool,
}

impl RelationshipRecord {
    /// Constructs a relationship record for downstream tests that need to
    /// assemble an in-memory package directly.
    #[cfg(feature = "test-support")]
    #[must_use]
    pub fn test_support(
        key: DeclarationKey,
        declared_at: Option<DeclaredSlot>,
        source: RelationshipEnd,
        target: RelationshipEnd,
        direction: RelationshipDirection,
        composite: bool,
    ) -> Self {
        Self {
            key,
            declared_at,
            source,
            target,
            direction,
            composite,
        }
    }
}

/// FR-152's Allocation candidate (`model-complete.md`:335,
/// `filament.model.systems.allocation/v1`): a source element (a Part, Port or
/// operation) and a target element (a Part), and nothing else. Allocation
/// compatibility has no other rule -- no multiplicity, no direction -- so
/// this record carries none; a caller that needs one is asking a question
/// this declaration kind has no answer to, not receiving a fabricated
/// default.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AllocationRecord {
    /// This allocation's own original declaration key.
    pub key: DeclarationKey,
    /// The source element's original declaration key.
    pub source_element: DeclarationKey,
    /// The target element's original declaration key.
    pub target_element: DeclarationKey,
}

/// FR-153's population declaration extent: `closed` or `open`. Object
/// closure holds exactly when a population's extent is `closed`
/// (FR-153:68); `open` is admission's own `incomplete_population`
/// unknown-closure case for object closure, distinct from
/// [`GeneralizationClosure`](crate::model::dispatch::GeneralizationClosure)'s
/// subtype closure.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Extent {
    /// The population's object closure holds.
    Closed,
    /// The population's object closure does not hold.
    Open,
}

/// An FR-153/FR-208:50 population declaration record: `{key, member_types,
/// extent, symmetric}`. Lists the population's declared member types and carries one
/// population-level `extent`; a member type carries no multiplicity of its
/// own here — the declared maximum `N` stays on the binding
/// ([`crate::model::population::admit_binding`]'s own `declared_maximum`
/// parameter).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PopulationRecord {
    /// This record's own original declaration key.
    pub key: DeclarationKey,
    /// The population's declared member types' original declaration keys.
    pub member_types: Vec<DeclarationKey>,
    /// The population's declared extent.
    pub extent: Extent,
    /// Whether the population is declared `symmetric` (FR-150): the identities
    /// of its objects are interchangeable in every clause that reads it.
    /// `false` when the declaration does not carry the marker.
    pub symmetric: bool,
}

/// A domain package's declared dimension, kept with its package identity so
/// timed checks can bind a package unit to the exact base `Time` node.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PackageDimensionRecord {
    /// The original FCD identity.
    pub key: DeclarationKey,
    /// The authored dimension name.
    pub name: String,
    /// Whether this is a base dimension (`terms` is empty).
    pub base: bool,
    /// A derived dimension's terms: each named dimension's original FCD
    /// identity and its exponent, in authored order.
    pub terms: Vec<(DeclarationKey, StorageBox<Integer>)>,
}

/// A domain package's unit edge, retained for owner-qualified time-unit
/// resolution. Coefficients remain in their canonical FCD spelling until S3
/// performs exact rational resolution.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PackageUnitRecord {
    /// The original FCD identity.
    pub key: DeclarationKey,
    /// The authored unit name.
    pub name: String,
    /// The original FCD identity of its dimension.
    pub dimension: DeclarationKey,
    /// The original FCD identity of its target, or `None` for the root.
    pub target: Option<DeclarationKey>,
    /// The exact edge scale spelling.
    pub scale: String,
    /// The exact edge offset spelling.
    pub offset: String,
}

/// A variant type's `enum` export (FR-056 "Variant types"): the type's
/// declaration, its artifact id as `name`, and its case names as the
/// unordered set `members`, kept in ascending UTF-8 byte order of the name so
/// the document's `variants` order changes no record. The export locus is the
/// type's original FCD origin.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EnumRecord {
    /// The variant type's own original declaration key; also the `enum`
    /// export key.
    pub key: DeclarationKey,
    /// The type's artifact id.
    pub name: String,
    /// The declared case names, ascending by UTF-8 bytes.
    pub members: Vec<String>,
}

/// One case of a variant type: the `variant` export (FR-056 "Variant types").
///
/// The record's [`key`](Self::key) is the case node's own declaration
/// identity (`ix://<package>/variant/<Name>-<value>`, FR-154's variant slot),
/// which is the declaration's key. The `variant` export is keyed instead by
/// [`export_key`](Self::export_key), the owner's identity and the declared
/// case name. The export locus is the case's original FCD origin.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct VariantRecord {
    /// The case node's own original declaration key.
    pub key: DeclarationKey,
    /// The owning variant type; also the owner `enum` export key.
    pub owner: DeclarationKey,
    /// The declared case name, compared as exact UTF-8 bytes.
    pub case: String,
    /// Its single resolved value payload, or `None` for a nullary member.
    pub payload_type: Option<ValueTypeRef>,
    /// The case's authored index among the selected document's `variants`.
    pub position: usize,
}

impl VariantRecord {
    /// The `variant` export key: the owner's declaration identity and the
    /// declared case name. Never the case node's minted identity.
    pub fn export_key(&self) -> (&DeclarationKey, &str) {
        (&self.owner, &self.case)
    }
}

/// One producer record, in the domain package's declared order.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum DomainPackageRecord {
    /// A variant type's `enum` export (FR-056 "Variant types").
    Enum(EnumRecord),
    /// One case of a variant type: a `variant` export.
    Variant(VariantRecord),
    /// An object type export.
    ObjectType(ObjectTypeRecord),
    /// A field member of an object type or record value type.
    FieldMember(FieldMemberRecord),
    /// A record value type (FR-208).
    RecordValueType(RecordValueTypeRecord),
    /// A tuple value type (FR-208).
    TupleValueType(TupleValueTypeRecord),
    /// One ordered position of a tuple value type (FR-208).
    TuplePosition(TuplePositionRecord),
    /// An event type (FR-208).
    EventType(EventTypeRecord),
    /// A state machine (FR-208).
    StateMachine(StateMachineRecord),
    /// A process type (FR-208).
    Process(ProcessRecord),
    /// An authored clause member (FR-208).
    Clause(ClauseRecord),
    /// An original namespace with no effective type (FR-208).
    Namespace(NamespaceRecord),
    /// An original persistence interface with no effective type (FR-208).
    PersistenceInterface(PersistenceInterfaceRecord),
    /// A scalar type export bound to a closed integer interval.
    ScalarType(ScalarTypeRecord),
    /// A package sequence type (FSpec FR-154).
    SequenceType(SequenceTypeRecord),
    /// A package option value type (FSpec FR-154).
    OptionType(OptionTypeRecord),
    /// A package map value type (FSpec FR-154).
    MapType(MapTypeRecord),
    /// A package alias of a clock or a unit (FCD #315).
    AliasType(AliasTypeRecord),
    /// A `min` or `max` constraint on clocks (FCD #315).
    ValueBound(ValueBoundRecord),
    /// An operation member of an object type.
    OperationMember(OperationMemberRecord),
    /// FCD FR-114 component (FR-152 Part candidate).
    Component(ComponentRecord),
    /// FCD FR-114 endpoint (FR-152 Port candidate).
    Endpoint(EndpointRecord),
    /// FCD FR-115 relationship (FR-152 Connection candidate, or a
    /// navigation-only relationship).
    Relationship(RelationshipRecord),
    /// FR-152 Allocation declaration.
    Allocation(AllocationRecord),
    /// FR-153 population declaration.
    Population(PopulationRecord),
}

impl DomainPackageRecord {
    /// This record's own original declaration key.
    pub fn key(&self) -> &DeclarationKey {
        match self {
            Self::Enum(record) => &record.key,
            Self::Variant(record) => &record.key,
            Self::ObjectType(record) => &record.key,
            Self::FieldMember(record) => &record.key,
            Self::RecordValueType(record) => &record.key,
            Self::TupleValueType(record) => &record.key,
            Self::TuplePosition(record) => &record.key,
            Self::EventType(record) => &record.key,
            Self::StateMachine(record) => &record.key,
            Self::Process(record) => &record.key,
            Self::Clause(record) => &record.key,
            Self::Namespace(record) => &record.key,
            Self::PersistenceInterface(record) => &record.key,
            Self::ScalarType(record) => &record.key,
            Self::SequenceType(record) => &record.key,
            Self::OptionType(record) => &record.key,
            Self::MapType(record) => &record.key,
            Self::AliasType(record) => &record.key,
            Self::ValueBound(record) => &record.key,
            Self::OperationMember(record) => &record.key,
            Self::Component(record) => &record.key,
            Self::Endpoint(record) => &record.key,
            Self::Relationship(record) => &record.key,
            Self::Allocation(record) => &record.key,
            Self::Population(record) => &record.key,
        }
    }
}

/// A domain package: a [`DomainPackageRef`] and its ordered records.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DomainPackage {
    /// This domain package's model selection.
    pub model_selection: DomainPackageRef,
    /// The domain package's records, in the producer's declared order.
    pub records: Vec<DomainPackageRecord>,
    /// Package-owned dimensions from the admitted FCD unit graph.
    pub dimensions: Vec<PackageDimensionRecord>,
    /// Package-owned units from the admitted FCD unit graph.
    pub units: Vec<PackageUnitRecord>,
    /// Declarations another package owns that this package's members name:
    /// a source package's field, parameter or result of a model-owned type
    /// (FR-569). Their definitions are not this package's records.
    pub foreign: BTreeSet<DeclarationKey>,
    /// Original intake provenance, separate from normalized identities.
    pub originals: BTreeMap<DeclarationKey, OriginalDeclaration>,
    /// FR-154 intake refusals retained until normalization has charged every
    /// declaration in the source package. Synthetic packages carry none.
    pub(crate) intake_refusals: Vec<ModelRefusal>,
    /// Source declaration count before a refusing node can be omitted from
    /// the partial typed records. `None` means use `records.len()`.
    pub(crate) declared_record_count: Option<usize>,
}

/// An original declaration's authored provenance. The FCD origin is
/// retained whole: generated origins have no source span, and source
/// origins retain their path and optional end coordinates unchanged.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OriginalDeclaration {
    /// The exact construct meaning for a type or population. Members carry
    /// no meaning id under FSpec FR-208.
    pub meaning: Option<String>,
    /// The original FCD origin object, without fabricated byte positions.
    pub origin: JsonValue,
    /// A member's declared name. Type and population nodes have none.
    pub member_name: Option<String>,
}

impl DomainPackage {
    /// A synthetic domain package over `records`, selected under
    /// `model_selection`. This constructor receives no source document and
    /// supplies no authored provenance. Intake callers use
    /// [`crate::model::intake::read_domain_package`] to retain it.
    pub fn new(model_selection: DomainPackageRef, records: Vec<DomainPackageRecord>) -> Self {
        Self {
            model_selection,
            records,
            dimensions: Vec::new(),
            units: Vec::new(),
            foreign: BTreeSet::new(),
            originals: BTreeMap::new(),
            intake_refusals: Vec::new(),
            declared_record_count: None,
        }
    }

    /// The original intake provenance of `key`, or none for a synthetic
    /// record that was constructed without a source document.
    pub fn original(&self, key: &DeclarationKey) -> Option<&OriginalDeclaration> {
        self.originals.get(key)
    }
}

/// The data slot of each authored tuple position; a Clock has no data slot.
pub fn tuple_data_projection(
    records: &[DomainPackageRecord],
    owner: &DeclarationKey,
) -> Vec<Option<usize>> {
    let by_key: BTreeMap<_, _> = records
        .iter()
        .map(|record| (record.key(), record))
        .collect();
    let mut positions: Vec<_> = records
        .iter()
        .filter_map(|record| match record {
            DomainPackageRecord::TuplePosition(position) if &position.owner == owner => {
                Some(position)
            }
            _ => None,
        })
        .collect();
    positions.sort_by_key(|position| position.ordinal);
    let mut data = 0;
    positions
        .into_iter()
        .map(|position| {
            if matches!(
                unaliased(&position.value_type, |key| by_key.get(key).copied()),
                Some((ValueTypeRef::Clock, 0))
            ) {
                None
            } else {
                let slot = data;
                data += 1;
                Some(slot)
            }
        })
        .collect()
}
