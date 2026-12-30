// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checked registry for family-owned leaves in an AOT result.
//!
//! Eval deliberately erases family cause types behind public semantic traits.
//! The registry is the inverse authority for those traits: both result
//! directions share the same checked definitions, and an unregistered family
//! or field schema fails closed.

use alloc::{boxed::Box, collections::BTreeMap, string::String, vec::Vec};

use filament_canonical::{Node, NodeRef, Sink, Writer};
use filament_exact::{Bounds, StorageBudget, StorageLease};
use filament_semantic_value::{
    catalog::{
        projection::{self, ProjectedFields},
        CatalogCode, CatalogCoded, UndefinedCoded, UndefinedReason, UndefinedRecord,
    },
    incomplete::IncompleteCoded,
    value_path::RuntimeValuePath,
};
use ix_trace_rs::implements;

use crate::identity_text::WireLimits;

impl filament_canonical::FixedShape for crate::runtime_value_path_wire::RuntimeValuePathWire {
    // The path's repeated member is a flat step list; schema nesting depth is fixed.
    const DEPTH: usize = 8;
}

/// A statically registered family result identity.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct FamilyResultDefinition {
    /// The result category.
    pub category: FamilyResultCategory,
    /// The exact public catalog identity. For undefined results, `code` is
    /// the `UndefinedCoded::catalog_code()` spelling and `cause` is the
    /// `UndefinedReason::as_str()` spelling.
    pub code: &'static str,
    /// The catalog cause, or undefined reason spelling.
    pub cause: &'static str,
    /// The producer prefix, when one is part of its public identity.
    pub prefix: Option<&'static str>,
    /// Exact catalog field names, in their registered order.
    pub fields: &'static [&'static str],
}

/// The public semantic family-result category.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FamilyResultCategory {
    /// A refusal.
    Refused,
    /// An undefined result.
    Undefined,
    /// A semantically incomplete result.
    Incomplete,
}

/// A validated set of family-result identities shared by the writer and reader.
#[derive(Clone, Copy, Debug)]
pub struct FamilyResultRegistry<'a> {
    definitions: &'a [FamilyResultDefinition],
}

impl<'a> FamilyResultRegistry<'a> {
    /// Validate one definition set for use by both sides of the result codec.
    pub fn new(definitions: &'a [FamilyResultDefinition]) -> Result<Self, FamilyRegistryError> {
        for (index, definition) in definitions.iter().enumerate() {
            if definition.code.is_empty() || definition.cause.is_empty() {
                return Err(FamilyRegistryError::EmptyIdentity);
            }
            if definition.category == FamilyResultCategory::Undefined
                && (undefined_reason(definition.cause).is_none()
                    || definition.code
                        != match definition.prefix {
                            Some(prefix) => {
                                // The definition is static. Validate the exact
                                // public spelling without allocating a second catalog.
                                if definition.code.len()
                                    == prefix.len() + 1 + definition.cause.len()
                                    && definition.code.starts_with(prefix)
                                    && definition.code.as_bytes().get(prefix.len()) == Some(&b'/')
                                    && &definition.code[prefix.len() + 1..] == definition.cause
                                {
                                    definition.code
                                } else {
                                    ""
                                }
                            }
                            None => definition.cause,
                        })
            {
                return Err(FamilyRegistryError::InvalidFields);
            }
            if definitions[..index].iter().any(|prior| {
                prior.category == definition.category
                    && prior.code == definition.code
                    && prior.cause == definition.cause
                    && prior.prefix == definition.prefix
            }) {
                return Err(FamilyRegistryError::DuplicateIdentity);
            }
            for (field_index, field) in definition.fields.iter().enumerate() {
                if field.is_empty() || definition.fields[..field_index].contains(field) {
                    return Err(FamilyRegistryError::InvalidFields);
                }
            }
        }
        Ok(Self { definitions })
    }

    /// The exact definitions used by the writer and reader.
    pub fn definitions(&self) -> &'a [FamilyResultDefinition] {
        self.definitions
    }

    fn find(
        &self,
        category: FamilyResultCategory,
        code: &str,
        cause: &str,
        prefix: Option<&str>,
    ) -> Option<&'a FamilyResultDefinition> {
        self.definitions.iter().find(|definition| {
            definition.category == category
                && definition.code == code
                && definition.cause == cause
                && definition.prefix == prefix
        })
    }
}

/// A malformed or ambiguous family-result registry.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
pub enum FamilyRegistryError {
    /// A registered catalog identity has an empty code or cause.
    #[error("family result identity is empty")]
    EmptyIdentity,
    /// The same category/code/cause was registered more than once.
    #[error("family result identity is duplicated")]
    DuplicateIdentity,
    /// A field name is empty or repeated in one definition.
    #[error("family result field set is invalid")]
    InvalidFields,
}

/// Owner for typed Eval family results over native PL-3.
///
/// Construct one instance from the exact family definitions admitted for the
/// call. Reuse that instance for the parent encoder and child decoder. Decoded
/// family causes preserve each public semantic view (identity, category,
/// fields, occurrence and value path) behind FSL-owned proxy types.
pub struct FamilyResultOwner<'a> {
    registry: FamilyResultRegistry<'a>,
    bounds: &'a Bounds,
    storage: &'a StorageBudget,
    types: &'a filament_semantic_value::declaration::TypeEnvironment,
}

/// The exact, location, and native failure leaves admitted by one runtime.
///
/// Implementations are constructed from the same checked type, identity,
/// invariant, and supplied-value definitions that produce the leaves. The
/// family-result registry is kept separate because its dynamic producer types
/// are erased behind semantic traits.
pub trait NativeResultLeafAuthorities {
    /// Resolve one registered invariant's exact wire identity.
    fn fault_identity(
        &self,
        stage: &str,
        invariant: &str,
    ) -> Option<filament_eval::result_wire::FaultIdentity>;

    /// Resolve a native operation spelling to its admitted static identity.
    fn operation_identity(&self, operation: &str) -> Option<&'static str> {
        let _ = operation;
        None
    }

    /// The checked expression locations admitted by this call's package.
    /// Decoders resolve wire locations only by matching this package-owned
    /// set. The empty default fails closed.
    fn expression_locations(&self) -> &[filament_semantic_value::location::ExpressionLocation] {
        &[]
    }

    /// Resolve catalog strings in an admission record to their static owners.
    fn admission_catalog_identity(
        &self,
        code: &str,
        cause: &str,
        prefix: Option<&str>,
    ) -> Option<CatalogCode> {
        let _ = (code, cause, prefix);
        None
    }

    /// Resolve a dynamic admission field spelling to its static source key.
    fn admission_field_identity(&self, field: &str) -> Option<&'static str> {
        let _ = field;
        None
    }
}

/// Immutable static names admitted by a native PL-3 result endpoint.
///
/// The codecs own each result leaf. This registry supplies only the stable
/// identities that the semantic types intentionally represent as `&'static
/// str`; one instance is shared by both directions of the codec.
pub struct StaticNativeResultLeafAuthorities<'a> {
    faults: &'a [filament_eval::result_wire::FaultIdentity],
    operations: &'a [&'static str],
    admission_catalogs: &'a [CatalogCode],
    admission_fields: &'a [&'static str],
    expression_locations: &'a [filament_semantic_value::location::ExpressionLocation],
}

/// A static result authority registry has an empty or ambiguous identity.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
pub enum NativeAuthorityRegistryError {
    /// A stage, invariant, operation, catalog identity or field is empty.
    #[error("native result authority identity is empty")]
    EmptyIdentity,
    /// A stage/invariant, operation, catalog or field was registered twice.
    #[error("native result authority identity is duplicated")]
    DuplicateIdentity,
    /// A fault field list contains an empty or repeated field.
    #[error("native result authority field set is invalid")]
    InvalidFields,
}

impl<'a> StaticNativeResultLeafAuthorities<'a> {
    /// Validate the identities that may be written and resolved by one result
    /// endpoint. The same value serves the encoder and child decoder.
    pub fn new(
        faults: &'a [filament_eval::result_wire::FaultIdentity],
        operations: &'a [&'static str],
        admission_catalogs: &'a [CatalogCode],
        admission_fields: &'a [&'static str],
    ) -> Result<Self, NativeAuthorityRegistryError> {
        for (index, fault) in faults.iter().enumerate() {
            if fault.stage.is_empty() || fault.invariant.is_empty() {
                return Err(NativeAuthorityRegistryError::EmptyIdentity);
            }
            if faults[..index]
                .iter()
                .any(|prior| prior.stage == fault.stage && prior.invariant == fault.invariant)
            {
                return Err(NativeAuthorityRegistryError::DuplicateIdentity);
            }
            for (field_index, field) in fault.fields.iter().enumerate() {
                if field.is_empty() {
                    return Err(NativeAuthorityRegistryError::EmptyIdentity);
                }
                if fault.fields[..field_index].contains(field) {
                    return Err(NativeAuthorityRegistryError::InvalidFields);
                }
            }
        }
        for (index, operation) in operations.iter().enumerate() {
            if operation.is_empty() {
                return Err(NativeAuthorityRegistryError::EmptyIdentity);
            }
            if operations[..index].contains(operation) {
                return Err(NativeAuthorityRegistryError::DuplicateIdentity);
            }
        }
        for (index, catalog) in admission_catalogs.iter().enumerate() {
            if catalog.code().is_empty() || catalog.cause().is_empty() {
                return Err(NativeAuthorityRegistryError::EmptyIdentity);
            }
            if admission_catalogs[..index].iter().any(|prior| {
                prior.code() == catalog.code()
                    && prior.cause() == catalog.cause()
                    && prior.prefix() == catalog.prefix()
            }) {
                return Err(NativeAuthorityRegistryError::DuplicateIdentity);
            }
        }
        for (index, field) in admission_fields.iter().enumerate() {
            if field.is_empty() {
                return Err(NativeAuthorityRegistryError::EmptyIdentity);
            }
            if admission_fields[..index].contains(field) {
                return Err(NativeAuthorityRegistryError::DuplicateIdentity);
            }
        }
        Ok(Self {
            faults,
            operations,
            admission_catalogs,
            admission_fields,
            expression_locations: &[],
        })
    }

    /// Validate static identities and bind the locations from the checked package.
    pub fn with_expression_locations(
        faults: &'a [filament_eval::result_wire::FaultIdentity],
        operations: &'a [&'static str],
        admission_catalogs: &'a [CatalogCode],
        admission_fields: &'a [&'static str],
        expression_locations: &'a [filament_semantic_value::location::ExpressionLocation],
    ) -> Result<Self, NativeAuthorityRegistryError> {
        let mut authorities = Self::new(faults, operations, admission_catalogs, admission_fields)?;
        authorities.expression_locations = expression_locations;
        Ok(authorities)
    }
}

impl NativeResultLeafAuthorities for StaticNativeResultLeafAuthorities<'_> {
    fn fault_identity(
        &self,
        stage: &str,
        invariant: &str,
    ) -> Option<filament_eval::result_wire::FaultIdentity> {
        self.faults
            .iter()
            .find(|fault| fault.stage == stage && fault.invariant == invariant)
            .map(|fault| filament_eval::result_wire::FaultIdentity {
                stage: fault.stage,
                invariant: fault.invariant,
                fields: fault.fields,
                kernel_cause: fault.kernel_cause,
            })
    }

    fn operation_identity(&self, operation: &str) -> Option<&'static str> {
        self.operations
            .iter()
            .copied()
            .find(|name| *name == operation)
    }

    fn expression_locations(&self) -> &[filament_semantic_value::location::ExpressionLocation] {
        self.expression_locations
    }

    fn admission_catalog_identity(
        &self,
        code: &str,
        cause: &str,
        prefix: Option<&str>,
    ) -> Option<CatalogCode> {
        self.admission_catalogs.iter().copied().find(|catalog| {
            catalog.code() == code && catalog.cause() == cause && catalog.prefix() == prefix
        })
    }

    fn admission_field_identity(&self, field: &str) -> Option<&'static str> {
        self.admission_fields
            .iter()
            .copied()
            .find(|identity| *identity == field)
    }
}

/// The single `ResultOwners` adapter shared by native call encoding and decoding.
pub struct NativeResultOwners<'a, L> {
    leaves: L,
    family: FamilyResultOwner<'a>,
}

impl<'a, L> NativeResultOwners<'a, L> {
    /// Bind one leaf authority set and one exact family registry.
    pub const fn new(leaves: L, family: FamilyResultOwner<'a>) -> Self {
        Self { leaves, family }
    }

    /// Borrow the admitted non-family leaf authorities.
    pub const fn leaves(&self) -> &L {
        &self.leaves
    }

    /// Borrow the exact family registry used by both codec directions.
    pub const fn family(&self) -> &FamilyResultOwner<'a> {
        &self.family
    }
}

impl<L: NativeResultLeafAuthorities>
    filament_eval::result_wire::ResultLeaf<filament_eval::FamilyResult>
    for NativeResultOwners<'_, L>
{
    fn write<S: Sink + ?Sized>(
        &self,
        value: &filament_eval::FamilyResult,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), filament_eval::result_wire::ResultWireError> {
        filament_eval::result_wire::ResultLeaf::write(&self.family, value, writer)
    }

    fn read(
        &self,
        value: NodeRef<'_>,
        scope: &mut filament_eval::result_wire::ResultReadScope<'_>,
    ) -> Result<filament_eval::FamilyResult, filament_eval::result_wire::ResultWireError> {
        filament_eval::result_wire::ResultLeaf::read(&self.family, value, scope)
    }
}

impl<L: NativeResultLeafAuthorities>
    filament_eval::result_wire::ResultLeaf<filament_eval::UnsupportedEntry>
    for NativeResultOwners<'_, L>
{
    fn write<S: Sink + ?Sized>(
        &self,
        value: &filament_eval::UnsupportedEntry,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), filament_eval::result_wire::ResultWireError> {
        filament_eval::result_wire::write_unsupported_entry(value, self, writer)
    }

    fn read(
        &self,
        value: NodeRef<'_>,
        scope: &mut filament_eval::result_wire::ResultReadScope<'_>,
    ) -> Result<filament_eval::UnsupportedEntry, filament_eval::result_wire::ResultWireError> {
        filament_eval::result_wire::read_unsupported_entry(value, self, scope)
    }
}

impl<L: NativeResultLeafAuthorities>
    filament_eval::result_wire::ResultLeaf<filament_eval::CallAdmissionFailure>
    for NativeResultOwners<'_, L>
{
    fn write<S: Sink + ?Sized>(
        &self,
        value: &filament_eval::CallAdmissionFailure,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), filament_eval::result_wire::ResultWireError> {
        writer.begin_array()?;
        let record = match value {
            filament_eval::CallAdmissionFailure::Refused(record) => {
                writer.string("refused")?;
                record
            }
            filament_eval::CallAdmissionFailure::Incomplete(record) => {
                writer.string("incomplete")?;
                record
            }
        };
        write_admission_record(record, self, writer)?;
        writer.end_array()?;
        Ok(())
    }

    fn read(
        &self,
        value: NodeRef<'_>,
        scope: &mut filament_eval::result_wire::ResultReadScope<'_>,
    ) -> Result<filament_eval::CallAdmissionFailure, filament_eval::result_wire::ResultWireError>
    {
        let [tag, record] = result_pair(value)?;
        let record = read_admission_record(record, self, scope)?;
        match node_text(tag)? {
            "refused" => Ok(filament_eval::CallAdmissionFailure::Refused(record)),
            "incomplete" => Ok(filament_eval::CallAdmissionFailure::Incomplete(record)),
            _ => Err(filament_eval::result_wire::ResultWireError::Invalid),
        }
    }
}

impl<L: NativeResultLeafAuthorities>
    filament_eval::result_wire::ResultLeaf<filament_semantic_value::declaration::EnvironmentFailure>
    for NativeResultOwners<'_, L>
{
    fn write<S: Sink + ?Sized>(
        &self,
        value: &filament_semantic_value::declaration::EnvironmentFailure,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), filament_eval::result_wire::ResultWireError> {
        use filament_semantic_value::declaration::EnvironmentFailure;
        writer.begin_array()?;
        match value {
            EnvironmentFailure::Limit(limit) => {
                if limit.actual() != u128::from(limit.configured_bound()) + 1 {
                    return Err(filament_eval::result_wire::ResultWireError::Invalid);
                }
                writer.string("limit")?;
                writer.begin_array()?;
                writer.string("ancestor-steps")?;
                writer.string(&limit.configured_bound().to_string())?;
                writer.string(&limit.actual().to_string())?;
                writer.end_array()?;
            }
            EnvironmentFailure::Refused(invalid) => {
                writer.string("refused")?;
                writer.begin_array()?;
                writer.string(&invalid.declaration)?;
                write_declaration_cause(&invalid.cause, self, writer)?;
                writer.end_array()?;
            }
        }
        writer.end_array()?;
        Ok(())
    }

    fn read(
        &self,
        value: NodeRef<'_>,
        scope: &mut filament_eval::result_wire::ResultReadScope<'_>,
    ) -> Result<
        filament_semantic_value::declaration::EnvironmentFailure,
        filament_eval::result_wire::ResultWireError,
    > {
        use filament_eval::result_wire::ResultWireError;
        use filament_semantic_value::declaration::{
            EnvironmentFailure, EnvironmentLimit, EnvironmentLimitKind, InvalidDeclaration,
        };
        let [tag, detail] = result_pair(value)?;
        match node_text(tag)? {
            "limit" => {
                let [kind, configured, actual] = result_fields(detail)?;
                let kind = match node_text(kind)? {
                    "ancestor-steps" => EnvironmentLimitKind::AncestorSteps,
                    _ => return Err(ResultWireError::Invalid),
                };
                let configured_bound = result_count(configured)?;
                let actual = result_u128(actual)?;
                if actual != u128::from(configured_bound) + 1 {
                    return Err(ResultWireError::Invalid);
                }
                Ok(EnvironmentFailure::Limit(EnvironmentLimit::new(
                    kind,
                    configured_bound,
                    actual,
                )))
            }
            "refused" => {
                let [declaration, cause] = result_pair(detail)?;
                Ok(EnvironmentFailure::Refused(InvalidDeclaration {
                    declaration: retain_text(scope, node_text(declaration)?)?,
                    cause: read_declaration_cause(cause, self, scope)?,
                }))
            }
            _ => Err(ResultWireError::Invalid),
        }
    }
}

impl<L: NativeResultLeafAuthorities>
    filament_eval::result_wire::ResultLeaf<filament_semantic_value::supplied_stop::SuppliedStop>
    for NativeResultOwners<'_, L>
{
    fn write<S: Sink + ?Sized>(
        &self,
        value: &filament_semantic_value::supplied_stop::SuppliedStop,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), filament_eval::result_wire::ResultWireError> {
        writer.begin_array()?;
        write_supplied_context(&value.context, writer)?;
        write_supplied_cause(&value.cause, self, writer)?;
        writer.end_array()?;
        Ok(())
    }

    fn read(
        &self,
        value: NodeRef<'_>,
        scope: &mut filament_eval::result_wire::ResultReadScope<'_>,
    ) -> Result<
        filament_semantic_value::supplied_stop::SuppliedStop,
        filament_eval::result_wire::ResultWireError,
    > {
        let [context, cause] = result_pair(value)?;
        Ok(filament_semantic_value::supplied_stop::SuppliedStop {
            context: read_supplied_context(context, scope)?,
            cause: read_supplied_cause(cause, scope)?,
        })
    }
}

impl<L: NativeResultLeafAuthorities>
    filament_eval::result_wire::ResultLeaf<
        filament_semantic_value::supplied_stop::UnsupportedHelperStop,
    > for NativeResultOwners<'_, L>
{
    fn write<S: Sink + ?Sized>(
        &self,
        value: &filament_semantic_value::supplied_stop::UnsupportedHelperStop,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), filament_eval::result_wire::ResultWireError> {
        writer.begin_array()?;
        write_supplied_context(&value.context, writer)?;
        writer.string(match value.family {
            filament_semantic_value::supplied_membership::UnsupportedHelperFamily::NumericDomain => {
                "numeric-domain"
            }
            filament_semantic_value::supplied_membership::UnsupportedHelperFamily::DecimalDomain => {
                "decimal-domain"
            }
            filament_semantic_value::supplied_membership::UnsupportedHelperFamily::UnionPayloadDescriptor => {
                "union-payload-descriptor"
            }
        })?;
        writer.end_array()?;
        Ok(())
    }

    fn read(
        &self,
        value: NodeRef<'_>,
        scope: &mut filament_eval::result_wire::ResultReadScope<'_>,
    ) -> Result<
        filament_semantic_value::supplied_stop::UnsupportedHelperStop,
        filament_eval::result_wire::ResultWireError,
    > {
        use filament_eval::result_wire::ResultWireError;
        use filament_semantic_value::supplied_membership::UnsupportedHelperFamily;
        let [context, family] = result_pair(value)?;
        let family = match node_text(family)? {
            "numeric-domain" => UnsupportedHelperFamily::NumericDomain,
            "decimal-domain" => UnsupportedHelperFamily::DecimalDomain,
            "union-payload-descriptor" => UnsupportedHelperFamily::UnionPayloadDescriptor,
            _ => return Err(ResultWireError::Invalid),
        };
        Ok(
            filament_semantic_value::supplied_stop::UnsupportedHelperStop {
                context: read_supplied_context(context, scope)?,
                family,
            },
        )
    }
}

impl<L: NativeResultLeafAuthorities>
    filament_eval::result_wire::ResultLeaf<filament_semantic_value::call::InputRefusal>
    for NativeResultOwners<'_, L>
{
    fn write<S: Sink + ?Sized>(
        &self,
        value: &filament_semantic_value::call::InputRefusal,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), filament_eval::result_wire::ResultWireError> {
        filament_eval::result_wire::write_input_refusal(value, writer)
    }

    fn read(
        &self,
        value: NodeRef<'_>,
        scope: &mut filament_eval::result_wire::ResultReadScope<'_>,
    ) -> Result<
        filament_semantic_value::call::InputRefusal,
        filament_eval::result_wire::ResultWireError,
    > {
        filament_eval::result_wire::read_input_refusal(value, scope)
    }
}

impl<L: NativeResultLeafAuthorities>
    filament_eval::result_wire::ResultLeaf<filament_semantic_value::loss::ValueLoss>
    for NativeResultOwners<'_, L>
{
    fn write<S: Sink + ?Sized>(
        &self,
        value: &filament_semantic_value::loss::ValueLoss,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), filament_eval::result_wire::ResultWireError> {
        filament_eval::result_wire::write_value_loss(value, writer, |loss, writer| {
            let object = filament_exact::native_result_wire::encode_decimal_loss(
                loss,
                self.family.bounds,
                self.family.storage,
            )
            .map_err(exact_result_wire_error)?;
            write_exact_object(&object, self.family.bounds, writer)
        })
    }

    fn read(
        &self,
        value: NodeRef<'_>,
        scope: &mut filament_eval::result_wire::ResultReadScope<'_>,
    ) -> Result<filament_semantic_value::loss::ValueLoss, filament_eval::result_wire::ResultWireError>
    {
        filament_eval::result_wire::read_value_loss(value, scope, |node, scope| {
            let text = canonical_text(node, scope)?;
            filament_exact::native_result_wire::decode_decimal_loss(
                &text,
                scope.bounds(),
                scope.storage(),
            )
            .map_err(exact_result_wire_error)
        })
    }
}

impl<L: NativeResultLeafAuthorities> filament_eval::result_wire::ResultLeaf<filament_exact::NodeKey>
    for NativeResultOwners<'_, L>
{
    fn write<S: Sink + ?Sized>(
        &self,
        value: &filament_exact::NodeKey,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), filament_eval::result_wire::ResultWireError> {
        let spelling = crate::identity_text::node_text(
            value,
            &WireLimits::new(self.family.bounds, self.family.storage),
        )
        .map_err(|stop| filament_eval::result_wire::ResultWireError::Stopped(stop))?;
        writer.string(&spelling)?;
        Ok(())
    }

    fn read(
        &self,
        value: NodeRef<'_>,
        scope: &mut filament_eval::result_wire::ResultReadScope<'_>,
    ) -> Result<filament_exact::NodeKey, filament_eval::result_wire::ResultWireError> {
        let spelling = node_text(value)?;
        crate::identity_text::node_from_text(
            spelling,
            &WireLimits::new(scope.bounds(), scope.storage()),
        )
        .map_err(filament_eval::result_wire::ResultWireError::Stopped)?
        .ok_or(filament_eval::result_wire::ResultWireError::Invalid)
    }
}

impl<L: NativeResultLeafAuthorities>
    filament_eval::result_wire::ResultLeaf<filament_exact::Location> for NativeResultOwners<'_, L>
{
    fn write<S: Sink + ?Sized>(
        &self,
        value: &filament_exact::Location,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), filament_eval::result_wire::ResultWireError> {
        let limits = WireLimits::new(self.family.bounds, self.family.storage);
        let node = crate::identity_text::node_text(value.node(), &limits)
            .map_err(filament_eval::result_wire::ResultWireError::Stopped)?;
        writer.begin_array()?;
        writer.string(&node)?;
        writer.string(value.occurrence().role().as_str())?;
        writer.string(&value.occurrence().ordinal().to_string())?;
        writer.end_array()?;
        Ok(())
    }

    fn read(
        &self,
        value: NodeRef<'_>,
        scope: &mut filament_eval::result_wire::ResultReadScope<'_>,
    ) -> Result<filament_exact::Location, filament_eval::result_wire::ResultWireError> {
        let [node, role, ordinal] = result_fields(value)?;
        let limits = WireLimits::new(scope.bounds(), scope.storage());
        let node = crate::identity_text::node_from_text(node_text(node)?, &limits)
            .map_err(filament_eval::result_wire::ResultWireError::Stopped)?
            .ok_or(filament_eval::result_wire::ResultWireError::Invalid)?;
        let role = filament_exact::Role::construct(
            result_text(role)?.into(),
            limits.bounds,
            limits.storage,
        )
        .map_err(filament_eval::result_wire::ResultWireError::Stopped)?;
        let ordinal = result_count(ordinal)?;
        let occurrence =
            filament_exact::Origin::construct(role, ordinal, limits.bounds, limits.storage)
                .map_err(filament_eval::result_wire::ResultWireError::Stopped)?;
        filament_exact::Location::construct(node, occurrence, limits.bounds, limits.storage)
            .map_err(filament_eval::result_wire::ResultWireError::Stopped)
    }
}

impl<L: NativeResultLeafAuthorities>
    filament_eval::result_wire::ResultLeaf<filament_semantic_value::location::ExpressionLocation>
    for NativeResultOwners<'_, L>
{
    fn write<S: Sink + ?Sized>(
        &self,
        value: &filament_semantic_value::location::ExpressionLocation,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), filament_eval::result_wire::ResultWireError> {
        let wire = crate::expression_location_wire::ExpressionLocationWire::of(value);
        writer.serialize(&wire)?;
        Ok(())
    }

    fn read(
        &self,
        value: NodeRef<'_>,
        scope: &mut filament_eval::result_wire::ResultReadScope<'_>,
    ) -> Result<
        filament_semantic_value::location::ExpressionLocation,
        filament_eval::result_wire::ResultWireError,
    > {
        let mut checked = None;
        for candidate in self.leaves.expression_locations() {
            if crate::expression_location_wire::ExpressionLocationWire::matches_checked_node(
                value,
                candidate,
                scope.bounds(),
            )
            .map_err(filament_eval::result_wire::ResultWireError::Stopped)?
            {
                checked = Some(candidate);
                break;
            }
        }
        let checked =
            checked.ok_or(filament_eval::result_wire::ResultWireError::UnsupportedOwner)?;
        let retained_bytes = expression_location_owner_bytes(checked)?;
        scope.retain_bytes(retained_bytes)?;
        checked.try_clone().map_err(|_| {
            filament_eval::result_wire::ResultWireError::Stopped(filament_exact::Stop::Physical(
                filament_exact::PhysicalStop::Allocation {
                    requested_bytes: retained_bytes,
                },
            ))
        })
    }
}

fn expression_location_owner_bytes(
    location: &filament_semantic_value::location::ExpressionLocation,
) -> Result<usize, filament_eval::result_wire::ResultWireError> {
    use filament_semantic_value::location::ExpressionOwner;

    let text_bytes = match &location.origin {
        ExpressionOwner::Body { function, .. } | ExpressionOwner::Measure { function, .. } => {
            function.len()
        }
        ExpressionOwner::Expression | ExpressionOwner::ProtocolAttempt { .. } => 0,
        ExpressionOwner::TypeDeclaration { name } => name.len(),
        ExpressionOwner::StateClause { clause, .. } => clause.len(),
        ExpressionOwner::ModelOperationClause { operation, .. } => operation.len(),
    };
    text_bytes
        .checked_add(core::mem::size_of::<ExpressionOwner>())
        .ok_or(filament_eval::result_wire::ResultWireError::Invalid)
}

#[derive(serde::Deserialize, serde::Serialize)]
#[serde(deny_unknown_fields)]
struct StopLocationWire {
    node: String,
    role: String,
    ordinal: String,
}

impl<L: NativeResultLeafAuthorities>
    filament_eval::result_wire::ResultLeaf<filament_exact::StopRecord>
    for NativeResultOwners<'_, L>
{
    fn write<S: Sink + ?Sized>(
        &self,
        value: &filament_exact::StopRecord,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), filament_eval::result_wire::ResultWireError> {
        let limits = WireLimits::new(self.family.bounds, self.family.storage);
        write_stop_record(value, &limits, writer)
    }

    fn read(
        &self,
        value: NodeRef<'_>,
        scope: &mut filament_eval::result_wire::ResultReadScope<'_>,
    ) -> Result<filament_exact::StopRecord, filament_eval::result_wire::ResultWireError> {
        scope.retain_bytes(stop_record_metadata_bytes(value)?)?;
        let json = canonical_text(value, scope)?;
        let mut deserializer = serde_json::Deserializer::from_str(&json);
        let record = filament_exact::DecodedStopRecord::<StopLocationWire>::decode(
            &mut deserializer,
            crate::stop_record::portable_setting,
            crate::stop_record::engine_position,
        )
        .map_err(|_| filament_eval::result_wire::ResultWireError::Invalid)?;
        record.try_into_native(|location| resolve_stop_location(location, scope))
    }
}

#[implements("FR-1059-AC-3", "FR-1059-AC-4")]
fn write_stop_record<S: Sink + ?Sized>(
    record: &filament_exact::StopRecord,
    limits: &WireLimits<'_>,
    writer: &mut Writer<'_, S>,
) -> Result<(), filament_eval::result_wire::ResultWireError> {
    use filament_exact::Needed;

    limits.bounds.poll()?;
    writer.begin_object()?;
    writer.name("bound")?;
    write_optional_u64(record.bound, writer)?;
    writer.name("call_stack")?;
    if record.call_stack.is_empty() {
        writer.null()?;
    } else {
        writer.begin_array()?;
        for frame in &record.call_stack {
            limits.bounds.poll()?;
            writer.begin_object()?;
            writer.name("callee")?;
            writer.string(&frame.callee)?;
            writer.name("location")?;
            match &frame.location {
                Some(location) => write_stop_location(location, limits, writer)?,
                None => writer.null()?,
            }
            writer.end_object()?;
        }
        writer.end_array()?;
    }
    writer.name("cause")?;
    writer.string(record.cause.as_str())?;
    writer.name("location")?;
    match &record.location {
        Some(location) => write_stop_location(location, limits, writer)?,
        None => writer.null()?,
    }
    writer.name("needed")?;
    match record.needed {
        Some(needed) => {
            writer.begin_object()?;
            let (kind, amount) = match needed.amount {
                Needed::Exact(amount) => ("exact", Some(amount)),
                Needed::AtLeast(amount) => ("at-least", Some(amount)),
                Needed::Unrepresentable => ("unrepresentable", None),
            };
            writer.name("amount")?;
            write_optional_u64(amount, writer)?;
            writer.name("kind")?;
            writer.string(kind)?;
            writer.name("unit")?;
            writer.string(needed.unit.as_str())?;
            writer.end_object()?;
        }
        None => writer.null()?,
    }
    writer.name("position")?;
    match record.position {
        Some(position) => {
            writer.begin_object()?;
            writer.name("index")?;
            write_u64_string(position.index, writer)?;
            writer.name("kind")?;
            writer.string(position.kind)?;
            writer.end_object()?;
        }
        None => writer.null()?,
    }
    writer.name("setting")?;
    match record.setting {
        Some(setting) => writer.string(setting)?,
        None => writer.null()?,
    }
    if let Some(steps) = record.steps {
        writer.name("steps")?;
        write_u64_string(steps, writer)?;
    }
    writer.end_object()?;
    Ok(())
}

fn write_stop_location<S: Sink + ?Sized>(
    location: &filament_exact::Location,
    limits: &WireLimits<'_>,
    writer: &mut Writer<'_, S>,
) -> Result<(), filament_eval::result_wire::ResultWireError> {
    limits.bounds.poll()?;
    let node =
        filament_exact::node_wire::node_key_to_text(location.node(), limits.bounds, limits.storage)
            .map_err(filament_eval::result_wire::ResultWireError::Stopped)?;
    writer.begin_object()?;
    writer.name("node")?;
    writer.string(node.as_str())?;
    writer.name("ordinal")?;
    write_u64_string(location.occurrence().ordinal(), writer)?;
    writer.name("role")?;
    writer.string(location.occurrence().role().as_str())?;
    writer.end_object()?;
    Ok(())
}

fn write_optional_u64<S: Sink + ?Sized>(
    value: Option<u64>,
    writer: &mut Writer<'_, S>,
) -> Result<(), filament_eval::result_wire::ResultWireError> {
    match value {
        Some(value) => write_u64_string(value, writer),
        None => {
            writer.null()?;
            Ok(())
        }
    }
}

fn write_u64_string<S: Sink + ?Sized>(
    value: u64,
    writer: &mut Writer<'_, S>,
) -> Result<(), filament_eval::result_wire::ResultWireError> {
    let mut bytes = [0_u8; 20];
    let mut index = bytes.len();
    let mut remaining = value;
    loop {
        index -= 1;
        bytes[index] = b'0' + (remaining % 10) as u8;
        remaining /= 10;
        if remaining == 0 {
            break;
        }
    }
    let text = core::str::from_utf8(&bytes[index..])
        .map_err(|_| filament_eval::result_wire::ResultWireError::Invalid)?;
    writer.string(text)?;
    Ok(())
}

fn stop_record_metadata_bytes(
    value: NodeRef<'_>,
) -> Result<usize, filament_eval::result_wire::ResultWireError> {
    let Some(frames) = value.get("call_stack") else {
        return Ok(0);
    };
    let Node::Array(frames) = frames.node() else {
        if matches!(frames.node(), Node::Null) {
            return Ok(0);
        }
        return Err(filament_eval::result_wire::ResultWireError::Invalid);
    };
    let mut bytes = 0_usize;
    for frame in frames {
        let Some(callee) = frame.get("callee") else {
            return Err(filament_eval::result_wire::ResultWireError::Invalid);
        };
        let callee_bytes = match callee.node() {
            Node::String(text) => text.len(),
            Node::Null => 0,
            _ => return Err(filament_eval::result_wire::ResultWireError::Invalid),
        };
        bytes = bytes
            .checked_add(core::mem::size_of::<filament_exact::CallFrame>())
            .and_then(|total| total.checked_add(callee_bytes))
            .ok_or(filament_eval::result_wire::ResultWireError::Invalid)?;
    }
    Ok(bytes)
}

fn resolve_stop_location(
    location: StopLocationWire,
    scope: &mut filament_eval::result_wire::ResultReadScope<'_>,
) -> Result<filament_exact::Location, filament_eval::result_wire::ResultWireError> {
    let limits = WireLimits::new(scope.bounds(), scope.storage());
    let node = crate::identity_text::node_from_text(&location.node, &limits)
        .map_err(filament_eval::result_wire::ResultWireError::Stopped)?
        .ok_or(filament_eval::result_wire::ResultWireError::Invalid)?;
    let role = filament_exact::Role::construct(location.role, limits.bounds, limits.storage)
        .map_err(filament_eval::result_wire::ResultWireError::Stopped)?;
    let ordinal = location
        .ordinal
        .parse::<u64>()
        .map_err(|_| filament_eval::result_wire::ResultWireError::Invalid)?;
    let origin = filament_exact::Origin::construct(role, ordinal, limits.bounds, limits.storage)
        .map_err(filament_eval::result_wire::ResultWireError::Stopped)?;
    filament_exact::Location::construct(node, origin, limits.bounds, limits.storage)
        .map_err(filament_eval::result_wire::ResultWireError::Stopped)
}

impl<L: NativeResultLeafAuthorities> filament_eval::result_wire::ResultLeaf<filament_exact::Value>
    for NativeResultOwners<'_, L>
{
    fn write<S: Sink + ?Sized>(
        &self,
        value: &filament_exact::Value,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), filament_eval::result_wire::ResultWireError> {
        let limits = WireLimits::new(self.family.bounds, self.family.storage);
        crate::value_wire::write_element(value, &limits, writer).map_err(value_wire_error)
    }

    fn read(
        &self,
        value: NodeRef<'_>,
        scope: &mut filament_eval::result_wire::ResultReadScope<'_>,
    ) -> Result<filament_exact::Value, filament_eval::result_wire::ResultWireError> {
        crate::value_wire::decode_element(
            value,
            crate::value_wire::ValueWireContext::new(
                self.family.types,
                WireLimits::new(scope.bounds(), scope.storage()),
            ),
        )
        .map_err(value_wire_error)
    }
}

impl<L: NativeResultLeafAuthorities>
    filament_eval::result_wire::ResultLeaf<filament_exact::ValueType>
    for NativeResultOwners<'_, L>
{
    fn write<S: Sink + ?Sized>(
        &self,
        value: &filament_exact::ValueType,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), filament_eval::result_wire::ResultWireError> {
        let limits = WireLimits::new(self.family.bounds, self.family.storage);
        crate::value_wire::write_type_element(value, &limits, writer).map_err(value_wire_error)
    }

    fn read(
        &self,
        value: NodeRef<'_>,
        scope: &mut filament_eval::result_wire::ResultReadScope<'_>,
    ) -> Result<filament_exact::ValueType, filament_eval::result_wire::ResultWireError> {
        crate::value_wire::decode_type_element(
            value,
            crate::value_wire::ValueWireContext::new(
                self.family.types,
                WireLimits::new(scope.bounds(), scope.storage()),
            ),
        )
        .map_err(value_wire_error)
    }
}

impl<L: NativeResultLeafAuthorities> filament_eval::result_wire::ResultLeaf<filament_exact::Stop>
    for NativeResultOwners<'_, L>
{
    fn write<S: Sink + ?Sized>(
        &self,
        value: &filament_exact::Stop,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), filament_eval::result_wire::ResultWireError> {
        let object = filament_exact::native_result_wire::encode_stop(
            value,
            self.family.bounds,
            self.family.storage,
        )
        .map_err(exact_result_wire_error)?;
        write_exact_object(&object, self.family.bounds, writer)
    }

    fn read(
        &self,
        value: NodeRef<'_>,
        scope: &mut filament_eval::result_wire::ResultReadScope<'_>,
    ) -> Result<filament_exact::Stop, filament_eval::result_wire::ResultWireError> {
        let text = canonical_text(value, scope)?;
        filament_exact::native_result_wire::decode_stop(&text, scope.bounds(), scope.storage())
            .map_err(exact_result_wire_error)
    }
}

impl<L: NativeResultLeafAuthorities>
    filament_eval::result_wire::ResultLeaf<filament_exact::CheckedInvariantCause>
    for NativeResultOwners<'_, L>
{
    fn write<S: Sink + ?Sized>(
        &self,
        value: &filament_exact::CheckedInvariantCause,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), filament_eval::result_wire::ResultWireError> {
        let object = filament_exact::native_result_wire::encode_checked_invariant_cause(
            *value,
            self.family.bounds,
            self.family.storage,
        )
        .map_err(exact_result_wire_error)?;
        write_exact_object(&object, self.family.bounds, writer)
    }

    fn read(
        &self,
        value: NodeRef<'_>,
        scope: &mut filament_eval::result_wire::ResultReadScope<'_>,
    ) -> Result<filament_exact::CheckedInvariantCause, filament_eval::result_wire::ResultWireError>
    {
        let text = canonical_text(value, scope)?;
        filament_exact::native_result_wire::decode_checked_invariant_cause(
            &text,
            scope.bounds(),
            scope.storage(),
        )
        .map_err(exact_result_wire_error)
    }
}

fn exact_result_wire_error(
    error: filament_exact::native_result_wire::NativeResultWireError,
) -> filament_eval::result_wire::ResultWireError {
    use filament_exact::native_result_wire::NativeResultWireError;
    match error {
        NativeResultWireError::Invalid => filament_eval::result_wire::ResultWireError::Invalid,
        NativeResultWireError::Stopped(stop) => {
            filament_eval::result_wire::ResultWireError::Stopped(stop)
        }
    }
}

fn write_json_text<S: Sink + ?Sized>(
    json: &str,
    bounds: &Bounds,
    writer: &mut Writer<'_, S>,
) -> Result<(), filament_eval::result_wire::ResultWireError> {
    bounds.poll()?;
    let document =
        filament_canonical::read(json.as_bytes(), filament_exact::length_amount(json.len()))
            .map_err(|_| filament_eval::result_wire::ResultWireError::Invalid)?;
    use filament_canonical::Encode;
    document.root().encode_into(writer)?;
    Ok(())
}

fn write_exact_object<S: Sink + ?Sized>(
    object: &filament_exact::JsonObject,
    bounds: &Bounds,
    writer: &mut Writer<'_, S>,
) -> Result<(), filament_eval::result_wire::ResultWireError> {
    bounds.poll()?;
    write_json_text(object.canonical_text(), bounds, writer)
}

struct CanonicalText {
    text: String,
    _scratch: StorageLease,
}

impl core::ops::Deref for CanonicalText {
    type Target = str;

    fn deref(&self) -> &Self::Target {
        &self.text
    }
}

fn canonical_text(
    value: NodeRef<'_>,
    scope: &mut filament_eval::result_wire::ResultReadScope<'_>,
) -> Result<CanonicalText, filament_eval::result_wire::ResultWireError> {
    struct Counter(usize);
    impl Sink for Counter {
        fn write_bytes(&mut self, bytes: &[u8]) -> Result<(), filament_canonical::Error> {
            self.0 =
                self.0
                    .checked_add(bytes.len())
                    .ok_or(filament_canonical::Error::Allocation {
                        requested: bytes.len(),
                    })?;
            Ok(())
        }
    }

    let mut counter = Counter(0);
    filament_canonical::encode(
        &mut counter,
        &value,
        filament_canonical::Limits::new(u64::MAX),
    )?;
    let scratch = scope
        .storage()
        .reserve(filament_exact::length_amount(counter.0))?;
    let mut bytes = Vec::new();
    bytes.try_reserve_exact(counter.0).map_err(|_| {
        filament_eval::result_wire::ResultWireError::Stopped(filament_exact::Stop::Physical(
            filament_exact::PhysicalStop::Allocation {
                requested_bytes: counter.0,
            },
        ))
    })?;
    filament_canonical::encode(
        &mut bytes,
        &value,
        filament_canonical::Limits::new(filament_exact::length_amount(counter.0)),
    )?;
    let text = String::from_utf8(bytes)
        .map_err(|_| filament_eval::result_wire::ResultWireError::Invalid)?;
    Ok(CanonicalText {
        text,
        _scratch: scratch,
    })
}

impl<L: NativeResultLeafAuthorities> filament_eval::result_wire::ResultOwners
    for NativeResultOwners<'_, L>
{
    fn fault_identity(
        &self,
        stage: &str,
        invariant: &str,
    ) -> Option<filament_eval::result_wire::FaultIdentity> {
        self.leaves.fault_identity(stage, invariant)
    }

    fn operation_identity(&self, operation: &str) -> Option<&'static str> {
        self.leaves.operation_identity(operation)
    }
}

impl<'a> FamilyResultOwner<'a> {
    /// Bind one checked family registry to the call's wire authority.
    pub const fn new(
        registry: FamilyResultRegistry<'a>,
        bounds: &'a Bounds,
        storage: &'a StorageBudget,
        types: &'a filament_semantic_value::declaration::TypeEnvironment,
    ) -> Self {
        Self {
            registry,
            bounds,
            storage,
            types,
        }
    }

    /// The registry shared by both result directions.
    pub const fn registry(&self) -> FamilyResultRegistry<'a> {
        self.registry
    }

    fn registered(
        &self,
        category: FamilyResultCategory,
        code: &str,
        cause: &str,
        prefix: Option<&str>,
    ) -> Result<&FamilyResultDefinition, filament_eval::result_wire::ResultWireError> {
        self.registry
            .find(category, code, cause, prefix)
            .ok_or(filament_eval::result_wire::ResultWireError::UnsupportedOwner)
    }
}

#[derive(Debug)]
struct WireRefusal {
    code: CatalogCode,
    fields: Vec<(&'static str, String)>,
}

impl CatalogCoded for WireRefusal {
    fn catalog_code(&self) -> CatalogCode {
        self.code
    }

    fn catalog_fields(&self) -> Option<BTreeMap<&'static str, String>> {
        Some(
            self.fields
                .iter()
                .map(|(name, value)| (*name, value.clone()))
                .collect(),
        )
    }

    fn project_catalog_fields(
        &self,
        output: &mut projection::FieldFormatter<'_>,
    ) -> Result<Option<()>, projection::ProjectionFailure> {
        for (name, value) in &self.fields {
            output.text(name, value)?;
        }
        Ok(Some(()))
    }
}

#[derive(Debug)]
struct WireUndefined {
    reason: UndefinedReason,
    fields: Vec<(&'static str, String)>,
    prefix: Option<&'static str>,
}

impl UndefinedCoded for WireUndefined {
    fn undefined_record(&self) -> UndefinedRecord {
        UndefinedRecord {
            reason: self.reason,
            fields: self
                .fields
                .iter()
                .map(|(name, value)| (*name, value.clone()))
                .collect(),
        }
    }

    fn catalog_prefix(&self) -> Option<&'static str> {
        self.prefix
    }

    fn project_undefined_record(
        &self,
        output: &mut projection::FieldFormatter<'_>,
    ) -> Result<UndefinedReason, projection::ProjectionFailure> {
        for (name, value) in &self.fields {
            output.text(name, value)?;
        }
        Ok(self.reason)
    }
}

#[derive(Debug)]
struct WireIncomplete {
    code: CatalogCode,
    fields: Vec<(&'static str, String)>,
    fields_available: bool,
    occurrence_index: Option<usize>,
    value_path: Option<RuntimeValuePath>,
    _path_storage: Option<StorageLease>,
}

impl IncompleteCoded for WireIncomplete {
    fn catalog_code(&self) -> CatalogCode {
        self.code
    }

    fn value_path(&self) -> Option<&RuntimeValuePath> {
        self.value_path.as_ref()
    }

    fn occurrence_index(&self) -> Option<usize> {
        self.occurrence_index
    }

    fn project_incomplete_fields(
        &self,
        output: &mut projection::FieldFormatter<'_>,
    ) -> Result<Option<()>, projection::ProjectionFailure> {
        for (name, value) in &self.fields {
            output.text(name, value)?;
        }
        Ok(self.fields_available.then_some(()))
    }
}

impl filament_eval::result_wire::ResultLeaf<filament_eval::FamilyResult> for FamilyResultOwner<'_> {
    fn write<S: Sink + ?Sized>(
        &self,
        value: &filament_eval::FamilyResult,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), filament_eval::result_wire::ResultWireError> {
        let mut leases = Vec::<StorageLease>::new();
        let (category, definition, fields, extra) = match value {
            filament_eval::FamilyResult::Refused(cause) => {
                let code = cause.catalog_code();
                let definition = self.registered(
                    FamilyResultCategory::Refused,
                    code.code(),
                    code.cause(),
                    code.prefix(),
                )?;
                let projected = project_fields(definition, || {
                    projection::catalog_fields(
                        cause.as_ref(),
                        self.bounds,
                        self.storage,
                        &mut |bytes| retain_projection_bytes(bytes, &mut leases, self.storage),
                    )
                })?;
                (
                    FamilyResultCategory::Refused,
                    definition,
                    FamilyFields::Projected(projected),
                    FamilyExtra::None,
                )
            }
            filament_eval::FamilyResult::Undefined(cause) => {
                // The controlled projection owns the reason identity. Calling
                // catalog_code here may allocate before the result lease is held.
                let record = projection::undefined_record(
                    cause.as_ref(),
                    self.bounds,
                    self.storage,
                    &mut |bytes| retain_projection_bytes(bytes, &mut leases, self.storage),
                )
                .map_err(projection_error)?
                .map_err(|_| filament_eval::result_wire::ResultWireError::UnsupportedOwner)?;
                let reason = record.reason;
                let definition = self
                    .registry
                    .definitions
                    .iter()
                    .find(|definition| {
                        definition.category == FamilyResultCategory::Undefined
                            && definition.cause == reason.as_str()
                            && definition.prefix == cause.catalog_prefix()
                    })
                    .ok_or(filament_eval::result_wire::ResultWireError::UnsupportedOwner)?;
                if !registered_undefined_code(definition, reason) {
                    return Err(filament_eval::result_wire::ResultWireError::UnsupportedOwner);
                }
                let fields = record.fields;
                if fields.len() != definition.fields.len()
                    || definition
                        .fields
                        .iter()
                        .any(|name| fields.get(name).is_none())
                {
                    return Err(filament_eval::result_wire::ResultWireError::Invalid);
                }
                (
                    FamilyResultCategory::Undefined,
                    definition,
                    FamilyFields::Projected(fields),
                    FamilyExtra::Undefined(reason),
                )
            }
            filament_eval::FamilyResult::Incomplete(cause) => {
                let code = cause.catalog_code();
                let definition = self.registered(
                    FamilyResultCategory::Incomplete,
                    code.code(),
                    code.cause(),
                    code.prefix(),
                )?;
                let (projected, fields_available) = project_incomplete_fields(definition, || {
                    projection::incomplete_fields(
                        cause.as_ref(),
                        self.bounds,
                        self.storage,
                        &mut |bytes| retain_projection_bytes(bytes, &mut leases, self.storage),
                    )
                })?;
                let path = cause
                    .value_path()
                    .map(|path| {
                        crate::runtime_value_path_wire::RuntimeValuePathWire::project(
                            path,
                            &WireLimits::new(self.bounds, self.storage),
                            &mut |bytes| retain_projection_bytes(bytes, &mut leases, self.storage),
                        )
                        .map_err(|error| match error {
                            crate::runtime_value_path_wire::PathProjectionError::Admission(
                                stop,
                            ) => filament_eval::result_wire::ResultWireError::Stopped(stop),
                            crate::runtime_value_path_wire::PathProjectionError::Wire(error) => {
                                value_wire_error(error)
                            }
                        })
                    })
                    .transpose()?;
                (
                    FamilyResultCategory::Incomplete,
                    definition,
                    FamilyFields::Projected(projected),
                    FamilyExtra::Incomplete(fields_available, cause.occurrence_index(), path),
                )
            }
        };

        writer.begin_array()?;
        writer.string(category.as_str())?;
        writer.string(definition.code)?;
        writer.string(definition.cause)?;
        match definition.prefix {
            Some(prefix) => writer.string(prefix)?,
            None => writer.null()?,
        }
        match &fields {
            FamilyFields::Projected(fields) => write_fields(fields.iter(), definition, writer)?,
        }
        match extra {
            FamilyExtra::None => writer.null()?,
            FamilyExtra::Undefined(reason) => writer.string(reason.as_str())?,
            FamilyExtra::Incomplete(fields_available, index, path) => {
                writer.begin_array()?;
                writer.bool(fields_available)?;
                write_optional_index(index, writer)?;
                if let Some(path) = path {
                    path.write_canonical(writer, self.bounds, self.storage)
                        .map_err(value_wire_error)?;
                } else {
                    writer.null()?;
                }
                writer.end_array()?;
            }
        }
        writer.end_array()?;
        Ok(())
    }

    fn read(
        &self,
        value: NodeRef<'_>,
        scope: &mut filament_eval::result_wire::ResultReadScope<'_>,
    ) -> Result<filament_eval::FamilyResult, filament_eval::result_wire::ResultWireError> {
        use filament_eval::result_wire::ResultWireError;
        let Node::Array(mut members) = value.node() else {
            return Err(ResultWireError::Invalid);
        };
        let (
            Some(category),
            Some(code),
            Some(cause),
            Some(prefix),
            Some(fields),
            Some(extra),
            None,
        ) = (
            members.next(),
            members.next(),
            members.next(),
            members.next(),
            members.next(),
            members.next(),
            members.next(),
        )
        else {
            return Err(ResultWireError::Invalid);
        };
        let category = FamilyResultCategory::parse(node_text(category)?)?;
        let code = node_text(code)?;
        let cause = node_text(cause)?;
        let prefix = match prefix.node() {
            Node::Null => None,
            Node::String(value) => Some(value),
            _ => return Err(ResultWireError::Invalid),
        };
        let definition = self.registered(category, code, cause, prefix)?;
        let fields = read_fields(fields, definition, scope)?;
        match category {
            FamilyResultCategory::Refused => {
                if !matches!(extra.node(), Node::Null) {
                    return Err(ResultWireError::Invalid);
                }
                Ok(filament_eval::FamilyResult::Refused(retain_box(
                    scope,
                    WireRefusal {
                        code: catalog_code(definition),
                        fields,
                    },
                )?))
            }
            FamilyResultCategory::Undefined => {
                let reason = undefined_reason(cause).ok_or(ResultWireError::Invalid)?;
                if node_text(extra)? != reason.as_str() {
                    return Err(ResultWireError::Invalid);
                }
                Ok(filament_eval::FamilyResult::Undefined(retain_box(
                    scope,
                    WireUndefined {
                        reason,
                        fields,
                        prefix: definition.prefix,
                    },
                )?))
            }
            FamilyResultCategory::Incomplete => {
                let (fields_available, occurrence_index, value_path, path_storage) =
                    self.read_incomplete_extra(extra, scope)?;
                if !fields_available && !definition.fields.is_empty() {
                    return Err(ResultWireError::Invalid);
                }
                Ok(filament_eval::FamilyResult::Incomplete(retain_box(
                    scope,
                    WireIncomplete {
                        code: catalog_code(definition),
                        fields,
                        fields_available,
                        occurrence_index,
                        value_path,
                        _path_storage: path_storage,
                    },
                )?))
            }
        }
    }
}

impl FamilyResultOwner<'_> {
    fn read_incomplete_extra(
        &self,
        node: NodeRef<'_>,
        scope: &mut filament_eval::result_wire::ResultReadScope<'_>,
    ) -> Result<
        (
            bool,
            Option<usize>,
            Option<RuntimeValuePath>,
            Option<StorageLease>,
        ),
        filament_eval::result_wire::ResultWireError,
    > {
        use filament_eval::result_wire::ResultWireError;
        let Node::Array(mut items) = node.node() else {
            return Err(ResultWireError::Invalid);
        };
        let (Some(available), Some(index), Some(path), None) =
            (items.next(), items.next(), items.next(), items.next())
        else {
            return Err(ResultWireError::Invalid);
        };
        let fields_available = match available.node() {
            Node::Bool(value) => value,
            _ => return Err(ResultWireError::Invalid),
        };
        let occurrence_index = read_optional_index(index)?;
        let (value_path, path_storage) = if matches!(path.node(), Node::Null) {
            (None, None)
        } else {
            let bounds = scope.bounds();
            let storage = scope.storage();
            let mut path_storage = storage.reserve(0)?;
            let mut retained = 0_usize;
            let value_path =
                crate::runtime_value_path_wire::RuntimeValuePathWire::read_admitted_node(
                    path,
                    crate::value_wire::ValueWireContext::new(
                        self.types,
                        WireLimits::new(bounds, storage),
                    ),
                    &mut |bytes| {
                        retained = retained
                            .checked_add(bytes)
                            .ok_or(ResultWireError::Invalid)?;
                        path_storage.resize(filament_exact::length_amount(retained))?;
                        Ok(())
                    },
                )
                .map_err(|error| match error {
                    crate::runtime_value_path_wire::PathProjectionError::Admission(error) => error,
                    crate::runtime_value_path_wire::PathProjectionError::Wire(error) => {
                        value_wire_error(error)
                    }
                })?;
            (Some(value_path), Some(path_storage))
        };
        Ok((fields_available, occurrence_index, value_path, path_storage))
    }
}

enum FamilyExtra {
    None,
    Undefined(UndefinedReason),
    Incomplete(
        bool,
        Option<usize>,
        Option<crate::runtime_value_path_wire::RuntimeValuePathWire>,
    ),
}

enum FamilyFields {
    Projected(ProjectedFields),
}

impl FamilyResultCategory {
    const fn as_str(self) -> &'static str {
        match self {
            Self::Refused => "refused",
            Self::Undefined => "undefined",
            Self::Incomplete => "incomplete",
        }
    }

    fn parse(value: &str) -> Result<Self, filament_eval::result_wire::ResultWireError> {
        match value {
            "refused" => Ok(Self::Refused),
            "undefined" => Ok(Self::Undefined),
            "incomplete" => Ok(Self::Incomplete),
            _ => Err(filament_eval::result_wire::ResultWireError::Invalid),
        }
    }
}

fn catalog_code(definition: &FamilyResultDefinition) -> CatalogCode {
    match definition.prefix {
        Some(prefix) => CatalogCode::new(definition.code, definition.cause).with_prefix(prefix),
        None => CatalogCode::new(definition.code, definition.cause),
    }
}

fn undefined_reason(value: &str) -> Option<UndefinedReason> {
    [
        UndefinedReason::PreconditionFalse,
        UndefinedReason::AbsentKey,
        UndefinedReason::IncompleteClosure,
        UndefinedReason::OnlyNotOne,
    ]
    .into_iter()
    .find(|reason| reason.as_str() == value)
}

fn project_fields(
    definition: &FamilyResultDefinition,
    projection: impl FnOnce() -> Result<
        Result<Option<ProjectedFields>, projection::ProjectionUnavailable>,
        projection::ProjectionError<filament_exact::Stop>,
    >,
) -> Result<ProjectedFields, filament_eval::result_wire::ResultWireError> {
    let result = projection().map_err(|error| match error {
        projection::ProjectionError::Stopped(stop) | projection::ProjectionError::Caller(stop) => {
            filament_eval::result_wire::ResultWireError::Stopped(stop)
        }
    })?;
    let fields = match result {
        Ok(Some(fields)) => fields,
        Ok(None) if definition.fields.is_empty() => ProjectedFields::default(),
        Ok(None) | Err(_) => {
            return Err(filament_eval::result_wire::ResultWireError::UnsupportedOwner)
        }
    };
    if fields.len() != definition.fields.len()
        || definition
            .fields
            .iter()
            .any(|name| fields.get(name).is_none())
    {
        return Err(filament_eval::result_wire::ResultWireError::Invalid);
    }
    Ok(fields)
}

fn project_incomplete_fields(
    definition: &FamilyResultDefinition,
    projection: impl FnOnce() -> Result<
        Result<Option<ProjectedFields>, projection::ProjectionUnavailable>,
        projection::ProjectionError<filament_exact::Stop>,
    >,
) -> Result<(ProjectedFields, bool), filament_eval::result_wire::ResultWireError> {
    let result = projection().map_err(projection_error)?;
    let (fields, available) = match result {
        Ok(Some(fields)) => (fields, true),
        Ok(None) if definition.fields.is_empty() => (ProjectedFields::default(), false),
        Ok(None) | Err(_) => {
            return Err(filament_eval::result_wire::ResultWireError::UnsupportedOwner)
        }
    };
    if fields.len() != definition.fields.len()
        || definition
            .fields
            .iter()
            .any(|name| fields.get(name).is_none())
    {
        return Err(filament_eval::result_wire::ResultWireError::Invalid);
    }
    Ok((fields, available))
}

fn projection_error(
    error: projection::ProjectionError<filament_exact::Stop>,
) -> filament_eval::result_wire::ResultWireError {
    match error {
        projection::ProjectionError::Stopped(stop) | projection::ProjectionError::Caller(stop) => {
            filament_eval::result_wire::ResultWireError::Stopped(stop)
        }
    }
}

fn registered_undefined_code(definition: &FamilyResultDefinition, reason: UndefinedReason) -> bool {
    match definition.prefix {
        Some(prefix) => {
            definition
                .code
                .strip_prefix(prefix)
                .and_then(|suffix| suffix.strip_prefix('/'))
                == Some(reason.as_str())
        }
        None => definition.code == reason.as_str(),
    }
}

fn write_admission_record<S: Sink + ?Sized, L: NativeResultLeafAuthorities>(
    record: &filament_eval::CallAdmissionRecord,
    owners: &NativeResultOwners<'_, L>,
    writer: &mut Writer<'_, S>,
) -> Result<(), filament_eval::result_wire::ResultWireError> {
    if owners.leaves.admission_catalog_identity(
        record.record.catalog.code(),
        record.record.catalog.cause(),
        record.record.catalog.prefix(),
    ) != Some(record.record.catalog)
    {
        return Err(filament_eval::result_wire::ResultWireError::UnsupportedOwner);
    }
    writer.begin_array()?;
    writer.string(record.record.catalog.code())?;
    writer.string(record.record.catalog.cause())?;
    match record.record.catalog.prefix() {
        Some(prefix) => writer.string(prefix)?,
        None => writer.null()?,
    }
    writer.begin_array()?;
    for (field, value) in &record.record.fields {
        if owners
            .leaves
            .admission_field_identity(field)
            .is_none_or(|identity| identity != field)
        {
            return Err(filament_eval::result_wire::ResultWireError::UnsupportedOwner);
        }
        writer.begin_array()?;
        writer.string(field)?;
        writer.string(value)?;
        writer.end_array()?;
    }
    writer.end_array()?;
    writer.begin_array()?;
    for step in &record.record.path {
        writer.begin_array()?;
        match step {
            filament_semantic_value::admission::PathStep::Field(name) => {
                writer.string("field")?;
                writer.string(name)?;
            }
            filament_semantic_value::admission::PathStep::OptionValue => {
                writer.string("option")?;
                writer.null()?;
            }
            filament_semantic_value::admission::PathStep::Index(index) => {
                writer.string("index")?;
                write_optional_index(Some(*index), writer)?;
            }
        }
        writer.end_array()?;
    }
    writer.end_array()?;
    if let Some(cause) = record.record.kernel {
        let object = filament_exact::native_result_wire::encode_construction_cause(
            cause,
            owners.family.bounds,
            owners.family.storage,
        )
        .map_err(exact_result_wire_error)?;
        write_exact_object(&object, owners.family.bounds, writer)?;
    } else {
        writer.null()?;
    }
    write_admission_locus(&record.locus, owners, writer)?;
    writer.end_array()?;
    Ok(())
}

fn read_admission_record<L: NativeResultLeafAuthorities>(
    value: NodeRef<'_>,
    owners: &NativeResultOwners<'_, L>,
    scope: &mut filament_eval::result_wire::ResultReadScope<'_>,
) -> Result<filament_eval::CallAdmissionRecord, filament_eval::result_wire::ResultWireError> {
    use filament_eval::result_wire::ResultWireError;
    let [code, cause, prefix, fields, path, kernel, locus] = result_array7(value)?;
    let code = node_text(code)?;
    let cause = node_text(cause)?;
    let prefix = match prefix.node() {
        Node::Null => None,
        Node::String(value) => Some(value),
        _ => return Err(ResultWireError::Invalid),
    };
    let catalog = owners
        .leaves
        .admission_catalog_identity(code, cause, prefix)
        .ok_or(ResultWireError::UnsupportedOwner)?;
    if catalog.code() != code || catalog.cause() != cause || catalog.prefix() != prefix {
        return Err(ResultWireError::Invalid);
    }
    let Node::Array(field_nodes) = fields.node() else {
        return Err(ResultWireError::Invalid);
    };
    let field_bytes = core::mem::size_of::<(&'static str, String)>()
        .checked_mul(field_nodes.len())
        .ok_or(ResultWireError::Invalid)?;
    scope.retain_bytes(field_bytes)?;
    let mut named = Vec::new();
    named.try_reserve_exact(field_nodes.len()).map_err(|_| {
        ResultWireError::Stopped(filament_exact::Stop::Physical(
            filament_exact::PhysicalStop::Allocation {
                requested_bytes: field_bytes,
            },
        ))
    })?;
    for field in field_nodes {
        scope.bounds().poll()?;
        let [name, field_value] = result_pair(field)?;
        let name = node_text(name)?;
        let identity = owners
            .leaves
            .admission_field_identity(name)
            .filter(|identity| *identity == name)
            .ok_or(ResultWireError::UnsupportedOwner)?;
        named.push((identity, retain_text(scope, node_text(field_value)?)?));
    }
    let named = filament_semantic_value::admission::AdmissionFields::try_from_sorted(named)
        .map_err(|_| ResultWireError::Invalid)?;
    let Node::Array(path_nodes) = path.node() else {
        return Err(ResultWireError::Invalid);
    };
    let path_bytes = core::mem::size_of::<filament_semantic_value::admission::PathStep>()
        .checked_mul(path_nodes.len())
        .ok_or(ResultWireError::Invalid)?;
    scope.retain_bytes(path_bytes)?;
    let mut path_steps = Vec::new();
    path_steps
        .try_reserve_exact(path_nodes.len())
        .map_err(|_| {
            ResultWireError::Stopped(filament_exact::Stop::Physical(
                filament_exact::PhysicalStop::Allocation {
                    requested_bytes: path_bytes,
                },
            ))
        })?;
    for step in path_nodes {
        let [tag, detail] = result_pair(step)?;
        path_steps.push(match node_text(tag)? {
            "field" => filament_semantic_value::admission::PathStep::Field(retain_text(
                scope,
                node_text(detail)?,
            )?),
            "option" if matches!(detail.node(), Node::Null) => {
                filament_semantic_value::admission::PathStep::OptionValue
            }
            "index" => filament_semantic_value::admission::PathStep::Index(result_index(detail)?),
            _ => return Err(ResultWireError::Invalid),
        });
    }
    let kernel = if matches!(kernel.node(), Node::Null) {
        None
    } else {
        Some(
            filament_exact::native_result_wire::decode_construction_cause(
                &canonical_text(kernel, scope)?,
                scope.bounds(),
                scope.storage(),
            )
            .map_err(exact_result_wire_error)?,
        )
    };
    let locus = read_admission_locus(locus, owners, scope)?;
    Ok(filament_eval::CallAdmissionRecord {
        record: filament_semantic_value::admission::AdmissionRecord {
            catalog,
            fields: named,
            path: path_steps,
            kernel,
        },
        locus,
    })
}

fn write_admission_locus<S: Sink + ?Sized, L: NativeResultLeafAuthorities>(
    locus: &filament_eval::CallAdmissionLocus,
    owners: &NativeResultOwners<'_, L>,
    writer: &mut Writer<'_, S>,
) -> Result<(), filament_eval::result_wire::ResultWireError> {
    writer.begin_array()?;
    match locus {
        filament_eval::CallAdmissionLocus::Package => {
            writer.string("package")?;
            writer.null()?;
        }
        filament_eval::CallAdmissionLocus::Node(node) => {
            writer.string("node")?;
            filament_eval::result_wire::ResultLeaf::write(owners, node, writer)?;
        }
        filament_eval::CallAdmissionLocus::Population(node) => {
            writer.string("population")?;
            filament_eval::result_wire::ResultLeaf::write(owners, node, writer)?;
        }
        filament_eval::CallAdmissionLocus::Member { name, index } => {
            writer.string("member")?;
            writer.begin_array()?;
            writer.string(name)?;
            write_optional_index(*index, writer)?;
            writer.end_array()?;
        }
        filament_eval::CallAdmissionLocus::Binder(node) => {
            writer.string("binder")?;
            filament_eval::result_wire::ResultLeaf::write(owners, node, writer)?;
        }
    }
    writer.end_array()?;
    Ok(())
}

fn read_admission_locus<L: NativeResultLeafAuthorities>(
    value: NodeRef<'_>,
    owners: &NativeResultOwners<'_, L>,
    scope: &mut filament_eval::result_wire::ResultReadScope<'_>,
) -> Result<filament_eval::CallAdmissionLocus, filament_eval::result_wire::ResultWireError> {
    use filament_eval::result_wire::{ResultLeaf, ResultWireError};
    let [tag, detail] = result_pair(value)?;
    Ok(match node_text(tag)? {
        "package" if matches!(detail.node(), Node::Null) => {
            filament_eval::CallAdmissionLocus::Package
        }
        "node" => filament_eval::CallAdmissionLocus::Node(ResultLeaf::read(owners, detail, scope)?),
        "population" => {
            filament_eval::CallAdmissionLocus::Population(ResultLeaf::read(owners, detail, scope)?)
        }
        "member" => {
            let [name, index] = result_pair(detail)?;
            filament_eval::CallAdmissionLocus::Member {
                name: retain_text(scope, node_text(name)?)?,
                index: read_optional_index(index)?,
            }
        }
        "binder" => {
            filament_eval::CallAdmissionLocus::Binder(ResultLeaf::read(owners, detail, scope)?)
        }
        _ => return Err(ResultWireError::Invalid),
    })
}

fn write_declaration_cause<S: Sink + ?Sized, L: NativeResultLeafAuthorities>(
    cause: &filament_semantic_value::declaration::DeclarationCause,
    owners: &NativeResultOwners<'_, L>,
    writer: &mut Writer<'_, S>,
) -> Result<(), filament_eval::result_wire::ResultWireError> {
    use filament_semantic_value::declaration::DeclarationCause;
    writer.begin_array()?;
    match cause {
        DeclarationCause::DuplicateKey => writer.string("duplicate-key")?,
        DeclarationCause::DuplicateMember(name) => {
            writer.string("duplicate-member")?;
            writer.string(name)?;
        }
        DeclarationCause::RedefinitionTarget(field) => {
            writer.string("redefinition-target")?;
            write_field_ref(field, owners, writer)?;
        }
        DeclarationCause::RedefinitionConflict(field) => {
            writer.string("redefinition-conflict")?;
            write_field_ref(field, owners, writer)?;
        }
        DeclarationCause::RedefinitionWidens(field) => {
            writer.string("redefinition-widens")?;
            write_field_ref(field, owners, writer)?;
        }
        DeclarationCause::UnknownDeclaration(node) => {
            writer.string("unknown-declaration")?;
            filament_eval::result_wire::ResultLeaf::write(owners, node, writer)?;
        }
        DeclarationCause::UnknownObjectType(id) => {
            writer.string("unknown-object-type")?;
            write_effective_id(id, owners.family.bounds, writer)?;
        }
        DeclarationCause::Type(cause) => {
            writer.string("type")?;
            writer.string(ill_typed_tag(*cause))?;
        }
        DeclarationCause::Recursion { edges, cycle } => {
            writer.string("recursion")?;
            write_cycle_edges(*edges, cycle, writer)?;
        }
        DeclarationCause::GeneralizationCycle { cycle } => {
            writer.string("generalization-cycle")?;
            write_text_list(cycle, writer)?;
        }
        DeclarationCause::CompositeGeneralizationCycle { cycle } => {
            writer.string("composite-generalization-cycle")?;
            write_text_list(cycle, writer)?;
        }
    }
    writer.end_array()?;
    Ok(())
}

fn read_declaration_cause<L: NativeResultLeafAuthorities>(
    value: NodeRef<'_>,
    owners: &NativeResultOwners<'_, L>,
    scope: &mut filament_eval::result_wire::ResultReadScope<'_>,
) -> Result<
    filament_semantic_value::declaration::DeclarationCause,
    filament_eval::result_wire::ResultWireError,
> {
    use filament_eval::result_wire::{ResultLeaf, ResultWireError};
    use filament_semantic_value::declaration::DeclarationCause;
    let Node::Array(mut fields) = value.node() else {
        return Err(ResultWireError::Invalid);
    };
    let Some(tag) = fields.next() else {
        return Err(ResultWireError::Invalid);
    };
    let data = fields.next();
    if fields.next().is_some() {
        return Err(ResultWireError::Invalid);
    }
    match (node_text(tag)?, data) {
        ("duplicate-key", None) => Ok(DeclarationCause::DuplicateKey),
        ("duplicate-member", Some(name)) => Ok(DeclarationCause::DuplicateMember(retain_text(
            scope,
            node_text(name)?,
        )?)),
        ("redefinition-target", Some(field)) => Ok(DeclarationCause::RedefinitionTarget(
            read_field_ref(field, scope)?,
        )),
        ("redefinition-conflict", Some(field)) => Ok(DeclarationCause::RedefinitionConflict(
            read_field_ref(field, scope)?,
        )),
        ("redefinition-widens", Some(field)) => Ok(DeclarationCause::RedefinitionWidens(
            read_field_ref(field, scope)?,
        )),
        ("unknown-declaration", Some(node)) => Ok(DeclarationCause::UnknownDeclaration(
            ResultLeaf::read(owners, node, scope)?,
        )),
        ("unknown-object-type", Some(id)) => Ok(DeclarationCause::UnknownObjectType(
            read_effective_id(id, scope)?,
        )),
        ("type", Some(cause)) => Ok(DeclarationCause::Type(read_ill_typed(node_text(cause)?)?)),
        ("recursion", Some(cycle)) => {
            let (edges, names) = read_cycle_edges(cycle, scope)?;
            Ok(DeclarationCause::Recursion {
                edges,
                cycle: names,
            })
        }
        ("generalization-cycle", Some(cycle)) => Ok(DeclarationCause::GeneralizationCycle {
            cycle: read_text_list(cycle, scope)?,
        }),
        ("composite-generalization-cycle", Some(cycle)) => {
            Ok(DeclarationCause::CompositeGeneralizationCycle {
                cycle: read_text_list(cycle, scope)?,
            })
        }
        _ => Err(ResultWireError::Invalid),
    }
}

fn write_field_ref<S: Sink + ?Sized, L: NativeResultLeafAuthorities>(
    field: &filament_semantic_value::declaration::FieldRef,
    owners: &NativeResultOwners<'_, L>,
    writer: &mut Writer<'_, S>,
) -> Result<(), filament_eval::result_wire::ResultWireError> {
    writer.begin_array()?;
    write_effective_id(&field.owner, owners.family.bounds, writer)?;
    writer.string(&field.name)?;
    writer.end_array()?;
    Ok(())
}

fn read_field_ref(
    value: NodeRef<'_>,
    scope: &mut filament_eval::result_wire::ResultReadScope<'_>,
) -> Result<
    filament_semantic_value::declaration::FieldRef,
    filament_eval::result_wire::ResultWireError,
> {
    let [owner, name] = result_pair(value)?;
    Ok(filament_semantic_value::declaration::FieldRef::new(
        read_effective_id(owner, scope)?,
        retain_text(scope, node_text(name)?)?,
    ))
}

fn write_effective_id<S: Sink + ?Sized>(
    id: &filament_exact::EffectiveId,
    bounds: &Bounds,
    writer: &mut Writer<'_, S>,
) -> Result<(), filament_eval::result_wire::ResultWireError> {
    let text = crate::identity_text::effective_text(id)
        .ok_or(filament_eval::result_wire::ResultWireError::Invalid)?;
    write_json_text(&text, bounds, writer)
}

fn write_supplied_context<S: Sink + ?Sized>(
    context: &filament_semantic_value::supplied_stop::SuppliedContext,
    writer: &mut Writer<'_, S>,
) -> Result<(), filament_eval::result_wire::ResultWireError> {
    use filament_semantic_value::supplied_stop::{SuppliedEvent, SuppliedLocus, SuppliedPhase};
    writer.begin_array()?;
    writer.string(match context.phase {
        SuppliedPhase::Admission => "admission",
        SuppliedPhase::Conversion => "conversion",
    })?;
    write_optional_index(context.parameter, writer)?;
    match context.event {
        Some(event) => writer.string(match event {
            SuppliedEvent::ValueVisit => "value-visit",
            SuppliedEvent::TypeComparison => "type-comparison",
            SuppliedEvent::ChildScheduling => "child-scheduling",
            SuppliedEvent::DescriptorQuery => "descriptor-query",
            SuppliedEvent::WitnessPreflight => "witness-preflight",
            SuppliedEvent::WitnessMaterialization => "witness-materialization",
            SuppliedEvent::ConvertedNode => "converted-node",
            SuppliedEvent::ValueOccurrence => "value-occurrence",
        })?,
        None => writer.null()?,
    }
    match &context.locus {
        Some(SuppliedLocus::Membership {
            argument,
            steps_from_leaf,
            part,
        }) => {
            writer.begin_array()?;
            writer.string("membership")?;
            write_optional_index(Some(*argument), writer)?;
            writer.begin_array()?;
            for step in steps_from_leaf {
                write_membership_step(*step, writer)?;
            }
            writer.end_array()?;
            write_membership_part(*part, writer)?;
            writer.end_array()?;
        }
        Some(SuppliedLocus::Witness { argument, position }) => {
            writer.begin_array()?;
            writer.string("witness")?;
            write_optional_index(Some(*argument), writer)?;
            writer.string(&position.to_string())?;
            writer.end_array()?;
        }
        None => writer.null()?,
    }
    writer.string(&context.consumed.to_string())?;
    writer.end_array()?;
    Ok(())
}

fn read_supplied_context(
    value: NodeRef<'_>,
    scope: &mut filament_eval::result_wire::ResultReadScope<'_>,
) -> Result<
    filament_semantic_value::supplied_stop::SuppliedContext,
    filament_eval::result_wire::ResultWireError,
> {
    use filament_eval::result_wire::ResultWireError;
    use filament_semantic_value::supplied_stop::{
        SuppliedContext, SuppliedEvent, SuppliedLocus, SuppliedPhase,
    };
    let [phase, parameter, event, locus, consumed] = result_array5(value)?;
    let phase = match node_text(phase)? {
        "admission" => SuppliedPhase::Admission,
        "conversion" => SuppliedPhase::Conversion,
        _ => return Err(ResultWireError::Invalid),
    };
    let parameter = read_optional_index(parameter)?;
    let event = match event.node() {
        Node::Null => None,
        Node::String(tag) => Some(match tag {
            "value-visit" => SuppliedEvent::ValueVisit,
            "type-comparison" => SuppliedEvent::TypeComparison,
            "child-scheduling" => SuppliedEvent::ChildScheduling,
            "descriptor-query" => SuppliedEvent::DescriptorQuery,
            "witness-preflight" => SuppliedEvent::WitnessPreflight,
            "witness-materialization" => SuppliedEvent::WitnessMaterialization,
            "converted-node" => SuppliedEvent::ConvertedNode,
            "value-occurrence" => SuppliedEvent::ValueOccurrence,
            _ => return Err(ResultWireError::Invalid),
        }),
        _ => return Err(ResultWireError::Invalid),
    };
    let locus = match locus.node() {
        Node::Null => None,
        Node::Array(mut fields) => {
            let Some(tag) = fields.next() else {
                return Err(ResultWireError::Invalid);
            };
            Some(match node_text(tag)? {
                "membership" => {
                    let (Some(argument), Some(steps), Some(part), None) =
                        (fields.next(), fields.next(), fields.next(), fields.next())
                    else {
                        return Err(ResultWireError::Invalid);
                    };
                    let argument = result_index(argument)?;
                    let Node::Array(steps) = steps.node() else {
                        return Err(ResultWireError::Invalid);
                    };
                    let step_bytes = core::mem::size_of::<
                        filament_semantic_value::supplied_membership::PathStep,
                    >()
                    .checked_mul(steps.len())
                    .ok_or(ResultWireError::Invalid)?;
                    scope.retain_bytes(step_bytes)?;
                    let mut steps_from_leaf = Vec::new();
                    steps_from_leaf
                        .try_reserve_exact(steps.len())
                        .map_err(|_| {
                            ResultWireError::Stopped(filament_exact::Stop::Physical(
                                filament_exact::PhysicalStop::Allocation {
                                    requested_bytes: step_bytes,
                                },
                            ))
                        })?;
                    for step in steps {
                        steps_from_leaf.push(read_membership_step(step)?);
                    }
                    SuppliedLocus::Membership {
                        argument,
                        steps_from_leaf,
                        part: read_membership_part(part)?,
                    }
                }
                "witness" => {
                    let (Some(argument), Some(position), None) =
                        (fields.next(), fields.next(), fields.next())
                    else {
                        return Err(ResultWireError::Invalid);
                    };
                    SuppliedLocus::Witness {
                        argument: result_index(argument)?,
                        position: result_count(position)?,
                    }
                }
                _ => return Err(ResultWireError::Invalid),
            })
        }
        _ => return Err(ResultWireError::Invalid),
    };
    Ok(SuppliedContext {
        phase,
        parameter,
        event,
        locus,
        consumed: result_count(consumed)?,
    })
}

fn write_membership_step<S: Sink + ?Sized>(
    step: filament_semantic_value::supplied_membership::PathStep,
    writer: &mut Writer<'_, S>,
) -> Result<(), filament_eval::result_wire::ResultWireError> {
    use filament_semantic_value::supplied_membership::PathStep;
    writer.begin_array()?;
    match step {
        PathStep::OptionPayload => writer.string("option")?,
        PathStep::CollectionElement(index) => {
            writer.string("collection-element")?;
            write_optional_index(Some(index), writer)?;
        }
        PathStep::CompositeField(index) => {
            writer.string("composite-field")?;
            write_optional_index(Some(index), writer)?;
        }
        PathStep::TuplePosition(index) => {
            writer.string("tuple-position")?;
            write_optional_index(Some(index), writer)?;
        }
        PathStep::UnionPayload(index) => {
            writer.string("union-payload")?;
            write_optional_index(Some(index), writer)?;
        }
    }
    writer.end_array()?;
    Ok(())
}

fn read_membership_step(
    value: NodeRef<'_>,
) -> Result<
    filament_semantic_value::supplied_membership::PathStep,
    filament_eval::result_wire::ResultWireError,
> {
    use filament_eval::result_wire::ResultWireError;
    use filament_semantic_value::supplied_membership::PathStep;
    let Node::Array(mut fields) = value.node() else {
        return Err(ResultWireError::Invalid);
    };
    let (Some(tag), detail, None) = (fields.next(), fields.next(), fields.next()) else {
        return Err(ResultWireError::Invalid);
    };
    match (node_text(tag)?, detail) {
        ("option", None) => Ok(PathStep::OptionPayload),
        ("collection-element", Some(index)) => {
            Ok(PathStep::CollectionElement(result_index(index)?))
        }
        ("composite-field", Some(index)) => Ok(PathStep::CompositeField(result_index(index)?)),
        ("tuple-position", Some(index)) => Ok(PathStep::TuplePosition(result_index(index)?)),
        ("union-payload", Some(index)) => Ok(PathStep::UnionPayload(result_index(index)?)),
        _ => Err(ResultWireError::Invalid),
    }
}

fn write_membership_part<S: Sink + ?Sized>(
    part: filament_semantic_value::supplied_membership::MembershipPart,
    writer: &mut Writer<'_, S>,
) -> Result<(), filament_eval::result_wire::ResultWireError> {
    use filament_semantic_value::supplied_membership::MembershipPart;
    writer.begin_array()?;
    match part {
        MembershipPart::Value => {
            writer.string("value")?;
            writer.null()?;
        }
        MembershipPart::TypeLink(index) => {
            writer.string("type-link")?;
            writer.string(&index.to_string())?;
        }
        MembershipPart::Child(step) => {
            writer.string("child")?;
            write_membership_step(step, writer)?;
        }
        MembershipPart::Descriptor(index) => {
            writer.string("descriptor")?;
            writer.string(&index.to_string())?;
        }
    }
    writer.end_array()?;
    Ok(())
}

fn read_membership_part(
    value: NodeRef<'_>,
) -> Result<
    filament_semantic_value::supplied_membership::MembershipPart,
    filament_eval::result_wire::ResultWireError,
> {
    use filament_eval::result_wire::ResultWireError;
    use filament_semantic_value::supplied_membership::MembershipPart;
    let [tag, detail] = result_pair(value)?;
    match node_text(tag)? {
        "value" if matches!(detail.node(), Node::Null) => Ok(MembershipPart::Value),
        "type-link" => Ok(MembershipPart::TypeLink(result_count(detail)?)),
        "child" => Ok(MembershipPart::Child(read_membership_step(detail)?)),
        "descriptor" => Ok(MembershipPart::Descriptor(result_count(detail)?)),
        _ => Err(ResultWireError::Invalid),
    }
}

fn write_supplied_cause<S: Sink + ?Sized, L: NativeResultLeafAuthorities>(
    cause: &filament_semantic_value::supplied_stop::SuppliedCause,
    owners: &NativeResultOwners<'_, L>,
    writer: &mut Writer<'_, S>,
) -> Result<(), filament_eval::result_wire::ResultWireError> {
    use filament_semantic_value::supplied_stop::SuppliedCause;
    writer.begin_array()?;
    match cause {
        SuppliedCause::Limit(limit) => {
            writer.string("limit")?;
            write_supplied_limit(limit, writer)?;
        }
        SuppliedCause::Input {
            refusal,
            membership,
        } => {
            writer.string("input")?;
            writer.begin_array()?;
            filament_eval::result_wire::write_input_refusal(refusal, writer)?;
            if let Some(membership) = membership {
                writer.string(invalid_membership_tag(*membership))?;
            } else {
                writer.null()?;
            }
            writer.end_array()?;
        }
        SuppliedCause::Cancelled(cause) => {
            writer.string("cancelled")?;
            let object = filament_exact::native_result_wire::encode_stop(
                &filament_exact::Stop::Cancelled { cause: *cause },
                owners.family.bounds,
                owners.family.storage,
            )
            .map_err(exact_result_wire_error)?;
            write_exact_object(&object, owners.family.bounds, writer)?;
        }
        SuppliedCause::Storage(storage) => {
            writer.string("storage")?;
            write_supplied_storage(storage, writer)?;
        }
        SuppliedCause::Capacity(storage) => {
            writer.string("capacity")?;
            write_supplied_storage(storage, writer)?;
        }
    }
    writer.end_array()?;
    Ok(())
}

fn read_supplied_cause(
    value: NodeRef<'_>,
    scope: &mut filament_eval::result_wire::ResultReadScope<'_>,
) -> Result<
    filament_semantic_value::supplied_stop::SuppliedCause,
    filament_eval::result_wire::ResultWireError,
> {
    use filament_eval::result_wire::ResultWireError;
    use filament_semantic_value::supplied_stop::SuppliedCause;
    let [tag, detail] = result_pair(value)?;
    match node_text(tag)? {
        "limit" => Ok(SuppliedCause::Limit(read_supplied_limit(detail)?)),
        "input" => {
            let [refusal, membership] = result_pair(detail)?;
            let refusal = filament_eval::result_wire::read_input_refusal(refusal, scope)?;
            let membership = match membership.node() {
                Node::Null => None,
                Node::String(tag) => Some(read_invalid_membership(tag)?),
                _ => return Err(ResultWireError::Invalid),
            };
            Ok(SuppliedCause::Input {
                refusal,
                membership,
            })
        }
        "cancelled" => {
            let stop = filament_exact::native_result_wire::decode_stop(
                &canonical_text(detail, scope)?,
                scope.bounds(),
                scope.storage(),
            )
            .map_err(exact_result_wire_error)?;
            match stop {
                filament_exact::Stop::Cancelled { cause } => Ok(SuppliedCause::Cancelled(cause)),
                _ => Err(ResultWireError::Invalid),
            }
        }
        "storage" => Ok(SuppliedCause::Storage(read_supplied_storage(detail)?)),
        "capacity" => Ok(SuppliedCause::Capacity(read_supplied_storage(detail)?)),
        _ => Err(ResultWireError::Invalid),
    }
}

fn invalid_membership_tag(
    cause: filament_semantic_value::supplied_membership::InvalidMembershipCause,
) -> &'static str {
    use filament_semantic_value::supplied_membership::InvalidMembershipCause as Cause;
    match cause {
        Cause::Kind => "kind",
        Cause::Type => "type",
        Cause::Member => "member",
        Cause::Payload => "payload",
        Cause::ReferenceConformance => "reference-conformance",
        Cause::CompositeConformance => "composite-conformance",
        Cause::UnsupportedUnion => "unsupported-union",
        Cause::ForeignPath => "foreign-path",
    }
}

fn read_invalid_membership(
    tag: &str,
) -> Result<
    filament_semantic_value::supplied_membership::InvalidMembershipCause,
    filament_eval::result_wire::ResultWireError,
> {
    use filament_eval::result_wire::ResultWireError;
    use filament_semantic_value::supplied_membership::InvalidMembershipCause as Cause;
    match tag {
        "kind" => Ok(Cause::Kind),
        "type" => Ok(Cause::Type),
        "member" => Ok(Cause::Member),
        "payload" => Ok(Cause::Payload),
        "reference-conformance" => Ok(Cause::ReferenceConformance),
        "composite-conformance" => Ok(Cause::CompositeConformance),
        "unsupported-union" => Ok(Cause::UnsupportedUnion),
        "foreign-path" => Ok(Cause::ForeignPath),
        _ => Err(ResultWireError::Invalid),
    }
}

fn write_supplied_storage<S: Sink + ?Sized>(
    storage: &filament_semantic_value::supplied_stop::SuppliedStorage,
    writer: &mut Writer<'_, S>,
) -> Result<(), filament_eval::result_wire::ResultWireError> {
    writer.begin_array()?;
    writer.string(&storage.requested.to_string())?;
    writer.string(match storage.unit {
        filament_semantic_value::supplied_stop::SuppliedStorageUnit::Bytes => "bytes",
        filament_semantic_value::supplied_stop::SuppliedStorageUnit::ArenaIdentifiers => {
            "arena-identifiers"
        }
    })?;
    writer.end_array()?;
    Ok(())
}

fn read_supplied_storage(
    value: NodeRef<'_>,
) -> Result<
    filament_semantic_value::supplied_stop::SuppliedStorage,
    filament_eval::result_wire::ResultWireError,
> {
    use filament_eval::result_wire::ResultWireError;
    use filament_semantic_value::supplied_stop::{SuppliedStorage, SuppliedStorageUnit};
    let [requested, unit] = result_pair(value)?;
    let unit = match node_text(unit)? {
        "bytes" => SuppliedStorageUnit::Bytes,
        "arena-identifiers" => SuppliedStorageUnit::ArenaIdentifiers,
        _ => return Err(ResultWireError::Invalid),
    };
    Ok(SuppliedStorage {
        requested: result_count(requested)?,
        unit,
    })
}

fn write_supplied_limit<S: Sink + ?Sized>(
    limit: &filament_semantic_value::supplied_stop::SuppliedLimit,
    writer: &mut Writer<'_, S>,
) -> Result<(), filament_eval::result_wire::ResultWireError> {
    use filament_semantic_value::supplied_stop::{AttemptedCount, SuppliedLimitKind};
    writer.begin_array()?;
    match limit.limit_kind {
        SuppliedLimitKind::AdmissionWorkUnits => writer.string("admission-work-units")?,
        SuppliedLimitKind::ConversionWorkUnits => writer.string("conversion-work-units")?,
        SuppliedLimitKind::ValueOccurrences => writer.string("value-occurrences")?,
        SuppliedLimitKind::ScaleExpansion => writer.string("scale-expansion")?,
        SuppliedLimitKind::NumericMagnitudeBits => writer.string("numeric-magnitude-bits")?,
        SuppliedLimitKind::Value(kind) => {
            writer.begin_array()?;
            writer.string("value")?;
            writer.string(kind.as_str())?;
            writer.end_array()?;
        }
    }
    writer.string(&limit.limit.to_string())?;
    writer.string(&limit.next_charge.to_string())?;
    writer.begin_array()?;
    match limit.counter {
        AttemptedCount::Count(count) => {
            writer.string("count")?;
            writer.string(&count.to_string())?;
        }
        AttemptedCount::Overflow => {
            writer.string("overflow")?;
            writer.null()?;
        }
    }
    writer.end_array()?;
    if let Some(operand) = limit.operand {
        writer.begin_array()?;
        match operand {
            filament_semantic_value::supplied_stop::SuppliedNumericOperand::Value(value) => {
                writer.string("value")?;
                writer.string(numeric_operand_tag(value))?;
            }
            filament_semantic_value::supplied_stop::SuppliedNumericOperand::Decimal(value) => {
                writer.string("decimal")?;
                writer.string(match value {
                    filament_semantic_value::supplied_membership::DecimalMembershipOperand::Coefficient => "coefficient",
                    filament_semantic_value::supplied_membership::DecimalMembershipOperand::Lower => "lower",
                    filament_semantic_value::supplied_membership::DecimalMembershipOperand::Upper => "upper",
                })?;
            }
            filament_semantic_value::supplied_stop::SuppliedNumericOperand::QuantityBound(
                value,
            ) => {
                writer.string("quantity-bound")?;
                writer.string(match value {
                    filament_semantic_value::supplied_membership::QuantityBoundEndpoint::ExpectedMinimum => "expected-minimum",
                    filament_semantic_value::supplied_membership::QuantityBoundEndpoint::ExpectedMaximum => "expected-maximum",
                    filament_semantic_value::supplied_membership::QuantityBoundEndpoint::ActualMinimum => "actual-minimum",
                    filament_semantic_value::supplied_membership::QuantityBoundEndpoint::ActualMaximum => "actual-maximum",
                })?;
            }
        }
        writer.end_array()?;
    } else {
        writer.null()?;
    }
    writer.end_array()?;
    Ok(())
}

fn read_supplied_limit(
    value: NodeRef<'_>,
) -> Result<
    filament_semantic_value::supplied_stop::SuppliedLimit,
    filament_eval::result_wire::ResultWireError,
> {
    use filament_eval::result_wire::ResultWireError;
    use filament_semantic_value::supplied_stop::{
        AttemptedCount, SuppliedLimit, SuppliedLimitKind, SuppliedNumericOperand,
    };
    let [kind, limit, next_charge, counter, operand] = result_pair5(value)?;
    let limit_kind = match kind.node() {
        Node::String(tag) => match tag {
            "admission-work-units" => SuppliedLimitKind::AdmissionWorkUnits,
            "conversion-work-units" => SuppliedLimitKind::ConversionWorkUnits,
            "value-occurrences" => SuppliedLimitKind::ValueOccurrences,
            "scale-expansion" => SuppliedLimitKind::ScaleExpansion,
            "numeric-magnitude-bits" => SuppliedLimitKind::NumericMagnitudeBits,
            _ => return Err(ResultWireError::Invalid),
        },
        Node::Array(_) => {
            let [tag, kind] = result_pair(kind)?;
            if node_text(tag)? != "value" {
                return Err(ResultWireError::Invalid);
            }
            SuppliedLimitKind::Value(match node_text(kind)? {
                "live_occurrences" => filament_exact::LimitKind::LiveOccurrences,
                other => {
                    filament_exact::LimitKind::from_code(other).ok_or(ResultWireError::Invalid)?
                }
            })
        }
        _ => return Err(ResultWireError::Invalid),
    };
    let [counter_tag, counter_value] = result_pair(counter)?;
    let counter = match node_text(counter_tag)? {
        "count" => AttemptedCount::Count(result_count(counter_value)?),
        "overflow" if matches!(counter_value.node(), Node::Null) => AttemptedCount::Overflow,
        _ => return Err(ResultWireError::Invalid),
    };
    let operand = match operand.node() {
        Node::Null => None,
        Node::Array(_) => {
            let [family, name] = result_pair(operand)?;
            let name = node_text(name)?;
            Some(match node_text(family)? {
                "value" => SuppliedNumericOperand::Value(read_numeric_operand(name)?),
                "decimal" => SuppliedNumericOperand::Decimal(match name {
                    "coefficient" => filament_semantic_value::supplied_membership::DecimalMembershipOperand::Coefficient,
                    "lower" => filament_semantic_value::supplied_membership::DecimalMembershipOperand::Lower,
                    "upper" => filament_semantic_value::supplied_membership::DecimalMembershipOperand::Upper,
                    _ => return Err(ResultWireError::Invalid),
                }),
                "quantity-bound" => SuppliedNumericOperand::QuantityBound(match name {
                    "expected-minimum" => filament_semantic_value::supplied_membership::QuantityBoundEndpoint::ExpectedMinimum,
                    "expected-maximum" => filament_semantic_value::supplied_membership::QuantityBoundEndpoint::ExpectedMaximum,
                    "actual-minimum" => filament_semantic_value::supplied_membership::QuantityBoundEndpoint::ActualMinimum,
                    "actual-maximum" => filament_semantic_value::supplied_membership::QuantityBoundEndpoint::ActualMaximum,
                    _ => return Err(ResultWireError::Invalid),
                }),
                _ => return Err(ResultWireError::Invalid),
            })
        }
        _ => return Err(ResultWireError::Invalid),
    };
    Ok(SuppliedLimit {
        limit_kind,
        limit: result_count(limit)?,
        next_charge: result_count(next_charge)?,
        counter,
        operand,
    })
}

fn result_pair5(
    value: NodeRef<'_>,
) -> Result<[NodeRef<'_>; 5], filament_eval::result_wire::ResultWireError> {
    let Node::Array(mut fields) = value.node() else {
        return Err(filament_eval::result_wire::ResultWireError::Invalid);
    };
    let (Some(a), Some(b), Some(c), Some(d), Some(e), None) = (
        fields.next(),
        fields.next(),
        fields.next(),
        fields.next(),
        fields.next(),
        fields.next(),
    ) else {
        return Err(filament_eval::result_wire::ResultWireError::Invalid);
    };
    Ok([a, b, c, d, e])
}

fn numeric_operand_tag(value: filament_exact::NumericMembershipOperand) -> &'static str {
    use filament_exact::NumericMembershipOperand as Operand;
    match value {
        Operand::IntegerValue => "value",
        Operand::IntegerLower => "lower",
        Operand::IntegerUpper => "upper",
        Operand::RationalNumerator => "value-numerator",
        Operand::RationalDenominator => "value-denominator",
        Operand::RationalNumeratorLower => "numerator-lower",
        Operand::RationalNumeratorUpper => "numerator-upper",
        Operand::RationalDenominatorLower => "denominator-lower",
        Operand::RationalDenominatorUpper => "denominator-upper",
    }
}

fn read_numeric_operand(
    tag: &str,
) -> Result<filament_exact::NumericMembershipOperand, filament_eval::result_wire::ResultWireError> {
    use filament_eval::result_wire::ResultWireError;
    use filament_exact::NumericMembershipOperand as Operand;
    match tag {
        "value" => Ok(Operand::IntegerValue),
        "lower" => Ok(Operand::IntegerLower),
        "upper" => Ok(Operand::IntegerUpper),
        "value-numerator" => Ok(Operand::RationalNumerator),
        "value-denominator" => Ok(Operand::RationalDenominator),
        "numerator-lower" => Ok(Operand::RationalNumeratorLower),
        "numerator-upper" => Ok(Operand::RationalNumeratorUpper),
        "denominator-lower" => Ok(Operand::RationalDenominatorLower),
        "denominator-upper" => Ok(Operand::RationalDenominatorUpper),
        _ => Err(ResultWireError::Invalid),
    }
}

fn read_effective_id(
    value: NodeRef<'_>,
    scope: &mut filament_eval::result_wire::ResultReadScope<'_>,
) -> Result<filament_exact::EffectiveId, filament_eval::result_wire::ResultWireError> {
    crate::identity_text::effective_from_text(
        &canonical_text(value, scope)?,
        &WireLimits::new(scope.bounds(), scope.storage()),
    )
    .map_err(filament_eval::result_wire::ResultWireError::Stopped)?
    .ok_or(filament_eval::result_wire::ResultWireError::Invalid)
}

fn ill_typed_tag(cause: filament_exact::IllTypedCause) -> &'static str {
    use filament_exact::IllTypedCause as Cause;
    match cause {
        Cause::DistinctTextProfiles => "distinct-text-profiles",
        Cause::DistinctEnumDeclarations => "distinct-enum-declarations",
        Cause::UnorderedEnumOrdering => "unordered-enum-ordering",
        Cause::IncompatibleDimensions => "incompatible-dimensions",
        Cause::AffineUnitArithmetic => "affine-unit-arithmetic",
        Cause::DistinctUnits => "distinct-units",
        Cause::MalformedDecimalType => "malformed-decimal-type",
        Cause::MalformedBoundedQuantityType => "malformed-bounded-quantity-type",
        Cause::DistinctIeeeWidths => "distinct-ieee-widths",
        Cause::IeeeWithExactOperand => "ieee-with-exact-operand",
        Cause::IeeeToNonRationalExact => "ieee-to-non-rational-exact",
        Cause::TypeMismatch => "type-mismatch",
        Cause::OperatorIneligible => "operator-ineligible",
        Cause::AmbiguousLiteral => "ambiguous-literal",
    }
}

fn read_ill_typed(
    tag: &str,
) -> Result<filament_exact::IllTypedCause, filament_eval::result_wire::ResultWireError> {
    use filament_exact::IllTypedCause as Cause;
    match tag {
        "distinct-text-profiles" => Ok(Cause::DistinctTextProfiles),
        "distinct-enum-declarations" => Ok(Cause::DistinctEnumDeclarations),
        "unordered-enum-ordering" => Ok(Cause::UnorderedEnumOrdering),
        "incompatible-dimensions" => Ok(Cause::IncompatibleDimensions),
        "affine-unit-arithmetic" => Ok(Cause::AffineUnitArithmetic),
        "distinct-units" => Ok(Cause::DistinctUnits),
        "malformed-decimal-type" => Ok(Cause::MalformedDecimalType),
        "malformed-bounded-quantity-type" => Ok(Cause::MalformedBoundedQuantityType),
        "distinct-ieee-widths" => Ok(Cause::DistinctIeeeWidths),
        "ieee-with-exact-operand" => Ok(Cause::IeeeWithExactOperand),
        "ieee-to-non-rational-exact" => Ok(Cause::IeeeToNonRationalExact),
        "type-mismatch" => Ok(Cause::TypeMismatch),
        "operator-ineligible" => Ok(Cause::OperatorIneligible),
        "ambiguous-literal" => Ok(Cause::AmbiguousLiteral),
        _ => Err(filament_eval::result_wire::ResultWireError::Invalid),
    }
}

fn write_cycle_edges<S: Sink + ?Sized>(
    edges: filament_semantic_value::declaration::RecursionEdges,
    cycle: &[String],
    writer: &mut Writer<'_, S>,
) -> Result<(), filament_eval::result_wire::ResultWireError> {
    writer.begin_array()?;
    writer.string(match edges {
        filament_semantic_value::declaration::RecursionEdges::Unnamed => "unnamed",
        filament_semantic_value::declaration::RecursionEdges::NonEscaping => "non-escaping",
    })?;
    write_text_list(cycle, writer)?;
    writer.end_array()?;
    Ok(())
}

fn read_cycle_edges(
    value: NodeRef<'_>,
    scope: &mut filament_eval::result_wire::ResultReadScope<'_>,
) -> Result<
    (
        filament_semantic_value::declaration::RecursionEdges,
        Vec<String>,
    ),
    filament_eval::result_wire::ResultWireError,
> {
    use filament_eval::result_wire::ResultWireError;
    let [edges, cycle] = result_pair(value)?;
    let edges = match node_text(edges)? {
        "unnamed" => filament_semantic_value::declaration::RecursionEdges::Unnamed,
        "non-escaping" => filament_semantic_value::declaration::RecursionEdges::NonEscaping,
        _ => return Err(ResultWireError::Invalid),
    };
    Ok((edges, read_text_list(cycle, scope)?))
}

fn write_text_list<S: Sink + ?Sized>(
    values: &[String],
    writer: &mut Writer<'_, S>,
) -> Result<(), filament_eval::result_wire::ResultWireError> {
    writer.begin_array()?;
    for value in values {
        writer.string(value)?;
    }
    writer.end_array()?;
    Ok(())
}

fn read_text_list(
    node: NodeRef<'_>,
    scope: &mut filament_eval::result_wire::ResultReadScope<'_>,
) -> Result<Vec<String>, filament_eval::result_wire::ResultWireError> {
    use filament_eval::result_wire::ResultWireError;
    let Node::Array(values) = node.node() else {
        return Err(ResultWireError::Invalid);
    };
    let bytes = core::mem::size_of::<String>()
        .checked_mul(values.len())
        .ok_or(ResultWireError::Invalid)?;
    scope.retain_bytes(bytes)?;
    let mut output = Vec::new();
    output.try_reserve_exact(values.len()).map_err(|_| {
        ResultWireError::Stopped(filament_exact::Stop::Physical(
            filament_exact::PhysicalStop::Allocation {
                requested_bytes: bytes,
            },
        ))
    })?;
    for value in values {
        output.push(retain_text(scope, node_text(value)?)?);
    }
    Ok(output)
}

fn retain_projection_bytes(
    bytes: usize,
    leases: &mut Vec<StorageLease>,
    storage: &StorageBudget,
) -> Result<(), filament_exact::Stop> {
    leases.try_reserve(1).map_err(|_| {
        filament_exact::Stop::Physical(filament_exact::PhysicalStop::Allocation {
            requested_bytes: core::mem::size_of::<StorageLease>(),
        })
    })?;
    leases.push(storage.reserve(filament_exact::length_amount(bytes))?);
    Ok(())
}

fn checked_fields<'a>(
    fields: impl Iterator<Item = (&'static str, &'a str)>,
    definition: &FamilyResultDefinition,
) -> Result<Vec<(&'static str, &'a str)>, filament_eval::result_wire::ResultWireError> {
    let fields = fields.collect::<Vec<_>>();
    if fields.len() != definition.fields.len()
        || definition
            .fields
            .iter()
            .any(|name| !fields.iter().any(|(actual, _)| actual == name))
    {
        return Err(filament_eval::result_wire::ResultWireError::Invalid);
    }
    Ok(fields)
}

fn write_fields<'a, S: Sink + ?Sized>(
    fields: impl Iterator<Item = (&'static str, &'a str)>,
    definition: &FamilyResultDefinition,
    writer: &mut Writer<'_, S>,
) -> Result<(), filament_eval::result_wire::ResultWireError> {
    let fields = checked_fields(fields, definition)?;
    writer.begin_array()?;
    for name in definition.fields {
        let value = fields
            .iter()
            .find_map(|(actual, value)| (*actual == *name).then_some(*value))
            .ok_or(filament_eval::result_wire::ResultWireError::Invalid)?;
        writer.begin_array()?;
        writer.string(name)?;
        writer.string(value)?;
        writer.end_array()?;
    }
    writer.end_array()?;
    Ok(())
}

fn read_fields(
    node: NodeRef<'_>,
    definition: &FamilyResultDefinition,
    scope: &mut filament_eval::result_wire::ResultReadScope<'_>,
) -> Result<Vec<(&'static str, String)>, filament_eval::result_wire::ResultWireError> {
    use filament_eval::result_wire::ResultWireError;
    let Node::Array(mut entries) = node.node() else {
        return Err(ResultWireError::Invalid);
    };
    if entries.len() != definition.fields.len() {
        return Err(ResultWireError::Invalid);
    }
    let field_bytes = core::mem::size_of::<(&'static str, String)>()
        .checked_mul(definition.fields.len())
        .ok_or(ResultWireError::Invalid)?;
    scope.retain_bytes(field_bytes)?;
    let mut fields = Vec::new();
    fields.try_reserve_exact(definition.fields.len()).map_err(|_| {
        ResultWireError::Stopped(filament_exact::Stop::Physical(
            filament_exact::PhysicalStop::Allocation {
                requested_bytes: field_bytes,
            },
        ))
    })?;
    for expected in definition.fields {
        scope.bounds().poll()?;
        let Some(entry) = entries.next() else {
            return Err(ResultWireError::Invalid);
        };
        let Node::Array(mut pair) = entry.node() else {
            return Err(ResultWireError::Invalid);
        };
        let (Some(name), Some(value), None) = (pair.next(), pair.next(), pair.next()) else {
            return Err(ResultWireError::Invalid);
        };
        if node_text(name)? != *expected {
            return Err(ResultWireError::Invalid);
        }
        fields.push((*expected, retain_text(scope, node_text(value)?)?));
    }
    Ok(fields)
}

fn node_text(node: NodeRef<'_>) -> Result<&str, filament_eval::result_wire::ResultWireError> {
    match node.node() {
        Node::String(text) => Ok(text),
        _ => Err(filament_eval::result_wire::ResultWireError::Invalid),
    }
}

fn result_fields(
    node: NodeRef<'_>,
) -> Result<[NodeRef<'_>; 3], filament_eval::result_wire::ResultWireError> {
    let Node::Array(mut fields) = node.node() else {
        return Err(filament_eval::result_wire::ResultWireError::Invalid);
    };
    let Some(first) = fields.next() else {
        return Err(filament_eval::result_wire::ResultWireError::Invalid);
    };
    let Some(second) = fields.next() else {
        return Err(filament_eval::result_wire::ResultWireError::Invalid);
    };
    let Some(third) = fields.next() else {
        return Err(filament_eval::result_wire::ResultWireError::Invalid);
    };
    if fields.next().is_some() {
        return Err(filament_eval::result_wire::ResultWireError::Invalid);
    }
    Ok([first, second, third])
}

fn result_pair(
    node: NodeRef<'_>,
) -> Result<[NodeRef<'_>; 2], filament_eval::result_wire::ResultWireError> {
    let Node::Array(mut fields) = node.node() else {
        return Err(filament_eval::result_wire::ResultWireError::Invalid);
    };
    let (Some(first), Some(second), None) = (fields.next(), fields.next(), fields.next()) else {
        return Err(filament_eval::result_wire::ResultWireError::Invalid);
    };
    Ok([first, second])
}

fn result_array5<'a>(
    node: NodeRef<'a>,
) -> Result<[NodeRef<'a>; 5], filament_eval::result_wire::ResultWireError> {
    let Node::Array(mut fields) = node.node() else {
        return Err(filament_eval::result_wire::ResultWireError::Invalid);
    };
    let (Some(a), Some(b), Some(c), Some(d), Some(e), None) = (
        fields.next(),
        fields.next(),
        fields.next(),
        fields.next(),
        fields.next(),
        fields.next(),
    ) else {
        return Err(filament_eval::result_wire::ResultWireError::Invalid);
    };
    Ok([a, b, c, d, e])
}

fn result_array7<'a>(
    node: NodeRef<'a>,
) -> Result<[NodeRef<'a>; 7], filament_eval::result_wire::ResultWireError> {
    let Node::Array(mut fields) = node.node() else {
        return Err(filament_eval::result_wire::ResultWireError::Invalid);
    };
    let (Some(a), Some(b), Some(c), Some(d), Some(e), Some(f), Some(g), None) = (
        fields.next(),
        fields.next(),
        fields.next(),
        fields.next(),
        fields.next(),
        fields.next(),
        fields.next(),
        fields.next(),
    ) else {
        return Err(filament_eval::result_wire::ResultWireError::Invalid);
    };
    Ok([a, b, c, d, e, f, g])
}

fn result_text(node: NodeRef<'_>) -> Result<&str, filament_eval::result_wire::ResultWireError> {
    match node.node() {
        Node::String(value) => Ok(value),
        _ => Err(filament_eval::result_wire::ResultWireError::Invalid),
    }
}

fn result_count(node: NodeRef<'_>) -> Result<u64, filament_eval::result_wire::ResultWireError> {
    let value = result_text(node)?;
    if value.is_empty()
        || (value.len() > 1 && value.starts_with('0'))
        || !value.bytes().all(|byte| byte.is_ascii_digit())
    {
        return Err(filament_eval::result_wire::ResultWireError::Invalid);
    }
    value
        .parse()
        .map_err(|_| filament_eval::result_wire::ResultWireError::Invalid)
}

fn result_u128(node: NodeRef<'_>) -> Result<u128, filament_eval::result_wire::ResultWireError> {
    let value = result_text(node)?;
    if value.is_empty()
        || (value.len() > 1 && value.starts_with('0'))
        || !value.bytes().all(|byte| byte.is_ascii_digit())
    {
        return Err(filament_eval::result_wire::ResultWireError::Invalid);
    }
    value
        .parse()
        .map_err(|_| filament_eval::result_wire::ResultWireError::Invalid)
}

fn result_index(node: NodeRef<'_>) -> Result<usize, filament_eval::result_wire::ResultWireError> {
    usize::try_from(result_count(node)?)
        .map_err(|_| filament_eval::result_wire::ResultWireError::Invalid)
}

fn write_optional_index<S: Sink + ?Sized>(
    index: Option<usize>,
    writer: &mut Writer<'_, S>,
) -> Result<(), filament_eval::result_wire::ResultWireError> {
    if let Some(index) = index {
        writer.string(&index.to_string())?;
    } else {
        writer.null()?;
    }
    Ok(())
}

fn read_optional_index(
    node: NodeRef<'_>,
) -> Result<Option<usize>, filament_eval::result_wire::ResultWireError> {
    match node.node() {
        Node::Null => Ok(None),
        Node::String(text)
            if !text.is_empty()
                && (text == "0" || !text.starts_with('0'))
                && text.bytes().all(|byte| byte.is_ascii_digit()) =>
        {
            text.parse()
                .map(Some)
                .map_err(|_| filament_eval::result_wire::ResultWireError::Invalid)
        }
        _ => Err(filament_eval::result_wire::ResultWireError::Invalid),
    }
}

fn value_wire_error(
    error: crate::value_wire::ValueWireError,
) -> filament_eval::result_wire::ResultWireError {
    match error {
        crate::value_wire::ValueWireError::Stopped(stop) => {
            filament_eval::result_wire::ResultWireError::Stopped(stop)
        }
        crate::value_wire::ValueWireError::Canonical(
            filament_canonical::Error::Allocation { requested }
            | filament_canonical::Error::ReservationDenied { requested },
        ) => filament_eval::result_wire::ResultWireError::Stopped(filament_exact::Stop::Physical(
            filament_exact::PhysicalStop::Allocation {
                requested_bytes: requested,
            },
        )),
        _ => filament_eval::result_wire::ResultWireError::Invalid,
    }
}

fn retain_text(
    scope: &mut filament_eval::result_wire::ResultReadScope<'_>,
    value: &str,
) -> Result<String, filament_eval::result_wire::ResultWireError> {
    use filament_eval::result_wire::ResultWireError;
    scope.bounds().check(
        filament_exact::LimitKind::TextInputBytes,
        filament_exact::length_amount(value.len()),
    )?;
    scope.retain_bytes(value.len())?;
    let mut retained = String::new();
    retained.try_reserve_exact(value.len()).map_err(|_| {
        ResultWireError::Stopped(filament_exact::Stop::Physical(
            filament_exact::PhysicalStop::Allocation {
                requested_bytes: value.len(),
            },
        ))
    })?;
    retained.push_str(value);
    Ok(retained)
}

fn retain_box<T>(
    scope: &mut filament_eval::result_wire::ResultReadScope<'_>,
    value: T,
) -> Result<Box<T>, filament_eval::result_wire::ResultWireError> {
    let requested_bytes = core::mem::size_of::<T>();
    scope.retain_bytes(requested_bytes)?;
    trybox::new(value).map_err(|_| {
        filament_eval::result_wire::ResultWireError::Stopped(filament_exact::Stop::Physical(
            filament_exact::PhysicalStop::Allocation { requested_bytes },
        ))
    })
}

#[cfg(test)]
mod stop_record_writer_tests {
    use super::{write_stop_record, WireLimits};
    use filament_canonical::{Limits, Writer};
    use filament_exact::{Bounds, Cancel, CancelCause, StopRecord, StorageBudget, StorageClass};
    use ix_trace_rs::trace;

    #[trace("FR-1059-AC-3", "FR-1059-AC-4")]
    #[test]
    fn direct_writer_matches_exact_stop_wire_shape() {
        let bounds = Bounds::new(crate::setting::default_value_limits(), Cancel::new());
        let storage = StorageBudget::new(StorageClass::Workspace, 1024);
        let record = StopRecord::search_limit("search.max_states", 7, 8);
        let mut bytes = Vec::new();
        let mut writer = Writer::new(&mut bytes, Limits::new(1024));

        write_stop_record(&record, &WireLimits::new(&bounds, &storage), &mut writer).unwrap();
        writer.finish().unwrap();

        assert_eq!(
            bytes,
            br#"{"bound":"7","call_stack":null,"cause":"search-limit","location":null,"needed":{"amount":"8","kind":"exact","unit":"count"},"position":null,"setting":"search.max_states"}"#
        );
    }

    #[trace("FR-1059-AC-3", "FR-1059-AC-4")]
    #[test]
    fn location_free_record_polls_before_writing() {
        let cancel = Cancel::new();
        cancel.cancel(CancelCause::Requested);
        let bounds = Bounds::new(crate::setting::default_value_limits(), cancel);
        let storage = StorageBudget::new(StorageClass::Workspace, 1024);
        let record = StopRecord::search_limit("search.max_states", 7, 8);
        let mut bytes = Vec::new();
        let mut writer = Writer::new(&mut bytes, Limits::new(1024));

        assert!(matches!(
            write_stop_record(&record, &WireLimits::new(&bounds, &storage), &mut writer),
            Err(filament_eval::result_wire::ResultWireError::Stopped(_))
        ));
        drop(writer);
        assert!(bytes.is_empty());
    }
}
