// SPDX-License-Identifier: AGPL-3.0-or-later
//! The checked facts of source-object members and operations that ride beside
//! an emission's IR rows (FR-531, FR-569).

/// The FR-531 member facts retained for each source-object member while its
/// IR witness is reduced to name, target node and optionality. A source-object
/// identity row constructor needs these exact checked facts to write
/// `identities.json` without rebuilding member identity from display text.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SourceObjectMemberFacts {
    /// The exact original declaration identity of the field.
    pub original_member_identity: Box<str>,
    /// The admitted member name.
    pub admitted_name: Box<str>,
    /// The field's checked required/optional presence.
    pub presence: filament_exact::Presence,
    /// The field's checked original value type; `None` for a clock entry,
    /// which has no Exact value type.
    pub value_type: Option<filament_exact::ValueType>,
}

/// One operation a source object type itself declares, as its FR-569
/// "Source-object identity rows" `operations` entry carries it. The IR row
/// type has no operations member, so these ride beside the rows, aligned
/// one-for-one with them.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SourceObjectOperationFacts {
    /// The operation's source identity, `<type>::<operation>`.
    pub identity: Box<str>,
    /// Whether the operation is a query: it has a result and an empty effect.
    pub query: bool,
}
