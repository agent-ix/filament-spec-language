// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-031 SW-5 and SW-13: the separating-witness vocabulary the S6a
//! evaluator, the replay facade and its consumers share -- FSpec FR-207's
//! runtime value path, for the subjects and steps a state clause's domain
//! uses, and FR-268's separation-check steps.

use alloc::{string::String, vec::Vec};
use filament_exact::ObjectReference;
use filament_semantic_value::provenance::OccurrenceKey;
use ix_trace_rs::implements;

/// FSpec FR-207's selected observation identity: the authority-qualified
/// identity of the snapshot a value is read under.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct ObservationIdentity {
    /// The `authority` label.
    pub authority: String,
    /// The `identity` label.
    pub identity: String,
}

/// FSpec FR-323's function-replay invocation document identity. Unlike an
/// [`ObservationIdentity`], this retains the complete four-label reference
/// so function parameter provenance cannot collapse distinct revisions.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct InvocationDocumentRef {
    /// The authority label.
    pub authority: String,
    /// The document identity label.
    pub identity: String,
    /// The revision namespace label.
    pub revision_namespace: String,
    /// The revision label.
    pub revision: String,
}

impl InvocationDocumentRef {
    /// Whether every required label is non-empty.
    #[implements("FSpec-FR-323-AC-50")]
    pub fn is_named(&self) -> bool {
        !self.authority.is_empty()
            && !self.identity.is_empty()
            && !self.revision_namespace.is_empty()
            && !self.revision.is_empty()
    }
}

/// One binding of a declared invocation that can root a runtime value path.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum InvocationBinding {
    /// A named parameter binding, preserving its exact declared spelling.
    Parameter(String),
    /// The invocation's result binding.
    Result,
    /// The receiver binding `self`, for a context with no object identity.
    Receiver,
}

/// FSpec FR-207's root subject, for the subjects a state clause's domain
/// collection can have.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum ValuePathSubject {
    /// A declared object identity (FSpec FR-204): a collection stored in a
    /// member of that object.
    Object(ObjectReference),
    /// A binding of one declared invocation. The receiver form is used for
    /// state-machine contexts, which have no declared object identity.
    Invocation {
        /// The invocation document's authority-qualified identity.
        invocation: ObservationIdentity,
        /// The binding within that invocation.
        binding: InvocationBinding,
    },
    /// A parameter, result or receiver path selected by a function replay's
    /// exact four-label invocation document identity (FSpec FR-207-AC-13).
    FunctionInvocation {
        /// The source-selected invocation document identity.
        invocation: InvocationDocumentRef,
        /// The binding within that invocation.
        binding: InvocationBinding,
    },
    /// A built collection: the occurrence key of the expression that builds
    /// the collection inside the evaluated claim (FSpec FR-207-AC-9).
    Built(OccurrenceKey),
}

/// FSpec FR-207's traversal steps a state clause's domain path uses.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum ValuePathStep {
    /// A declared field of a record, by its exact spelling.
    Field(String),
    /// The payload of a present optional value.
    OptionValue,
    /// A declared model member, by its exact spelling.
    Member(String),
    /// The element at this zero-based position of a collection.
    Index(u64),
    /// The object a reference value refers to, by its declared object
    /// identity (FSpec FR-207's object-reference selection).
    Reference(ObjectReference),
}

/// FSpec FR-207's runtime value path: a root (the observation and the
/// subject) and an ordered sequence of traversal steps.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct RuntimeValuePath {
    /// The observation the value is read under.
    pub observation: ObservationIdentity,
    /// The root subject.
    pub subject: ValuePathSubject,
    /// The traversal from the subject.
    pub steps: Vec<ValuePathStep>,
}

/// FR-268's separation-check steps (ADR-031 SW-13).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SeparationStep {
    /// Step 1: the deciding quantifier is a `forall` or `exists`
    /// occurrence on the clause's claim.
    Quantifier,
    /// Step 2: the quantifier's domain evaluates.
    Domain,
    /// Step 3: the element at the index is at the value path and equals
    /// the deciding element.
    Element,
    /// Step 4: the body, bound to the element, separates.
    Body,
}

#[cfg(test)]
mod invocation_document_ref_tests {
    use ix_trace_rs::trace;

    use super::InvocationDocumentRef;

    fn reference() -> InvocationDocumentRef {
        InvocationDocumentRef {
            authority: "agent-ix".to_owned(),
            identity: "ix://test/invocation".to_owned(),
            revision_namespace: "git".to_owned(),
            revision: "0123456789abcdef0123456789abcdef01234567".to_owned(),
        }
    }

    /// FSpec FR-323-AC-50: a selected invocation reference requires all four
    /// nonempty document labels.
    #[trace("FSpec-FR-323-AC-50")]
    #[test]
    fn invocation_document_ref_requires_each_label() {
        let complete = reference();
        assert!(complete.is_named());

        for label in ["authority", "identity", "revision_namespace", "revision"] {
            let mut incomplete = complete.clone();
            match label {
                "authority" => incomplete.authority.clear(),
                "identity" => incomplete.identity.clear(),
                "revision_namespace" => incomplete.revision_namespace.clear(),
                "revision" => incomplete.revision.clear(),
                _ => unreachable!("the test lists the four reference labels"),
            }
            assert!(!incomplete.is_named(), "{label} must be nonempty");
        }
    }
}
