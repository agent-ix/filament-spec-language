// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1064: the S3 check of an authored `induction` declaration, the native
//! carrier of FSpec FR-347's base case, inductive step and well-founded order.
//!
//! [`SourceCheckedGraph::check_declared_inductions`] resolves the property, base,
//! step and order each declaration names against the unit's own functions and
//! checks the shape each needs. It produces one [`CheckedInduction`] per
//! declaration, or the first refusal of each declaration that is refused. The
//! check never discharges the obligation and never classifies the domain: the
//! authored order is what admits it, and proving or refuting is the
//! induction-capable backend's work.

use filament_exact::{NodeKey, ValueType};
use filament_semantic_value::location::{
    ExpressionLocation as Location, ExpressionOwner as Origin,
};
use fsl_forms::{DeclaredName, InductionDeclarationForm, InductionMemberKind};
use fsl_foundation::{Code, Span};
use ix_trace_rs::implements;

use super::{Signature, SourceCheckedGraph};

/// What a refused name or shape was written for.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum InductionName {
    /// The `of P` property predicate.
    Property,
    /// The `base B;` member.
    Base,
    /// The `step S;` member.
    Step,
    /// The `order O;` member.
    Order,
}

/// Why S3 refused an authored `induction` declaration (FR-1064). Every
/// variant names the span of what it refuses.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum InductionRefusal {
    /// The declaration writes no member of this kind.
    MissingMember {
        /// The kind of member that is missing.
        kind: InductionMemberKind,
        /// The span of the declaration's name.
        span: Span,
    },
    /// The declaration writes two members of one kind.
    DuplicateMember {
        /// The repeated kind.
        kind: InductionMemberKind,
        /// The span of the first member.
        first: Span,
        /// The span of the second member.
        second: Span,
    },
    /// Two package declarations use the same induction name.
    DuplicateName {
        /// The repeated induction name.
        name: String,
        /// The first declaration's name span.
        first: Span,
        /// The repeated declaration's name span.
        second: Span,
    },
    /// Two valid declarations target the same property node.
    DuplicateProperty {
        /// The first induction's name.
        first: String,
        /// The later induction's name.
        second: String,
        /// The later name's span.
        span: Span,
    },
    /// A name that resolves to no function of the unit.
    MissingName {
        /// What the name was written for.
        what: InductionName,
        /// The name as written.
        name: String,
        /// The span of the name.
        span: Span,
    },
    /// A name that must be a `predicate` resolves to a function that is not
    /// one.
    NotPredicate {
        /// What the name was written for.
        what: InductionName,
        /// The name as written.
        name: String,
        /// The span of the name.
        span: Span,
    },
    /// The `order` function's result is not an integer type, so it is not a
    /// well-founded order (FR-218-AC-43).
    OrderNotWellFounded {
        /// The name as written.
        name: String,
        /// The span of the name.
        span: Span,
    },
    /// A declaration whose parameter list does not have the arity and types
    /// its role needs.
    Shape {
        /// What the declaration was written for.
        what: InductionName,
        /// The name as written.
        name: String,
        /// The span of the name.
        span: Span,
    },
}

impl InductionRefusal {
    /// The catalog code.
    #[implements("FR-1064-AC-11")]
    pub fn code(&self) -> Code {
        match self {
            Self::MissingName { .. } => Code::MissingDeclaration,
            Self::DuplicateName { .. } | Self::DuplicateProperty { .. } => {
                Code::ConflictingDeclaration
            }
            Self::MissingMember { .. }
            | Self::DuplicateMember { .. }
            | Self::NotPredicate { .. }
            | Self::OrderNotWellFounded { .. }
            | Self::Shape { .. } => Code::InvalidModelBinding,
        }
    }

    /// The catalog cause.
    #[implements("FR-1064-AC-11")]
    pub fn cause(&self) -> &'static str {
        match self {
            Self::MissingName { .. } => "missing-name",
            Self::DuplicateName { .. } | Self::DuplicateProperty { .. } => "duplicate-declaration",
            Self::MissingMember { .. }
            | Self::DuplicateMember { .. }
            | Self::NotPredicate { .. }
            | Self::OrderNotWellFounded { .. }
            | Self::Shape { .. } => "malformed-declaration",
        }
    }

    /// The span of what the refusal names.
    #[implements("FR-1064-AC-11")]
    pub fn span(&self) -> Span {
        match self {
            Self::MissingMember { span, .. }
            | Self::DuplicateProperty { span, .. }
            | Self::MissingName { span, .. }
            | Self::NotPredicate { span, .. }
            | Self::OrderNotWellFounded { span, .. }
            | Self::Shape { span, .. } => *span,
            Self::DuplicateMember { second, .. } | Self::DuplicateName { second, .. } => *second,
        }
    }
}

/// One admitted `induction` declaration (FR-1064): the nodes of the property,
/// base, step and order functions the backend's induction obligation is built
/// from.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckedInduction {
    name: String,
    property: NodeKey,
    base: NodeKey,
    step: NodeKey,
    order: NodeKey,
    span: Span,
}

impl CheckedInduction {
    /// The declared name.
    pub fn name(&self) -> &str {
        &self.name
    }

    /// The node of the property predicate.
    pub fn property(&self) -> &NodeKey {
        &self.property
    }

    /// The node of the base predicate.
    pub fn base(&self) -> &NodeKey {
        &self.base
    }

    /// The node of the step predicate.
    pub fn step(&self) -> &NodeKey {
        &self.step
    }

    /// The node of the order function.
    pub fn order(&self) -> &NodeKey {
        &self.order
    }

    /// The span of the whole declaration.
    pub fn span(&self) -> Span {
        self.span
    }
}

/// The `Origin::TypeDeclaration` name an `induction` declaration is located
/// under. `Origin` is the kernel's closed enum, which has no induction
/// variant, so the declaration kind rides in the name; the space keeps it from
/// naming a declared type.
pub(crate) fn declaration_origin(name: &str) -> String {
    format!("induction {name}")
}

/// Whether `result` is a well-founded order's value type (FR-218-AC-43).
fn is_integer_type(result: &ValueType) -> bool {
    matches!(result, ValueType::Integer | ValueType::Int(_))
}

impl SourceCheckedGraph {
    /// The V2 declaration key used by both emission and induction selection,
    /// built under `bounds` and `storage`.
    ///
    /// # Errors
    ///
    /// The [`filament_exact::Stop`] of building the key.
    #[implements("FR-1064-AC-10", "FSpec-FR-347-AC-2")]
    pub fn induction_identity(
        &self,
        declaration: &CheckedInduction,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<NodeKey, filament_exact::Stop> {
        use filament_exact::PathSegment;
        let mut path = vec![
            PathSegment::Text("relation".into()),
            PathSegment::Text("induction".into()),
            PathSegment::Text(declaration.name().into()),
        ];
        path.extend(
            [
                declaration.property(),
                declaration.base(),
                declaration.step(),
                declaration.order(),
            ]
            .map(|target| PathSegment::Node(target.clone())),
        );
        super::structural_node_key(self.checked().package_name(), path, 0, bounds, storage)
    }

    /// FR-1064: the unit's checked `induction` declarations, in declaration
    /// order.
    pub fn inductions(&self) -> &[CheckedInduction] {
        &self.inductions
    }

    /// Where a refusal in the `index`th `induction` declaration is located.
    pub(super) fn induction_location(&self, index: usize) -> Location {
        Location::root(Origin::TypeDeclaration {
            name: self
                .induction_forms
                .get(index)
                .map(|declaration| declaration_origin(&declaration.name.name))
                .unwrap_or_default(),
        })
    }

    /// FR-1064 over every `induction` declaration. A declaration's first
    /// refusal is reported with its index; a declaration that checks is
    /// produced.
    ///
    /// # Errors
    ///
    /// Each declaration's first refusal, in declaration order.
    #[implements("FR-1064-AC-9", "FR-1064-AC-11")]
    pub(super) fn check_declared_inductions(
        &self,
    ) -> Result<Vec<CheckedInduction>, Vec<(usize, InductionRefusal)>> {
        let mut checked = Vec::new();
        let mut refusals = Vec::new();
        let mut names = std::collections::BTreeMap::new();
        let mut properties = std::collections::BTreeMap::new();
        for (index, form) in self.induction_forms.iter().enumerate() {
            if let Some(first) = names.insert(form.name.name.clone(), form.name.span) {
                refusals.push((
                    index,
                    InductionRefusal::DuplicateName {
                        name: form.name.name.clone(),
                        first,
                        second: form.name.span,
                    },
                ));
                continue;
            }
            match self.check_induction(form) {
                Ok(induction) => match properties.entry(induction.property.clone()) {
                    std::collections::btree_map::Entry::Vacant(slot) => {
                        slot.insert(&form.name.name);
                        checked.push(induction);
                    }
                    std::collections::btree_map::Entry::Occupied(slot) => refusals.push((
                        index,
                        InductionRefusal::DuplicateProperty {
                            first: (*slot.get()).clone(),
                            second: form.name.name.clone(),
                            span: form.name.span,
                        },
                    )),
                },
                Err(refusal) => refusals.push((index, refusal)),
            }
        }
        if refusals.is_empty() {
            Ok(checked)
        } else {
            Err(refusals)
        }
    }

    /// The signature and node of the function `name` resolves to.
    fn induction_target(
        &self,
        what: InductionName,
        name: &DeclaredName,
    ) -> Result<(&Signature, NodeKey), InductionRefusal> {
        let missing = || InductionRefusal::MissingName {
            what,
            name: name.name.clone(),
            span: name.span,
        };
        let (signature, function) = self.function(&name.name).ok_or_else(missing)?;
        Ok((signature, function.identity().clone()))
    }

    /// As [`Self::induction_target`], for a role that must be a `predicate`.
    fn induction_predicate(
        &self,
        what: InductionName,
        name: &DeclaredName,
    ) -> Result<(&Signature, NodeKey), InductionRefusal> {
        let target = self.induction_target(what, name)?;
        if self.predicate_names.contains(&name.name) {
            Ok(target)
        } else {
            Err(InductionRefusal::NotPredicate {
                what,
                name: name.name.clone(),
                span: name.span,
            })
        }
    }

    #[implements(
        "FR-1064-AC-3",
        "FR-1064-AC-4",
        "FR-1064-AC-5",
        "FR-1064-AC-6",
        "FR-1064-AC-7",
        "FR-1064-AC-8"
    )]
    fn check_induction(
        &self,
        form: &InductionDeclarationForm,
    ) -> Result<CheckedInduction, InductionRefusal> {
        // Exactly one member of each kind.
        let mut members: [Option<&DeclaredName>; 3] = [None; 3];
        let mut spans: [Option<Span>; 3] = [None; 3];
        for member in &form.members {
            let slot = member.kind as usize;
            if let Some(first) = spans[slot] {
                return Err(InductionRefusal::DuplicateMember {
                    kind: member.kind,
                    first,
                    second: member.span,
                });
            }
            spans[slot] = Some(member.span);
            members[slot] = Some(&member.target);
        }
        let member = |kind: InductionMemberKind| {
            members[kind as usize].ok_or(InductionRefusal::MissingMember {
                kind,
                span: form.name.span,
            })
        };
        let base_name = member(InductionMemberKind::Base)?;
        let step_name = member(InductionMemberKind::Step)?;
        let order_name = member(InductionMemberKind::Order)?;

        let (property_signature, property) =
            self.induction_predicate(InductionName::Property, &form.property)?;
        let [(_, domain)] = &property_signature.parameters[..] else {
            return Err(InductionRefusal::Shape {
                what: InductionName::Property,
                name: form.property.name.clone(),
                span: form.property.span,
            });
        };
        let shaped = |what: InductionName, name: &DeclaredName, signature: &Signature, arity| {
            let fits = signature.parameters.len() == arity
                && signature.parameters.iter().all(|(_, ty)| ty == domain);
            fits.then_some(()).ok_or_else(|| InductionRefusal::Shape {
                what,
                name: name.name.clone(),
                span: name.span,
            })
        };
        let (base_signature, base) = self.induction_predicate(InductionName::Base, base_name)?;
        shaped(InductionName::Base, base_name, base_signature, 1)?;
        let (step_signature, step) = self.induction_predicate(InductionName::Step, step_name)?;
        shaped(InductionName::Step, step_name, step_signature, 2)?;
        let (order_signature, order) = self.induction_target(InductionName::Order, order_name)?;
        if !is_integer_type(&order_signature.result) {
            return Err(InductionRefusal::OrderNotWellFounded {
                name: order_name.name.clone(),
                span: order_name.span,
            });
        }
        shaped(InductionName::Order, order_name, order_signature, 1)?;
        Ok(CheckedInduction {
            name: form.name.name.clone(),
            property,
            base,
            step,
            order,
            span: form.span,
        })
    }
}
