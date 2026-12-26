// SPDX-License-Identifier: AGPL-3.0-or-later
//! The fixtures the stack-safe tests of the timed-model walks share
//! (FR-356-AC-11, TC-902): a model with one object type, clock places, and
//! located expression trees built node by node, so a test runs a walk over
//! an expression of any depth without the checker's earlier stages.

use filament_checked::model::timed::ClockPlaceStep;
use std::collections::BTreeMap;

use filament_checked::key::DeclarationKey;
use filament_checked::model::domain_package::DomainPackageRef;
use filament_exact::EffectiveId;
use fsl_forms::{
    ExprId, ExprNode, Expression, ExpressionBuilder, ExpressionForm, ExpressionSpans, NameForm,
};
use fsl_foundation::Span;

use super::super::assemble::ClockReadingDeclaration;
use super::super::lowering::AdmittedModel;
use super::super::model_spelling::ModelSpellings;
use super::super::time_units::TimeUnits;
use super::reading::Declarations;
use crate::check::test_exact::{bounds, exact, storage};
use super::{ClockFieldDraft, Clocks, Located};
use crate::model::accounting::ModelNormalizationLimits;
use crate::model::domain_package::{DomainPackage, DomainPackageRecord, ObjectTypeRecord};
use crate::model::normalize::{normalize, NormalizeOutcome};

const PACKAGE: &str = "acme/orders";

fn key(name: &str) -> DeclarationKey {
    DeclarationKey {
        package: PACKAGE.to_owned(),
        node: format!("ix://acme/orders/{name}"),
    }
}

/// A model with the one object type `Call`, and its effective identity.
pub(super) struct Fixture {
    pub(super) model: AdmittedModel,
    pub(super) context: EffectiveId,
}

impl Fixture {
    pub(super) fn new() -> Self {
        let package = DomainPackage::new(
            DomainPackageRef {
                identity: PACKAGE.to_owned(),
            },
            vec![DomainPackageRecord::ObjectType(ObjectTypeRecord {
                key: key("Call"),
                interface_features: None,
                abstract_type: false,
                supertypes: Vec::new(),
            })],
        );
        let NormalizeOutcome::Completed(view) =
            normalize(
            &package,
            ModelNormalizationLimits::UNLIMITED,
            bounds(),
            storage(),
        )
        else {
            panic!("the package normalizes");
        };
        let model = AdmittedModel::new(&package, &view, bounds(), storage())
            .expect("the view is the package's own");
        let context = view.type_identities()[&key("Call")].clone();
        Self { model, context }
    }

    /// A clock place of `Call` at `path`.
    pub(super) fn place(&self, name: &str, path: Vec<ClockPlaceStep>) -> ClockFieldDraft {
        ClockFieldDraft {
            owner: self.context.clone(),
            field: key(&format!("Call/{name}")),
            path,
            name: name.to_owned(),
            aliases: Vec::new(),
            bit: false,
            guarded: false,
            rows: Vec::new(),
        }
    }

    /// The place of the elements of the clock collection field `field`: the
    /// field, then a slot of an unbounded sequence.
    pub(super) fn slot_place(&self, field: &str) -> ClockFieldDraft {
        self.place(
            field,
            vec![
                ClockPlaceStep::Field(field.to_owned()),
                ClockPlaceStep::Slot(filament_checked::construct::clock_collection_shape(
                    true, false, 0, None, false,
                )),
            ],
        )
    }

    /// Run `body` over the clocks `fields` of the model, with `declared` the
    /// unit's clock-reading declarations.
    pub(super) fn with_clocks<R>(
        &self,
        declared: &[ClockReadingDeclaration],
        fields: Vec<ClockFieldDraft>,
        body: impl FnOnce(&Clocks<'_>) -> R,
    ) -> R {
        let units = TimeUnits::default();
        let spellings = ModelSpellings::default();
        let owners = BTreeMap::new();
        let models = std::slice::from_ref(&self.model);
        let declarations = Declarations::new(declared, models, &spellings, &owners);
        let clocks = Clocks {
            model: &self.model,
            fields,
            units: &units,
            target: None,
            rational_bits: 64,
            declarations: &declarations,
            exact: exact(),
        };
        body(&clocks)
    }
}

/// An expression built node by node, children first; the root is the last
/// node pushed.
#[derive(Default)]
pub(super) struct Tree(ExpressionBuilder);

impl Tree {
    pub(super) fn new() -> Self {
        Self::default()
    }

    pub(super) fn push(&mut self, node: ExprNode) -> ExprId {
        self.0.push(node).expect("a node over unclaimed children")
    }

    /// The name `name`.
    pub(super) fn name(&mut self, name: &str) -> ExprId {
        self.push(ExprNode::Name(NameForm {
            name: name.to_owned(),
            segments: Box::new([name.to_owned()]),
            span: Span { start: 0, end: 0 },
        }))
    }

    /// A call of `name` over `arguments`.
    pub(super) fn call(&mut self, name: &str, arguments: Vec<ExprId>) -> ExprId {
        self.push(ExprNode::Call {
            name: NameForm {
                name: name.to_owned(),
                segments: Box::new([name.to_owned()]),
                span: Span { start: 0, end: 0 },
            },
            arguments,
        })
    }

    /// The tree as an expression, for a declaration body.
    pub(super) fn expression(self) -> Expression {
        self.0
            .build()
            .expect("every node but the root has a parent")
    }

    /// `self.field`.
    pub(super) fn self_field(&mut self, field: &str) -> ExprId {
        let receiver = self.push(ExprNode::SelfRef);
        self.field(receiver, field)
    }

    /// `operand.field`.
    pub(super) fn field(&mut self, operand: ExprId, field: &str) -> ExprId {
        self.push(ExprNode::Field {
            operand,
            field: field.to_owned(),
            member_span: None,
        })
    }

    /// The tree with its nodes' spans at the point of each node's index.
    pub(super) fn form(self) -> ExpressionForm {
        let expression: Expression = self
            .0
            .build()
            .expect("every node but the root has a parent");
        let spans = ExpressionSpans::at_point(&expression, 0).expect("spans fit");
        ExpressionForm { expression, spans }
    }
}

/// `form` located with no clock read: each node's span is the point of its
/// index, so a refusal names the node it is at. A test sets the reads it
/// wants through the fields of the result.
pub(super) fn located(form: &ExpressionForm) -> Located<'_> {
    Located {
        form,
        spans: (0..form.expression.len())
            .map(|at| Span { start: at, end: at })
            .collect(),
        binders: Vec::new(),
        clock: Vec::new(),
        option: Vec::new(),
        bits: Vec::new(),
        parameter: Vec::new(),
        parameters: Vec::new(),
        first: Vec::new(),
        presence_first: Vec::new(),
        data_presence: Vec::new(),
        unread: Vec::new(),
    }
}

/// Run `body` over the world `check_part` reads: a checking context of an
/// empty scope, and a clause about the model's `Call` with a no-op
/// operation.
pub(super) fn with_checking<R>(
    fixture: &Fixture,
    body: impl FnOnce(
        &super::Checking<'_, '_>,
        &super::StateClauseDeclaration,
        &super::ClauseOperation,
        &super::ClauseDeclarations<'_>,
        &mut crate::family::CheckContext<'_, super::ClauseDeclarations<'_>>,
    ) -> R,
) -> R {
    use filament_semantic_value::selection::ProfileSelection;
    use filament_semantic_value::temporal::StateClauseKind;
    use fsl_forms::DeclarationSpans;
    use fsl_foundation::selection::AuthoredProfileSelection;

    use super::super::family::fixtures::{empty_scope, root_location};
    use super::{Checking, ClauseDeclarations, StateClauseDeclaration};
    use crate::family::{CheckContext, DiagnosticSink, FamilyContractStageLimits, ScopeStack};

    let scope = empty_scope();
    let signatures = Default::default();
    let location = root_location();
    let models = std::slice::from_ref(&fixture.model);
    let declarations = ClauseDeclarations {
        scope: &scope,
        signatures: &signatures,
        dispatch_tables: &[],
        models,
        checking_limits: Default::default(),
        location: &location,
        nodes_used: 0,
        cancel: None,
        staged: None,
        unit: None,
        preconditions: &[],
    };
    let checking = Checking {
        declarations: &declarations,
        state_clauses: &[],
        complete_value: false,
        presence_places: &[],
    };
    let mut tree = Tree::new();
    tree.push(ExprNode::Boolean(true));
    let form = tree.form();
    let point = Span { start: 0, end: 0 };
    let clause = StateClauseDeclaration {
        record_owner: None,
        kind: StateClauseKind::Precondition,
        name: "clause".to_owned(),
        source_owner: None,
        name_span: point,
        authored_operation: None,
        selection: AuthoredProfileSelection {
            selection: ProfileSelection {
                alias: "v".to_owned(),
                identity: "profile".to_owned(),
            },
            span: point,
            identity_span: point,
        },
        context: fixture.context.clone(),
        operation: None,
        operation_key: None,
        execution_point: None,
        context_population: None,
        frame_population: None,
        body: form.expression,
        spans: DeclarationSpans {
            declaration: point,
            body: form.spans,
            measure: None,
        },
        presence_places: Vec::new(),
        presence_only_postcondition: false,
    };
    let operation = filament_checked::construct::clause_operation(
        fixture.context.clone(),
        filament_checked::construct::operation_declaration(
            "send",
            Vec::new(),
            None,
            filament_checked::model::domain_package::OperationEffect::default(),
        ),
    );
    let mut exec = crate::check::stage_exec::StageExec::roomy();
    let mut diagnostics = DiagnosticSink::default();
    let mut scopes = ScopeStack::default();
    let mut cx = CheckContext::new(
        &declarations,
        FamilyContractStageLimits {
            input_bytes: u64::MAX,
            node_count: u64::MAX,
        },
        &mut exec,
        &mut diagnostics,
        &mut scopes,
    );
    body(&checking, &clause, &operation, &declarations, &mut cx)
}
