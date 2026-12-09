// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-103: the `requires` and `ensures` clauses a domain package authors on
//! its own operation, parsed by the caller and checked here.
//!
//! Intake keeps each clause's text ([`OperationContractClause`]) and does not
//! parse it. The compile driver parses it with the unit clause production
//! (`fsl_forms::parse_clause_text`) and hands the [`Expression`] to the
//! assembler through [`SelectedModel::operation_clauses`], so this layer takes
//! no dependency on S1. The assembler resolves each clause's operation into an
//! [`OperationClauseDeclaration`]; S3 checks it as a Boolean under the kind
//! FR-104 gives the position. A kept clause names no `using` profile, so it is
//! checked under the typer's profile-independent defaults. Checking yields a
//! refusal or nothing: a kept clause adds no checked state clause, claim or
//! requirement record.
//!
//! [`OperationContractClause`]: crate::model::domain_package::OperationContractClause
//! [`SelectedModel::operation_clauses`]: crate::model::intake::SelectedModel::operation_clauses

use filament_exact::EffectiveId;
use filament_semantic_value::location::{
    ExpressionLocation as Location, ExpressionOwner as Origin, OperationClauseKind,
};
use filament_semantic_value::temporal::StateClauseKind;

use super::observation::Observations;
use super::refusal::SemanticCheckRefusal;
use super::state_clause::{ClauseOperation, ClauseView, TypedStateClause};
use super::StatePredicate;
use crate::model::domain_package::ParsedOperationClause;
use crate::model::refusal::{MemberPath, MemberRoot};

/// A [`ParsedOperationClause`] with its operation resolved by the assembler.
#[derive(Clone, Debug)]
pub struct OperationClauseDeclaration {
    /// The clause as the driver parsed it.
    pub clause: ParsedOperationClause,
    /// The object type that owns the operation, and so binds `self`.
    pub context: EffectiveId,
    /// The operation, resolved in its owner's own declarations.
    pub operation: ClauseOperation,
}

impl OperationClauseDeclaration {
    /// Where the clause's checking refusals are located.
    pub(crate) fn origin(&self) -> Origin {
        Origin::ModelOperationClause {
            operation: self.clause.operation.node.clone(),
            kind: self.clause.kind,
            position: self.clause.position,
        }
    }

    /// The root location of the clause's expression.
    pub(crate) fn location(&self) -> Location {
        Location::root(self.origin())
    }

    /// What the family check reads: a `requires` is a precondition and an
    /// `ensures` a postcondition, with no profile selected.
    pub(crate) fn view(&self) -> ClauseView<'_> {
        ClauseView {
            source_owner: None,
            kind: match self.clause.kind {
                OperationClauseKind::Requires => StateClauseKind::Precondition,
                OperationClauseKind::Ensures => StateClauseKind::Postcondition,
            },
            complete_value: false,
            context: Some(self.context.clone()),
            receiver: Some((
                "self",
                filament_exact::ValueType::Reference(self.context.clone()),
            )),
            operation: Some(&self.operation),
            authored_operation: None,
            context_population: None,
            frame_population: None,
            binders: &[],
            presence_places: &[],
            body: &self.clause.expression,
        }
    }
}

/// One model operation contract that type checking retained for evaluation by
/// an operation run (FR-702). It keeps the authored operation-clause
/// identity beside the checked body; unlike a unit state clause it is not a
/// declaration in the emitted checked package.
pub struct CheckedOperationClause {
    operation: filament_checked::key::DeclarationKey,
    declaring: EffectiveId,
    operation_name: String,
    kind: OperationClauseKind,
    position: usize,
    artifact: Option<String>,
    span: Option<fsl_foundation::source::LocatedSpan>,
    origin: Origin,
    member: MemberPath,
    parameters: Vec<(String, filament_exact::ValueType)>,
    body: filament_checked::CheckedBody,
    observations: Observations,
    slots: usize,
    has_result: bool,
}

filament_semantic_value::debug_with_struct!(CheckedOperationClause, "CheckedOperationClause" { operation: plain, declaring: plain, operation_name: plain, kind: plain, position: plain, artifact: plain, span: plain, origin: plain, member: plain, parameters: plain, body: plain, observations: plain, slots: plain, has_result: plain });

impl CheckedOperationClause {
    pub(crate) fn new(declaration: &OperationClauseDeclaration, typed: TypedStateClause) -> Self {
        let TypedStateClause {
            parameters,
            body,
            observations,
            slots,
            has_result,
            ..
        } = typed;
        Self {
            operation: declaration.clause.operation.clone(),
            declaring: declaration.operation.declaring.clone(),
            operation_name: declaration.operation.declaration.name().to_owned(),
            kind: declaration.clause.kind,
            position: declaration.clause.position,
            artifact: declaration.clause.artifact.clone(),
            span: declaration.clause.span,
            origin: declaration.origin(),
            member: MemberPath::new(MemberRoot::Operation)
                .name(match declaration.clause.kind {
                    OperationClauseKind::Requires => "pre",
                    OperationClauseKind::Ensures => "post",
                })
                .index(declaration.clause.position),
            parameters,
            body,
            observations,
            slots,
            has_result,
        }
    }

    /// The domain operation's declaration key.
    pub fn operation(&self) -> &filament_checked::key::DeclarationKey {
        &self.operation
    }

    /// The type that declares the operation.
    pub fn declaring(&self) -> &EffectiveId {
        &self.declaring
    }

    /// The operation's declared name.
    pub fn operation_name(&self) -> &str {
        &self.operation_name
    }

    /// Whether this is a `requires` or `ensures` clause.
    pub fn kind(&self) -> OperationClauseKind {
        self.kind
    }

    /// The clause's zero-based position in its operation's list.
    pub fn position(&self) -> usize {
        self.position
    }

    /// The source artifact identity of the kept clause, when supplied.
    pub fn artifact(&self) -> Option<&str> {
        self.artifact.as_deref()
    }

    /// The kept clause's source span, when supplied.
    pub fn span(&self) -> Option<fsl_foundation::source::LocatedSpan> {
        self.span
    }

    /// The FR-103 model-operation-clause origin used for evaluation reporting.
    pub fn origin(&self) -> &Origin {
        &self.origin
    }

    /// The authored operation member, such as `Operation.pre[0]`.
    pub fn member(&self) -> &MemberPath {
        &self.member
    }

    /// `self`, then `result` when bound, then the operation parameters.
    pub fn parameters(&self) -> &[(String, filament_exact::ValueType)] {
        &self.parameters
    }

    /// Whether slot 1 binds the operation result.
    pub fn binds_result(&self) -> bool {
        self.has_result
    }

    /// Every model read's observation, by expression location.
    pub fn reads(
        &self,
    ) -> impl Iterator<
        Item = (
            &filament_semantic_value::location::ExpressionLocation,
            crate::model::clause_observation::Observation,
        ),
    > {
        self.observations.iter()
    }

    /// The original checked operation's read authority. A native diagnostic
    /// invocation borrows this table instead of constructing another evaluator
    /// view or copying expression locations. Lookup policy stays with its caller.
    pub fn read_observations(
        &self,
    ) -> &std::collections::BTreeMap<
        filament_semantic_value::location::ExpressionLocation,
        crate::model::clause_observation::Observation,
    > {
        self.observations.as_map()
    }

    /// Project the evaluator data while leaving this clause's authored
    /// origin, member path, and source location on the FSL record.
    pub fn evaluator_view(
        &self,
    ) -> filament_checked::model::operation_clause::CheckedOperationClause {
        use filament_checked::construct;
        use filament_checked::model::observation::Observation as EvaluatorObservation;

        let observations = self
            .reads()
            .map(|(location, observation)| {
                let observation = match observation {
                    crate::model::clause_observation::Observation::Current => {
                        EvaluatorObservation::Current
                    }
                    crate::model::clause_observation::Observation::Pre => EvaluatorObservation::Pre,
                    crate::model::clause_observation::Observation::Post => {
                        EvaluatorObservation::Post
                    }
                };
                (location.clone(), observation)
            })
            .collect();
        construct::checked_operation_clause(
            self.operation.clone(),
            self.declaring.clone(),
            self.operation_name.clone(),
            self.kind,
            self.position,
            self.parameters.clone(),
            self.body.clone(),
            construct::observations(observations),
            self.slots,
            self.has_result,
        )
    }
}

impl StatePredicate for CheckedOperationClause {
    fn body(&self) -> Option<filament_checked::CheckedNode<'_>> {
        Some(self.body.root())
    }

    fn slots(&self) -> usize {
        self.slots
    }
}

impl SemanticCheckRefusal {
    /// The operation a refusal in a kept `requires`/`ensures` clause is
    /// about, by its declaration node identity; `None` for a refusal located
    /// anywhere else.
    #[must_use]
    pub fn operation_node(&self) -> Option<&str> {
        match &self.location.origin {
            Origin::ModelOperationClause { operation, .. } => Some(operation),
            _ => None,
        }
    }

    /// The member a refusal in a kept `requires`/`ensures` clause is
    /// located at, spelled as TC-235 does: `Operation.pre[k]` for the
    /// operation's k-th `requires` and `Operation.post[k]` for its k-th
    /// `ensures`; `None` for a refusal located anywhere else.
    #[must_use]
    pub fn operation_member(&self) -> Option<MemberPath> {
        match &self.location.origin {
            Origin::ModelOperationClause { kind, position, .. } => {
                let list = match kind {
                    OperationClauseKind::Requires => "pre",
                    OperationClauseKind::Ensures => "post",
                };
                Some(
                    MemberPath::new(MemberRoot::Operation)
                        .name(list)
                        .index(*position),
                )
            }
            _ => None,
        }
    }
}
