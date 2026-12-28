// SPDX-License-Identifier: AGPL-3.0-or-later
//! Lowering and keying of checked function declarations.

use super::{
    identifiers, qualified_name, Binder, BinderSite, Binders, BindingValue, BodyTerm, CapturedLeaf,
    FunctionInput, GroupTerm, Lowering, MemberTerm, NodeKind, NodeRef, NodeTag, OccurrenceRole,
    SemanticCheckRefusal, ValueType, FUNCTION_BODY, FUNCTION_PARAMETERS,
};

impl Lowering<'_> {
    /// Lower and key `function`, whose callees outside its group are
    /// already lowered.
    pub(crate) fn function(
        &mut self,
        index: usize,
        function: &FunctionInput<'_>,
    ) -> Result<NodeRef, SemanticCheckRefusal> {
        let mut parameters = Vec::with_capacity(function.parameters.len());
        for (level, (name, value_type)) in function.parameters.iter().enumerate() {
            let target = function.population_targets.get(level).cloned().flatten();
            let type_key = self.binder_ref(value_type, target, function.location)?;
            let key = self.parameter_ref(name, level, type_key.clone(), function.location)?;
            if let Some(span) = function.parameter_spans.and_then(|spans| spans.get(level)) {
                self.parameter_spans.insert(
                    BinderSite {
                        binder: function.location.clone(),
                        slot: level,
                    },
                    *span,
                );
            }
            self.record(
                type_key.clone(),
                OccurrenceRole::Type,
                function.location.clone(),
            )?;
            self.record_binder(
                BinderSite {
                    binder: function.location.clone(),
                    slot: level,
                },
                key.clone(),
            );
            parameters.push(Binder {
                slot: level,
                parameter: key,
                semantic_type: type_key,
            });
        }
        let result = self.binder_ref(
            function.result,
            function.result_population_target.clone(),
            function.location,
        )?;
        self.record(
            result.clone(),
            OccurrenceRole::Type,
            function.location.clone(),
        )?;
        let mut members = vec![MemberTerm::binding(
            FUNCTION_PARAMETERS,
            BindingValue::Group(GroupTerm::references_nodes(
                parameters.iter().map(|binder| binder.parameter.clone()),
            )),
        )];
        let mut binders = Binders::new(function.body_slots, &parameters);
        let CapturedLeaf {
            term: body,
            edge: body_edge,
        } = self.captured_expression(function.body, &mut binders)?;
        // FSpec FR-290, FR-484: the Boolean clause of a source-declared
        // function is its Boolean body `expression` node, claimed at roles
        // `claim` and `declaration`.
        let clause = if function.clause.is_none()
            && *function.result == ValueType::Boolean
            && !matches!(
                function.body.kind(),
                NodeKind::Literal(_)
                    | NodeKind::Local(_)
                    | NodeKind::ProtocolReference { .. }
                    | NodeKind::NamedPopulation { .. }
            ) {
            // Only an `expression` node carries the clause. A node keyed
            // already must be tagged so; a draft member of a recursion group
            // is resolved to its application, an `expression`, later.
            match body.reference_target() {
                Some(NodeRef::Admitted(key))
                    if self
                        .graph
                        .nodes
                        .get(key)
                        .is_none_or(|node| node.node_tag() == NodeTag::Expression) =>
                {
                    Some(NodeRef::Admitted(key.clone()))
                }
                Some(pending @ NodeRef::Pending(_)) => Some(pending.clone()),
                _ => None,
            }
        } else {
            None
        };
        members.push(MemberTerm::bound(FUNCTION_BODY, body));
        if let Some(measure) = function.measure {
            let mut binders = Binders::new(function.measure_slots, &parameters);
            let measure = self.expression(measure, &mut binders)?;
            members.push(MemberTerm::bound("decreases", measure));
        }
        let semantic_form = match function.kind {
            fsl_forms::DeclarationKind::Predicate => "predicate",
            fsl_forms::DeclarationKind::Function => "pure_function",
        };
        let key = match function.clause {
            // FR-094: a clause function carries its declaration's
            // `ModelOwner`, no `declaration` and a trailing `clause`
            // binding; it has no source `declaration` occurrence. Its one
            // occurrence is `generated`, at its own body, which FR-096
            // resolves to the clause or body the function was built from
            // (FR-302), so emission places it.
            Some(clause) => {
                let (owner, clause) = self.clause_owner(clause, function.location)?;
                members.push(clause);
                let body = BodyTerm::aggregate(members);
                let key = if let Some(path) = &function
                    .clause
                    .and_then(|clause| clause.source_declaration.as_ref())
                {
                    self.insert_ref(
                        function.location,
                        NodeTag::Function,
                        semantic_form,
                        Some(result),
                        Some(identifiers(
                            path.iter().map(String::as_str),
                            function.location,
                            self.exact(),
                        )?),
                        body,
                    )?
                } else {
                    self.insert_owned_ref(
                        function.location,
                        NodeTag::Function,
                        semantic_form,
                        Some(result),
                        owner,
                        body,
                    )?
                };
                self.record(
                    key.clone(),
                    if function
                        .clause
                        .is_some_and(|clause| clause.source_declaration.is_some())
                    {
                        OccurrenceRole::Declaration
                    } else {
                        OccurrenceRole::Generated
                    },
                    function.location.clone(),
                )?;
                key
            }
            None => {
                let declaration = qualified_name(function.name, function.location, self.exact())?;
                let key = self.insert_ref(
                    function.location,
                    NodeTag::Function,
                    semantic_form,
                    Some(result),
                    Some(declaration),
                    BodyTerm::aggregate(members),
                )?;
                self.record(
                    key.clone(),
                    OccurrenceRole::Declaration,
                    function.location.clone(),
                )?;
                key
            }
        };
        if let Some(clause) = clause {
            self.record(
                clause.clone(),
                OccurrenceRole::Claim,
                function.location.clone(),
            )?;
            self.record(
                clause,
                OccurrenceRole::Declaration,
                function.location.clone(),
            )?;
        }
        if let Some(edge) = body_edge {
            self.use_captures.function_bodies.insert(index, edge);
        }
        let placeholder = self.functions.get(index).cloned().flatten();
        if let Some(slot) = self.functions.get_mut(index) {
            *slot = Some(key.clone());
            self.unsettled_functions.push(index);
        }
        if let Some(NodeRef::Pending(placeholder)) = placeholder {
            if self.placeholders.contains_key(&placeholder) {
                self.placeholders.insert(placeholder, Some(key.clone()));
            }
        }
        Ok(key)
    }
}
