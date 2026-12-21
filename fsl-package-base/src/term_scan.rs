// SPDX-License-Identifier: AGPL-3.0-or-later
//! Scans over checked body terms that use no native stack per level.
//!
//! A checked body term is input-sized: aggregates, bindings, applications and
//! extension clauses nest as deep as the authored source did. A scan that
//! recurses once per level overflows the native stack on a deep enough term
//! (ADR-030 D-1, FR-356). The scans here keep their pending terms on a heap
//! stack instead, in the order the recursive form visited them.

use filament_contract_model::{CheckedNodeId, CheckedTerm};

/// The term children a scan descends into, in visiting order. Aggregates,
/// bindings, applications and extension forms are the closed set of terms
/// whose nested terms a literal scan reads.
fn scanned_children(term: &CheckedTerm) -> &[CheckedTerm] {
    match term {
        CheckedTerm::Aggregate { members, .. } => members,
        CheckedTerm::Binding { value, .. } => core::slice::from_ref(value),
        CheckedTerm::Application { arguments, .. } => arguments,
        CheckedTerm::ExtensionForm { clauses, .. } => clauses,
        _ => &[],
    }
}

/// The checked primitive type of the first literal of wire kind `kind` in
/// `term`, found in term pre-order.
#[doc(hidden)]
pub fn first_literal_type(term: &CheckedTerm, kind: &str) -> Option<CheckedNodeId> {
    let mut pending = vec![term];
    while let Some(term) = pending.pop() {
        if let CheckedTerm::Literal {
            type_id,
            value_kind,
            ..
        } = term
        {
            if value_kind.as_wire() == kind {
                return Some(type_id.clone());
            }
        }
        pending.extend(scanned_children(term).iter().rev());
    }
    None
}

/// Deep checked terms for tests. `CheckedTerm`'s own `Drop` and `Clone` are
/// the derived recursive ones, so a test that builds a deep term takes it
/// apart with [`dismantle`] rather than letting it drop.
#[cfg(test)]
pub(crate) mod deep {
    use super::{CheckedNodeId, CheckedTerm};

    /// A deep nesting that overflows a 512 KiB stack when walked recursively.
    pub(crate) const DEPTH: usize = 100_000;
    /// The stack size the stack-safety tests run on.
    pub(crate) const SMALL_STACK: usize = 512 * 1024;

    /// A node id distinguished by `ordinal`.
    pub(crate) fn id(ordinal: u64) -> CheckedNodeId {
        let (bounds, storage) = crate::wire_id::test_limits::limits();
        let key = fsl_semantics::check::structural_node_key(
            "pkg",
            vec![filament_exact::PathSegment::Text("k".to_owned())],
            ordinal,
            &bounds,
            &storage,
        )
        .expect("a valid node key");
        crate::wire_id::structural_id(&key)
    }

    /// `depth` bindings, each named `name`, around `leaf`.
    pub(crate) fn binding_chain(depth: usize, name: &str, leaf: CheckedTerm) -> CheckedTerm {
        (0..depth).fold(leaf, |inner, _| CheckedTerm::binding(name, inner))
    }

    /// `depth` single-member aggregates around `leaf`.
    pub(crate) fn aggregate_chain(depth: usize, leaf: CheckedTerm) -> CheckedTerm {
        (0..depth).fold(leaf, |inner, _| CheckedTerm::aggregate(vec![inner]))
    }

    /// Run `body` on a 512 KiB thread and propagate its panic.
    pub(crate) fn on_small_stack<T: Send + 'static>(
        body: impl FnOnce() -> T + Send + 'static,
    ) -> T {
        std::thread::Builder::new()
            .stack_size(SMALL_STACK)
            .spawn(body)
            .expect("the thread starts")
            .join()
            .expect("the body does not overflow the stack")
    }

    /// Drop `term` without recursing: every nested term moves to a heap
    /// stack and drops with its children already taken.
    pub(crate) fn dismantle(term: CheckedTerm) {
        let mut pending = vec![term];
        while let Some(mut term) = pending.pop() {
            match &mut term {
                CheckedTerm::Aggregate { members, .. } => pending.append(members),
                CheckedTerm::Binding { value, .. } => {
                    pending.push(core::mem::replace(
                        &mut **value,
                        CheckedTerm::aggregate(Vec::new()),
                    ));
                }
                CheckedTerm::Application { arguments, .. } => pending.append(arguments),
                CheckedTerm::ExtensionForm { clauses, .. } => pending.append(clauses),
                _ => {}
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::deep::{aggregate_chain, binding_chain, dismantle, id, on_small_stack, DEPTH};
    use super::*;

    /// The recursive form this module replaced.
    fn reference(term: &CheckedTerm, kind: &str) -> Option<CheckedNodeId> {
        match term {
            CheckedTerm::Literal {
                type_id,
                value_kind,
                ..
            } if value_kind.as_wire() == kind => Some(type_id.clone()),
            CheckedTerm::Aggregate { members, .. } => {
                members.iter().find_map(|child| reference(child, kind))
            }
            CheckedTerm::Binding { value, .. } => reference(value, kind),
            CheckedTerm::Application { arguments, .. } => {
                arguments.iter().find_map(|child| reference(child, kind))
            }
            CheckedTerm::ExtensionForm { clauses, .. } => {
                clauses.iter().find_map(|child| reference(child, kind))
            }
            _ => None,
        }
    }

    fn mixed() -> CheckedTerm {
        CheckedTerm::aggregate(vec![
            CheckedTerm::reference(id(9)),
            CheckedTerm::binding(
                "a",
                CheckedTerm::aggregate(vec![
                    CheckedTerm::literal_text(id(1), "x"),
                    CheckedTerm::literal_rational(id(2), "1"),
                ]),
            ),
            CheckedTerm::literal_rational(id(3), "2"),
        ])
    }

    /// The scan agrees with the recursive form on every literal kind and
    /// on a kind that is absent, including which of two matches comes first.
    #[test]
    fn first_literal_type_matches_the_recursive_form() {
        let term = mixed();
        for kind in ["text", "rational", "integer", "boolean"] {
            assert_eq!(
                first_literal_type(&term, kind),
                reference(&term, kind),
                "{kind}"
            );
        }
        assert_eq!(first_literal_type(&term, "rational"), Some(id(2)));
    }

    /// A match under 100,000 nested bindings and aggregates is found on a
    /// 512 KiB stack.
    #[test]
    fn first_literal_type_walks_a_deep_term_on_a_small_stack() {
        on_small_stack(|| {
            let leaf = CheckedTerm::literal_text(id(7), "x");
            let term = aggregate_chain(DEPTH, binding_chain(DEPTH, "b", leaf));
            assert_eq!(first_literal_type(&term, "text"), Some(id(7)));
            assert_eq!(first_literal_type(&term, "rational"), None);
            dismantle(term);
        });
    }
}

/// The checker's step identity for the package's `kind`.
#[ix_trace_rs::implements("FSpec-FR-828-AC-1")]
#[doc(hidden)]
pub fn step_identity_field(
    kind: filament_contract_model::StepIdentityKind,
) -> filament_checked::node::StepIdentityField {
    use filament_checked::node::StepIdentityField;
    use filament_contract_model::StepIdentityKind;
    match kind {
        StepIdentityKind::Message => StepIdentityField::Message,
        StepIdentityKind::Delivery => StepIdentityField::Delivery,
        StepIdentityKind::EffectOccurrence => StepIdentityField::Effect,
    }
}
