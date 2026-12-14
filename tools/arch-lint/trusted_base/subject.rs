// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1051 "No producer objects": the checker subject and its four guards,
//! and the subject constructors that are check entries.

use std::collections::{BTreeMap, BTreeSet};

use ix_trace_rs::implements;

use super::{
    generics_of,
    index::{Kind, ValueItem},
    Check, Class, Taken,
};

/// A path's last segment's name.
fn last(path: &str) -> &str {
    path.rsplit("::").next().unwrap_or(path)
}

impl Check<'_> {
    /// Whether `path` is a checker subject's type.
    pub(super) fn is_subject(&self, path: &str) -> bool {
        self.policy
            .subjects
            .iter()
            .any(|subject| subject.item == path)
    }

    /// Whether `path` is a subject constructor or a method of a subject: a
    /// check entry of the subject class.
    pub(super) fn is_subject_entry(&self, path: &str) -> bool {
        self.policy.subjects.iter().any(|subject| {
            subject.constructors.iter().any(|(item, _)| *item == path)
                || path
                    .strip_prefix(subject.item)
                    .is_some_and(|rest| rest.starts_with("::") && !rest[2..].contains("::"))
        })
    }

    fn fresh_walk(&self, value: &ValueItem, signature: &syn::Signature) -> Taken {
        Taken {
            reject_replay_decisions: false,
            generics: generics_of(value.impl_generics.as_ref(), &signature.generics),
            self_type: value.self_type,
            seen: BTreeSet::new(),
            expanding: BTreeSet::new(),
            supertraits: BTreeSet::new(),
            found: BTreeMap::new(),
        }
    }

    /// The producer-built types a method's inputs (but not its receiver) and
    /// return type carry.
    fn signature_hits(
        &self,
        value: &ValueItem,
        output: bool,
        inputs: bool,
    ) -> Vec<(String, String)> {
        let Some(signature) = &value.signature else {
            return Vec::new();
        };
        let mut walk = self.fresh_walk(value, signature);
        let module = value.item.module;
        if inputs {
            for input in &signature.inputs {
                if let syn::FnArg::Typed(typed) = input {
                    walk.seen.clear();
                    let name = match typed.pat.as_ref() {
                        syn::Pat::Ident(pattern) => pattern.ident.to_string(),
                        _ => "_".to_owned(),
                    };
                    self.taken(&mut walk, &typed.ty, module, &name);
                }
            }
        }
        if output {
            if let syn::ReturnType::Type(_, ty) = &signature.output {
                walk.seen.clear();
                self.taken(&mut walk, ty, module, "the return type");
            }
        }
        walk.found
            .into_iter()
            .map(|(taken, at)| (taken, at.into_iter().collect::<Vec<_>>().join(", ")))
            .collect()
    }

    /// Whether a function's return type names the subject `id`.
    fn returns(&self, value: &ValueItem, id: usize) -> bool {
        struct Finder<'a> {
            check: &'a Check<'a>,
            module: usize,
            subject: usize,
            self_type: Option<usize>,
            found: bool,
        }
        impl<'ast> syn::visit::Visit<'ast> for Finder<'_> {
            fn visit_type_path(&mut self, node: &'ast syn::TypePath) {
                let segments: Vec<String> = node
                    .path
                    .segments
                    .iter()
                    .map(|segment| segment.ident.to_string())
                    .collect();
                if let super::index::Resolved::Type(found) = self.check.index.resolve_aliased(
                    self.module,
                    node.path.leading_colon.is_some(),
                    &segments,
                    self.self_type,
                ) {
                    self.found |= found == self.subject;
                }
                syn::visit::visit_type_path(self, node);
            }
        }
        let Some(signature) = &value.signature else {
            return false;
        };
        let syn::ReturnType::Type(_, ty) = &signature.output else {
            return false;
        };
        let mut finder = Finder {
            check: self,
            module: value.item.module,
            subject: id,
            self_type: value.self_type,
            found: false,
        };
        syn::visit::Visit::visit_type(&mut finder, ty);
        finder.found
    }

    /// The guards of every checker subject, and the data errors of the subject
    /// list. Returns `(findings, errors)`.
    #[implements("FR-1051-AC-4", "FR-1051-AC-10")]
    pub(super) fn subject_results(&self) -> (Vec<String>, Vec<String>) {
        let mut findings = Vec::new();
        let mut errors = Vec::new();
        for subject in self.policy.subjects {
            let named = format!("checker subject {}", subject.item);
            let found: &[_] = self
                .items
                .get(subject.item)
                .map(Vec::as_slice)
                .unwrap_or_default();
            let Some(item) = found.iter().find(|item| item.kind == Kind::Type) else {
                errors.push(format!("{named}: the item does not exist"));
                continue;
            };
            if self.item_class(item) != Some(Class::Checker) {
                errors.push(format!("{named}: not a type of checker code"));
            }
            let Some(id) = self
                .index
                .types
                .iter()
                .position(|record| record.item.path == subject.item)
            else {
                continue;
            };
            let record = &self.index.types[id];

            // (ii) holding fields are private or `pub(in crate::..)`.
            for field in &record.fields {
                let wide = match &field.visibility {
                    syn::Visibility::Inherited => false,
                    syn::Visibility::Public(_) => true,
                    syn::Visibility::Restricted(restricted) => {
                        restricted.in_token.is_none() || restricted.path.segments.len() < 2
                    }
                };
                if wide {
                    findings.push(format!(
                        "{named}: field {} is visible outside its module",
                        field.name
                    ));
                }
            }

            // Every function that returns the subject is a listed
            // constructor (guard i); constructors and public methods take and
            // return no producer-built type (guards iii and iv).
            let constructors: BTreeSet<&str> =
                subject.constructors.iter().map(|(path, _)| *path).collect();
            for value in &self.index.values {
                let is_method = value.self_type == Some(id);
                let is_function = value.item.kind == Kind::Function;
                let constructor = constructors.contains(value.item.path.as_str());
                if !is_function || !(is_method || constructor || self.returns(value, id)) {
                    continue;
                }
                let class_checker = self.item_class(&value.item) == Some(Class::Checker);
                if class_checker && self.returns(value, id) && !constructor {
                    findings.push(format!(
                        "{named}: {} returns the subject and is not a subject constructor",
                        value.item.path
                    ));
                }
                if !(is_method || constructor) || !value.item.public {
                    continue;
                }
                for (taken, at) in self.signature_hits(value, true, true) {
                    findings.push(format!(
                        "{named}: {} takes or returns producer-built {taken} through {at}",
                        value.item.path
                    ));
                }
            }

            // (iii) and (iv): trait impls.
            for implementation in &record.trait_impls {
                let tail = implementation.path.segments.last();
                let label = tail
                    .map(|segment| segment.ident.to_string())
                    .unwrap_or_default();
                let mut walk = Taken {
                    reject_replay_decisions: false,
                    generics: generics_of(
                        Some(&implementation.generics),
                        &syn::Generics::default(),
                    ),
                    self_type: Some(id),
                    seen: BTreeSet::new(),
                    expanding: BTreeSet::new(),
                    supertraits: BTreeSet::new(),
                    found: BTreeMap::new(),
                };
                if let Some(segment) = tail {
                    self.taken_arguments(
                        &mut walk,
                        &segment.arguments,
                        implementation.module,
                        &label,
                    );
                }
                for (name, ty) in &implementation.types {
                    walk.seen.clear();
                    self.taken(
                        &mut walk,
                        ty,
                        implementation.module,
                        &format!("{label}::{name}"),
                    );
                }
                for (taken, at) in walk.found {
                    findings.push(format!(
                        "{named}: impl {label} carries producer-built {taken} through {}",
                        at.into_iter().collect::<Vec<_>>().join(", ")
                    ));
                }
                for method in &implementation.methods {
                    let value = &self.index.values[*method];
                    for (taken, at) in self.signature_hits(value, true, true) {
                        findings.push(format!(
                            "{named}: {} takes or returns producer-built {taken} through {at}",
                            value.item.path
                        ));
                    }
                }
            }

            // Data: each constructor exists, is a public function of checker
            // code that returns the subject, and serves a known route.
            for (path, routes) in subject.constructors {
                let found: &[_] = self.items.get(*path).map(Vec::as_slice).unwrap_or_default();
                let constructor = format!("subject constructor {path}");
                let value = self
                    .index
                    .values
                    .iter()
                    .find(|value| value.item.path == *path && value.item.public);
                match value {
                    None if found.is_empty() => {
                        errors.push(format!("{constructor}: the item does not exist"));
                    }
                    None => errors.push(format!("{constructor}: not a public function")),
                    Some(value) => {
                        if self.item_class(&value.item) != Some(Class::Checker) {
                            errors.push(format!("{constructor}: not a function of checker code"));
                        }
                        if !self.returns(value, id) {
                            errors.push(format!(
                                "{constructor}: does not return {}",
                                last(subject.item)
                            ));
                        }
                    }
                }
                if routes.is_empty() {
                    errors.push(format!("{constructor}: names no route"));
                }
                for route in *routes {
                    if !self.policy.routes.contains(route) {
                        errors.push(format!("{constructor}: no route {route} in FR-1051"));
                    }
                }
            }
        }
        (findings, errors)
    }
}
