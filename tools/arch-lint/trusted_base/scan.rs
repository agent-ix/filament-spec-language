// SPDX-License-Identifier: AGPL-3.0-or-later
//! What a file's non-test code names (FR-1051 "Names and detection"): its
//! `use` trees, its qualified paths, the bare names its imports bind and the
//! path token runs inside macro arguments. Method calls, operators and macro
//! expansions are not seen.

use std::collections::{BTreeSet, HashMap};

use ix_trace_rs::implements;
use syn::{punctuated::Punctuated, visit::Visit};

use super::index::{is_test_only, line_of, Binding, Index, Kind, Resolved};
use crate::api_surface::{flatten_tokens, use_leaves, LocatedToken, Token};

/// One naming of an item.
#[derive(Clone, Debug)]
pub(super) struct Reference {
    /// A type, a function or constant, or an external path.
    pub(super) target: Resolved,
    pub(super) module: usize,
    pub(super) line: usize,
    /// The named items the site is inside, outermost first: `function`,
    /// `Type` or `Type::method`; empty at module level.
    pub(super) within: String,
}

#[derive(Default)]
struct BlockScope {
    names: HashMap<String, Resolved>,
    closures: HashMap<String, Vec<Reference>>,
    parameters: HashMap<String, usize>,
    globs: Vec<Resolved>,
}

struct Scanner<'a> {
    index: &'a Index,
    module: usize,
    within: String,
    self_type: Option<usize>,
    blocks: Vec<BlockScope>,
    found: Vec<Reference>,
    collect_calls: bool,
    local_call: bool,
    calls: Vec<Reference>,
    invoked_parameters: Option<&'a BTreeSet<(String, usize)>>,
    parameter_calls: BTreeSet<(String, usize)>,
}

impl Scanner<'_> {
    #[implements("FR-1051-AC-20", "FR-1051-AC-22")]
    fn closure_calls(&mut self, node: &syn::ExprClosure) -> Vec<Reference> {
        if node.asyncness.is_some() {
            return Vec::new();
        }
        let enclosing = std::mem::take(&mut self.calls);
        let parameter_calls = std::mem::take(&mut self.parameter_calls);
        self.blocks.push(BlockScope::default());
        syn::visit::visit_expr_closure(self, node);
        self.blocks.pop();
        self.parameter_calls = parameter_calls;
        std::mem::replace(&mut self.calls, enclosing)
    }

    #[implements("FR-1051-AC-20", "FR-1051-AC-22")]
    fn bound_closure(&self, path: &syn::ExprPath) -> Option<Vec<Reference>> {
        let name = path.path.get_ident()?.to_string();
        for scope in self.blocks.iter().rev() {
            if scope.names.contains_key(&name) {
                return scope.closures.get(&name).cloned();
            }
        }
        None
    }

    #[implements("FR-1051-AC-20", "FR-1051-AC-22")]
    fn called_parameter(&mut self, path: &syn::ExprPath) {
        let Some(name) = path.path.get_ident() else {
            return;
        };
        let name = name.to_string();
        for scope in self.blocks.iter().rev() {
            if scope.names.contains_key(&name) {
                if let Some(position) = scope.parameters.get(&name) {
                    self.parameter_calls.insert((
                        format!("{}::{}", self.index.modules[self.module].path, self.within),
                        *position,
                    ));
                }
                return;
            }
        }
    }

    fn record(&mut self, target: &Resolved, line: usize) {
        if matches!(
            target,
            Resolved::Type(_) | Resolved::Value(_) | Resolved::External(_)
        ) {
            self.found.push(Reference {
                target: target.clone(),
                module: self.module,
                line,
                within: self.within.clone(),
            });
        }
    }

    /// What `name` stands for here: a block's own `use`, then the module.
    fn first(&self, name: &str) -> Option<(Resolved, Binding)> {
        for scope in self.blocks.iter().rev() {
            if let Some(found) = scope.names.get(name) {
                return Some((found.clone(), Binding::Imported));
            }
        }
        if let Some(found) = self.index.lookup(self.module, name) {
            return Some(found);
        }
        for scope in self.blocks.iter().rev() {
            for glob in &scope.globs {
                let found = self.index.step(glob.clone(), name);
                if found != Resolved::Unknown && found != *glob {
                    return Some((found, Binding::Imported));
                }
            }
        }
        None
    }

    /// Record what the path `segments` names, and every type it passes
    /// through (`T::f` names both `T` and `f`).
    #[implements("FR-1051-AC-20", "FR-1051-AC-22")]
    fn path(&mut self, leading_colon: bool, segments: &[String], line: usize) {
        let Some((head, rest)) = segments.split_first() else {
            return;
        };
        if rest.is_empty() && !leading_colon {
            // A bare name counts only where an import binds it.
            if head != "Self" {
                if let Some((found, binding)) = self.first(head) {
                    if self.local_call || matches!(binding, Binding::Imported) {
                        let found = self.index.dealias(found);
                        self.record(&found, line);
                    }
                }
            }
            return;
        }
        let keyword = matches!(
            head.as_str(),
            "crate" | "$crate" | "self" | "super" | "Self"
        );
        let start = match self.first(head) {
            Some((found, _)) if !keyword && !leading_colon => found,
            _ => self.index.resolve(
                self.module,
                leading_colon,
                std::slice::from_ref(head),
                self.self_type,
            ),
        };
        self.walk(start, rest, line);
    }

    fn walk(&mut self, start: Resolved, rest: &[String], line: usize) {
        let mut current = start;
        let mut parent = None;
        for name in rest {
            if matches!(current, Resolved::Type(_)) {
                let passed = self.index.dealias(current.clone());
                self.record(&passed, line);
            }
            if let Resolved::Module(module) = current {
                parent = Some((module, name));
            }
            current = self.index.step(current, name);
        }
        let end = self.index.dealias(current);
        if let (Resolved::Module(_), Some((module, name))) = (&end, parent) {
            self.namesake(module, name, line);
        }
        self.record(&end, line);
    }

    /// Record the item a module path's last name also stands for.
    fn namesake(&mut self, module: usize, name: &str, line: usize) {
        if let Some(found) = self.index.namesake(module, name) {
            let found = self.index.dealias(found);
            self.record(&found, line);
        }
    }

    /// Record the function paths a `serde` attribute writes as strings,
    /// inside any nesting of `cfg_attr`.
    #[implements("FR-356-AC-10")]
    fn serde_paths(&mut self, meta: &syn::Meta) {
        struct Serde<'s, 'a>(&'s mut Scanner<'a>);
        impl filament_walk::Walk for Serde<'_, '_> {
            type Node = syn::Meta;
            type Frame = ();
            type Stop = std::convert::Infallible;

            fn enter(
                &mut self,
                meta: syn::Meta,
                children: &mut filament_walk::Children<'_, syn::Meta>,
            ) -> std::ops::ControlFlow<Self::Stop> {
                let syn::Meta::List(list) = meta else {
                    return std::ops::ControlFlow::Continue(());
                };
                if list.path.is_ident("cfg_attr") {
                    if let Some(members) = arch_lint::walk::meta_members(&list.tokens) {
                        children.extend(members);
                    }
                } else if list.path.is_ident("serde") {
                    if let Ok(members) = list
                        .parse_args_with(Punctuated::<syn::Meta, syn::Token![,]>::parse_terminated)
                    {
                        self.0.serde_members(&members);
                    }
                }
                std::ops::ControlFlow::Continue(())
            }

            fn exit(&mut self, (): ()) -> std::ops::ControlFlow<Self::Stop> {
                std::ops::ControlFlow::Continue(())
            }
        }
        let std::ops::ControlFlow::Continue(()) =
            filament_walk::walk(&mut Serde(self), meta.clone());
    }

    /// Record the function paths the members of one `serde` attribute
    /// write as strings.
    fn serde_members(&mut self, members: &Punctuated<syn::Meta, syn::Token![,]>) {
        for member in members {
            let syn::Meta::NameValue(pair) = member else {
                continue;
            };
            let syn::Expr::Lit(syn::ExprLit {
                lit: syn::Lit::Str(text),
                ..
            }) = &pair.value
            else {
                continue;
            };
            let suffixes: &[&str] = if pair.path.is_ident("with") {
                &["serialize", "deserialize"]
            } else if [
                "default",
                "serialize_with",
                "deserialize_with",
                "skip_serializing_if",
            ]
            .iter()
            .any(|key| pair.path.is_ident(key))
            {
                &[""]
            } else {
                continue;
            };
            let Ok(path) = text.parse::<syn::Path>() else {
                continue;
            };
            for suffix in suffixes {
                let mut segments: Vec<String> = path
                    .segments
                    .iter()
                    .map(|segment| segment.ident.to_string())
                    .collect();
                if !suffix.is_empty() {
                    segments.push((*suffix).to_owned());
                }
                // A one-segment path names an item of this module.
                if let [name] = segments.as_slice() {
                    if let Some((found, _)) = self.first(name) {
                        let found = self.index.dealias(found);
                        self.record(&found, line_of(text));
                    }
                } else {
                    self.path(path.leading_colon.is_some(), &segments, line_of(text));
                }
            }
        }
    }

    fn qualified(&mut self, qself: Option<&syn::QSelf>, path: &syn::Path) {
        let line = line_of(path);
        let segments: Vec<String> = path
            .segments
            .iter()
            .map(|segment| segment.ident.to_string())
            .collect();
        match qself {
            // `<Type>::item`.
            Some(qself) if qself.position == 0 => {
                if let syn::Type::Path(ty) = qself.ty.as_ref() {
                    let start = self
                        .index
                        .resolve_path(self.module, &ty.path, self.self_type);
                    self.walk(start, &segments, line);
                }
            }
            _ => self.path(path.leading_colon.is_some(), &segments, line),
        }
    }

    fn use_target(&self, leading_colon: bool, segments: &[String]) -> Resolved {
        self.index
            .resolve(self.module, leading_colon, segments, self.self_type)
    }

    fn tokens(&mut self, stream: proc_macro2::TokenStream) {
        let mut tokens = Vec::new();
        flatten_tokens(stream, &mut tokens);
        let punct = |tokens: &[LocatedToken], at: usize, wanted: char| {
            tokens
                .get(at)
                .is_some_and(|token| token.token == Token::Punct(wanted))
        };
        let mut position = 0;
        while position < tokens.len() {
            let Token::Ident(first) = &tokens[position].token else {
                position += 1;
                continue;
            };
            let line = tokens[position].line;
            let before = |back: usize| position.checked_sub(back);
            // `.name` is a field or a method; `..name` is a range end.
            let member = before(1).is_some_and(|at| punct(&tokens, at, '.'))
                && !before(2).is_some_and(|at| punct(&tokens, at, '.'));
            let rooted = before(1).is_some_and(|at| punct(&tokens, at, ':'))
                && before(2).is_some_and(|at| punct(&tokens, at, ':'))
                && !before(3).is_some_and(|at| {
                    matches!(tokens[at].token, Token::Ident(_) | Token::Punct('>'))
                });
            let mut segments = vec![first.clone()];
            let mut end = position + 1;
            while punct(&tokens, end, ':') && punct(&tokens, end + 1, ':') {
                let Some(Token::Ident(next)) = tokens.get(end + 2).map(|token| &token.token) else {
                    break;
                };
                segments.push(next.clone());
                end += 3;
            }
            position = end;
            if member {
                continue;
            }
            // `name!` is a macro and `name:` a field or a binding.
            let labelled = segments.len() == 1
                && (punct(&tokens, end, '!')
                    || punct(&tokens, end, ':') && !punct(&tokens, end + 1, ':'));
            if !labelled {
                self.path(rooted, &segments, line);
            }
        }
    }

    fn named(&mut self, name: &str, self_type: Option<usize>, visit: impl FnOnce(&mut Self)) {
        let previous = self.within.clone();
        let previous_self = self.self_type;
        // Items inside a function body belong to that function.
        if previous.is_empty() {
            self.within = name.to_owned();
        }
        if self_type.is_some() {
            self.self_type = self_type;
        }
        visit(self);
        self.within = previous;
        self.self_type = previous_self;
    }

    fn type_here(&self, ident: &syn::Ident) -> Option<usize> {
        match self.index.lookup(self.module, &ident.to_string()) {
            Some((Resolved::Type(id), _)) => Some(id),
            _ => None,
        }
    }
}

fn item_attributes(item: &syn::Item) -> &[syn::Attribute] {
    match item {
        syn::Item::Const(node) => &node.attrs,
        syn::Item::Enum(node) => &node.attrs,
        syn::Item::ExternCrate(node) => &node.attrs,
        syn::Item::Fn(node) => &node.attrs,
        syn::Item::ForeignMod(node) => &node.attrs,
        syn::Item::Impl(node) => &node.attrs,
        syn::Item::Macro(node) => &node.attrs,
        syn::Item::Mod(node) => &node.attrs,
        syn::Item::Static(node) => &node.attrs,
        syn::Item::Struct(node) => &node.attrs,
        syn::Item::Trait(node) => &node.attrs,
        syn::Item::TraitAlias(node) => &node.attrs,
        syn::Item::Type(node) => &node.attrs,
        syn::Item::Union(node) => &node.attrs,
        syn::Item::Use(node) => &node.attrs,
        _ => &[],
    }
}

macro_rules! unless_test_only {
    ($visit:ident, $node:ty) => {
        fn $visit(&mut self, node: &'ast $node) {
            if !is_test_only(&node.attrs) {
                syn::visit::$visit(self, node);
            }
        }
    };
}

impl<'ast> Visit<'ast> for Scanner<'_> {
    #[implements("FR-1051-AC-20", "FR-1051-AC-22")]
    fn visit_local(&mut self, node: &'ast syn::Local) {
        if is_test_only(&node.attrs) {
            return;
        }
        if !self.collect_calls {
            syn::visit::visit_local(self, node);
            return;
        }
        // A let binding is not in scope in its own initializer or else arm.
        let mut closure = None;
        if let Some(initializer) = &node.init {
            match initializer.expr.as_ref() {
                syn::Expr::Closure(node) => closure = Some(self.closure_calls(node)),
                syn::Expr::Path(path) => {
                    closure = self.bound_closure(path);
                    self.visit_expr(&initializer.expr);
                }
                _ => self.visit_expr(&initializer.expr),
            }
            if let Some((_, diverge)) = &initializer.diverge {
                self.visit_expr(diverge);
            }
        }
        self.visit_pat(&node.pat);
        if let (Some(calls), syn::Pat::Ident(binding), Some(scope)) =
            (closure, &node.pat, self.blocks.last_mut())
        {
            if binding.mutability.is_none() && binding.by_ref.is_none() && binding.subpat.is_none()
            {
                scope.closures.insert(binding.ident.to_string(), calls);
            }
        }
    }

    #[implements("FR-1051-AC-20", "FR-1051-AC-22")]
    fn visit_arm(&mut self, node: &'ast syn::Arm) {
        if is_test_only(&node.attrs) {
            return;
        }
        if self.collect_calls {
            self.blocks.push(BlockScope::default());
        }
        syn::visit::visit_arm(self, node);
        if self.collect_calls {
            self.blocks.pop();
        }
    }

    #[implements("FR-1051-AC-20", "FR-1051-AC-22")]
    fn visit_expr_closure(&mut self, node: &'ast syn::ExprClosure) {
        if self.collect_calls {
            // Constructing a closure does not invoke its body.
            self.closure_calls(node);
        } else {
            syn::visit::visit_expr_closure(self, node);
        }
    }

    #[implements("FR-1051-AC-20", "FR-1051-AC-22")]
    fn visit_expr_async(&mut self, node: &'ast syn::ExprAsync) {
        if !self.collect_calls {
            syn::visit::visit_expr_async(self, node);
        }
    }

    #[implements("FR-1051-AC-20", "FR-1051-AC-22")]
    fn visit_expr_let(&mut self, node: &'ast syn::ExprLet) {
        if !self.collect_calls {
            syn::visit::visit_expr_let(self, node);
            return;
        }
        self.visit_expr(&node.expr);
        self.visit_pat(&node.pat);
    }

    #[implements("FR-1051-AC-20", "FR-1051-AC-22")]
    fn visit_expr_if(&mut self, node: &'ast syn::ExprIf) {
        if !self.collect_calls {
            syn::visit::visit_expr_if(self, node);
            return;
        }
        self.blocks.push(BlockScope::default());
        self.visit_expr(&node.cond);
        self.visit_block(&node.then_branch);
        self.blocks.pop();
        if let Some((_, branch)) = &node.else_branch {
            self.visit_expr(branch);
        }
    }

    #[implements("FR-1051-AC-20", "FR-1051-AC-22")]
    fn visit_expr_while(&mut self, node: &'ast syn::ExprWhile) {
        if !self.collect_calls {
            syn::visit::visit_expr_while(self, node);
            return;
        }
        self.blocks.push(BlockScope::default());
        self.visit_expr(&node.cond);
        self.visit_block(&node.body);
        self.blocks.pop();
    }

    #[implements("FR-1051-AC-20", "FR-1051-AC-22")]
    fn visit_expr_for_loop(&mut self, node: &'ast syn::ExprForLoop) {
        if !self.collect_calls {
            syn::visit::visit_expr_for_loop(self, node);
            return;
        }
        self.visit_expr(&node.expr);
        self.blocks.push(BlockScope::default());
        self.visit_pat(&node.pat);
        self.visit_block(&node.body);
        self.blocks.pop();
    }

    #[implements("FR-1051-AC-20", "FR-1051-AC-22")]
    fn visit_impl_item_fn(&mut self, node: &'ast syn::ImplItemFn) {
        if self.collect_calls && node.sig.asyncness.is_some() {
            return;
        }
        if self.collect_calls {
            self.blocks.push(BlockScope::default());
        }
        syn::visit::visit_impl_item_fn(self, node);
        if self.collect_calls {
            self.blocks.pop();
        }
    }

    #[implements("FR-1051-AC-20", "FR-1051-AC-22")]
    fn visit_trait_item_fn(&mut self, node: &'ast syn::TraitItemFn) {
        if self.collect_calls {
            self.blocks.push(BlockScope::default());
        }
        syn::visit::visit_trait_item_fn(self, node);
        if self.collect_calls {
            self.blocks.pop();
        }
    }

    #[implements("FR-1051-AC-20", "FR-1051-AC-22")]
    fn visit_expr_call(&mut self, node: &'ast syn::ExprCall) {
        if self.collect_calls {
            let mut function = node.func.as_ref();
            loop {
                function = match function {
                    syn::Expr::Paren(node) => &node.expr,
                    syn::Expr::Group(node) => &node.expr,
                    _ => break,
                };
            }
            if let syn::Expr::Closure(closure) = function {
                let calls = self.closure_calls(closure);
                self.calls.extend(calls);
                for argument in &node.args {
                    self.visit_expr(argument);
                }
                return;
            }
            if let syn::Expr::Path(path) = function {
                self.called_parameter(path);
                if let Some(calls) = self.bound_closure(path) {
                    self.calls.extend(calls);
                }
                let saved = std::mem::take(&mut self.found);
                let local = std::mem::replace(&mut self.local_call, true);
                let segments: Vec<String> = path
                    .path
                    .segments
                    .iter()
                    .map(|segment| segment.ident.to_string())
                    .collect();
                self.path(
                    path.path.leading_colon.is_some(),
                    &segments,
                    line_of(&path.path),
                );
                self.local_call = local;
                let calls = std::mem::replace(&mut self.found, saved);
                for reference in calls {
                    let Resolved::Value(id) = reference.target else {
                        continue;
                    };
                    let callee = &self.index.values[id].item;
                    if callee.kind != Kind::Function {
                        continue;
                    }
                    for (position, argument) in node.args.iter().enumerate() {
                        if self.invoked_parameters.is_some_and(|parameters| {
                            parameters.contains(&(callee.path.clone(), position))
                        }) {
                            let calls = match argument {
                                syn::Expr::Closure(closure) => self.closure_calls(closure),
                                syn::Expr::Path(path) => {
                                    self.bound_closure(path).unwrap_or_default()
                                }
                                _ => Vec::new(),
                            };
                            self.calls.extend(calls);
                        }
                    }
                    self.calls.push(reference);
                }
            }
        }
        syn::visit::visit_expr_call(self, node);
    }

    unless_test_only!(visit_field, syn::Field);
    unless_test_only!(visit_variant, syn::Variant);
    unless_test_only!(visit_expr_block, syn::ExprBlock);

    // Of attribute and visibility paths, FR-1051 reads only the function
    // paths of `serde` attributes.
    fn visit_attribute(&mut self, node: &'ast syn::Attribute) {
        self.serde_paths(&node.meta);
    }
    fn visit_visibility(&mut self, _: &'ast syn::Visibility) {}

    #[implements("FR-1051-AC-20", "FR-1051-AC-22")]
    fn visit_item(&mut self, item: &'ast syn::Item) {
        if is_test_only(item_attributes(item)) {
            return;
        }
        match item {
            syn::Item::Fn(node) => {
                if self.collect_calls && node.sig.asyncness.is_some() {
                    return;
                }
                // An uncalled nested function is not a call by its enclosing
                // route; local-function dispatch is not resolved by this index.
                if self.collect_calls && !self.within.is_empty() {
                    return;
                }
                if self.collect_calls {
                    self.blocks.push(BlockScope::default());
                }
                let name = node.sig.ident.to_string();
                self.named(&name, None, |scanner| {
                    syn::visit::visit_item(scanner, item);
                });
                if self.collect_calls {
                    self.blocks.pop();
                }
            }
            syn::Item::Struct(syn::ItemStruct { ident, .. })
            | syn::Item::Enum(syn::ItemEnum { ident, .. })
            | syn::Item::Trait(syn::ItemTrait { ident, .. })
            | syn::Item::Type(syn::ItemType { ident, .. }) => {
                let self_type = self.type_here(ident);
                self.named(&ident.to_string(), self_type, |scanner| {
                    syn::visit::visit_item(scanner, item);
                });
            }
            _ => syn::visit::visit_item(self, item),
        }
    }

    fn visit_item_mod(&mut self, node: &'ast syn::ItemMod) {
        // An out-of-line module is scanned from its own file.
        let Some((_, items)) = &node.content else {
            return;
        };
        if let Some(child) = self
            .index
            .module_named(self.module, &node.ident.to_string())
        {
            let previous = std::mem::replace(&mut self.module, child);
            for item in items {
                self.visit_item(item);
            }
            self.module = previous;
        }
    }

    fn visit_item_impl(&mut self, node: &'ast syn::ItemImpl) {
        let (name, self_type) = match node.self_ty.as_ref() {
            syn::Type::Path(path) => {
                let name = path
                    .path
                    .segments
                    .last()
                    .map(|segment| segment.ident.to_string())
                    .unwrap_or_default();
                let self_type = match self.index.resolve_path(self.module, &path.path, None) {
                    Resolved::Type(id) => Some(id),
                    _ => None,
                };
                (name, self_type)
            }
            _ => (String::new(), None),
        };
        if let Some((_, path, _)) = &node.trait_ {
            self.within = name.clone();
            self.qualified(None, path);
            self.within.clear();
        }
        let previous = std::mem::replace(&mut self.self_type, self_type);
        let outer = std::mem::replace(&mut self.within, name.clone());
        self.visit_generics(&node.generics);
        self.visit_type(&node.self_ty);
        for member in &node.items {
            let (attributes, member_name) = match member {
                syn::ImplItem::Fn(method) => (&method.attrs, method.sig.ident.to_string()),
                syn::ImplItem::Const(constant) => (&constant.attrs, constant.ident.to_string()),
                syn::ImplItem::Type(alias) => (&alias.attrs, alias.ident.to_string()),
                _ => {
                    self.visit_impl_item(member);
                    continue;
                }
            };
            if !is_test_only(attributes) {
                self.within = format!("{name}::{member_name}");
                self.visit_impl_item(member);
                self.within = name.clone();
            }
        }
        self.within = outer;
        self.self_type = previous;
    }

    fn visit_trait_item(&mut self, node: &'ast syn::TraitItem) {
        let attributes: &[syn::Attribute] = match node {
            syn::TraitItem::Fn(method) => &method.attrs,
            syn::TraitItem::Const(constant) => &constant.attrs,
            syn::TraitItem::Type(alias) => &alias.attrs,
            _ => &[],
        };
        if !is_test_only(attributes) {
            syn::visit::visit_trait_item(self, node);
        }
    }

    #[implements("FR-1051-AC-20", "FR-1051-AC-22")]
    fn visit_block(&mut self, node: &'ast syn::Block) {
        let mut scope = BlockScope::default();
        for statement in &node.stmts {
            if self.collect_calls {
                if let syn::Stmt::Item(syn::Item::Fn(function)) = statement {
                    scope
                        .names
                        .insert(function.sig.ident.to_string(), Resolved::Unknown);
                }
            }
            let syn::Stmt::Item(syn::Item::Use(declaration)) = statement else {
                continue;
            };
            if is_test_only(&declaration.attrs) {
                continue;
            }
            let mut leaves = Vec::new();
            use_leaves(&declaration.tree, &mut leaves);
            for (mut segments, bound, _) in leaves {
                if segments.last().is_some_and(|last| last == "self") {
                    segments.pop();
                }
                let glob = bound == "*";
                if glob {
                    segments.pop();
                }
                let target = self.use_target(declaration.leading_colon.is_some(), &segments);
                if glob {
                    scope.globs.push(target);
                } else if target != Resolved::Unknown {
                    let name = if bound == "self" {
                        segments.last().cloned().unwrap_or_default()
                    } else {
                        bound
                    };
                    scope.names.insert(name, target);
                }
            }
        }
        self.blocks.push(scope);
        syn::visit::visit_block(self, node);
        self.blocks.pop();
    }

    fn visit_item_use(&mut self, node: &'ast syn::ItemUse) {
        let mut leaves = Vec::new();
        use_leaves(&node.tree, &mut leaves);
        for (mut segments, bound, line) in leaves {
            if segments.last().is_some_and(|last| last == "self") {
                segments.pop();
            }
            let glob = bound == "*";
            if glob {
                segments.pop();
            }
            let target = self.use_target(node.leading_colon.is_some(), &segments);
            // A `use` of a module also brings in its namesake item.
            if let (Resolved::Module(_), false, Some((last, prefix))) =
                (&target, glob, segments.split_last())
            {
                if let Resolved::Module(parent) =
                    self.use_target(node.leading_colon.is_some(), prefix)
                {
                    self.namesake(parent, last, line);
                }
            }
            match target {
                // A glob over another crate brings in names this check cannot
                // enumerate, so the glob itself is what is named.
                Resolved::External(path) if glob => {
                    self.record(&Resolved::External(format!("{path}::*")), line);
                }
                // An imported crate or external module is judged by what is
                // named through it.
                Resolved::External(path) if !path.contains("::") => {}
                other => self.record(&other, line),
            }
        }
    }

    fn visit_item_macro(&mut self, node: &'ast syn::ItemMacro) {
        // A `macro_rules!` body is not read.
        if node.ident.is_none() {
            self.visit_macro(&node.mac);
        }
    }

    fn visit_macro(&mut self, node: &'ast syn::Macro) {
        self.tokens(node.tokens.clone());
    }

    fn visit_path(&mut self, node: &'ast syn::Path) {
        self.qualified(None, node);
        for segment in &node.segments {
            self.visit_path_arguments(&segment.arguments);
        }
    }

    fn visit_expr_path(&mut self, node: &'ast syn::ExprPath) {
        match &node.qself {
            Some(qself) => {
                self.visit_type(&qself.ty);
                self.qualified(Some(qself), &node.path);
            }
            None => self.visit_path(&node.path),
        }
    }

    fn visit_type_path(&mut self, node: &'ast syn::TypePath) {
        match &node.qself {
            Some(qself) => {
                self.visit_type(&qself.ty);
                self.qualified(Some(qself), &node.path);
            }
            None => self.visit_path(&node.path),
        }
    }

    // A bare constant or unit variant in a pattern parses as a binding.
    #[implements("FR-1051-AC-20", "FR-1051-AC-22")]
    #[implements("FR-1051-AC-20", "FR-1051-AC-22")]
    fn visit_fn_arg(&mut self, node: &'ast syn::FnArg) {
        syn::visit::visit_fn_arg(self, node);
        if !self.collect_calls {
            return;
        }
        let syn::FnArg::Typed(argument) = node else {
            return;
        };
        let syn::Pat::Ident(binding) = argument.pat.as_ref() else {
            return;
        };
        if binding.mutability.is_some() || binding.by_ref.is_some() || binding.subpat.is_some() {
            return;
        }
        let path = format!("{}::{}", self.index.modules[self.module].path, self.within);
        let position = self
            .index
            .values
            .iter()
            .find(|value| value.item.path == path)
            .and_then(|value| value.signature.as_ref())
            .and_then(|signature| {
                signature.inputs.iter().position(|input| {
                    matches!(input, syn::FnArg::Typed(argument)
                    if matches!(argument.pat.as_ref(), syn::Pat::Ident(parameter)
                        if parameter.ident == binding.ident))
                })
            });
        if let (Some(position), Some(scope)) = (position, self.blocks.last_mut()) {
            scope.parameters.insert(binding.ident.to_string(), position);
        }
    }

    #[implements("FR-1051-AC-20", "FR-1051-AC-22")]
    fn visit_pat_ident(&mut self, node: &'ast syn::PatIdent) {
        if self.collect_calls {
            if let Some(scope) = self.blocks.last_mut() {
                scope.closures.remove(&node.ident.to_string());
                scope.parameters.remove(&node.ident.to_string());
                scope
                    .names
                    .insert(node.ident.to_string(), Resolved::Unknown);
            }
            syn::visit::visit_pat_ident(self, node);
            return;
        }
        if node.by_ref.is_none() && node.mutability.is_none() && node.subpat.is_none() {
            if let Some((Resolved::Value(id), Binding::Imported)) =
                self.first(&node.ident.to_string())
            {
                if self.index.values[id].item.kind == Kind::Const {
                    self.record(&Resolved::Value(id), line_of(&node.ident));
                }
            }
        }
        syn::visit::visit_pat_ident(self, node);
    }
}

/// Every naming in the files `wanted` accepts (by module of the file's root).
#[implements("FR-1051-AC-5")]
pub(super) fn references(index: &Index, wanted: impl Fn(usize) -> bool) -> Vec<Reference> {
    let mut found = Vec::new();
    let mut seen = BTreeSet::new();
    // A file's root module precedes its inline modules in the index.
    for (module, record) in index.modules.iter().enumerate() {
        if !seen.insert(record.file) || !wanted(module) {
            continue;
        }
        let mut scanner = Scanner {
            index,
            module,
            within: String::new(),
            self_type: None,
            blocks: Vec::new(),
            found: Vec::new(),
            collect_calls: false,
            local_call: false,
            calls: Vec::new(),
            invoked_parameters: None,
            parameter_calls: BTreeSet::new(),
        };
        for item in &index.files[record.file].syntax.items {
            scanner.visit_item(item);
        }
        found.append(&mut scanner.found);
    }
    found
}

/// Actual free/associated calls, including invoked local closures and import aliases.
/// Callback calls require a resolved callee's direct formal-parameter invocation;
/// a function imported or mentioned without invocation contributes no edge.
#[implements("FR-1051-AC-20", "FR-1051-AC-22")]
pub(super) fn calls(index: &Index) -> Vec<Reference> {
    let mut invoked_parameters = BTreeSet::new();
    let mut calls = Vec::new();
    for parameters_only in [true, false] {
        let mut observed_parameters = BTreeSet::new();
        let mut seen = BTreeSet::new();
        for (module, record) in index.modules.iter().enumerate() {
            if !seen.insert(record.file) {
                continue;
            }
            let mut scanner = Scanner {
                index,
                module,
                within: String::new(),
                self_type: None,
                blocks: Vec::new(),
                found: Vec::new(),
                collect_calls: true,
                local_call: false,
                calls: Vec::new(),
                invoked_parameters: if parameters_only {
                    None
                } else {
                    Some(&invoked_parameters)
                },
                parameter_calls: BTreeSet::new(),
            };
            for item in &index.files[record.file].syntax.items {
                scanner.visit_item(item);
            }
            if parameters_only {
                observed_parameters.append(&mut scanner.parameter_calls);
            } else {
                calls.append(&mut scanner.calls);
            }
        }
        if parameters_only {
            invoked_parameters = observed_parameters;
        }
    }
    calls
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    /// FR-356-AC-10: a `serde(with = "m")` inside 100,000 nested
    /// `cfg_attr`s, parsed (its nested lists stay tokens), is read on a
    /// 512 KiB stack: exactly `m::serialize` and `m::deserialize` are named.
    #[test]
    #[trace("TC-3246", "FR-356-AC-10")]
    fn a_serde_path_under_100000_cfg_attrs_is_read_on_a_small_stack() {
        let found = std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                let text = format!(
                    "{}serde(with = \"m\"){}",
                    "cfg_attr(a, ".repeat(100_000),
                    ")".repeat(100_000)
                );
                // Lexed by proc-macro2 and split without syn's parser, whose token
                // buffer is built recursively.
                let stream: proc_macro2::TokenStream = text.parse().expect("the attribute lexes");
                let meta = arch_lint::walk::meta_members(&stream)
                    .and_then(|mut members| members.pop())
                    .expect("one attribute");
                let index = super::super::index::one_target(&["m"]);
                let mut scanner = Scanner {
                    index: &index,
                    module: 0,
                    within: String::new(),
                    self_type: None,
                    blocks: Vec::new(),
                    found: Vec::new(),
                    collect_calls: false,
                    local_call: false,
                    calls: Vec::new(),
                    invoked_parameters: None,
                    parameter_calls: BTreeSet::new(),
                };
                scanner.serde_paths(&meta);
                scanner
                    .found
                    .into_iter()
                    .map(|reference| reference.target)
                    .collect::<Vec<_>>()
            })
            .expect("spawn the small-stack thread")
            .join()
            .expect("the small-stack thread finishes");
        assert_eq!(
            found,
            [
                Resolved::External("m::serialize".to_owned()),
                Resolved::External("m::deserialize".to_owned()),
            ]
        );
    }
}
