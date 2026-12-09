// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-272-AC-6 to AC-9: the wire rules of `arch-lint canonical-types`.
//!
//! One file's visit finds the string literals that equal a native format
//! label, the `json!` objects that write a transition identity or a State
//! locus by hand, and the strict `Deserialize` structs that a canonical wire
//! type's member set repeats. Which file owns each wire type is decided by
//! the caller, from the types.

use std::collections::BTreeSet;
use std::ops::ControlFlow;

use crate::walk;
use ix_trace_rs::implements;
use proc_macro2::{Delimiter, TokenStream, TokenTree};
use syn::visit::Visit;

use super::{tagged, Rule, Site};

/// One strict `Deserialize` struct, with its serde member names.
pub(super) struct StructShape {
    pub(super) ident: String,
    pub(super) tagged: bool,
    pub(super) strict: bool,
    pub(super) flattened: bool,
    pub(super) names: BTreeSet<String>,
    pub(super) site: Site,
}

/// A type's `MEMBERS` const: the member names its owner writes.
pub(super) struct MembersConst {
    pub(super) ident: String,
    pub(super) names: BTreeSet<String>,
}

/// A hit of the first three rules: the rule, what was written and where.
pub(super) struct Hit {
    pub(super) rule: Rule,
    pub(super) written: String,
    pub(super) site: Site,
}

/// What one file's visit holds.
pub(super) struct WireVisit<'a> {
    file: &'a str,
    labels: &'a BTreeSet<&'a str>,
    /// Whether the file is the label owner's, the transition owner's or the
    /// State owner's, which the matching rule does not flag.
    own_label: bool,
    own_transition: bool,
    own_state: bool,
    pub(super) hits: Vec<Hit>,
    pub(super) shapes: Vec<StructShape>,
    pub(super) consts: Vec<MembersConst>,
}

impl<'a> WireVisit<'a> {
    pub(super) fn new(
        file: &'a str,
        labels: &'a BTreeSet<&'a str>,
        owned: (bool, bool, bool),
    ) -> Self {
        Self {
            file,
            labels,
            own_label: owned.0,
            own_transition: owned.1,
            own_state: owned.2,
            hits: Vec::new(),
            shapes: Vec::new(),
            consts: Vec::new(),
        }
    }

    fn site(&self, line: usize) -> Site {
        Site {
            file: self.file.to_owned(),
            line,
        }
    }

    #[implements("FR-272-AC-6")]
    fn label(&mut self, text: &str, line: usize) {
        if !self.own_label && self.labels.contains(text) {
            let site = self.site(line);
            self.hits.push(Hit {
                rule: Rule::WireLabel,
                written: text.to_owned(),
                site,
            });
        }
    }

    /// The string literals and objects of a `json!` invocation's tokens.
    #[implements("FR-272-AC-6", "FR-272-AC-7")]
    #[implements("FR-356-AC-10")]
    fn json(&mut self, tokens: &TokenStream) {
        let ControlFlow::Continue(()) = walk::token_levels(tokens.clone(), Read::Json, self);
    }

    /// The string literals of any other macro's tokens, and the `json!`
    /// invocations inside them.
    #[implements("FR-272-AC-6", "FR-272-AC-7")]
    #[implements("FR-356-AC-10")]
    fn tokens(&mut self, tokens: &TokenStream) {
        let ControlFlow::Continue(()) = walk::token_levels(tokens.clone(), Read::Tokens, self);
    }

    /// One `json!` object: `"type": "transition"` among its members, or
    /// `"key"` as its only member.
    #[implements("FR-272-AC-7")]
    fn object(&mut self, body: &TokenStream, line: usize) {
        let entries = entries(body);
        let keys: Vec<Option<String>> = entries.iter().map(|entry| key(entry)).collect();
        let transition = entries.iter().zip(&keys).any(|(entry, key)| {
            key.as_deref() == Some("type") && value_literal(entry).as_deref() == Some("transition")
        });
        if transition && !self.own_transition {
            let site = self.site(line);
            self.hits.push(Hit {
                rule: Rule::WireTransition,
                written: "transition".to_owned(),
                site,
            });
        }
        if keys.len() == 1 && keys[0].as_deref() == Some("key") && !self.own_state {
            let site = self.site(line);
            self.hits.push(Hit {
                rule: Rule::WireState,
                written: "key".to_owned(),
                site,
            });
        }
    }
}

/// How [`WireVisit`] reads one level of a macro's tokens.
#[derive(Clone, Copy)]
pub(super) enum Read {
    /// A `json!` invocation's tokens: its string literals and objects.
    Json,
    /// Any other macro's tokens: its string literals and the `json!`
    /// invocations inside them.
    Tokens,
}

impl walk::TokenLevels for WireVisit<'_> {
    type Mode = Read;
    type Stop = std::convert::Infallible;

    #[ix_trace_rs::string_edge]
    fn visit(
        &mut self,
        trees: &[TokenTree],
        from: usize,
        read: &Read,
    ) -> ControlFlow<Self::Stop, walk::Next<Read>> {
        let mut at = from;
        while let Some(tree) = trees.get(at) {
            match (read, tree) {
                (Read::Json, TokenTree::Literal(literal)) => {
                    if let Some(text) = string_of(tree) {
                        self.label(&text, literal.span().start().line);
                    }
                }
                (Read::Json, TokenTree::Group(group)) => {
                    if group.delimiter() == Delimiter::Brace {
                        self.object(&group.stream(), group.span().start().line);
                    }
                    return ControlFlow::Continue(walk::Next::Descend {
                        index: at,
                        mode: Read::Json,
                        resume: at + 1,
                    });
                }
                (Read::Tokens, TokenTree::Ident(ident)) if ident == "json" => {
                    if let (Some(TokenTree::Punct(bang)), Some(TokenTree::Group(_))) =
                        (trees.get(at + 1), trees.get(at + 2))
                    {
                        if bang.as_char() == '!' {
                            return ControlFlow::Continue(walk::Next::Descend {
                                index: at + 2,
                                mode: Read::Json,
                                resume: at + 3,
                            });
                        }
                    }
                }
                (Read::Tokens, TokenTree::Literal(literal)) => {
                    if let Some(text) = string_of(tree) {
                        self.label(&text, literal.span().start().line);
                    }
                }
                (Read::Tokens, TokenTree::Group(_)) => {
                    return ControlFlow::Continue(walk::Next::Descend {
                        index: at,
                        mode: Read::Tokens,
                        resume: at + 1,
                    });
                }
                _ => {}
            }
            at += 1;
        }
        ControlFlow::Continue(walk::Next::Done)
    }

    fn after(&mut self, _: &[TokenTree], _: usize, _: &Read) -> ControlFlow<Self::Stop> {
        ControlFlow::Continue(())
    }
}

/// The comma-separated entries of an object body, empty ones dropped.
fn entries(body: &TokenStream) -> Vec<Vec<TokenTree>> {
    let mut entries = vec![Vec::new()];
    for tree in body.clone() {
        match &tree {
            TokenTree::Punct(punct) if punct.as_char() == ',' => entries.push(Vec::new()),
            _ => entries.last_mut().expect("one entry").push(tree),
        }
    }
    entries.retain(|entry| !entry.is_empty());
    entries
}

pub(super) fn string_of(tree: &TokenTree) -> Option<String> {
    let TokenTree::Literal(literal) = tree else {
        return None;
    };
    syn::parse2::<syn::LitStr>(TokenStream::from(TokenTree::Literal(literal.clone())))
        .ok()
        .map(|text| text.value())
}

/// The string literal that opens an `"name": value` entry.
fn key(entry: &[TokenTree]) -> Option<String> {
    match entry {
        [first, TokenTree::Punct(colon), ..] if colon.as_char() == ':' => string_of(first),
        _ => None,
    }
}

/// The value of an `"name": "literal"` entry, when it is one string literal.
fn value_literal(entry: &[TokenTree]) -> Option<String> {
    match entry {
        [_, TokenTree::Punct(colon), value] if colon.as_char() == ':' => string_of(value),
        _ => None,
    }
}

/// Whether `attrs` mark test-only code: `#[test]`, or a `cfg` expression
/// that names `test` and no `not` or `any`.
#[ix_trace_rs::string_edge]
fn test_only(attrs: &[syn::Attribute]) -> bool {
    attrs.iter().any(|attr| {
        if attr
            .path()
            .segments
            .last()
            .is_some_and(|last| last.ident == "test")
        {
            return true;
        }
        attr.path().is_ident("cfg")
            && attr.meta.require_list().is_ok_and(|list| {
                let mut test = false;
                let mut other = false;
                names(&list.tokens, &mut |name| match name {
                    "test" => test = true,
                    "not" | "any" => other = true,
                    _ => {}
                });
                test && !other
            })
    })
}

/// Call `found` with every identifier of `tokens`, at any group depth.
#[implements("FR-356-AC-10")]
fn names(tokens: &TokenStream, found: &mut impl FnMut(&str)) {
    struct Names<'f, F>(&'f mut F);
    impl<F: FnMut(&str)> walk::TokenLevels for Names<'_, F> {
        type Mode = ();
        type Stop = std::convert::Infallible;

        fn visit(
            &mut self,
            trees: &[TokenTree],
            from: usize,
            (): &(),
        ) -> ControlFlow<Self::Stop, walk::Next<()>> {
            for (index, tree) in trees.iter().enumerate().skip(from) {
                match tree {
                    TokenTree::Ident(ident) => (self.0)(&ident.to_string()),
                    TokenTree::Group(_) => {
                        return ControlFlow::Continue(walk::Next::Descend {
                            index,
                            mode: (),
                            resume: index + 1,
                        })
                    }
                    TokenTree::Literal(_) | TokenTree::Punct(_) => {}
                }
            }
            ControlFlow::Continue(walk::Next::Done)
        }

        fn after(&mut self, _: &[TokenTree], _: usize, (): &()) -> ControlFlow<Self::Stop> {
            ControlFlow::Continue(())
        }
    }
    let ControlFlow::Continue(()) = walk::token_levels(tokens.clone(), (), &mut Names(found));
}

fn item_attrs(item: &syn::Item) -> &[syn::Attribute] {
    match item {
        syn::Item::Const(i) => &i.attrs,
        syn::Item::Enum(i) => &i.attrs,
        syn::Item::ExternCrate(i) => &i.attrs,
        syn::Item::Fn(i) => &i.attrs,
        syn::Item::ForeignMod(i) => &i.attrs,
        syn::Item::Impl(i) => &i.attrs,
        syn::Item::Macro(i) => &i.attrs,
        syn::Item::Mod(i) => &i.attrs,
        syn::Item::Static(i) => &i.attrs,
        syn::Item::Struct(i) => &i.attrs,
        syn::Item::Trait(i) => &i.attrs,
        syn::Item::TraitAlias(i) => &i.attrs,
        syn::Item::Type(i) => &i.attrs,
        syn::Item::Union(i) => &i.attrs,
        syn::Item::Use(i) => &i.attrs,
        _ => &[],
    }
}

/// `attrs` with each `cfg_attr(condition, a, b)` replaced by `a` and `b`,
/// as when the condition holds, at any nesting.
#[implements("FR-356-AC-10")]
fn expanded(attrs: &[syn::Attribute]) -> Vec<syn::Attribute> {
    struct Expand(Vec<syn::Attribute>);
    impl filament_walk::Walk for Expand {
        type Node = syn::Attribute;
        type Frame = ();
        type Stop = std::convert::Infallible;

        fn enter(
            &mut self,
            attr: syn::Attribute,
            children: &mut filament_walk::Children<'_, syn::Attribute>,
        ) -> ControlFlow<Self::Stop> {
            if attr.path().is_ident("cfg_attr") {
                // Split one level at a time: syn's parser buffers every nested
                // group recursively.
                let parsed = attr
                    .meta
                    .require_list()
                    .ok()
                    .and_then(|list| walk::meta_members(&list.tokens));
                if let Some(metas) = parsed {
                    children.extend(metas.into_iter().skip(1).map(|meta| syn::Attribute {
                        pound_token: attr.pound_token,
                        style: syn::AttrStyle::Outer,
                        bracket_token: attr.bracket_token,
                        meta,
                    }));
                    return ControlFlow::Continue(());
                }
            }
            self.0.push(attr);
            ControlFlow::Continue(())
        }

        fn exit(&mut self, (): ()) -> ControlFlow<Self::Stop> {
            ControlFlow::Continue(())
        }
    }
    let mut expand = Expand(Vec::new());
    for attr in attrs {
        let ControlFlow::Continue(()) = filament_walk::walk(&mut expand, attr.clone());
    }
    expand.0
}

impl<'ast> Visit<'ast> for WireVisit<'_> {
    // Attributes hold doc text and serde names, not written documents.
    fn visit_attribute(&mut self, _node: &'ast syn::Attribute) {}

    fn visit_item(&mut self, node: &'ast syn::Item) {
        if !test_only(item_attrs(node)) {
            syn::visit::visit_item(self, node);
        }
    }

    fn visit_impl_item(&mut self, node: &'ast syn::ImplItem) {
        let attrs = match node {
            syn::ImplItem::Const(i) => &i.attrs,
            syn::ImplItem::Fn(i) => &i.attrs,
            syn::ImplItem::Type(i) => &i.attrs,
            syn::ImplItem::Macro(i) => &i.attrs,
            _ => &[][..],
        };
        if !test_only(attrs) {
            syn::visit::visit_impl_item(self, node);
        }
    }

    #[ix_trace_rs::string_edge]
    fn visit_item_impl(&mut self, node: &'ast syn::ItemImpl) {
        if let syn::Type::Path(path) = &*node.self_ty {
            if let Some(ident) = path.path.get_ident() {
                for item in &node.items {
                    if let syn::ImplItem::Const(constant) = item {
                        if constant.ident == "MEMBERS" && !test_only(&constant.attrs) {
                            if let Some(names) = string_array(&constant.expr) {
                                self.consts.push(MembersConst {
                                    ident: ident.to_string(),
                                    names,
                                });
                            }
                        }
                    }
                }
            }
        }
        syn::visit::visit_item_impl(self, node);
    }

    fn visit_item_struct(&mut self, node: &'ast syn::ItemStruct) {
        if let Some(shape) = shape_of(node, self.file) {
            self.shapes.push(shape);
        }
        syn::visit::visit_item_struct(self, node);
    }

    fn visit_expr_lit(&mut self, node: &'ast syn::ExprLit) {
        if let syn::Lit::Str(text) = &node.lit {
            self.label(&text.value(), text.span().start().line);
        }
    }

    fn visit_item_macro(&mut self, node: &'ast syn::ItemMacro) {
        // A `macro_rules!` body is a template, not written output.
        if !node.mac.path.is_ident("macro_rules") {
            self.visit_macro(&node.mac);
        }
    }

    #[ix_trace_rs::string_edge]
    fn visit_macro(&mut self, node: &'ast syn::Macro) {
        if node
            .path
            .segments
            .last()
            .is_some_and(|last| last.ident == "json")
        {
            self.json(&node.tokens);
        } else {
            self.tokens(&node.tokens);
        }
    }
}

fn string_array(expr: &syn::Expr) -> Option<BTreeSet<String>> {
    let syn::Expr::Array(array) = expr else {
        return None;
    };
    array
        .elems
        .iter()
        .map(|elem| match elem {
            syn::Expr::Lit(syn::ExprLit {
                lit: syn::Lit::Str(text),
                ..
            }) => Some(text.value()),
            _ => None,
        })
        .collect()
}

/// The serde name of every member a `Deserialize` struct reads, when it
/// derives `Deserialize` and has named fields.
#[implements("FR-272-AC-8")]
#[ix_trace_rs::string_edge]
fn shape_of(node: &syn::ItemStruct, file: &str) -> Option<StructShape> {
    let mut derives = false;
    let struct_attrs = expanded(&node.attrs);
    for attr in &struct_attrs {
        if attr.path().is_ident("derive") {
            let _ = attr.parse_nested_meta(|meta| {
                derives |= meta
                    .path
                    .segments
                    .last()
                    .is_some_and(|last| last.ident == "Deserialize");
                Ok(())
            });
        }
    }
    let syn::Fields::Named(fields) = &node.fields else {
        return None;
    };
    if !derives {
        return None;
    }
    let mut strict = false;
    let mut rule = None;
    for attr in struct_attrs
        .iter()
        .filter(|attr| attr.path().is_ident("serde"))
    {
        let _ = attr.parse_nested_meta(|meta| {
            if meta.path.is_ident("deny_unknown_fields") {
                strict = true;
            } else if meta.path.is_ident("rename_all") {
                rule = deserialize_name(&meta)?.and_then(|name| RenameRule::from_name(&name));
            } else {
                skip_value(&meta)?;
            }
            Ok(())
        });
    }
    let mut flattened = false;
    let mut names = BTreeSet::new();
    for field in &fields.named {
        let mut renamed = None;
        let mut skipped = false;
        for attr in expanded(&field.attrs)
            .iter()
            .filter(|attr| attr.path().is_ident("serde"))
        {
            let _ = attr.parse_nested_meta(|meta| {
                if meta.path.is_ident("flatten") {
                    flattened = true;
                } else if meta.path.is_ident("skip") || meta.path.is_ident("skip_deserializing") {
                    skipped = true;
                } else if meta.path.is_ident("rename") {
                    renamed = deserialize_name(&meta)?;
                } else {
                    skip_value(&meta)?;
                }
                Ok(())
            });
        }
        if skipped {
            continue;
        }
        let ident = field.ident.as_ref()?.to_string();
        let ident = ident.strip_prefix("r#").unwrap_or(&ident).to_owned();
        names.insert(renamed.unwrap_or_else(|| match rule {
            Some(rule) => rule.apply(&ident),
            None => ident,
        }));
    }
    Some(StructShape {
        ident: node.ident.to_string(),
        tagged: tagged(&node.attrs),
        strict,
        flattened,
        names,
        site: Site {
            file: file.to_owned(),
            line: node.ident.span().start().line,
        },
    })
}

/// `= "name"` or `(deserialize = "name", ..)` after a serde key.
fn deserialize_name(meta: &syn::meta::ParseNestedMeta<'_>) -> syn::Result<Option<String>> {
    if meta.input.peek(syn::Token![=]) {
        let text: syn::LitStr = meta.value()?.parse()?;
        return Ok(Some(text.value()));
    }
    let mut name = None;
    meta.parse_nested_meta(|inner| {
        if inner.path.is_ident("deserialize") {
            let text: syn::LitStr = inner.value()?.parse()?;
            name = Some(text.value());
        } else {
            skip_value(&inner)?;
        }
        Ok(())
    })?;
    Ok(name)
}

/// Consume the value of a serde key the reader does not use.
fn skip_value(meta: &syn::meta::ParseNestedMeta<'_>) -> syn::Result<()> {
    if meta.input.peek(syn::Token![=]) {
        let _: syn::Expr = meta.value()?.parse()?;
    } else if meta.input.peek(syn::token::Paren) {
        let content;
        syn::parenthesized!(content in meta.input);
        let _: TokenStream = content.parse()?;
    }
    Ok(())
}

/// A serde `rename_all` rule that changes a snake-case field name.
#[derive(Clone, Copy)]
enum RenameRule {
    Lower,
    /// `UPPERCASE` and `SCREAMING_SNAKE_CASE` spell a field the same way.
    Upper,
    Pascal,
    Camel,
    Kebab,
    ScreamingKebab,
}

impl RenameRule {
    /// The rule a `rename_all` value names; `None` for `snake_case` and any
    /// other spelling, which leave a field name as written.
    #[implements("FR-272-AC-8")]
    #[ix_trace_rs::string_edge]
    fn from_name(name: &str) -> Option<Self> {
        match name {
            "lowercase" => Some(Self::Lower),
            "UPPERCASE" | "SCREAMING_SNAKE_CASE" => Some(Self::Upper),
            "PascalCase" => Some(Self::Pascal),
            "camelCase" => Some(Self::Camel),
            "kebab-case" => Some(Self::Kebab),
            "SCREAMING-KEBAB-CASE" => Some(Self::ScreamingKebab),
            _ => None,
        }
    }

    /// The rule applied to a snake-case field name.
    #[implements("FR-272-AC-8")]
    fn apply(self, name: &str) -> String {
        let words: Vec<&str> = name.split('_').filter(|word| !word.is_empty()).collect();
        let capital = |word: &str| {
            let mut chars = word.chars();
            chars.next().map_or_else(String::new, |first| {
                first.to_uppercase().collect::<String>() + chars.as_str()
            })
        };
        match self {
            Self::Lower => name.to_lowercase(),
            Self::Upper => name.to_uppercase(),
            Self::Pascal => words.iter().map(|word| capital(word)).collect(),
            Self::Camel => words
                .iter()
                .enumerate()
                .map(|(index, word)| {
                    if index == 0 {
                        (*word).to_owned()
                    } else {
                        capital(word)
                    }
                })
                .collect(),
            Self::Kebab => name.replace('_', "-"),
            Self::ScreamingKebab => name.to_uppercase().replace('_', "-"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    /// FR-356-AC-10: a `json!` object nested in 100,000 groups of another
    /// macro's tokens, lexed by proc-macro2, is read on a 512 KiB stack:
    /// exactly one hand-written transition identity is found.
    #[test]
    #[trace("TC-3246", "FR-356-AC-10")]
    fn a_json_object_under_100000_groups_is_read_on_a_small_stack() {
        let hits = std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                let source = format!(
                    "{}json!({{\"type\": \"transition\"}}){}",
                    "[".repeat(100_000),
                    "]".repeat(100_000)
                );
                let stream: TokenStream = source.parse().expect("the groups lex");
                let labels = BTreeSet::new();
                let mut visit = WireVisit::new("fixture.rs", &labels, (false, false, false));
                visit.tokens(&stream);
                visit
                    .hits
                    .iter()
                    .map(|hit| {
                        (
                            matches!(hit.rule, Rule::WireTransition),
                            hit.written.clone(),
                        )
                    })
                    .collect::<Vec<_>>()
            })
            .expect("spawn the small-stack thread")
            .join()
            .expect("the small-stack thread finishes");
        assert_eq!(hits, [(true, "transition".to_owned())]);
    }
}
