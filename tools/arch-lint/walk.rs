// SPDX-License-Identifier: AGPL-3.0-or-later
//! The shapes of source walk that arch-lint and `xtask` share, each run on
//! `filament-walk`'s heap stack so that no walk's native stack grows with
//! the depth of its input (FR-356): the leaves of a `use` tree, a token
//! stream one nesting level at a time, a directory tree, the items of a
//! file's inline modules, and a module tree that follows `mod x;` files.
//!
//! syn's own recursion (its parser, the `syn::visit` default traversal and
//! its derived `Drop`, `Clone` and `Debug`) is outside these helpers.

use std::{
    fs, io,
    ops::ControlFlow,
    path::{Path, PathBuf},
    rc::Rc,
};

use filament_walk::{walk, Children, Walk};
use ix_trace_rs::implements;
use proc_macro2::{TokenStream, TokenTree};
use syn::visit::Visit as _;

/// Whether `attrs` excludes an item from production code via `#[cfg(test)]`.
#[implements("FR-356-AC-10", "FR-068-AC-6", "FR-272-AC-6")]
pub fn has_cfg_test(attrs: &[syn::Attribute]) -> bool {
    attrs.iter().any(|attr| {
        if !attr.path().is_ident("cfg") {
            return false;
        }
        fn is_test_only(meta: &syn::Meta) -> bool {
            match meta {
                syn::Meta::Path(path) => path.is_ident("test"),
                syn::Meta::List(list) => {
                    let Ok(nested) = list.parse_args_with(
                        syn::punctuated::Punctuated::<syn::Meta, syn::Token![,]>::parse_terminated,
                    ) else {
                        return false;
                    };
                    if list.path.is_ident("cfg") {
                        nested.len() == 1 && nested.first().is_some_and(is_test_only)
                    } else if list.path.is_ident("all") {
                        nested.iter().any(is_test_only)
                    } else if list.path.is_ident("any") {
                        !nested.is_empty() && nested.iter().all(is_test_only)
                    } else {
                        false
                    }
                }
                syn::Meta::NameValue(_) => false,
            }
        }
        is_test_only(&attr.meta)
    })
}

/// Whether the `cfg` atom is `test`.
#[must_use]
pub fn is_test_atom(atom: &syn::Meta) -> bool {
    matches!(atom, syn::Meta::Path(path) if path.is_ident("test"))
}

/// The `cfg` predicate walk of [`cfg_implies`]: one value per finished
/// member, joined where its `all` or `any` closes.
struct Implies<F> {
    atom: F,
    values: Vec<bool>,
}

impl<F: Fn(&syn::Meta) -> bool> Walk for Implies<F> {
    type Node = syn::Meta;
    /// For `all` (`true`) or `any`, where its members' values start.
    type Frame = Option<(bool, usize)>;
    type Stop = std::convert::Infallible;

    fn enter(
        &mut self,
        meta: syn::Meta,
        children: &mut Children<'_, syn::Meta>,
    ) -> ControlFlow<Self::Stop, Self::Frame> {
        if let syn::Meta::List(list) = &meta {
            let all = list.path.is_ident("all");
            if all || list.path.is_ident("any") {
                children.extend(meta_members(&list.tokens).unwrap_or_default());
                return ControlFlow::Continue(Some((all, self.values.len())));
            }
        }
        self.values.push((self.atom)(&meta));
        ControlFlow::Continue(None)
    }

    fn exit(&mut self, junction: Self::Frame) -> ControlFlow<Self::Stop> {
        if let Some((all, start)) = junction {
            let members = self.values.split_off(start.min(self.values.len()));
            self.values.push(if all {
                members.contains(&true)
            } else {
                !members.is_empty() && !members.contains(&false)
            });
        }
        ControlFlow::Continue(())
    }
}

/// Whether the `cfg` predicate holds only where an atom `atom` admits holds:
/// such an atom, an `all` with one that implies it, or a non-empty `any`
/// whose members all do.
#[implements("FR-356-AC-10")]
#[must_use]
pub fn cfg_implies(predicate: &syn::Meta, atom: impl Fn(&syn::Meta) -> bool) -> bool {
    let mut implies = Implies {
        atom,
        values: Vec::new(),
    };
    let ControlFlow::Continue(()) = walk(&mut implies, predicate.clone());
    implies.values.pop().unwrap_or(false)
}

/// What one leaf of a `use` tree binds.
#[derive(Clone, Copy)]
pub enum UseLeafKind<'a> {
    /// `name`, `self` included.
    Name(&'a syn::UseName),
    /// `name as alias`.
    Rename(&'a syn::UseRename),
    /// `*`.
    Glob(&'a syn::UseGlob),
}

/// One leaf of a `use` tree with the path segments that lead to it.
#[derive(Clone)]
pub struct UseLeaf<'a> {
    /// The `UseTree::Path` segments above the leaf, outermost first.
    pub prefix: Vec<&'a syn::Ident>,
    /// The leaf itself.
    pub kind: UseLeafKind<'a>,
}

struct UseLeaves<'a> {
    prefix: Vec<&'a syn::Ident>,
    leaves: Vec<UseLeaf<'a>>,
}

impl<'a> Walk for UseLeaves<'a> {
    type Node = &'a syn::UseTree;
    /// Whether entering the node pushed a prefix segment.
    type Frame = bool;
    type Stop = std::convert::Infallible;

    fn enter(
        &mut self,
        tree: &'a syn::UseTree,
        children: &mut Children<'_, &'a syn::UseTree>,
    ) -> ControlFlow<Self::Stop, bool> {
        let kind = match tree {
            syn::UseTree::Path(path) => {
                self.prefix.push(&path.ident);
                children.push(&path.tree);
                return ControlFlow::Continue(true);
            }
            syn::UseTree::Group(group) => {
                children.extend(&group.items);
                return ControlFlow::Continue(false);
            }
            syn::UseTree::Name(name) => UseLeafKind::Name(name),
            syn::UseTree::Rename(rename) => UseLeafKind::Rename(rename),
            syn::UseTree::Glob(glob) => UseLeafKind::Glob(glob),
        };
        self.leaves.push(UseLeaf {
            prefix: self.prefix.clone(),
            kind,
        });
        ControlFlow::Continue(false)
    }

    fn exit(&mut self, pushed: bool) -> ControlFlow<Self::Stop> {
        if pushed {
            self.prefix.pop();
        }
        ControlFlow::Continue(())
    }
}

/// Every leaf of `tree`, in source order.
#[implements("FR-356-AC-10")]
#[must_use]
pub fn use_leaves(tree: &syn::UseTree) -> Vec<UseLeaf<'_>> {
    let mut leaves = UseLeaves {
        prefix: Vec::new(),
        leaves: Vec::new(),
    };
    let ControlFlow::Continue(()) = walk(&mut leaves, tree);
    leaves.leaves
}

/// What [`TokenLevels::visit`] asks the walk to do next.
#[derive(Debug)]
pub enum Next<M> {
    /// The level is finished.
    Done,
    /// Walk the stream of the group at `index` in `mode`, then call
    /// [`TokenLevels::after`] for it and resume this level at `resume`.
    Descend {
        /// The group's index in the level's slice.
        index: usize,
        /// The mode the group's stream is walked in.
        mode: M,
        /// Where [`TokenLevels::visit`] resumes this level.
        resume: usize,
    },
}

/// A walk over a token stream one nesting level at a time: the visitor sees
/// each level's whole sibling slice, so it can look ahead, and chooses which
/// groups to descend and in which mode.
pub trait TokenLevels {
    /// How a level is read (a walk with one reading uses `()`).
    type Mode;
    /// The value that ends the walk early.
    type Stop;

    /// Visit `trees` from `from` on, up to the next group to descend.
    fn visit(
        &mut self,
        trees: &[TokenTree],
        from: usize,
        mode: &Self::Mode,
    ) -> ControlFlow<Self::Stop, Next<Self::Mode>>;

    /// Called once the group at `index`, descended from `visit`, is
    /// finished, before `visit` resumes the level.
    fn after(
        &mut self,
        trees: &[TokenTree],
        index: usize,
        mode: &Self::Mode,
    ) -> ControlFlow<Self::Stop>;
}

enum Level<M> {
    /// Visit `trees` from `from` in `mode`.
    Visit {
        trees: Rc<[TokenTree]>,
        from: usize,
        mode: M,
    },
    /// The descended group at `index` is finished: call `after`, then
    /// visit the level again from `resume`.
    Resume {
        trees: Rc<[TokenTree]>,
        index: usize,
        resume: usize,
        mode: M,
    },
}

struct Levels<'v, V>(&'v mut V);

impl<V: TokenLevels> Walk for Levels<'_, V> {
    type Node = Level<V::Mode>;
    type Frame = ();
    type Stop = V::Stop;

    fn enter(
        &mut self,
        node: Level<V::Mode>,
        children: &mut Children<'_, Level<V::Mode>>,
    ) -> ControlFlow<V::Stop> {
        let (trees, from, mode) = match node {
            Level::Visit { trees, from, mode } => (trees, from, mode),
            Level::Resume {
                trees,
                index,
                resume,
                mode,
            } => {
                self.0.after(&trees, index, &mode)?;
                (trees, resume, mode)
            }
        };
        if let Next::Descend {
            index,
            mode: inner,
            resume,
        } = self.0.visit(&trees, from, &mode)?
        {
            let stream = match trees.get(index) {
                Some(TokenTree::Group(group)) => group.stream(),
                _ => TokenStream::new(),
            };
            children.push(Level::Visit {
                trees: stream.into_iter().collect(),
                from: 0,
                mode: inner,
            });
            children.push(Level::Resume {
                trees,
                index,
                resume,
                mode,
            });
        }
        ControlFlow::Continue(())
    }

    fn exit(&mut self, (): ()) -> ControlFlow<V::Stop> {
        ControlFlow::Continue(())
    }
}

/// Walk `root` level by level with `visitor`, starting in `mode`.
#[implements("FR-356-AC-10")]
pub fn token_levels<V: TokenLevels>(
    root: TokenStream,
    mode: V::Mode,
    visitor: &mut V,
) -> ControlFlow<V::Stop> {
    walk(
        &mut Levels(visitor),
        Level::Visit {
            trees: root.into_iter().collect(),
            from: 0,
            mode,
        },
    )
}

/// The comma-separated members of a meta list's `tokens`, each a
/// `syn::Meta`, as `Punctuated::<syn::Meta, Token![,]>::parse_terminated`
/// reads them, or `None` where that parse fails. A member written
/// `name(…)` keeps its parenthesised tokens unparsed, so that a nesting such
/// as `cfg_attr(a, cfg_attr(a, …))` is read one level at a time: syn's own
/// parser builds its token buffer recursively over every nested group.
///
/// The members are split at each comma outside a group. A comma between
/// generic arguments (`a = f::<A, B>`) is not inside a group, so when a split
/// member fails to parse and the list holds a `<`, the list is read by
/// `parse_terminated` itself.
#[implements("FR-356-AC-10")]
#[must_use]
pub fn meta_members(tokens: &TokenStream) -> Option<Vec<syn::Meta>> {
    let mut members = Vec::new();
    let mut run = Vec::new();
    let mut angle = false;
    for tree in tokens.clone() {
        match &tree {
            TokenTree::Punct(punct) if punct.as_char() == ',' => {
                match meta_member(std::mem::take(&mut run)) {
                    Some(member) => members.push(member),
                    None => return terminated(tokens, angle),
                }
                continue;
            }
            TokenTree::Punct(punct) if punct.as_char() == '<' => angle = true,
            _ => {}
        }
        run.push(tree);
    }
    if !run.is_empty() {
        let Some(member) = meta_member(run) else {
            return terminated(tokens, angle);
        };
        members.push(member);
    }
    Some(members)
}

/// [`meta_members`] when a split member did not parse: `parse_terminated`
/// over the whole list where it holds a `<`, else the same failure.
fn terminated(tokens: &TokenStream, angle: bool) -> Option<Vec<syn::Meta>> {
    use syn::parse::Parser as _;
    if !angle {
        return None;
    }
    syn::punctuated::Punctuated::<syn::Meta, syn::Token![,]>::parse_terminated
        .parse2(tokens.clone())
        .ok()
        .map(|members| members.into_iter().collect())
}

/// One member of [`meta_members`].
fn meta_member(run: Vec<TokenTree>) -> Option<syn::Meta> {
    if let [TokenTree::Ident(name), TokenTree::Group(group)] = run.as_slice() {
        if group.delimiter() == proc_macro2::Delimiter::Parenthesis {
            return Some(syn::Meta::List(syn::MetaList {
                path: syn::Path::from(name.clone()),
                delimiter: syn::MacroDelimiter::Paren(syn::token::Paren(group.delim_span())),
                tokens: group.stream(),
            }));
        }
    }
    syn::parse2(run.into_iter().collect()).ok()
}

/// The kind of a directory entry, read without following a symbolic link.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Kind {
    /// A directory: [`rs_files`]'s `keep` decides whether it is walked.
    Dir,
    /// Anything else that is not a symbolic link.
    File,
    /// A symbolic link, never followed.
    Symlink,
}

/// A directory walk that could not read `path`.
#[derive(Debug)]
pub struct WalkError {
    /// The directory or entry that failed.
    pub path: PathBuf,
    /// Why.
    pub source: io::Error,
}

enum DirNode {
    /// Read and sort a directory, then walk its entries.
    Dir(PathBuf),
    /// Walk the entries of a read directory from `next` on.
    Resume(Rc<[fs::DirEntry]>, usize),
}

struct DirWalk<F> {
    keep: F,
    files: Vec<PathBuf>,
}

impl<F: FnMut(&Path, Kind) -> bool> DirWalk<F> {
    fn entries(
        &mut self,
        entries: Rc<[fs::DirEntry]>,
        from: usize,
        children: &mut Children<'_, DirNode>,
    ) -> ControlFlow<WalkError> {
        for (index, entry) in entries.iter().enumerate().skip(from) {
            let path = entry.path();
            let file_type = match entry.file_type() {
                Ok(file_type) => file_type,
                Err(source) => return ControlFlow::Break(WalkError { path, source }),
            };
            let kind = if file_type.is_dir() {
                Kind::Dir
            } else if file_type.is_symlink() {
                Kind::Symlink
            } else {
                Kind::File
            };
            if !(self.keep)(&path, kind) {
                continue;
            }
            if kind == Kind::Dir {
                children.push(DirNode::Dir(path));
                children.push(DirNode::Resume(entries, index + 1));
                return ControlFlow::Continue(());
            }
            self.files.push(path);
        }
        ControlFlow::Continue(())
    }
}

impl<F: FnMut(&Path, Kind) -> bool> Walk for DirWalk<F> {
    type Node = DirNode;
    type Frame = ();
    type Stop = WalkError;

    fn enter(
        &mut self,
        node: DirNode,
        children: &mut Children<'_, DirNode>,
    ) -> ControlFlow<WalkError> {
        match node {
            DirNode::Dir(directory) => {
                let read = fs::read_dir(&directory)
                    .and_then(|entries| entries.collect::<io::Result<Vec<_>>>());
                let mut entries = match read {
                    Ok(entries) => entries,
                    Err(source) => {
                        return ControlFlow::Break(WalkError {
                            path: directory,
                            source,
                        })
                    }
                };
                entries.sort_by_key(fs::DirEntry::path);
                self.entries(entries.into(), 0, children)
            }
            DirNode::Resume(entries, next) => self.entries(entries, next, children),
        }
    }

    fn exit(&mut self, (): ()) -> ControlFlow<WalkError> {
        ControlFlow::Continue(())
    }
}

/// The files under `root` that `keep` admits, in `Path` order: a directory
/// is walked when `keep` admits it as [`Kind::Dir`], and a file or symbolic
/// link (never followed) is listed when `keep` admits it. Each directory is
/// read in full and sorted before any of its entries is walked.
///
/// # Errors
///
/// The first directory, in that order, that cannot be read, or the first
/// entry whose type cannot be read.
#[implements("FR-356-AC-10")]
pub fn rs_files(
    root: &Path,
    keep: impl FnMut(&Path, Kind) -> bool,
) -> Result<Vec<PathBuf>, WalkError> {
    let mut dirs = DirWalk {
        keep,
        files: Vec::new(),
    };
    match walk(&mut dirs, DirNode::Dir(root.to_path_buf())) {
        ControlFlow::Continue(()) => Ok(dirs.files),
        ControlFlow::Break(error) => Err(error),
    }
}

/// Whether `path` names a `.rs` file.
#[must_use]
pub fn is_rs(path: &Path) -> bool {
    path.extension().is_some_and(|extension| extension == "rs")
}

/// A visitor of the items of a file's inline modules, in source order.
pub trait ModuleItems<'a> {
    /// An item that is not a module.
    fn item(&mut self, item: &'a syn::Item);
    /// A module item: return `true` to walk its inline content, which is
    /// then closed by [`ModuleItems::exit_module`].
    fn module(&mut self, module: &'a syn::ItemMod) -> bool;
    /// The end of a module whose content [`ModuleItems::module`] walked.
    fn exit_module(&mut self, module: &'a syn::ItemMod);
}

struct Inline<'a, 'v, V>(&'v mut V, std::marker::PhantomData<&'a syn::Item>);

impl<'a, V: ModuleItems<'a>> Walk for Inline<'a, '_, V> {
    type Node = &'a syn::Item;
    type Frame = Option<&'a syn::ItemMod>;
    type Stop = std::convert::Infallible;

    fn enter(
        &mut self,
        item: &'a syn::Item,
        children: &mut Children<'_, &'a syn::Item>,
    ) -> ControlFlow<Self::Stop, Option<&'a syn::ItemMod>> {
        let syn::Item::Mod(module) = item else {
            self.0.item(item);
            return ControlFlow::Continue(None);
        };
        let Some((_, items)) = &module.content else {
            self.0.module(module);
            return ControlFlow::Continue(None);
        };
        if !self.0.module(module) {
            return ControlFlow::Continue(None);
        }
        children.extend(items);
        ControlFlow::Continue(Some(module))
    }

    fn exit(&mut self, module: Option<&'a syn::ItemMod>) -> ControlFlow<Self::Stop> {
        if let Some(module) = module {
            self.0.exit_module(module);
        }
        ControlFlow::Continue(())
    }
}

/// Walk `items` and the content of each inline module `visitor` admits, in
/// source order (pre-order), without following `mod x;` files.
#[implements("FR-356-AC-10")]
pub fn module_items<'a, V: ModuleItems<'a>>(items: &'a [syn::Item], visitor: &mut V) {
    let mut inline = Inline(visitor, std::marker::PhantomData);
    for item in items {
        let ControlFlow::Continue(()) = walk(&mut inline, item);
    }
}

/// How [`ModuleVisitor::module`] continues at a module item.
pub enum Entry<C> {
    /// Not walked.
    Skip,
    /// Walk the module's inline content in `C`.
    Inline(C),
    /// Walk the items of the module's file, already read, in `C`.
    File(C, Vec<syn::Item>),
}

/// A visitor of a module tree whose modules may live in their own files.
/// Each module, the root included, has a context of type `Ctx` that is
/// open while its items are walked and closed after its last one.
pub trait ModuleVisitor {
    /// What the visitor keeps for one open module.
    type Ctx;
    /// The value that ends the walk early, such as the first error.
    type Stop;

    /// A module item of the module `parent`. `inline` says whether it has
    /// inline content; [`Entry::Inline`] is only honoured when it has.
    fn module(
        &mut self,
        module: &syn::ItemMod,
        inline: bool,
        parent: &mut Self::Ctx,
    ) -> ControlFlow<Self::Stop, Entry<Self::Ctx>>;

    /// An item that is not a module, of the module `ctx`.
    fn item(&mut self, item: syn::Item, ctx: &mut Self::Ctx) -> ControlFlow<Self::Stop>;

    /// Close the module `ctx` after its last item. `parent` is the module
    /// that declared it, or `None` for the root.
    fn exit_module(
        &mut self,
        ctx: Self::Ctx,
        parent: Option<&mut Self::Ctx>,
    ) -> ControlFlow<Self::Stop>;
}

enum ModuleNode<C> {
    Scope(C, Vec<syn::Item>),
    Item(Box<syn::Item>),
}

struct Modules<'v, V: ModuleVisitor> {
    visitor: &'v mut V,
    open: Vec<V::Ctx>,
}

impl<V: ModuleVisitor> Walk for Modules<'_, V> {
    type Node = ModuleNode<V::Ctx>;
    /// Whether the node opened a module.
    type Frame = bool;
    type Stop = V::Stop;

    fn enter(
        &mut self,
        node: ModuleNode<V::Ctx>,
        children: &mut Children<'_, ModuleNode<V::Ctx>>,
    ) -> ControlFlow<V::Stop, bool> {
        let item = match node {
            ModuleNode::Scope(ctx, items) => {
                self.open.push(ctx);
                children.extend(
                    items
                        .into_iter()
                        .map(|item| ModuleNode::Item(Box::new(item))),
                );
                return ControlFlow::Continue(true);
            }
            ModuleNode::Item(item) => *item,
        };
        let Some(parent) = self.open.last_mut() else {
            return ControlFlow::Continue(false);
        };
        let syn::Item::Mod(mut module) = item else {
            self.visitor.item(item, parent)?;
            return ControlFlow::Continue(false);
        };
        // Moved out so the declaration drops without its content.
        let content = module.content.take().map(|(_, items)| items);
        match self.visitor.module(&module, content.is_some(), parent)? {
            Entry::Skip => {}
            Entry::Inline(ctx) => {
                children.push(ModuleNode::Scope(ctx, content.unwrap_or_default()));
            }
            Entry::File(ctx, items) => children.push(ModuleNode::Scope(ctx, items)),
        }
        ControlFlow::Continue(false)
    }

    fn exit(&mut self, opened: bool) -> ControlFlow<V::Stop> {
        if !opened {
            return ControlFlow::Continue(());
        }
        let Some(ctx) = self.open.pop() else {
            return ControlFlow::Continue(());
        };
        self.visitor.exit_module(ctx, self.open.last_mut())
    }
}

/// Walk the module tree whose root module `root` holds `items`: every item
/// in declaration order, each module's content (inline, or a file
/// [`ModuleVisitor::module`] read) before the item after it, and each
/// module closed after its last item, the root last.
#[implements("FR-356-AC-10")]
pub fn walk_modules<V: ModuleVisitor>(
    root: V::Ctx,
    items: Vec<syn::Item>,
    visitor: &mut V,
) -> ControlFlow<V::Stop> {
    walk(
        &mut Modules {
            visitor,
            open: Vec::new(),
        },
        ModuleNode::Scope(root, items),
    )
}

/// Whether an item with `attributes` exists only for tests or for the
/// `test-support` feature: `#[test]`, or a `cfg` that requires `test` or
/// `feature = "test-support"`.
#[must_use]
pub fn test_only(attributes: &[syn::Attribute]) -> bool {
    attributes.iter().any(|attribute| {
        attribute.path().is_ident("test")
            || (attribute.path().is_ident("cfg")
                && attribute.parse_args::<syn::Meta>().is_ok_and(|predicate| {
                    cfg_implies(&predicate, |atom| {
                        is_test_atom(atom) || is_test_support(atom)
                    })
                }))
    })
}

fn is_test_support(atom: &syn::Meta) -> bool {
    let syn::Meta::NameValue(pair) = atom else {
        return false;
    };
    pair.path.is_ident("feature")
        && matches!(
            &pair.value,
            syn::Expr::Lit(syn::ExprLit {
                lit: syn::Lit::Str(value),
                ..
            }) if value.value() == "test-support"
        )
}

fn path_attribute(attributes: &[syn::Attribute]) -> Option<String> {
    attributes.iter().find_map(|attribute| {
        let syn::Meta::NameValue(pair) = &attribute.meta else {
            return None;
        };
        match &pair.value {
            syn::Expr::Lit(syn::ExprLit {
                lit: syn::Lit::Str(value),
                ..
            }) if pair.path.is_ident("path") => Some(value.value()),
            _ => None,
        }
    })
}

/// The attributes of an item that has them.
#[must_use]
pub fn item_attributes(item: &syn::Item) -> Option<&[syn::Attribute]> {
    use syn::Item;
    Some(match item {
        Item::Const(item) => &item.attrs,
        Item::Enum(item) => &item.attrs,
        Item::Fn(item) => &item.attrs,
        Item::Impl(item) => &item.attrs,
        Item::Macro(item) => &item.attrs,
        Item::Mod(item) => &item.attrs,
        Item::Static(item) => &item.attrs,
        Item::Struct(item) => &item.attrs,
        Item::Trait(item) => &item.attrs,
        Item::Type(item) => &item.attrs,
        Item::Union(item) => &item.attrs,
        Item::Use(item) => &item.attrs,
        _ => return None,
    })
}

/// Collects the `use` renames of an item and the items nested in it.
struct Renames<'a>(
    &'a mut std::collections::BTreeMap<String, String>,
    &'a mut std::collections::BTreeSet<String>,
);

impl<'ast> syn::visit::Visit<'ast> for Renames<'_> {
    fn visit_item(&mut self, item: &'ast syn::Item) {
        if !item_attributes(item).is_some_and(test_only) {
            syn::visit::visit_item(self, item);
        }
    }

    fn visit_item_use(&mut self, item: &'ast syn::ItemUse) {
        for leaf in use_leaves(&item.tree) {
            match leaf.kind {
                UseLeafKind::Rename(rename) => {
                    self.0
                        .insert(rename.rename.to_string(), rename.ident.to_string());
                }
                UseLeafKind::Glob(_) => {
                    if let Some(parent) = leaf.prefix.last() {
                        self.1.insert(parent.to_string());
                    }
                }
                UseLeafKind::Name(_) => {}
            }
        }
    }
}

/// One source file of a package: its name relative to the workspace root and
/// the `use` renames it holds, rename to original name.
#[derive(Debug)]
pub struct SourceFile {
    /// The file, relative to the root, with `/` separators.
    pub name: String,
    /// `use x as y` bindings outside test-only items: `y` to `x`.
    pub renames: std::collections::BTreeMap<String, String>,
    /// The last path segment of each `use path::*` outside test-only items.
    pub globs: std::collections::BTreeSet<String>,
}

/// The production modules of one package, read from its target roots.
#[derive(Default)]
pub struct SourceTree {
    /// Every file read, in the order it was opened.
    pub files: Vec<SourceFile>,
    /// Every item outside test-only code with the index of its file.
    pub items: Vec<(usize, syn::Item)>,
}

/// Why a module tree could not be read.
#[derive(Debug)]
pub enum SourceTreeError {
    /// A source file could not be read.
    Io(PathBuf, io::Error),
    /// A source file does not parse as Rust.
    Parse(PathBuf, syn::Error),
    /// A `mod x;` names no file.
    Unresolved {
        /// The module name.
        module: String,
        /// The file that declares it.
        declared_in: String,
        /// The file it should have been.
        expected: PathBuf,
    },
}

/// Physical source and lookup directories of one open Rust module.
///
/// Lexical module names and item visibility remain the visitor's responsibility.
#[derive(Clone, Debug)]
pub struct ModuleLocation {
    /// The physical file whose items are being visited.
    pub source: PathBuf,
    /// The directory a `mod x;` of this module looks in.
    children: PathBuf,
    /// The directory a `#[path]` of this module is relative to.
    paths: PathBuf,
}

impl ModuleLocation {
    /// The target root, whose module files and path attributes are relative to
    /// its containing directory.
    #[must_use]
    #[implements("FR-356-AC-10")]
    pub fn root(target: &Path) -> Self {
        let directory = target.parent().map(Path::to_path_buf).unwrap_or_default();
        Self {
            source: target.to_owned(),
            children: directory.clone(),
            paths: directory,
        }
    }

    /// An inline child in the same physical file, owning its `#[path]` or
    /// named directory for nested modules.
    #[must_use]
    #[implements("FR-356-AC-10")]
    pub fn inline(&self, module: &syn::ItemMod) -> Self {
        let directory = path_attribute(&module.attrs)
            .map(|path| self.paths.join(path))
            .unwrap_or_else(|| {
                self.children
                    .join(module.ident.to_string().trim_start_matches("r#"))
            });
        Self {
            source: self.source.clone(),
            children: directory.clone(),
            paths: directory,
        }
    }

    /// Resolve a literal include from the physical file containing it.
    #[must_use]
    #[implements("FR-356-AC-10")]
    pub fn include_path(&self, path: &Path) -> PathBuf {
        self.source
            .parent()
            .unwrap_or_else(|| Path::new(""))
            .join(path)
    }

    /// Open an included source file with the same lookup rules as a target
    /// root. The caller retains its logical module and package identity.
    #[must_use]
    #[implements("FR-356-AC-10")]
    pub fn included(&self, path: &Path) -> Self {
        Self::root(&self.include_path(path))
    }

    /// Resolve an out-of-line child, retaining the existing file and directory
    /// ownership rules for flat, `mod.rs` and explicit `#[path]` modules.
    ///
    /// # Errors
    ///
    /// The expected physical path when the module has no source file. The
    /// caller supplies its own module/declaration identity in the diagnostic.
    #[implements("FR-356-AC-10")]
    pub fn file(&self, module: &syn::ItemMod) -> Result<Self, PathBuf> {
        let name = module.ident.to_string();
        let name = name.trim_start_matches("r#");
        let (file, owns_directory) = match path_attribute(&module.attrs) {
            Some(path) => (self.paths.join(path), true),
            None => {
                let flat = self.children.join(format!("{name}.rs"));
                if flat.is_file() {
                    (flat, false)
                } else {
                    (self.children.join(name).join("mod.rs"), true)
                }
            }
        };
        if !file.is_file() {
            return Err(file);
        }
        let directory = file.parent().map(Path::to_path_buf).unwrap_or_default();
        let children = if owns_directory {
            directory.clone()
        } else {
            directory.join(name)
        };
        Ok(Self {
            source: file,
            children,
            paths: directory,
        })
    }
}

/// A source-tree file index and the physical location of its open module.
struct ModuleContext {
    source: usize,
    location: ModuleLocation,
}

struct TreeReader<'a> {
    root: &'a Path,
    tree: &'a mut SourceTree,
    include_test_support: bool,
}

impl TreeReader<'_> {
    fn is_test_only(&self, attributes: &[syn::Attribute]) -> bool {
        if self.include_test_support {
            attributes
                .iter()
                .any(|attribute| attribute.path().is_ident("test"))
                || has_cfg_test(attributes)
        } else {
            test_only(attributes)
        }
    }

    fn read(&mut self, path: &Path) -> Result<(usize, Vec<syn::Item>), SourceTreeError> {
        let text = fs::read_to_string(path)
            .map_err(|error| SourceTreeError::Io(path.to_owned(), error))?;
        let file = syn::parse_file(&text)
            .map_err(|error| SourceTreeError::Parse(path.to_owned(), error))?;
        let name = path
            .strip_prefix(self.root)
            .unwrap_or(path)
            .to_string_lossy()
            .replace('\\', "/");
        self.tree.files.push(SourceFile {
            name,
            renames: std::collections::BTreeMap::new(),
            globs: std::collections::BTreeSet::new(),
        });
        let items = if self.is_test_only(&file.attrs) {
            Vec::new()
        } else {
            file.items
        };
        Ok((self.tree.files.len() - 1, items))
    }
}

impl ModuleVisitor for TreeReader<'_> {
    type Ctx = ModuleContext;
    type Stop = SourceTreeError;

    fn module(
        &mut self,
        module: &syn::ItemMod,
        inline: bool,
        parent: &mut ModuleContext,
    ) -> ControlFlow<SourceTreeError, Entry<ModuleContext>> {
        if self.is_test_only(&module.attrs) {
            return ControlFlow::Continue(Entry::Skip);
        }
        let name = module.ident.to_string();
        let name = name.trim_start_matches("r#");
        if inline {
            return ControlFlow::Continue(Entry::Inline(ModuleContext {
                source: parent.source,
                location: parent.location.inline(module),
            }));
        }
        let location = match parent.location.file(module) {
            Ok(location) => location,
            Err(expected) => {
                return ControlFlow::Break(SourceTreeError::Unresolved {
                    module: name.to_owned(),
                    declared_in: self.tree.files[parent.source].name.clone(),
                    expected,
                });
            }
        };
        match self.read(&location.source) {
            Ok((source, items)) => {
                ControlFlow::Continue(Entry::File(ModuleContext { source, location }, items))
            }
            Err(error) => ControlFlow::Break(error),
        }
    }

    fn item(&mut self, item: syn::Item, ctx: &mut ModuleContext) -> ControlFlow<SourceTreeError> {
        let file = &mut self.tree.files[ctx.source];
        Renames(&mut file.renames, &mut file.globs).visit_item(&item);
        self.tree.items.push((ctx.source, item));
        ControlFlow::Continue(())
    }

    fn exit_module(
        &mut self,
        _: ModuleContext,
        _: Option<&mut ModuleContext>,
    ) -> ControlFlow<SourceTreeError> {
        ControlFlow::Continue(())
    }
}

/// Read the modules of one package into `tree`: the root file `target` and
/// every `mod x;` file and `#[path]` file below it, outside test-only code.
///
/// # Errors
///
/// An unreadable or unparsable file and a `mod x;` with no file.
#[implements("FR-356-AC-10")]
pub fn read_source_tree(
    root: &Path,
    target: &Path,
    tree: &mut SourceTree,
) -> Result<(), SourceTreeError> {
    read_source_tree_with_test_support(root, target, tree, false)
}

/// Read the shipped modules of one package, excluding only `cfg(test)` code.
/// The `test-support` feature remains part of the shipped source tree.
///
/// # Errors
///
/// An unreadable or unparsable source and a module declaration with no file.
#[implements("FR-356-AC-10")]
pub fn read_source_tree_including_test_support(
    root: &Path,
    target: &Path,
    tree: &mut SourceTree,
) -> Result<(), SourceTreeError> {
    read_source_tree_with_test_support(root, target, tree, true)
}

fn read_source_tree_with_test_support(
    root: &Path,
    target: &Path,
    tree: &mut SourceTree,
    include_test_support: bool,
) -> Result<(), SourceTreeError> {
    let mut reader = TreeReader {
        root,
        tree,
        include_test_support,
    };
    let (source, items) = reader.read(target)?;
    let module = ModuleContext {
        source,
        location: ModuleLocation::root(target),
    };
    match walk_modules(module, items, &mut reader) {
        ControlFlow::Continue(()) => Ok(()),
        ControlFlow::Break(error) => Err(error),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;
    use std::str::FromStr;

    const DEEP: usize = 100_000;

    /// Run `test` on a thread with a `stack`-byte stack.
    fn on_stack<T: Send + 'static>(stack: usize, test: impl FnOnce() -> T + Send + 'static) -> T {
        std::thread::Builder::new()
            .stack_size(stack)
            .spawn(test)
            .expect("spawn the small-stack thread")
            .join()
            .expect("the small-stack thread finishes")
    }

    fn ident(name: &str) -> syn::Ident {
        syn::Ident::new(name, proc_macro2::Span::call_site())
    }

    /// `a::a::…::{b, c as d, *}` with a `DEEP`-segment prefix, built
    /// directly (from the inside out) rather than parsed.
    fn deep_use_tree() -> syn::UseTree {
        let mut tree: syn::UseTree = syn::parse_quote!({ b, c as d, * });
        for _ in 0..DEEP {
            tree = syn::UseTree::Path(syn::UsePath {
                ident: ident("a"),
                colon2_token: syn::Token![::](proc_macro2::Span::call_site()),
                tree: Box::new(tree),
            });
        }
        tree
    }

    #[test]
    #[trace("TC-3246", "FR-356-AC-10")]
    fn cfg_implies_walks_a_100000_deep_predicate_on_a_small_stack() {
        let found = on_stack(512 * 1024, || {
            let source = format!("{}test{}", "all(".repeat(DEEP), ")".repeat(DEEP));
            let stream = TokenStream::from_str(&source).expect("lex the nested predicate");
            let predicate = meta_members(&stream).expect("one member").remove(0);
            (
                cfg_implies(&predicate, is_test_atom),
                cfg_implies(&predicate, |_| false),
            )
        });
        assert_eq!(found, (true, false));
    }

    #[test]
    #[trace("TC-3246", "FR-356-AC-10")]
    fn use_leaves_walks_a_100000_segment_prefix_on_a_small_stack() {
        let found = on_stack(512 * 1024, || {
            // Leaked: syn's own `Drop` is recursive.
            let tree: &'static syn::UseTree = Box::leak(Box::new(deep_use_tree()));
            use_leaves(tree)
                .into_iter()
                .map(|leaf| {
                    assert_eq!(leaf.prefix.len(), DEEP);
                    assert!(leaf.prefix.iter().all(|segment| *segment == "a"));
                    match leaf.kind {
                        UseLeafKind::Name(name) => format!("name {}", name.ident),
                        UseLeafKind::Rename(rename) => {
                            format!("rename {} {}", rename.ident, rename.rename)
                        }
                        UseLeafKind::Glob(_) => "glob".to_owned(),
                    }
                })
                .collect::<Vec<_>>()
        });
        assert_eq!(found, ["name b", "rename c d", "glob"]);
    }

    /// Counts brackets and records string literals inside `include!(…)`.
    #[derive(Default)]
    struct Brackets {
        opens: usize,
        closes: usize,
        idents: Vec<String>,
    }

    impl TokenLevels for Brackets {
        type Mode = ();
        type Stop = std::convert::Infallible;

        fn visit(
            &mut self,
            trees: &[TokenTree],
            from: usize,
            (): &(),
        ) -> ControlFlow<Self::Stop, Next<()>> {
            for (index, tree) in trees.iter().enumerate().skip(from) {
                match tree {
                    TokenTree::Group(_) => {
                        self.opens += 1;
                        return ControlFlow::Continue(Next::Descend {
                            index,
                            mode: (),
                            resume: index + 1,
                        });
                    }
                    TokenTree::Ident(ident) => self.idents.push(ident.to_string()),
                    _ => {}
                }
            }
            ControlFlow::Continue(Next::Done)
        }

        fn after(&mut self, _: &[TokenTree], _: usize, (): &()) -> ControlFlow<Self::Stop> {
            self.closes += 1;
            ControlFlow::Continue(())
        }
    }

    #[test]
    #[trace("TC-3246", "FR-356-AC-10")]
    fn token_levels_walks_100000_nested_groups_on_a_small_stack() {
        let found = on_stack(512 * 1024, || {
            let source = format!("{}include!(\"x.rs\"){}", "(".repeat(DEEP), ")".repeat(DEEP));
            let stream = TokenStream::from_str(&source).expect("lex the nested groups");
            let mut brackets = Brackets::default();
            let ControlFlow::Continue(()) = token_levels(stream, (), &mut brackets);
            (brackets.opens, brackets.closes, brackets.idents)
        });
        // The nested parentheses plus `include!`'s own `( … )`.
        assert_eq!(found, (DEEP + 1, DEEP + 1, vec!["include".to_owned()]));
    }

    #[test]
    #[trace("TC-3247", "FR-356-AC-10")]
    fn module_locations_preserve_flat_nested_and_inline_directories() {
        let temp = tempfile::tempdir().expect("a temporary directory");
        let root = temp.path();
        fs::create_dir_all(root.join("outer/inline/nested")).expect("module directories");
        fs::write(root.join("outer.rs"), "").expect("flat module");
        fs::write(root.join("outer/inline/nested/mod.rs"), "").expect("nested module");
        let target = root.join("lib.rs");
        let location = ModuleLocation::root(&target);
        let flat: syn::ItemMod = syn::parse_quote!(
            mod outer;
        );
        let outer = location.file(&flat).expect("flat module resolves");
        assert_eq!(outer.source, root.join("outer.rs"));
        assert_eq!(outer.children, root.join("outer"));
        assert_eq!(outer.paths, root);
        let inline_module: syn::ItemMod = syn::parse_quote!(
            mod inline {}
        );
        let inline = outer.inline(&inline_module);
        assert_eq!(inline.source, outer.source);
        assert_eq!(inline.children, root.join("outer/inline"));
        assert_eq!(inline.paths, inline.children);
        let nested: syn::ItemMod = syn::parse_quote!(
            mod nested;
        );
        let nested = inline.file(&nested).expect("nested module resolves");
        assert_eq!(nested.source, root.join("outer/inline/nested/mod.rs"));
        assert_eq!(nested.children, root.join("outer/inline/nested"));
        assert_eq!(nested.paths, nested.children);
    }

    #[test]
    #[trace("TC-3247", "FR-356-AC-10")]
    fn module_locations_preserve_explicit_path_directory_ownership() {
        let temp = tempfile::tempdir().expect("a temporary directory");
        let root = temp.path();
        fs::create_dir_all(root.join("layout")).expect("module directory");
        fs::write(root.join("layout/renamed.rs"), "").expect("explicit module");
        fs::write(root.join("layout/child.rs"), "").expect("child module");
        let location = ModuleLocation::root(&root.join("lib.rs"));
        let module: syn::ItemMod = syn::parse_quote!(
            #[path = "layout/renamed.rs"]
            mod outer;
        );
        let outer = location.file(&module).expect("explicit module resolves");
        assert_eq!(outer.source, root.join("layout/renamed.rs"));
        assert_eq!(outer.children, root.join("layout"));
        assert_eq!(outer.paths, outer.children);
        let child: syn::ItemMod = syn::parse_quote!(
            mod child;
        );
        assert_eq!(
            outer.file(&child).expect("child resolves").source,
            root.join("layout/child.rs")
        );
    }

    #[test]
    #[trace("TC-3247", "FR-356-AC-10")]
    fn inline_path_attribute_sets_the_child_lookup_directory() {
        let temp = tempfile::tempdir().expect("a temporary directory");
        let root = temp.path();
        fs::create_dir_all(root.join("vault_world/tp4")).expect("inline path directory");
        fs::write(root.join("vault_world/tp4/false_claim.rs"), "").expect("path-selected child");
        let target = root.join("vault_world.rs");
        fs::write(
            &target,
            "#[path = \"vault_world/tp4\"] mod tp4 { mod false_claim; }",
        )
        .expect("physical host source");
        let location = ModuleLocation::root(&target);
        let module: syn::ItemMod = syn::parse_quote!(
            #[path = "vault_world/tp4"]
            mod tp4 {
                mod false_claim;
            }
        );
        let tp4 = location.inline(&module);
        let false_claim: syn::ItemMod = syn::parse_quote!(
            mod false_claim;
        );
        assert_eq!(
            tp4.file(&false_claim)
                .expect("inline path's out-of-line child resolves")
                .source,
            root.join("vault_world/tp4/false_claim.rs")
        );
        let mut tree = SourceTree::default();
        read_source_tree(root, &target, &mut tree)
            .expect("reader follows the inline path attribute");
        assert_eq!(
            tree.files
                .iter()
                .map(|file| file.name.as_str())
                .collect::<Vec<_>>(),
            ["vault_world.rs", "vault_world/tp4/false_claim.rs"]
        );
    }

    #[test]
    #[trace("TC-3247", "FR-356-AC-10")]
    fn shared_include_uses_one_physical_context_from_two_hosts() {
        let temp = tempfile::tempdir().expect("a temporary directory");
        let root = temp.path();
        fs::create_dir_all(root.join("left")).expect("left host directory");
        fs::create_dir_all(root.join("right")).expect("right host directory");
        fs::create_dir_all(root.join("shared/ordinary")).expect("ordinary module directory");
        fs::write(root.join("left/host.rs"), "").expect("left host");
        fs::write(root.join("right/host.rs"), "").expect("right host");
        fs::write(root.join("shared/body.rs"), "").expect("shared included source");
        fs::write(root.join("shared/ordinary.rs"), "").expect("ordinary child");
        fs::write(root.join("shared/ordinary/leaf.rs"), "").expect("nested child");
        fs::write(root.join("shared/selected.rs"), "").expect("path-selected child");
        fs::write(root.join("shared/nested.rs"), "").expect("nested include");

        let left_host = "inline_host";
        let right_host = "path_host";
        let left = ModuleLocation::root(&root.join("left/host.rs"));
        let right = ModuleLocation::root(&root.join("right/host.rs"));
        let included_from_left = left.included(Path::new("../shared/body.rs"));
        let included_from_right = right.included(Path::new("../shared/body.rs"));
        let physical = |path: &Path| fs::canonicalize(path).expect("source file exists");
        assert_eq!(
            physical(&included_from_left.source),
            physical(&root.join("shared/body.rs"))
        );
        assert_eq!(
            physical(&included_from_left.source),
            physical(&included_from_right.source)
        );
        assert_ne!(left_host, right_host, "logical hosts remain distinct");

        let ordinary: syn::ItemMod = syn::parse_quote!(
            mod ordinary;
        );
        let ordinary = included_from_left
            .file(&ordinary)
            .expect("ordinary child resolves from included file");
        assert_eq!(
            physical(&ordinary.source),
            physical(&root.join("shared/ordinary.rs"))
        );
        let leaf: syn::ItemMod = syn::parse_quote!(
            mod leaf;
        );
        let nested_ordinary = ordinary
            .file(&leaf)
            .expect("nested ordinary child resolves");
        assert_eq!(
            physical(&nested_ordinary.source),
            physical(&root.join("shared/ordinary/leaf.rs"))
        );
        let selected: syn::ItemMod = syn::parse_quote!(
            #[path = "selected.rs"]
            mod selected;
        );
        let path_child = included_from_right
            .file(&selected)
            .expect("path child resolves");
        assert_eq!(
            physical(&path_child.source),
            physical(&root.join("shared/selected.rs"))
        );
        let nested_include = included_from_right.included(Path::new("nested.rs"));
        assert_eq!(
            physical(&nested_include.source),
            physical(&root.join("shared/nested.rs"))
        );
    }

    #[test]
    #[trace("TC-3247", "FR-356-AC-10")]
    fn source_tree_missing_module_retains_declaration_and_expected_path() {
        let temp = tempfile::tempdir().expect("a temporary directory");
        let root = temp.path();
        let target = root.join("lib.rs");
        fs::write(&target, "mod outer { #[path = \"missing.rs\"] mod child; }")
            .expect("root source");
        let mut tree = SourceTree::default();
        let error =
            read_source_tree(root, &target, &mut tree).expect_err("missing module fails closed");
        let SourceTreeError::Unresolved {
            module,
            declared_in,
            expected,
        } = error
        else {
            panic!("missing source must retain the unresolved-module diagnostic");
        };
        assert_eq!(module, "child");
        assert_eq!(declared_in, "lib.rs");
        assert_eq!(expected, root.join("outer/missing.rs"));
    }

    /// The host's `PATH_MAX`, terminating NUL included: 1,024 bytes on
    /// macOS, iOS and the BSDs, 4,096 bytes elsewhere.
    const PATH_MAX: usize = if cfg!(any(
        target_os = "macos",
        target_os = "ios",
        target_os = "freebsd",
        target_os = "netbsd",
        target_os = "openbsd",
        target_os = "dragonfly"
    )) {
        1_024
    } else {
        4_096
    };

    /// Bytes kept free below `PATH_MAX`, for a symbolic link the host
    /// resolves inside the base (macOS `/var` to `/private/var`).
    const PATH_MARGIN: usize = 64;

    /// The fewest levels a directory-chain test accepts. Fewer would not
    /// tell an iterative walk from a recursive one, so the test fails
    /// instead of shrinking the chain.
    const MIN_DIRECTORY_LEVELS: usize = 300;

    /// Stack bytes allowed per directory level. A recursive walk's frame
    /// holds at least a `PathBuf`, a `ReadDir` handle and its return state,
    /// over 100 bytes, so it overflows a stack of 42 bytes per level.
    const STACK_BYTES_PER_LEVEL: usize = 42;

    /// The deepest `a/…/a/leaf.rs` chain whose path, below a base of
    /// `base_len` bytes, stays `PATH_MARGIN` bytes under `path_max`: two
    /// bytes per `/a` level.
    fn directory_levels(path_max: usize, base_len: usize) -> usize {
        path_max.saturating_sub(1 + base_len + PATH_MARGIN + "/leaf.rs".len()) / 2
    }

    /// The thread stack for a `levels`-deep chain: `STACK_BYTES_PER_LEVEL`
    /// per level, rounded up to 16 KiB, at most 64 KiB.
    fn directory_stack(levels: usize) -> usize {
        const STEP: usize = 16 * 1024;
        (levels * STACK_BYTES_PER_LEVEL)
            .div_ceil(STEP)
            .saturating_mul(STEP)
            .min(64 * 1024)
    }

    /// The level count for a chain below `base`, failing the test when the
    /// host leaves fewer than `MIN_DIRECTORY_LEVELS`.
    fn directory_levels_below(base: &Path) -> usize {
        let levels = directory_levels(PATH_MAX, base.as_os_str().len());
        assert!(
            levels >= MIN_DIRECTORY_LEVELS,
            "the temporary directory {} ({} bytes) leaves {levels} directory levels under the \
             {PATH_MAX}-byte PATH_MAX, fewer than the {MIN_DIRECTORY_LEVELS} this test needs; \
             set TMPDIR to a shorter directory",
            base.display(),
            base.as_os_str().len(),
        );
        levels
    }

    #[test]
    #[trace("TC-3246", "FR-356-AC-10")]
    fn directory_levels_fit_the_host_path_max_and_temp_directory() {
        // macOS: a 90-byte `/var/folders/…` temporary directory.
        assert_eq!(directory_levels(1_024, 90), 430);
        assert_eq!(directory_stack(430), 32 * 1024);
        // macOS with a 949-byte temporary directory: too few levels.
        assert!(directory_levels(1_024, 949) < MIN_DIRECTORY_LEVELS);
        // Linux: a 100-byte temporary directory.
        assert_eq!(directory_levels(4_096, 100), 1_961);
        assert_eq!(directory_stack(1_961), 64 * 1024);
        // A base longer than `PATH_MAX` leaves no levels rather than wrapping.
        assert_eq!(directory_levels(1_024, 4_096), 0);
        assert_eq!(directory_stack(MIN_DIRECTORY_LEVELS), 16 * 1024);
    }

    #[test]
    #[trace("TC-3246", "FR-356-AC-10")]
    fn rs_files_walks_a_directory_chain_on_a_small_stack() {
        let temp = tempfile::tempdir().expect("a temporary directory");
        let root = temp.path().to_path_buf();
        let levels = directory_levels_below(&root);
        let mut leaf = root.clone();
        for _ in 0..levels {
            leaf.push("a");
        }
        fs::create_dir_all(&leaf).expect("create the directory chain");
        fs::write(leaf.join("leaf.rs"), "").expect("write the leaf file");
        let walked = root.clone();
        let found = on_stack(directory_stack(levels), move || {
            rs_files(&walked, |path, kind| kind == Kind::Dir || is_rs(path))
                .expect("walk the chain")
        });
        assert_eq!(found, [leaf.join("leaf.rs")]);
    }

    #[test]
    #[trace("TC-3247", "FR-356-AC-10")]
    fn rs_files_lists_in_path_order_and_names_an_unreadable_root() {
        let temp = tempfile::tempdir().expect("a temporary directory");
        let root = temp.path();
        for directory in ["a", "a-b"] {
            fs::create_dir(root.join(directory)).expect("create a directory");
            fs::write(root.join(directory).join("x.rs"), "").expect("write a file");
        }
        fs::write(root.join("a.rs"), "").expect("write a file");
        fs::write(root.join("notes.md"), "").expect("write a file");
        let found =
            rs_files(root, |path, kind| kind == Kind::Dir || is_rs(path)).expect("walk the tree");
        assert_eq!(
            found,
            [
                root.join("a/x.rs"),
                root.join("a-b/x.rs"),
                root.join("a.rs")
            ]
        );
        let missing = root.join("missing");
        let error = rs_files(&missing, |_, _| true).expect_err("a missing root");
        assert_eq!(error.path, missing);
        assert_eq!(error.source.kind(), io::ErrorKind::NotFound);
    }

    /// `mod a { mod a { … fn t() {} … } }`, `DEEP` modules deep, built
    /// directly from the inside out.
    fn deep_inline_modules() -> Vec<syn::Item> {
        let mut items: Vec<syn::Item> = vec![syn::parse_quote!(
            fn t() {}
        )];
        for _ in 0..DEEP {
            let mut module: syn::ItemMod = syn::parse_quote!(
                mod a {}
            );
            module.content = Some((syn::token::Brace::default(), items));
            items = vec![syn::Item::Mod(module)];
        }
        items
    }

    #[derive(Default)]
    struct Depths {
        depth: usize,
        items: Vec<(usize, String)>,
    }

    impl<'a> ModuleItems<'a> for Depths {
        fn item(&mut self, item: &'a syn::Item) {
            if let syn::Item::Fn(function) = item {
                self.items
                    .push((self.depth, function.sig.ident.to_string()));
            }
        }

        fn module(&mut self, _: &'a syn::ItemMod) -> bool {
            self.depth += 1;
            true
        }

        fn exit_module(&mut self, _: &'a syn::ItemMod) {
            self.depth -= 1;
        }
    }

    #[test]
    #[trace("TC-3246", "FR-356-AC-10")]
    fn module_items_walks_100000_nested_inline_modules_on_a_small_stack() {
        let found = on_stack(512 * 1024, || {
            // Leaked: syn's own `Drop` is recursive.
            let items: &'static [syn::Item] = Box::leak(deep_inline_modules().into_boxed_slice());
            let mut depths = Depths::default();
            module_items(items, &mut depths);
            (depths.items, depths.depth)
        });
        assert_eq!(found, (vec![(DEEP, "t".to_owned())], 0));
    }

    /// Opens a module per inline module and records, per closed module, its
    /// depth and how many functions it and its descendants hold.
    struct Count {
        closed: Vec<(usize, usize)>,
    }

    impl ModuleVisitor for Count {
        /// The module's depth and its functions so far.
        type Ctx = (usize, usize);
        type Stop = std::convert::Infallible;

        fn module(
            &mut self,
            _: &syn::ItemMod,
            inline: bool,
            parent: &mut (usize, usize),
        ) -> ControlFlow<Self::Stop, Entry<(usize, usize)>> {
            ControlFlow::Continue(if inline {
                Entry::Inline((parent.0 + 1, 0))
            } else {
                Entry::Skip
            })
        }

        fn item(&mut self, item: syn::Item, ctx: &mut (usize, usize)) -> ControlFlow<Self::Stop> {
            if matches!(item, syn::Item::Fn(_)) {
                ctx.1 += 1;
            }
            ControlFlow::Continue(())
        }

        fn exit_module(
            &mut self,
            ctx: (usize, usize),
            parent: Option<&mut (usize, usize)>,
        ) -> ControlFlow<Self::Stop> {
            if ctx.0 == DEEP || ctx.0 == 0 {
                self.closed.push(ctx);
            }
            if let Some(parent) = parent {
                parent.1 += ctx.1;
            }
            ControlFlow::Continue(())
        }
    }

    #[test]
    #[trace("TC-3246", "FR-356-AC-10")]
    fn walk_modules_walks_100000_nested_inline_modules_on_a_small_stack() {
        let found = on_stack(512 * 1024, || {
            let mut count = Count { closed: Vec::new() };
            let ControlFlow::Continue(()) = walk_modules((0, 0), deep_inline_modules(), &mut count);
            count.closed
        });
        // The innermost module closes first, the root last, with the one
        // function counted up through every level.
        assert_eq!(found, [(DEEP, 1), (0, 1)]);
    }

    /// A tree with `real/x.rs`, a link `linked` to `real` and a link
    /// `link.rs` to `real/x.rs`.
    #[cfg(unix)]
    fn linked_tree() -> tempfile::TempDir {
        let temp = tempfile::tempdir().expect("a temporary directory");
        let root = temp.path();
        fs::create_dir(root.join("real")).expect("create a directory");
        fs::write(root.join("real/x.rs"), "").expect("write a file");
        std::os::unix::fs::symlink(root.join("real"), root.join("linked"))
            .expect("link the directory");
        std::os::unix::fs::symlink(root.join("real/x.rs"), root.join("link.rs"))
            .expect("link the file");
        temp
    }

    #[cfg(unix)]
    #[test]
    #[trace("TC-3247", "FR-356-AC-10")]
    fn rs_files_lists_a_link_without_following_a_linked_directory() {
        let temp = linked_tree();
        let root = temp.path();
        let mut kinds = Vec::new();
        let found = rs_files(root, |path, kind| {
            kinds.push((
                path.strip_prefix(root).expect("below root").to_path_buf(),
                kind,
            ));
            kind == Kind::Dir || is_rs(path)
        })
        .expect("walk the tree");
        assert_eq!(found, [root.join("link.rs"), root.join("real/x.rs")]);
        assert_eq!(
            kinds,
            [
                (PathBuf::from("link.rs"), Kind::Symlink),
                (PathBuf::from("linked"), Kind::Symlink),
                (PathBuf::from("real"), Kind::Dir),
                (PathBuf::from("real/x.rs"), Kind::File),
            ]
        );
    }

    /// Every member `meta_members` reads, printed, or `None` where it fails;
    /// the same for syn's `parse_terminated`.
    fn both(source: &str) -> (Option<Vec<String>>, Option<Vec<String>>) {
        use quote::ToTokens as _;
        use syn::parse::Parser as _;
        let tokens = TokenStream::from_str(source).expect("the list lexes");
        let print = |members: Vec<syn::Meta>| {
            members
                .iter()
                .map(|member| member.to_token_stream().to_string())
                .collect::<Vec<_>>()
        };
        let split = meta_members(&tokens).map(print);
        let syn = syn::punctuated::Punctuated::<syn::Meta, syn::Token![,]>::parse_terminated
            .parse2(tokens)
            .ok()
            .map(|members| print(members.into_iter().collect()));
        (split, syn)
    }

    #[test]
    #[trace("TC-3247", "FR-356-AC-10")]
    fn meta_members_reads_what_parse_terminated_reads() {
        for source in [
            "a = f::<A, B>",
            "a = f::<A, B>, serde(with = \"m\")",
            "a, cfg_attr(b, c(d, e)), f = 1",
            "a, b,",
            "",
            "a, , b",
            "a = 1 2",
            "a = x < y, b",
        ] {
            let (split, syn) = both(source);
            assert_eq!(split, syn, "{source}");
        }
        assert_eq!(
            both("a = f::<A, B>").0.map(|members| members.len()),
            Some(1)
        );
        assert_eq!(both("a, , b").0, None);
    }
}
