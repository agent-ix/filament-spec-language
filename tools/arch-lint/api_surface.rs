// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-060 (ADR-011 §3 FB-05; #215 T-12): the reusable API-surface check.
//!
//! Each rule names a symbol (a constructor module or a facade module) and
//! the module prefixes allowed to call it.
//!
//! **Scanning method (FR-060 Behavior, "Scanning method and its stated
//! limitations").** A `forbidden_patterns` entry is a violation from any
//! module, including an allowed caller: a spelling that no longer names the
//! rule's symbol at all (T12-A's `filament_spec_language::replay::`, dead since
//! the facade became its own crate).
//!
//! A `forbidden_modules` entry (T12-A's `fsl_replay::spine`) is a
//! violation from any module too, and is found by parsing each file with
//! `syn`, not by substring: every `use` tree leaf and every path whose first
//! segment names the crate, or an alias of it (`use fsl_replay as q;`,
//! `extern crate fsl_replay as q;`), and whose second names the module, is
//! a violation -- so `use fsl_replay::spine;`, `use fsl_replay::{replay,
//! spine::compile}` and `use fsl_replay::spine as s` each are, not only a
//! call spelled `fsl_replay::spine::compile(..)`. A glob import of the
//! crate (`use fsl_replay::*;`) is a violation as well, since it brings the
//! module into scope. Macro arguments are not parsed by `syn`; a token-run
//! match of `crate::module` covers a path written inside one.
//!
//! A `Rule::shipped_only` rule (T12-G) matches each pattern against the
//! file's `proc_macro2` tokens and parsed paths, not its text:
//! `filament_checked::construct` is the token run `filament_checked` `:` `:`
//! `construct`. A comment is not a token and a string is one literal token,
//! so neither can match, while a call split across lines, a constructor
//! passed as a function value, and a call inside a macro's arguments all do.
//! It also parses each file with `syn` to exclude `#[cfg(test)]` items and to
//! name each site's enclosing function in the report.
//!
//! T12-A scans CG's text for its substrings, so a match inside a comment or
//! string literal is reported (a possible false positive).
//!
//! No rule resolves a `use ... as` rename of the constructor's type.
//! `main.rs`'s printed report states these limitations.
//!
//! Each rule scans one *role*'s source tree (see [`Role`]): T12-G is a
//! FSL-side rule (which FSL module calls a checked-term constructor),
//! scanned against the FSL tree passed with `--fsl`; T12-A is a CG-side rule
//! (does CG call only FSL's `fsl-replay` facade crate), scanned against the
//! CG tree passed with `--cg` -- never against FSL's own tree, which
//! contains no CG call sites for the rule to find (#249 review,
//! HIGH-2/MEDIUM-4). A rule whose role's tree was not supplied reports
//! [`RuleStatus::NeedsRoot`]; the other rules are still evaluated --
//! `main.rs`'s loop calls `evaluate` once per rule regardless, so one rule's
//! missing input never hides another rule's report.

use std::{
    collections::BTreeSet,
    fs,
    path::{Path, PathBuf},
};

use arch_lint::walk::{self, Kind, Next, TokenLevels, UseLeafKind};
use ix_trace_rs::implements;
use proc_macro2::TokenTree;
use syn::{spanned::Spanned, visit::Visit};

use crate::error::{Code, Error, Result};

/// One call site of a rule's symbol, named by the module and (for a
/// [`Rule::shipped_only`] rule) the enclosing function that contains it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct CallSite {
    pub(crate) file: PathBuf,
    pub(crate) line: usize,
    pub(crate) module: String,
    /// The enclosing function's name (`Type::method` inside an `impl`, or a
    /// bare function name), named in the report. Empty for a rule that does
    /// not resolve it (`shipped_only: false`) or when no enclosing function
    /// is found.
    pub(crate) function: String,
}

/// Whether a rule could be evaluated. A rule the tool cannot evaluate is
/// reported as `Pending` or `NeedsRoot`, never as a silent pass.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum RuleStatus {
    Live,
    /// The rule's `requires_path` marker is absent from the FSL tree.
    Pending(&'static str),
    /// The rule's target exists, but no tree was supplied for its role, so
    /// nothing was scanned. Not a pass.
    NeedsRoot(Role),
}

/// Which repository's tree a rule scans for call sites. `requires_path` is
/// always checked against the FSL tree (every T-12 target lands in FSL
/// first), but the scan itself runs over whichever role names.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Role {
    /// Scan FSL's own tree: which FSL module calls an FSL-defined constructor.
    Fsl,
    /// Scan the CG tree: does CG call FSL only through the stated facade.
    Cg,
}

impl Role {
    /// The CLI flag that supplies this role's scan root (`main.rs`).
    pub(crate) fn flag_name(self) -> &'static str {
        match self {
            Role::Fsl => "--fsl",
            Role::Cg => "--cg",
        }
    }
}

/// One allowed caller of a rule's symbol: the crate, named by its source
/// root relative to the scanned checkout (`"src"` for the root crate,
/// `"fsl-semantics/src"`), and a module path prefix inside it, matched as
/// `module == prefix` or `module.starts_with("{prefix}::")`. Module paths are
/// relative to their own crate, and two crates can have modules of the same
/// name (the root crate and `fsl-semantics` both have `value` and
/// `complete`), so a module prefix alone would also allow a same-named
/// module in any other crate.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct AllowedCaller {
    pub(crate) crate_src: &'static str,
    pub(crate) module_prefix: &'static str,
}

/// The callers allowed to reference one constructor function of a rule's
/// constructor module (see [`Rule::constructors`]).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct ConstructorCallers {
    pub(crate) function: &'static str,
    pub(crate) callers: &'static [AllowedCaller],
}

/// A module of a crate that no reference may reach: `krate::module`, both
/// single identifiers.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct ForbiddenModule {
    pub(crate) krate: &'static str,
    pub(crate) module: &'static str,
}

/// One ADR-011 T-12 API-surface rule (data, per the module doc above).
pub(crate) struct Rule {
    pub(crate) id: &'static str,
    pub(crate) description: &'static str,
    pub(crate) role: Role,
    /// Patterns that identify a use of the rule's symbol: a path such as
    /// `"filament_checked::construct"` (called or passed as a value), or a
    /// trailing `(` to require a call, as in `"helper("`.
    pub(crate) call_patterns: &'static [&'static str],
    /// Call-site substrings that are a violation from any module, including
    /// an allowed caller: a path that no longer names the rule's symbol.
    pub(crate) forbidden_patterns: &'static [&'static str],
    /// Modules of the rule's facade crate that are not part of the facade:
    /// any reference to one, from any module, is a violation (see the
    /// module doc's scanning method). `&[]` for every rule but T12-A.
    pub(crate) forbidden_modules: &'static [ForbiddenModule],
    /// The callers allowed to contain a call site: each names its crate and
    /// a module path prefix within it (see [`AllowedCaller`]).
    pub(crate) allowed_callers: &'static [AllowedCaller],
    /// Per-constructor allow-lists for a rule whose `call_patterns[0]` is the
    /// path of a module of constructors (T12-G): a reference to
    /// `<module>::<function>` is allowed from `allowed_callers` or from the
    /// callers listed for that function; a reference to the module itself
    /// (a `use` of it or a glob) names no single function, so only
    /// `allowed_callers` may make it. References are found by parsing, so a
    /// crate alias, a nested use tree and a glob import all count. `&[]` for
    /// every other rule.
    pub(crate) constructors: &'static [ConstructorCallers],
    /// A file path, relative to the FSL tree, whose presence the rule needs
    /// before it is live. `None` means the rule is always live once a root is
    /// given.
    pub(crate) requires_path: Option<&'static str>,
    pub(crate) pending_reason: &'static str,
    /// A fixed note on scope this rule does not evaluate, printed alongside
    /// every status regardless of whether the scan it does run passes,
    /// fails, or is pending -- not folded into `pending_reason`, because it
    /// applies unconditionally, not only while the rule is pending (#249
    /// review round 2 H-1). `None` for a rule with no such gap.
    pub(crate) scope_note: Option<&'static str>,
    /// Whether this rule scans shipped code by token: `#[cfg(test)]` items,
    /// comments and string literals are excluded, and each site's enclosing
    /// function is resolved for the report. `false` for T12-A, a textual
    /// scan of CG's tree.
    pub(crate) shipped_only: bool,
    /// The crates (by `src` root, as in [`AllowedCaller::crate_src`]) the rule
    /// scans; `&[]` scans every crate of its role.
    pub(crate) scan_crates: &'static [&'static str],
    /// For a rule whose `call_patterns[0]` is `krate::module` (T12-H): the
    /// only items of that module a scanned crate may name. A reference to any
    /// other item, to the module itself or through a glob is a violation.
    /// `&[]` for every other rule.
    pub(crate) permitted_items: &'static [&'static str],
}

/// The T-12 rules (ADR-011 §3 FB-05, T-12; FR-400 "Checking authority").
pub(crate) const RULES: &[Rule] = &[
    Rule {
        id: "T12-A",
        description:
            "CG calls the FSL layer-6 `fsl-replay` facade only (ADR-011 §3 FB-05, §2.1 E9)",
        role: Role::Cg,
        // The facade is the `fsl-replay` workspace crate (ADR-011 §6.1 layer 6).
        call_patterns: &["fsl_replay::"],
        // The root crate has no `replay` module any more (it moved into
        // its own crate), so a call spelled this way cannot reach the
        // facade; it is a finding, never a pass, from any module including
        // an allowed one.
        forbidden_patterns: &["filament_spec_language::replay::"],
        // `fsl_replay::spine` is the spine compile `command` shares with the
        // executor. It is `pub` only because `command` is another
        // crate; it is not part of the facade CG may call, so any reference
        // to it is a finding from any module.
        forbidden_modules: &[ForbiddenModule {
            krate: "fsl_replay",
            module: "spine",
        }],
        // The facade's own internal adapter module has no ticket-assigned
        // name yet (ADR-011 places it in CG, "with RT ops and IR outcome",
        // #217/#219 build it). Left as a placeholder for #213/#217 to set.
        allowed_callers: &[AllowedCaller {
            crate_src: "src",
            module_prefix: "replay",
        }],
        requires_path: Some("fsl-replay/src/lib.rs"),
        pending_reason: "the layer-6 facade crate `fsl-replay/src/lib.rs` is absent from the \
                         --fsl tree",
        scope_note: None,
        constructors: &[],
        shipped_only: false,
        scan_crates: &[],
        permitted_items: &[],
    },
    Rule {
        id: "T12-G",
        description: "only `check` of `fsl-semantics-check` and `value::definition` of \
                      `fsl-semantics` call a `filament_checked::construct` constructor (ADR-011 \
                      FB-14, FR-400 \"Checking authority\" rule 3)",
        role: Role::Fsl,
        // Every function of the `construct` module builds a checked term. The
        // module is compiled only under `filament-checked`'s `construct`
        // feature, which only `fsl-semantics-check` enables in its manifest, but
        // Cargo feature unification turns it on for the whole workspace, so
        // this rule is what keeps another crate from building one. A path
        // through the module, spelled through the crate or an alias of it,
        // matches as a `use` leaf (plain, nested or glob), a call or a
        // function value. `check` and every module under it may build any
        // checked term; `value::definition` admits
        // `AdmittedIntegerDivision`, only its own constructor.
        call_patterns: &["filament_checked::construct"],
        forbidden_patterns: &[],
        forbidden_modules: &[],
        allowed_callers: &[AllowedCaller {
            crate_src: "fsl-semantics-check/src",
            module_prefix: "check",
        }],
        requires_path: None,
        pending_reason: "",
        scope_note: Some(
            "scoped to FSL's own tree; a reference through a re-export of `filament_checked` in \
             another crate is not followed; the manifest check (TC-390) is what confines the \
             `construct` feature to `fsl-semantics-check`",
        ),
        constructors: &[ConstructorCallers {
            function: "admitted_integer_division",
            callers: &[AllowedCaller {
                crate_src: "fsl-semantics/src",
                module_prefix: "value::definition",
            }],
        }],
        shipped_only: true,
        scan_crates: &[],
        permitted_items: &[],
    },
    Rule {
        id: "T12-H",
        description: "production `fsl-eval` names only the `ValueFunctionFamily` and \
                      `ProtocolClauseFamily` markers at the `fsl_semantics::check` path \
                      (ADR-011 FB-14, FR-060); `arch-lint evaluator-imports` follows re-exports",
        role: Role::Fsl,
        // `fsl_semantics::check` is the checker's own module; `fsl-eval` may
        // name only its two marker items. A use leaf (plain, aliased, nested
        // or glob), a path or a macro argument counts. `#[cfg(test)]` and
        // `test-support` items, out-of-line test modules, comments and
        // strings are not production.
        call_patterns: &["fsl_semantics::check", "fsl_semantics_check::check"],
        forbidden_patterns: &[],
        forbidden_modules: &[],
        allowed_callers: &[],
        requires_path: None,
        pending_reason: "",
        scope_note: Some(
            "scoped to `fsl-eval/src`; matches the literal `fsl_semantics::check` and \
             `fsl_semantics_check::check` paths only; \
             `arch-lint evaluator-imports` judges re-exports, signatures, glob re-exports and \
             the checker record",
        ),
        constructors: &[],
        shipped_only: true,
        scan_crates: &["fsl-eval/src"],
        permitted_items: &["ValueFunctionFamily", "ProtocolClauseFamily"],
    },
];

/// Validates that `fsl_root` is actually a filament-spec-language checkout, by
/// its own manifest's declared package name. Every rule's `requires_path` is
/// checked against this root regardless of which role it scans (`Role`), so
/// without this guard a `--fsl` argument that points at some other tree
/// (for example filament-contract-runtime's or filament-contract-codegen's own
/// checkout) can silently reach the `Pending` branch and report a
/// FSL-specific reason about a tree the rule never actually scanned, with
/// exit 0 -- a green line describing a different repository (#249 review
/// round 2 H-1).
pub(crate) fn assert_is_fsl_root(fsl_root: &Path) -> Result<()> {
    let manifest_path = fsl_root.join("Cargo.toml");
    let manifest =
        fs::read_to_string(&manifest_path).map_err(|error| Error::io(&manifest_path, error))?;
    let is_fsl = manifest
        .lines()
        .any(|line| line.trim() == "name = \"filament-spec-language\"");
    if !is_fsl {
        return Err(Error::new(
            Code::Usage,
            format!(
                "{} is not a filament-spec-language checkout (its Cargo.toml does not declare \
                 name = \"filament-spec-language\"); --fsl must point at filament-spec-language \
                 itself. T12-G scans FSL's own tree only; see its scope note for what it does \
                 not evaluate",
                fsl_root.display()
            ),
        ));
    }
    Ok(())
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct RuleOutcome {
    pub(crate) rule_id: &'static str,
    pub(crate) status: RuleStatus,
    /// A reference outside the allowed callers, or a
    /// `Rule::forbidden_patterns` match from any module -- fails the rule.
    pub(crate) violations: Vec<CallSite>,
}

impl RuleOutcome {
    pub(crate) fn passed(&self) -> bool {
        match self.status {
            RuleStatus::Pending(_) => true,
            // Not a silent pass: the rule's compliance genuinely was not
            // checked, so the overall run does not report clean.
            RuleStatus::NeedsRoot(_) => false,
            RuleStatus::Live => self.violations.is_empty(),
        }
    }
}

/// Map a `.rs` file's path, relative to `src_root`, to its module path.
/// `foo/bar.rs` -> `foo::bar`; `foo/bar/mod.rs` -> `foo::bar`; a top-level
/// `lib.rs`/`main.rs` is the crate root, `""`.
pub(crate) fn module_path_of(relative: &Path) -> String {
    let mut segments: Vec<String> = relative
        .with_extension("")
        .components()
        .map(|component| component.as_os_str().to_string_lossy().into_owned())
        .collect();
    if segments.last().map(String::as_str) == Some("mod") {
        segments.pop();
    }
    if segments.len() == 1 && matches!(segments[0].as_str(), "lib" | "main") {
        segments.clear();
    }
    segments.join("::")
}

/// Whether `module` of the crate whose source root is `crate_src` is one of
/// `allowed`.
fn module_allowed(crate_src: &str, module: &str, allowed: &[AllowedCaller]) -> bool {
    allowed.iter().any(|caller| {
        caller.crate_src == crate_src
            && (module == caller.module_prefix
                || module.starts_with(&format!("{}::", caller.module_prefix)))
    })
}

/// Whether `attrs` includes `#[cfg(test)]` -- FR-060 Behavior, shipped code
/// only.
#[implements("FR-060-AC-10")]
fn has_cfg_test(attrs: &[syn::Attribute]) -> bool {
    /// Whether one `cfg` predicate is `test`, `feature = "test-support"` or an
    /// `all(..)` containing either; `any` and `not` are consumed, not matched.
    fn visit(meta: syn::meta::ParseNestedMeta<'_>, found: &mut bool) -> syn::Result<()> {
        if meta.path.is_ident("test") {
            *found = true;
        } else if meta.path.is_ident("feature") {
            let feature: syn::LitStr = meta.value()?.parse()?;
            *found |= feature.value() == "test-support";
        } else if meta.path.is_ident("all") {
            meta.parse_nested_meta(|inner| visit(inner, found))?;
        } else if meta.input.peek(syn::token::Paren) {
            let content;
            syn::parenthesized!(content in meta.input);
            content.parse::<proc_macro2::TokenStream>()?;
        } else if meta.input.peek(syn::Token![=]) {
            meta.value()?.parse::<syn::Lit>()?;
        }
        Ok(())
    }
    attrs.iter().any(|attr| {
        if !attr.path().is_ident("cfg") {
            return false;
        }
        let mut found = false;
        let _ = attr.parse_nested_meta(|meta| visit(meta, &mut found));
        found
    })
}

/// One source token, reduced to what [`CallPattern`] matching needs. Comments
/// are not tokens at all, a doc comment lexes as a `#[doc = "..."]` string
/// literal, and every literal is [`Token::Other`], so a pattern named inside a
/// comment or a string never matches.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Token {
    Ident(String),
    Punct(char),
    /// The opening delimiter of a `( ... )` group.
    OpenParen,
    /// A literal, or any other group delimiter.
    Other,
}

/// A [`Token`] and the 1-based source line it starts on.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct LocatedToken {
    pub(crate) token: Token,
    pub(crate) line: usize,
}

/// Flatten `stream` depth-first into `out`, descending into every group --
/// macro arguments included -- so a call split across lines or written
/// inside `vec![...]` is one contiguous token run.
#[implements("FR-356-AC-10")]
pub(crate) fn flatten_tokens(stream: proc_macro2::TokenStream, out: &mut Vec<LocatedToken>) {
    struct Flatten<'a>(&'a mut Vec<LocatedToken>);

    impl TokenLevels for Flatten<'_> {
        type Mode = ();
        type Stop = std::convert::Infallible;

        fn visit(
            &mut self,
            trees: &[TokenTree],
            from: usize,
            (): &(),
        ) -> std::ops::ControlFlow<Self::Stop, Next<()>> {
            for (index, tree) in trees.iter().enumerate().skip(from) {
                let line = tree.span().start().line;
                let token = match tree {
                    TokenTree::Ident(ident) => Token::Ident(ident.to_string()),
                    TokenTree::Punct(punct) => Token::Punct(punct.as_char()),
                    TokenTree::Literal(_) => Token::Other,
                    TokenTree::Group(group) => {
                        let open = match group.delimiter() {
                            proc_macro2::Delimiter::Parenthesis => Token::OpenParen,
                            _ => Token::Other,
                        };
                        self.0.push(LocatedToken { token: open, line });
                        return std::ops::ControlFlow::Continue(Next::Descend {
                            index,
                            mode: (),
                            resume: index + 1,
                        });
                    }
                };
                self.0.push(LocatedToken { token, line });
            }
            std::ops::ControlFlow::Continue(Next::Done)
        }

        fn after(
            &mut self,
            trees: &[TokenTree],
            index: usize,
            (): &(),
        ) -> std::ops::ControlFlow<Self::Stop> {
            if let Some(TokenTree::Group(group)) = trees.get(index) {
                self.0.push(LocatedToken {
                    token: Token::Other,
                    line: group.span_close().start().line,
                });
            }
            std::ops::ControlFlow::Continue(())
        }
    }

    let std::ops::ControlFlow::Continue(()) = walk::token_levels(stream, (), &mut Flatten(out));
}

/// A rule's call pattern compiled to a token sequence: `"Type::function"`
/// is `Type`, `:`, `:`, `function`; a trailing `(`, as in
/// `"helper("`, requires an opening parenthesis next; a trailing `::`,
/// as in `"tempfile::"`, matches a path through that segment and not the
/// bare identifier.
pub(crate) struct CallPattern {
    tokens: Vec<Token>,
    /// A token that may not follow the match: `=` after a macro's `!`, so
    /// the comparison `print != x` is not the invocation `print!`.
    not_followed_by: Option<Token>,
}

impl CallPattern {
    pub(crate) fn compile(pattern: &str) -> Self {
        let (path, call) = match pattern.strip_suffix('(') {
            Some(path) => (path, true),
            None => (pattern, false),
        };
        let (path, prefix) = match path.strip_suffix("::") {
            Some(path) => (path, true),
            None => (path, false),
        };
        let mut tokens = Vec::new();
        for (index, segment) in path.split("::").enumerate() {
            if index > 0 {
                tokens.extend([Token::Punct(':'), Token::Punct(':')]);
            }
            tokens.push(Token::Ident(segment.to_owned()));
        }
        if prefix {
            tokens.extend([Token::Punct(':'), Token::Punct(':')]);
        }
        if call {
            tokens.push(Token::OpenParen);
        }
        Self {
            tokens,
            not_followed_by: None,
        }
    }

    /// A macro invocation `name!`: `println` followed by `!`, and not by
    /// `=`.
    pub(crate) fn macro_invocation(name: &str) -> Self {
        Self {
            tokens: vec![Token::Ident(name.to_owned()), Token::Punct('!')],
            not_followed_by: Some(Token::Punct('=')),
        }
    }

    /// A method call `.name(`.
    pub(crate) fn method_call(name: &str) -> Self {
        Self {
            tokens: vec![
                Token::Punct('.'),
                Token::Ident(name.to_owned()),
                Token::OpenParen,
            ],
            not_followed_by: None,
        }
    }

    /// Whether the pattern names a plain function (no `::`), whose own
    /// `fn name(` definition is not a call of it.
    fn is_bare_function(&self) -> bool {
        !self.tokens.contains(&Token::Punct(':'))
    }

    /// Whether this pattern matches `source` starting at `start`. A `>`
    /// between a type segment and its `::` is skipped, so the qualified-path
    /// spelling `<Type>::function` matches too.
    fn matches_at(&self, source: &[LocatedToken], start: usize) -> bool {
        let mut position = start;
        for (index, expected) in self.tokens.iter().enumerate() {
            let follows_ident = index > 0 && matches!(self.tokens[index - 1], Token::Ident(_));
            if *expected == Token::Punct(':')
                && follows_ident
                && source.get(position).map(|located| &located.token) == Some(&Token::Punct('>'))
            {
                position += 1;
            }
            match source.get(position) {
                Some(located) if located.token == *expected => position += 1,
                _ => return false,
            }
        }
        match (&self.not_followed_by, source.get(position)) {
            (Some(refused), Some(next)) => next.token != *refused,
            _ => true,
        }
    }
}

/// The 1-based line of every match of any of `patterns` in `tokens`. A
/// bare-function pattern preceded by `fn` is that function's own definition,
/// not a call, and is skipped (FR-060 Behavior: "the helper's own `fn
/// node_key_of(` definition line is not a mint").
pub(crate) fn pattern_match_lines(
    tokens: &[LocatedToken],
    patterns: &[CallPattern],
) -> BTreeSet<usize> {
    let mut lines = BTreeSet::new();
    for (start, located) in tokens.iter().enumerate() {
        let is_definition = start.checked_sub(1).is_some_and(
            |previous| matches!(&tokens[previous].token, Token::Ident(name) if name == "fn"),
        );
        let matched = patterns.iter().any(|pattern| {
            pattern.matches_at(tokens, start) && !(pattern.is_bare_function() && is_definition)
        });
        if matched {
            lines.insert(located.line);
        }
    }
    lines
}

/// Every source line inside a `#[cfg(test)]`-gated item (`mod`, `fn`, `impl`,
/// an `impl` method, `struct`, `enum`, `trait`, `static`, `const` or an item
/// macro such as `thread_local!`), 1-based
/// and inclusive of the item's own first and last line -- FR-060 Behavior,
/// shipped code only.
pub(crate) fn cfg_test_lines(parsed: &syn::File) -> BTreeSet<usize> {
    struct CfgTestVisitor {
        lines: BTreeSet<usize>,
    }
    impl CfgTestVisitor {
        fn mark(&mut self, span: proc_macro2::Span) {
            for line in span.start().line..=span.end().line {
                self.lines.insert(line);
            }
        }
    }
    macro_rules! skip_if_cfg_test {
        ($visit_fn:ident, $node_ty:ty, $default:path) => {
            fn $visit_fn(&mut self, node: &'_ $node_ty) {
                if has_cfg_test(&node.attrs) {
                    self.mark(node.span());
                } else {
                    $default(self, node);
                }
            }
        };
    }
    impl<'ast> Visit<'ast> for CfgTestVisitor {
        skip_if_cfg_test!(visit_item_mod, syn::ItemMod, syn::visit::visit_item_mod);
        skip_if_cfg_test!(visit_item_fn, syn::ItemFn, syn::visit::visit_item_fn);
        skip_if_cfg_test!(visit_item_impl, syn::ItemImpl, syn::visit::visit_item_impl);
        skip_if_cfg_test!(
            visit_impl_item_fn,
            syn::ImplItemFn,
            syn::visit::visit_impl_item_fn
        );
        skip_if_cfg_test!(
            visit_item_struct,
            syn::ItemStruct,
            syn::visit::visit_item_struct
        );
        skip_if_cfg_test!(visit_item_enum, syn::ItemEnum, syn::visit::visit_item_enum);
        skip_if_cfg_test!(
            visit_item_trait,
            syn::ItemTrait,
            syn::visit::visit_item_trait
        );
        skip_if_cfg_test!(
            visit_item_static,
            syn::ItemStatic,
            syn::visit::visit_item_static
        );
        skip_if_cfg_test!(
            visit_item_const,
            syn::ItemConst,
            syn::visit::visit_item_const
        );
        skip_if_cfg_test!(
            visit_item_macro,
            syn::ItemMacro,
            syn::visit::visit_item_macro
        );
        skip_if_cfg_test!(visit_item_use, syn::ItemUse, syn::visit::visit_item_use);
    }
    let mut visitor = CfgTestVisitor {
        lines: BTreeSet::new(),
    };
    visitor.visit_file(parsed);
    visitor.lines
}

/// The `Self` type name of an `impl` block, for qualifying a method's own
/// name (`Type::method`) -- `"<impl>"` for a `Self` type this cannot name
/// (a rare shape).
fn impl_self_name(ty: &syn::Type) -> String {
    match ty {
        syn::Type::Path(type_path) => type_path
            .path
            .segments
            .last()
            .map(|segment| segment.ident.to_string())
            .unwrap_or_else(|| "<impl>".to_owned()),
        _ => "<impl>".to_owned(),
    }
}

/// A `syn` walk finding the innermost `fn` (a bare module-level function, or
/// an `impl` method qualified `Type::method`) whose span contains a target
/// line, named in the report.
struct EnclosingFunction {
    target_line: usize,
    current_impl_self: Option<String>,
    found: Option<(String, usize)>,
}

impl EnclosingFunction {
    fn consider(&mut self, span: proc_macro2::Span, name: String) {
        let start = span.start().line;
        let end = span.end().line;
        if start <= self.target_line && self.target_line <= end {
            let width = end - start;
            if self.found.as_ref().is_none_or(|(_, best)| width < *best) {
                self.found = Some((name, width));
            }
        }
    }
}

impl<'ast> Visit<'ast> for EnclosingFunction {
    fn visit_item_impl(&mut self, node: &'ast syn::ItemImpl) {
        let previous = self
            .current_impl_self
            .replace(impl_self_name(&node.self_ty));
        syn::visit::visit_item_impl(self, node);
        self.current_impl_self = previous;
    }

    fn visit_item_fn(&mut self, node: &'ast syn::ItemFn) {
        self.consider(node.span(), node.sig.ident.to_string());
        syn::visit::visit_item_fn(self, node);
    }

    fn visit_impl_item_fn(&mut self, node: &'ast syn::ImplItemFn) {
        let name = match &self.current_impl_self {
            Some(self_ty) => format!("{self_ty}::{}", node.sig.ident),
            None => node.sig.ident.to_string(),
        };
        self.consider(node.span(), name);
        syn::visit::visit_impl_item_fn(self, node);
    }
}

/// Resolve a 1-based `line` to its innermost enclosing function's name (see
/// [`EnclosingFunction`]). Empty when no function's span contains `line`.
pub(crate) fn enclosing_function(parsed: &syn::File, line: usize) -> String {
    let mut visitor = EnclosingFunction {
        target_line: line,
        current_impl_self: None,
        found: None,
    };
    visitor.visit_file(parsed);
    visitor.found.map(|(name, _)| name).unwrap_or_default()
}

/// Every line of `path` that violates `rule`: a `forbidden_patterns` match
/// from any module (tagged `true`), or a `call_patterns` match from a
/// module outside the allowed callers (tagged `false`).
fn scan_file(
    path: &Path,
    crate_src: &str,
    module: &str,
    rule: &Rule,
) -> Result<Vec<(CallSite, bool)>> {
    let text = match arch_lint::workspace::shared_text_path(path) {
        Some(text) => text?,
        None => {
            std::sync::Arc::from(fs::read_to_string(path).map_err(|error| Error::io(path, error))?)
        }
    };
    let contains_any = |line: &str, patterns: &[&str]| patterns.iter().any(|p| line.contains(p));
    let caller_allowed = module_allowed(crate_src, module, rule.allowed_callers);
    let module_lines = if rule.forbidden_modules.is_empty() {
        BTreeSet::new()
    } else {
        forbidden_module_lines(path, &text, rule.forbidden_modules)?
    };
    let mut sites = Vec::new();
    for (index, line) in text.lines().enumerate() {
        let is_forbidden =
            contains_any(line, rule.forbidden_patterns) || module_lines.contains(&(index + 1));
        let is_call = !caller_allowed && contains_any(line, rule.call_patterns);
        if is_forbidden || is_call {
            sites.push((
                CallSite {
                    file: path.to_path_buf(),
                    line: index + 1,
                    module: module.to_owned(),
                    function: String::new(),
                },
                is_forbidden,
            ));
        }
    }
    Ok(sites)
}

/// Every 1-based line of `text` that references one of `forbidden`'s
/// modules: a `use` tree leaf or a path whose first segment is the crate or
/// an alias of it and whose second is the module, a glob import of the
/// crate, or (for macro arguments `syn` does not parse) a `crate::module`
/// token run.
fn forbidden_module_lines(
    path: &Path,
    text: &str,
    forbidden: &[ForbiddenModule],
) -> Result<BTreeSet<usize>> {
    let parsed = match arch_lint::workspace::shared_syntax_path(path) {
        Some(parsed) => parsed?,
        None => std::rc::Rc::new(
            syn::parse_file(text).map_err(|source| Error::source_parse(path, source))?,
        ),
    };
    let stream: proc_macro2::TokenStream = text
        .parse()
        .map_err(|source| Error::source_parse(path, source))?;
    let mut tokens = Vec::new();
    flatten_tokens(stream, &mut tokens);
    let mut lines = BTreeSet::new();
    for module in forbidden {
        let mut aliases = CrateAliases {
            krate: module.krate,
            names: BTreeSet::from([module.krate.to_owned()]),
        };
        aliases.visit_file(&parsed);
        let mut references = ModuleReferences {
            aliases: &aliases.names,
            module: module.module,
            lines: BTreeSet::new(),
        };
        references.visit_file(&parsed);
        lines.extend(references.lines);
        let pattern = CallPattern::compile(&format!("{}::{}", module.krate, module.module));
        lines.extend(pattern_match_lines(&tokens, &[pattern]));
    }
    Ok(lines)
}

/// Every leaf of a `use` tree, as its segments (a glob is `*`, a rename
/// keeps the original name) and the name it binds, with its line.
#[implements("FR-356-AC-10")]
pub(crate) fn use_leaves(tree: &syn::UseTree, out: &mut Vec<(Vec<String>, String, usize)>) {
    for leaf in walk::use_leaves(tree) {
        let mut segments: Vec<String> = leaf.prefix.iter().map(ToString::to_string).collect();
        let (last, bound, line) = match leaf.kind {
            UseLeafKind::Name(name) => (
                name.ident.to_string(),
                name.ident.to_string(),
                name.ident.span().start().line,
            ),
            UseLeafKind::Rename(rename) => (
                rename.ident.to_string(),
                rename.rename.to_string(),
                rename.ident.span().start().line,
            ),
            UseLeafKind::Glob(glob) => (
                "*".to_owned(),
                "*".to_owned(),
                glob.star_token.span.start().line,
            ),
        };
        segments.push(last);
        out.push((segments, bound, line));
    }
}

/// The names a file binds its forbidden module's crate to: the crate's own
/// name, `use krate as alias;` and `extern crate krate as alias;`.
struct CrateAliases {
    krate: &'static str,
    names: BTreeSet<String>,
}

impl<'ast> Visit<'ast> for CrateAliases {
    fn visit_item_use(&mut self, node: &'ast syn::ItemUse) {
        let mut leaves = Vec::new();
        use_leaves(&node.tree, &mut leaves);
        for (segments, bound, _) in leaves {
            if segments == [self.krate] {
                self.names.insert(bound);
            }
        }
    }

    fn visit_item_extern_crate(&mut self, node: &'ast syn::ItemExternCrate) {
        if node.ident == self.krate {
            if let Some((_, alias)) = &node.rename {
                self.names.insert(alias.to_string());
            }
        }
    }
}

/// Every reference to `module` through one of `aliases`: a `use` tree leaf
/// or a path whose first two segments are an alias and the module, and a
/// glob import of an alias.
struct ModuleReferences<'a> {
    aliases: &'a BTreeSet<String>,
    module: &'static str,
    lines: BTreeSet<usize>,
}

impl ModuleReferences<'_> {
    fn reaches(&self, segments: &[String]) -> bool {
        match segments {
            [first, second, ..] => {
                self.aliases.contains(first) && (second == self.module || second == "*")
            }
            _ => false,
        }
    }
}

impl<'ast> Visit<'ast> for ModuleReferences<'_> {
    fn visit_item_use(&mut self, node: &'ast syn::ItemUse) {
        let mut leaves = Vec::new();
        use_leaves(&node.tree, &mut leaves);
        for (segments, _, line) in leaves {
            if self.reaches(&segments) {
                self.lines.insert(line);
            }
        }
    }

    fn visit_path(&mut self, node: &'ast syn::Path) {
        let segments: Vec<String> = node
            .segments
            .iter()
            .map(|segment| segment.ident.to_string())
            .collect();
        if self.reaches(&segments) {
            self.lines.insert(node.span().start().line);
        }
        syn::visit::visit_path(self, node);
    }
}

/// The scan for a [`Rule::shipped_only`] rule (T12-G): matches
/// each pattern against the file's tokens, not its text, so comments and
/// string literals never match and a call split across lines still does;
/// excludes `#[cfg(test)]` items; and resolves each site's enclosing function.
/// Tags each site the same way [`scan_file`] does (`forbidden_patterns` vs.
/// `call_patterns`).
#[implements("FR-060-AC-3", "FR-060-AC-10")]
fn scan_shipped_file(
    path: &Path,
    crate_src: &str,
    module: &str,
    rule: &Rule,
) -> Result<Vec<(CallSite, bool)>> {
    let text = match arch_lint::workspace::shared_text_path(path) {
        Some(text) => text?,
        None => {
            std::sync::Arc::from(fs::read_to_string(path).map_err(|error| Error::io(path, error))?)
        }
    };
    let parsed = match arch_lint::workspace::shared_syntax_path(path) {
        Some(parsed) => parsed?,
        None => std::rc::Rc::new(
            syn::parse_file(&text).map_err(|source| Error::source_parse(path, source))?,
        ),
    };
    let stream: proc_macro2::TokenStream = text
        .parse()
        .map_err(|source| Error::source_parse(path, source))?;
    let mut tokens = Vec::new();
    flatten_tokens(stream, &mut tokens);
    let excluded_lines = cfg_test_lines(&parsed);
    let compile = |patterns: &[&str]| -> Vec<CallPattern> {
        patterns.iter().map(|p| CallPattern::compile(p)).collect()
    };
    let forbidden_lines = pattern_match_lines(&tokens, &compile(rule.forbidden_patterns));
    let call_lines = if module_allowed(crate_src, module, rule.allowed_callers) {
        BTreeSet::new()
    } else if !rule.permitted_items.is_empty() {
        module_item_violation_lines(&parsed, &tokens, rule)
    } else if rule.constructors.is_empty() {
        pattern_match_lines(&tokens, &compile(rule.call_patterns))
    } else {
        constructor_violation_lines(&parsed, &tokens, crate_src, module, rule)
    };
    let sites = forbidden_lines
        .union(&call_lines)
        .filter(|line| !excluded_lines.contains(line))
        .map(|&line| {
            (
                CallSite {
                    file: path.to_path_buf(),
                    line,
                    module: module.to_owned(),
                    function: enclosing_function(&parsed, line),
                },
                forbidden_lines.contains(&line),
            )
        })
        .collect();
    Ok(sites)
}

/// Every line that references an item of the rule's module
/// (each of `call_patterns`, `krate::module`) outside `rule.permitted_items`, or
/// the module itself or a glob of the crate (T12-H). References are found as
/// in [`constructor_violation_lines`]: a `use` leaf or a path through the crate
/// or an alias of it, and a token run for a macro argument `syn` does not parse.
#[implements("FR-060-AC-9")]
fn module_item_violation_lines(
    parsed: &syn::File,
    tokens: &[LocatedToken],
    rule: &Rule,
) -> BTreeSet<usize> {
    let mut lines = BTreeSet::new();
    for call_pattern in rule.call_patterns {
        let Some((krate, module)) = call_pattern.split_once("::") else {
            continue;
        };
        let mut aliases = CrateAliases {
            krate,
            names: BTreeSet::from([krate.to_owned()]),
        };
        aliases.visit_file(parsed);
        let mut references = ConstructorReferences {
            aliases: &aliases.names,
            module,
            found: Vec::new(),
        };
        references.visit_file(parsed);
        let mut parsed_lines = BTreeSet::new();
        for (line, item) in references.found {
            parsed_lines.insert(line);
            if !item
                .as_deref()
                .is_some_and(|item| rule.permitted_items.contains(&item))
            {
                lines.insert(line);
            }
        }
        let mut permitted_lines = BTreeSet::new();
        for item in rule.permitted_items {
            let pattern = CallPattern::compile(&format!("{}::{item}", call_pattern));
            permitted_lines.extend(pattern_match_lines(tokens, &[pattern]));
        }
        for line in pattern_match_lines(tokens, &[CallPattern::compile(call_pattern)]) {
            if !parsed_lines.contains(&line) && !permitted_lines.contains(&line) {
                lines.insert(line);
            }
        }
    }
    lines
}

/// Every line in `module` that references a constructor of the rule's
/// constructor module (`call_patterns[0]`, `krate::module`) from a caller not
/// allowed for it (see [`Rule::constructors`]). A reference is a `use` tree
/// leaf or a path through the crate or an alias of it; a macro argument `syn`
/// does not parse is read as a token run.
fn constructor_violation_lines(
    parsed: &syn::File,
    tokens: &[LocatedToken],
    crate_src: &str,
    module: &str,
    rule: &Rule,
) -> BTreeSet<usize> {
    let Some((krate, constructor_module)) = rule.call_patterns[0].split_once("::") else {
        return BTreeSet::new();
    };
    let allowed_for = |function: Option<&str>| {
        function.is_some_and(|function| {
            rule.constructors.iter().any(|constructor| {
                constructor.function == function
                    && module_allowed(crate_src, module, constructor.callers)
            })
        })
    };
    let mut aliases = CrateAliases {
        krate,
        names: BTreeSet::from([krate.to_owned()]),
    };
    aliases.visit_file(parsed);
    let mut references = ConstructorReferences {
        aliases: &aliases.names,
        module: constructor_module,
        found: Vec::new(),
    };
    references.visit_file(parsed);
    let mut lines = BTreeSet::new();
    let mut parsed_lines = BTreeSet::new();
    for (line, function) in references.found {
        parsed_lines.insert(line);
        if !allowed_for(function.as_deref()) {
            lines.insert(line);
        }
    }
    let compile = |text: &str| CallPattern::compile(text);
    let mut named_lines = BTreeSet::new();
    for constructor in rule.constructors {
        let pattern = compile(&format!(
            "{krate}::{constructor_module}::{}",
            constructor.function
        ));
        for line in pattern_match_lines(tokens, &[pattern]) {
            named_lines.insert(line);
            if !parsed_lines.contains(&line) && !allowed_for(Some(constructor.function)) {
                lines.insert(line);
            }
        }
    }
    for line in pattern_match_lines(tokens, &[compile(rule.call_patterns[0])]) {
        if !parsed_lines.contains(&line) && !named_lines.contains(&line) {
            lines.insert(line);
        }
    }
    lines
}

/// Every reference to `module` through one of `aliases`, with the constructor
/// function it names, if it names one (`None` for the module itself, a glob
/// or the crate glob).
struct ConstructorReferences<'a> {
    aliases: &'a BTreeSet<String>,
    module: &'a str,
    found: Vec<(usize, Option<String>)>,
}

impl ConstructorReferences<'_> {
    fn note(&mut self, segments: &[String], line: usize) {
        let [first, second, rest @ ..] = segments else {
            return;
        };
        if !self.aliases.contains(first) {
            return;
        }
        if second == self.module {
            let function = rest.first().filter(|name| *name != "*").cloned();
            self.found.push((line, function));
        } else if second == "*" {
            self.found.push((line, None));
        }
    }
}

impl<'ast> Visit<'ast> for ConstructorReferences<'_> {
    fn visit_item_use(&mut self, node: &'ast syn::ItemUse) {
        let mut leaves = Vec::new();
        use_leaves(&node.tree, &mut leaves);
        for (segments, _, line) in leaves {
            self.note(&segments, line);
        }
    }

    fn visit_path(&mut self, node: &'ast syn::Path) {
        let segments: Vec<String> = node
            .segments
            .iter()
            .map(|segment| segment.ident.to_string())
            .collect();
        self.note(&segments, node.span().start().line);
        syn::visit::visit_path(self, node);
    }
}

/// Every module declared out of line as `#[cfg(test)] mod name;`, as the
/// module path of its file (`parent::name`) -- FR-060 Behavior, shipped code
/// only. Such a file, and every module under
/// it, is test-only even though the file itself carries no `#[cfg(test)]`.
/// `#[path]` declarations are represented separately as file roots because
/// their physical filename does not match the Rust module path.
#[implements("FR-060-AC-10")]
pub(crate) fn cfg_test_module_declarations(
    modules: &[(PathBuf, String)],
) -> Result<BTreeSet<String>> {
    /// The open inline modules, each as its path and whether it is
    /// test-only, outermost first, over the file's own module.
    struct Collect<'o> {
        open: Vec<(String, bool)>,
        out: &'o mut BTreeSet<String>,
    }

    impl<'a> walk::ModuleItems<'a> for Collect<'_> {
        fn item(&mut self, _: &'a syn::Item) {}

        fn module(&mut self, module: &'a syn::ItemMod) -> bool {
            let (prefix, in_test) = self
                .open
                .last()
                .map_or(("", false), |(path, test)| (path.as_str(), *test));
            let path = if prefix.is_empty() {
                module.ident.to_string()
            } else {
                format!("{prefix}::{}", module.ident)
            };
            let is_test = in_test || has_cfg_test(&module.attrs);
            match &module.content {
                Some(_) => {
                    self.open.push((path, is_test));
                    return true;
                }
                None if is_test && !module.attrs.iter().any(|a| a.path().is_ident("path")) => {
                    self.out.insert(path);
                }
                None => {}
            }
            false
        }

        fn exit_module(&mut self, _: &'a syn::ItemMod) {
            self.open.pop();
        }
    }

    #[implements("FR-356-AC-10")]
    fn collect(items: &[syn::Item], prefix: &str, in_test: bool, out: &mut BTreeSet<String>) {
        walk::module_items(
            items,
            &mut Collect {
                open: vec![(prefix.to_owned(), in_test)],
                out,
            },
        );
    }
    let mut declared = BTreeSet::new();
    for (file, module) in modules {
        let parsed = match arch_lint::workspace::shared_syntax_path(file) {
            Some(parsed) => parsed?,
            None => {
                let text = fs::read_to_string(file).map_err(|error| Error::io(file, error))?;
                std::rc::Rc::new(
                    syn::parse_file(&text).map_err(|source| Error::source_parse(file, source))?,
                )
            }
        };
        collect(&parsed.items, module, false, &mut declared);
    }
    Ok(declared)
}

/// Physical source roots declared under `#[cfg(test)] #[path = "..."]`.
/// The ordinary module-path exclusion cannot match these files because their
/// filenames are independent of the module identifier.
#[implements("FR-060-AC-10")]
fn cfg_test_module_path_roots(modules: &[(PathBuf, String)]) -> Result<BTreeSet<PathBuf>> {
    fn normalize(path: &Path) -> PathBuf {
        let mut normalized = PathBuf::new();
        for component in path.components() {
            match component {
                std::path::Component::CurDir => {}
                std::path::Component::ParentDir => {
                    normalized.pop();
                }
                other => normalized.push(other),
            }
        }
        normalized
    }

    struct PathCollector {
        file_dir: PathBuf,
        under_test: bool,
        roots: BTreeSet<PathBuf>,
    }
    impl<'ast> Visit<'ast> for PathCollector {
        fn visit_item_mod(&mut self, module: &'ast syn::ItemMod) {
            let prior = self.under_test;
            self.under_test |= has_cfg_test(&module.attrs);
            if self.under_test && module.content.is_none() {
                if let Some(path) = module.attrs.iter().find_map(|attribute| {
                    if !attribute.path().is_ident("path") {
                        return None;
                    }
                    let syn::Meta::NameValue(value) = &attribute.meta else {
                        return None;
                    };
                    let syn::Expr::Lit(syn::ExprLit {
                        lit: syn::Lit::Str(path),
                        ..
                    }) = &value.value
                    else {
                        return None;
                    };
                    Some(path.value())
                }) {
                    let file = normalize(&self.file_dir.join(path));
                    self.roots.insert(file.clone());
                    if file.file_stem().is_some_and(|stem| stem != "mod") {
                        self.roots.insert(file.with_extension("").to_path_buf());
                    }
                }
            }
            syn::visit::visit_item_mod(self, module);
            self.under_test = prior;
        }
    }
    let mut roots = BTreeSet::new();
    for (file, _) in modules {
        let parsed = match arch_lint::workspace::shared_syntax_path(file) {
            Some(parsed) => parsed?,
            None => {
                let text = fs::read_to_string(file).map_err(|error| Error::io(file, error))?;
                std::rc::Rc::new(
                    syn::parse_file(&text).map_err(|source| Error::source_parse(file, source))?,
                )
            }
        };
        let mut collector = PathCollector {
            file_dir: file
                .parent()
                .unwrap_or_else(|| Path::new("."))
                .to_path_buf(),
            under_test: false,
            roots: BTreeSet::new(),
        };
        collector.visit_file(&parsed);
        roots.extend(collector.roots);
    }
    Ok(roots)
}

/// Append every `.rs` file or symbolic link under `root` to `out`, in
/// `Path` order; a symbolic link to a directory is not followed.
#[implements("FR-356-AC-10")]
pub(crate) fn walk_rs_files(root: &Path, out: &mut Vec<PathBuf>) -> Result<()> {
    if let Some(files) = arch_lint::workspace::shared_paths_under(root) {
        out.extend(files);
        return Ok(());
    }
    let files = walk::rs_files(root, |path, kind| kind == Kind::Dir || walk::is_rs(path))
        .map_err(|error| Error::io(&error.path, error.source))?;
    out.extend(files);
    Ok(())
}

/// Evaluate one rule. `fsl_root` is FSL's own package root, used to test
/// `requires_path` regardless of which role the rule scans (every T-12
/// target lands in FSL first). `scan_root` is the package root of the tree
/// the rule's `role` actually scans (FSL itself for a `Role::Fsl` rule, the
/// CG checkout for a `Role::Cg` rule) -- `None` when the caller has no root
/// for that role, in which case a rule whose target exists reports
/// [`RuleStatus::NeedsRoot`].
pub(crate) fn evaluate(
    rule: &Rule,
    fsl_root: &Path,
    scan_root: Option<&Path>,
) -> Result<RuleOutcome> {
    if let Some(marker) = rule.requires_path {
        if !fsl_root.join(marker).exists() {
            return Ok(RuleOutcome {
                rule_id: rule.id,
                status: RuleStatus::Pending(rule.pending_reason),
                violations: Vec::new(),
            });
        }
    }
    let Some(scan_root) = scan_root else {
        return Ok(RuleOutcome {
            rule_id: rule.id,
            status: RuleStatus::NeedsRoot(rule.role),
            violations: Vec::new(),
        });
    };
    let mut violations = Vec::new();
    for src_root in fsl_scan_src_roots(rule.role, scan_root) {
        if !src_root.exists() {
            // Every listed root is required, the primary root
            // (`<scan_root>/src`) and every extracted-layer-crate root
            // (`fsl-foundation/src`, `fsl-cst/src`, ...) alike: a missing
            // configured root must fail loudly rather than silently drop
            // that tree's coverage (carried over from review-325's
            // finding). A crate rename or move that this
            // scanner's own root list has not caught up with is exactly the
            // failure this guards -- it must not read as a clean, coverage-free
            // pass.
            return Err(Error::new(
                Code::Usage,
                format!("source root does not exist: {}", src_root.display()),
            ));
        }
        let crate_src = src_root
            .strip_prefix(scan_root)
            .expect("a source root is under its scan root")
            .to_string_lossy()
            .replace('\\', "/");
        if !rule.scan_crates.is_empty() && !rule.scan_crates.contains(&crate_src.as_str()) {
            continue;
        }
        let mut files = Vec::new();
        walk_rs_files(&src_root, &mut files)?;
        let modules: Vec<(PathBuf, String)> = files
            .into_iter()
            .map(|file| {
                let relative = file
                    .strip_prefix(&src_root)
                    .expect("walked file is under src_root")
                    .to_path_buf();
                let module = module_path_of(&relative);
                (file, module)
            })
            .collect();
        let test_modules = if rule.shipped_only {
            cfg_test_module_declarations(&modules)?
        } else {
            BTreeSet::new()
        };
        let test_module_paths = if rule.shipped_only {
            cfg_test_module_path_roots(&modules)?
        } else {
            BTreeSet::new()
        };
        for (file, module) in modules {
            let under = |ancestor: &String| {
                module == *ancestor || module.starts_with(&format!("{ancestor}::"))
            };
            if test_modules.iter().any(under)
                || test_module_paths
                    .iter()
                    .any(|root| file == *root || file.starts_with(root))
            {
                continue;
            }
            let sites = if rule.shipped_only {
                scan_shipped_file(&file, &crate_src, &module, rule)?
            } else {
                scan_file(&file, &crate_src, &module, rule)?
            };
            for (site, is_forbidden) in sites {
                if is_forbidden {
                    violations.push(site);
                    continue;
                }
                if !module_allowed(&crate_src, &site.module, rule.allowed_callers) {
                    violations.push(site);
                }
            }
        }
    }
    violations.sort_by(|a, b| (&a.file, a.line).cmp(&(&b.file, b.line)));
    Ok(RuleOutcome {
        rule_id: rule.id,
        status: RuleStatus::Live,
        violations,
    })
}

/// Every crate's own `src/` this scan's `role` covers, under one workspace
/// checkout root. A `Role::Cg` rule scans only the CG checkout's own `src/`
/// (CG is a single crate as far as this tool is concerned). A `Role::Fsl`
/// rule scans every FSL workspace crate whose `[dependencies]` can name the
/// symbols these rules match: the root crate's own `src/`, plus each
/// extracted ADR-011 §6.1 layer crate's `src/`: `fsl-foundation`
/// (ADR-011 §7.3 X-2), `fsl-cst` (X-3), `fsl-source` (X-4), `fsl-forms`
/// (X-5), `fsl-semantics` (X-6, with its check member crate), `fsl-package` (X-7), `fsl-eval` (X-8), `fsl-route` (X-9),
/// the nine replay-family crates (X-10) and `fsl-analyze` (X-12, layer A).
/// Each module path is relative to its own crate's
/// `src/`, so `check` (T12-G) names `fsl-semantics-check`'s module. Each later
/// layer crate joins this list when it is extracted.
#[implements("FR-060-AC-2", "FR-060-AC-3")]
pub(crate) fn fsl_scan_src_roots(role: Role, scan_root: &Path) -> Vec<PathBuf> {
    match role {
        Role::Cg => vec![scan_root.join("src")],
        Role::Fsl => [
            "src",
            "fsl-foundation/src",
            "fsl-cst/src",
            "fsl-source/src",
            "fsl-forms/src",
            "fsl-semantics/src",
            "fsl-semantics-library/src",
            "fsl-semantics-check/src",
            "fsl-package/src",
            "fsl-eval/src",
            "fsl-route/src",
            "fsl-replay/src",
            "fsl-replay-base/src",
            "fsl-replay-spine/src",
            "fsl-replay-certificate-check/src",
            "fsl-replay-engine/src",
            "fsl-replay-clause/src",
            "fsl-replay-settle/src",
            "fsl-replay-outcome/src",
            "fsl-replay-planner/src",
            "fsl-analyze/src",
        ]
        .into_iter()
        .map(|relative| scan_root.join(relative))
        .collect(),
    }
}

/// Append every regular `.rs` file under `directory` to `files`, in path
/// order; a symbolic link, even to a `.rs` file, is not a spine file.
#[implements("FR-356-AC-10")]
fn collect_spine_files(directory: &Path, files: &mut Vec<PathBuf>) -> Result<()> {
    if let Some(found) = arch_lint::workspace::shared_paths_under(directory) {
        files.extend(found);
        return Ok(());
    }
    let found = walk::rs_files(directory, |path, kind| match kind {
        Kind::Dir => true,
        Kind::File => walk::is_rs(path),
        Kind::Symlink => false,
    })
    .map_err(|error| Error::io(&error.path, error.source))?;
    files.extend(found);
    Ok(())
}

/// FR-100-AC-8 (TC-452 step 3): no public item of `fsl_replay::spine`, and
/// no public item reachable through `fsl_replay`'s facade names a
/// `fsl_eval` path. Unlike the `RULES` above (each a named constructor's
/// disallowed *caller*), this check scans the facade's reachable public
/// surface for a forbidden *callee* crate, so it is its own function rather
/// than a `Rule` entry: a function item is
/// scanned by its signature alone (a `fsl_eval` path used only inside a
/// function's body, never in its signature, is not a violation -- the
/// facade's own implementation may depend on `fsl_eval` freely, only its
/// public interface may not name it. Structs and unions expose only their
/// public fields; private fields are not part of the interface. Enum variant
/// fields are exposed through their public variants. Type aliases and
/// re-exports expose their whole target.
///
/// `fsl_replay_src` is the `fsl-replay` crate's `src/` directory. Returns
/// one finding per offending public item, `"<file>: <description>"`.
#[implements("FR-100-AC-8")]
pub(crate) fn spine_surface_fsl_eval_findings(fsl_replay_src: &Path) -> Result<Vec<String>> {
    // FR-100-AC-8: a `fsl_eval` path is named either literally
    // (`fsl_eval::value::QualifiedName`) or through a local name a `use` import
    // bound to one (`use fsl_eval::value::QualifiedName as Ev;` then `Ev` in a
    // signature or field type) -- `aliases` holds every such local name this
    // file's own top-level `use` items bind, so both spellings are caught by
    // the same identifier scan. A glob import (`use fsl_eval::value::*;`)
    // binds names this check cannot enumerate; that is a documented
    // limitation, not a case this check silently passes over the *literal*
    // path for.
    struct PathFinder<'a> {
        aliases: &'a std::collections::HashSet<String>,
        found: bool,
    }
    impl<'ast> syn::visit::Visit<'ast> for PathFinder<'_> {
        // A type path's leading segment (`fsl_eval::value::QualifiedName`) and
        // a `use` tree's own identifiers (`UseTree::Path`/`UseTree::Name`,
        // which hold a bare `Ident`, never a `Path`) both surface here, so
        // visiting every identifier catches both forms, plus any aliased
        // local name this file's own imports bound to a `fsl_eval` item.
        fn visit_ident(&mut self, ident: &'ast proc_macro2::Ident) {
            if ident == "fsl_eval" || self.aliases.contains(&ident.to_string()) {
                self.found = true;
            }
        }
    }
    fn names_fsl_eval(
        aliases: &std::collections::HashSet<String>,
        visit: impl FnOnce(&mut PathFinder<'_>),
    ) -> bool {
        let mut finder = PathFinder {
            aliases,
            found: false,
        };
        visit(&mut finder);
        finder.found
    }
    fn use_item_names_fsl_eval(
        item: &syn::ItemUse,
        aliases: &std::collections::HashSet<String>,
    ) -> bool {
        walk::use_leaves(&item.tree).into_iter().any(|leaf| {
            leaf.prefix.iter().any(|ident| {
                ident.to_string() == "fsl_eval" || aliases.contains(&ident.to_string())
            }) || match leaf.kind {
                UseLeafKind::Name(name) => aliases.contains(&name.ident.to_string()),
                UseLeafKind::Rename(rename) => aliases.contains(&rename.ident.to_string()),
                UseLeafKind::Glob(_) => false,
            }
        })
    }
    fn is_pub(visibility: &syn::Visibility) -> bool {
        matches!(visibility, syn::Visibility::Public(_))
    }
    fn item_name(item: &syn::Item) -> Option<String> {
        Some(match item {
            syn::Item::Fn(item) => format!("fn {}", item.sig.ident),
            syn::Item::Struct(item) => format!("struct {}", item.ident),
            syn::Item::Enum(item) => format!("enum {}", item.ident),
            syn::Item::Type(item) => format!("type {}", item.ident),
            syn::Item::Const(item) => format!("const {}", item.ident),
            syn::Item::Static(item) => format!("static {}", item.ident),
            syn::Item::Trait(item) => format!("trait {}", item.ident),
            syn::Item::Use(_) => "use".to_owned(),
            _ => return None,
        })
    }
    type ExportKey = (String, Vec<String>, String);
    type ModuleKey = (String, Vec<String>);
    fn source_target(
        prefix: &[String],
        aliases: &std::collections::HashMap<String, ModuleKey>,
        current_package: &str,
        current_module: &[String],
    ) -> Option<ModuleKey> {
        let (first, rest) = prefix.split_first()?;
        let package = match first.as_str() {
            "fsl_replay_spine" => "fsl-replay-spine",
            "fsl_replay_engine" => "fsl-replay-engine",
            "fsl_replay_clause" => "fsl-replay-clause",
            "crate" => current_package,
            "self" | "super" => current_package,
            alias if aliases.contains_key(alias) => {
                let (package, mut module) = aliases.get(alias)?.clone();
                module.extend(rest.iter().cloned());
                return Some((package, module));
            }
            _ => return None,
        };
        let mut module = match first.as_str() {
            "crate" => Vec::new(),
            "self" => current_module.to_vec(),
            "super" => current_module
                .get(..current_module.len().saturating_sub(1))
                .unwrap_or_default()
                .to_vec(),
            _ => Vec::new(),
        };
        module.extend(rest.iter().cloned());
        Some((package.to_owned(), module))
    }
    fn module_aliases(
        items: &[syn::Item],
        current_package: &str,
        current_module: &[String],
    ) -> std::collections::HashMap<String, ModuleKey> {
        let mut aliases = std::collections::HashMap::new();
        for item in items {
            if let syn::Item::Mod(module) = item {
                let mut path = current_module.to_vec();
                path.push(module.ident.to_string());
                aliases.insert(module.ident.to_string(), (current_package.to_owned(), path));
            }
        }
        for item in items {
            let syn::Item::Use(use_item) = item else {
                continue;
            };
            for leaf in walk::use_leaves(&use_item.tree) {
                let prefix = leaf
                    .prefix
                    .iter()
                    .map(ToString::to_string)
                    .collect::<Vec<_>>();
                let Some((package, mut module)) =
                    source_target(&prefix, &aliases, current_package, current_module)
                else {
                    continue;
                };
                match leaf.kind {
                    UseLeafKind::Name(name) if name.ident != "self" => {
                        let binding = name.ident.to_string();
                        module.push(binding.clone());
                        aliases.insert(binding, (package, module));
                    }
                    UseLeafKind::Rename(rename) => {
                        module.push(rename.ident.to_string());
                        aliases.insert(rename.rename.to_string(), (package, module));
                    }
                    _ => {}
                }
            }
        }
        aliases
    }
    fn add_public_use_exports(
        item: &syn::ItemUse,
        aliases: &std::collections::HashMap<String, ModuleKey>,
        current_package: &str,
        current_module: &[String],
        exports: &mut std::collections::HashSet<ExportKey>,
        globs: &mut std::collections::HashSet<ModuleKey>,
    ) {
        for leaf in walk::use_leaves(&item.tree) {
            let prefix = leaf
                .prefix
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>();
            let Some((package, module)) =
                source_target(&prefix, aliases, current_package, current_module)
            else {
                continue;
            };
            match leaf.kind {
                UseLeafKind::Name(name) if name.ident != "self" => {
                    exports.insert((package, module, name.ident.to_string()));
                }
                UseLeafKind::Rename(rename) => {
                    exports.insert((package, module, rename.ident.to_string()));
                }
                UseLeafKind::Name(name) if name.ident == "self" => {
                    globs.insert((package, module));
                }
                UseLeafKind::Glob(_) => {
                    globs.insert((package, module));
                }
                _ => {}
            }
        }
    }
    fn collect_inline_facade_exports(
        items: &[syn::Item],
        current_package: &str,
        current_module: &[String],
        exports: &mut std::collections::HashSet<ExportKey>,
        globs: &mut std::collections::HashSet<ModuleKey>,
        facade_modules: &mut std::collections::HashSet<ModuleKey>,
    ) {
        let aliases = module_aliases(items, current_package, current_module);
        for item in items {
            match item {
                syn::Item::Use(use_item) if is_pub(&use_item.vis) => {
                    add_public_use_exports(
                        use_item,
                        &aliases,
                        current_package,
                        current_module,
                        exports,
                        globs,
                    );
                }
                syn::Item::Mod(module) if is_pub(&module.vis) => {
                    let mut child = current_module.to_vec();
                    child.push(module.ident.to_string());
                    facade_modules.insert((current_package.to_owned(), child.clone()));
                    if let Some((_, child_items)) = &module.content {
                        collect_inline_facade_exports(
                            child_items,
                            current_package,
                            &child,
                            exports,
                            globs,
                            facade_modules,
                        );
                    }
                }
                _ => {}
            }
        }
    }
    fn source_module(file: &Path, fsl_replay_src: &Path) -> Option<ModuleKey> {
        let path_text = file.to_string_lossy();
        let split_package = ["fsl-replay-spine", "fsl-replay-engine", "fsl-replay-clause"]
            .into_iter()
            .find(|package| path_text.contains(package));
        let (package, root) = if let Some(package) = split_package {
            let mut root = file.to_path_buf();
            while root.file_name().is_some_and(|name| name != "src") {
                if !root.pop() {
                    return None;
                }
            }
            (package, root)
        } else if file.starts_with(fsl_replay_src) {
            ("fsl-replay", fsl_replay_src.to_path_buf())
        } else {
            return None;
        };
        let relative = file.strip_prefix(root).ok()?;
        let mut module = relative
            .with_extension("")
            .components()
            .filter_map(|component| component.as_os_str().to_str())
            .map(str::to_owned)
            .collect::<Vec<_>>();
        if module.last().is_some_and(|part| part == "mod") {
            module.pop();
        }
        Some((package.to_owned(), module))
    }
    // Every local name a top-level `use` item in one file binds to a
    // `fsl_eval` path, walking `UseTree::Path`/`Name`/`Rename`/`Group`
    // recursively; `UseTree::Glob` binds no enumerable name (see the type
    // doc above).
    fn use_aliases(items: &[syn::Item]) -> std::collections::HashSet<String> {
        #[implements("FR-356-AC-10")]
        fn walk(tree: &syn::UseTree, out: &mut std::collections::HashSet<String>) {
            for leaf in walk::use_leaves(tree) {
                if !leaf.prefix.iter().any(|segment| *segment == "fsl_eval") {
                    continue;
                }
                match leaf.kind {
                    UseLeafKind::Name(name) => {
                        out.insert(name.ident.to_string());
                    }
                    UseLeafKind::Rename(rename) => {
                        out.insert(rename.rename.to_string());
                    }
                    UseLeafKind::Glob(_) => {}
                }
            }
        }
        let mut aliases = std::collections::HashSet::new();
        for item in items {
            if let syn::Item::Use(use_item) = item {
                walk(&use_item.tree, &mut aliases);
            }
        }
        aliases
    }

    let mut files = Vec::new();
    let original = fsl_replay_src.join("spine.rs");
    if original.is_file() {
        files.push(original);
    } else {
        let split = fsl_replay_src
            .join("../../fsl-replay-spine/src")
            .canonicalize()
            .map_err(|error| Error::io(fsl_replay_src, error))?;
        files.push(split.join("spine.rs"));
        collect_spine_files(&split.join("spine"), &mut files)?;
    }
    let spine_dir = fsl_replay_src.join("spine");
    if spine_dir.is_dir() {
        collect_spine_files(&spine_dir, &mut files)?;
    }
    for package in ["fsl-replay-engine", "fsl-replay-clause"] {
        let source = fsl_replay_src.join(format!("../../{package}/src"));
        let root = source.join("spine.rs");
        if root.is_file() {
            files.push(root);
        }
        let modules = source.join("spine");
        if modules.is_dir() {
            collect_spine_files(&modules, &mut files)?;
        }
    }
    files.sort();
    // FND-020: every scanned file's syntax tree, read and parsed once, so
    // the alias set below can be resolved across all of them together --
    // `pub(crate) type Ev = fsl_eval::...;` declared in `spine.rs` and used
    // only by its bare name in `call.rs` is still an alias there.
    let parsed_files = files
        .iter()
        .map(|file| {
            let parsed = match arch_lint::workspace::shared_syntax_path(file) {
                Some(parsed) => parsed?,
                None => {
                    let text = fs::read_to_string(file).map_err(|error| Error::io(file, error))?;
                    std::rc::Rc::new(syn::parse_file(&text).map_err(|error| {
                        Error::new(Code::Usage, format!("{}: {error}", file.display()))
                    })?)
                }
            };
            Ok((file, parsed))
        })
        .collect::<Result<Vec<_>>>()?;
    // External test modules are files below the same source tree, but their
    // public helpers are compiled only under `cfg(test)` and are not part of
    // the shipped facade. Mirror the inline `mod tests` exclusion below for
    // these file-backed modules before collecting aliases or public items.
    fn is_cfg_test_module(module: &syn::ItemMod) -> bool {
        module.attrs.iter().any(|attribute| {
            attribute.path().is_ident("cfg")
                && matches!(&attribute.meta, syn::Meta::List(list) if list.tokens.to_string() == "test")
        })
    }
    fn module_directory(file: &Path) -> PathBuf {
        let parent = file.parent().unwrap_or_else(|| Path::new("."));
        if file.file_stem().is_some_and(|stem| stem == "mod") {
            parent.to_path_buf()
        } else {
            parent.join(file.file_stem().unwrap_or_default())
        }
    }
    let mut test_module_roots = Vec::new();
    for (file, parsed) in &parsed_files {
        for item in &parsed.items {
            if let syn::Item::Mod(module) = item {
                if module.content.is_none() && is_cfg_test_module(module) {
                    let module_path = module_directory(file).join(module.ident.to_string());
                    test_module_roots.push(module_path.with_extension("rs"));
                    test_module_roots.push(module_path);
                }
            }
        }
    }
    let parsed_files: Vec<_> = parsed_files
        .into_iter()
        .filter(|(file, _)| {
            !test_module_roots
                .iter()
                .any(|root| *file == root || file.starts_with(root))
        })
        .collect();
    let lib = fsl_replay_src.join("lib.rs");
    let lib_ast =
        match arch_lint::workspace::shared_syntax_path(&lib) {
            Some(parsed) => parsed?,
            None => {
                let text = fs::read_to_string(&lib).map_err(|error| Error::io(&lib, error))?;
                std::rc::Rc::new(syn::parse_file(&text).map_err(|error| {
                    Error::new(Code::Usage, format!("{}: {error}", lib.display()))
                })?)
            }
        };
    // Resolve the facade's public `use` trees to their exact source crate,
    // module, and item. A name-only set accidentally treats an unrelated
    // lower-crate declaration with the same spelling as facade API.
    let mut facade_exports = std::collections::HashSet::new();
    let mut facade_globs = std::collections::HashSet::new();
    let root_aliases = module_aliases(&lib_ast.items, "fsl-replay", &[]);
    let mut facade_modules = std::collections::HashSet::new();
    for item in &lib_ast.items {
        match item {
            syn::Item::Use(use_item) if is_pub(&use_item.vis) => {
                add_public_use_exports(
                    use_item,
                    &root_aliases,
                    "fsl-replay",
                    &[],
                    &mut facade_exports,
                    &mut facade_globs,
                );
            }
            syn::Item::Mod(module) if module.ident == "spine" => {
                if is_pub(&module.vis) {
                    let module_path = vec!["spine".to_owned()];
                    facade_modules.insert(("fsl-replay".to_owned(), module_path.clone()));
                    if let Some((_, items)) = &module.content {
                        collect_inline_facade_exports(
                            items,
                            "fsl-replay",
                            &module_path,
                            &mut facade_exports,
                            &mut facade_globs,
                            &mut facade_modules,
                        );
                    }
                }
            }
            _ => {}
        }
    }
    loop {
        let mut changed = false;
        for (file, parsed) in &parsed_files {
            let Some((package, module_path)) = source_module(file, fsl_replay_src) else {
                continue;
            };
            if package != "fsl-replay"
                || !facade_modules.contains(&(package.clone(), module_path.clone()))
            {
                continue;
            }
            for item in &parsed.items {
                if let syn::Item::Mod(module) = item {
                    if is_pub(&module.vis) {
                        let mut child = module_path.clone();
                        child.push(module.ident.to_string());
                        changed |= facade_modules.insert((package.clone(), child));
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
    // Older facade layouts keep `spine` in a sibling source file instead of
    // declaring the public module inline. Its public use trees have the same
    // visibility as the nested module body above.
    for (file, parsed) in &parsed_files {
        let Some((package, module)) = source_module(file, fsl_replay_src) else {
            continue;
        };
        if package != "fsl-replay" || !facade_modules.contains(&(package.clone(), module.clone())) {
            continue;
        }
        let aliases = module_aliases(&parsed.items, &package, &module);
        for item in &parsed.items {
            if let syn::Item::Use(use_item) = item {
                if is_pub(&use_item.vis) {
                    add_public_use_exports(
                        use_item,
                        &aliases,
                        &package,
                        &module,
                        &mut facade_exports,
                        &mut facade_globs,
                    );
                }
            }
        }
    }
    let mut source_reexports: std::collections::HashMap<ExportKey, Vec<ExportKey>> =
        std::collections::HashMap::new();
    for (file, parsed) in &parsed_files {
        let Some((package, module)) = source_module(file, fsl_replay_src) else {
            continue;
        };
        let aliases = module_aliases(&parsed.items, &package, &module);
        for item in &parsed.items {
            let syn::Item::Use(use_item) = item else {
                continue;
            };
            if !is_pub(&use_item.vis) {
                continue;
            }
            for leaf in walk::use_leaves(&use_item.tree) {
                let prefix = leaf
                    .prefix
                    .iter()
                    .map(ToString::to_string)
                    .collect::<Vec<_>>();
                let Some((target_package, target_module)) =
                    source_target(&prefix, &aliases, &package, &module)
                else {
                    continue;
                };
                let (exported, target) = match leaf.kind {
                    UseLeafKind::Name(name) if name.ident != "self" => {
                        let name = name.ident.to_string();
                        (name.clone(), name)
                    }
                    UseLeafKind::Rename(rename) => {
                        (rename.rename.to_string(), rename.ident.to_string())
                    }
                    _ => continue,
                };
                source_reexports
                    .entry((package.clone(), module.clone(), exported))
                    .or_default()
                    .push((target_package.clone(), target_module.clone(), target));
            }
        }
    }
    let mut expanded_exports = facade_exports.clone();
    let mut pending_exports = facade_exports.iter().cloned().collect::<Vec<_>>();
    while let Some(export) = pending_exports.pop() {
        if let Some(targets) = source_reexports.get(&export) {
            for target in targets {
                if expanded_exports.insert(target.clone()) {
                    pending_exports.push(target.clone());
                }
            }
        }
    }
    facade_exports = expanded_exports;
    let is_exported = |package: &str, module: &[String], name: &str| {
        (package == "fsl-replay" && facade_modules.contains(&(package.to_owned(), module.to_vec())))
            || facade_exports.contains(&(package.to_owned(), module.to_vec(), name.to_owned()))
            || facade_globs
                .iter()
                .any(|(exported_package, exported_module)| {
                    exported_package == package && module.starts_with(exported_module.as_slice())
                })
    };
    let mut type_aliases = std::collections::HashSet::new();
    // FND-015/FND-020: a `type` alias (private or public), in any scanned
    // file, whose own definition names `fsl_eval` -- directly, or through
    // another such alias declared in the same or a different file -- is
    // itself an alias: a public item spelling only the alias's own name
    // (`type Q = fsl_eval::value::QualifiedName;` then `pub fn f() ->
    // Option<Q>`, however far apart the two are) still names `fsl_eval`
    // through it. Fixed point over every scanned file's own `type` items
    // together, since one alias may be defined in terms of another
    // declared in a different file. `use` names remain local to the file
    // that imports them; pooling those across recursively scanned modules
    // would mistake unrelated identifiers for `fsl_eval` aliases.
    loop {
        let mut changed = false;
        for (_, parsed) in &parsed_files {
            let mut aliases = type_aliases.clone();
            aliases.extend(use_aliases(&parsed.items));
            for item in &parsed.items {
                if let syn::Item::Type(type_item) = item {
                    let name = type_item.ident.to_string();
                    if type_aliases.contains(&name) {
                        continue;
                    }
                    if names_fsl_eval(&aliases, |finder| finder.visit_type(&type_item.ty)) {
                        type_aliases.insert(name);
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
    let mut findings = Vec::new();
    for (file, parsed) in &parsed_files {
        let Some((source_package, source_path)) = source_module(file, fsl_replay_src) else {
            continue;
        };
        let mut aliases = type_aliases.clone();
        aliases.extend(use_aliases(&parsed.items));
        for item in &parsed.items {
            // `mod tests { ... }` is test-only code, not part of the shipped
            // public surface, even where a stray `pub` appears inside it.
            if let syn::Item::Mod(module) = item {
                if module.ident == "tests" {
                    continue;
                }
            }
            // FND-001: an inherent `impl` block's own `pub fn` methods are a
            // real public surface (`impl Selected { pub fn f(...) }`); a
            // trait impl's methods carry no `pub` of their own (visibility
            // is the trait's), so only an explicitly `pub` method here is in
            // scope.
            if let syn::Item::Impl(item_impl) = item {
                let owner = match &*item_impl.self_ty {
                    syn::Type::Path(path) => path
                        .path
                        .segments
                        .last()
                        .map(|segment| segment.ident.to_string())
                        .unwrap_or_default(),
                    _ => String::new(),
                };
                if !is_exported(&source_package, &source_path, &owner) {
                    continue;
                }
                for impl_item in &item_impl.items {
                    if let syn::ImplItem::Fn(method) = impl_item {
                        if is_pub(&method.vis)
                            && names_fsl_eval(&aliases, |finder| {
                                finder.visit_signature(&method.sig)
                            })
                        {
                            findings.push(format!(
                                "{}: impl fn {}",
                                file.display(),
                                method.sig.ident
                            ));
                        }
                    }
                }
                continue;
            }
            let Some(visibility) = item_visibility(item) else {
                continue;
            };
            if !is_pub(visibility) {
                continue;
            }
            let is_exposed = match item {
                syn::Item::Use(use_item) => walk::use_leaves(&use_item.tree).iter().any(|leaf| {
                    let name = match leaf.kind {
                        UseLeafKind::Name(name) => name.ident.to_string(),
                        UseLeafKind::Rename(rename) => rename.rename.to_string(),
                        UseLeafKind::Glob(_) => return false,
                    };
                    is_exported(&source_package, &source_path, &name)
                }),
                _ => item_name(item)
                    .and_then(|name| name.split_whitespace().last().map(str::to_owned))
                    .is_some_and(|name| is_exported(&source_package, &source_path, &name)),
            };
            if !is_exposed {
                continue;
            }
            let violated = match item {
                syn::Item::Fn(function) => {
                    names_fsl_eval(&aliases, |finder| finder.visit_signature(&function.sig))
                }
                syn::Item::Struct(item) => {
                    item.fields.iter().any(|field| {
                        is_pub(&field.vis)
                            && names_fsl_eval(&aliases, |finder| finder.visit_type(&field.ty))
                    }) || names_fsl_eval(&aliases, |finder| finder.visit_generics(&item.generics))
                }
                syn::Item::Union(item) => {
                    item.fields.named.iter().any(|field| {
                        is_pub(&field.vis)
                            && names_fsl_eval(&aliases, |finder| finder.visit_type(&field.ty))
                    }) || names_fsl_eval(&aliases, |finder| finder.visit_generics(&item.generics))
                }
                syn::Item::Enum(item) => {
                    item.variants.iter().any(|variant| {
                        variant.fields.iter().any(|field| {
                            names_fsl_eval(&aliases, |finder| finder.visit_type(&field.ty))
                        })
                    }) || names_fsl_eval(&aliases, |finder| finder.visit_generics(&item.generics))
                }
                syn::Item::Const(item) => {
                    names_fsl_eval(&aliases, |finder| finder.visit_type(&item.ty))
                }
                syn::Item::Static(item) => {
                    names_fsl_eval(&aliases, |finder| finder.visit_type(&item.ty))
                }
                _ => names_fsl_eval(&aliases, |finder| finder.visit_item(item)),
            };
            if violated {
                if let Some(name) = item_name(item) {
                    findings.push(format!("{}: {name}", file.display()));
                }
            }
        }
    }
    // Every `pub use` at the crate root that re-exports something from
    // `spine` -- the module's own re-export, not merely an item defined
    // inside `spine.rs`/`spine/*.rs` (already covered by the loop above).
    let mut lib_aliases = type_aliases;
    lib_aliases.extend(use_aliases(&lib_ast.items));
    for item in &lib_ast.items {
        if let syn::Item::Use(use_item) = item {
            if is_pub(&use_item.vis) && use_item_names_fsl_eval(use_item, &lib_aliases) {
                findings.push(format!(
                    "{}: re-export names a fsl_eval path",
                    lib.display()
                ));
            }
        }
        if let syn::Item::Mod(module) = item {
            if module.ident == "spine" {
                if let Some((_, items)) = &module.content {
                    let mut aliases = lib_aliases.clone();
                    aliases.extend(use_aliases(items));
                    for item in items {
                        if let syn::Item::Use(use_item) = item {
                            if is_pub(&use_item.vis) && use_item_names_fsl_eval(use_item, &aliases)
                            {
                                findings.push(format!(
                                    "{}: re-export names a fsl_eval path",
                                    lib.display()
                                ));
                            }
                        }
                    }
                }
            }
        }
    }
    Ok(findings)
}

/// The `pub`/private visibility of an item this check inspects, or `None`
/// for an item kind it does not classify (always treated as not public).
fn item_visibility(item: &syn::Item) -> Option<&syn::Visibility> {
    Some(match item {
        syn::Item::Fn(item) => &item.vis,
        syn::Item::Struct(item) => &item.vis,
        syn::Item::Enum(item) => &item.vis,
        syn::Item::Type(item) => &item.vis,
        syn::Item::Const(item) => &item.vis,
        syn::Item::Static(item) => &item.vis,
        syn::Item::Trait(item) => &item.vis,
        syn::Item::Use(item) => &item.vis,
        _ => return None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;
    use std::fs;

    fn write(root: &Path, relative: &str, contents: &str) {
        let path = root.join(relative);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, contents).unwrap();
    }

    /// Every `Role::Fsl` scan root now has to exist: a
    /// missing one is an error, not a silently skipped tree. Tests that
    /// exercise `Role::Fsl` rules but are not themselves about a missing
    /// root (every one below except tc_arch_lint_api_surface_015/019, which
    /// test exactly that) call this first so the extracted-crate roots they
    /// don't care about are present, but empty.
    fn ensure_fsl_roots(root: &Path) {
        for relative in [
            "src",
            "fsl-foundation/src",
            "fsl-cst/src",
            "fsl-source/src",
            "fsl-forms/src",
            "fsl-semantics/src",
            "fsl-semantics-library/src",
            "fsl-semantics-check/src",
            "fsl-package/src",
            "fsl-eval/src",
            "fsl-route/src",
            "fsl-replay/src",
            "fsl-replay-base/src",
            "fsl-replay-spine/src",
            "fsl-replay-certificate-check/src",
            "fsl-replay-engine/src",
            "fsl-replay-clause/src",
            "fsl-replay-settle/src",
            "fsl-replay-outcome/src",
            "fsl-replay-planner/src",
            "fsl-analyze/src",
        ] {
            fs::create_dir_all(root.join(relative)).unwrap();
        }
    }

    /// T12-G, the one shipped-code rule: the vehicle for the scanner's own
    /// tests (allowed prefix `check` of `fsl-semantics-check`).
    fn t12g() -> &'static Rule {
        RULES.iter().find(|rule| rule.id == "T12-G").unwrap()
    }

    fn t12h() -> &'static Rule {
        RULES.iter().find(|rule| rule.id == "T12-H").unwrap()
    }

    /// Violations of T12-H as (file relative to `root`, line, module).
    fn t12h_found(root: &Path) -> Vec<(String, usize, String)> {
        let outcome = evaluate(t12h(), root, Some(root)).unwrap();
        assert_eq!(outcome.status, RuleStatus::Live);
        let mut found: Vec<_> = outcome
            .violations
            .iter()
            .map(|site| {
                let file = site.file.strip_prefix(root).unwrap();
                (file.display().to_string(), site.line, site.module.clone())
            })
            .collect();
        found.sort();
        found
    }

    /// One checked-term constructor reference, outside any allow-list.
    const CONSTRUCT: &str = "fn f() {\n    let _ = filament_checked::construct::term(p);\n}\n";

    /// tc_arch_lint_api_surface_001: module-path mapping matches Rust's own
    /// `mod.rs`/`foo.rs` convention and the crate-root special case.
    #[trace("TC-157")]
    #[test]
    fn tc_arch_lint_api_surface_001_module_path_mapping() {
        assert_eq!(
            module_path_of(Path::new("value/semantic_node.rs")),
            "value::semantic_node"
        );
        assert_eq!(
            module_path_of(Path::new("value/expression/mod.rs")),
            "value::expression"
        );
        assert_eq!(module_path_of(Path::new("lib.rs")), "");
        assert_eq!(module_path_of(Path::new("main.rs")), "");
    }

    /// tc_arch_lint_api_surface_002: a rule whose `requires_path` marker is
    /// absent is reported `Pending`, naming the missing path in its reason --
    /// not a silent pass with zero violations indistinguishable from
    /// "checked and clean", and not an assertion that only compares the
    /// reason against itself (#249 review, MEDIUM-6: the old version of this
    /// test could not fail no matter what `pending_reason` said).
    #[trace("TC-157", "FR-060-AC-1")]
    #[test]
    fn tc_arch_lint_api_surface_002_missing_symbol_is_pending_not_vacuous_pass() {
        let dir = tempfile::tempdir().unwrap();
        write(dir.path(), "src/lib.rs", "pub mod value;\n");
        let rule = &RULES[0]; // T12-A: requires fsl-replay/src/lib.rs, absent here.
        let outcome = evaluate(rule, dir.path(), None).unwrap();
        assert_eq!(outcome.rule_id, rule.id);
        match &outcome.status {
            RuleStatus::Pending(reason) => assert!(
                reason.contains("fsl-replay/src/lib.rs"),
                "pending reason must name the missing path, got: {reason}"
            ),
            other => panic!("expected Pending, got {other:?}"),
        }
        assert!(outcome.passed());
        assert!(outcome.violations.is_empty());
    }

    /// tc_arch_lint_api_surface_003 (negative control): a constructor
    /// reference from a module outside the allowed list is reported as a
    /// violation, naming the file, line and function.
    #[trace("TC-157", "FR-060-AC-3")]
    #[test]
    fn tc_arch_lint_api_surface_003_disallowed_caller_is_a_violation() {
        let dir = tempfile::tempdir().unwrap();
        ensure_fsl_roots(dir.path());
        write(
            dir.path(),
            "fsl-semantics-library/src/library/mod.rs",
            CONSTRUCT,
        );
        let outcome = evaluate(t12g(), dir.path(), Some(dir.path())).unwrap();
        assert_eq!(outcome.status, RuleStatus::Live);
        assert_eq!(outcome.violations.len(), 1);
        assert_eq!(outcome.violations[0].module, "library");
        assert_eq!(outcome.violations[0].line, 2);
        assert_eq!(outcome.violations[0].function, "f");
        assert!(!outcome.passed());
    }

    /// tc_arch_lint_api_surface_004: a reference from an allowed caller
    /// module is not reported.
    #[trace("TC-157", "FR-060-AC-2")]
    #[test]
    fn tc_arch_lint_api_surface_004_allowed_caller_is_not_a_violation() {
        let dir = tempfile::tempdir().unwrap();
        ensure_fsl_roots(dir.path());
        write(
            dir.path(),
            "fsl-semantics-check/src/check/normalize.rs",
            CONSTRUCT,
        );
        let outcome = evaluate(t12g(), dir.path(), Some(dir.path())).unwrap();
        assert_eq!(outcome.status, RuleStatus::Live);
        assert!(outcome.violations.is_empty(), "{:?}", outcome.violations);
        assert!(outcome.passed());
    }

    /// tc_arch_lint_api_surface_005 (negative control): a reference from a
    /// sibling module that merely starts with the same prefix text
    /// (`check_query`, not `check::...`) is still a violation -- prefix
    /// matching is by path segment, not by string prefix.
    #[trace("TC-157", "FR-060-AC-3")]
    #[test]
    fn tc_arch_lint_api_surface_005_segment_boundary_not_string_prefix() {
        let dir = tempfile::tempdir().unwrap();
        ensure_fsl_roots(dir.path());
        write(
            dir.path(),
            "fsl-semantics-check/src/check_query.rs",
            CONSTRUCT,
        );
        let outcome = evaluate(t12g(), dir.path(), Some(dir.path())).unwrap();
        assert_eq!(outcome.violations.len(), 1);
        assert_eq!(outcome.violations[0].module, "check_query");
    }

    /// tc_arch_lint_api_surface_022: a file declared out of line as
    /// `#[cfg(test)] mod tests;`, and a module under it, is test-only, so
    /// its references are excluded like any other `#[cfg(test)]` item. The
    /// same declaration without `#[cfg(test)]` is shipped code, and its
    /// reference is a violation (negative control).
    #[trace("TC-157", "FR-060-AC-3")]
    #[test]
    fn tc_arch_lint_api_surface_022_cfg_test_mod_declaration_excludes_its_file() {
        let dir = tempfile::tempdir().unwrap();
        ensure_fsl_roots(dir.path());
        write(
            dir.path(),
            "src/value/widget.rs",
            "#[cfg(test)]\nmod tests;\nmod shipped;\n",
        );
        write(dir.path(), "src/value/widget/tests.rs", "mod nested;\n");
        write(dir.path(), "src/value/widget/tests/nested.rs", CONSTRUCT);
        write(dir.path(), "src/value/widget/shipped.rs", CONSTRUCT);
        let outcome = evaluate(t12g(), dir.path(), Some(dir.path())).unwrap();
        assert_eq!(outcome.violations.len(), 1, "{:?}", outcome.violations);
        assert_eq!(outcome.violations[0].module, "value::widget::shipped");
        assert!(!outcome.passed());
    }

    /// FR-060-AC-10: a test-only out-of-line module with an explicit path
    /// excludes the physical file and its child module directory.
    #[trace("TC-157", "FR-060-AC-10")]
    #[test]
    fn tc_arch_lint_api_surface_023_cfg_test_path_mod_excludes_its_file() {
        let dir = tempfile::tempdir().unwrap();
        let parent = dir.path().join("src/value/widget.rs");
        let test_file = dir.path().join("src/value/custom_cases.rs");
        write(
            dir.path(),
            "src/value/widget.rs",
            "#[cfg(test)]\n#[path = \"custom_cases.rs\"]\nmod tests;\n",
        );
        write(dir.path(), "src/value/custom_cases.rs", CONSTRUCT);
        write(dir.path(), "src/value/custom_cases/nested.rs", CONSTRUCT);
        let modules = vec![
            (parent, "value::widget".to_owned()),
            (test_file.clone(), "value::custom_cases".to_owned()),
        ];
        let excluded = cfg_test_module_path_roots(&modules).unwrap();
        assert!(excluded.contains(&test_file));
        assert!(excluded.contains(&test_file.with_extension("")));
    }

    /// FR-060-AC-10: a parent-relative explicit test-module path is normalized
    /// before matching it against the source files discovered by the walk.
    #[trace("TC-157", "FR-060-AC-10")]
    #[test]
    fn tc_arch_lint_api_surface_024_cfg_test_parent_path_mod_excludes_its_file() {
        let dir = tempfile::tempdir().unwrap();
        let parent = dir.path().join("src/value/widget.rs");
        let test_file = dir.path().join("src/shared.rs");
        write(
            dir.path(),
            "src/value/widget.rs",
            "#[cfg(test)]\n#[path = \"../shared.rs\"]\nmod tests;\n",
        );
        write(dir.path(), "src/shared.rs", CONSTRUCT);
        let modules = vec![
            (parent, "value::widget".to_owned()),
            (test_file.clone(), "shared".to_owned()),
        ];
        let excluded = cfg_test_module_path_roots(&modules).unwrap();
        assert!(excluded.contains(&test_file), "{excluded:?}");
    }

    /// tc_arch_lint_api_surface_008 (negative control, #249 review HIGH-2): a
    /// CG-shaped consumer tree, given as T12-A's `--cg` scan root, that calls
    /// the `fsl-replay` facade from a disallowed module is a real, failing
    /// violation -- T12-A must scan the CG tree, not the FSL tree, once its
    /// `requires_path` gate (FSL's own `fsl-replay/src/lib.rs`) is
    /// satisfied.
    #[trace("TC-157", "FR-060-AC-3")]
    #[test]
    fn tc_arch_lint_api_surface_008_consumer_tree_violation_is_caught() {
        let fsl_dir = tempfile::tempdir().unwrap();
        write(fsl_dir.path(), "fsl-replay/src/lib.rs", "pub fn run() {}\n");
        let cg_dir = tempfile::tempdir().unwrap();
        write(
            cg_dir.path(),
            "src/oracle.rs",
            "fn f() {\n    fsl_replay::run();\n}\n",
        );
        let rule = &RULES[0]; // T12-A
        let outcome = evaluate(rule, fsl_dir.path(), Some(cg_dir.path())).unwrap();
        assert_eq!(outcome.status, RuleStatus::Live);
        assert_eq!(outcome.violations.len(), 1);
        assert_eq!(outcome.violations[0].module, "oracle");
        assert!(!outcome.passed());
    }

    /// tc_arch_lint_api_surface_009: a rule whose target exists but whose
    /// role's tree was not supplied reports `NeedsRoot` naming that role, and
    /// does not pass -- `Pending` is reserved for a target that does not
    /// exist yet, never for "no one told this tool where to look."
    #[trace("TC-157", "FR-060-AC-1")]
    #[test]
    fn tc_arch_lint_api_surface_009_live_rule_with_no_scan_root_needs_root() {
        let fsl_dir = tempfile::tempdir().unwrap();
        write(fsl_dir.path(), "fsl-replay/src/lib.rs", "pub fn run() {}\n");
        let rule = &RULES[0]; // T12-A: live (fsl-replay/src/lib.rs exists).
        let outcome = evaluate(rule, fsl_dir.path(), None).unwrap();
        assert_eq!(outcome.status, RuleStatus::NeedsRoot(Role::Cg));
        assert!(outcome.violations.is_empty());
        assert!(!outcome.passed());
    }

    /// tc_arch_lint_api_surface_020 (negative control): a CG call spelled
    /// `filament_spec_language::replay::` is a T12-A violation even from the
    /// allowed `replay` module -- the root crate has no `replay` module, so
    /// that spelling can never be a pass.
    #[trace("TC-157", "FR-060-AC-3")]
    #[test]
    fn tc_arch_lint_api_surface_020_root_crate_replay_path_is_a_violation() {
        let fsl_dir = tempfile::tempdir().unwrap();
        write(fsl_dir.path(), "fsl-replay/src/lib.rs", "pub fn run() {}\n");
        let cg_dir = tempfile::tempdir().unwrap();
        write(
            cg_dir.path(),
            "src/replay.rs",
            "fn f() {\n    filament_spec_language::replay::run();\n    fsl_replay::run();\n}\n",
        );
        let rule = &RULES[0]; // T12-A
        let outcome = evaluate(rule, fsl_dir.path(), Some(cg_dir.path())).unwrap();
        assert_eq!(outcome.status, RuleStatus::Live);
        assert_eq!(outcome.violations.len(), 1, "{:?}", outcome.violations);
        assert_eq!(outcome.violations[0].module, "replay");
        assert_eq!(outcome.violations[0].line, 2);
        assert!(!outcome.passed());
    }

    /// tc_arch_lint_api_surface_025 (negative control): every
    /// spelling that reaches `fsl_replay::spine` is a T12-A violation, even
    /// from the allowed `replay` module -- a direct path, `use ...::spine;`
    /// then `spine::compile`, a `spine::compile` leaf inside a use group, a
    /// renamed import, a crate alias, a glob import and a path inside a
    /// macro -- while `fsl_replay::replay` passes.
    #[trace("TC-157", "FR-060-AC-3")]
    #[test]
    fn tc_arch_lint_api_surface_025_spine_compile_is_not_the_facade() {
        let fsl_dir = tempfile::tempdir().unwrap();
        write(fsl_dir.path(), "fsl-replay/src/lib.rs", "pub fn run() {}\n");
        let cases: [(&str, usize); 7] = [
            ("fn f() {\n    fsl_replay::spine::compile(a, b, c, d, e);\n}\n", 2),
            ("use fsl_replay::spine;\nfn f() {\n    spine::compile(a, b, c, d, e);\n}\n", 1),
            ("use fsl_replay::{replay, spine::compile};\nfn f() {\n    compile(a, b, c, d, e);\n}\n", 1),
            ("use fsl_replay::spine as s;\nfn f() {\n    s::compile(a, b, c, d, e);\n}\n", 1),
            ("use fsl_replay as q;\nfn f() {\n    q::spine::compile(a, b, c, d, e);\n}\n", 3),
            ("use fsl_replay::*;\nfn f() {\n    spine::compile(a, b, c, d, e);\n}\n", 1),
            ("fn f() {\n    let _ = format!(\"{:?}\", fsl_replay::spine::compile(a));\n}\n", 2),
        ];
        for (source, line) in cases {
            let cg_dir = tempfile::tempdir().unwrap();
            write(cg_dir.path(), "src/replay.rs", source);
            let outcome = evaluate(&RULES[0], fsl_dir.path(), Some(cg_dir.path())).unwrap();
            assert_eq!(outcome.status, RuleStatus::Live);
            let lines: Vec<usize> = outcome.violations.iter().map(|site| site.line).collect();
            assert_eq!(lines, [line], "{source}");
            assert!(!outcome.passed(), "{source}");
        }
        let cg_dir = tempfile::tempdir().unwrap();
        write(
            cg_dir.path(),
            "src/replay.rs",
            "use fsl_replay::{replay, ReplayRefusal};\nfn f() {\n    fsl_replay::replay(w);\n}\n",
        );
        let outcome = evaluate(&RULES[0], fsl_dir.path(), Some(cg_dir.path())).unwrap();
        assert!(outcome.passed(), "{:?}", outcome.violations);
    }

    /// tc_arch_lint_api_surface_010 (negative control, #249 review round 2
    /// H-1): a `--fsl` root whose manifest is not filament-spec-language's own
    /// is rejected before any rule is evaluated -- previously this reached
    /// a rule's `Pending` branch and exited 0 with an FSL-specific
    /// reason describing a tree it never scanned.
    #[trace("TC-157", "FR-060-AC-1")]
    #[test]
    fn tc_arch_lint_api_surface_010_non_fsl_root_is_rejected() {
        let dir = tempfile::tempdir().unwrap();
        write(
            dir.path(),
            "Cargo.toml",
            "[package]\nname = \"filament-contract-runtime\"\nversion = \"0.1.0\"\n",
        );
        write(
            dir.path(),
            "src/exact/node.rs",
            "pub struct NodeKey([u8; 32]);\n",
        );
        let error = assert_is_fsl_root(dir.path()).unwrap_err();
        assert!(
            error
                .to_string()
                .contains("is not a filament-spec-language checkout"),
            "{error}"
        );
    }

    /// tc_arch_lint_api_surface_011: a `--fsl` root whose manifest really is
    /// filament-spec-language's own is accepted.
    #[trace("TC-157", "FR-060-AC-1")]
    #[test]
    fn tc_arch_lint_api_surface_011_fsl_root_is_accepted() {
        let dir = tempfile::tempdir().unwrap();
        write(
            dir.path(),
            "Cargo.toml",
            "[package]\nname = \"filament-spec-language\"\nversion = \"0.2.0\"\n",
        );
        assert_is_fsl_root(dir.path()).unwrap();
    }

    /// tc_arch_lint_api_surface_014 (ADR-011 §7.3 X-2): a `Role::Fsl` rule
    /// scans `fsl-foundation/src/` too, not only the root crate's own
    /// `src/` -- the extracted layer-F crate is as much "FSL's own tree" as
    /// the root crate.
    #[trace("TC-157", "FR-060-AC-3")]
    #[test]
    fn tc_arch_lint_api_surface_014_fsl_foundation_crate_is_scanned() {
        let dir = tempfile::tempdir().unwrap();
        ensure_fsl_roots(dir.path());
        write(dir.path(), "fsl-foundation/src/digest.rs", CONSTRUCT);
        let outcome = evaluate(t12g(), dir.path(), Some(dir.path())).unwrap();
        assert_eq!(outcome.status, RuleStatus::Live);
        assert_eq!(outcome.violations.len(), 1);
        assert_eq!(outcome.violations[0].module, "digest");
        assert!(!outcome.passed());
    }

    /// tc_arch_lint_api_surface_015: a checkout with no
    /// `fsl-foundation/` directory at all is an error, the same as the root
    /// crate's own `src/` being absent (tc_arch_lint_api_surface_009). Every
    /// listed root is required precisely so a crate rename or move this
    /// scanner's own root list has not caught up with fails loudly instead
    /// of silently scanning nothing there.
    #[trace("TC-157", "FR-060-AC-2")]
    #[test]
    fn tc_arch_lint_api_surface_015_missing_fsl_foundation_crate_is_an_error() {
        let dir = tempfile::tempdir().unwrap();
        fs::create_dir_all(dir.path().join("src")).unwrap();
        write(
            dir.path(),
            "fsl-semantics-library/src/library/mod.rs",
            CONSTRUCT,
        );
        let error = evaluate(t12g(), dir.path(), Some(dir.path())).unwrap_err();
        assert!(error.to_string().contains("fsl-foundation/src"), "{error}");
    }

    /// tc_arch_lint_api_surface_016 (ADR-011 §7.3 X-3): a `Role::Fsl` rule
    /// scans `fsl-cst/src/` too, the same way tc_arch_lint_api_surface_014
    /// covers `fsl-foundation/src/`.
    #[trace("TC-157", "FR-060-AC-3")]
    #[test]
    fn tc_arch_lint_api_surface_016_fsl_cst_crate_is_scanned() {
        let dir = tempfile::tempdir().unwrap();
        ensure_fsl_roots(dir.path());
        write(dir.path(), "fsl-cst/src/token.rs", CONSTRUCT);
        let outcome = evaluate(t12g(), dir.path(), Some(dir.path())).unwrap();
        assert_eq!(outcome.status, RuleStatus::Live);
        assert_eq!(outcome.violations.len(), 1);
        assert_eq!(outcome.violations[0].module, "token");
        assert!(!outcome.passed());
    }

    /// tc_arch_lint_api_surface_017 (R-1, review-335-v2): a constructor
    /// passed as a value (`.map(filament_checked::construct::term)`) is caught
    /// the same as an ordinary call from a disallowed module. Both spellings
    /// are planted in the same disallowed module to prove neither is missed.
    #[trace("TC-157", "FR-060-AC-3")]
    #[test]
    fn tc_arch_lint_api_surface_017_path_form_call_is_a_violation() {
        let dir = tempfile::tempdir().unwrap();
        ensure_fsl_roots(dir.path());
        write(
            dir.path(),
            "src/value/reference.rs",
            "fn f() {\n    filament_checked::construct::term(p);\n}\n\
             fn g(x: Option<u8>) -> Option<u8> {\n    x.map(filament_checked::construct::term)\n}\n",
        );
        let outcome = evaluate(t12g(), dir.path(), Some(dir.path())).unwrap();
        assert_eq!(outcome.status, RuleStatus::Live);
        assert_eq!(outcome.violations.len(), 2, "{:?}", outcome.violations);
        assert_eq!(outcome.violations[0].module, "value::reference");
        assert_eq!(outcome.violations[0].line, 2);
        assert_eq!(outcome.violations[1].module, "value::reference");
        assert_eq!(outcome.violations[1].line, 5);
        assert!(!outcome.passed());
    }

    /// tc_arch_lint_api_surface_018 (ADR-011 §7.3 X-10, X-4,
    /// X-5, X-6, X-9): a `Role::Fsl` rule
    /// scans the nine replay-family roots, `fsl-source/src/`, `fsl-forms/src/`,
    /// `fsl-semantics/src/` and `fsl-route/src/` too, the same way tc_arch_lint_api_surface_014/016
    /// cover `fsl-foundation/src/` and `fsl-cst/src/`. Each crate gets its
    /// own checkout so one crate's violation cannot stand in for the other's.
    #[trace("TC-157", "FR-060-AC-3")]
    #[test]
    fn tc_arch_lint_api_surface_018_fsl_replay_and_fsl_source_crates_are_scanned() {
        for (file, module) in [
            ("fsl-replay/src/execute.rs", "execute"),
            ("fsl-replay-base/src/identity.rs", "identity"),
            ("fsl-replay-engine/src/application.rs", "application"),
            ("fsl-replay-certificate-check/src/check.rs", "check"),
            ("fsl-replay-engine/src/execute.rs", "execute"),
            ("fsl-replay-clause/src/clause.rs", "clause"),
            ("fsl-replay-settle/src/settle.rs", "settle"),
            ("fsl-replay-outcome/src/outcome.rs", "outcome"),
            ("fsl-replay-planner/src/planner.rs", "planner"),
            ("fsl-source/src/preflight.rs", "preflight"),
            ("fsl-forms/src/dispatch.rs", "dispatch"),
            (
                "fsl-semantics-library/src/library/identity.rs",
                "library::identity",
            ),
            ("fsl-route/src/lib.rs", ""),
        ] {
            let dir = tempfile::tempdir().unwrap();
            ensure_fsl_roots(dir.path());
            write(dir.path(), file, CONSTRUCT);
            let outcome = evaluate(t12g(), dir.path(), Some(dir.path())).unwrap();
            assert_eq!(outcome.status, RuleStatus::Live, "{file}");
            assert_eq!(outcome.violations.len(), 1, "{file}");
            assert_eq!(outcome.violations[0].module, module, "{file}");
            // The module path alone does not name the crate (`fsl-route`'s
            // `lib.rs` and the root crate's are both `""`), so the file is
            // checked too.
            assert!(
                outcome.violations[0].file.ends_with(file),
                "{file}: {:?}",
                outcome.violations[0].file
            );
            assert!(!outcome.passed(), "{file}");
        }
    }

    /// tc_arch_lint_api_surface_019: a checkout missing any listed crate
    /// root is an error, the same as tc_arch_lint_api_surface_015 for
    /// `fsl-foundation/`. Every listed root is required precisely so a crate
    /// rename or move this scanner's root list has not caught up with fails
    /// loudly instead of silently scanning nothing there.
    #[trace("TC-157", "FR-060-AC-2")]
    #[test]
    fn tc_arch_lint_api_surface_019_missing_fsl_replay_or_fsl_source_crate_is_an_error() {
        for missing in [
            "fsl-replay/src",
            "fsl-replay-base/src",
            "fsl-replay-spine/src",
            "fsl-replay-certificate-check/src",
            "fsl-replay-engine/src",
            "fsl-replay-clause/src",
            "fsl-replay-settle/src",
            "fsl-replay-outcome/src",
            "fsl-replay-planner/src",
            "fsl-analyze/src",
            "fsl-source/src",
            "fsl-forms/src",
            "fsl-package/src",
            "fsl-eval/src",
            "fsl-route/src",
            "fsl-semantics/src",
            "fsl-semantics-check/src",
        ] {
            let dir = tempfile::tempdir().unwrap();
            ensure_fsl_roots(dir.path());
            fs::remove_dir_all(dir.path().join(missing)).unwrap();
            write(dir.path(), "src/value/enumeration.rs", CONSTRUCT);
            let error = evaluate(t12g(), dir.path(), Some(dir.path())).unwrap_err();
            assert!(error.to_string().contains(missing), "{missing}: {error}");
        }
    }

    // -------------------------------------------------------------------
    // FR-060 shipped-code scan: comment/string exclusion and the
    // token-level patterns (TC-157 step 7).
    // -------------------------------------------------------------------

    /// TC-157 step 7: a `"/*"` inside a string literal does not open a block
    /// comment -- the scan matches tokens, so the real reference after it is
    /// still reported.
    #[trace("TC-157", "FR-060-AC-4")]
    #[test]
    fn tc_157_block_comment_opener_in_a_string_does_not_hide_a_later_mint() {
        let dir = tempfile::tempdir().unwrap();
        ensure_fsl_roots(dir.path());
        write(
            dir.path(),
            "fsl-semantics-library/src/library/mod.rs",
            "fn glob() -> &'static str {\n    \"src/*.rs\"\n}\n\
             fn a_new_function() {\n    filament_checked::construct::term(p);\n}\n",
        );
        let outcome = evaluate(t12g(), dir.path(), Some(dir.path())).unwrap();
        assert_eq!(outcome.violations.len(), 1, "{:?}", outcome.violations);
        assert_eq!(outcome.violations[0].line, 5);
        assert_eq!(outcome.violations[0].function, "a_new_function");
        assert!(!outcome.passed());
    }

    /// TC-157 step 7: a reference split across lines is still found,
    /// reported at the line the path starts on.
    #[trace("TC-157", "FR-060-AC-4")]
    #[test]
    fn tc_157_call_split_across_lines_fails() {
        let dir = tempfile::tempdir().unwrap();
        ensure_fsl_roots(dir.path());
        write(
            dir.path(),
            "fsl-semantics-library/src/library/mod.rs",
            "fn f() {\n    filament_checked\n        ::\n        construct\n        ::\n        term\n        (p);\n}\n",
        );
        let outcome = evaluate(t12g(), dir.path(), Some(dir.path())).unwrap();
        assert_eq!(outcome.violations.len(), 1, "{:?}", outcome.violations);
        assert_eq!(outcome.violations[0].line, 2);
        assert!(!outcome.passed());
    }

    /// tc_arch_lint_api_surface_029 (T12-G, FR-400-AC-3): a `filament_checked::construct`
    /// path from `fsl-eval`, `fsl-package` or `fsl-semantics`' `model` fails,
    /// naming file, line and module; `check` and
    /// `value::definition` pass; `library` fails.
    #[trace("TC-157", "FR-060-AC-2", "FR-400-AC-3")]
    #[test]
    fn tc_arch_lint_api_surface_029_construct_outside_the_checker_is_a_violation() {
        let dir = tempfile::tempdir().unwrap();
        ensure_fsl_roots(dir.path());
        let call =
            "fn f() {\n    let _ = filament_checked::construct::admitted_integer_division(p);\n}\n";
        write(dir.path(), "fsl-eval/src/run.rs", call);
        write(dir.path(), "fsl-package/src/emit.rs", call);
        write(dir.path(), "fsl-semantics/src/model/key.rs", call);
        write(
            dir.path(),
            "fsl-semantics-check/src/check/deep/node.rs",
            call,
        );
        write(dir.path(), "fsl-semantics-library/src/library/mod.rs", call);
        write(dir.path(), "fsl-semantics/src/value/definition.rs", call);
        write(dir.path(), "fsl-semantics/src/value/other.rs", call);
        write(
            dir.path(),
            "fsl-semantics/src/model/test_only.rs",
            "#[cfg(test)]\nmod tests {\n    fn f() { filament_checked::construct::x(); }\n}\n",
        );
        let rule = RULES.iter().find(|rule| rule.id == "T12-G").unwrap();
        let outcome = evaluate(rule, dir.path(), Some(dir.path())).unwrap();
        assert_eq!(outcome.status, RuleStatus::Live);
        let mut found: Vec<(String, usize, String)> = outcome
            .violations
            .iter()
            .map(|site| {
                let file = site.file.strip_prefix(dir.path()).unwrap();
                (file.display().to_string(), site.line, site.module.clone())
            })
            .collect();
        found.sort();
        assert_eq!(
            found,
            vec![
                ("fsl-eval/src/run.rs".to_owned(), 2, "run".to_owned()),
                ("fsl-package/src/emit.rs".to_owned(), 2, "emit".to_owned()),
                (
                    "fsl-semantics-library/src/library/mod.rs".to_owned(),
                    2,
                    "library".to_owned()
                ),
                (
                    "fsl-semantics/src/model/key.rs".to_owned(),
                    2,
                    "model::key".to_owned()
                ),
                (
                    "fsl-semantics/src/value/other.rs".to_owned(),
                    2,
                    "value::other".to_owned()
                ),
            ],
            "{:?}",
            outcome.violations
        );
        assert!(!outcome.passed());
    }

    /// tc_arch_lint_api_surface_031 (T12-G, FR-400-AC-3): a crate alias, a
    /// nested use tree and a glob import of the `construct` module count as
    /// references, and `value::definition` may reference only its own
    /// constructor.
    #[trace("TC-157", "FR-060-AC-2", "FR-400-AC-3")]
    #[test]
    fn tc_arch_lint_api_surface_031_construct_is_found_through_alias_group_and_glob() {
        let dir = tempfile::tempdir().unwrap();
        ensure_fsl_roots(dir.path());
        let spellings = [
            (
                "fsl-eval/src/alias.rs",
                "use filament_checked as qc;\nfn f() { let _ = qc::construct::admitted_integer_division(p); }\n",
            ),
            (
                "fsl-eval/src/group.rs",
                "use filament_checked::{construct::admitted_integer_division, key::DeclarationKey};\n",
            ),
            ("fsl-eval/src/glob.rs", "use filament_checked::construct::*;\n"),
            ("fsl-eval/src/module.rs", "use filament_checked::construct;\n"),
            (
                "fsl-eval/src/rename.rs",
                "use filament_checked::construct::admitted_integer_division as admit;\n",
            ),
            (
                "fsl-eval/src/macro_arg.rs",
                "fn f() { m!(filament_checked::construct::admitted_integer_division(p)); }\n",
            ),
            (
                "fsl-semantics-library/src/library/mod.rs",
                "use filament_checked::construct::admitted_integer_division;\n",
            ),
            (
                "fsl-semantics/src/value/definition.rs",
                "use filament_checked::construct::package_id;\n",
            ),
            (
                "fsl-semantics-check/src/check/mod.rs",
                "use filament_checked as qc;\nuse qc::construct::*;\nuse filament_checked::{construct::package_id};\n",
            ),
            (
                "fsl-semantics/src/value/definition/inner.rs",
                "fn f() { filament_checked::construct::admitted_integer_division(p); }\n",
            ),
            ("fsl-eval/src/unrelated.rs", "use filament_checked::key::DeclarationKey;\nuse other::construct::x;\n"),
        ];
        for (path, text) in spellings {
            write(dir.path(), path, text);
        }
        let rule = RULES.iter().find(|rule| rule.id == "T12-G").unwrap();
        let outcome = evaluate(rule, dir.path(), Some(dir.path())).unwrap();
        let mut found: Vec<(String, usize)> = outcome
            .violations
            .iter()
            .map(|site| {
                let file = site.file.strip_prefix(dir.path()).unwrap();
                (file.display().to_string(), site.line)
            })
            .collect();
        found.sort();
        let expected: Vec<(String, usize)> = [
            ("fsl-eval/src/alias.rs", 2),
            ("fsl-eval/src/glob.rs", 1),
            ("fsl-eval/src/group.rs", 1),
            ("fsl-eval/src/macro_arg.rs", 1),
            ("fsl-eval/src/module.rs", 1),
            ("fsl-eval/src/rename.rs", 1),
            ("fsl-semantics-library/src/library/mod.rs", 1),
            ("fsl-semantics/src/value/definition.rs", 1),
        ]
        .into_iter()
        .map(|(file, line)| (file.to_owned(), line))
        .collect();
        assert_eq!(found, expected, "{:?}", outcome.violations);
    }

    /// tc_arch_lint_api_surface_032 (T12-H, FR-060-AC-9): a production
    /// `fsl-eval` reference to a `fsl_semantics::check` item other than the two
    /// markers fails, plain, aliased, nested, glob or as a path, naming file,
    /// line and module; the markers pass, and the same line in `fsl-semantics`
    /// is not scanned.
    #[trace("TC-157", "FR-060-AC-9")]
    #[test]
    fn tc_arch_lint_api_surface_032_check_items_in_eval_are_violations() {
        let dir = tempfile::tempdir().unwrap();
        ensure_fsl_roots(dir.path());
        let files = [
            ("fsl-eval/src/x.rs", "use fsl_semantics::check::CheckedExpression;\n"),
            (
                "fsl-eval/src/alias.rs",
                "use fsl_semantics::check::CheckedExpression as C;\n",
            ),
            (
                "fsl-eval/src/group.rs",
                "use fsl_semantics::check::{ValueFunctionFamily, CheckedExpression};\n",
            ),
            ("fsl-eval/src/glob.rs", "use fsl_semantics::check::*;\n"),
            (
                "fsl-eval/src/path.rs",
                "use fsl_semantics as fs;\nfn f() { let _ = fs::check::SCALAR_LIMITS_UNLIMITED; }\n",
            ),
            (
                "fsl-eval/src/markers.rs",
                "use fsl_semantics::check::ValueFunctionFamily;\nuse fsl_semantics::check::ProtocolClauseFamily;\n",
            ),
            ("fsl-semantics/src/x.rs", "use fsl_semantics::check::CheckedExpression;\n"),
            (
                "fsl-eval/src/member.rs",
                "use fsl_semantics_check::check::CheckedExpression;\n",
            ),
        ];
        for (path, text) in files {
            write(dir.path(), path, text);
        }
        let found = t12h_found(dir.path());
        let expected: Vec<(String, usize, String)> = [
            ("fsl-eval/src/alias.rs", 1, "alias"),
            ("fsl-eval/src/glob.rs", 1, "glob"),
            ("fsl-eval/src/group.rs", 1, "group"),
            ("fsl-eval/src/member.rs", 1, "member"),
            ("fsl-eval/src/path.rs", 2, "path"),
            ("fsl-eval/src/x.rs", 1, "x"),
        ]
        .into_iter()
        .map(|(file, line, module)| (file.to_owned(), line, module.to_owned()))
        .collect();
        assert_eq!(found, expected);
    }

    /// tc_arch_lint_api_surface_033 (T12-H, FR-060-AC-10): a `#[cfg(test)]`
    /// item, a `test-support` item, a doc comment and a file under `tests/`
    /// are not production, so none is a violation.
    #[trace("TC-157", "FR-060-AC-10")]
    #[test]
    fn tc_arch_lint_api_surface_033_check_items_outside_production_pass() {
        let dir = tempfile::tempdir().unwrap();
        ensure_fsl_roots(dir.path());
        let files = [
            (
                "fsl-eval/src/cfg_test.rs",
                "#[cfg(test)]\nmod tests {\n    use fsl_semantics::check::CheckedExpression;\n}\n",
            ),
            (
                "fsl-eval/src/support.rs",
                "#[cfg(feature = \"test-support\")]\nmod chains;\n#[cfg(all(test, unix))]\nuse fsl_semantics::check::X;\n",
            ),
            (
                "fsl-eval/src/support/chains.rs",
                "use fsl_semantics::check::SCALAR_LIMITS_UNLIMITED;\n",
            ),
            (
                "fsl-eval/src/docs.rs",
                "/// See `fsl_semantics::check::CheckedExpression`.\n// fsl_semantics::check::Y\nfn f() { let _ = \"fsl_semantics::check::Z\"; }\n",
            ),
            (
                "fsl-eval/src/any_test.rs",
                "#[cfg(any(test, feature = \"x\"))]\nuse fsl_semantics::check::CheckedExpression;\n",
            ),
            (
                "fsl-eval/src/not_test.rs",
                "#[cfg(not(test))]\nuse fsl_semantics::check::W;\n",
            ),
        ];
        for (path, text) in files {
            write(dir.path(), path, text);
        }
        write(
            dir.path(),
            "fsl-eval/tests/it.rs",
            "use fsl_semantics::check::CheckedExpression;\n",
        );
        let found = t12h_found(dir.path());
        assert_eq!(
            found,
            vec![
                (
                    "fsl-eval/src/any_test.rs".to_owned(),
                    2,
                    "any_test".to_owned()
                ),
                (
                    "fsl-eval/src/not_test.rs".to_owned(),
                    2,
                    "not_test".to_owned()
                ),
            ],
            "only the `cfg(any(test, ..))` and `cfg(not(test))` items are reported"
        );
    }

    /// tc_arch_lint_api_surface_034 (T12-H on this repository's own tree,
    /// FR-060-AC-9): production `fsl-eval` names no other `check` item.
    #[trace("TC-157", "FR-060-AC-9")]
    #[test]
    fn tc_arch_lint_api_surface_034_check_items_live_tree_is_clean() {
        let fsl_root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../..")
            .canonicalize()
            .unwrap();
        assert_is_fsl_root(&fsl_root).unwrap();
        let outcome = evaluate(t12h(), &fsl_root, Some(&fsl_root)).unwrap();
        assert_eq!(outcome.status, RuleStatus::Live);
        assert!(outcome.violations.is_empty(), "{:?}", outcome.violations);
    }

    /// tc_arch_lint_api_surface_030 (T12-G on this repository's own tree,
    /// FR-400-AC-3): no shipped FSL module outside the allow-list calls a
    /// `construct` constructor.
    #[trace("TC-157", "FR-060-AC-2", "FR-400-AC-3")]
    #[test]
    fn tc_arch_lint_api_surface_030_construct_live_tree_is_clean() {
        let fsl_root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../..")
            .canonicalize()
            .unwrap();
        assert_is_fsl_root(&fsl_root).unwrap();
        let rule = RULES.iter().find(|rule| rule.id == "T12-G").unwrap();
        let outcome = evaluate(rule, &fsl_root, Some(&fsl_root)).unwrap();
        assert_eq!(outcome.status, RuleStatus::Live);
        assert!(outcome.violations.is_empty(), "{:?}", outcome.violations);
        assert!(outcome.passed());
    }

    /// FR-100-AC-8 (TC-452 step 3) on this repository's own `fsl-replay`
    /// tree: the check passes over the shipped facade.
    #[trace("TC-452", "FR-100-AC-8")]
    #[test]
    fn tc_452_spine_surface_check_passes_over_fsl_replay() {
        let fsl_replay_src = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../fsl-replay/src")
            .canonicalize()
            .unwrap();
        let findings = spine_surface_fsl_eval_findings(&fsl_replay_src).unwrap();
        assert!(findings.is_empty(), "{findings:?}");
    }

    /// FR-100-AC-8 (TC-452 step 3): a probe that adds
    /// `pub use fsl_eval::value::QualifiedName;` to `fsl_replay` fails the
    /// check, naming the re-export.
    #[trace("TC-452", "FR-100-AC-8")]
    #[test]
    fn tc_452_spine_surface_check_fails_over_a_fsl_eval_reexport_probe() {
        let dir = tempfile::tempdir().unwrap();
        write(
            dir.path(),
            "spine.rs",
            "pub fn run() -> fsl_foundation::Code { todo!() }\n",
        );
        write(
            dir.path(),
            "lib.rs",
            "pub mod spine;\npub use fsl_eval::value::QualifiedName;\n",
        );
        let findings = spine_surface_fsl_eval_findings(dir.path()).unwrap();
        assert_eq!(findings.len(), 1, "{findings:?}");
        assert!(findings[0].contains("re-export names a fsl_eval path"));

        for package in ["fsl-replay-engine", "fsl-replay-clause"] {
            let dir = tempfile::tempdir().unwrap();
            write(dir.path(), "fsl-replay/src/lib.rs", "pub mod spine;\n");
            let crate_name = package.replace('-', "_");
            write(
                dir.path(),
                "fsl-replay/src/spine.rs",
                &format!("pub use {crate_name}::spine::upper::leaked;\n"),
            );
            write(
                dir.path(),
                &format!("{package}/src/spine.rs"),
                "pub mod upper;\n",
            );
            let relative = format!("{package}/src/spine/upper.rs");
            write(
                dir.path(),
                &relative,
                "pub fn leaked() -> fsl_eval::value::QualifiedName { todo!() }\n",
            );
            let findings =
                spine_surface_fsl_eval_findings(&dir.path().join("fsl-replay/src")).unwrap();
            assert_eq!(findings.len(), 1, "{package}: {findings:?}");
            assert!(findings[0].contains(&relative), "{findings:?}");
            assert!(findings[0].contains("leaked"), "{findings:?}");
        }
    }

    /// FR-100-AC-8 follows only symbols exposed by the facade: a public
    /// lower-crate declaration is not its surface until the facade reexports
    /// it, and an exposed declaration that names `fsl_eval` is a finding.
    #[trace("TC-452", "FR-100-AC-8")]
    #[test]
    fn tc_452_spine_surface_follows_facade_exports_into_split_crates() {
        let make_tree = |reexport: bool| {
            let dir = tempfile::tempdir().unwrap();
            write(dir.path(), "fsl-replay/src/lib.rs", "pub mod spine;\n");
            let facade = if reexport {
                "pub use fsl_replay_engine::spine::Hidden;\n"
            } else {
                "pub struct Safe;\n"
            };
            write(dir.path(), "fsl-replay/src/spine.rs", facade);
            write(
                dir.path(),
                "fsl-replay-engine/src/spine.rs",
                "pub struct Hidden { pub value: fsl_eval::value::QualifiedName }\n",
            );
            dir
        };

        let hidden = make_tree(false);
        let hidden_surface = hidden.path().join("fsl-replay/src");
        assert!(spine_surface_fsl_eval_findings(&hidden_surface)
            .unwrap()
            .is_empty());

        let exposed = make_tree(true);
        let exposed_surface = exposed.path().join("fsl-replay/src");
        let findings = spine_surface_fsl_eval_findings(&exposed_surface).unwrap();
        assert_eq!(findings.len(), 1, "{findings:?}");
        assert!(findings[0].contains("struct Hidden"));
    }

    /// FR-100-AC-8: a public function's *signature* naming a `fsl_eval`
    /// path is a violation; a `fsl_eval` path used only in its *body* is
    /// not (the facade's own implementation may depend on `fsl_eval`
    /// freely -- only its public interface may not name it).
    #[trace("TC-452", "FR-100-AC-8")]
    #[test]
    fn tc_452_spine_surface_check_scans_fn_signatures_not_bodies() {
        let dir = tempfile::tempdir().unwrap();
        write(
            dir.path(),
            "spine.rs",
            "pub fn run(x: fsl_eval::value::QualifiedName) { }\n\
             pub fn compile() {\n    let _ = fsl_eval::value::QualifiedName::new;\n}\n",
        );
        write(dir.path(), "lib.rs", "pub mod spine;\n");
        let findings = spine_surface_fsl_eval_findings(dir.path()).unwrap();
        assert_eq!(findings.len(), 1, "{findings:?}");
        assert!(findings[0].contains("fn run"));
    }

    /// FR-100-AC-8: a private struct field is not part of the public
    /// interface, while a public field and an enum variant field are.
    #[trace("TC-452", "FR-100-AC-8")]
    #[test]
    fn tc_452_spine_surface_checks_only_exposed_struct_fields() {
        let dir = tempfile::tempdir().unwrap();
        write(
            dir.path(),
            "spine.rs",
            "pub struct Hidden { value: fsl_eval::value::QualifiedName }\n\
             pub struct Exposed { pub value: fsl_eval::value::QualifiedName }\n\
             pub struct Bounded<T> where T: fsl_eval::value::QualifiedName { value: T }\n\
             pub enum Variant { Exposed(fsl_eval::value::QualifiedName) }\n",
        );
        write(dir.path(), "lib.rs", "pub mod spine;\n");
        let findings = spine_surface_fsl_eval_findings(dir.path()).unwrap();
        assert_eq!(findings.len(), 3, "{findings:?}");
        assert!(findings
            .iter()
            .any(|finding| finding.contains("struct Exposed")));
        assert!(findings
            .iter()
            .any(|finding| finding.contains("struct Bounded")));
        assert!(findings
            .iter()
            .any(|finding| finding.contains("enum Variant")));
        assert!(!findings
            .iter()
            .any(|finding| finding.contains("struct Hidden")));
    }

    /// FR-100-AC-8 (TC-452 step 3): nested spine modules are part of the
    /// facade surface scan, not only files directly under `spine/`.
    #[trace("TC-452", "FR-100-AC-8")]
    #[test]
    fn tc_452_spine_surface_check_rejects_fsl_eval_in_a_nested_module() {
        let dir = tempfile::tempdir().unwrap();
        write(dir.path(), "spine.rs", "pub mod clause;\n");
        write(dir.path(), "spine/clause.rs", "pub mod nested;\n");
        write(
            dir.path(),
            "spine/clause/nested.rs",
            "pub fn expose() -> fsl_eval::value::QualifiedName { todo!() }\n",
        );
        write(dir.path(), "lib.rs", "pub mod spine;\n");

        let findings = spine_surface_fsl_eval_findings(dir.path()).unwrap();
        assert_eq!(findings.len(), 1, "{findings:?}");
        assert!(findings[0].contains("nested.rs"), "{findings:?}");
        assert!(findings[0].contains("fn expose"), "{findings:?}");
    }

    /// FND-001: inline public facade modules are walked recursively just like
    /// file-backed modules, so their re-exports remain part of the facade.
    #[trace("TC-452", "FR-100-AC-8")]
    #[test]
    fn tc_452_spine_surface_follows_inline_nested_facade_reexports() {
        let dir = tempfile::tempdir().unwrap();
        write(
            dir.path(),
            "fsl-replay/src/lib.rs",
            "pub mod spine {\n    pub mod nested {\n        pub use fsl_replay_engine::spine::Hidden;\n    }\n}\n",
        );
        write(
            dir.path(),
            "fsl-replay-engine/src/spine.rs",
            "pub struct Hidden { pub value: fsl_eval::value::QualifiedName }\n",
        );
        write(dir.path(), "fsl-replay-spine/src/spine.rs", "");
        write(dir.path(), "fsl-replay-spine/src/spine/mod.rs", "");

        let findings = spine_surface_fsl_eval_findings(&dir.path().join("fsl-replay/src")).unwrap();
        assert_eq!(findings.len(), 1, "{findings:?}");
        assert!(findings[0].contains("struct Hidden"), "{findings:?}");
    }

    /// FND-001: a `pub` field typed through a `use fsl_eval::... as X`
    /// alias is a violation, even though its own type text never spells
    /// `fsl_eval` literally.
    #[trace("TC-452", "FR-100-AC-8")]
    #[test]
    fn tc_452_spine_surface_check_resolves_an_aliased_import_in_a_pub_field() {
        let dir = tempfile::tempdir().unwrap();
        write(
            dir.path(),
            "spine.rs",
            "use fsl_eval::value::QualifiedName as Ev;\n\
             pub struct Selected {\n    pub value: Ev,\n}\n",
        );
        write(dir.path(), "lib.rs", "pub mod spine;\n");
        let findings = spine_surface_fsl_eval_findings(dir.path()).unwrap();
        assert_eq!(findings.len(), 1, "{findings:?}");
        assert!(findings[0].contains("struct Selected"), "{findings:?}");
    }

    /// FND-001: a `pub fn` inside an inherent `impl` block returning a
    /// `fsl_eval` type is a violation; `item_visibility`/`item_name` never
    /// classified `syn::Item::Impl` before, so this bypass this is a real
    /// probe against, not only against the alias resolution above.
    #[trace("TC-452", "FR-100-AC-8")]
    #[test]
    fn tc_452_spine_surface_check_scans_pub_fn_inside_impl_blocks() {
        let dir = tempfile::tempdir().unwrap();
        write(
            dir.path(),
            "spine.rs",
            "pub struct Selected;\n\
             impl Selected {\n    pub fn evaluation(&self) -> fsl_eval::value::QualifiedName { todo!() }\n}\n",
        );
        write(dir.path(), "lib.rs", "pub mod spine;\n");
        let findings = spine_surface_fsl_eval_findings(dir.path()).unwrap();
        assert_eq!(findings.len(), 1, "{findings:?}");
        assert!(findings[0].contains("impl fn evaluation"), "{findings:?}");
    }

    /// FND-015: a private `type` alias whose definition names `fsl_eval`
    /// is itself an alias -- a `pub fn` spelling only the alias's own name
    /// still names `fsl_eval` through it.
    #[trace("TC-452", "FR-100-AC-8")]
    #[test]
    fn tc_452_spine_surface_check_resolves_a_private_type_alias() {
        let dir = tempfile::tempdir().unwrap();
        write(
            dir.path(),
            "spine.rs",
            "type Q = fsl_eval::value::QualifiedName;\n\
             pub struct Selected;\n\
             impl Selected {\n    pub fn probe(&self) -> Option<Q> { None }\n}\n",
        );
        write(dir.path(), "lib.rs", "pub mod spine;\n");
        let findings = spine_surface_fsl_eval_findings(dir.path()).unwrap();
        assert_eq!(findings.len(), 1, "{findings:?}");
        assert!(findings[0].contains("impl fn probe"), "{findings:?}");
    }

    /// FND-020: a `type` alias declared in one scanned file and used, by
    /// its bare name, in another is still an alias -- `Ev` is declared in
    /// `spine.rs` and only ever spelled in `spine/call.rs`.
    #[trace("TC-452", "FR-100-AC-8")]
    #[test]
    fn tc_452_spine_surface_check_resolves_a_cross_file_type_alias() {
        let dir = tempfile::tempdir().unwrap();
        write(
            dir.path(),
            "spine.rs",
            "pub(crate) type Ev = fsl_eval::value::QualifiedName;\n\
             pub mod call;\n",
        );
        write(
            dir.path(),
            "spine/call.rs",
            "pub struct Selected;\n\
             impl Selected {\n    pub fn probe(&self) -> Option<super::Ev> { None }\n}\n",
        );
        write(dir.path(), "lib.rs", "pub mod spine;\n");
        let findings = spine_surface_fsl_eval_findings(dir.path()).unwrap();
        assert_eq!(findings.len(), 1, "{findings:?}");
        assert!(findings[0].contains("impl fn probe"), "{findings:?}");
    }

    /// FR-356-AC-10: 100,000 nested groups around `include!("x.rs")`,
    /// lexed by proc-macro2, flatten on a 512 KiB stack to the 200,000
    /// bracket tokens around the inner tokens, in source order.
    #[test]
    #[trace("TC-3246", "FR-356-AC-10")]
    fn tokens_under_100000_groups_flatten_on_a_small_stack() {
        const DEEP: usize = 100_000;
        let tokens = std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                let source = format!("{}include!(\"x.rs\"){}", "(".repeat(DEEP), ")".repeat(DEEP));
                let stream: proc_macro2::TokenStream = source.parse().expect("the groups lex");
                let mut tokens = Vec::new();
                flatten_tokens(stream, &mut tokens);
                tokens
                    .into_iter()
                    .map(|token| token.token)
                    .collect::<Vec<_>>()
            })
            .expect("spawn the small-stack thread")
            .join()
            .expect("the small-stack thread finishes");
        let mut expected = vec![Token::OpenParen; DEEP];
        expected.extend([
            Token::Ident("include".to_owned()),
            Token::Punct('!'),
            Token::OpenParen,
            Token::Other,
            Token::Other,
        ]);
        expected.extend(vec![Token::Other; DEEP]);
        assert_eq!(tokens, expected);
    }

    /// FR-356-AC-10: the spine file list takes regular `.rs` files only: a
    /// link to a `.rs` file and a linked directory are left out.
    #[cfg(unix)]
    #[test]
    #[trace("TC-3247", "FR-356-AC-10")]
    fn spine_files_leave_out_linked_files_and_directories() {
        let temp = tempfile::tempdir().expect("a temporary directory");
        let root = temp.path();
        fs::create_dir(root.join("real")).expect("create a directory");
        fs::write(root.join("real/x.rs"), "").expect("write a file");
        std::os::unix::fs::symlink(root.join("real"), root.join("linked"))
            .expect("link the directory");
        std::os::unix::fs::symlink(root.join("real/x.rs"), root.join("link.rs"))
            .expect("link the file");
        let mut files = Vec::new();
        collect_spine_files(root, &mut files).expect("walk the tree");
        assert_eq!(files, [root.join("real/x.rs")]);
    }
}
