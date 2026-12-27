//! Match the selected harness attributes to the original checked contract declarations.

use fsl_package::function_helper_name;

use super::KaniLaunchMember;

pub(super) fn match_all(library: &str, members: &[KaniLaunchMember<'_>]) -> bool {
    let Ok(library) = syn::parse_file(library) else {
        return false;
    };
    members
        .iter()
        .all(|member| matches(&library, member).is_some())
}

fn matches(library: &syn::File, entry: &KaniLaunchMember<'_>) -> Option<()> {
    let source = syn::parse_file(entry.member.source).ok()?;
    let harness = selected_function(&source.items, &entry.selector)?;
    let mut stubs = entry.member.stub_contracts();
    let mut contract = entry.member.contract();
    for attribute in &harness.attrs {
        let mut path = attribute.path().segments.iter();
        if !path.next().is_some_and(|segment| segment.ident == "kani") {
            continue;
        }
        let Some(kind) = path.next().filter(|_| path.next().is_none()) else {
            continue;
        };
        let expected = if kind.ident == "stub_verified" {
            stubs.next()?
        } else if kind.ident == "proof_for_contract" {
            contract.take()?
        } else {
            continue;
        };
        let target = attribute.parse_args::<syn::Path>().ok()?;
        let callee = function_helper_name(
            &expected.qualified_name().join("::"),
            expected.declaration().ordinal,
        );
        let contract_source = std::str::from_utf8(expected.contract().bytes).ok()?;
        let defined = syn::parse_file(contract_source).ok()?;
        let resolved = function_definition(&library.items, &callee)?;
        if function_definition(&defined.items, &callee)? != resolved
            || !matches_resolved_target(&target, &entry.selector, &resolved)
        {
            return None;
        }
    }
    (contract.is_none() && stubs.next().is_none()).then_some(())
}

fn selected_function<'a>(items: &'a [syn::Item], selector: &str) -> Option<&'a syn::ItemFn> {
    let mut path = selector.split("::").peekable();
    let mut items = items;
    loop {
        let name = path.next()?;
        if path.peek().is_none() {
            return items.iter().find_map(|item| match item {
                syn::Item::Fn(function) if function.sig.ident == name => Some(function),
                _ => None,
            });
        }
        items = items.iter().find_map(|item| match item {
            syn::Item::Mod(module) if module.ident == name => {
                module.content.as_ref().map(|(_, items)| items.as_slice())
            }
            _ => None,
        })?;
    }
}

fn function_definition(items: &[syn::Item], name: &str) -> Option<Vec<String>> {
    let mut pending = vec![(Vec::<String>::new(), items)];
    let mut selected = None;
    while let Some((path, items)) = pending.pop() {
        for item in items {
            match item {
                syn::Item::Mod(module) => {
                    if let Some((_, items)) = &module.content {
                        let mut nested = path.clone();
                        nested.push(module.ident.to_string());
                        pending.push((nested, items));
                    }
                }
                syn::Item::Fn(function) if function.sig.ident == name => {
                    let mut declaration = path.clone();
                    declaration.push(function.sig.ident.to_string());
                    if selected.replace(declaration).is_some() {
                        return None;
                    }
                }
                _ => {}
            }
        }
    }
    selected
}

fn matches_resolved_target(path: &syn::Path, selector: &str, resolved: &[String]) -> bool {
    if path.leading_colon.is_some()
        || path
            .segments
            .iter()
            .any(|segment| !segment.arguments.is_empty())
    {
        return false;
    }
    let selected: Vec<_> = path
        .segments
        .iter()
        .map(|segment| segment.ident.to_string())
        .collect();
    if selected.first().is_some_and(|part| part == "crate") {
        return selected[1..] == *resolved;
    }
    let mut module: Vec<_> = selector.split("::").collect();
    module.pop();
    let selected = selected
        .strip_prefix(&["self".to_owned()])
        .unwrap_or(&selected);
    module
        .into_iter()
        .chain(selected.iter().map(String::as_str))
        .eq(resolved.iter().map(String::as_str))
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FSpec-FR-196-AC-12")]
    fn checked_contract_targets_require_the_original_definition() {
        let helper = function_helper_name("Finance::eligible", 7);
        let source = format!("mod generated {{ fn {helper}() {{}} }}");
        let library = syn::parse_file(&source).unwrap();
        let resolved = function_definition(&library.items, &helper).unwrap();
        let path = |name: &str| syn::parse_str::<syn::Path>(name).unwrap();
        assert!(matches_resolved_target(
            &path(&helper),
            "generated::candidate",
            &resolved
        ));
        assert!(!matches_resolved_target(
            &path(&format!("crate::foreign::{helper}")),
            "generated::candidate",
            &resolved
        ));
        let duplicate =
            syn::parse_file(&format!("{source} mod foreign {{ fn {helper}() {{}} }}")).unwrap();
        assert!(function_definition(&duplicate.items, &helper).is_none());
    }
}
