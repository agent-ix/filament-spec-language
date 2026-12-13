// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-761: bind each standard consumer fact to a public FSL API path.

use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsString;
use std::fs;
use std::ops::ControlFlow;
use std::path::{Path, PathBuf};
use std::process::Command;

use arch_lint::walk::{self, Entry, ModuleVisitor, UseLeafKind};
use ix_trace_rs::implements;
use serde_json::Value;
use syn::{Item, UseTree, Visibility};

use crate::error::{Error, Result};
use crate::Outcome;

const USAGE: &str = "usage: cargo xtask consumer-facades [--bindings <file>] [--inventory <file>]";
const INVENTORY_PATH: &str = "proposals/consumer-facades/consumer-facts.json";
#[derive(Default)]
struct PublicApi {
    // Public declarations retain their defining module, even when that module
    // is private. Consumer reachability is resolved through exported bindings.
    paths: BTreeSet<String>,
    modules: BTreeSet<String>,
    reexports: BTreeMap<String, String>,
    imports: BTreeMap<String, String>,
    members: BTreeSet<(String, String, String)>,
    wildcard_imports: Vec<(String, String, String, bool)>,
}

/// Run the facade contract check over the committed bindings and pinned inventory.
#[implements("FR-761-AC-1", "FR-761-AC-2")]
pub fn run(workspace_root: &Path, arguments: &[OsString]) -> Result<Outcome> {
    let mut bindings_path = workspace_root.join("docs/consumer-facades.json");
    let mut inventory_path = None;
    let mut args = arguments.iter();
    while let Some(flag) = args.next() {
        let value = args.next().ok_or(Error::Usage(USAGE))?;
        match flag.to_str() {
            Some("--bindings")
                if bindings_path == workspace_root.join("docs/consumer-facades.json") =>
            {
                bindings_path = PathBuf::from(value);
            }
            Some("--inventory") if inventory_path.is_none() => {
                inventory_path = Some(PathBuf::from(value));
            }
            _ => return Err(Error::Usage(USAGE)),
        }
    }

    let inventory_bytes = if let Some(path) = inventory_path {
        fs::read(&path).map_err(|source| Error::ConsumerFacadesRead {
            path: path.display().to_string(),
            source,
        })?
    } else {
        filament_specification::published_file(INVENTORY_PATH)
            .ok_or(Error::ConsumerFacadesInventoryMissing(INVENTORY_PATH))?
            .to_vec()
    };
    let bindings_bytes = fs::read(&bindings_path).map_err(|source| Error::ConsumerFacadesRead {
        path: bindings_path.display().to_string(),
        source,
    })?;
    let inventory: Value = serde_json::from_slice(&inventory_bytes)
        .map_err(|source| Error::ConsumerFacadesJson { source })?;
    let bindings: Value = serde_json::from_slice(&bindings_bytes)
        .map_err(|source| Error::ConsumerFacadesJson { source })?;

    let mut failures = Vec::new();
    if inventory.get("inventory").and_then(Value::as_str) != Some("filament.consumer-facts/v1") {
        failures.push("inventory: unsupported or missing format identifier".to_owned());
    }
    validate_object(
        &bindings,
        &["bindings", "consumers"],
        "bindings",
        &mut failures,
    );
    if bindings.get("bindings").and_then(Value::as_str) != Some("fsl.consumer-facade-bindings/v1") {
        failures.push("bindings: unsupported or missing format identifier".to_owned());
    }
    let inventory_facts = facts_by_consumer(&inventory, &mut failures);
    let binding_facts = bindings_by_consumer(&bindings, &mut failures);
    validate_binding_order(&inventory, &bindings, &mut failures);
    let sources = crate_roots(workspace_root)?;
    let api = public_apis(
        &sources,
        binding_facts
            .values()
            .map(|binding| binding.module.split("::").next().unwrap_or("")),
    );
    let mut report = Vec::new();

    for (consumer, facts) in &inventory_facts {
        let Some(binding) = binding_facts.get(consumer) else {
            for fact in facts {
                failures.push(format!("{fact}: unbound (consumer {consumer})"));
            }
            continue;
        };
        for fact in facts {
            let Some(fact_binding) = binding.facts.get(fact) else {
                failures.push(format!("{fact}: unbound"));
                continue;
            };
            let (crate_name, modules) = binding
                .module
                .split_once("::")
                .unwrap_or((binding.module.as_str(), ""));
            if !sources.roots.contains_key(crate_name) {
                failures.push(format!("{fact}: unknown facade crate {}", binding.module));
                continue;
            }
            let module_path = if modules.is_empty() {
                crate_name.to_owned()
            } else {
                format!("{crate_name}::{modules}")
            };
            if resolve_public_path(&api, &module_path).is_none() {
                failures.push(format!("{fact}: facade module {module_path} is not public"));
                continue;
            }
            let mut resolved = Vec::new();
            for accessor in &fact_binding.accessors {
                let path = format!("{module_path}::{accessor}");
                if accessor_resolves(&api, &module_path, accessor) {
                    resolved.push(path);
                } else {
                    failures.push(format!("{fact}: unresolved public accessor {path}"));
                }
            }
            if !resolved.is_empty() {
                report.push(format!("{fact}: {}", resolved.join(", ")));
            }
        }
    }

    for (consumer, facts) in &binding_facts {
        let known: BTreeSet<_> = inventory_facts
            .get(consumer)
            .into_iter()
            .flat_map(|facts| facts.iter().map(String::as_str))
            .collect();
        for fact in facts.facts.keys() {
            if !known.contains(fact.as_str()) {
                failures.push(format!("{fact}: binding has no inventory fact"));
            }
        }
        if !inventory_facts.contains_key(consumer) {
            failures.push(format!(
                "{}: binding has no inventory consumer",
                facts.module
            ));
        }
    }

    failures.sort();
    report.sort();
    if failures.is_empty() {
        Ok(Outcome::success(report.join("\n") + "\n"))
    } else {
        let mut output = failures;
        output.extend(report);
        Ok(Outcome {
            stdout: output.join("\n") + "\n",
            code: 1,
        })
    }
}

struct ConsumerBinding {
    module: String,
    facts: BTreeMap<String, BindingFact>,
}

struct BindingFact {
    accessors: Vec<String>,
}

fn validate_object(value: &Value, allowed: &[&str], name: &str, failures: &mut Vec<String>) {
    let Some(object) = value.as_object() else {
        failures.push(format!("{name}: expected an object"));
        return;
    };
    for key in object.keys() {
        if !allowed.contains(&key.as_str()) {
            failures.push(format!("{name}: unexpected field {key}"));
        }
    }
}

fn validate_binding_order(inventory: &Value, bindings: &Value, failures: &mut Vec<String>) {
    let Some(inventory_consumers) = inventory.get("consumers").and_then(Value::as_array) else {
        return;
    };
    let Some(binding_consumers) = bindings.get("consumers").and_then(Value::as_array) else {
        return;
    };
    let inventory_names: Vec<_> = inventory_consumers
        .iter()
        .filter_map(|consumer| consumer.get("consumer").and_then(Value::as_str))
        .collect();
    let binding_names: Vec<_> = binding_consumers
        .iter()
        .filter_map(|consumer| consumer.get("consumer").and_then(Value::as_str))
        .collect();
    if inventory_names != binding_names {
        if let Some(fact) = inventory_consumers
            .iter()
            .filter_map(|consumer| consumer.get("facts").and_then(Value::as_array))
            .flatten()
            .find_map(|fact| fact.get("id").and_then(Value::as_str))
        {
            failures.push(format!("{fact}: consumers are not in inventory order"));
        }
    }

    for (inventory_consumer, binding_consumer) in inventory_consumers.iter().zip(binding_consumers)
    {
        let name = inventory_consumer
            .get("consumer")
            .and_then(Value::as_str)
            .unwrap_or("<unknown>");
        let inventory_facts: Vec<_> = inventory_consumer
            .get("facts")
            .and_then(Value::as_array)
            .into_iter()
            .flatten()
            .filter_map(|fact| fact.get("id").and_then(Value::as_str))
            .collect();
        let binding_facts: Vec<_> = binding_consumer
            .get("facts")
            .and_then(Value::as_array)
            .into_iter()
            .flatten()
            .filter_map(|fact| fact.get("fact").and_then(Value::as_str))
            .collect();
        if inventory_facts != binding_facts {
            let max_len = inventory_facts.len().max(binding_facts.len());
            for index in 0..max_len {
                let expected = inventory_facts.get(index).copied();
                let actual = binding_facts.get(index).copied();
                if expected != actual {
                    if let Some(fact) = expected.or(actual) {
                        failures.push(format!(
                            "{fact}: bindings {name} facts are not in inventory order"
                        ));
                    }
                }
            }
        }
    }
}

fn facts_by_consumer(
    inventory: &Value,
    failures: &mut Vec<String>,
) -> BTreeMap<String, Vec<String>> {
    let mut result = BTreeMap::new();
    let Some(consumers) = inventory.get("consumers").and_then(Value::as_array) else {
        failures.push("inventory: consumers is not an array".to_owned());
        return result;
    };
    for consumer in consumers {
        let Some(name) = consumer.get("consumer").and_then(Value::as_str) else {
            failures.push("inventory: consumer has no name".to_owned());
            continue;
        };
        let Some(facts) = consumer.get("facts").and_then(Value::as_array) else {
            failures.push(format!("inventory {name}: facts is not an array"));
            continue;
        };
        let mut entries = Vec::new();
        for fact in facts {
            let Some(id) = fact.get("id").and_then(Value::as_str) else {
                failures.push(format!("inventory {name}: fact has no id"));
                continue;
            };
            entries.push(id.to_owned());
        }
        if result.insert(name.to_owned(), entries).is_some() {
            failures.push(format!("inventory: duplicate consumer {name}"));
        }
    }
    result
}

fn bindings_by_consumer(
    bindings: &Value,
    failures: &mut Vec<String>,
) -> BTreeMap<String, ConsumerBinding> {
    let mut result = BTreeMap::new();
    let Some(consumers) = bindings.get("consumers").and_then(Value::as_array) else {
        failures.push("bindings: consumers is not an array".to_owned());
        return result;
    };
    for consumer in consumers {
        validate_object(
            consumer,
            &["consumer", "module", "facts"],
            "binding consumer",
            failures,
        );
        let Some(name) = consumer.get("consumer").and_then(Value::as_str) else {
            failures.push("bindings: consumer has no name".to_owned());
            continue;
        };
        let Some(module) = consumer.get("module").and_then(Value::as_str) else {
            failures.push(format!("bindings {name}: module is missing"));
            continue;
        };
        let Some(facts) = consumer.get("facts").and_then(Value::as_array) else {
            failures.push(format!("bindings {name}: facts is not an array"));
            continue;
        };
        let mut fact_map = BTreeMap::new();
        for fact in facts {
            validate_object(fact, &["fact", "accessors"], "binding fact", failures);
            let Some(id) = fact.get("fact").and_then(Value::as_str) else {
                failures.push(format!("bindings {name}: fact has no id"));
                continue;
            };
            let accessors = match fact.get("accessors").and_then(Value::as_array) {
                Some(values) => {
                    if values.iter().any(|value| !value.is_string()) {
                        failures.push(format!("{id}: accessor entries must be strings"));
                    }
                    values
                        .iter()
                        .filter_map(Value::as_str)
                        .map(str::to_owned)
                        .collect::<Vec<_>>()
                }
                None => {
                    failures.push(format!("{id}: accessors is not an array"));
                    Vec::new()
                }
            };
            if accessors.is_empty() {
                failures.push(format!("{id}: accessors must be non-empty"));
            }
            if fact_map
                .insert(id.to_owned(), BindingFact { accessors })
                .is_some()
            {
                failures.push(format!("{id}: duplicate binding"));
            }
        }
        if result
            .insert(
                name.to_owned(),
                ConsumerBinding {
                    module: module.to_owned(),
                    facts: fact_map,
                },
            )
            .is_some()
        {
            failures.push(format!("bindings: duplicate consumer {name}"));
        }
    }
    result
}

#[derive(Default)]
struct CrateSources {
    roots: BTreeMap<String, PathBuf>,
    dependencies: BTreeMap<String, BTreeMap<String, String>>,
}

#[ix_trace_rs::string_edge]
#[implements("FR-761-AC-1", "FR-761-AC-2")]
fn crate_roots(workspace_root: &Path) -> Result<CrateSources> {
    let cargo = std::env::var_os("CARGO").unwrap_or_else(|| OsString::from("cargo"));
    let output = Command::new(cargo)
        .current_dir(workspace_root)
        .args(["metadata", "--locked", "--format-version", "1"])
        .output()
        .map_err(|source| Error::ConsumerFacadesMetadataSpawn { source })?;
    if !output.status.success() {
        return Err(Error::ConsumerFacadesMetadataFailed {
            stderr: String::from_utf8_lossy(&output.stderr).into_owned(),
        });
    }
    let metadata: Value = serde_json::from_slice(&output.stdout)
        .map_err(|source| Error::ConsumerFacadesMetadataJson { source })?;
    let packages = metadata["packages"]
        .as_array()
        .ok_or(Error::ConsumerFacadesMetadataMissing("packages"))?;
    let mut sources = CrateSources::default();
    let mut names = BTreeMap::new();
    for (index, package) in packages.iter().enumerate() {
        let Some(target) = package["targets"].as_array().and_then(|targets| {
            targets.iter().find(|target| {
                target["kind"].as_array().is_some_and(|kinds| {
                    kinds
                        .iter()
                        .any(|kind| kind == "lib" || kind == "proc-macro")
                })
            })
        }) else {
            continue;
        };
        if let (Some(id), Some(name), Some(path)) = (
            package["id"].as_str(),
            target["name"].as_str(),
            target["src_path"].as_str(),
        ) {
            let mut name = name.replace('-', "_");
            if sources.roots.contains_key(&name) {
                name = format!("{name}__{index}");
            }
            names.insert(id, name.clone());
            sources.roots.insert(name, PathBuf::from(path));
        }
    }
    let nodes = metadata["resolve"]["nodes"]
        .as_array()
        .ok_or(Error::ConsumerFacadesMetadataMissing("resolve.nodes"))?;
    for node in nodes {
        let Some(name) = node["id"].as_str().and_then(|id| names.get(id)) else {
            continue;
        };
        let mut dependencies = BTreeMap::new();
        for dependency in node["deps"].as_array().into_iter().flatten() {
            if let (Some(alias), Some(target)) = (
                dependency["name"].as_str(),
                dependency["pkg"].as_str().and_then(|id| names.get(id)),
            ) {
                dependencies.insert(alias.replace('-', "_"), target.clone());
            }
        }
        sources.dependencies.insert(name.clone(), dependencies);
    }
    Ok(sources)
}

/// Read each facade and its public re-export owners into one item graph.
#[implements("FR-761-AC-1", "FR-761-AC-2")]
fn public_apis<'a>(sources: &CrateSources, crates: impl Iterator<Item = &'a str>) -> PublicApi {
    let mut api = PublicApi::default();
    let mut pending: BTreeSet<String> = crates.map(str::to_owned).collect();
    let mut scanned = BTreeSet::new();
    while let Some(crate_name) = pending.pop_first() {
        if !scanned.insert(crate_name.clone()) {
            continue;
        }
        let Some(root) = sources.roots.get(&crate_name) else {
            continue;
        };
        let dependencies = sources
            .dependencies
            .get(&crate_name)
            .cloned()
            .unwrap_or_default();
        scan_module(
            &crate_name,
            root,
            String::new(),
            &dependencies,
            &mut api,
            &mut BTreeSet::new(),
        );
        for source in api
            .reexports
            .values()
            .chain(api.imports.values())
            .chain(api.wildcard_imports.iter().map(|(_, _, source, _)| source))
        {
            if let Some(owner) = source.split("::").next() {
                if sources.roots.contains_key(owner) && !scanned.contains(owner) {
                    pending.insert(owner.to_owned());
                }
            }
        }
    }
    finish_api(api)
}

#[cfg(test)]
fn public_api(crate_name: &str, root: &Path) -> PublicApi {
    let mut api = PublicApi::default();
    scan_module(
        crate_name,
        root,
        String::new(),
        &BTreeMap::new(),
        &mut api,
        &mut BTreeSet::new(),
    );
    finish_api(api)
}

#[implements("FR-761-AC-1", "FR-761-AC-2")]
fn finish_api(mut api: PublicApi) -> PublicApi {
    loop {
        let mut additions = BTreeMap::new();
        let mut private_additions = BTreeMap::new();
        for (_, destination, source, public) in &api.wildcard_imports {
            let Some(source) = resolve_step(
                &api,
                binding_step(&api, destination, source),
                &mut BTreeSet::new(),
            ) else {
                continue;
            };
            let prefix = format!("{source}::");
            for path in api.paths.iter().chain(api.reexports.keys()) {
                let Some(name) = path.strip_prefix(&prefix) else {
                    continue;
                };
                if !name.contains("::") {
                    let destination = format!("{destination}::{name}");
                    if !api.paths.contains(&destination)
                        && !api.reexports.contains_key(&destination)
                        && !api.imports.contains_key(&destination)
                    {
                        if *public {
                            additions.insert(destination, path.clone());
                        } else {
                            private_additions.insert(destination, path.clone());
                        }
                    }
                }
            }
        }
        if additions.is_empty() && private_additions.is_empty() {
            break;
        }
        api.reexports.extend(additions);
        api.imports.extend(private_additions);
    }
    api.members = api
        .members
        .iter()
        .filter_map(|(module, type_name, member)| {
            let path = resolve_internal_path(
                &api,
                &format!("{module}::{type_name}"),
                &mut BTreeSet::new(),
            )?;
            let (module, type_name) = path.rsplit_once("::")?;
            Some((module.to_owned(), type_name.to_owned(), member.clone()))
        })
        .collect();
    api
}

/// Scan the module tree of `crate_name` from the module file `file`, which
/// is module `module` ("" for the crate root); each file is read once.
#[implements("FR-761-AC-1", "FR-761-AC-2")]
fn scan_module(
    crate_name: &str,
    file: &Path,
    module: String,
    dependencies: &BTreeMap<String, String>,
    api: &mut PublicApi,
    visited: &mut BTreeSet<PathBuf>,
) {
    let mut scan = ApiScan {
        crate_name,
        dependencies,
        api,
        visited,
    };
    if let Some((root, items)) = scan.open(file, module) {
        let ControlFlow::Continue(()) = walk::walk_modules(root, items, &mut scan);
    }
}

/// One open module of a crate's public-API scan: the file it is written
/// in, and its path below the crate ("" for the root).
struct ApiModule {
    file: PathBuf,
    module: String,
}

/// The public-API scan of one crate's module tree.
struct ApiScan<'a> {
    crate_name: &'a str,
    dependencies: &'a BTreeMap<String, String>,
    api: &'a mut PublicApi,
    visited: &'a mut BTreeSet<PathBuf>,
}

impl ApiScan<'_> {
    /// Read the module file `file` as module `module`, once; a file that
    /// cannot be found, read or parsed is skipped.
    #[implements("FR-761-AC-1", "FR-761-AC-2")]
    fn open(&mut self, file: &Path, module: String) -> Option<(ApiModule, Vec<Item>)> {
        let file = file.canonicalize().ok()?;
        if !self.visited.insert(file.clone()) {
            return None;
        }
        let source = fs::read_to_string(&file).ok()?;
        let parsed = syn::parse_file(&source).ok()?;
        let module_path = if module.is_empty() {
            self.crate_name.to_owned()
        } else {
            format!("{}::{module}", self.crate_name)
        };
        if walk::test_only(&parsed.attrs) {
            return None;
        }
        self.api.modules.insert(module_path.clone());
        if module.is_empty() {
            self.api.paths.insert(module_path);
        }
        Some((ApiModule { file, module }, parsed.items))
    }
}

impl ModuleVisitor for ApiScan<'_> {
    type Ctx = ApiModule;
    type Stop = std::convert::Infallible;

    /// Record the module item, then scan its inline content or its file.
    #[implements("FR-356-AC-10", "FR-761-AC-1", "FR-761-AC-2")]
    fn module(
        &mut self,
        item: &syn::ItemMod,
        inline: bool,
        parent: &mut ApiModule,
    ) -> ControlFlow<Self::Stop, Entry<ApiModule>> {
        if walk::test_only(&item.attrs) {
            return ControlFlow::Continue(Entry::Skip);
        }
        let name = item.ident.to_string();
        let child = if parent.module.is_empty() {
            name.clone()
        } else {
            format!("{}::{name}", parent.module)
        };
        let crate_name = self.crate_name;
        self.api.modules.insert(format!("{crate_name}::{child}"));
        if is_public(&item.vis) {
            self.api.paths.insert(format!("{crate_name}::{child}"));
        }
        ControlFlow::Continue(if inline {
            Entry::Inline(ApiModule {
                file: parent.file.clone(),
                module: child,
            })
        } else {
            match module_file(&parent.file, &name, &item.attrs)
                .and_then(|path| self.open(&path, child))
            {
                Some((module, items)) => Entry::File(module, items),
                None => Entry::Skip,
            }
        })
    }

    #[implements("FR-356-AC-10", "FR-761-AC-1", "FR-761-AC-2")]
    fn item(&mut self, item: Item, ctx: &mut ApiModule) -> ControlFlow<Self::Stop> {
        if walk::item_attributes(&item).is_some_and(walk::test_only) {
            return ControlFlow::Continue(());
        }
        let module_path = if ctx.module.is_empty() {
            self.crate_name.to_owned()
        } else {
            format!("{}::{}", self.crate_name, ctx.module)
        };
        scan_item(
            self.crate_name,
            &module_path,
            item,
            self.dependencies,
            self.api,
        );
        ControlFlow::Continue(())
    }

    fn exit_module(&mut self, _: ApiModule, _: Option<&mut ApiModule>) -> ControlFlow<Self::Stop> {
        ControlFlow::Continue(())
    }
}

#[ix_trace_rs::string_edge]
#[implements("FR-761-AC-1", "FR-761-AC-2")]
fn scan_item(
    crate_name: &str,
    module: &str,
    item: Item,
    dependencies: &BTreeMap<String, String>,
    api: &mut PublicApi,
) {
    match item {
        Item::Fn(item) if is_public(&item.vis) => {
            add_path(api, module, &item.sig.ident.to_string())
        }
        Item::Struct(item) if is_public(&item.vis) => {
            let name = item.ident.to_string();
            add_path(api, module, &name);
            for field in item.fields {
                if is_public(&field.vis) && !walk::test_only(&field.attrs) {
                    if let Some(ident) = field.ident {
                        api.members
                            .insert((module.to_owned(), name.clone(), ident.to_string()));
                    }
                }
            }
        }
        Item::Enum(item) if is_public(&item.vis) => add_path(api, module, &item.ident.to_string()),
        Item::Type(item) if is_public(&item.vis) => add_path(api, module, &item.ident.to_string()),
        Item::Const(item) if is_public(&item.vis) => add_path(api, module, &item.ident.to_string()),
        Item::Static(item) if is_public(&item.vis) => {
            add_path(api, module, &item.ident.to_string())
        }
        Item::Trait(item) if is_public(&item.vis) => add_path(api, module, &item.ident.to_string()),
        Item::Use(item) => {
            let public = is_public(&item.vis);
            let mut exported = Vec::new();
            flatten_use(&item.tree, &mut exported);
            for (source, alias) in exported {
                if source.ends_with("::*") {
                    let source_module = source.trim_end_matches("::*");
                    let destination = module.to_owned();
                    api.wildcard_imports.push((
                        module.to_owned(),
                        destination,
                        resolve_use_path(crate_name, module, source_module, dependencies),
                        public,
                    ));
                } else {
                    let source = resolve_use_path(crate_name, module, &source, dependencies);
                    let imports = if public {
                        &mut api.reexports
                    } else {
                        &mut api.imports
                    };
                    imports.insert(format!("{module}::{alias}"), source);
                }
            }
        }
        Item::Impl(item) if item.trait_.is_none() => {
            let syn::Type::Path(type_path) = &*item.self_ty else {
                return;
            };
            let type_path = type_path
                .path
                .segments
                .iter()
                .map(|segment| segment.ident.to_string())
                .collect::<Vec<_>>()
                .join("::");
            let type_path = resolve_use_path(crate_name, module, &type_path, dependencies);
            let Some((type_module, type_name)) = type_path.rsplit_once("::") else {
                return;
            };
            for member in item.items {
                match member {
                    syn::ImplItem::Fn(method)
                        if is_public(&method.vis) && !walk::test_only(&method.attrs) =>
                    {
                        api.members.insert((
                            type_module.to_owned(),
                            type_name.to_owned(),
                            method.sig.ident.to_string(),
                        ));
                    }
                    _ => {}
                }
            }
        }
        _ => {}
    }
}

#[ix_trace_rs::string_edge]
#[implements("FR-356-AC-10")]
fn flatten_use(tree: &UseTree, out: &mut Vec<(String, String)>) {
    for leaf in arch_lint::walk::use_leaves(tree) {
        let prefix = leaf
            .prefix
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>()
            .join("::");
        match leaf.kind {
            UseLeafKind::Name(name) => {
                let ident = name.ident.to_string();
                let alias = if ident == "self" {
                    prefix.rsplit("::").next().unwrap_or(&prefix).to_owned()
                } else {
                    ident.clone()
                };
                let source = if ident == "self" {
                    prefix
                } else if prefix.is_empty() {
                    ident
                } else {
                    format!("{prefix}::{ident}")
                };
                out.push((source, alias));
            }
            UseLeafKind::Rename(rename) => {
                let ident = rename.ident.to_string();
                let source = if prefix.is_empty() {
                    ident
                } else {
                    format!("{prefix}::{ident}")
                };
                out.push((source, rename.rename.to_string()));
            }
            UseLeafKind::Glob(_) => out.push((
                format!("{prefix}::*"),
                prefix.rsplit("::").next().unwrap_or(&prefix).to_owned(),
            )),
        }
    }
}

#[ix_trace_rs::string_edge]
fn module_file(parent: &Path, name: &str, attributes: &[syn::Attribute]) -> Option<PathBuf> {
    for attribute in attributes {
        if attribute.path().is_ident("path") {
            if let Ok(path) = attribute.parse_args::<syn::LitStr>() {
                return Some(parent.parent()?.join(path.value()));
            }
        }
    }
    let directory = parent.parent()?;
    let parent_name = parent.file_name().and_then(|name| name.to_str())?;
    let base = if parent_name == "lib.rs" || parent_name == "mod.rs" {
        directory.to_path_buf()
    } else {
        directory.join(parent.file_stem()?)
    };
    let file = base.join(format!("{name}.rs"));
    if file.is_file() {
        return Some(file);
    }
    let nested = base.join(name).join("mod.rs");
    nested.is_file().then_some(nested)
}

fn add_path(api: &mut PublicApi, crate_name: &str, item: &str) {
    api.paths.insert(format!("{crate_name}::{item}"));
}

fn is_public(visibility: &Visibility) -> bool {
    matches!(visibility, Visibility::Public(_))
}

#[implements("FR-761-AC-1", "FR-761-AC-2")]
fn accessor_resolves(api: &PublicApi, module: &str, accessor: &str) -> bool {
    let path = format!("{module}::{accessor}");
    if resolve_public_path(api, &path).is_some() {
        return true;
    }
    let Some((type_path, member)) = path.rsplit_once("::") else {
        return false;
    };
    let Some(type_path) = resolve_public_path(api, type_path) else {
        return false;
    };
    let Some((module, type_name)) = type_path.rsplit_once("::") else {
        return false;
    };
    api.members
        .contains(&(module.to_owned(), type_name.to_owned(), member.to_owned()))
}

/// The public path `path` names: each segment from the first is resolved
/// in turn under its resolved parent.
#[implements("FR-356-AC-10", "FR-761-AC-1", "FR-761-AC-2")]
fn resolve_public_path(api: &PublicApi, path: &str) -> Option<String> {
    resolve_step(
        api,
        InternalStep::Public(path.to_owned()),
        &mut BTreeSet::new(),
    )
}

/// The item path `path` stands for inside the crate, following re-exports
/// and imports; each path of `visited` is tried once.
#[implements("FR-356-AC-10")]
fn resolve_internal_path(
    api: &PublicApi,
    path: &str,
    visited: &mut BTreeSet<String>,
) -> Option<String> {
    resolve_step(api, InternalStep::Resolve(path.to_owned()), visited)
}

#[implements("FR-356-AC-10", "FR-761-AC-1", "FR-761-AC-2")]
fn resolve_step(
    api: &PublicApi,
    step: InternalStep,
    visited: &mut BTreeSet<String>,
) -> Option<String> {
    let mut resolver = InternalPath {
        api,
        visited,
        resolved: None,
    };
    match filament_walk::walk(&mut resolver, step) {
        ControlFlow::Continue(()) => resolver.resolved,
        ControlFlow::Break(()) => None,
    }
}

/// One step of [`resolve_internal_path`]: resolve a path, or join a name to
/// the parent path just resolved and resolve that.
enum InternalStep {
    Resolve(String),
    Join(String),
    Public(String),
    PublicJoin(String),
    RequireDeclaration,
}

struct InternalPath<'a> {
    api: &'a PublicApi,
    visited: &'a mut BTreeSet<String>,
    /// The path the last finished resolution reached.
    resolved: Option<String>,
}

impl filament_walk::Walk for InternalPath<'_> {
    type Node = InternalStep;
    type Frame = ();
    /// A path that resolves to nothing.
    type Stop = ();

    #[implements("FR-356-AC-10", "FR-761-AC-1", "FR-761-AC-2")]
    fn enter(
        &mut self,
        step: InternalStep,
        children: &mut filament_walk::Children<'_, InternalStep>,
    ) -> ControlFlow<()> {
        let mut path = match step {
            InternalStep::Public(path) => {
                if let Some((parent, name)) = path.rsplit_once("::") {
                    children.push(InternalStep::Public(parent.to_owned()));
                    children.push(InternalStep::PublicJoin(name.to_owned()));
                } else if self.api.paths.contains(&path) {
                    self.resolved = Some(path);
                } else {
                    return ControlFlow::Break(());
                }
                return ControlFlow::Continue(());
            }
            InternalStep::RequireDeclaration => {
                return if self
                    .resolved
                    .as_ref()
                    .is_some_and(|path| self.api.paths.contains(path))
                {
                    ControlFlow::Continue(())
                } else {
                    ControlFlow::Break(())
                };
            }
            InternalStep::PublicJoin(name) => {
                let Some(parent) = self.resolved.take() else {
                    return ControlFlow::Break(());
                };
                let binding = format!("{parent}::{name}");
                if self.api.paths.contains(&binding) {
                    self.resolved = Some(binding);
                } else {
                    let Some(source) = self.api.reexports.get(&binding) else {
                        return ControlFlow::Break(());
                    };
                    children.push(binding_step(self.api, &binding, source));
                    children.push(InternalStep::RequireDeclaration);
                }
                return ControlFlow::Continue(());
            }
            InternalStep::Resolve(path) => path,
            InternalStep::Join(name) => {
                let Some(parent) = self.resolved.take() else {
                    return ControlFlow::Break(());
                };
                format!("{parent}::{name}")
            }
        };
        loop {
            if !self.visited.insert(path.clone()) {
                return ControlFlow::Break(());
            }
            let api = self.api;
            if api.paths.contains(&path) || api.modules.contains(&path) {
                self.resolved = Some(path);
                return ControlFlow::Continue(());
            }
            if let Some(source) = api.reexports.get(&path).or_else(|| api.imports.get(&path)) {
                if crosses_crate(api, &path, source) {
                    children.push(InternalStep::Public(source.clone()));
                    return ControlFlow::Continue(());
                }
                path.clone_from(source);
                continue;
            }
            let Some((parent, name)) = path.rsplit_once("::") else {
                return ControlFlow::Break(());
            };
            children.push(InternalStep::Resolve(parent.to_owned()));
            children.push(InternalStep::Join(name.to_owned()));
            return ControlFlow::Continue(());
        }
    }

    fn exit(&mut self, (): ()) -> ControlFlow<()> {
        ControlFlow::Continue(())
    }
}

#[implements("FR-761-AC-1", "FR-761-AC-2")]
fn binding_step(api: &PublicApi, binding: &str, source: &str) -> InternalStep {
    if !crosses_crate(api, binding, source) {
        InternalStep::Resolve(source.to_owned())
    } else {
        InternalStep::Public(source.to_owned())
    }
}

#[implements("FR-761-AC-1", "FR-761-AC-2")]
fn crosses_crate(api: &PublicApi, binding: &str, source: &str) -> bool {
    let owner = source.split("::").next().unwrap_or("");
    binding.split("::").next() != Some(owner) && api.paths.contains(owner)
}

#[ix_trace_rs::string_edge]
#[implements("FR-761-AC-1", "FR-761-AC-2")]
fn resolve_use_path(
    crate_name: &str,
    owner: &str,
    source: &str,
    dependencies: &BTreeMap<String, String>,
) -> String {
    let (first, rest) = source.split_once("::").unwrap_or((source, ""));
    if let Some(target) = dependencies.get(first) {
        return if rest.is_empty() {
            target.clone()
        } else {
            format!("{target}::{rest}")
        };
    }
    let mut path: Vec<_> = owner.split("::").collect();
    for segment in source.split("::") {
        match segment {
            "crate" => path = vec![crate_name],
            "self" => {}
            "super" => {
                if path.len() > 1 {
                    path.pop();
                }
            }
            name => path.push(name),
        }
    }
    path.join("::")
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    fn external_fixture(facade: &str, owner: &str) -> PublicApi {
        let directory = tempfile::tempdir().expect("fixture directory");
        let root = directory.path().join("lib.rs");
        let dependency = directory.path().join("dependency.rs");
        fs::write(&root, facade).expect("write facade fixture");
        fs::write(&dependency, owner).expect("write owner fixture");
        let sources = CrateSources {
            roots: [
                ("sample".to_owned(), root),
                ("physical_owner".to_owned(), dependency),
            ]
            .into(),
            dependencies: [(
                "sample".to_owned(),
                [("external_dep".to_owned(), "physical_owner".to_owned())].into(),
            )]
            .into(),
        };
        public_apis(&sources, ["sample"].into_iter())
    }

    #[test]
    #[trace("TC-2145", "FR-761-AC-1", "FR-761-AC-2")]
    fn named_external_reexports_resolve_only_declared_dependencies() {
        let api = external_fixture(
            "pub use external_dep::Known as Export;
\
             use external_dep::Known as Imported;
\
             pub use Imported as ViaImport;
\
             pub use external_dep::Absent as AbsentItem;
\
             pub use absent_dep::Unknown as MissingDependency;
\
             pub use crate::missing::Unknown as MissingLocal;
\
             use external_dep::Private;
",
            "pub struct Known { pub field: u8 } impl Known { pub fn method() {} } pub struct Private;",
        );
        for accessor in [
            "Export",
            "Export::field",
            "Export::method",
            "ViaImport::field",
        ] {
            assert!(accessor_resolves(&api, "sample", accessor), "{accessor}");
        }
        for accessor in [
            "AbsentItem",
            "MissingDependency",
            "MissingLocal",
            "Private",
            "Export::unknown",
        ] {
            assert!(!accessor_resolves(&api, "sample", accessor), "{accessor}");
        }
    }

    #[test]
    #[trace("TC-2145", "FR-761-AC-1", "FR-761-AC-2")]
    fn external_exports_follow_aliases_and_globs_without_private_namesakes() {
        let api = external_fixture(
            "pub use external_dep::exported as facade; pub use external_dep::exported::*; pub use external_dep::hidden::Thing as PrivatePath;",
            "mod hidden { pub struct Thing { pub field: u8 } impl Thing { pub fn method() {} } }
\
             mod collision { pub struct Thing { pub wrong: u8 } }
\
             pub mod exported { pub use crate::hidden::Thing as Renamed; }",
        );
        for module in ["sample", "sample::facade"] {
            for accessor in ["Renamed", "Renamed::field", "Renamed::method"] {
                assert!(
                    accessor_resolves(&api, module, accessor),
                    "{module}::{accessor}"
                );
            }
            assert!(!accessor_resolves(&api, module, "Renamed::wrong"));
        }
        assert!(!accessor_resolves(&api, "sample", "PrivatePath"));
        assert!(!accessor_resolves(&api, "sample", "PrivatePath::field"));
    }

    #[test]
    #[trace("TC-2145", "FR-761-AC-2")]
    fn external_private_globs_and_test_only_members_are_not_export_evidence() {
        let api = external_fixture(
            "pub use external_dep::hidden::*; pub use external_dep::Thing;",
            "mod hidden { pub struct Secret; } pub struct Thing;
\
             impl Thing { pub fn shipped_member() {} }
\
             #[cfg(test)] impl Thing { pub fn test_member() {} }
\
             #[cfg(any(test, feature = \"test-support\"))] impl Thing { pub fn supported_member() {} }",
        );
        assert!(!accessor_resolves(&api, "sample", "Secret"));
        assert!(!accessor_resolves(&api, "sample", "Thing::test_member"));
        assert!(!accessor_resolves(
            &api,
            "sample",
            "Thing::supported_member"
        ));
        assert!(accessor_resolves(&api, "sample", "Thing::shipped_member"));
    }

    #[test]
    #[trace("TC-2145", "FR-761-AC-1", "FR-761-AC-2")]
    fn exported_methods_exclude_test_and_support_only_attributes() {
        let api = external_fixture(
            "pub use external_dep::Thing as Renamed; pub mod facade { pub use external_dep::*; }",
            r#"pub struct Thing;
               impl Thing {
                   pub fn shipped_member() {}
                   #[cfg(test)] pub fn test_member() {}
                   #[cfg(feature = "test-support")] pub fn supported_member() {}
                   #[cfg(any(test, feature = "test-support"))] pub fn either_member() {}
               }"#,
        );
        for (module, name) in [("sample", "Renamed"), ("sample::facade", "Thing")] {
            assert!(accessor_resolves(
                &api,
                module,
                &format!("{name}::shipped_member")
            ));
            for member in ["test_member", "supported_member", "either_member"] {
                assert!(
                    !accessor_resolves(&api, module, &format!("{name}::{member}")),
                    "{module}::{name}::{member}"
                );
            }
        }
    }

    #[test]
    #[trace("TC-2145", "FR-761-AC-1", "FR-761-AC-2")]
    fn exported_named_fields_keep_only_shipped_public_members() {
        let api = external_fixture(
            "pub use external_dep::Named as Renamed; pub mod facade { pub use external_dep::*; }",
            r#"pub struct Named {
                   pub shipped: u8,
                   #[cfg(test)] pub test_field: u8,
                   #[cfg(feature = "test-support")] pub supported_field: u8,
                   private: u8,
               }
"#,
        );
        for (module, named) in [("sample", "Renamed"), ("sample::facade", "Named")] {
            assert!(accessor_resolves(
                &api,
                module,
                &format!("{named}::shipped")
            ));
            for member in ["test_field", "supported_field", "private"] {
                assert!(
                    !accessor_resolves(&api, module, &format!("{named}::{member}")),
                    "{module}::{named}::{member}"
                );
            }
        }
    }

    #[test]
    #[trace("TC-2145", "FR-761-AC-2")]
    fn private_imports_resolve_inherent_impls_without_exporting_bindings() {
        let directory = tempfile::tempdir().expect("fixture directory");
        let root = directory.path().join("lib.rs");
        fs::write(
            &root,
            "pub struct Thing;\n\
             mod extension { use crate::Thing; impl Thing { pub fn extra() {} } pub struct Hidden; impl Hidden { pub fn hidden_extra() {} } }\n\
             pub mod visible { use crate::Thing as Imported; impl Imported { pub fn aliased() {} } }\n\
             mod glob_extension { use crate::*; impl Thing { pub fn glob_extra() {} } }\n",
        )
        .expect("write crate fixture");

        let api = public_api("sample", &root);

        assert!(accessor_resolves(&api, "sample", "Thing::extra"));
        assert!(accessor_resolves(&api, "sample", "Thing::aliased"));
        assert!(accessor_resolves(&api, "sample", "Thing::glob_extra"));
        assert!(!accessor_resolves(
            &api,
            "sample::visible",
            "Imported::aliased"
        ));
        assert!(!accessor_resolves(
            &api,
            "sample::extension",
            "Thing::extra"
        ));
        assert!(!accessor_resolves(
            &api,
            "sample::extension",
            "Hidden::hidden_extra"
        ));
        assert!(!accessor_resolves(&api, "sample", "Hidden"));
        assert!(!accessor_resolves(&api, "sample", "Thing::hidden_extra"));
    }

    #[test]
    #[trace("TC-2145", "FR-761-AC-2")]
    fn glob_reexports_resolve_public_members_at_the_export_path() {
        let directory = tempfile::tempdir().expect("fixture directory");
        let root = directory.path().join("lib.rs");
        fs::write(
            &root,
            "pub mod owners { pub mod inner { pub struct Thing { pub field: u8 } impl Thing { pub fn act() {} } } }\n\
             pub mod facade { pub use crate::owners::inner::*; }\n\
             mod private { pub struct Hidden; }\n\
             pub mod visible { use crate::private::*; }\n",
        )
        .expect("write crate fixture");

        let api = public_api("sample", &root);

        assert!(accessor_resolves(&api, "sample::facade", "Thing::field"));
        assert!(accessor_resolves(&api, "sample::facade", "Thing::act"));
        assert!(!accessor_resolves(&api, "sample::visible", "Hidden"));
    }

    #[test]
    #[trace("TC-2145", "FR-761-AC-2")]
    fn named_reexports_resolve_members_without_exposing_private_paths() {
        let directory = tempfile::tempdir().expect("fixture directory");
        let root = directory.path().join("lib.rs");
        fs::write(
            &root,
            "mod implementation { pub struct Thing { pub field: u8, hidden: u8 } impl self::Thing { pub fn act() {} fn secret() {} } }\n\
             pub use implementation::Thing as Exported;\n\
             mod extensions { impl crate::Exported { pub fn outside() {} } }\n\
             mod collision { pub struct Thing { pub unrelated: u8 } }\n\
             pub mod facade { pub use crate::Exported as Renamed; }\n",
        )
        .expect("write crate fixture");

        let api = public_api("sample", &root);

        assert!(accessor_resolves(&api, "sample", "Exported::field"));
        assert!(accessor_resolves(&api, "sample::facade", "Renamed::act"));
        assert!(accessor_resolves(
            &api,
            "sample::facade",
            "Renamed::outside"
        ));
        assert!(!accessor_resolves(&api, "sample", "Exported::hidden"));
        assert!(!accessor_resolves(&api, "sample", "Exported::secret"));
        assert!(!accessor_resolves(&api, "sample", "Exported::unrelated"));
        assert!(!accessor_resolves(
            &api,
            "sample::implementation",
            "Thing::act"
        ));
    }

    #[test]
    #[trace("TC-2145", "FR-761-AC-2")]
    fn glob_reexports_follow_private_sources_and_public_module_aliases() {
        let directory = tempfile::tempdir().expect("fixture directory");
        let root = directory.path().join("lib.rs");
        fs::write(
            &root,
            "mod owners { pub struct Thing { pub field: u8 } mod hidden { pub struct Secret; } pub mod nested { pub struct Item; } }\n\
             pub mod facade { pub use crate::owners::*; }\n\
             pub use facade as exported;\n\
             pub mod downstream { pub use crate::exported::*; }\n",
        )
        .expect("write crate fixture");

        let api = public_api("sample", &root);

        assert!(accessor_resolves(&api, "sample::facade", "Thing::field"));
        assert!(accessor_resolves(
            &api,
            "sample::downstream",
            "Thing::field"
        ));
        assert!(accessor_resolves(&api, "sample::exported::nested", "Item"));
        assert!(!accessor_resolves(&api, "sample::facade::hidden", "Secret"));
        assert!(!accessor_resolves(&api, "sample::owners", "Thing::field"));
    }

    /// FR-356-AC-10: a public path whose re-export leads through 100,000
    /// nested parent resolutions (`m0` imports `m1::T`, which imports
    /// `m2::T`, ...) resolves on a 512 KiB stack to the named terminal.
    #[test]
    #[trace("TC-3246", "FR-356-AC-10")]
    fn a_100000_deep_resolution_chain_runs_on_a_small_stack() {
        const DEEP: usize = 100_000;
        let resolved = std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                let mut api = PublicApi::default();
                api.paths.extend(["c".to_owned(), "end".to_owned()]);
                api.reexports.insert("c::T".to_owned(), "m0::T".to_owned());
                for index in 0..DEEP {
                    api.imports
                        .insert(format!("m{index}"), format!("m{}::T", index + 1));
                }
                api.modules.insert(format!("m{DEEP}"));
                api.reexports
                    .insert(format!("m{DEEP}::T"), format!("r{}", DEEP - 1));
                for index in 0..DEEP {
                    api.modules.insert(format!("r{index}"));
                    let next = index
                        .checked_sub(1)
                        .map_or_else(|| "end".to_owned(), |below| format!("r{below}"));
                    api.reexports.insert(format!("r{index}::T"), next);
                }
                (
                    resolve_internal_path(&api, "m0::T", &mut BTreeSet::new()),
                    resolve_public_path(&api, "c::T"),
                )
            })
            .expect("spawn the small-stack thread")
            .join()
            .expect("the small-stack thread finishes");
        assert_eq!(resolved, (Some("end".to_owned()), Some("end".to_owned())));
    }
}
