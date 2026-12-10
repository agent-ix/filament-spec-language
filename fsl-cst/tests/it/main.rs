// SPDX-License-Identifier: AGPL-3.0-or-later
//! Single integration-test binary for `fsl-cst`, following the
//! same `it` pattern the root crate uses (`tests/it/main.rs`) --
//! one link step per `cargo test` invocation instead of one per file.

mod abstraction_declaration;
mod aggregate_atom;
mod aggregate_connectives;
mod annotated_let;
mod claim_syntax;
mod complete_cst;
mod complete_grammar;
mod composition_declaration;
mod cst_identity;
mod decimal_constructor;
mod deep_sources;
mod expression_syntax;
mod format_properties;
mod formatter_style;
mod guarantee_declaration;
mod hybrid_declaration;
mod hyper_clause;
mod induction_declaration;
mod limit_messages;
mod limits;
mod model_source;
mod model_unit;
mod nesting_levels;
mod parser_backlog;
mod probabilistic;
mod production_analysis_forms;
mod production_core;
mod production_protocol_forms;
mod production_source_forms;
mod production_value_forms;
mod protocol_memory_refinement;
mod readme_snippets;
mod relation_clause;
mod reserved_declaration_names;
mod selection;
mod soft_keyword_operands;
mod source_bytes;
mod source_map;
mod source_refusal;
mod standard_forms;
mod state_graph_claim;
mod syntax_messages;
mod synthesis_verify;
mod taskset;
mod terminal_declaration;
mod time_declaration;
mod value_declarations;
