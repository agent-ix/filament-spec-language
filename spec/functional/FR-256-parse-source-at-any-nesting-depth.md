---
id: FR-256
title: "Parse source at any nesting depth, bounded by S1's resource limits"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-027
    type: implements
  - target: ix://agent-ix/filament-spec-language/ADR-030
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/NFR-001
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-255
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-002
    type: traces_to
---
# FR-256: Parse source at any nesting depth, bounded by S1's resource limits

## Description

The complete-V1 lossless CST parser, `fsl_cst::parse`, which the `parse`
operation runs (FR-002), SHALL lex and parse source of any bracket nesting
and any chain length within S1's source-byte, token, syntax-node and
parser-visit bounds (ADR-030 D-4.1, NFR-001). `s1.work_units` counts only
discrete parser visits under R4; it is not shared evaluator work fuel. A
finite operation deadline also bounds total effort (FR-287).

## Behavior

1. **Iterative walk.** The lexer SHALL track open delimiters on an explicit
   heap stack, and the parser SHALL run its productions over an explicit
   heap frame stack, so that no lexing or parsing step uses native recursion
   whose depth grows with the input. Each stack SHALL grow by at most a
   constant per token or syntax node admitted by `s1.tokens`, `s1.nodes` or
   `s1.work_units`.
2. **Memo table.** The complete-V1 parser's memo table SHALL hold at most one
   entry per grammar production per token position.
3. **Resource limits.** S1 SHALL bound a unit by `s1.input_bytes`,
   `s1.tokens`, `s1.nodes` and `s1.work_units` parser visits (FR-255). When the next S1 admission would
   exceed one of them, S1 SHALL stop with `stage_limit_exceeded` naming that
   limit, its configured bound and needed count, and its setting (FR-286),
   located at the region S1's diagnostic names. Deadline stops use the
   common stop record and settle as `stopped`, never as a syntax result.
4. **Every source settles.** The S1 parser SHALL return a parse result or
   a parse diagnostic for every source within S1's configured limits,
   whatever its bracket nesting, operator chain length or `let`,
   `if … else` or prefix chain length.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-256-AC-1 | On a thread with a 512 KiB stack, the complete-V1 parser parses each of: brackets nested 100,000 deep around a literal, a `not` chain of 100,000, a `+` chain of 100,000 terms, an `else if` chain of 100,000 and a `let … in` chain of 100,000 when `s1.input_bytes`, `s1.tokens`, `s1.nodes` and the discrete parser-visit count admit the input and the finite deadline permits completion. | Test (TC-722) |
| FR-256-AC-2 | At the default S1 limits, each chain of AC-1 built to the longest length the defaults admit parses, and the same chain one element longer stops with `stage_limit_exceeded` naming `s1.tokens`, `s1.nodes` or the discrete `s1.work_units` visit count, with its configured bound and needed count. Raising `s1.tokens` or `s1.nodes` through FR-255's settings operation admits a chain limited by that setting when the finite deadline permits; the command caller cannot raise `s1.work_units`, so a chain limited by the internal parser-visit default remains refused. A direct `fsl_cst::SyntaxLimits` caller may set the parser visit bound through its builder. With `s1.nodes` at 200000 and every other S1 limit at its default, brackets nested to the depth the default token limit admits parse, and one pair deeper stops with `stage_limit_exceeded` naming `s1.tokens`, bound 100000 and the needed count. | Test (TC-723) |
| FR-256-AC-3 | `fsl_cst::SyntaxLimits` holds source bytes, tokens, nodes and a discrete parser-visit count, each set through its builder method, and no S1 outcome names a nesting depth. A parse of brackets nested 10,000 deep within the default byte, token and node limits succeeds. | Test (TC-723) |
| FR-256-AC-5 | The `parse` operation takes its S1 limits as the `fsl_cst::SyntaxLimits` its caller gives it, each used as given with no ceiling above it; FR-255's settings operation given no operand returns the command caller-limit defaults, including the internal `s1.work_units` default. A source nested 100,000 deep parses through the operation with `s1.input_bytes`, `s1.tokens` and `s1.nodes` raised through the settings operation, while `s1.work_units` remains at its internal default; the document exits 0. Under the defaults, a source that exceeds a reached S1 limit is refused `stage_limit_exceeded` naming the limit, configured bound and needed count, exit 22. A direct `fsl_cst::SyntaxLimits` caller may supply a different parser-visit bound through its builder; the command caller may not. | Test (TC-750) |

## Dependencies

- [ADR-030](../decisions/ADR-030-arbitrary-nesting-depth-no-fixed-caps.md)
  D-4.1 and D-6.
- [NFR-001](../non-functional/NFR-001-bound-syntax-work.md) sets S1's
  ceilings and defaults.
- [FR-255](FR-255-name-the-setting-that-raises-a-reached-limit.md) names
  each S1 setting.

## References

- FSpec FR-460, the ecosystem depth rule (Linear STD-143, which supersedes
  STD-125).
- Linear QSL-381.
