---
id: TC-2872
title: "Target results over an export enter as trusted evidence"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-1022
    type: verifies
---
# TC-2872: Target results over an export enter as trusted evidence

## Description

Verify proof intake, counterexample replay, binding of evidence to the
original export, and the refusals of evidence intake. Scope: FR-1022-AC-1,
AC-2 and AC-4 to AC-23; AC-3 withdraws the admission-only pending-capability
stopgap. Steps 4 to 9, 19 and 21 hold offline; steps 1, 2, 10 to 18 and
20 need the real tool host (Lean with `lean4checker`, TLC) named in the pull
request.

## Test Procedure

1. Submit a Lean artifact proving `Ob_Low`; have the host-configured Lean child compile it, then check the resulting olean with FSL's structural checks and replay its declarations with the host-configured `lean4checker` for the same runtime-reported Lean release. Repeat with the configured Lean toolchain or `lean4checker` absent, unprobeable, and with a checker for a different Lean release. Verify the used versions appear in the trust base, that the child's stdout and exit status do not decide the verdict, and that successful binding does not return the withdrawn pending-capability refusal.
2. Submit a TLC trace of a seeded violation, then an edited trace; verify the settled result replaces the withdrawn pending-capability refusal.
3. Submit evidence for an `unrepresented` record and for a stale package key.
4. Submit evidence with `trace` and `export` members, with an unknown member, and with a mistyped `trace` or `export` (AC-4).
5. Submit a nested `export` with `output`, with `observer`, without the obligation, and with the other tool's profile (AC-5).
6. Submit a stale package beside an unrepresented record (AC-6).
7. Re-derive the export for each tool and compare with the ordinary export of the same request (AC-7).
8. Alter the `package` member in each of its members, add a member, bump the source revision, and reorder its keys (AC-8).
9. Submit evidence over a program with an unlowered construct and over one whose export limit is reached (AC-9).
10. Submit Lean artifacts with extra imports, a missing, wrongly typed or non-theorem `Pf_<m>`, an unfolded or metadata-wrapped statement (AC-10, AC-11).
11. Submit Lean artifacts with `sorry`, a declared axiom, `native_decide`, and a dead forbidden lemma (AC-12).
12. Submit a Lean artifact that plants a link, FIFO and extra olean beside its own olean, and one whose replay is rejected (AC-13).
13. Read a proved result's certification, trust base and assumptions (AC-14).
14. Run the Lean route on a host without the sandbox (AC-15).
15. Submit TLC configurations outside the closed grammar, with a missing check definition, and a complete and an erroring run (AC-16, AC-17).
16. Submit a trace that replays, one that does not and one with an undecodable value (AC-18).
17. Give each of the four `export_evidence.*` settings on the evidence route and on routes that do not read them, reach each limit, and give one in `export.limits` and `--limit` (AC-19).
18. Present TLC with a runtime-reported version different from an earlier run and the required JSON trace interface; verify the run is allowed and that version appears in the trust base. Also present TLC without that interface. Present the configured Lean compiler and checker and verify their runtime-reported releases are recorded, then present a checker for a different Lean release, a tool with a failed version probe, a tool that vanishes after a passing probe, `apalache` and `tlaps` (AC-20).
19. For both `artifact` and `trace`, verify `./artifact` and `./trace` are accepted when they resolve to regular in-root files. Submit an absolute path, a `..` component, a symbolic link in an intermediate or final component, a directory and an oversized file; each refuses at its own member. Verify resolution opens the request directory and resolves each component relative to its held descriptor without following symlinks (or uses equivalent whole-path rooted no-symlink resolution). Replace the named path after the final file descriptor is opened: the reader checks regular-file type and metadata size on that descriptor and copies from that same descriptor with the per-file cap, so replacement cannot redirect the copy (AC-21).
20. Read the result wire and exit code of each outcome (AC-22).
21. Submit `apalache` and `tlaps` with and without a `trace`, and a bound package with an absent tool and a nonexistent artifact (AC-23).

## Expected Results

- Step 1: `proved`, `trusted`, never `certified` only after FSL's olean checks and the host-configured `lean4checker` replay for the compiler's runtime-reported Lean release accept; the Lean child's output and exit status do not decide the verdict. The used runtime versions appear in the trust base. `tool-unavailable`, exit 21 when a configured Lean tool is absent or cannot be probed, or when the checker is incompatible. A successfully bound request does not receive the withdrawn pending-capability refusal.
- Step 2: `refuted` after replay; nothing for the edited trace, and no pending-capability refusal for either bound input.
- Step 3: `invalid-value` at each member.
- Step 4: the two members are admitted; the unknown member and each mistyped member refuse at themselves.
- Step 5: `invalid-value` at `/export_evidence/export/<member>`; nothing is probed or read.
- Step 6: the obligation refusal comes first.
- Step 7: package, records, text and name map equal the ordinary export's.
- Step 8: each change refuses at `/export_evidence/package`; the reordered package binds.
- Step 9: the export's own outcome, exit 21 and exit 22, unchanged.
- Steps 10 to 12: refusal at `/export_evidence/artifact` (replay rejection included); `tool-unavailable` naming `lean4checker` when it is absent; the planted files ignored.
- Step 13: `trusted`; the trust base and assumptions as FR-1022 states.
- Step 14: `tool-unavailable` naming `sandbox`, exit 21.
- Step 15: refusal at `/export_evidence/artifact` for each bad configuration; `proved` unbounded or bounded; `failed` exit 30 for an erroring run.
- Step 16: `refuted` only for the replaying trace; `inconclusive` exit 22 otherwise.
- Step 17: applied on the evidence route, refused by name elsewhere; `incomplete` exit 22 naming the setting; the double setting refused `invalid-request`.
- Step 18: TLC with a new runtime-reported version is used if it exposes the required interface, and that version appears in the trust base without comparison to a static version or executable-hash allowlist; without the interface it settles `tool-unavailable`, exit 21. The configured Lean and checker versions appear in the trust base; an incompatible checker or failed version probe settles `tool-unavailable`, exit 21. A tool that vanishes after its passing probe settles `failed`, exit 30; `apalache` and `tlaps` settle `unsupported-requested-capability`, exit 21.
- Step 19: `./artifact` and `./trace` are accepted when they resolve to regular in-root files; each absolute path, parent traversal, intermediate/final symlink, non-regular file and oversized artifact/trace refuses at the member. Resolution is rooted at the opened request-directory descriptor and every component is resolved relative to held descriptors without following symlinks (or uses equivalent whole-path rooted no-symlink resolution). The opened file descriptor is checked for type and metadata size before reading, then the same descriptor is copied under the per-file cap; replacing the path cannot redirect the read.
- Step 20: the result members and exit codes of FR-1022's table.
- Step 21: `unsupported-requested-capability` naming the tool before any probe; `tool-unavailable` with no artifact read.
