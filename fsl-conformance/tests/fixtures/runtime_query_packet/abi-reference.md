Independent compiler-layout reference facts for the frozen RUN007 authoring profile; not native query output.

Selected dependency source: filament-observation1e4c2d27729ca86d614c00e9961ffb6734f23855, query.rs SHA25698925e8b8c26cb47080980b77546169d92b236da74d34eb89cb91d5ed4b2b879. Native query source explicitly charges size_of::<Joined>() and size_of::<Participation>(); no universal wire sizes are asserted.

Read-only standard ELF/DWARF inspection of the already compiled owner library:
 /home/peter/dev/worktrees/QSL-4169-runtime-block/target/debug/build/filament-observation/a4201fca2de4f1e9/out/libfilament_observation-a4201fca2de4f1e9.rlib
artifact SHA256c33aa75d37348e54b2e4672283e22a729e0c3f445e070221656a032e1d8caf11

ELF headers: ELF64, two's-complement little-endian, AMD x86-64.
DWARF compilation-unit producer: clang LLVM (rustc version1.100.0 (0ef1bc386 2026-11-09)).
Every matching Joined structure definition reports DW_AT_byte_size128/alignment8; every Participation definition reports byte_size136/alignment8. Matched native member names position/member_identity and the source query.rs607/404 declarations. Extract /tmp/QSL-4170-query-abi-dwarf-extract.txt; compact facts /tmp/QSL-4170-query-abi-layout.txt. readelf warnings about unavailable indexed address sections are retained in /tmp/QSL-4170-query-abi-readelf.stderr; no runtime addresses or query results were used, and the constant structure byte-size metadata was present and consistent.

Commands were standard readelf --debug-dump=info and --file-header, filtered for these type metadata/producer/header fields, and sha256sum. No Cargo/build, query/admission/owner function execution, source edit, wrapper, private runtime, code generation, or expected-output capture. This existing artifact supplies compiler/target ABI inputs J=128/P=136 only. Do not treat it as a universal normative size or claim other target/compiler layouts. Preserve the profile/source/artifact/hash provenance in the independently authored packet and derive query state_bytes from the published source formulas.

Given the author's independently derived formulas, this profile yields state_bytes first-window1170, second592, snapshot1160. These are arithmetic consequences of the supplied ABI inputs and authored raw facts, not sampled query observations. Full independent component/bundle/lineage/native wire and external identity/output_bytes still require the author's separate derivation. No complete oracle/PASS or common-corpus admission is claimed by this metadata handoff.
