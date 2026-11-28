# Diff two texts faster — run-split WASM

[![make.fun](https://make.fun/badge/diff-speed-01-run-20261126.svg)](https://make.fun/bounty/diff-speed-01-run-20261126?utm_source=github&utm_medium=readme&utm_campaign=diff-speed-01-run-20261126)
[![Rank](https://make.fun/badge/diff-speed-01-run-20261126/xszee/diff-speed-01-run-20261126-bitset-main/rank.svg)](https://make.fun/bounty/diff-speed-01-run-20261126?utm_source=github&utm_medium=readme&utm_campaign=diff-speed-01-run-20261126)
[![Reward](https://make.fun/badge/diff-speed-01-run-20261126/xszee/diff-speed-01-run-20261126-bitset-main/reward.svg)](https://make.fun/bounty/diff-speed-01-run-20261126?utm_source=github&utm_medium=readme&utm_campaign=diff-speed-01-run-20261126)

A fast diff for the make.fun bounty "Diff two texts faster". The diff core
is hand-written WebAssembly (`diff.wat` → `diff.wasm`, compiled with wabt),
loaded by `solve.js`, and driven by `main.ts`.

## How it is fast

- **Zero-copy, no JSON in JavaScript.** `main.ts` reads `cases.json` as raw
  bytes and hands them to the WASM module, which scans the JSON structure
  itself, works on the strings' escaped bytes directly, and writes
  `answers.json` bytes straight out. No `JSON.parse`, no `JSON.stringify`,
  no JavaScript string objects for the lines.
- **Lines are compared as escaped bytes.** A line is the run of bytes up to
  the two-byte escape backslash-n, so two lines are equal as code units
  exactly when their escaped bytes are equal. No decoding, no interning.
- **Unique-line anchors split the work.** Lines that occur exactly once in
  each side are found with an open-addressed hash table (a hash hit is always
  confirmed by memcmp, so a collision never merges two lines). Anchors merge
  into runs — a run continues only while the old and new gaps are equal and
  every intervening line matches — and runs that cross each other are dropped
  on both sides. The middle is split at the first line of each uncrossed run
  of at least eight unique lines, and each piece is diffed alone by the exact
  Myers. With no split the whole middle gets one exact Myers.
- **SIMD128 scanning.** The JSON scan finds quotes and backslashes sixteen
  bytes at a time, and line comparisons use `v128` compares where they help.
- **Liftoff only.** The driver turns V8's incremental marking off and the
  WASM tier-up off, so no background TurboFan compile eats CPU while the
  clock runs.

## Exactness

The output is byte-identical to makefun-diff 1.0.0 on every input: the same
Myers greedy (deletion wins ties, no pruning, snake-following), the same
hunk format (three context lines, runs at most six kept lines apart share a
hunk), and the same `%` lines for a missing trailing newline. The anchor
split is a speed hint only — it never forces an alignment the reference
would not take, because a split point is a run of lines that can be matched
nowhere else, and crossed runs are dropped rather than forced. Verified
against the reference on 1,227 generated cases (edge cases, random cases,
and 1,000 cases from the kit generator) with zero mismatches, and the
practice set grades 4/4.

## Files

- `diff.wat` — the WebAssembly source, hand-written.
- `diff.wasm` — the compiled module, loaded by `solve.js`. Rebuild it with
  `wat2wasm diff.wat -o diff.wasm` (wabt).
- `solve.js` — loads the module and exposes `run(input)` (the contract)
  and `runBatch(casesBuffer)` (the fast whole-file path `main.ts` uses).
- `main.ts` — the driver the harness runs.
