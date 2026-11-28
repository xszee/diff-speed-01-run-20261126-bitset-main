// main.ts — the driver the harness runs: `node /bot/main.ts` (node 22).
// It reads every case from /input/cases.json (or MAKEFUN_INPUT_DIR),
// answers them all in one WASM call through solve.js's runBatch, and writes
// /output/answers.json (or MAKEFUN_OUTPUT_DIR): a JSON array of the
// answers, one per case and in the cases' order. No JSON parsing or
// stringifying happens in JavaScript — the WASM module scans the raw bytes
// of cases.json itself and writes the answer bytes directly. Inside, the
// module trims the common prefix and suffix, splits the middle at runs of
// lines that occur exactly once on each side, and diffs each piece with the
// exact Myers, so the output is byte-identical to makefun-diff 1.0.0.

import { readFileSync, writeFileSync, mkdirSync } from 'node:fs';
import { join } from 'node:path';
import { setFlagsFromString } from 'node:v8';

// V8's incremental marking off, set before solve.js is imported so all of
// its work runs under it (the house baseline runs the same way, and an
// entry may tune V8's flags too). The WASM tier-up is also off, so the
// module stays on Liftoff: no background TurboFan compile eating CPU
// while the clock runs.
setFlagsFromString('--no-incremental-marking');
setFlagsFromString('--no-wasm-tier-up');

/** solve.js, imported by its URL (a .js module carries no types) and typed by its contract. */
const { runBatch } = (await import(new URL('./solve.js', import.meta.url).href)) as {
  runBatch: (cases: Buffer) => Promise<Buffer>;
};

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

let cases;
try {
  cases = readFileSync(join(INPUT_DIR, 'cases.json'));
} catch (err) {
  throw new Error(`cannot read ${join(INPUT_DIR, 'cases.json')}: ${err.message}`);
}
// One WASM call for the whole file, instead of one run() per case: the
// module reads the cases and writes the answers itself, so the per-case
// JSON round trip never happens.
const answers = await runBatch(cases);
mkdirSync(OUTPUT_DIR, { recursive: true });
writeFileSync(join(OUTPUT_DIR, 'answers.json'), answers);
