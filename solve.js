// solve.js — the diff entry's public face.
//
// The work is done by diff.wasm (hand-written WebAssembly, compiled from
// diff.wat in this repo). This module loads it once, lazily, and exposes
// run(input), which returns exactly what makefun-diff 1.0.0 returns for
// { old, new } as one JSON string.
//
// How it works: the two input strings are JSON-stringified and handed to
// the WASM function diff_pair, which works on the escaped bytes directly —
// a line is the run of bytes up to the two-byte escape backslash-n, so no
// decoding and no JavaScript string objects are ever built for the lines.
// diff_pair trims the common prefix and suffix, then splits the middle at
// runs of lines that occur exactly once on each side (found with a hash
// table, a hit always confirmed by memcmp), dropping runs that cross, and
// diffs each piece with the exact Myers; with no split the whole middle
// gets one exact Myers, which is the reference's own search. diff_pair
// returns the patch as a JSON string, which run parses back into the
// array. The module also exposes runBatch for main.ts, which processes a
// whole cases.json file in one WASM call without any JSON parsing.
//
// The WASM module is loaded from the file next to this one. Node's
// WebAssembly.instantiate reads the file synchronously at first use, and
// the module is compiled once and reused for every call.
import { readFileSync } from 'node:fs';
import { fileURLToPath } from 'node:url';
import { dirname, join } from 'node:path';

const dir = dirname(fileURLToPath(import.meta.url));
const wasmPath = join(dir, 'diff.wasm');

let instancePromise = null;
let instance = null;

function load() {
  if (instance) return Promise.resolve(instance);
  if (!instancePromise) {
    instancePromise = WebAssembly.instantiate(readFileSync(wasmPath), {}).then(
      (result) => {
        instance = result.instance;
        return instance;
      },
    );
  }
  return instancePromise;
}

// Write a JavaScript string's UTF-8 bytes into the WASM memory at ptr and
// return the byte length. encodeInto writes straight into the memory, so
// run() pays for no intermediate Uint8Array per call. The encoder and
// decoder are created once, not per call, so a batch of cases does not pay
// for them again.
const encoder = new TextEncoder();
const decoder = new TextDecoder();

function writeUtf8(mem, ptr, s) {
  return encoder.encodeInto(s, mem.subarray(ptr)).written;
}

// The WASM memory layout (see diff.wat): the input scratch starts at 0,
// the output starts at 0x1800000 (24 MiB), and a fixed scratch area sits
// at 0x1F00000. The input for one pair is the two JSON strings, each on
// its own line, which is also how process_file lays a whole file out.
const IN = 0;
const OUT = 0x1800000;

export async function run(input) {
  const inst = await load();
  const mem = new Uint8Array(inst.exports.memory.buffer);
  // The WASM core works on the strings' JSON-escaped bytes (a line ends at
  // the two-byte escape backslash-n), so each input is stringified and its
  // surrounding quotes are stripped, leaving the escaped content.
  const oldJson = JSON.stringify(input.old ?? '').slice(1, -1);
  const newJson = JSON.stringify(input.new ?? '').slice(1, -1);
  const oldLen = writeUtf8(mem, IN, oldJson);
  mem[IN + oldLen] = 10;
  const newLen = writeUtf8(mem, IN + oldLen + 1, newJson);
  mem[IN + oldLen + 1 + newLen] = 10;
  const outLen = inst.exports.diff_pair(IN, oldLen, IN + oldLen + 1, newLen, OUT);
  // diff_pair returns the patch with its bytes JSON-escaped (the line bytes
  // come from the escaped input, so a newline in the patch is the two bytes
  // backslash-n), without surrounding quotes. Wrapping it in quotes and
  // parsing gives the patch text itself, exactly as makefun-diff returns it.
  // The memory may have grown while the call ran, which detaches the old
  // buffer view, so the output is read through a fresh view.
  const out = decoder.decode(new Uint8Array(inst.exports.memory.buffer).subarray(OUT, OUT + outLen));
  return JSON.parse('"' + out + '"');
}

// Process a whole cases.json file (as a Buffer or Uint8Array) in one WASM
// call and return the answers.json bytes. Used by main.ts.
export async function runBatch(casesBuffer) {
  const inst = await load();
  const mem = new Uint8Array(inst.exports.memory.buffer);
  const bytes = casesBuffer instanceof Uint8Array ? casesBuffer : new Uint8Array(casesBuffer);
  if (bytes.length > 0x1800000) throw new Error('input too large for the WASM input area');
  mem.set(bytes, IN);
  const outLen = inst.exports.process_file(IN, bytes.length, OUT);
  if (outLen < 0) throw new Error('malformed cases.json');
  // The memory may have grown while the call ran, which detaches the old
  // buffer view, so the output is read through a fresh view.
  return Buffer.from(new Uint8Array(inst.exports.memory.buffer).subarray(OUT, OUT + outLen));
}

export default { run, runBatch };
