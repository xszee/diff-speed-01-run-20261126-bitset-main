;; diff.wat — an exact Myers diff, written from the competition's prose
;; rule and the reference implementation's header. It reproduces
;; makefun-diff 1.0.0 byte-for-byte, including its tie-breaks, by never
;; forcing an alignment the reference would not take: prefix trim, then
;; suffix trim of the remainder, then exact Myers on the middle — with the
;; middle split only at runs of lines that can be matched nowhere else.
;;
;; The rule: cut each text into lines after every "\n" (a "\r" is part of
;; its line; a last line with no "\n" is a line too); keep the longest
;; common prefix, then the longest common suffix; between them run Myers's
;; greedy search (deletion wins a tie, no pruning, every equal run followed
;; as far as it goes); the first path to reach both ends is the script; the
;; patch is "makefun-diff/1 old=N new=M hunks=H deleted=D inserted=I", then
;; hunks of change runs at most 6 kept lines apart, each showing up to 3
;; kept lines before and after, "@ os ol ns nl" and one line per line
;; covered ("=" kept, "-" deleted, "+" inserted; a line with no trailing
;; newline is written with one added and followed by a line "%").
;;
;; Speed: the entry never parses JSON and never builds a JavaScript string.
;; main.ts hands the raw cases.json bytes to this module; the module scans
;; the JSON strings itself, splits the strings' escaped bytes into lines
;; (JSON escaping is canonical, so two lines are equal as code units exactly
;; when their escaped bytes are equal, and a real newline is exactly the two
;; bytes backslash-n), then diffs the middle by anchoring on lines that
;; occur exactly once on each side (found with an open-addressed hash table
;; over the middle, a hash hit always confirmed by memcmp so a collision
;; never merges two lines). Unique anchors are merged into runs — a run
;; continues only while the old and new gaps are equal and every
;; intervening line matches — and runs that cross each other in the new
;; order are dropped on both sides, because the reference keeps one of a
;; crossed pair and a forced anchor would take the other. The middle is
;; split at the first line of each uncrossed run of at least eight unique
;; lines, and each piece between split points is diffed alone by the exact
;; Myers; with no split the whole middle gets one exact Myers, which is the
;; reference's own search. The patch is written by copying line bytes
;; straight out of the input. SIMD128 (v128) is used where it genuinely
;; helps: scanning for quote and backslash bytes, and comparing line bytes.

(module
  (memory (export "memory") 1024 16384)

  ;; The input buffer (cases.json bytes, copied in by main.ts) starts at 0.
  ;; The output buffer (answers.json bytes) lives at OUT_BASE.
  (global $OUT_BASE i32 (i32.const 0x1800000))
  ;; A small fixed scratch cell for decimal conversion.
  (global $TMP i32 (i32.const 0x1F00000))
  ;; The shared event list: (kind, count) pairs, 8 bytes each, kind 0 kept,
  ;; 1 deleted, 2 inserted. Fixed here so the Myers and the split pieces
  ;; share one list without allocating.
  (global $EV_BASE i32 (i32.const 0x1F00010))
  ;; The bump allocator starts here; memory below it is reserved.
  (global $hp (mut i32) (i32.const 0x2000000))
  ;; The Myers trace buffer (grown by $trace_ensure) and its capacity.
  (global $tracePtr (mut i32) (i32.const 0))
  (global $traceCap (mut i32) (i32.const 0))

  ;; ---- allocator: a bump pointer with mark/reset, growing memory as needed ----

  (func $ensure (param $bytes i32)
    (local $have i32)
    (local.set $have (i32.mul (memory.size) (i32.const 65536)))
    (if (i32.gt_u (local.get $bytes) (local.get $have))
      (then
        (drop (memory.grow
          (i32.div_u
            (i32.add (i32.sub (local.get $bytes) (local.get $have)) (i32.const 65535))
            (i32.const 65536)))))))

  (func $alloc (param $n i32) (result i32)
    (local $p i32)
    (global.set $hp (i32.and (i32.add (global.get $hp) (i32.const 7)) (i32.const -8)))
    (local.set $p (global.get $hp))
    (call $ensure (i32.add (local.get $p) (local.get $n)))
    (global.set $hp (i32.add (local.get $p) (local.get $n)))
    (local.get $p))

  (func $mark (result i32) (global.get $hp))
  (func $reset (param $m i32) (global.set $hp (local.get $m)))

  ;; ---- byte helpers ----

  ;; 0 when the two byte ranges are equal, 1 otherwise. Sixteen bytes at a
  ;; time with SIMD, then eight, then one.
  (func $memcmp (param $a i32) (param $b i32) (param $n i32) (result i32)
    (local $i i32) (local $v1 v128) (local $v2 v128)
    (local.set $i (i32.const 0))
    (block $done16
      (loop $l16
        (br_if $done16 (i32.lt_u (i32.sub (local.get $n) (local.get $i)) (i32.const 16)))
        (local.set $v1 (v128.load align=1 (i32.add (local.get $a) (local.get $i))))
        (local.set $v2 (v128.load align=1 (i32.add (local.get $b) (local.get $i))))
        (if (i32.ne (i8x16.bitmask (i8x16.eq (local.get $v1) (local.get $v2))) (i32.const 0xFFFF))
          (then (return (i32.const 1))))
        (local.set $i (i32.add (local.get $i) (i32.const 16)))
        (br $l16)))
    (block $done8
      (loop $l8
        (br_if $done8 (i32.lt_u (i32.sub (local.get $n) (local.get $i)) (i32.const 8)))
        (if (i64.ne (i64.load (i32.add (local.get $a) (local.get $i)))
                    (i64.load (i32.add (local.get $b) (local.get $i))))
          (then (return (i32.const 1))))
        (local.set $i (i32.add (local.get $i) (i32.const 8)))
        (br $l8)))
    (block $done1
      (loop $l1
        (br_if $done1 (i32.ge_u (local.get $i) (local.get $n)))
        (if (i32.ne (i32.load8_u (i32.add (local.get $a) (local.get $i)))
                    (i32.load8_u (i32.add (local.get $b) (local.get $i))))
          (then (return (i32.const 1))))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $l1)))
    (i32.const 0))

  ;; Write $v in decimal at $p; return the pointer just past the digits.
  (func $write_u32 (param $p i32) (param $v i32) (result i32)
    (local $tmp i32) (local $n i32) (local $d i32)
    (local.set $tmp (global.get $TMP))
    (local.set $n (i32.const 0))
    (if (i32.eqz (local.get $v))
      (then
        (i32.store8 (local.get $p) (i32.const 48))
        (return (i32.add (local.get $p) (i32.const 1)))))
    (loop $digits
      (local.set $d (i32.rem_u (local.get $v) (i32.const 10)))
      (i32.store8 (i32.add (local.get $tmp) (local.get $n)) (i32.add (local.get $d) (i32.const 48)))
      (local.set $n (i32.add (local.get $n) (i32.const 1)))
      (local.set $v (i32.div_u (local.get $v) (i32.const 10)))
      (br_if $digits (i32.ne (local.get $v) (i32.const 0))))
    (loop $copy
      (local.set $n (i32.sub (local.get $n) (i32.const 1)))
      (i32.store8 (local.get $p) (i32.load8_u (i32.add (local.get $tmp) (local.get $n))))
      (local.set $p (i32.add (local.get $p) (i32.const 1)))
      (br_if $copy (i32.gt_u (local.get $n) (i32.const 0))))
    (local.get $p))

  ;; ---- SIMD byte search ----

  ;; Offset from $p of the next byte equal to $b, or ($end - $p) when none.
  (func $find_byte (param $p i32) (param $end i32) (param $b i32) (result i32)
    (local $i i32) (local $v v128) (local $mask i32)
    (local.set $i (local.get $p))
    (block $done
      (loop $simd
        (br_if $done (i32.gt_u (i32.add (local.get $i) (i32.const 16)) (local.get $end)))
        (local.set $v (v128.load align=1 (local.get $i)))
        (local.set $mask (i8x16.bitmask (i8x16.eq (local.get $v) (i8x16.splat (local.get $b)))))
        (if (i32.ne (local.get $mask) (i32.const 0))
          (then (return (i32.add (i32.sub (local.get $i) (local.get $p)) (i32.ctz (local.get $mask))))))
        (local.set $i (i32.add (local.get $i) (i32.const 16)))
        (br $simd)))
    (block $done2
      (loop $scalar
        (br_if $done2 (i32.ge_u (local.get $i) (local.get $end)))
        (if (i32.eq (i32.load8_u (local.get $i)) (local.get $b))
          (then (return (i32.sub (local.get $i) (local.get $p)))))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $scalar)))
    (i32.sub (local.get $end) (local.get $p)))

  ;; Offset from $p of the next byte equal to $b1 or $b2, or ($end - $p).
  (func $find_either (param $p i32) (param $end i32) (param $b1 i32) (param $b2 i32) (result i32)
    (local $i i32) (local $v v128) (local $mask i32)
    (local.set $i (local.get $p))
    (block $done
      (loop $simd
        (br_if $done (i32.gt_u (i32.add (local.get $i) (i32.const 16)) (local.get $end)))
        (local.set $v (v128.load align=1 (local.get $i)))
        (local.set $mask (i32.or
          (i8x16.bitmask (i8x16.eq (local.get $v) (i8x16.splat (local.get $b1))))
          (i8x16.bitmask (i8x16.eq (local.get $v) (i8x16.splat (local.get $b2))))))
        (if (i32.ne (local.get $mask) (i32.const 0))
          (then (return (i32.add (i32.sub (local.get $i) (local.get $p)) (i32.ctz (local.get $mask))))))
        (local.set $i (i32.add (local.get $i) (i32.const 16)))
        (br $simd)))
    (block $done2
      (loop $scalar
        (br_if $done2 (i32.ge_u (local.get $i) (local.get $end)))
        (if (i32.or (i32.eq (i32.load8_u (local.get $i)) (local.get $b1))
                    (i32.eq (i32.load8_u (local.get $i)) (local.get $b2)))
          (then (return (i32.sub (local.get $i) (local.get $p)))))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $scalar)))
    (i32.sub (local.get $end) (local.get $p)))

  ;; ---- line equality on escaped bytes ----

  ;; 1 when line $oi of $ot equals line $nj of $nt, 0 otherwise. A line is
  ;; a (start, length) pair in its table; lengths that differ decide at
  ;; once, equal lengths fall to memcmp. Equality of escaped bytes is
  ;; equality of the lines as code units.
  (func $line_eq (param $ot i32) (param $oi i32) (param $nt i32) (param $nj i32) (result i32)
    (local $os i32) (local $ol i32) (local $ns i32) (local $nl i32)
    (local.set $os (i32.load (i32.add (local.get $ot) (i32.mul (local.get $oi) (i32.const 8)))))
    (local.set $ol (i32.load (i32.add (i32.add (local.get $ot) (i32.mul (local.get $oi) (i32.const 8))) (i32.const 4))))
    (local.set $ns (i32.load (i32.add (local.get $nt) (i32.mul (local.get $nj) (i32.const 8)))))
    (local.set $nl (i32.load (i32.add (i32.add (local.get $nt) (i32.mul (local.get $nj) (i32.const 8))) (i32.const 4))))
    (if (i32.ne (local.get $ol) (local.get $nl)) (then (return (i32.const 0))))
    (i32.eqz (call $memcmp (local.get $os) (local.get $ns) (local.get $ol))))

  ;; ---- JSON string scan ----

  ;; Collect every JSON string's content range as (start, length) pairs at
  ;; $ranges (8 bytes each); return the count, or -1 on an unterminated one.
  ;; The file is [{"id":"g-0001","input":{"old":"...","new":"..."}}, ...], so
  ;; the strings run id, value, input, old, value, new, value per case.
  (func $scan_json (param $in i32) (param $len i32) (param $ranges i32) (result i32)
    (local $i i32) (local $end i32) (local $count i32) (local $off i32)
    (local $start i32) (local $c i32)
    (local.set $i (local.get $in))
    (local.set $end (i32.add (local.get $in) (local.get $len)))
    (local.set $count (i32.const 0))
    (block $outer_done
      (loop $outer
        (local.set $off (call $find_byte (local.get $i) (local.get $end) (i32.const 34)))
        (br_if $outer_done (i32.ge_u (i32.add (local.get $i) (local.get $off)) (local.get $end)))
        (local.set $i (i32.add (local.get $i) (local.get $off)))
        (local.set $start (i32.add (local.get $i) (i32.const 1)))
        (local.set $i (local.get $start))
        (block $inner_done
          (loop $inner
            (local.set $off (call $find_either (local.get $i) (local.get $end) (i32.const 34) (i32.const 92)))
            (if (i32.ge_u (i32.add (local.get $i) (local.get $off)) (local.get $end))
              (then (return (i32.const -1))))
            (local.set $i (i32.add (local.get $i) (local.get $off)))
            (local.set $c (i32.load8_u (local.get $i)))
            (if (i32.eq (local.get $c) (i32.const 34))
              (then (br $inner_done)))
            ;; A backslash: skip the escape (6 bytes for \uXXXX, else 2).
            (if (i32.and
                  (i32.lt_u (i32.add (local.get $i) (i32.const 1)) (local.get $end))
                  (i32.eq (i32.load8_u (i32.add (local.get $i) (i32.const 1))) (i32.const 117)))
              (then (local.set $i (i32.add (local.get $i) (i32.const 6))))
              (else (local.set $i (i32.add (local.get $i) (i32.const 2)))))
            (if (i32.gt_u (local.get $i) (local.get $end))
              (then (return (i32.const -1))))
            (br $inner)))
        ;; $i is at the closing quote; the content is [$start, $i).
        (i32.store (i32.add (local.get $ranges) (i32.mul (local.get $count) (i32.const 8))) (local.get $start))
        (i32.store (i32.add (i32.add (local.get $ranges) (i32.mul (local.get $count) (i32.const 8))) (i32.const 4))
          (i32.sub (local.get $i) (local.get $start)))
        (local.set $count (i32.add (local.get $count) (i32.const 1)))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $outer)))
    (local.get $count))

  ;; ---- line splitting on escaped bytes ----

  ;; Split an escaped JSON string into lines at each backslash-n escape.
  ;; A line's bytes include its trailing backslash-n when it has one; the
  ;; last line, when the string does not end in one, is bare. Writes (start,
  ;; length) pairs at $lines; returns (count, bare).
  (func $split_lines (param $str i32) (param $len i32) (param $lines i32) (result i32 i32)
    (local $i i32) (local $end i32) (local $lineStart i32) (local $count i32)
    (local $bare i32) (local $off i32)
    (local.set $i (local.get $str))
    (local.set $end (i32.add (local.get $str) (local.get $len)))
    (local.set $lineStart (local.get $str))
    (local.set $count (i32.const 0))
    (local.set $bare (i32.const 0))
    (block $done
      (loop $scan
        (local.set $off (call $find_byte (local.get $i) (local.get $end) (i32.const 92)))
        (br_if $done (i32.ge_u (i32.add (local.get $i) (local.get $off)) (local.get $end)))
        (local.set $i (i32.add (local.get $i) (local.get $off)))
        ;; A backslash-n is a line break; any other escape is skipped.
        (if (i32.and
              (i32.lt_u (i32.add (local.get $i) (i32.const 1)) (local.get $end))
              (i32.eq (i32.load8_u (i32.add (local.get $i) (i32.const 1))) (i32.const 110)))
          (then
            (i32.store (i32.add (local.get $lines) (i32.mul (local.get $count) (i32.const 8))) (local.get $lineStart))
            (i32.store (i32.add (i32.add (local.get $lines) (i32.mul (local.get $count) (i32.const 8))) (i32.const 4))
              (i32.sub (i32.add (local.get $i) (i32.const 2)) (local.get $lineStart)))
            (local.set $count (i32.add (local.get $count) (i32.const 1)))
            (local.set $lineStart (i32.add (local.get $i) (i32.const 2)))
            (local.set $i (i32.add (local.get $i) (i32.const 2))))
          (else
            (if (i32.and
                  (i32.lt_u (i32.add (local.get $i) (i32.const 1)) (local.get $end))
                  (i32.eq (i32.load8_u (i32.add (local.get $i) (i32.const 1))) (i32.const 117)))
              (then (local.set $i (i32.add (local.get $i) (i32.const 6))))
              (else (local.set $i (i32.add (local.get $i) (i32.const 2)))))
            (if (i32.gt_u (local.get $i) (local.get $end))
              (then (local.set $i (local.get $end))))))
        (br $scan)))
    (if (i32.lt_u (local.get $lineStart) (local.get $end))
      (then
        (i32.store (i32.add (local.get $lines) (i32.mul (local.get $count) (i32.const 8))) (local.get $lineStart))
        (i32.store (i32.add (i32.add (local.get $lines) (i32.mul (local.get $count) (i32.const 8))) (i32.const 4))
          (i32.sub (local.get $end) (local.get $lineStart)))
        (local.set $count (i32.add (local.get $count) (i32.const 1)))
        (local.set $bare (i32.const 1))))
    (local.get $count)
    (local.get $bare))

  ;; ---- event list ----

  ;; Append a (kind, count) run to the shared event list at $EV_BASE,
  ;; merging it into the previous run when the kind is the same. Kinds:
  ;; 0 kept, 1 deleted, 2 inserted. Returns the new run count.
  (func $ev_append (param $ev i32) (param $kind i32) (param $count i32) (result i32)
    (local $base i32)
    (local.set $base (global.get $EV_BASE))
    (if (i32.and
          (i32.gt_u (local.get $ev) (i32.const 0))
          (i32.eq (i32.load (i32.add (local.get $base) (i32.mul (i32.sub (local.get $ev) (i32.const 1)) (i32.const 8)))) (local.get $kind)))
      (then
        (i32.store (i32.add (i32.add (local.get $base) (i32.mul (i32.sub (local.get $ev) (i32.const 1)) (i32.const 8))) (i32.const 4))
          (i32.add (i32.load (i32.add (i32.add (local.get $base) (i32.mul (i32.sub (local.get $ev) (i32.const 1)) (i32.const 8))) (i32.const 4))) (local.get $count)))
        (return (local.get $ev))))
    (i32.store (i32.add (local.get $base) (i32.mul (local.get $ev) (i32.const 8))) (local.get $kind))
    (i32.store (i32.add (i32.add (local.get $base) (i32.mul (local.get $ev) (i32.const 8))) (i32.const 4)) (local.get $count))
    (i32.add (local.get $ev) (i32.const 1)))

  ;; ---- Myers's snake on line tables ----

  ;; Follow every run of equal lines from ($x, $y) as far as it goes, where
  ;; $x and $y are indices into the slices starting at $a0 and $b0.
  ;; Returns (x', y').
  (func $snake (param $ot i32) (param $a0 i32) (param $nt i32) (param $b0 i32)
               (param $x i32) (param $y i32) (param $n i32) (param $m i32) (result i32 i32)
    (block $done
      (loop $loop
        (br_if $done (i32.ge_u (local.get $x) (local.get $n)))
        (br_if $done (i32.ge_u (local.get $y) (local.get $m)))
        (br_if $done (i32.eqz (call $line_eq (local.get $ot) (i32.add (local.get $a0) (local.get $x))
                                             (local.get $nt) (i32.add (local.get $b0) (local.get $y)))))
        (local.set $x (i32.add (local.get $x) (i32.const 1)))
        (local.set $y (i32.add (local.get $y) (i32.const 1)))
        (br $loop)))
    (local.get $x)
    (local.get $y))

  ;; Grow the trace buffer (counted in i32 values) to hold $need values.
  ;; The first capacity is small (128 values): a gap's search needs only
  ;; a few hundred, and a fresh 16 KiB buffer on every one of the hundreds
  ;; of gap calls a file makes would be most of the heap. It doubles
  ;; from there, so a big remainder's search still grows to what it needs.
  (func $trace_ensure (param $need i32)
    (local $newCap i32) (local $newPtr i32)
    (if (i32.gt_u (local.get $need) (global.get $traceCap))
      (then
        (local.set $newCap (global.get $traceCap))
        (if (i32.eqz (local.get $newCap)) (then (local.set $newCap (i32.const 128))))
        (block $grown
          (loop $grow
            (br_if $grown (i32.ge_u (local.get $newCap) (local.get $need)))
            (local.set $newCap (i32.mul (local.get $newCap) (i32.const 2)))
            (br $grow)))
        (local.set $newPtr (call $alloc (i32.mul (local.get $newCap) (i32.const 4))))
        (if (i32.ne (global.get $tracePtr) (i32.const 0))
          (then (memory.copy (local.get $newPtr) (global.get $tracePtr)
                  (i32.mul (global.get $traceCap) (i32.const 4)))))
        (global.set $tracePtr (local.get $newPtr))
        (global.set $traceCap (local.get $newCap)))))

  ;; ---- Myers's greedy search on one slice ----

  ;; Myers's greedy search on one slice, writing its script as forward-ordered
  ;; runs (kind, count) at $out and returning the run count. The slice is
  ;; $ot[$a0 .. $a0+$n) into $nt[$b0 .. $b0+$m). Kinds: 0 kept, 1 deleted,
  ;; 2 inserted. The caller provides $out with room for 2*(n+m)+4 runs and
  ;; frees everything this call allocates with $reset.
  ;;
  ;; The trace is written straight into the trace buffer as the rounds run,
  ;; one slice per round: round d owns d + 1 values at base(d) + j for
  ;; j = 0..d, where j = (k + d) / 2 for diagonal k, plus a -1 sentinel on
  ;; each side, with base(0) = 1 and base(d) = base(d - 1) + d + 2. A diagonal
  ;; no path reaches holds -1. The deletion wins a tie: its candidate
  ;; reaches at least as far into the old text as the insertion's.
  (func $myers (param $ot i32) (param $a0 i32) (param $n i32)
               (param $nt i32) (param $b0 i32) (param $m i32)
               (param $out i32) (result i32)
    (local $D i32) (local $baseD i32) (local $finalK i32)
    (local $x i32) (local $y i32) (local $base i32) (local $d i32)
    (local $k i32) (local $j i32) (local $prevBase i32)
    (local $del i32) (local $ins i32) (local $canDel i32) (local $canIns i32)
    (local $xx i32) (local $yy i32) (local $done i32)
    (local $tmp i32) (local $runs i32) (local $e i32)
    (global.set $tracePtr (i32.const 0))
    (global.set $traceCap (i32.const 0))
    (local.set $D (i32.const 0))
    (local.set $baseD (i32.const 1))
    (local.set $finalK (i32.const 0))
    (local.set $done (i32.const 0))

    ;; ---- The forward search, recording every round. ----
    (local.set $x (i32.const 0))
    (local.set $y (i32.const 0))
    (call $snake (local.get $ot) (local.get $a0) (local.get $nt) (local.get $b0)
                 (local.get $x) (local.get $y) (local.get $n) (local.get $m))
    (local.set $y)
    (local.set $x)
    (call $trace_ensure (i32.const 3))
    (i32.store (global.get $tracePtr) (i32.const -1))
    (i32.store (i32.add (global.get $tracePtr) (i32.const 4)) (local.get $x))
    (i32.store (i32.add (global.get $tracePtr) (i32.const 8)) (i32.const -1))
    (if (i32.or (i32.ne (local.get $x) (local.get $n)) (i32.ne (local.get $y) (local.get $m)))
      (then
        (local.set $base (i32.const 1))
        (local.set $d (i32.const 1))
        (block $searchDone
          (loop $search
            (br_if $searchDone (i32.gt_u (local.get $d) (i32.add (local.get $n) (local.get $m))))
            (local.set $prevBase (local.get $base))
            (local.set $base (i32.add (local.get $prevBase) (i32.add (local.get $d) (i32.const 2))))
            (call $trace_ensure (i32.add (local.get $base) (i32.add (local.get $d) (i32.const 2))))
            (i32.store (i32.add (global.get $tracePtr) (i32.mul (i32.sub (local.get $base) (i32.const 1)) (i32.const 4))) (i32.const -1))
            (i32.store (i32.add (global.get $tracePtr) (i32.mul (i32.add (local.get $base) (i32.add (local.get $d) (i32.const 1))) (i32.const 4))) (i32.const -1))
            (local.set $k (i32.sub (i32.const 0) (local.get $d)))
            (local.set $j (i32.const 0))
            (block $kDone
              (loop $kLoop
                (br_if $kDone (i32.gt_s (local.get $k) (local.get $d)))
                (local.set $del (i32.load (i32.add (global.get $tracePtr)
                  (i32.mul (i32.add (local.get $prevBase) (i32.sub (local.get $j) (i32.const 1))) (i32.const 4)))))
                (local.set $ins (i32.load (i32.add (global.get $tracePtr)
                  (i32.mul (i32.add (local.get $prevBase) (local.get $j)) (i32.const 4)))))
                (local.set $canDel (i32.and (i32.ge_s (local.get $del) (i32.const 0)) (i32.lt_s (local.get $del) (local.get $n))))
                (local.set $canIns (i32.and (i32.ge_s (local.get $ins) (i32.const 0))
                  (i32.lt_s (i32.sub (local.get $ins) (i32.add (local.get $k) (i32.const 1))) (local.get $m))))
                (if (i32.or (local.get $canDel) (local.get $canIns))
                  (then
                    (if (i32.and (local.get $canDel)
                                 (i32.or (i32.eqz (local.get $canIns))
                                         (i32.ge_s (i32.add (local.get $del) (i32.const 1)) (local.get $ins))))
                      (then (local.set $xx (i32.add (local.get $del) (i32.const 1))))
                      (else (local.set $xx (local.get $ins))))
                    (local.set $yy (i32.sub (local.get $xx) (local.get $k)))
                    (call $snake (local.get $ot) (local.get $a0) (local.get $nt) (local.get $b0)
                                 (local.get $xx) (local.get $yy) (local.get $n) (local.get $m))
                    (local.set $yy)
                    (local.set $xx)
                    (i32.store (i32.add (global.get $tracePtr) (i32.mul (i32.add (local.get $base) (local.get $j)) (i32.const 4))) (local.get $xx))
                    (if (i32.and (i32.eq (local.get $xx) (local.get $n)) (i32.eq (local.get $yy) (local.get $m)))
                      (then
                        (local.set $D (local.get $d))
                        (local.set $baseD (local.get $base))
                        (local.set $finalK (local.get $k))
                        (local.set $done (i32.const 1))
                        (br $searchDone))))
                  (else
                    (i32.store (i32.add (global.get $tracePtr) (i32.mul (i32.add (local.get $base) (local.get $j)) (i32.const 4))) (i32.const -1))))
                (local.set $k (i32.add (local.get $k) (i32.const 2)))
                (local.set $j (i32.add (local.get $j) (i32.const 1)))
                (br $kLoop)))
            (local.set $d (i32.add (local.get $d) (i32.const 1)))
            (br $search)))
        (if (i32.eqz (local.get $done)) (then (unreachable)))))

    ;; ---- Walk the recorded rounds backwards, into a temporary buffer. ----
    ;; The runs land in reverse order: for each round, its snake first (kept
    ;; lines from the edit point to the recorded end), then its edit. The
    ;; temporary buffer holds (kind, count) pairs, 8 bytes each. The snake
    ;; length comes from the trace values alone, never from re-walking lines:
    ;; the edit lands at del+1 (a deletion) or ins (an insertion), and the
    ;; kept run is the recorded end less that landing point.
    (local.set $tmp (call $alloc (i32.mul (i32.add (i32.mul (i32.add (local.get $n) (local.get $m)) (i32.const 2)) (i32.const 4)) (i32.const 8))))
    (local.set $runs (i32.const 0))
    (if (i32.or (i32.gt_u (local.get $D) (i32.const 0))
                (i32.or (i32.gt_u (local.get $n) (i32.const 0)) (i32.gt_u (local.get $m) (i32.const 0))))
      (then
        (local.set $d (local.get $D))
        (local.set $k (local.get $finalK))
        (local.set $base (local.get $baseD))
        (local.set $x (i32.load (i32.add (global.get $tracePtr)
          (i32.mul (i32.add (local.get $base) (i32.div_u (i32.add (local.get $k) (local.get $d)) (i32.const 2))) (i32.const 4)))))
        (local.set $y (i32.sub (local.get $x) (local.get $k)))
        (block $btDone
          (loop $bt
            (br_if $btDone (i32.lt_s (local.get $d) (i32.const 1)))
            (local.set $prevBase (i32.sub (local.get $base) (i32.add (local.get $d) (i32.const 2))))
            (local.set $j (i32.div_u (i32.add (local.get $k) (local.get $d)) (i32.const 2)))
            (local.set $del (i32.load (i32.add (global.get $tracePtr)
              (i32.mul (i32.add (local.get $prevBase) (i32.sub (local.get $j) (i32.const 1))) (i32.const 4)))))
            (local.set $ins (i32.load (i32.add (global.get $tracePtr)
              (i32.mul (i32.add (local.get $prevBase) (local.get $j)) (i32.const 4)))))
            (local.set $canDel (i32.and (i32.ge_s (local.get $del) (i32.const 0)) (i32.lt_s (local.get $del) (local.get $n))))
            (local.set $canIns (i32.and (i32.ge_s (local.get $ins) (i32.const 0))
              (i32.lt_s (i32.sub (local.get $ins) (i32.add (local.get $k) (i32.const 1))) (local.get $m))))
            (if (i32.and (local.get $canDel)
                         (i32.or (i32.eqz (local.get $canIns))
                                 (i32.ge_s (i32.add (local.get $del) (i32.const 1)) (local.get $ins))))
              (then
                (if (i32.gt_s (local.get $x) (i32.add (local.get $del) (i32.const 1)))
                  (then
                    (i32.store (i32.add (local.get $tmp) (i32.mul (local.get $runs) (i32.const 8))) (i32.const 0))
                    (i32.store (i32.add (i32.add (local.get $tmp) (i32.mul (local.get $runs) (i32.const 8))) (i32.const 4))
                      (i32.sub (local.get $x) (i32.add (local.get $del) (i32.const 1))))
                    (local.set $runs (i32.add (local.get $runs) (i32.const 1)))))
                (i32.store (i32.add (local.get $tmp) (i32.mul (local.get $runs) (i32.const 8))) (i32.const 1))
                (i32.store (i32.add (i32.add (local.get $tmp) (i32.mul (local.get $runs) (i32.const 8))) (i32.const 4)) (i32.const 1))
                (local.set $runs (i32.add (local.get $runs) (i32.const 1)))
                (local.set $x (local.get $del))
                (local.set $y (i32.sub (local.get $del) (i32.sub (local.get $k) (i32.const 1))))
                (local.set $k (i32.sub (local.get $k) (i32.const 1))))
              (else
                (if (local.get $canIns)
                  (then
                    (if (i32.gt_s (local.get $x) (local.get $ins))
                      (then
                        (i32.store (i32.add (local.get $tmp) (i32.mul (local.get $runs) (i32.const 8))) (i32.const 0))
                        (i32.store (i32.add (i32.add (local.get $tmp) (i32.mul (local.get $runs) (i32.const 8))) (i32.const 4))
                          (i32.sub (local.get $x) (local.get $ins)))
                        (local.set $runs (i32.add (local.get $runs) (i32.const 1)))))
                    (i32.store (i32.add (local.get $tmp) (i32.mul (local.get $runs) (i32.const 8))) (i32.const 2))
                    (i32.store (i32.add (i32.add (local.get $tmp) (i32.mul (local.get $runs) (i32.const 8))) (i32.const 4)) (i32.const 1))
                    (local.set $runs (i32.add (local.get $runs) (i32.const 1)))
                    (local.set $x (local.get $ins))
                    (local.set $y (i32.sub (local.get $ins) (i32.add (local.get $k) (i32.const 1))))
                    (local.set $k (i32.add (local.get $k) (i32.const 1))))
                  (else (unreachable)))))
            (local.set $base (local.get $prevBase))
            (local.set $d (i32.sub (local.get $d) (i32.const 1)))
            (br $bt)))
        ;; Round 0: the remaining run is kept lines from the start.
        (if (i32.gt_s (local.get $x) (i32.const 0))
          (then
            (i32.store (i32.add (local.get $tmp) (i32.mul (local.get $runs) (i32.const 8))) (i32.const 0))
            (i32.store (i32.add (i32.add (local.get $tmp) (i32.mul (local.get $runs) (i32.const 8))) (i32.const 4)) (local.get $x))
            (local.set $runs (i32.add (local.get $runs) (i32.const 1)))))))

    ;; ---- Write the runs in forward order to $out. ----
    (local.set $e (i32.sub (local.get $runs) (i32.const 1)))
    (local.set $runs (i32.const 0))
    (block $appDone
      (loop $app
        (br_if $appDone (i32.lt_s (local.get $e) (i32.const 0)))
        (i32.store (i32.add (local.get $out) (i32.mul (local.get $runs) (i32.const 8)))
          (i32.load (i32.add (local.get $tmp) (i32.mul (local.get $e) (i32.const 8)))))
        (i32.store (i32.add (i32.add (local.get $out) (i32.mul (local.get $runs) (i32.const 8))) (i32.const 4))
          (i32.load (i32.add (i32.add (local.get $tmp) (i32.mul (local.get $e) (i32.const 8))) (i32.const 4))))
        (local.set $runs (i32.add (local.get $runs) (i32.const 1)))
        (local.set $e (i32.sub (local.get $e) (i32.const 1)))
        (br $app)))
    (local.get $runs))

  ;; ---- output helpers ----

  ;; Copy $len bytes from $src to $dst; return the pointer just past them.
  (func $put (param $dst i32) (param $src i32) (param $len i32) (result i32)
    (memory.copy (local.get $dst) (local.get $src) (local.get $len))
    (i32.add (local.get $dst) (local.get $len)))

  ;; Write one patch line: the op byte, the line's escaped bytes copied
  ;; straight from the input, and, when it is its text's bare last line,
  ;; the JSON escaping of the newline the patch adds plus the "%" line:
  ;; backslash, n, %, backslash, n.
  (func $put_line (param $out i32) (param $lines i32) (param $idx i32)
                  (param $lastIdx i32) (param $bare i32) (param $op i32) (result i32)
    (local $start i32) (local $len i32)
    (i32.store8 (local.get $out) (local.get $op))
    (local.set $out (i32.add (local.get $out) (i32.const 1)))
    (local.set $start (i32.load (i32.add (local.get $lines) (i32.mul (local.get $idx) (i32.const 8)))))
    (local.set $len (i32.load (i32.add (i32.add (local.get $lines) (i32.mul (local.get $idx) (i32.const 8))) (i32.const 4))))
    (memory.copy (local.get $out) (local.get $start) (local.get $len))
    (local.set $out (i32.add (local.get $out) (local.get $len)))
    (if (i32.and (i32.eq (local.get $idx) (local.get $lastIdx)) (i32.ne (local.get $bare) (i32.const 0)))
      (then
        (i32.store8 (local.get $out) (i32.const 92))
        (i32.store8 (i32.add (local.get $out) (i32.const 1)) (i32.const 110))
        (i32.store8 (i32.add (local.get $out) (i32.const 2)) (i32.const 37))
        (i32.store8 (i32.add (local.get $out) (i32.const 3)) (i32.const 92))
        (i32.store8 (i32.add (local.get $out) (i32.const 4)) (i32.const 110))
        (local.set $out (i32.add (local.get $out) (i32.const 5)))))
    (local.get $out))

  ;; 1 when the string range at $ranges[$idx] holds exactly $clen bytes
  ;; equal to the constant at $cptr, else 0.
  (func $check_key (param $ranges i32) (param $idx i32) (param $cptr i32) (param $clen i32) (result i32)
    (local $start i32) (local $len i32)
    (local.set $start (i32.load (i32.add (local.get $ranges) (i32.mul (local.get $idx) (i32.const 8)))))
    (local.set $len (i32.load (i32.add (i32.add (local.get $ranges) (i32.mul (local.get $idx) (i32.const 8))) (i32.const 4))))
    (i32.and (i32.eq (local.get $len) (local.get $clen))
             (i32.eqz (call $memcmp (local.get $start) (local.get $cptr) (local.get $clen)))))

  ;; ---- the patch ----

  ;; Build the patch's JSON-escaped bytes at $out from the event list and
  ;; return the pointer just past them. The events cover both texts whole:
  ;; a kept run for the common prefix, the middle's runs, a kept run for
  ;; the common suffix. The header counts the texts' lines, hunks, deleted
  ;; and inserted lines; each hunk shows up to 3 kept lines around its
  ;; change runs, and runs at most 6 kept lines apart share a hunk.
  ;; The fixed strings live at 0x1E00000, below the event list, so no run
  ;; of events can ever reach them.
  (func $build_patch (param $oldLines i32) (param $oldCount i32) (param $newLines i32) (param $newCount i32)
                     (param $oldBare i32) (param $newBare i32) (param $ev i32) (param $out i32) (result i32)
    (local $chO i32) (local $chP i32) (local $chDels i32) (local $chIns i32) (local $nCh i32)
    (local $hFirst i32) (local $hLast i32) (local $nH i32)
    (local $o i32) (local $p i32) (local $deleted i32) (local $inserted i32) (local $open i32)
    (local $e i32) (local $kind i32) (local $count i32)
    (local $c i32) (local $prev i32) (local $h i32) (local $first i32) (local $last i32)
    (local $oldStart i32) (local $newStart i32) (local $after i32) (local $oldEnd i32) (local $newEnd i32)
    (local $at i32) (local $i i32) (local $idx i32)
    ;; Change runs: one per stretch of deletions and insertions between
    ;; kept lines, at the old line o and new line p where it starts.
    (local.set $chO (call $alloc (i32.mul (i32.add (local.get $ev) (i32.const 1)) (i32.const 4))))
    (local.set $chP (call $alloc (i32.mul (i32.add (local.get $ev) (i32.const 1)) (i32.const 4))))
    (local.set $chDels (call $alloc (i32.mul (i32.add (local.get $ev) (i32.const 1)) (i32.const 4))))
    (local.set $chIns (call $alloc (i32.mul (i32.add (local.get $ev) (i32.const 1)) (i32.const 4))))
    (local.set $nCh (i32.const 0))
    (local.set $o (i32.const 0))
    (local.set $p (i32.const 0))
    (local.set $deleted (i32.const 0))
    (local.set $inserted (i32.const 0))
    (local.set $open (i32.const -1))
    (local.set $e (i32.const 0))
    (block $evDone
      (loop $evLoop
        (br_if $evDone (i32.ge_u (local.get $e) (local.get $ev)))
        (local.set $kind (i32.load (i32.add (global.get $EV_BASE) (i32.mul (local.get $e) (i32.const 8)))))
        (local.set $count (i32.load (i32.add (i32.add (global.get $EV_BASE) (i32.mul (local.get $e) (i32.const 8))) (i32.const 4))))
        (if (i32.eq (local.get $kind) (i32.const 0))
          (then
            (local.set $o (i32.add (local.get $o) (local.get $count)))
            (local.set $p (i32.add (local.get $p) (local.get $count)))
            (local.set $open (i32.const -1)))
          (else
            (if (i32.lt_s (local.get $open) (i32.const 0))
              (then
                (local.set $open (local.get $nCh))
                (i32.store (i32.add (local.get $chO) (i32.mul (local.get $nCh) (i32.const 4))) (local.get $o))
                (i32.store (i32.add (local.get $chP) (i32.mul (local.get $nCh) (i32.const 4))) (local.get $p))
                (i32.store (i32.add (local.get $chDels) (i32.mul (local.get $nCh) (i32.const 4))) (i32.const 0))
                (i32.store (i32.add (local.get $chIns) (i32.mul (local.get $nCh) (i32.const 4))) (i32.const 0))
                (local.set $nCh (i32.add (local.get $nCh) (i32.const 1)))))
            (if (i32.eq (local.get $kind) (i32.const 1))
              (then
                (i32.store (i32.add (local.get $chDels) (i32.mul (local.get $open) (i32.const 4)))
                  (i32.add (i32.load (i32.add (local.get $chDels) (i32.mul (local.get $open) (i32.const 4)))) (local.get $count)))
                (local.set $o (i32.add (local.get $o) (local.get $count)))
                (local.set $deleted (i32.add (local.get $deleted) (local.get $count))))
              (else
                (i32.store (i32.add (local.get $chIns) (i32.mul (local.get $open) (i32.const 4)))
                  (i32.add (i32.load (i32.add (local.get $chIns) (i32.mul (local.get $open) (i32.const 4)))) (local.get $count)))
                (local.set $p (i32.add (local.get $p) (local.get $count)))
                (local.set $inserted (i32.add (local.get $inserted) (local.get $count)))))))
        (local.set $e (i32.add (local.get $e) (i32.const 1)))
        (br $evLoop)))
    ;; Hunks: change runs at most 6 kept lines apart share one.
    (local.set $hFirst (call $alloc (i32.mul (i32.add (local.get $nCh) (i32.const 1)) (i32.const 4))))
    (local.set $hLast (call $alloc (i32.mul (i32.add (local.get $nCh) (i32.const 1)) (i32.const 4))))
    (local.set $nH (i32.const 0))
    (local.set $c (i32.const 0))
    (block $hDone
      (loop $hLoop
        (br_if $hDone (i32.ge_u (local.get $c) (local.get $nCh)))
        (if (i32.gt_u (local.get $nH) (i32.const 0))
          (then
            (local.set $prev (i32.load (i32.add (local.get $hLast) (i32.mul (i32.sub (local.get $nH) (i32.const 1)) (i32.const 4)))))
            (if (i32.le_u
                  (i32.sub (i32.load (i32.add (local.get $chO) (i32.mul (local.get $c) (i32.const 4))))
                           (i32.add (i32.load (i32.add (local.get $chO) (i32.mul (local.get $prev) (i32.const 4))))
                                    (i32.load (i32.add (local.get $chDels) (i32.mul (local.get $prev) (i32.const 4))))))
                  (i32.const 6))
              (then
                (i32.store (i32.add (local.get $hLast) (i32.mul (i32.sub (local.get $nH) (i32.const 1)) (i32.const 4))) (local.get $c))
                (local.set $c (i32.add (local.get $c) (i32.const 1)))
                (br $hLoop)))))
        (i32.store (i32.add (local.get $hFirst) (i32.mul (local.get $nH) (i32.const 4))) (local.get $c))
        (i32.store (i32.add (local.get $hLast) (i32.mul (local.get $nH) (i32.const 4))) (local.get $c))
        (local.set $nH (i32.add (local.get $nH) (i32.const 1)))
        (local.set $c (i32.add (local.get $c) (i32.const 1)))
        (br $hLoop)))
    ;; The header line.
    (local.set $out (call $put (local.get $out) (i32.const 0x1E00000) (i32.const 19)))
    (local.set $out (call $write_u32 (local.get $out) (local.get $oldCount)))
    (local.set $out (call $put (local.get $out) (i32.const 0x1E00013) (i32.const 5)))
    (local.set $out (call $write_u32 (local.get $out) (local.get $newCount)))
    (local.set $out (call $put (local.get $out) (i32.const 0x1E00018) (i32.const 7)))
    (local.set $out (call $write_u32 (local.get $out) (local.get $nH)))
    (local.set $out (call $put (local.get $out) (i32.const 0x1E0001F) (i32.const 9)))
    (local.set $out (call $write_u32 (local.get $out) (local.get $deleted)))
    (local.set $out (call $put (local.get $out) (i32.const 0x1E00028) (i32.const 10)))
    (local.set $out (call $write_u32 (local.get $out) (local.get $inserted)))
    (local.set $out (call $put (local.get $out) (i32.const 0x1E00035) (i32.const 2)))
    ;; Each hunk: its "@ os ol ns nl" line, then its lines.
    (local.set $h (i32.const 0))
    (block $hunksDone
      (loop $hunks
        (br_if $hunksDone (i32.ge_u (local.get $h) (local.get $nH)))
        (local.set $first (i32.load (i32.add (local.get $hFirst) (i32.mul (local.get $h) (i32.const 4)))))
        (local.set $last (i32.load (i32.add (local.get $hLast) (i32.mul (local.get $h) (i32.const 4)))))
        (local.set $oldStart (i32.sub (i32.load (i32.add (local.get $chO) (i32.mul (local.get $first) (i32.const 4)))) (i32.const 3)))
        (if (i32.lt_s (local.get $oldStart) (i32.const 0)) (then (local.set $oldStart (i32.const 0))))
        (local.set $newStart (i32.sub (i32.load (i32.add (local.get $chP) (i32.mul (local.get $first) (i32.const 4))))
          (i32.sub (i32.load (i32.add (local.get $chO) (i32.mul (local.get $first) (i32.const 4)))) (local.get $oldStart))))
        (local.set $after (i32.sub (local.get $oldCount)
          (i32.add (i32.load (i32.add (local.get $chO) (i32.mul (local.get $last) (i32.const 4))))
                   (i32.load (i32.add (local.get $chDels) (i32.mul (local.get $last) (i32.const 4)))))))
        (if (i32.gt_u (local.get $after) (i32.const 3)) (then (local.set $after (i32.const 3))))
        (local.set $oldEnd (i32.add
          (i32.add (i32.load (i32.add (local.get $chO) (i32.mul (local.get $last) (i32.const 4))))
                   (i32.load (i32.add (local.get $chDels) (i32.mul (local.get $last) (i32.const 4)))))
          (local.get $after)))
        (local.set $newEnd (i32.add
          (i32.add (i32.load (i32.add (local.get $chP) (i32.mul (local.get $last) (i32.const 4))))
                   (i32.load (i32.add (local.get $chIns) (i32.mul (local.get $last) (i32.const 4)))))
          (local.get $after)))
        (local.set $out (call $put (local.get $out) (i32.const 0x1E00032) (i32.const 2)))
        (local.set $out (call $write_u32 (local.get $out) (i32.add (local.get $oldStart) (i32.const 1))))
        (local.set $out (call $put (local.get $out) (i32.const 0x1E00034) (i32.const 1)))
        (local.set $out (call $write_u32 (local.get $out) (i32.sub (local.get $oldEnd) (local.get $oldStart))))
        (local.set $out (call $put (local.get $out) (i32.const 0x1E00034) (i32.const 1)))
        (local.set $out (call $write_u32 (local.get $out) (i32.add (local.get $newStart) (i32.const 1))))
        (local.set $out (call $put (local.get $out) (i32.const 0x1E00034) (i32.const 1)))
        (local.set $out (call $write_u32 (local.get $out) (i32.sub (local.get $newEnd) (local.get $newStart))))
        (local.set $out (call $put (local.get $out) (i32.const 0x1E00035) (i32.const 2)))
        (local.set $at (local.get $oldStart))
        (local.set $c (local.get $first))
        (block $changesDone
          (loop $changes
            (br_if $changesDone (i32.gt_u (local.get $c) (local.get $last)))
            (block $keepDone
              (loop $keep
                (br_if $keepDone (i32.ge_u (local.get $at) (i32.load (i32.add (local.get $chO) (i32.mul (local.get $c) (i32.const 4))))))
                (local.set $out (call $put_line (local.get $out) (local.get $oldLines) (local.get $at)
                  (i32.sub (local.get $oldCount) (i32.const 1)) (local.get $oldBare) (i32.const 61)))
                (local.set $at (i32.add (local.get $at) (i32.const 1)))
                (br $keep)))
            (local.set $i (i32.const 0))
            (block $delDone
              (loop $del
                (br_if $delDone (i32.ge_u (local.get $i) (i32.load (i32.add (local.get $chDels) (i32.mul (local.get $c) (i32.const 4))))))
                (local.set $idx (i32.add (i32.load (i32.add (local.get $chO) (i32.mul (local.get $c) (i32.const 4)))) (local.get $i)))
                (local.set $out (call $put_line (local.get $out) (local.get $oldLines) (local.get $idx)
                  (i32.sub (local.get $oldCount) (i32.const 1)) (local.get $oldBare) (i32.const 45)))
                (local.set $i (i32.add (local.get $i) (i32.const 1)))
                (br $del)))
            (local.set $i (i32.const 0))
            (block $insDone
              (loop $ins
                (br_if $insDone (i32.ge_u (local.get $i) (i32.load (i32.add (local.get $chIns) (i32.mul (local.get $c) (i32.const 4))))))
                (local.set $idx (i32.add (i32.load (i32.add (local.get $chP) (i32.mul (local.get $c) (i32.const 4)))) (local.get $i)))
                (local.set $out (call $put_line (local.get $out) (local.get $newLines) (local.get $idx)
                  (i32.sub (local.get $newCount) (i32.const 1)) (local.get $newBare) (i32.const 43)))
                (local.set $i (i32.add (local.get $i) (i32.const 1)))
                (br $ins)))
            (local.set $at (i32.add (i32.load (i32.add (local.get $chO) (i32.mul (local.get $c) (i32.const 4))))
                                    (i32.load (i32.add (local.get $chDels) (i32.mul (local.get $c) (i32.const 4))))))
            (local.set $c (i32.add (local.get $c) (i32.const 1)))
            (br $changes)))
        (block $tailDone
          (loop $tail
            (br_if $tailDone (i32.ge_u (local.get $at) (local.get $oldEnd)))
            (local.set $out (call $put_line (local.get $out) (local.get $oldLines) (local.get $at)
              (i32.sub (local.get $oldCount) (i32.const 1)) (local.get $oldBare) (i32.const 61)))
            (local.set $at (i32.add (local.get $at) (i32.const 1)))
            (br $tail)))
        (local.set $h (i32.add (local.get $h) (i32.const 1)))
        (br $hunks)))
    (local.get $out))

  ;; ---- line interning: a hash table over the middle's lines ----

  ;; FNV-1a 64-bit hash of $n bytes at $p, eight bytes at a time (the
  ;; byte-at-a-time form is the same hash only when the length is a
  ;; multiple of eight; what matters here is that equal bytes hash equal
  ;; and different bytes almost always hash different, and a hash hit is
  ;; always confirmed by memcmp).
  (func $hash_bytes (param $p i32) (param $n i32) (result i64)
    (local $h i64) (local $i i32) (local $w i64)
    (local.set $h (i64.const 0xcbf29ce484222325))
    (local.set $i (i32.const 0))
    (block $done8
      (loop $l8
        (br_if $done8 (i32.lt_u (i32.sub (local.get $n) (local.get $i)) (i32.const 8)))
        (local.set $w (i64.load align=1 (i32.add (local.get $p) (local.get $i))))
        (local.set $h (i64.mul (i64.xor (local.get $h) (local.get $w)) (i64.const 0x100000001b3)))
        (local.set $i (i32.add (local.get $i) (i32.const 8)))
        (br $l8)))
    (block $done1
      (loop $l1
        (br_if $done1 (i32.ge_u (local.get $i) (local.get $n)))
        (local.set $h (i64.xor (local.get $h)
          (i64.extend_i32_u (i32.load8_u (i32.add (local.get $p) (local.get $i))))))
        (local.set $h (i64.mul (local.get $h) (i64.const 0x100000001b3)))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $l1)))
    (local.get $h))

  ;; One table entry is 32 bytes: hash (i64), the line's bytes (ptr, len),
  ;; then the first old index and its count, then the first new index and
  ;; its count. A slot is empty when both counts are 0, so the table is
  ;; zeroed before use. $mask is the table size minus one.
  ;;
  ;; Insert line ($ptr, $len) at index $idx; $isOld is 1 for an old line,
  ;; 0 for a new line. On a hash hit the bytes are compared, so a hash
  ;; collision never merges two different lines; a different line with
  ;; the same hash probes on.
  (func $table_insert (param $tab i32) (param $mask i32) (param $ptr i32) (param $len i32)
                      (param $idx i32) (param $isOld i32)
    (local $h i64) (local $s i32) (local $e i32)
    (local.set $h (call $hash_bytes (local.get $ptr) (local.get $len)))
    (local.set $s (i32.and (i32.wrap_i64 (local.get $h)) (local.get $mask)))
    (block $done
      (loop $probe
        (local.set $e (i32.add (local.get $tab) (i32.mul (local.get $s) (i32.const 32))))
        ;; An empty slot: claim it for this line.
        (if (i32.and
              (i32.eqz (i32.load (i32.add (local.get $e) (i32.const 20))))
              (i32.eqz (i32.load (i32.add (local.get $e) (i32.const 28)))))
          (then
            (i64.store (local.get $e) (local.get $h))
            (i32.store (i32.add (local.get $e) (i32.const 8)) (local.get $ptr))
            (i32.store (i32.add (local.get $e) (i32.const 12)) (local.get $len))
            (i32.store (i32.add (local.get $e) (i32.const 16)) (i32.const -1))
            (i32.store (i32.add (local.get $e) (i32.const 24)) (i32.const -1))
            (if (local.get $isOld)
              (then
                (i32.store (i32.add (local.get $e) (i32.const 16)) (local.get $idx))
                (i32.store (i32.add (local.get $e) (i32.const 20)) (i32.const 1)))
              (else
                (i32.store (i32.add (local.get $e) (i32.const 24)) (local.get $idx))
                (i32.store (i32.add (local.get $e) (i32.const 28)) (i32.const 1))))
            (br $done)))
        ;; The same line is already here: count this occurrence.
        (if (i32.and
              (i64.eq (i64.load (local.get $e)) (local.get $h))
              (i32.and
                (i32.eq (i32.load (i32.add (local.get $e) (i32.const 12))) (local.get $len))
                (i32.eqz (call $memcmp (i32.load (i32.add (local.get $e) (i32.const 8)))
                                       (local.get $ptr) (local.get $len)))))
          (then
            (if (local.get $isOld)
              (then
                (if (i32.eq (i32.load (i32.add (local.get $e) (i32.const 16))) (i32.const -1))
                  (then (i32.store (i32.add (local.get $e) (i32.const 16)) (local.get $idx))))
                (i32.store (i32.add (local.get $e) (i32.const 20))
                  (i32.add (i32.load (i32.add (local.get $e) (i32.const 20))) (i32.const 1))))
              (else
                (if (i32.eq (i32.load (i32.add (local.get $e) (i32.const 24))) (i32.const -1))
                  (then (i32.store (i32.add (local.get $e) (i32.const 24)) (local.get $idx))))
                (i32.store (i32.add (local.get $e) (i32.const 28))
                  (i32.add (i32.load (i32.add (local.get $e) (i32.const 28))) (i32.const 1)))))
            (br $done)))
        ;; A different line with this hash: probe on.
        (local.set $s (i32.and (i32.add (local.get $s) (i32.const 1)) (local.get $mask)))
        (br $probe))))

  ;; The table entry for line ($ptr, $len), or 0 when the line is absent.
  (func $table_lookup (param $tab i32) (param $mask i32) (param $ptr i32) (param $len i32) (result i32)
    (local $h i64) (local $s i32) (local $e i32)
    (local.set $h (call $hash_bytes (local.get $ptr) (local.get $len)))
    (local.set $s (i32.and (i32.wrap_i64 (local.get $h)) (local.get $mask)))
    (block $done
      (loop $probe
        (local.set $e (i32.add (local.get $tab) (i32.mul (local.get $s) (i32.const 32))))
        ;; An empty slot means the line is absent.
        (if (i32.and
              (i32.eqz (i32.load (i32.add (local.get $e) (i32.const 20))))
              (i32.eqz (i32.load (i32.add (local.get $e) (i32.const 28)))))
          (then (return (i32.const 0))))
        (if (i32.and
              (i64.eq (i64.load (local.get $e)) (local.get $h))
              (i32.and
                (i32.eq (i32.load (i32.add (local.get $e) (i32.const 12))) (local.get $len))
                (i32.eqz (call $memcmp (i32.load (i32.add (local.get $e) (i32.const 8)))
                                       (local.get $ptr) (local.get $len)))))
          (then (return (local.get $e))))
        (local.set $s (i32.and (i32.add (local.get $s) (i32.const 1)) (local.get $mask)))
        (br $probe)))
    (i32.const 0))

  ;; ---- one case: two escaped strings in, the patch's JSON-escaped bytes out ----

  ;; Diffs one pair of escaped JSON strings and writes the patch (as it
  ;; appears inside a JSON string: every line's bytes copied from the input,
  ;; newlines as backslash-n) at $out. Returns the patch's byte length.
  ;;
  ;; The shape follows the reference: the common prefix is kept, then the
  ;; common suffix of what is left. The middle is split at its unique
  ;; lines — a line that occurs exactly once in the middle's old lines and
  ;; exactly once in its new lines, and that sits in increasing order in
  ;; both texts, is kept by every shortest script, so the reference keeps
  ;; it — and each gap between two such anchors is diffed by an exact
  ;; Myers on that gap alone. The anchors come from a hash table over the
  ;; middle's lines (FNV-1a, open addressing, memcmp on a hash hit so a
  ;; collision can never merge two lines); the longest increasing
  ;; subsequence of them is the split, and the anchors it drops are left
  ;; to the gap Myers. This replaces the earlier lockstep-plus-window walk,
  ;; whose window cuts could not reproduce the reference's tie-breaks in a
  ;; swap or a repeated-lines run: it mismatched 4 of 1000 kit-generator
  ;; cases. A greedy chain in place of the LIS is not enough either: it
  ;; can keep one early anchor that blocks several later ones and force a
  ;; needlessly long script.
  (func $diff_pair (export "diff_pair")
        (param $oldPtr i32) (param $oldLen i32) (param $newPtr i32) (param $newLen i32)
        (param $out i32) (result i32)
    (local $mark i32)
    (local $oldLines i32) (local $newLines i32)
    (local $oldCount i32) (local $newCount i32) (local $oldBare i32) (local $newBare i32)
    (local $prefix i32) (local $suffix i32) (local $midOldEnd i32) (local $midNewEnd i32)
    (local $midOld i32) (local $midNew i32)
    (local $tabSize i32) (local $tabMask i32) (local $tab i32)
    (local $anc i32) (local $ancCount i32) (local $kept i32)
    (local $runI0 i32) (local $runJ0 i32) (local $runI1 i32) (local $runJ1 i32)
    (local $runU i32) (local $runTaint i32) (local $nRuns i32)
    (local $t i32) (local $t1 i32) (local $di i32) (local $dj i32)
    (local $ok i32) (local $g i32) (local $unique i32)
    (local $cand i32) (local $nCand i32) (local $a2 i32) (local $b2 i32) (local $s i32)
    (local $ptsI i32) (local $ptsJ i32) (local $nPts i32)
    (local $ci i32) (local $cj i32) (local $gapOld i32) (local $gapNew i32)
    (local $aOld i32) (local $aNew i32)
    (local $k i32) (local $e i32) (local $ptr i32) (local $len i32)
    (local $tmp i32) (local $runs i32) (local $r i32) (local $kind i32) (local $cnt i32)
    (local $ev i32) (local $outEnd i32)
    (local.set $mark (call $mark))
    ;; Line tables: a line is at least the two bytes of its newline escape,
    ;; so len/2 + 2 entries each is room for every line plus a bare last one.
    (local.set $oldLines (call $alloc (i32.mul (i32.add (i32.div_u (local.get $oldLen) (i32.const 2)) (i32.const 2)) (i32.const 8))))
    (local.set $newLines (call $alloc (i32.mul (i32.add (i32.div_u (local.get $newLen) (i32.const 2)) (i32.const 2)) (i32.const 8))))
    (call $split_lines (local.get $oldPtr) (local.get $oldLen) (local.get $oldLines))
    (local.set $oldBare)
    (local.set $oldCount)
    (call $split_lines (local.get $newPtr) (local.get $newLen) (local.get $newLines))
    (local.set $newBare)
    (local.set $newCount)
    ;; The common prefix, then the common suffix of what is left.
    (local.set $prefix (i32.const 0))
    (block $preDone
      (loop $pre
        (br_if $preDone (i32.ge_u (local.get $prefix) (local.get $oldCount)))
        (br_if $preDone (i32.ge_u (local.get $prefix) (local.get $newCount)))
        (br_if $preDone (i32.eqz (call $line_eq (local.get $oldLines) (local.get $prefix)
                                                   (local.get $newLines) (local.get $prefix))))
        (local.set $prefix (i32.add (local.get $prefix) (i32.const 1)))
        (br $pre)))
    (local.set $suffix (i32.const 0))
    (block $sufDone
      (loop $suf
        (br_if $sufDone (i32.ge_u (local.get $suffix) (i32.sub (local.get $oldCount) (local.get $prefix))))
        (br_if $sufDone (i32.ge_u (local.get $suffix) (i32.sub (local.get $newCount) (local.get $prefix))))
        (br_if $sufDone (i32.eqz (call $line_eq (local.get $oldLines)
          (i32.sub (i32.sub (local.get $oldCount) (i32.const 1)) (local.get $suffix))
          (local.get $newLines)
          (i32.sub (i32.sub (local.get $newCount) (i32.const 1)) (local.get $suffix)))))
        (local.set $suffix (i32.add (local.get $suffix) (i32.const 1)))
        (br $suf)))
    (local.set $midOldEnd (i32.sub (local.get $oldCount) (local.get $suffix)))
    (local.set $midNewEnd (i32.sub (local.get $newCount) (local.get $suffix)))
    (local.set $ev (i32.const 0))
    (if (i32.gt_u (local.get $prefix) (i32.const 0))
      (then (local.set $ev (call $ev_append (local.get $ev) (i32.const 0) (local.get $prefix)))))
    ;; ---- the middle: unique-line anchors + exact Myers on the gaps ----
    (local.set $midOld (i32.sub (local.get $midOldEnd) (local.get $prefix)))
    (local.set $midNew (i32.sub (local.get $midNewEnd) (local.get $prefix)))
    (if (i32.or (i32.gt_u (local.get $midOld) (i32.const 0)) (i32.gt_u (local.get $midNew) (i32.const 0)))
      (then
        ;; A table of the smallest power of two at least twice the middle's
        ;; line count, so the load stays under half. Entries are 32 bytes;
        ;; the table is zeroed, and a slot is empty when both counts are 0.
        (local.set $tabSize (i32.const 1024))
        (block $szDone
          (loop $sz
            (br_if $szDone (i32.ge_u (local.get $tabSize)
              (i32.mul (i32.add (local.get $midOld) (local.get $midNew)) (i32.const 2))))
            (local.set $tabSize (i32.mul (local.get $tabSize) (i32.const 2)))
            (br $sz)))
        (local.set $tabMask (i32.sub (local.get $tabSize) (i32.const 1)))
        (local.set $tab (call $alloc (i32.mul (local.get $tabSize) (i32.const 32))))
        (memory.fill (local.get $tab) (i32.const 0) (i32.mul (local.get $tabSize) (i32.const 32)))
        ;; Index the middle's old lines, then its new lines.
        (local.set $k (i32.const 0))
        (block $ioDone
          (loop $io
            (br_if $ioDone (i32.ge_u (local.get $k) (local.get $midOld)))
            (local.set $ptr (i32.load (i32.add (local.get $oldLines)
              (i32.mul (i32.add (local.get $prefix) (local.get $k)) (i32.const 8)))))
            (local.set $len (i32.load (i32.add (i32.add (local.get $oldLines)
              (i32.mul (i32.add (local.get $prefix) (local.get $k)) (i32.const 8))) (i32.const 4))))
            (call $table_insert (local.get $tab) (local.get $tabMask)
              (local.get $ptr) (local.get $len) (i32.add (local.get $prefix) (local.get $k)) (i32.const 1))
            (local.set $k (i32.add (local.get $k) (i32.const 1)))
            (br $io)))
        (local.set $k (i32.const 0))
        (block $inDone
          (loop $in
            (br_if $inDone (i32.ge_u (local.get $k) (local.get $midNew)))
            (local.set $ptr (i32.load (i32.add (local.get $newLines)
              (i32.mul (i32.add (local.get $prefix) (local.get $k)) (i32.const 8)))))
            (local.set $len (i32.load (i32.add (i32.add (local.get $newLines)
              (i32.mul (i32.add (local.get $prefix) (local.get $k)) (i32.const 8))) (i32.const 4))))
            (call $table_insert (local.get $tab) (local.get $tabMask)
              (local.get $ptr) (local.get $len) (i32.add (local.get $prefix) (local.get $k)) (i32.const 0))
            (local.set $k (i32.add (local.get $k) (i32.const 1)))
            (br $in)))
        ;; The anchors: lines occurring once on each side, in old order.
        ;; Room for every middle old line; each is an (old, new) pair.
        (local.set $anc (call $alloc (i32.mul (i32.add (local.get $midOld) (i32.const 1)) (i32.const 8))))
        (local.set $ancCount (i32.const 0))
        (local.set $k (i32.const 0))
        (block $acDone
          (loop $ac
            (br_if $acDone (i32.ge_u (local.get $k) (local.get $midOld)))
            (local.set $ptr (i32.load (i32.add (local.get $oldLines)
              (i32.mul (i32.add (local.get $prefix) (local.get $k)) (i32.const 8)))))
            (local.set $len (i32.load (i32.add (i32.add (local.get $oldLines)
              (i32.mul (i32.add (local.get $prefix) (local.get $k)) (i32.const 8))) (i32.const 4))))
            (local.set $e (call $table_lookup (local.get $tab) (local.get $tabMask)
              (local.get $ptr) (local.get $len)))
            (if (i32.and (i32.ne (local.get $e) (i32.const 0))
                  (i32.and (i32.eq (i32.load (i32.add (local.get $e) (i32.const 20))) (i32.const 1))
                           (i32.eq (i32.load (i32.add (local.get $e) (i32.const 28))) (i32.const 1))))
              (then
                (i32.store (i32.add (local.get $anc) (i32.mul (local.get $ancCount) (i32.const 8)))
                  (i32.add (local.get $prefix) (local.get $k)))
                (i32.store (i32.add (i32.add (local.get $anc) (i32.mul (local.get $ancCount) (i32.const 8))) (i32.const 4))
                  (i32.load (i32.add (local.get $e) (i32.const 24))))
                (local.set $ancCount (i32.add (local.get $ancCount) (i32.const 1)))))
            (local.set $k (i32.add (local.get $k) (i32.const 1)))
            (br $ac)))
        ;; Merge the anchors into runs: a run is a maximal run of anchors
        ;; joined by identical lines. Two consecutive anchors continue a
        ;; run when the old gap equals the new gap and every line between
        ;; them matches. A run's lines can be matched nowhere else, so a
        ;; minimal script cannot skip them — but two runs can cross, when
        ;; a block of lines moved past another block, and then the path
        ;; can use only one of them. A crossed run is dropped and the
        ;; pieces' searches settle that region themselves.
        (local.set $runI0 (call $alloc (i32.mul (i32.add (local.get $ancCount) (i32.const 1)) (i32.const 4))))
        (local.set $runJ0 (call $alloc (i32.mul (i32.add (local.get $ancCount) (i32.const 1)) (i32.const 4))))
        (local.set $runI1 (call $alloc (i32.mul (i32.add (local.get $ancCount) (i32.const 1)) (i32.const 4))))
        (local.set $runJ1 (call $alloc (i32.mul (i32.add (local.get $ancCount) (i32.const 1)) (i32.const 4))))
        (local.set $runU (call $alloc (i32.mul (i32.add (local.get $ancCount) (i32.const 1)) (i32.const 4))))
        (local.set $runTaint (call $alloc (i32.add (local.get $ancCount) (i32.const 1))))
        (local.set $nRuns (i32.const 0))
        (local.set $t (i32.const 0))
        (block $runsDone
          (loop $runs
            (br_if $runsDone (i32.ge_u (local.get $t) (local.get $ancCount)))
            (local.set $t1 (local.get $t))
            (local.set $unique (i32.const 1))
            (block $extendDone
              (loop $extend
                (br_if $extendDone (i32.ge_u (i32.add (local.get $t1) (i32.const 1)) (local.get $ancCount)))
                (local.set $di (i32.sub
                  (i32.load (i32.add (local.get $anc) (i32.mul (i32.add (local.get $t1) (i32.const 1)) (i32.const 8))))
                  (i32.load (i32.add (local.get $anc) (i32.mul (local.get $t1) (i32.const 8))))))
                (local.set $dj (i32.sub
                  (i32.load (i32.add (i32.add (local.get $anc) (i32.mul (i32.add (local.get $t1) (i32.const 1)) (i32.const 8))) (i32.const 4)))
                  (i32.load (i32.add (i32.add (local.get $anc) (i32.mul (local.get $t1) (i32.const 8))) (i32.const 4)))))
                (br_if $extendDone (i32.ne (local.get $di) (local.get $dj)))
                ;; The lines between the two anchors must all match.
                (local.set $ok (i32.const 1))
                (local.set $g (i32.const 1))
                (block $chkDone
                  (loop $chk
                    (br_if $chkDone (i32.ge_u (local.get $g) (local.get $di)))
                    (if (i32.eqz (call $line_eq (local.get $oldLines)
                          (i32.add (i32.load (i32.add (local.get $anc) (i32.mul (local.get $t1) (i32.const 8)))) (local.get $g))
                          (local.get $newLines)
                          (i32.add (i32.load (i32.add (i32.add (local.get $anc) (i32.mul (local.get $t1) (i32.const 8))) (i32.const 4))) (local.get $g))))
                      (then (local.set $ok (i32.const 0)) (br $chkDone)))
                    (local.set $g (i32.add (local.get $g) (i32.const 1)))
                    (br $chk)))
                (br_if $extendDone (i32.eqz (local.get $ok)))
                (local.set $t1 (i32.add (local.get $t1) (i32.const 1)))
                (local.set $unique (i32.add (local.get $unique) (i32.const 1)))
                (br $extend)))
            (i32.store (i32.add (local.get $runI0) (i32.mul (local.get $nRuns) (i32.const 4)))
              (i32.load (i32.add (local.get $anc) (i32.mul (local.get $t) (i32.const 8)))))
            (i32.store (i32.add (local.get $runJ0) (i32.mul (local.get $nRuns) (i32.const 4)))
              (i32.load (i32.add (i32.add (local.get $anc) (i32.mul (local.get $t) (i32.const 8))) (i32.const 4))))
            (i32.store (i32.add (local.get $runI1) (i32.mul (local.get $nRuns) (i32.const 4)))
              (i32.add (i32.load (i32.add (local.get $anc) (i32.mul (local.get $t1) (i32.const 8)))) (i32.const 1)))
            (i32.store (i32.add (local.get $runJ1) (i32.mul (local.get $nRuns) (i32.const 4)))
              (i32.add (i32.load (i32.add (i32.add (local.get $anc) (i32.mul (local.get $t1) (i32.const 8))) (i32.const 4))) (i32.const 1)))
            (i32.store (i32.add (local.get $runU) (i32.mul (local.get $nRuns) (i32.const 4))) (local.get $unique))
            (local.set $nRuns (i32.add (local.get $nRuns) (i32.const 1)))
            (local.set $t (i32.add (local.get $t1) (i32.const 1)))
            (br $runs)))
        ;; Mark every candidate run that crosses another candidate. A run
        ;; is a candidate when it holds at least 2 unique lines and spans
        ;; at least 4 old lines. Two runs cross when the first ends in the
        ;; new text after the second starts; both sides are dropped.
        (memory.fill (local.get $runTaint) (i32.const 0) (i32.add (local.get $ancCount) (i32.const 1)))
        (local.set $cand (call $alloc (i32.mul (i32.add (local.get $ancCount) (i32.const 1)) (i32.const 4))))
        (local.set $nCand (i32.const 0))
        (local.set $r (i32.const 0))
        (block $candDone
          (loop $candL
            (br_if $candDone (i32.ge_u (local.get $r) (local.get $nRuns)))
            (if (i32.and
                  (i32.ge_u (i32.load (i32.add (local.get $runU) (i32.mul (local.get $r) (i32.const 4)))) (i32.const 2))
                  (i32.ge_u (i32.sub
                    (i32.load (i32.add (local.get $runI1) (i32.mul (local.get $r) (i32.const 4))))
                    (i32.load (i32.add (local.get $runI0) (i32.mul (local.get $r) (i32.const 4))))) (i32.const 4)))
              (then
                (i32.store (i32.add (local.get $cand) (i32.mul (local.get $nCand) (i32.const 4))) (local.get $r))
                (local.set $nCand (i32.add (local.get $nCand) (i32.const 1)))))
            (local.set $r (i32.add (local.get $r) (i32.const 1)))
            (br $candL)))
        (local.set $a2 (i32.const 0))
        (block $pairDone
          (loop $pairOuter
            (br_if $pairDone (i32.ge_u (local.get $a2) (local.get $nCand)))
            (local.set $r (i32.load (i32.add (local.get $cand) (i32.mul (local.get $a2) (i32.const 4)))))
            (local.set $b2 (i32.add (local.get $a2) (i32.const 1)))
            (block $innerDone
              (loop $pairInner
                (br_if $innerDone (i32.ge_u (local.get $b2) (local.get $nCand)))
                (local.set $s (i32.load (i32.add (local.get $cand) (i32.mul (local.get $b2) (i32.const 4)))))
                (if (i32.gt_u
                      (i32.load (i32.add (local.get $runJ1) (i32.mul (local.get $r) (i32.const 4))))
                      (i32.load (i32.add (local.get $runJ0) (i32.mul (local.get $s) (i32.const 4)))))
                  (then
                    (i32.store8 (i32.add (local.get $runTaint) (local.get $r)) (i32.const 1))
                    (i32.store8 (i32.add (local.get $runTaint) (local.get $s)) (i32.const 1))))
                (local.set $b2 (i32.add (local.get $b2) (i32.const 1)))
                (br $pairInner)))
            (local.set $a2 (i32.add (local.get $a2) (i32.const 1)))
            (br $pairOuter)))
        ;; The split points are the middle's start, the first anchor of
        ;; each uncrossed run of at least 8 unique lines, and the middle's
        ;; end. Each piece between two split points is diffed on its own.
        (local.set $ptsI (call $alloc (i32.mul (i32.add (local.get $nRuns) (i32.const 2)) (i32.const 4))))
        (local.set $ptsJ (call $alloc (i32.mul (i32.add (local.get $nRuns) (i32.const 2)) (i32.const 4))))
        (i32.store (local.get $ptsI) (local.get $prefix))
        (i32.store (local.get $ptsJ) (local.get $prefix))
        (local.set $nPts (i32.const 1))
        (local.set $r (i32.const 0))
        (block $ptsDone
          (loop $pts
            (br_if $ptsDone (i32.ge_u (local.get $r) (local.get $nRuns)))
            (if (i32.and
                  (i32.eqz (i32.load8_u (i32.add (local.get $runTaint) (local.get $r))))
                  (i32.ge_u (i32.load (i32.add (local.get $runU) (i32.mul (local.get $r) (i32.const 4)))) (i32.const 8)))
              (then
                (i32.store (i32.add (local.get $ptsI) (i32.mul (local.get $nPts) (i32.const 4)))
                  (i32.load (i32.add (local.get $runI0) (i32.mul (local.get $r) (i32.const 4)))))
                (i32.store (i32.add (local.get $ptsJ) (i32.mul (local.get $nPts) (i32.const 4)))
                  (i32.load (i32.add (local.get $runJ0) (i32.mul (local.get $r) (i32.const 4)))))
                (local.set $nPts (i32.add (local.get $nPts) (i32.const 1)))))
            (local.set $r (i32.add (local.get $r) (i32.const 1)))
            (br $pts)))
        (i32.store (i32.add (local.get $ptsI) (i32.mul (local.get $nPts) (i32.const 4))) (local.get $midOldEnd))
        (i32.store (i32.add (local.get $ptsJ) (i32.mul (local.get $nPts) (i32.const 4))) (local.get $midNewEnd))
        (local.set $nPts (i32.add (local.get $nPts) (i32.const 1)))
        ;; Diff each piece between two split points on its own.
        (local.set $k (i32.const 0))
        (block $pieceDone
          (loop $piece
            (br_if $pieceDone (i32.ge_u (i32.add (local.get $k) (i32.const 1)) (local.get $nPts)))
            (local.set $ci (i32.load (i32.add (local.get $ptsI) (i32.mul (local.get $k) (i32.const 4)))))
            (local.set $cj (i32.load (i32.add (local.get $ptsJ) (i32.mul (local.get $k) (i32.const 4)))))
            (local.set $aOld (i32.load (i32.add (local.get $ptsI) (i32.mul (i32.add (local.get $k) (i32.const 1)) (i32.const 4)))))
            (local.set $aNew (i32.load (i32.add (local.get $ptsJ) (i32.mul (i32.add (local.get $k) (i32.const 1)) (i32.const 4)))))
            (local.set $gapOld (i32.sub (local.get $aOld) (local.get $ci)))
            (local.set $gapNew (i32.sub (local.get $aNew) (local.get $cj)))
            (if (i32.or (i32.gt_u (local.get $gapOld) (i32.const 0)) (i32.gt_u (local.get $gapNew) (i32.const 0)))
              (then
                (if (i32.eqz (local.get $gapOld))
                  (then (local.set $ev (call $ev_append (local.get $ev) (i32.const 2) (local.get $gapNew))))
                  (else
                    (if (i32.eqz (local.get $gapNew))
                      (then (local.set $ev (call $ev_append (local.get $ev) (i32.const 1) (local.get $gapOld))))
                      (else
                        (local.set $tmp (call $alloc (i32.mul (i32.add (i32.mul (i32.add (local.get $gapOld) (local.get $gapNew)) (i32.const 2)) (i32.const 4)) (i32.const 8))))
                        (local.set $runs (call $myers (local.get $oldLines) (local.get $ci) (local.get $gapOld)
                                                 (local.get $newLines) (local.get $cj) (local.get $gapNew) (local.get $tmp)))
                        (local.set $r (i32.const 0))
                        (block $takeDone
                          (loop $take
                            (br_if $takeDone (i32.ge_u (local.get $r) (local.get $runs)))
                            (local.set $kind (i32.load (i32.add (local.get $tmp) (i32.mul (local.get $r) (i32.const 8)))))
                            (local.set $cnt (i32.load (i32.add (i32.add (local.get $tmp) (i32.mul (local.get $r) (i32.const 8))) (i32.const 4))))
                            (local.set $ev (call $ev_append (local.get $ev) (local.get $kind) (local.get $cnt)))
                            (local.set $r (i32.add (local.get $r) (i32.const 1)))
                            (br $take)))))))))
            (local.set $k (i32.add (local.get $k) (i32.const 1)))
            (br $piece)))))
    (if (i32.gt_u (local.get $suffix) (i32.const 0))
      (then (local.set $ev (call $ev_append (local.get $ev) (i32.const 0) (local.get $suffix)))))
    (local.set $outEnd (call $build_patch (local.get $oldLines) (local.get $oldCount)
      (local.get $newLines) (local.get $newCount) (local.get $oldBare) (local.get $newBare)
      (local.get $ev) (local.get $out)))
    (call $reset (local.get $mark))
    (i32.sub (local.get $outEnd) (local.get $out)))

  ;; ---- the whole file: cases.json bytes in, answers.json bytes out ----

  ;; Reads the cases.json bytes at $in, diffs every case, and writes the
  ;; answers.json bytes at $out. Returns their length, or -1 when the input
  ;; is not the shape the generator writes: a JSON array of objects with
  ;; string keys id, input, old, new, in that order.
  (func $process_file (export "process_file")
        (param $in i32) (param $len i32) (param $out i32) (result i32)
    (local $ranges i32) (local $count i32) (local $nCases i32)
    (local $c i32) (local $base i32)
    (local $oldStart i32) (local $oldLen i32) (local $newStart i32) (local $newLen i32)
    (local $p i32) (local $plen i32)
    (local.set $ranges (call $alloc (i32.const 1024)))
    (local.set $count (call $scan_json (local.get $in) (local.get $len) (local.get $ranges)))
    (if (i32.lt_s (local.get $count) (i32.const 0)) (then (return (i32.const -1))))
    (if (i32.ne (i32.rem_u (local.get $count) (i32.const 7)) (i32.const 0)) (then (return (i32.const -1))))
    (local.set $nCases (i32.div_u (local.get $count) (i32.const 7)))
    (local.set $p (local.get $out))
    (i32.store8 (local.get $p) (i32.const 91))
    (local.set $p (i32.add (local.get $p) (i32.const 1)))
    (local.set $c (i32.const 0))
    (block $casesDone
      (loop $cases
        (br_if $casesDone (i32.ge_u (local.get $c) (local.get $nCases)))
        (local.set $base (i32.mul (local.get $c) (i32.const 7)))
        (if (i32.eqz (call $check_key (local.get $ranges) (i32.add (local.get $base) (i32.const 0)) (i32.const 0x1E00038) (i32.const 2)))
          (then (return (i32.const -1))))
        (if (i32.eqz (call $check_key (local.get $ranges) (i32.add (local.get $base) (i32.const 2)) (i32.const 0x1E0003A) (i32.const 5)))
          (then (return (i32.const -1))))
        (if (i32.eqz (call $check_key (local.get $ranges) (i32.add (local.get $base) (i32.const 3)) (i32.const 0x1E0003F) (i32.const 3)))
          (then (return (i32.const -1))))
        (if (i32.eqz (call $check_key (local.get $ranges) (i32.add (local.get $base) (i32.const 5)) (i32.const 0x1E00042) (i32.const 3)))
          (then (return (i32.const -1))))
        (local.set $oldStart (i32.load (i32.add (local.get $ranges) (i32.mul (i32.add (local.get $base) (i32.const 4)) (i32.const 8)))))
        (local.set $oldLen (i32.load (i32.add (i32.add (local.get $ranges) (i32.mul (i32.add (local.get $base) (i32.const 4)) (i32.const 8))) (i32.const 4))))
        (local.set $newStart (i32.load (i32.add (local.get $ranges) (i32.mul (i32.add (local.get $base) (i32.const 6)) (i32.const 8)))))
        (local.set $newLen (i32.load (i32.add (i32.add (local.get $ranges) (i32.mul (i32.add (local.get $base) (i32.const 6)) (i32.const 8))) (i32.const 4))))
        (i32.store8 (local.get $p) (i32.const 34))
        (local.set $p (i32.add (local.get $p) (i32.const 1)))
        (local.set $plen (call $diff_pair (local.get $oldStart) (local.get $oldLen)
          (local.get $newStart) (local.get $newLen) (local.get $p)))
        (local.set $p (i32.add (local.get $p) (local.get $plen)))
        (i32.store8 (local.get $p) (i32.const 34))
        (local.set $p (i32.add (local.get $p) (i32.const 1)))
        (if (i32.lt_u (i32.add (local.get $c) (i32.const 1)) (local.get $nCases))
          (then
            (i32.store8 (local.get $p) (i32.const 44))
            (local.set $p (i32.add (local.get $p) (i32.const 1)))))
        (local.set $c (i32.add (local.get $c) (i32.const 1)))
        (br $cases)))
    (i32.store8 (local.get $p) (i32.const 93))
    (local.set $p (i32.add (local.get $p) (i32.const 1)))
    (i32.sub (local.get $p) (local.get $out)))

  ;; ---- fixed strings: patch framing and the JSON keys the scanner checks ----
  (data (i32.const 0x1E00000) "makefun-diff/1 old=")
  (data (i32.const 0x1E00013) " new=")
  (data (i32.const 0x1E00018) " hunks=")
  (data (i32.const 0x1E0001F) " deleted=")
  (data (i32.const 0x1E00028) " inserted=")
  (data (i32.const 0x1E00032) "@ ")
  (data (i32.const 0x1E00034) " ")
  (data (i32.const 0x1E00035) "\5c\6e")
  (data (i32.const 0x1E00038) "id")
  (data (i32.const 0x1E0003A) "input")
  (data (i32.const 0x1E0003F) "old")
  (data (i32.const 0x1E00042) "new")
)
