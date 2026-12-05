# Refinement proofs with no proof by hand

`make autoproof` builds each program in `AUTO` (Makefile) with lean-svm, writes `Spec/Built/<name>.lean`
(scripts/spec-gen.mjs: the instruction words, decoded and checked by the kernel), then
`Spec/Auto/<name>.lean` (scripts/proof-gen.mjs: the theorem and the facts about this build the tactic needs),
and has Lean's kernel check

    theorem <name>_refines : Refines Built.<name> <Module>.entrypoint := by refine_auto …

`Refines` (Spec/Refine.lean) has no hypotheses beyond `Loaded` (constants at 0, the source's stack at the
build's first frame): on every input, whenever the build finishes, the source exits with the same code and leaves
every byte of the input region as the build did. Standard axioms only (propext, Classical.choice, Quot.sound).

## What the generator finds in the build

* lean-svm's account walk (`skipAccounts`, any registers): a `SkipLoopAt` fact per loop (13 instructions), or
  `SkipLoop2At` (its other shape, 14), or, where `nextCursor` is compiled as a function of its own (larger builds:
  the AMM, the CPI examples), `SkipCallFact` (the 7-instruction loop calling it and the function, Spec/SkipCall.lean)
  and a `NextCallAt` fact for each other call of it.
* lean-svm's `zeroWords` (its tail call a 7-instruction loop, any registers): a `ZeroLoopAt` fact
  (Spec/ZeroWords.lean).
* lean-svm's multiply-and-divide callee and its 64-step division loop (`SlowAt`, `DivLoopAt`, patterns read from
  Spec/MulDiv.lean).
* lean-svm's inline 32-byte key comparison (`pubkeyEq`: four word compares leaving early to one end with a flag,
  any registers): a `KeyEqAt` fact (Spec/KeyEq.lean).
* Every branch whose two paths meet again (a diamond, diamonds inside allowed): branch ↦ meeting point.

Each fact is checked by the kernel (`simp [SkipLoopAt]` over the per-instruction lemmas); the generator is not
trusted.

## What `refine_auto` does (Spec/Auto.lean, Spec/AutoMem.lean)

1. Steps the build symbolically from its entry (`halts_iff`), the registers kept as eleven values (`R`).
2. At an account walk: `skip_loop_set` (the cursor becomes a variable `w` with `skipV … = w`).
   At a walk calling `nextCursor`: `skip_call` (as `skip_loop_set`). At another call of it: `next_call` (`r0`
   becomes `nextAcc …`, then a cursor variable as at a join).
   At a `zeroWords` loop: `zero_loop` (the memory becomes `zw env base off n`, the source's `zeroWords_apply`).
   At a key comparison: `key_eq` (the flag becomes `if keyEqB … then 1 else 0`, `keyEqB` the source's
   `pubkeyEq` result by `pubkeyEq_eq`).
   At a call into mulDiv128Slow: `slow_call`, a case split on Kit's copy of the source's result.
   At a branch that meets again: `halts_join` (one run past it; a cursor `if dup then … else …` becomes a
   variable). Any other branch: split on the jump's condition.
3. At each exit: the source run on the same memory with the build's path facts (the account cursors kept as
   variables: the facts `(if … = 255 then … else …) = c` first rewritten by the others, then used to rewrite the
   source's own cursors as it computes them; failing that, the cursors put back) — lazily (each definition unfolds
   by a propositional rewrite only where the run has got to), splitting a test of the source the facts do not
   settle; then the memories compared from the input region up (`Agree`: scratch below it dropped on either side,
   the same write peeled off both), contradictory paths closed by `omega`.

## Programs

| program | result | check time |
|---|---|---|
| lean-svm Noop | proven automatically | 1 s |
| lean-svm Counter | proven automatically | 5 s |
| lean-svm HashCheck (sha256, clock syscalls, stack buffers) | proven automatically | 3 s |
| RefProgs.CallTest (internal call, scratch at different stack addresses) | proven automatically | 1 s |
| RefProgs.MulDivTest (mulDiv128Slow call, 64-step division loop) | proven automatically | 2 s |
| RefProgs.ZeroTest (`zeroWords` over an account's data, the walk's other shape) | proven automatically | 1 s |
| RefProgs.WalkTest (`parse4`: `nextCursor` a function, called inline and in the walk) | proven automatically | 2 s |
| lean-svm Vault (three key comparisons, lamport transfer, log) | proven automatically | 6 s |
| templates/program (`lsk new`: Kit's checks, `parseStrict2`) | proven automatically (`lsk prove`) | 13 s |
| CompilerRegression, Lending, DutchAuction, BondingCurve | not handled (below) | |

## Inputs as the runtime lays them out

`node scripts/proof-gen.mjs NAME MODULE NS laid_out` states `RefinesOn InputLaidOut` instead of `Refines`
(Spec/Layout.lean): the first account is not a duplicate, every cursor of the account walk lies in the input region
and every account's data is at most 10 MiB, as for every input the runtime serializes. At each exit `refine_auto`
then derives, from the build's walk, that the instruction data lies past the first account's data (`ix_above`), and
reads past writes the numbers keep apart see the memory before them (Spec/Far.lean, discharged by `omega`), in the
build's facts and as the source runs. No program in `AUTO` needs it yet; CompilerRegression does (below).

## Not handled

* **CompilerRegression** (`laid_out`): stepping reaches its 6 exits; the 5 refusals close in under 1 s each. The
  success exit: with the layout facts the source evaluates in ~15 s to 12 paths (zero divisor or not, saturating
  subtraction), with no test left that the build's facts do not settle. What is left is comparing the memories,
  which as the tactic stands takes over 40 minutes and does not finish: the goal is ~500 kB (the walk's value put
  back by `subst_vars`, the source's byte-by-byte `memset` of 40 + 32 + 20 bytes against the build's 8- and 4-byte
  stores, `memcmpLoop` over 32 stack bytes written in different widths, the clock and sha256 buffers). Needed: keep
  the walk's value a variable in the comparison, evaluate stack-only computations (`memcmpLoop` at constant
  addresses) before comparing, a write-splitting normal form for constant stores (`writeU64 a c` as 8 byte writes),
  the 32-bit lemmas in the tactic's simp sets (Spec/Alu32.lean has `sext32_and` and `add32`/`mul32` + `mov32` as
  the source's widened `UInt32` sum and product; sub, div and mod still to write).
* **CPI** (Lending, DutchAuction, BondingCurve; the AMM): the walk and `nextCursor` calls, `zeroWords`, key
  comparisons and mulDiv128Slow are all summarized now: the stepper crosses the whole of DutchAuction (937
  instructions, 258 exits, 7 min), 80 exits after a `sol_invoke_signed_c`. At those, the build and the source have
  built the instruction and account infos in different stack buffers, and the handler's result is the same only if
  it reads them by content: the AMM's hand proof assumes `CpiSeesContents` and proves a per-call lemma
  (Spec/Amm/TransferRefines). The automatic counterpart (state the hypothesis with `RefinesOn`, recognise each
  invoke site's buffers, rewrite the source's call to the build's by that lemma) is not written yet.
