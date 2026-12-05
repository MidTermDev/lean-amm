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

* lean-svm's account walk (`skipAccounts`, 13 instructions, any registers): a `SkipLoopAt` fact per loop.
* lean-svm's multiply-and-divide callee and its 64-step division loop (`SlowAt`, `DivLoopAt`, patterns read from
  Spec/MulDiv.lean).
* Every branch whose two paths meet again (a diamond, diamonds inside allowed): branch ↦ meeting point.

Each fact is checked by the kernel (`simp [SkipLoopAt]` over the per-instruction lemmas); the generator is not
trusted.

## What `refine_auto` does (Spec/Auto.lean, Spec/AutoMem.lean)

1. Steps the build symbolically from its entry (`halts_iff`), the registers kept as eleven values (`R`).
2. At an account walk: `skip_loop_set` (the cursor becomes a variable `w` with `skipV … = w`).
   At a call into mulDiv128Slow: `slow_call`, a case split on Kit's copy of the source's result.
   At a branch that meets again: `halts_join` (one run past it; a cursor `if dup then … else …` becomes a
   variable). Any other branch: split on the jump's condition.
3. At each exit: the source run on the same memory with the build's path facts — lazily (each definition unfolds
   by a propositional rewrite only where the run has got to), splitting a test of the source the facts do not
   settle; then the memories compared from the input region up (`Agree`: scratch below it dropped on either side,
   the same write peeled off both), contradictory paths closed by `omega`.

## Programs

| program | result |
|---|---|
| lean-svm Noop, Counter, HashCheck; RefProgs.CallTest | proven automatically |
| lean-svm Vault | see the report in the commit log / below |
| RefProgs.MulDivTest | see below |
| CompilerRegression, Lending, DutchAuction, BondingCurve | not handled (below) |

## Not handled

* **CPI** (Lending, DutchAuction, BondingCurve: token transfers, PDA-signed): the build and the source build the
  instruction and account infos in different stack buffers; the AMM's hand proof needed `CpiSeesContents` as a
  hypothesis and a per-call refinement lemma (Spec/Amm). No automatic counterpart yet.
* **Loops other than the account walk and mulDiv** (`zeroWords`, used by all three): would need a summary lemma
  like `skip_loop_set`.
* **Internal calls with branches** (`@[noinline]` handlers that return through several exits): the stepper inlines
  calls; a callee with many paths multiplies the caller's paths.
* **CompilerRegression**: 32-bit arithmetic (`alu32`, `sext32` against `UInt32` ops), inline memset (8-byte
  stores against the source's byte loop), `sol_memcmp_` over stack buffers written in different widths. Needs
  rewrite lemmas from 32-bit ALU forms to `UInt32` ops and a byte-level memory normal form.
