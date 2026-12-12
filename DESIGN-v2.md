# Lean AMM v2: design

Status: branch `v2` of lean-amm, December 2026. On devnet; a mainnet build is prepared but not deployed
(`DEPLOY-v2.md`; the owner approves the deploy separately). No independent review has been done yet. Proofs and
tests describe what they check and nothing more (§8, §9). §12 lists the owner's decisions of 2026-12-12, which this
version implements.

The owner's request (2026-12-11):

> Lean amm has a scalably 0.25% fee of all LP fees no matter what, then 0.1% additional for every 1% above 1% lp
> fee. So 1% lp fee = 0.25% lean amm fee, 2% = 0.35% etc. Additionally, we want to essentially clone everything
> about meteora's LP and put it into the lean amm. We want people to be able to adjust the price if LP is unlocked
> (will be used for smart contracts who want to adjust price) we want people to be able to launch with ANY token
> extension, including permanent delegate etc.

What v2 is: one sBPF program, written in Lean 4 and compiled by lean-svm, in `LeanAmmV2/` (≈1,000 lines of
program, the rest proofs). It re-implements the behaviour of Meteora DAMM v2 (read from its open-source code, none
of it copied) with three additions: the Lean AMM protocol fee, adjustable pools, and pools of any Token-2022 mint.
v2 replaces v1 for new pools; v1 (`AMXwyCL9…`) stays live and its pools keep trading (§13).

## 1. Files

| | |
|---|---|
| `LeanAmmV2/Program.lean` | the program: layouts, checks, the arithmetic (`swapIn`, `swapOut`, `addStep`, `removeStep`, `lockStep`, `vestStep`, `adjustOk`, `earned`), the nine instructions |
| `LeanAmmV2/Fees.lean` | `protocolRate` (the owner's formula), `baseFee` (schedules), `variableFee` (dynamic fee) |
| `LeanAmmV2/Wide.lean` | 128-bit numbers in two 64-bit words (fee accumulators) |
| `LeanAmmV2/Calls.lean` | `TransferChecked` with extra accounts passed through (transfer hooks), the position NFT's mint and lock, the authority's address |
| `LeanAmmV2/Keys.lean` | the protocol fee destination each build pins (written by `scripts/keys-v2.mjs`) |
| `LeanAmmV2/Entry.lean` | the three builds: mainnet (refused while its key is a placeholder), devnet, LiteSVM test |
| `LeanAmmV2/TestHook.lean` | a transfer hook for the tests (counts calls, refuses a transfer of 13 units) |
| `LeanAmmV2/Proofs/*.lean` | the theorems (§8) |
| `tests-v2/` | LiteSVM tests (§9), with Meteora DAMM v2's mainnet bytes as the reference |
| `scripts/e2e-v2.mjs` | the devnet end-to-end run |

`make v2`, `make v2-test`, `make v2-proofs`, `make v2-venues` (the Makefile's last section).

## 2. The protocol fee

Rates are parts in 10^9 (DAMM v2's unit: 10,000,000 = 1%). **The trader pays exactly the pool's fee; the protocol's
share is carved out of it and the LPs keep the rest.** For a pool fee rate `f` (the fee in force, §3.3):

```
protocol(f) = f / 2                              if f < 0.5%
            = 0.25%                              if 0.5% ≤ f ≤ 1%
            = 0.25% + (f − 1%) / 10              if f > 1%      (0.1% per 1%, linear, rounded down to 10^-9)
```

| Pool fee | 0.05% (min) | 0.1% | 0.3% | 0.5% | 1% | 1.5% | 2% | 2.5% | 10% | 50% | 89% (cap) |
|---|---|---|---|---|---|---|---|---|---|---|---|
| protocol's share | 0.025% | 0.05% | 0.15% | 0.25% | 0.25% | 0.30% | 0.35% | 0.40% | 1.15% | 5.15% | 9.05% |
| LPs keep | 0.025% | 0.05% | 0.15% | 0.25% | 0.75% | 1.20% | 1.65% | 2.10% | 8.85% | 44.85% | 79.95% |

* **Continuous.** At 0.5% the half rule and the flat rule both give 0.25%; at 1% the linear part adds nothing.
  Proven: `protocolRate_meets`, and `protocolRate_step` (raising the fee by one part in 10^9 raises the share by at
  most one part and never lowers it). The share is never above the fee (`protocolRate_le`).
* **Amounts.** Of an amount `a` a fee is taken from, the trader pays `T = ⌈a·f/10^9⌉`; the protocol gets
  `⌈a·protocol(f)/10^9⌉ ≤ T`; the LPs `T` minus that. Every swap that pays anything pays at least one unit to the
  protocol.
* **The fee in force.** On a decaying anti-sniper schedule and with the dynamic fee, the share follows the fee the
  swap pays at that moment: a schedule starting at 50% gives the protocol 5.15% of volume at first, carved out of the
  50%.
* **Bounds.** A pool's fee is at least 0.05% at every point of its schedule (CreatePool refuses a starting fee below
  0.05%, and a schedule whose last value is below it) and at most 89%.
* **Where it goes.** Protocol fees accrue per pool and per token (`pProtoA`, `pProtoB`); `ClaimProtocol`, which
  anyone may send, pays them to a token account owned by the fee destination the build pins
  (`scripts/keys-v2.mjs`): mainnet `FPgQsNzM9kyPYP9bVM5513mDJNbqKGLkAtirSGC9h37F` (the owner's deployer wallet),
  devnet the devnet deployer `GS9oLBwq…`. The destination's token account for each mint must exist (its associated
  account, created by anyone).
* One isolated function: `LeanAmmV2.Fees.protocolRate`.

## 3. Meteora DAMM v2 parity

Read from github.com/MeteoraAg/damm-v2 (`programs/cp-amm`, December 2026) and its SDK (github.com/MeteoraAg/damm-v2-sdk), kept outside the repo
(`/home/ubuntu/amm-v2-scratch`). Behaviour re-made in Lean, no code copied.

### 3.1 Parity table

| DAMM v2 feature | Lean AMM v2 | Notes |
|---|---|---|
| Constant product, full price range | **done** | virtual reserves 0 |
| Concentrated liquidity on one pool-wide √price range [Pmin, Pmax] | **done** | as virtual reserves (§3.2); tested equal to DAMM v2's outputs within one unit |
| Pool creation with initial liquidity, first position | **done** | `CreatePool` |
| Customizable pool (any terms, anyone) | **done** | every pool is customizable |
| Pools from admin configs (static / dynamic config) | not applicable | no admin, no configs; a page can offer presets |
| One pool per pair (`cpool` PDA) | different | any number of pools per pair (pool = new keypair account, as v1) |
| Position NFTs; holder owns the position | **done** | SPL Token mint, supply 1, mint authority given up after minting |
| Position NFT metadata (Token-2022 metadata "Meteora Position NFT") | deferred | the mint is plain SPL Token; metadata needs the mint authority, which the program holds only for one instruction |
| Add / remove liquidity (rounding up / down) | **done** | add by amounts sent (measured), excess refunded; remove by liquidity |
| Remove all liquidity | partial | remove with the full amount; no separate instruction |
| Swap exact in | **done** | |
| Swap exact out, partial fill (`swap2`) | deferred | |
| Fee from 10^9 parts, max 99%, min 0.01% | **done** | max 89%, min 0.05% (at every point of a schedule) |
| Collect fee mode BothToken (fee on output) | **done** | mode 0 |
| Collect fee mode OnlyB (B in either direction) | **done** | mode 1 |
| Collect fee mode Compounding (share of fee into reserves) | **done** | mode 2, `comp` of 10^4 |
| LP fees to positions by fee-per-liquidity accumulators; claim | **done** | 128-bit accumulators ·2^64 (DAMM: 256-bit ·2^128) |
| Protocol fee 20% of fee, referral 20% of that | replaced | the Lean AMM's share, carved out of the fee as DAMM v2 does, by the owner's rule (§2); no referral |
| Partner fee | not applicable | removed from DAMM v2 itself |
| Base fee: fee time scheduler, linear | **done** | equal to DAMM v2 within one unit (tested) |
| Base fee: fee time scheduler, exponential | **done** | 10^18 fixed point instead of Q64.64; within one unit (tested) |
| Base fee: market-cap scheduler (linear / exponential by price growth) | deferred | |
| Base fee: rate limiter | not applicable | deprecated in DAMM v2 |
| Dynamic (volatility) fee | **done** | DAMM v2's formulas; price measured as the effective B reserve (∝ √price at fixed liquidity), rescaled on adds and removes |
| Activation point by slot or timestamp; no swap before | **done** | at most 31 days ahead |
| Alpha vault / whitelisted vault before activation | deferred | |
| Permanent lock of liquidity (still earns fees) | **done** | |
| Vesting lock (cliff, periods), refresh | **done** | one schedule per position at a time (DAMM v2's inner vesting); separate Vesting accounts deferred |
| Split position | deferred | |
| Delegate permissions on positions | deferred | |
| Close position | deferred | an empty position stays; its rent is not recovered |
| Rewards (farming, 2 slots) | deferred | 600 bytes of each pool and 128 of each position are reserved for it |
| Pool status (admin enable / disable), circuit breaker, fee updates by operators | not applicable | no admin by design |
| Token badges / extension whitelist | replaced | any extension (§5) |
| Transfer fee handled (net amounts) | **done** | by measuring the vault (§5) |
| Transfer hooks | **done** (DAMM v2: not supported) | extra accounts passed through |
| Price adjustment by the sole LP | **new** | §4 |

### 3.2 One range as virtual reserves

DAMM v2 keeps √P (Q64.64), the range [√Pmin, √Pmax] and the liquidity L, and all positions share the range. On
that range the pool's real reserves are `x = L(1/√P − 1/√Pmax)`, `y = L(√P − √Pmin)`, so

```
(x + L/√Pmax) · (y + L·√Pmin) = L²
```

a constant product of *effective* reserves `x + vA`, `y + vB` with `vA = L/√Pmax`, `vB = L·√Pmin`. Lean AMM v2
stores real reserves and these virtual reserves (64-bit each) and swaps on the constant product of the effective
reserves, paying out never more than the real reserve: so the price stays in the range exactly as in DAMM v2.
Virtual reserves 0 give the full range. Liquidity is a 64-bit count, √(effective A · effective B) at creation;
adds and removes scale real and virtual reserves in proportion. The creator gives the virtual reserves; a page
computes them from a range. The range is visible on chain: `Pmin = vB²/K`, `Pmax = K/vA²` with
`K = (x + vA)(y + vB)`.

The tests open the same pool in both programs (full range; [0.25, 16]; a narrow [3.61, 4.41]) and run the same
swaps: Lean AMM v2's trader gets what DAMM v2's trader gets, to within one unit (both carve the protocol's share out
of the fee).

Rounding: virtual reserves are rescaled with floors on adds and removes, so a pool's range can only widen by a unit
or so over its life; real amounts are rounded in the pool's favour everywhere (adds up, removes, payouts and
accumulators down, fees up).

### 3.3 Fees in a swap

Fee rate in force `f = min(base + dynamic, 89%)` (base: flat or its schedule's value now); protocol rate
`p = protocolRate(f)`.

* Fee on the output (mode 0 both directions; modes 1, 2 for A→B): `gross = ⌊in·effOut/(effIn + in)⌋`; the trader
  gets `gross − ⌈gross·f⌉`; of that fee the protocol gets `⌈gross·p⌉`, positions the rest; the output reserve falls
  by `gross` (less the compounding share).
* Fee on the input (modes 1, 2 for B→A): `⌈in·f⌉` comes off what arrived, the rest is swapped; split the same way.
* Mode 2: `⌊lpPart·comp/10^4⌋` of the LPs' part goes back into the reserve on the fee side; the rest to positions.
* LPs' part to positions: accumulator += `⌊lpPart·2^64/L⌋` (128 bits, wrapping); a position earns
  `⌊l·(acc − checkpoint)/2^64⌋` and is settled before its liquidity changes. The rounding dust stays in the vault
  (`pOwed` keeps the exact total credited; ClaimFees refuses to pay above it).

## 4. Adjustable pools (price adjustment while the LP is unlocked)

**An adjustable pool is, in effect, unlocked liquidity that its owner can re-price at any moment. Pages must show it
in red.**

**Design.** A pool is adjustable only if it is opened so (`flags` bit 0 of CreatePool, stored at `pAdjust`, never
changed). An adjustable pool has exactly one position, its first: `CreatePosition` is refused on it. The holder of
that position's NFT can send `Adjust`, which sets new real reserves (pulling the difference from the holder or
paying it to them; what arrives counts) and new virtual reserves (the range), and resets the dynamic fee's
references. Adjust is refused unless (`adjustOk`): the pool is adjustable, none of the pool's liquidity is locked
for ever, none of the position's is locked or vesting, and the position's unlocked liquidity equals the pool's.

Meant for programs (a protocol holding the LP in a PDA) that re-price or re-range their own liquidity without
withdrawing and re-creating the pool. The owner's decision (2026-12-12): an adjustment takes effect at once, at any
time, with no delay. Adjusting stays refused once any liquidity is locked or vesting: a locked pool whose owner could
move the price could move it and then buy the pool out, which would defeat the lock.

**Threat model.**

| Who | Could lose | How it is prevented or bounded |
|---|---|---|
| Other LPs | their share of the reserves, moved by a price change | impossible: there are no other LPs. Only adjustable pools can be adjusted; they have one position; Adjust also checks that position holds all the pool's liquidity (theorem `adjust_no_other_liquidity`). |
| Anyone with locked liquidity | the lock's meaning | Adjust is refused once any liquidity in the pool is locked for ever or vesting, for ever after a permanent lock (locks only grow: `lockStep_ok`). |
| LPs' unclaimed fees | fees earned before the adjustment | Adjust does not write the accumulators, the owed counters or the protocol fees (tested). |
| The Lean AMM protocol fee | protocol fees accrued | not written by Adjust (tested). |
| **Traders** | the difference between the quoted price and a price moved just before their swap (a sandwich by the pool's owner) | **bounded by the trader's own minimum output only.** The holder can move the price in the same block, even the same transaction, before a trade. A trader who sets a wide slippage tolerance can lose up to it. Tested: a move just before a swap fails the swap's minimum. |
| A buyer of the position NFT | adjustment rights | rights follow the NFT; the seller loses them at once (tested). |

**Visible on chain.** `pAdjust` (byte 12 of the pool) = 1. Pages must show such pools in red ("the owner can move
this pool's price at any time, instantly; your minimum output is your only protection"), count their liquidity as
unlocked, and default to tight slippage. A holder gives the right up for good by locking any liquidity (one unit
will do).

## 5. Any token extension

The program accepts any SPL Token or Token-2022 mint for either side, with any extension, and records what the mint
can do in the pool: `pRiskA`, `pRiskB` (u32 each), bit `t` for each Token-2022 extension type `t` present (0–28),
bit 29 when new token accounts start frozen (DefaultAccountState = frozen), bit 30 for an extension type above 28,
bit 31 when the mint has a freeze authority. **It also records who holds each power, by address** (32 bytes each,
zero when nobody; mint A at `pWhoA` = byte 424, mint B at `pWhoB` = byte 552):

| Offset | Who | Can |
|---|---|---|
| +0 | permanent delegate (extension 12) | transfer or burn any amount from any account of the mint, the pool's vault included |
| +32 | freeze authority (the mint's) | freeze the pool's vault: no movement of that token in or out |
| +64 | transfer hook program (extension 14) | run on every transfer and refuse it |
| +96 | pause authority (extension 26) | stop every transfer of the token |

Pages should show "`<address>` can move tokens in this pool" (delegate) or "can freeze / stop this token" with a
warning, from these bytes, and read the mint for the rest. Of the permanent delegate the owner's intent is that a
protocol program holds it and uses it; the pool cannot tell a program from a person: it records the address. The
hook's authority (which can change the hook program) is not recorded; a page reads it from the mint. The addresses
are those at pool creation: a mint's authorities can change later (a page should read the mint too).

The pool stays consistent with its vaults by three rules:

1. **Every transfer in is measured**: what counts is the increase of the vault's balance, not the amount asked.
   A transfer fee is the sender's: the pool prices a swap and credits a deposit on what arrived.
2. **Swaps check the minimum against what the trader's account received** (after any transfer fee out).
3. **A swap or deposit is refused while either vault holds less than the pool owes from it** (reserve + LP fees owed
   + protocol fees): error 6, "impaired". Withdrawals and claims still pay by the books, in the order sent.

Transfer hooks: every transfer is `TransferChecked` with up to 8 extra accounts per transfer, passed through as the
client gives them (resolved as for any Token-2022 transfer: the hook's extra accounts, its program, its validation
account; the counts are in each instruction's data). A hook cannot call back into the pool (Solana refuses
re-entrancy) and cannot sign for the pool's authority.

| Extension | What happens in a pool | Risk to the pool |
|---|---|---|
| Transfer fee | priced and credited on what arrives; the fee withheld in the vault is not counted | none to the books; traders and LPs pay the fee on each transfer |
| Transfer hook | hook runs on every transfer; its accounts passed through | disclosed only, traders take the risk (the owner's decision): the hook can refuse transfers, and one that refuses everything freezes swaps, adds, removes and claims of that token; the hook's authority can change the hook program at any time |
| **Permanent delegate** | allowed (the owner's decision: meant for a protocol program that holds it); its address recorded | **the delegate can transfer any amount out of the vault at any time. This cannot be prevented, only disclosed.** After such a transfer the pool is short: swaps and adds are refused, withdrawals are paid first come first served until the vault is empty. |
| Default account state (frozen) | the vaults start frozen; the freeze authority must thaw them before the pool can be funded | the freeze authority can freeze the vault later: all movement of that token stops |
| Freeze authority (any mint) | normal | can freeze the vault (as above) |
| Pausable | normal while not paused | the pause authority stops all transfers of the token, in and out |
| Mint close authority | normal | a mint with supply can't be closed; the pool is funded at creation, so its vault is never empty |
| Non-transferable | the pool cannot be funded (Token-2022 refuses the transfer); CreatePool fails | none |
| Confidential transfers | normal transfers work; the vault holds no confidential balance | none known |
| Interest-bearing, scaled UI amount | raw amounts are what the pool counts | the displayed amount differs from the raw amount; pages must show both or the UI amount |
| Metadata, metadata pointer, groups | none | none |
| Memo transfer, CPI guard (account extensions) | apply to users' own accounts; a user with CPI guard on cannot trade through the pool | none to the pool |

Wrapped SOL is an SPL token like any other (the client wraps).

## 6. Accounts and instructions

Pool: 1,024 bytes (680 used: the `who` addresses of §5 at 424–680; the rest kept for rewards), owned by the program, a new keypair account the creator makes (as v1). Position: 320 bytes,
likewise. Offsets are the `p…` and `q…` constants in `Program.lean`. The pool's authority is `["auth", pool, bump]`
of the program (checked by hashing; it must not sign); its vaults are its token accounts (associated ones will do),
empty, no delegate, no close authority. The position NFT mint is a fresh SPL Token mint the user creates with the
pool's authority as mint authority, no freeze authority, 0 decimals, no supply; the program mints its one token and
sets the mint authority to none. A position belongs to whoever holds that token (an SPL Token account of the mint,
owned by the signer, balance 1).

| # | Instruction | Signer | Data |
|---|---|---|---|
| 0 | CreatePool | creator, pool, position | bump, flags (adjustable, by time), collect mode, schedule mode, dynamic on, extra-account counts, cliff fee, periods, period, reduction, activation, virtual A/B, amounts A/B, compounding, filter, decay, reduction, max volatility, variable fee control (96 bytes) |
| 1 | AddLiquidity | NFT holder | amount A, amount B (sent; the excess comes back), minimum liquidity, extra counts |
| 2 | RemoveLiquidity | NFT holder | liquidity, minimum A, minimum B, extra counts |
| 3 | Swap | trader | direction, amount in, minimum out (of what arrives), extra counts |
| 4 | ClaimFees | NFT holder | extra counts |
| 5 | Lock | NFT holder | for ever, vesting at the cliff, per period, periods, cliff point, period length |
| 6 | ClaimProtocol | anyone | side, extra count |
| 7 | Adjust | NFT holder | reserve A, reserve B, virtual A, virtual B, extra counts |
| 8 | CreatePosition | owner, position | (none) |

Every account must be a distinct entry, but token program slots (which may repeat) and the extra accounts of
transfers (which may name any account, as a hook needs). Errors: 1 bad pool, 2 bad position, 3 not the NFT holder,
4 bad terms, 5 not active yet, 6 impaired (a vault short of the books), 7 slippage, 8 locked, 9 not adjustable,
10 too many extra accounts, 11 bad mint, 12 bad vault, 13 arithmetic, 14 bad NFT mint.

## 7. What anyone can and cannot do (threat model)

* **No admin.** No key can change a pool's terms, pause it, or take from it. The fee terms are written once, at
  creation. The program itself is upgradeable by its deployer while it is not made final (devnet builds are
  upgradeable; mainnet's authority is the owner's decision).
* **Positions** move only with the NFT holder's signature; the NFT cannot be forged (owner program, mint, owner field
  and balance are all checked), duplicated (no mint authority left) or reused (a used mint has supply 1 and no
  authority).
* **The protocol fee** cannot be avoided: every swap that pays anything pays at least one unit; splitting a swap
  pays no less (tested); only CreatePool writes the fee terms; no pool charges under 0.05%.
* **Rounding** cannot be farmed: adds round up, removes down, accumulators down; add-and-remove cycles and swap round
  trips lose (tested).
* **Locks** only grow: no instruction moves liquidity out of the permanent lock; vesting liquidity is released only
  by its schedule.
* **The vaults** cover the books after every step of a 400-step random run (tested), and the swap arithmetic keeps
  them balanced to the unit (proven, §8). The exception is a token's own powers (§5): a permanent delegate, a
  freeze or pause authority, a hook.
* **Not covered**: the compiled program against its source (v1 has such a proof; v2 does not yet), compute limits
  of extreme inputs, what the token programs and hooks do, and economic attacks on concentrated pools beyond those
  DAMM v2 itself has.

## 8. Proofs

`make v2-proofs` builds `LeanAmmV2.Proofs` and prints what each theorem rests on. All are about the program's own
functions (the definitions the program is compiled from), not a model. No `sorry`.

| Theorem | File | Says |
|---|---|---|
| `protocolRate_toNat`, `protocolRate_examples` | Fees | the rule of §2 exactly; 1% → 0.25%, 2% → 0.35%, 1.5% → 0.30%, 0.5% → 0.25%, 0.1% → 0.05%, 0.05% → 0.025% |
| `protocolRate_meets`, `protocolRate_step`, `protocolRate_mono` | Fees | **continuous**: the rules meet at 0.5% and 1%; one part more of fee moves the share by at most one part; monotone |
| `protocolRate_le`, `lpRate_le` | Fees | the share is never above the fee (carved out); the fee is at most 89% |
| `swapIn_ok`, `swapOut_ok` | Steps | whenever a swap succeeds: **the trader pays exactly ⌈amount·fee/10^9⌉** and is priced on the rest; **the protocol's ⌈amount·share/10^9⌉ is carved out of it**, the LPs get the rest; **the books balance to the unit** (each side's reserve + fees kept changes by exactly what arrived or was paid out); the payout is below the real reserve; the product of the effective reserves does not fall |
| `addStep_ok`, `removeStep_ok` | Steps | an add pays ⌈dl·res/L⌉ per side, at most what arrived, and at least its share; a remove pays ⌊dl·res/L⌋, at most its share and the reserve |
| `lockStep_ok`, `vestStep_keeps` | Locks | a lock moves unlocked liquidity to locked only, the permanent amount only grows; vesting only moves vesting to unlocked |
| `adjustOk_spec`, `adjust_no_other_liquidity` | Locks | an adjustment that is allowed finds every other position with no liquidity, nothing locked |
| `mul128_exact`, `mulHi_toNat`, `shlDiv_exact`, `add128_exact`, `sub128_exact`, `earned_toNat` | Wide | the 128-bit helpers against `Nat`; what a position earns is exactly ⌊l·Δacc/2^64⌋ (capped at 2^64 − 1) |
| `distribute_le` | Wide | the positions' shares of a fee, as the accumulator computes them, never sum to more than the fee |
| `mulDivW_spec`, `mulDivCeilW_spec`, `mulDiv_ok`, `mulDivCeil_ok` | Wide | the program's own 128-bit multiply-and-divide is exactly ⌊a·b/d⌋, ⌈a·b/d⌉ |

Every theorem rests on Lean's standard axioms only (`propext`, `Classical.choice`, `Quot.sound`): the swap, add and
remove functions use the program's own multiply-and-divide (`LeanAmmV2.Wide.mulDiv`), whose proofs are plain kernel
proofs, rather than lean-svm's, whose proofs use the `bv_decide` SAT solver (checked by compiled code, an extra
axiom per lemma). The rest of the program (rescaling virtual reserves, the dynamic fee, schedules) still uses
lean-svm's `mulDiv64`; nothing proven depends on it.

**Not proven (tested instead):** the 0.05% minimum at CreatePool; the recorded addresses of §5; the instructions as wholes (which accounts they accept, what each transfer moves);
the invariant that the positions' liquidity sums to the pool's and that every vault covers its books across
instructions (checked after each step of the random run); the schedules' and dynamic fee's values (checked against
DAMM v2 and the formulas); the compiled bytes against the source.

## 9. Tests

`make v2-test`: LiteSVM 0.18.2 with the runtime features active on devnet and mainnet, real SPL Token, Token-2022
and associated token account programs, Meteora DAMM v2's mainnet bytes, and the Lean test hook. 355 checks (see the
last line of `build/v2-test.log`): core life of a pool, the fee table, collect modes, ranges and single-sided pools,
schedules and activation, the dynamic fee, locks and vesting, adjustable pools, every Token-2022 extension, a
random run, the red team (fee bypass, rounding, price adjustment on shared pools and before a trade, duplicate
accounts, fake and wrong token programs, other pools' accounts, extra-account limits, NFT spoofing and reuse, bad
opening accounts), and the DAMM v2 comparison.

## 10. Devnet

Program `E89Ehoojf4R2fVANATZP1Vt1GmcRXbSdmicY87BfswjC` (devnet, upgradeable, authority the devnet deployer
`GS9oLBwq…`; program keypair in `~/.config/lean-amm-v2/devnet/`, not in the repo). First deployed 2026-12-12 at slot
532,081,420; upgraded to the owner's fee decisions at slot 532,090,504 from `build/lean_amm_v2_devnet.so` (44,272
bytes, sha256 `f74e28a1…edc67bac`); its dump equals the build byte for byte. `node e2e-v2/e2e.mjs E89Eho…` (after
`npm install` in `e2e-v2/`, with `HELIUS_DEVNET_RPC_URL` set): a Token-2022 token with a 1% transfer fee and a
permanent delegate (its address recorded) against an SPL token at a 2% fee (swaps checked to the unit: the trader pays
exactly 2%, the protocol's 0.35% carved out of it; a second position, fees claimed, a lock, the protocol fee claimed
to the devnet destination, the books after every step), and an adjustable pool on a range (Adjust, refused second
position, refused Adjust after a lock): 24 checks, 0 failed (`e2e-v2/devnet-e2e.log` has every signature).

## 11. Mainnet

Prepared, not deployed: `build/lean_amm_v2.so` (`make v2-mainnet`), 44,272 bytes, sha256
`99827bdde9ba8c9e602228aee02e0ca9a90ca3cbbd47714fe0425153e179c5d3`, fee destination and (at deploy) upgrade authority
`FPgQsNzM9kyPYP9bVM5513mDJNbqKGLkAtirSGC9h37F`. It differs from the devnet build only in the 32 bytes of that key, and
rebuilds byte for byte. `DEPLOY-v2.md` has the plan and its cost.

Deferred (in order of value): exact-out and partial-fill swaps; close position (rent back); rewards (farming);
refilling a pool all of whose liquidity was removed (it stays empty; open a new one); position NFT metadata;
market-cap fee scheduler; alpha vault; split position; delegate permissions; the bytecode proof (v1's method,
`lean-solana-kit`): v2 has no proof yet that its compiled bytes do what its Lean source does.

## 12. The owner's decisions (2026-12-12)

1. The protocol's share is linear above 1% (as built).
2. Carved out of the pool's fee, not on top: the trader pays exactly the pool's fee (§2).
3. Below 0.5% the protocol takes half the fee; 0.25% from 0.5% to 1%; continuous (proven).
4. Pools charge at least 0.05%, at every point of a schedule.
5. The share follows the fee in force (schedules, dynamic fee).
6. The fee is capped at 89%.
7. Permanent delegates allowed (meant for protocol programs that hold them); the pool records the delegate's,
   freeze authority's, hook program's and pause authority's addresses for pages to show with a warning (§5).
8. Adjustable pools adjust instantly, any time; refused once anything is locked or vesting; they are in effect
   unlocked liquidity; pages show them in red (§4).
9. Transfer hooks: disclosed only; traders take the risk.
10. Mainnet: fee destination and upgrade authority `FPgQsNzM…`; upgradeable for now; deployed only on the owner's
    separate approval (`DEPLOY-v2.md`).
11. v2 replaces v1 for new pools; v1 pools are grandfathered (§13).

## 13. v1 and v2 side by side: what the site and backend must change

v1 (`AMXwyCL9aEBrbEWdMEi1ro89VCwPhNrQPdeRkGCf9n8E`) stays live and unchanged: its pools keep trading, its LPs keep
withdrawing. Nothing has been changed yet in the site (`web/`), the backend (`server/`, Railway) or v1; when v2 is on
mainnet:

* **Create: v2 only.** The Create view opens pools on v2 alone (CreatePool: a 1,024-byte pool account and a 320-byte
  position account made by the creator, the authority's vaults, a fresh SPL Token NFT mint with the pool's authority
  as mint authority, the creator's NFT account). Inputs: the fee (0.05% to 89%), its optional schedule and dynamic
  fee, the collect mode, the price range (as virtual reserves: §3.2) or full range, the activation time, and the
  adjustable flag (with the red warning of §4). The v1 OpenPool/OpenCurve paths go; launches (curves) stay on v1 until
  v2 has an equivalent.
* **Pools list and routing: both programs.** List v1 pools (256 bytes, magic `LEANAMM1`) and v2 pools (1,024 bytes,
  magic `LEANAMM2`) by `getProgramAccounts` on each. Quote v2 pools on effective reserves (real + virtual), the fee in
  force (schedule from the clock and `pAct`/`pCliff`/`pPeriods`/`pFreq`/`pRed`, dynamic part from `pVa`/`pVfc`), the
  collect mode, and the input mint's transfer fee; route each swap to the best pool of either program. v2 swaps need
  the transfer-hook extra accounts of each mint (resolved as `@solana/spl-token` does) and the counts in the data.
* **Risk flags.** For every v2 pool show: adjustable (byte 12) in red; the risk bits (`pRiskA/B`); "`<address>` can
  move tokens in this pool" for a permanent delegate and "can freeze / stop this token" for a freeze authority, hook
  program or pause authority (`pWhoA/B`, §5), checked against the mint's current state; a pool whose vault holds less
  than its books ("impaired": swaps refused); the activation time while in the future.
* **Positions.** A "your positions" view for v2: the wallet's SPL Token accounts holding one token of a mint that a
  v2 position names (`getProgramAccounts` with a filter on the position's NFT mint at offset 40); add, remove, claim
  fees, lock (permanent / vesting), and Adjust for adjustable pools.
* **Backend.** `/pools`: index v2 pools and positions, TVL from real reserves (fees owed and protocol fees apart);
  `/volume`, `/trades`, `/chart`: v2 swaps (instruction 3) beside v1's; the relay's `sendTransaction` filter (server
  and `web/api/rpc.js`) must accept transactions whose top-level instruction calls the v2 program.
* **Protocol fees.** Someone sends `ClaimProtocol` per pool and token now and then (a crank, or by hand), after the
  fee destination's associated token account for that mint exists.
* **Elsewhere.** DefiLlama adapters (TVL and volume) must add the v2 program; the solana-verify image (`verify/`)
  needs a v2 target before v2 can get the explorers' verified mark; README and the docs page describe v2.
