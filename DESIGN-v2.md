# Lean AMM v2: design

Status: branch `v2` of lean-amm, December 2026. Devnet only; nothing of v2 is on mainnet. No independent review has
been done yet. Proofs and tests describe what they check and nothing more (§8, §9).

The owner's request (2026-12-11):

> Lean amm has a scalably 0.25% fee of all LP fees no matter what, then 0.1% additional for every 1% above 1% lp
> fee. So 1% lp fee = 0.25% lean amm fee, 2% = 0.35% etc. Additionally, we want to essentially clone everything
> about meteora's LP and put it into the lean amm. We want people to be able to adjust the price if LP is unlocked
> (will be used for smart contracts who want to adjust price) we want people to be able to launch with ANY token
> extension, including permanent delegate etc.

What v2 is: one sBPF program, written in Lean 4 and compiled by lean-svm, in `LeanAmmV2/` (≈1,000 lines of
program, the rest proofs). It re-implements the behaviour of Meteora DAMM v2 (read from its open-source code, none
of it copied) with three additions: the Lean AMM protocol fee, adjustable pools, and pools of any Token-2022 mint.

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

### As implemented

Rates are parts in 10^9 (DAMM v2's unit: 10,000,000 = 1%). For a swap whose LP fee rate is `lp`:

```
protocol(lp) = 0.25%                             if lp ≤ 1%
             = 0.25% + (lp − 1%) / 10            if lp > 1%      (0.1% per 1%, linear, rounded down to 10^-9)
```

| LP fee | 0% | 0.5% | 1% | 1.5% | 2% | 2.5% | 10% | 50% | 89% (cap) |
|---|---|---|---|---|---|---|---|---|---|
| protocol fee | 0.25% | 0.25% | 0.25% | 0.30% | 0.35% | 0.40% | 1.15% | 5.15% | 9.05% |

* **On top of the LP fee.** A swap pays the LP fee and the protocol fee, both taken from the same token (the fee
  side of the pool's collect mode, §3.3), each `⌈amount·rate/10^9⌉`: rounded up, so the trader never pays less
  than the rate, and any swap that pays anything pays at least one unit of protocol fee.
* **It follows the LP fee the swap actually pays**: base fee after its schedule, plus the dynamic fee. During an
  anti-sniper schedule starting at 50%, the protocol fee starts at 5.15%.
* **Cap.** The LP fee a swap pays is capped at 89%, so that LP fee plus protocol fee is at most 98.05% (DAMM v2
  caps its total at 99%).
* **Where it goes.** Protocol fees accrue per pool and per token (`pProtoA`, `pProtoB`); `ClaimProtocol`, which
  anyone may send, pays them to a token account owned by the fee destination the build pins
  (`scripts/keys-v2.mjs`: devnet = the devnet deployer wallet `GS9oLBwq…`; mainnet = a placeholder, and
  `make v2-mainnet` refuses to build until the owner sets it). The destination's token account for each mint must
  exist (its associated account, created by anyone).
* One isolated function: `LeanAmmV2.Fees.protocolRate`, three lines. The step reading is one line, given in a
  comment there.

### Open questions for the owner

1. **Linear or steps?** "0.1% additional for every 1% above 1%" is implemented as linear: a 1.5% LP fee pays
   0.30%. The other reading is whole steps: 1.5% pays 0.25%, and 1.99% pays 0.25% too, so creators would set
   1.99% instead of 2%. Linear has no such cliff. Change: `protoBase + (lp - protoKnee) / protoKnee * 1000000`.
2. **On top of, or carved out of, the LP fee?** Implemented on top: an LP fee of 1% means the trader pays 1.25%
   and LPs keep their whole 1%. Carved out would mean the trader pays 1%, LPs get 0.75%. "0.25% fee of all LP fees"
   could also be read as "25% of the LP fee" at 1% (which is the same number at 1% and differs elsewhere). The owner's
   examples (1% → 0.25%, 2% → 0.35%) fit all readings. Carving out is a change to `swapIn`/`swapOut` (LP fee minus
   protocol fee) and its proofs.
3. **Below 1%.** Implemented as "no matter what": a 0.05% LP fee pool pays 0.25% protocol fee, five times its LP
   fee. Pools for stable pairs would be uncompetitive. Possible alternative: min(0.25%, LP fee) below 1%.
4. **Schedules.** The protocol fee follows a decaying anti-sniper LP fee (5.15% at a 50% start). An alternative is to
   charge the protocol fee on the schedule's final fee only.
5. **The cap** (89% LP fee) and **the fee destination** (one key for all mints, claimable by anyone to that key's
   token accounts; a multisig vault is the natural owner).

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
| Fee from 10^9 parts, max 99% | **done** | max LP 89% (+ protocol ≤ 9.05%) |
| Collect fee mode BothToken (fee on output) | **done** | mode 0 |
| Collect fee mode OnlyB (B in either direction) | **done** | mode 1 |
| Collect fee mode Compounding (share of fee into reserves) | **done** | mode 2, `comp` of 10^4 |
| LP fees to positions by fee-per-liquidity accumulators; claim | **done** | 128-bit accumulators ·2^64 (DAMM: 256-bit ·2^128) |
| Protocol fee 20% of fee, referral 20% of that | replaced | the Lean AMM protocol fee on top (§2); no referral |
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
swaps: Lean AMM v2's output plus its protocol fee equals DAMM v2's output to within one unit.

Rounding: virtual reserves are rescaled with floors on adds and removes, so a pool's range can only widen by a unit
or so over its life; real amounts are rounded in the pool's favour everywhere (adds up, removes, payouts and
accumulators down, fees up).

### 3.3 Fees in a swap

LP fee rate = min(base + dynamic, 89%); protocol rate = `protocolRate(LP rate)`.

* Fee on the output (mode 0 both directions; modes 1, 2 for A→B): `gross = ⌊in·effOut/(effIn + in)⌋`, then
  `lpFee = ⌈gross·lp⌉`, `protoFee = ⌈gross·proto⌉`, the trader gets `gross − lpFee − protoFee`; the output reserve
  falls by `gross` (less the compounding share).
* Fee on the input (modes 1, 2 for B→A): the fees `⌈in·lp⌉`, `⌈in·proto⌉` come off what arrived, the rest is swapped.
* Mode 2: `⌊lpFee·comp/10^4⌋` goes back into the reserve on the fee side; the rest to positions.
* LP fee to positions: accumulator += `⌊lpFee·2^64/L⌋` (128 bits, wrapping); a position earns
  `⌊l·(acc − checkpoint)/2^64⌋` and is settled before its liquidity changes. The rounding dust stays in the vault
  (`pOwed` keeps the exact total credited; ClaimFees refuses to pay above it).

## 4. Adjustable pools (price adjustment while the LP is unlocked)

**Design.** A pool is adjustable only if it is opened so (`flags` bit 0 of CreatePool, stored at `pAdjust`, never
changed). An adjustable pool has exactly one position, its first: `CreatePosition` is refused on it. The holder of
that position's NFT can send `Adjust`, which sets new real reserves (pulling the difference from the holder or
paying it to them; what arrives counts) and new virtual reserves (the range), and resets the dynamic fee's
references. Adjust is refused unless (`adjustOk`): the pool is adjustable, none of the pool's liquidity is locked
for ever, none of the position's is locked or vesting, and the position's unlocked liquidity equals the pool's.

Meant for programs (a protocol holding the LP in a PDA) that re-price or re-range their own liquidity without
withdrawing and re-creating the pool.

**Threat model.**

| Who | Could lose | How it is prevented or bounded |
|---|---|---|
| Other LPs | their share of the reserves, moved by a price change | impossible: there are no other LPs. Only adjustable pools can be adjusted; they have one position; Adjust also checks that position holds all the pool's liquidity (theorem `adjust_no_other_liquidity`). |
| Anyone with locked liquidity | the lock's meaning | Adjust is refused once any liquidity in the pool is locked for ever or vesting, for ever after a permanent lock (locks only grow: `lockStep_ok`). |
| LPs' unclaimed fees | fees earned before the adjustment | Adjust does not write the accumulators, the owed counters or the protocol fees (tested). |
| The Lean AMM protocol fee | protocol fees accrued | not written by Adjust (tested). |
| **Traders** | the difference between the quoted price and a price moved just before their swap (a sandwich by the pool's owner) | **bounded by the trader's own minimum output only.** The holder can move the price in the same block, even the same transaction, before a trade. A trader who sets a wide slippage tolerance can lose up to it. Tested: a move just before a swap fails the swap's minimum. |
| A buyer of the position NFT | adjustment rights | rights follow the NFT; the seller loses them at once (tested). |

**Visible on chain.** `pAdjust` (byte 12 of the pool) = 1. A page should show such pools in red ("the owner can move
this pool's price at any time; your minimum output is your only protection") and default to tight slippage. Open
questions for the owner: whether Adjust should take effect only after a delay (a time lock would stop same-block
sandwiching), and whether a position should be able to give the right up (it can now only by locking some liquidity
for ever).

## 5. Any token extension

The program accepts any SPL Token or Token-2022 mint for either side, with any extension, and records what the mint
can do in the pool: `pRiskA`, `pRiskB` (u32 each), bit `t` for each Token-2022 extension type `t` present (0–28),
bit 29 when new token accounts start frozen (DefaultAccountState = frozen), bit 30 for an extension type above 28,
bit 31 when the mint has a freeze authority. Pages should read these bits (and the mint itself) and warn.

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
| Transfer hook | hook runs on every transfer; its accounts passed through | the hook can refuse transfers: a hook that refuses everything freezes swaps, adds, removes and claims of that token; the hook's authority can change the hook program at any time |
| **Permanent delegate** | works normally | **the delegate can transfer any amount out of the vault at any time. This cannot be prevented, only disclosed.** After such a transfer the pool is short: swaps and adds are refused, withdrawals are paid first come first served until the vault is empty. |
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

Pool: 1,024 bytes, owned by the program, a new keypair account the creator makes (as v1). Position: 320 bytes,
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
  pays no less (tested); only CreatePool writes the fee terms.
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
| `protocolRate_toNat`, `protocolRate_examples`, `protocolRate_ge`, `protocolRate_mono` | Fees | the formula of §2 exactly; 1% → 0.25%, 2% → 0.35%, 1.5% → 0.30%, below 1% → 0.25%; at least 0.25% always; monotone |
| `lpRate_le`, `total_fee_le` | Fees | the LP fee is at most 89%; LP + protocol fee at most 98.05% |
| `swapIn_ok`, `swapOut_ok` | Steps | whenever a swap succeeds: the fees are exactly ⌈amount·rate/10^9⌉; **the books balance to the unit** (each side's reserve + fees kept changes by exactly what arrived or was paid out); the payout is below the real reserve; the product of the effective reserves does not fall |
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

**Not proven (tested instead):** the instructions as wholes (which accounts they accept, what each transfer moves);
the invariant that the positions' liquidity sums to the pool's and that every vault covers its books across
instructions (checked after each step of the random run); the schedules' and dynamic fee's values (checked against
DAMM v2 and the formulas); the compiled bytes against the source.

## 9. Tests

`make v2-test`: LiteSVM 0.18.2 with the runtime features active on devnet and mainnet, real SPL Token, Token-2022
and associated token account programs, Meteora DAMM v2's mainnet bytes, and the Lean test hook. 334 checks (see the
last line of `build/v2-test.log`): core life of a pool, the fee table, collect modes, ranges and single-sided pools,
schedules and activation, the dynamic fee, locks and vesting, adjustable pools, every Token-2022 extension, a
random run, the red team (fee bypass, rounding, price adjustment on shared pools and before a trade, duplicate
accounts, fake and wrong token programs, other pools' accounts, extra-account limits, NFT spoofing and reuse, bad
opening accounts), and the DAMM v2 comparison.

## 10. Devnet

Program `E89Ehoojf4R2fVANATZP1Vt1GmcRXbSdmicY87BfswjC` (devnet, upgradeable, authority the devnet deployer
`GS9oLBwq…`; program keypair in `~/.config/lean-amm-v2/devnet/`, not in the repo), deployed 2026-12-12 at slot
532,081,420 from `build/lean_amm_v2_devnet.so` (43,248 bytes, sha256 `27fcdcd7…7e9ed4f27`); its dump equals the build
byte for byte. `node e2e-v2/e2e.mjs E89Eho…` (after `npm install` in `e2e-v2/`, with `HELIUS_DEVNET_RPC_URL` set):
a Token-2022 token with a 1% transfer fee and a permanent delegate against an SPL token at a 2% LP fee (swaps checked
to the unit, the 0.35% protocol fee, a second position, fees claimed, a lock, the protocol fee claimed to the devnet
destination, the books after every step), and an adjustable pool on a range (Adjust, refused second position,
refused Adjust after a lock): 23 checks, 0 failed (`e2e-v2/devnet-e2e.log` has every signature).

## 11. Deferred, and what the owner must decide

Deferred (in order of value): exact-out and partial-fill swaps; close position (rent back); rewards (farming);
refilling a pool all of whose liquidity was removed (it stays empty; open a new one);
position NFT metadata; market-cap fee scheduler; alpha vault; split position; delegate permissions; the bytecode
proof (v1's method, `lean-solana-kit`); a page (the market page of v1 does not know v2 yet).

Decisions for the owner:

1. The protocol fee readings (§2: linear vs steps, on top vs carved out, below 1%, during schedules, the cap).
2. The mainnet fee destination (a multisig vault is the natural owner) and who holds the program's upgrade
   authority, or whether to make it final.
3. **Permanent delegates**: accept (disclosed in the pool's risk bits) as the owner asked, knowing such a delegate
   can empty a vault at any time and LPs and traders of that pool can lose everything in it. The page should refuse
   to list such pools by default, or show them in red.
4. **Adjustable pools**: as designed (one position, owner can sandwich within the trader's slippage), or with a
   delay before an adjustment takes effect.
5. Hooks, pausable and freezable mints: a hook or pause can stop a pool's token for good. Disclosed, not
   prevented.
6. Whether v2 replaces v1 (AMXwyCL9…) on mainnet or lives beside it, and whether to bring v2's bytecode proof up to
   v1's level before mainnet.
