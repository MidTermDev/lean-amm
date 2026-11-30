# Lean AMM

A constant-product market (x · y = k) on Solana, **written in Lean 4** and compiled to sBPF v3 by
[lean-svm](https://github.com/aeyakovenko/lean-svm), with a market page that trades on it.

- **0% platform fee.** Each pool's fee (0.01%, 0.05%, 0.3% or 1%, chosen when it opens) goes entirely to
  the people who provide its liquidity. Neither the program nor the page takes anything.
- **No admin.** No key can change a pool, pause it, take a fee from it or take from it. Anyone can open a
  pool for any two SPL Token or Token-2022 tokens.
- **Proven arithmetic.** Lean's kernel checks that a swap never lowers the pool's product, that a deposit
  pays for its shares and a withdrawal is paid no more than its shares are worth, so nothing a user does
  lowers what anyone else's share is worth.
- **Small.** The program is 19 KB of sBPF with no heap allocation; a swap costs about 4,300 compute units
  between two SPL tokens (most of it the token program's).

> **Unaudited.** This is new code. It is tested in Agave's own runtime (below) but has not been audited.
> Pools are permissionless: check the mint addresses of what you trade. Use only what you can afford to lose.

## The program

[`LeanAmm/Program.lean`](LeanAmm/Program.lean) starts from lean-svm's `Examples/Amm.lean` (Anatoly
Yakovenko) and adds what an AMM that holds funds needs:

| | lean-svm's example | Lean AMM |
|---|---|---|
| Shares | one counter in the pool: **any signer could withdraw the whole pool** | an LP token, minted to depositors and burnt by its holder on withdrawal |
| Vaults | any accounts named at opening | token accounts of the pool's authority, which the program proves is its own by signing for it; empty, no delegate, no close authority |
| Token-2022 | any mint | mints with a transfer fee, transfer hook, permanent delegate, default-frozen accounts, pausing or any unknown extension refused: they would let the vault drift from what the pool counts |
| Accounts | read in place | every account must be a full, distinct one (only token programs may repeat), and the pool's own: its mints, vaults, LP mint and authority as recorded |
| Deposits | exact amounts, the excess lost to the pool | as many shares as the scarcer side pays for; the depositor pays their worth, rounded up |
| First deposit | √(a·b) in 64 bits (overflows) | √(a·b) without overflow; 1,000 shares stay with the pool for ever |
| Decimals | taken from the instruction | read from the mints |
| Opening | anyone, any account | only with the pool account's own signature |

Instructions (the layouts are in the file's header):

| | | accounts |
|---|---|---|
| 0 | **OpenPool** `bump, fee` | pool (signer), authority, mints, vaults, LP mint, programs |
| 1 | **Deposit** `maxA, maxB, minShares` | user, pool, authority, mints, vaults, the user's token accounts, LP mint, the user's LP account, programs |
| 2 | **Swap** `direction, amountIn, minOut` | user, pool, authority, mints, vaults, the user's token accounts, programs |
| 3 | **Withdraw** `shares, minA, minB` | as Deposit |

The pool's authority is the address `["auth", pool, bump]` of the program; its vaults can be its
associated token accounts; the LP mint is an SPL Token mint whose only minter is the authority.

## What is proven

[`LeanAmm/Math.lean`](LeanAmm/Math.lean): the formulas the program computes (in 64 bits, with 128-bit
products, refusing anything that does not fit), and nine theorems about them, checked by Lean's kernel:

- `swap_keeps_k`, `swap_never_drains`: a swap never lowers x · y, and never empties a reserve.
- `deposit_pays_for_shares`, `deposit_keeps_share_value`: a deposit pays at least what its shares are
  worth, so what each share is worth does not fall.
- `deposit_within_max`, `deposit_within_max_b`: and never takes more than the depositor allowed.
- `payout_at_most_worth`, `payout_within_reserve`, `withdrawal_keeps_share_value`: a withdrawal is paid
  no more than its shares are worth and no more than the pool holds, so the shares left lose nothing.

`make proofs` prints what each rests on: `propext` and `Quot.sound` at most, no `sorry`, no axiom of ours.
What is proven is the arithmetic; that the program uses exactly these formulas is checked by the tests.

## Tests

`make test` runs `build/lean_amm.so` in [LiteSVM](https://github.com/LiteSVM/litesvm) (Agave's runtime,
with mainnet's features, so p-token as SPL Token, and the real Token-2022 and associated token account
programs): 56 checks.

- The life of a pool for SPL Token, Token-2022 and mixed pairs: opening, the first deposit, a deposit
  that offers more of one side than the price asks, swaps both ways (each output compared with the formula
  to the unit, k checked after each), a withdrawal, everything withdrawn but the locked shares.
- What must be refused: a vault that belongs to someone else, an authority that is not the program's (or
  another bump), a vault with a delegate, an LP mint with a freeze authority or another minter, a fee above
  10%, a pool of a token with itself, an opening without the pool's signature, a second opening, a swap
  paying from an account that is not the vault, a vault named twice, a fake token program, a pool never
  opened, withdrawing shares one does not hold, slippage below the minimum, Token-2022 mints with a transfer
  fee or a permanent delegate (and one with a metadata pointer taken).
- 2,000 random swaps, deposits and withdrawals by four users: after each, the vaults hold exactly what the
  pool counts, the LP supply is the shares less those locked, and k has not fallen through a swap.

The market page's transactions are tested too: [`web/test/e2e.mjs`](web/test/e2e.mjs) opens, funds,
swaps on and empties a token pair and a SOL pair on `solana-test-validator` 4.3 (SOL wrapped and unwrapped
in the same transaction), and the page itself was driven in headless Chromium with a Wallet Standard test
wallet: a pool opened from the page, and a swap that received exactly what the page quoted.

## Build, deploy, verify

```sh
make                 # build/lean_amm.so (Lean 4.36; lean-svm is fetched by Lake)
make test            # the LiteSVM checks (Rust)
WALLET=~/.config/solana/id.json URL=mainnet-beta scripts/deploy.sh
```

`scripts/deploy.sh` needs the Solana CLI 4.x (3.x does not know sBPF v3, which mainnet has run since slot
428,976,000). It makes the program's address (`keys/program.json`, kept out of git) on its first run,
deploys (about 0.14 SOL of rent), and points the page at it. The wallet that deploys is the upgrade
authority; `solana program set-upgrade-authority <PROGRAM> --final` makes the program immutable.

The build is reproducible: `make` from this commit gives `build/lean_amm.so` with SHA-256
`4a71e0ea56f1fd9c883013f16a6c7171f0a13e8ed3bc5a8d8861f175fae69017`. To check a deployed program,
`solana program dump <PROGRAM> deployed.so && sha256sum deployed.so`.

## The market page

[`web/`](web/) is a static page (no server): it lists every pool of the program from an RPC node, quotes
with the program's own formulas ([`web/src/amm.js`](web/src/amm.js)), and hands each transaction to the
user's wallet (any Wallet Standard wallet: Phantom, Solflare, Backpack, ...). Swap, provide and withdraw
liquidity, open a pool. SOL is wrapped and unwrapped for you. Names from token metadata, which anyone can
set, are shown with the first characters of their mint. Settings: RPC endpoint, slippage, priority fee.

`web/config.js` holds the program's address and the RPC the page reads from. Mainnet's public RPC refuses
browsers, so by default the page goes through [`web/api/rpc.js`](web/api/rpc.js), a serverless function
that passes on only what the page needs to the RPC node in `HELIUS_RPC_URL` (kept on the server). `cd web
&& npm ci && npm run build` rebuilds `app.js` from `src/`. On Vercel, set the project's Root Directory to `web`.

## Credits

Built on [lean-svm](https://github.com/aeyakovenko/lean-svm) by Anatoly Yakovenko, whose AMM example
this program grew from. From the makers of [Lean Client](https://leanclient.app). Apache-2.0: see
[LICENSE](LICENSE) and [NOTICE](NOTICE).
