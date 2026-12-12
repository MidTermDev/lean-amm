# Lean AMM v2: mainnet deploy plan

Prepared 2026-12-12. **Not executed: nothing has been sent to mainnet.** The owner approves and runs the deploy.

## What is deployed

| | |
|---|---|
| Build | `build/lean_amm_v2.so`, `make v2-mainnet` from branch `v2` |
| Size | 44,272 bytes |
| sha256 | `99827bdde9ba8c9e602228aee02e0ca9a90ca3cbbd47714fe0425153e179c5d3` |
| Protocol fee destination (pinned in the build) | `FPgQsNzM9kyPYP9bVM5513mDJNbqKGLkAtirSGC9h37F` (the owner's deployer wallet) |
| Upgrade authority | the same wallet; the program stays upgradeable for now |
| Program id (suggested) | `E7t84KhzNoYonT5UmzYKPVvW3WJKazj2Q34A1fhiCDJs` (keypair `~/.config/lean-amm-v2/mainnet/program.json`, made for this; any other fresh keypair works: the build does not depend on its own id) |

The build is the devnet build (`f74e28a1…`, tested on devnet: `DESIGN-v2.md` §10) with only the 32 bytes of the
fee destination changed (`cmp -l` of the two: 32 bytes), and it rebuilds byte for byte from the source.

## Cost (rent as on devnet and mainnet today: 2,575 lamports per byte, 128 bytes of overhead)

| Account | Bytes | SOL |
|---|---|---|
| Program data, exact size (45 + 44,272) | 44,317 | 0.11445 |
| — or with room to grow to twice the size (`--max-len 88544`) | 88,589 | 0.22845 |
| Program account | 36 | 0.00042 |
| Buffer during the deploy (returned when the deploy completes) | 44,309 | 0.11443 |
| Transaction fees (~46 write transactions and the deploy; more with a priority fee) | | ~0.0003–0.005 |

So: **about 0.115 SOL kept** (exact size) or **0.229 SOL** (with room), and the deployer must hold about
**0.24 SOL** (exact) or **0.35 SOL** (with room) during the deploy, as the buffer is funded before the program data is
and refunded after. Later upgrades to a larger build need `solana program extend <id> 10240` first when there is no
room (the runtime refuses extensions under 10,240 bytes, as seen with v1).

## Steps (run by the owner)

Use the Agave 4.3 CLI (`~/.local/share/solana/install/releases/4.3.0/solana-release/bin/solana`; the default
`solana` on the box is 2.3 and refuses sBPF v3). Pass the URL and the keys explicitly (the CLI config points at a
devnet URL and an unrelated default keypair).

1. Rebuild and compare: `make v2-mainnet` in the worktree; `sha256sum build/lean_amm_v2.so` must print `99827bdd…`.
2. Fund `FPgQsNzM…` with at least 0.25 SOL (0.35 with `--max-len`).
3. Deploy:

       solana program deploy build/lean_amm_v2.so \
         --program-id ~/.config/lean-amm-v2/mainnet/program.json \
         --keypair <owner-deployer.json> --fee-payer <owner-deployer.json> \
         --upgrade-authority <owner-deployer.json> \
         -u mainnet-beta [--max-len 88544] [--with-compute-unit-price <micro-lamports>]

   (the public RPC sometimes fails the CLI's simulation: retry, or use the owner's Helius URL without printing it).
4. Check: `solana program show <id> -u mainnet-beta` shows authority `FPgQsNzM…` and the data length;
   `solana program dump <id> dump.so -u mainnet-beta` then compare `dump.so` with the build (equal bytes, then zeros).
5. Smoke test with small amounts: open a pool of two test tokens from a fresh wallet, one swap each way, claim the
   protocol fee (after creating `FPgQsNzM…`'s associated token account for the mint).
6. Pin the id: `web/` and `server/` (see `DESIGN-v2.md` §13), and the verified-build image, once the site work is done.

## Before or after the deploy (owner's call)

* No independent review of v2 has been done; v2 has no bytecode proof yet (v1 has one).
* Making the program final (`solana program set-upgrade-authority <id> --final`) is irreversible; not planned now.
