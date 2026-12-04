import Kit

/-!
# A token vault, proven

An SPL token account owned by a program derived address holds tokens for one owner. Anyone may deposit; only
the owner can withdraw, and the program signs for the vault only with its own seeds.

Accounts: 0 the state (owned by this program, 40 bytes of data: the owner's key, then the bump of the vault
          authority); 1 the user (signer); 2 the user's token account; 3 the mint; 4 the vault's token account;
          5 the token program; 6 the vault authority, the address `["vaul", state key, bump]` derive with
          this program's id (the vault token account's owner).

Instruction data: `0` + bump: Init: store account 1's key as owner and the bump. The state and the user sign,
and the state's data must still be all zero.
`1` + u64 amount + u8 decimals: Deposit from the user's token account into the vault (the user signs).
`2` + u64 amount + u8 decimals: Withdraw from the vault to the user's token account; the user must be the
stored owner and sign; the program signs for the vault authority with its seeds.
-/

namespace RefProgs.TokenVault

open LeanSVM Kit

/-- The first seed, "vaul". -/
abbrev TAG : UInt32 := 0x6c756176

@[inline] def checkState (state : AccountView) (progId : Ptr) : SolanaM Unit := do
  requireOwner state progId Err.illegalOwner
  let len ← AccountView.dataLen state
  SolanaM.require (len == 40) Err.invalidAccountData

@[inline] def init (state user : AccountView) (progId : Ptr) (bump : UInt8) : SolanaM Unit := do
  requireSigner state
  requireSigner user
  requireWritable state
  checkState state progId
  let w0 ← AccountView.readDataU64 state 0
  let w1 ← AccountView.readDataU64 state 8
  let w2 ← AccountView.readDataU64 state 16
  let w3 ← AccountView.readDataU64 state 24
  let w4 ← AccountView.readDataU64 state 32
  SolanaM.require ((w0 ||| w1 ||| w2 ||| w3 ||| w4) == 0) Err.accountAlreadyInitialized
  copyKey (AccountView.dataPtr state) (AccountView.keyPtr user)
  AccountView.writeDataU8 state 32 bump

@[inline] def deposit (state user userTok mint vaultTok tokProg : AccountView) (progId : Ptr) (amount : UInt64)
    (decimals : UInt8) : SolanaM Unit := do
  requireSigner user
  checkState state progId
  transferTokens tokProg userTok mint vaultTok user amount decimals

@[inline] def withdraw (state user userTok mint vaultTok tokProg vaultAuth : AccountView) (progId : Ptr)
    (amount : UInt64) (decimals : UInt8) : SolanaM Unit := do
  requireSigner user
  checkState state progId
  requireKey user (AccountView.dataPtr state) Err.illegalOwner
  let bump ← AccountView.readDataU8 state 32
  transferTokensSigned tokProg vaultTok mint userTok vaultAuth amount decimals TAG (AccountView.keyPtr state) bump

@[inline] def process (state user userTok mint vaultTok tokProg vaultAuth : AccountView) (ix : LeanSVM.ByteSlice)
    (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (ix.len >= 2) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then
    let bump ← loadU8 ix.ptr 1
    init state user progId bump
  else
    SolanaM.require (ix.len >= 10) Err.invalidInstructionData
    let amount ← loadU64 ix.ptr 1
    let decimals ← loadU8 ix.ptr 9
    if op == 1 then
      deposit state user userTok mint vaultTok tokProg progId amount decimals
    else if op == 2 then
      withdraw state user userTok mint vaultTok tokProg vaultAuth progId amount decimals
    else
      SolanaM.fail Err.invalidInstructionData

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (state, user, userTok, mint, vaultTok, tokProg, vaultAuth, ix, progId) ← Input.parseStrict7 input
  process state user userTok mint vaultTok tokProg vaultAuth ix progId

end RefProgs.TokenVault
