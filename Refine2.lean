import LeanAmm.Program
import RefineRuntime

/-!
# The Lean source, run on what the compiled program was given, under the runtime's rules
As `Refine.lean`, with calls between programs and the end of the run checked as Agave's runtime checks them
(`RefineRuntime`). Prints `code C`, `code statusN` for a refusal by the runtime, or `code tokenRefused`.
-/

open LeanSVM

def base : UInt64 := 0x400000000

def main (args : List String) : IO UInt32 := do
  let before ← IO.FS.readBinFile (args.getD 0 "")
  let size := before.size.toUInt64
  let (accounts, programId) := RefineRuntime.parse before
  let s : SvmState := { mem := fun a => if a >= base && a - base < size then before.get! (a - base).toNat else 0,
                        cpiHandler := RefineRuntime.handler accounts programId }
  let (code, after) := SolanaM.runEntry (LeanAmm.entrypoint base) s
  let mut out := ByteArray.emptyWithCapacity before.size
  for i in [0:before.size] do
    out := out.push (after.mem (base + i.toUInt64))
  IO.FS.writeBinFile (args.getD 1 "") out
  let shown := if code >>> 48 == 0xFFFF then s!"status{code &&& 0xFFFF}"
    else if code == RefineRuntime.tokenRefused then "tokenRefused"
    else if code == 0 then (match RefineRuntime.afterRun accounts programId before out with
      | some st => s!"status{st}" | none => "0")
    else toString code
  IO.println s!"code {shown}"
  return 0
