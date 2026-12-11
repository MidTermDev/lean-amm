/-! The protocol fee destinations the builds pin, as the four little-endian words a key is compared by (written
by `node scripts/keys-v2.mjs`; do not edit). -/

namespace LeanAmmV2.Keys

/-- the protocol fee destination, mainnet (PLACEHOLDER): `8J8hBo1vJtUzAcv5DFhjwkhL53ZZPonsdAimgmsfy7e7` -/
abbrev feeMain0 : UInt64 := 0x6d6d612d6e61656c
abbrev feeMain1 : UInt64 := 0x206565662032762d
abbrev feeMain2 : UInt64 := 0x4c4f484543414c50
abbrev feeMain3 : UInt64 := 0x2020202020524544
/-- the protocol fee destination, devnet (the devnet deployer wallet): `GS9oLBwqu8FQg6Jcq3EVHYUfXRspguijXy2m8bpYPHq8` -/
abbrev feeDev0 : UInt64 := 0x8b731813e1c550e5
abbrev feeDev1 : UInt64 := 0xfdba883773c9c07b
abbrev feeDev2 : UInt64 := 0xec71ae4a0f882215
abbrev feeDev3 : UInt64 := 0xe75d9b14ede2ffcf
/-- the protocol fee destination of the LiteSVM test build: `Fee1111111111111111111111111111111111111111` -/
abbrev feeTest0 : UInt64 := 0xe409eec34cb0c003
abbrev feeTest1 : UInt64 := 0x33a2f5ce43e2c384
abbrev feeTest2 : UInt64 := 0xadcef755e7c83443
abbrev feeTest3 : UInt64 := 0x00000000005fef58

end LeanAmmV2.Keys
