# make          the program: build/lean_amm.so (needs Lean 4.36: lean-toolchain)
# make test     run it in LiteSVM (Agave's runtime) against every check in tests/
# make proofs   what each theorem of LeanAmm.Math rests on
# make refine IMAGE=<leanClient>/build/image   the compiled program against its Lean source, on every input
#               the tests give it and on mutations of them: same exit, same bytes left (scripts/refine.sh). The
#               source runs under Agave's runtime rules (RefineRuntime.lean); REFINE=refine for lean-svm's alone
# make web      the market page's bundle, web/app.js
# make onchain PROGRAM=<address> [URL=…]   is that program this build, the one the proofs are about?
# make verify-image   the image solana-verify builds it in (verify/Dockerfile)
LAKE ?= lake

build/lean_amm.so: LeanAmm.lean LeanAmm/*.lean lakefile.toml lean-toolchain
	$(LAKE) build
	mkdir -p build
	$(LAKE) exe lean-svm build LeanAmm.Program LeanAmm.entrypoint -o build/lean_amm.so
	sha256sum build/lean_amm.so

test: build/lean_amm.so
	cargo run --release --manifest-path tests/Cargo.toml

proofs:
	$(LAKE) env lean scripts/Axioms.lean

REFINE ?= refine2
refine: build/lean_amm.so
	$(LAKE) build refine refine2
	rm -rf build/refine && mkdir -p build/refine/cases
	CAPTURE_DIR=$(CURDIR)/build/refine/cases cargo run --release --manifest-path tests/Cargo.toml > /dev/null
	node scripts/refine-mutate.mjs build/refine/cases build/refine/mutated 2 1
	REFINE=$(REFINE) scripts/refine.sh build/refine/cases $(IMAGE)
	REFINE=$(REFINE) scripts/refine.sh build/refine/mutated $(IMAGE)

onchain: build/lean_amm.so
	$(LAKE) build
	scripts/onchain.sh $(PROGRAM) $(or $(URL),mainnet-beta)

verify-image:
	docker build -t lean-amm-verify verify

web:
	cd web && npm ci && npm run build

.PHONY: test proofs refine onchain verify-image web
