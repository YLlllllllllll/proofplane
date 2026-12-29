# ProofPlane v5.1 — Reproducible Build, Verification & Artifact Evaluation Makefile
SHELL := /bin/bash
export PATH := $(HOME)/.elan/bin:$(PATH)
ROOT := $(CURDIR)

.PHONY: all lean native c99-test c99-bench test drt mutation eval figures privacy clean

all: lean native c99-test test

lean:
	cd lean && lake build
	cd lean && lake env lean ProofPlane/AxiomAudit.lean

native: lean
	bash csrc/build_native.sh

c99-test: native
	gcc -O3 -Wall -Wextra -std=c99 -I csrc csrc/test_c_api.c -L build -lproofplane -Wl,-rpath,$(ROOT)/build -o build/test_c_api
	./build/test_c_api

c99-bench: native
	gcc -O3 -Wall -Wextra -std=c99 -I csrc csrc/bench_c99.c -L build -lproofplane -Wl,-rpath,$(ROOT)/build -o build/bench_c99
	./build/bench_c99 build/bench_c99_results.json

test: native c99-test
	PYTHONPATH=python pytest -v tests/test_automata.py tests/test_drt_fuzz.py tests/test_spec_mutation.py

drt: native
	PYTHONPATH=python python3 tests/test_drt_fuzz.py

mutation: lean
	python3 tests/test_spec_mutation.py

eval: native c99-bench
	PYTHONPATH=python python3 tests/bench_50ns.py
	PYTHONPATH=python python3 tests/eval_e2e_cluster.py
	PYTHONPATH=python python3 tests/eval_ablation.py

figures: eval
	python3 paper/generate_figures.py

privacy:
	@! grep -rnE "^\s*sorry\b" lean/ProofPlane/
	@! grep -rnE "/home/[a-zA-Z0-9_]+" --exclude-dir=.lake --exclude-dir=__pycache__ --exclude-dir=.git --exclude-dir=build --exclude-dir=target --exclude=Makefile .
	@echo "VENDOR_NEUTRAL_AUDIT_CLEAN"

clean:
	rm -rf build/test_c_api build/bench_c99 build/libproofplane.so python/proofplane/_native*.so
