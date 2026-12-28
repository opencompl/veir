.DEFAULT_GOAL := help

.PHONY: help
help: ## show this help message
	@grep -E '^[a-zA-Z_-]+:.*?## ' $(MAKEFILE_LIST) | \
		awk 'BEGIN {FS = ":.*?## "}; {printf "  \033[36m%-8s\033[0m %s\n", $$1, $$2}'

.PHONY: build
build: ## build the project
	lake build

.PHONY: tests
tests: build ## run all tests
	uv sync
	lake test
	uv run lit Test/ -v
	cd ExArray && lake exe test

.PHONY: instcombine-tests
instcombine-tests: tests ## run all tests, then the filecheck tests again with the InstCombine rules and CTree interpreter (slow)
	lake build VeirInstCombine veir-opt-instcombine
	uv run lit Test/ -v -Dinstcombine=1 -Dctree=1

.PHONY: instcombine
instcombine: build ## also build the optional InstCombine rule table, its proofs, and veir-opt-instcombine
	lake build VeirInstCombine veir-opt-instcombine

.PHONY: ctree-tests
ctree-tests: build ## also interpret the LLVM tests with the CTree interpreter (slow)
	uv sync
	uv run lit Test/ -v -Dctree=1

.PHONY: sqlite
sqlite: build ## test sqlite3 parsing (expected to fail until fully supported)
	test -f /tmp/sqlite3.c || (curl -sfL https://sqlite.org/2026/sqlite-amalgamation-3530300.zip -o /tmp/sqlite.zip && unzip -oqj /tmp/sqlite.zip '*/sqlite3.c' -d /tmp && rm /tmp/sqlite.zip)
	Tools/vcc --emit-mlir /tmp/sqlite3.c -o /dev/null

.PHONY: clean
clean: ## remove intermediate build products
	rm -rf .lake/build ExArray/.lake/build lean-ctrees/.lake/build QPFTypes/.lake/build
	find Test -type d -name Output -prune -exec rm -rf {} +
	find Test -name .lit_test_times.txt -delete
	find . -path ./.venv -prune -o -path ./.lake -prune -o -type d -name __pycache__ -prune -exec rm -rf {} +
