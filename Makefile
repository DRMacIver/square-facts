BUILD_DIR := build
TEX_MAIN := doc/square_packing_book.tex
TEX_SOURCES := $(TEX_MAIN) $(wildcard doc/chapters/*.tex)
TEX_JOB := $(basename $(notdir $(TEX_MAIN)))
PDF := $(BUILD_DIR)/$(TEX_JOB).pdf
LITERATURE_SOURCE_DIR := $(BUILD_DIR)/literature_sources
ATLAS_DIR := $(BUILD_DIR)/atlas
S_ATLAS_DIR := $(BUILD_DIR)/s_atlas
ATLAS_FILE := atlas/bounds.csv
S_ATLAS_FILE := atlas/s_bounds.csv
CERT_DIR := witnesses/certificates
S_CERT_DIR := s_witnesses/certificates
UV_CACHE_DIR := $(BUILD_DIR)/uv-cache
FIGURE_DIR := $(BUILD_DIR)/figures
FIGURE_STAMP := $(FIGURE_DIR)/.stamp
WITNESS_SOURCES := $(wildcard witnesses/candidates/*.json witnesses/certificates/*.json)
S_WITNESS_SOURCES := $(wildcard s_witnesses/kingbird/manifest.csv s_witnesses/kingbird/svg/*.svg)

export PATH := /Library/TeX/texbin:$(PATH)

LAKE ?= $(shell command -v lake 2>/dev/null || printf '%s' "$$HOME/.elan/bin/lake")
LATEXMK ?= latexmk
PDFLATEX ?= pdflatex
UV ?= uv
PYTHON ?= .venv/bin/python
CARGO ?= cargo
D_MAX ?= 500
EXACT_D_MAX ?= 500
WITNESS ?= witnesses/candidates/3.95x4.86-n22.json
CERTIFICATE ?= witnesses/certificates/3.95x4.86-n22.cert.json
TIGHTENED_WITNESS ?= witnesses/candidates/3.95x4.86-n22-tight.json
TIGHTENED_CERTIFICATE ?= witnesses/certificates/3.95x4.86-n22-tight.cert.json
UNAVOIDABLE_CERTIFICATE ?= s_witnesses/unavoidable/2x2-one-point.cert.json
SEARCH_ARGS ?= --a 3.95 --b 4.86 --n 22 --seconds 5 --out $(WITNESS)
CERTIFY_ARGS ?= $(WITNESS) --cert-out $(CERTIFICATE)
TIGHTEN_ARGS ?= $(WITNESS) --seconds 5 --out $(TIGHTENED_WITNESS)
CERTIFY_TIGHTENED_ARGS ?= $(TIGHTENED_WITNESS) --cert-out $(TIGHTENED_CERTIFICATE)
CERTIFY_UNAVOIDABLE_ARGS ?= s_witnesses/unavoidable_inputs/2x2-one-point.json --cert-out $(UNAVOIDABLE_CERTIFICATE)
SEARCH_CAMPAIGN_ARGS ?= --trials 100 --search-seconds 2 --tighten-seconds 1
GREEDY_UNAVOIDABLE_ARGS ?= --mode all --trials 10 --write-candidates
CEGAR_UNAVOIDABLE_ARGS ?= --rect 2,2 --trials 3 --write-candidates
SAT_ARGS ?= --a 1.96 --b 2.00 --n 7 --grid 0.05 --cut-mode box --out $(BUILD_DIR)/sat/1p96x2p00-n7-grid0p05.json
LINE_SAT_ARGS ?= --a 1.37 --b 1.46 --n 5 --pairwise-mode lazy --lazy-pairwise-cut-mode expanded --rectangle-cut-mode promoted-cardinality --cardinality-encoding kmtotalizer --max-rectangle-checks 1000 --max-iterations 500 --solver cadical153 --triple-area-cuts --distance-squeeze-cuts --ordered-chain-cuts --break-vertical-reflection --line-refinement-passes 3 --refinement-lines-per-pass 8 --square-search --square-search-starts 40 --search-on-limit --refinement-line-selection overlap-balanced --verbose --out $(BUILD_DIR)/line-sat/1p37x1p46-n5-frontier-deep.json
LINE_SAT_BENCHMARK_ARGS ?= --max-iterations 10 --variant exact-lazy --variant promoted-lazy --out-dir $(BUILD_DIR)/line-sat/benchmark
LINE_SAT_HARD_BENCHMARK_ARGS ?= --case 3.49,4.57,25 --case 4.99,4.94,35 --max-iterations 50 --variant promoted-kmtotalizer-lazy --variant promoted-kmtotalizer-rect250-lazy --solver cadical153 --out-dir $(BUILD_DIR)/line-sat/hard-benchmark
LINE_SAT_SOLVER_BENCHMARK_ARGS ?= --case 3.49,4.57,25 --case 4.99,4.94,35 --max-iterations 50 --variant promoted-kmtotalizer-lazy --solver glucose3 --solver cadical153 --out-dir $(BUILD_DIR)/line-sat/solver-benchmark
LINE_SAT_REFINEMENT_BENCHMARK_ARGS ?= --case 3.49,4.57,25 --case 4.99,4.94,35 --max-iterations 50 --variant promoted-kmtotalizer-rect250-lazy --solver cadical153 --line-refinement-passes 2 --refinement-lines-per-pass 8 --out-dir $(BUILD_DIR)/line-sat/refinement-benchmark
LINE_SAT_BALANCED_REFINEMENT_BENCHMARK_ARGS ?= --case 3.49,4.57,25 --case 4.99,4.94,35 --max-iterations 50 --variant promoted-kmtotalizer-rect250-lazy --solver cadical153 --line-refinement-passes 2 --refinement-lines-per-pass 4 --refinement-line-selection balanced --out-dir $(BUILD_DIR)/line-sat/balanced-refinement-benchmark
LINE_SAT_PAIRWISE_BENCHMARK_ARGS ?= --case 3.49,4.57,25 --case 4.99,4.94,35 --max-iterations 100 --variant promoted-kmtotalizer-lazy --variant promoted-kmtotalizer-expanded-pairwise-lazy --solver cadical153 --out-dir $(BUILD_DIR)/line-sat/pairwise-benchmark
LINE_SAT_RECTANGLE_SELECTION_BENCHMARK_ARGS ?= --case 3.49,4.57,25 --case 4.99,4.94,35 --max-iterations 100 --variant promoted-kmtotalizer-lazy --variant promoted-kmtotalizer-first-rect-lazy --solver cadical153 --out-dir $(BUILD_DIR)/line-sat/rectangle-selection-benchmark
LINE_SAT_RECTANGLE_BUDGET_BENCHMARK_ARGS ?= --case 3.49,4.57,25 --case 4.99,4.94,35 --max-iterations 500 --variant promoted-kmtotalizer-first-rect-lazy --variant promoted-kmtotalizer-rect250-lazy --variant promoted-kmtotalizer-rect1000-lazy --solver cadical153 --out-dir $(BUILD_DIR)/line-sat/rectangle-budget-benchmark
LINE_SAT_KNOWN_UPPER_BENCHMARK_ARGS ?= --case 0.67,3.72,7 --case 1.96,2.00,9 --case 2.63,2.69,14 --max-iterations 1000 --variant promoted-kmtotalizer-rect250-lazy --variant promoted-kmtotalizer-rect250-chain-lazy --variant promoted-kmtotalizer-rect250-triple-lazy --variant promoted-kmtotalizer-rect250-squeeze-lazy --variant promoted-kmtotalizer-rect250-triple-chain-lazy --variant promoted-kmtotalizer-rect250-triple-squeeze-chain-lazy --variant promoted-kmtotalizer-rect250-history-lazy --variant promoted-kmtotalizer-adaptive-rect-lazy --variant promoted-kmtotalizer-adaptive-rect-history-lazy --solver cadical153 --ignore-full-atlas-upper --line-refinement-passes 1 --refinement-lines-per-pass 6 --refinement-line-selection balanced --out-dir $(BUILD_DIR)/line-sat/known-upper-benchmark
LINE_SAT_ATLAS_GAP_BENCHMARK_ARGS ?= --atlas-gap-cases 6 --atlas-gap-min-gap 5 --max-iterations 100 --variant promoted-kmtotalizer-rect250-lazy --variant promoted-kmtotalizer-rect250-history-lazy --solver cadical153 --line-refinement-passes 1 --refinement-lines-per-pass 6 --refinement-line-selection balanced --out-dir $(BUILD_DIR)/line-sat/atlas-gap-benchmark
LINE_SAT_A_LT1_GAP_BENCHMARK_ARGS ?= --atlas-gap-cases 6 --atlas-gap-max-a 0.99 --atlas-gap-max-upper 6 --atlas-gap-repeat-uppers --max-iterations 300 --variant promoted-kmtotalizer-rect250-lazy --variant promoted-kmtotalizer-rect250-center-interval-lazy --variant promoted-kmtotalizer-rect250-chain-lazy --variant promoted-kmtotalizer-rect250-history-lazy --variant promoted-kmtotalizer-adaptive-rect-history-lazy --solver cadical153 --line-refinement-passes 1 --refinement-lines-per-pass 6 --refinement-line-selection balanced --out-dir $(BUILD_DIR)/line-sat/a-lt1-gap-benchmark
MINIZINC_ARGS ?= --a 1.96 --b 2.00 --n 7 --grid 0.20 --cut-mode box --max-iterations 3 --minizinc-time-limit-ms 10000 --out $(BUILD_DIR)/minizinc/1p96x2p00-n7-grid0p20.json
SCIP_CENTER_ARGS ?= --a 1.96 --b 2.00 --grid 0.20 --cut-mode box --max-iterations 20 --scip-time-limit 10 --out $(BUILD_DIR)/scip/1p96x2p00-grid0p20.json
CBC_CENTER_ARGS ?= --solver cbc --a 4.99 --b 4.94 --grid 0.25 --cut-mode box --max-iterations 20 --solver-time-limit 10 --no-axis-cardinality-cuts --no-rectangle-cardinality-cuts --atlas-cut-max-subset-size 3 --ordered-chain-max-violations 16 --ordered-chain-batch-max-cuts 50000 --no-center-search --progress --out $(BUILD_DIR)/cbc/4p99x4p94-grid0p25.json
SAT_ROTATED_PROBE_ARGS ?= --trials 8 --grid 0.05 --max-iterations 100 --timeout-seconds 30
CELL_CHECK_ARGS ?= $(BUILD_DIR)/sat/1p96x2p00-n7-grid0p05.json
CORNER_THREE_ARGS ?= --a 0.22 --b 1.98 --max-nodes 250000 --max-depth 65
export PDFLATEX

.PHONY: all pdf doc literature-sources python-env configure-atlas-merge-driver figures atlas s-area-floor-targets atlas-sources atlas-lowers atlas-direct atlas-enrich atlas-rotated-witnesses atlas-n-boundary atlas-n-boundary-stack atlas-n-separated atlas-n-layered-rows atlas-n-axis-zigzag atlas-n-quadratic-axis-zigzag sat-impossible line-sat-impossible line-sat-benchmark line-sat-hard-benchmark line-sat-solver-benchmark line-sat-refinement-benchmark line-sat-balanced-refinement-benchmark line-sat-pairwise-benchmark line-sat-rectangle-selection-benchmark line-sat-rectangle-budget-benchmark line-sat-known-upper-benchmark line-sat-atlas-gap-benchmark line-sat-a-lt1-gap-benchmark minizinc-impossible scip-center-opt cbc-center-opt sat-rotated-box-probe check-cell-packing corner-three-search rust packing-search tighten-packing certify-packing certify-tightened-packing certify-contained-packing certify-unavoidable greedy-unavoidable cegar-unavoidable random-search-campaign witness lean check clean

all: lean pdf rust

pdf: $(PDF)

doc: pdf

literature-sources:
	scripts/fetch_literature_sources.sh $(LITERATURE_SOURCE_DIR)

python-env:
	UV_CACHE_DIR=$(UV_CACHE_DIR) $(UV) sync

configure-atlas-merge-driver:
	git config merge.atlas-csv.name "Square Facts atlas CSV merge"
	git config merge.atlas-csv.driver 'python3 scripts/merge_atlas_csv.py %O %A %B'

figures: $(FIGURE_STAMP)

$(FIGURE_STAMP): scripts/generate_book_figures.py atlas/bounds.csv $(S_ATLAS_FILE) $(WITNESS_SOURCES) $(S_WITNESS_SOURCES)
	@if [ ! -x "$(PYTHON)" ]; then \
		echo "Python environment missing. Run 'make python-env' to create it with uv."; \
		exit 1; \
	fi
	$(PYTHON) scripts/generate_book_figures.py \
		--atlas-path $(ATLAS_FILE) \
		--s-atlas-path $(S_ATLAS_FILE) \
		--witness-dir witnesses \
		--out-dir $(FIGURE_DIR)
	@touch $(FIGURE_STAMP)

# Hard boundary: this target must only run consistency propagation over the
# persisted atlas CSVs. Put imports, searches, certificates, and direct formula
# recomputation behind atlas-sources, atlas-lowers, atlas-direct, atlas-enrich,
# or another explicitly named one-off target.
atlas:
	@if [ ! -x "$(PYTHON)" ]; then \
		echo "Python environment missing. Run 'make python-env' to create it with uv."; \
		exit 1; \
	fi
	$(PYTHON) scripts/bounds_atlas.py \
		--atlas-path $(ATLAS_FILE) --s-atlas-path $(S_ATLAS_FILE) \
		--report-dir $(ATLAS_DIR) --s-report-dir $(S_ATLAS_DIR)

s-area-floor-targets:
	@if [ ! -x "$(PYTHON)" ]; then \
		echo "Python environment missing. Run 'make python-env' to create it with uv."; \
		exit 1; \
	fi
	$(PYTHON) scripts/s_area_floor_targets.py \
		--s-atlas-path $(S_ATLAS_FILE) \
		--out-dir $(BUILD_DIR)/s_area_floor

atlas-sources:
	@if [ ! -x "$(PYTHON)" ]; then \
		echo "Python environment missing. Run 'make python-env' to create it with uv."; \
		exit 1; \
	fi
	$(PYTHON) scripts/update_atlas_bounds.py \
		--atlas-path $(ATLAS_FILE) --s-atlas-path $(S_ATLAS_FILE) \
		--cert-dir $(CERT_DIR) --s-cert-dir $(S_CERT_DIR) \
		--source-bounds
	$(MAKE) atlas

atlas-rotated-witnesses:
	@if [ ! -x "$(PYTHON)" ]; then \
		echo "Python environment missing. Run 'make python-env' to create it with uv."; \
		exit 1; \
	fi
	$(PYTHON) scripts/update_atlas_bounds.py \
		--atlas-path $(ATLAS_FILE) --s-atlas-path $(S_ATLAS_FILE) \
		--cert-dir $(CERT_DIR) \
		--rotated-witness-lowers
	$(MAKE) atlas

atlas-n-boundary:
	@if [ ! -x "$(PYTHON)" ]; then \
		echo "Python environment missing. Run 'make python-env' to create it with uv."; \
		exit 1; \
	fi
	$(PYTHON) scripts/update_atlas_bounds.py \
		--atlas-path $(ATLAS_FILE) --s-atlas-path $(S_ATLAS_FILE) \
		--n-boundary-lowers
	$(MAKE) atlas

atlas-n-boundary-stack:
	@if [ ! -x "$(PYTHON)" ]; then \
		echo "Python environment missing. Run 'make python-env' to create it with uv."; \
		exit 1; \
	fi
	$(PYTHON) scripts/update_atlas_bounds.py \
		--atlas-path $(ATLAS_FILE) --s-atlas-path $(S_ATLAS_FILE) \
		--n-boundary-stack-lowers
	$(MAKE) atlas

atlas-n-separated:
	@if [ ! -x "$(PYTHON)" ]; then \
		echo "Python environment missing. Run 'make python-env' to create it with uv."; \
		exit 1; \
	fi
	$(PYTHON) scripts/update_atlas_bounds.py \
		--atlas-path $(ATLAS_FILE) --s-atlas-path $(S_ATLAS_FILE) \
		--n-separated-sum-lowers
	$(MAKE) atlas

atlas-n-layered-rows:
	@if [ ! -x "$(PYTHON)" ]; then \
		echo "Python environment missing. Run 'make python-env' to create it with uv."; \
		exit 1; \
	fi
	$(PYTHON) scripts/update_atlas_bounds.py \
		--atlas-path $(ATLAS_FILE) --s-atlas-path $(S_ATLAS_FILE) \
		--n-layered-row-lowers
	$(MAKE) atlas

atlas-n-axis-zigzag:
	@if [ ! -x "$(PYTHON)" ]; then \
		echo "Python environment missing. Run 'make python-env' to create it with uv."; \
		exit 1; \
	fi
	$(PYTHON) scripts/update_atlas_bounds.py \
		--atlas-path $(ATLAS_FILE) --s-atlas-path $(S_ATLAS_FILE) \
		--n-axis-zigzag-lowers
	$(MAKE) atlas

atlas-n-quadratic-axis-zigzag:
	@if [ ! -x "$(PYTHON)" ]; then \
		echo "Python environment missing. Run 'make python-env' to create it with uv."; \
		exit 1; \
	fi
	$(PYTHON) scripts/update_atlas_bounds.py \
		--atlas-path $(ATLAS_FILE) --s-atlas-path $(S_ATLAS_FILE) \
		--n-quadratic-axis-zigzag-lowers
	$(MAKE) atlas

atlas-lowers:
	@if [ ! -x "$(PYTHON)" ]; then \
		echo "Python environment missing. Run 'make python-env' to create it with uv."; \
		exit 1; \
	fi
	$(PYTHON) scripts/update_atlas_bounds.py \
		--atlas-path $(ATLAS_FILE) --s-atlas-path $(S_ATLAS_FILE) \
		--direct-lowers
	$(MAKE) atlas

atlas-direct:
	@if [ ! -x "$(PYTHON)" ]; then \
		echo "Python environment missing. Run 'make python-env' to create it with uv."; \
		exit 1; \
	fi
	$(PYTHON) scripts/update_atlas_bounds.py \
		--atlas-path $(ATLAS_FILE) --s-atlas-path $(S_ATLAS_FILE) \
		--direct-bounds
	$(MAKE) atlas

atlas-enrich:
	@if [ ! -x "$(PYTHON)" ]; then \
		echo "Python environment missing. Run 'make python-env' to create it with uv."; \
		exit 1; \
	fi
	$(PYTHON) scripts/update_atlas_bounds.py \
		--atlas-path $(ATLAS_FILE) --s-atlas-path $(S_ATLAS_FILE) \
		--d-max $(D_MAX) --exact-d-max $(EXACT_D_MAX) \
		--bound-families
	$(MAKE) atlas

sat-impossible:
	@if [ ! -x "$(PYTHON)" ]; then \
		echo "Python environment missing. Run 'make python-env' to create it with uv."; \
		exit 1; \
	fi
	$(PYTHON) scripts/sat_impossible.py $(SAT_ARGS)

line-sat-impossible:
	@if [ ! -x "$(PYTHON)" ]; then \
		echo "Python environment missing. Run 'make python-env' to create it with uv."; \
		exit 1; \
	fi
	$(PYTHON) scripts/line_sat_impossible.py $(LINE_SAT_ARGS)

line-sat-benchmark:
	@if [ ! -x "$(PYTHON)" ]; then \
		echo "Python environment missing. Run 'make python-env' to create it with uv."; \
		exit 1; \
	fi
	$(PYTHON) scripts/line_sat_benchmark.py $(LINE_SAT_BENCHMARK_ARGS)

line-sat-hard-benchmark:
	@if [ ! -x "$(PYTHON)" ]; then \
		echo "Python environment missing. Run 'make python-env' to create it with uv."; \
		exit 1; \
	fi
	$(PYTHON) scripts/line_sat_benchmark.py $(LINE_SAT_HARD_BENCHMARK_ARGS)

line-sat-solver-benchmark:
	@if [ ! -x "$(PYTHON)" ]; then \
		echo "Python environment missing. Run 'make python-env' to create it with uv."; \
		exit 1; \
	fi
	$(PYTHON) scripts/line_sat_benchmark.py $(LINE_SAT_SOLVER_BENCHMARK_ARGS)

line-sat-refinement-benchmark:
	@if [ ! -x "$(PYTHON)" ]; then \
		echo "Python environment missing. Run 'make python-env' to create it with uv."; \
		exit 1; \
	fi
	$(PYTHON) scripts/line_sat_benchmark.py $(LINE_SAT_REFINEMENT_BENCHMARK_ARGS)

line-sat-balanced-refinement-benchmark:
	@if [ ! -x "$(PYTHON)" ]; then \
		echo "Python environment missing. Run 'make python-env' to create it with uv."; \
		exit 1; \
	fi
	$(PYTHON) scripts/line_sat_benchmark.py $(LINE_SAT_BALANCED_REFINEMENT_BENCHMARK_ARGS)

line-sat-pairwise-benchmark:
	@if [ ! -x "$(PYTHON)" ]; then \
		echo "Python environment missing. Run 'make python-env' to create it with uv."; \
		exit 1; \
	fi
	$(PYTHON) scripts/line_sat_benchmark.py $(LINE_SAT_PAIRWISE_BENCHMARK_ARGS)

line-sat-rectangle-selection-benchmark:
	@if [ ! -x "$(PYTHON)" ]; then \
		echo "Python environment missing. Run 'make python-env' to create it with uv."; \
		exit 1; \
	fi
	$(PYTHON) scripts/line_sat_benchmark.py $(LINE_SAT_RECTANGLE_SELECTION_BENCHMARK_ARGS)

line-sat-rectangle-budget-benchmark:
	@if [ ! -x "$(PYTHON)" ]; then \
		echo "Python environment missing. Run 'make python-env' to create it with uv."; \
		exit 1; \
	fi
	$(PYTHON) scripts/line_sat_benchmark.py $(LINE_SAT_RECTANGLE_BUDGET_BENCHMARK_ARGS)

line-sat-known-upper-benchmark:
	@if [ ! -x "$(PYTHON)" ]; then \
		echo "Python environment missing. Run 'make python-env' to create it with uv."; \
		exit 1; \
	fi
	$(PYTHON) scripts/line_sat_benchmark.py $(LINE_SAT_KNOWN_UPPER_BENCHMARK_ARGS)

line-sat-atlas-gap-benchmark:
	@if [ ! -x "$(PYTHON)" ]; then \
		echo "Python environment missing. Run 'make python-env' to create it with uv."; \
		exit 1; \
	fi
	$(PYTHON) scripts/line_sat_benchmark.py $(LINE_SAT_ATLAS_GAP_BENCHMARK_ARGS)

line-sat-a-lt1-gap-benchmark:
	@if [ ! -x "$(PYTHON)" ]; then \
		echo "Python environment missing. Run 'make python-env' to create it with uv."; \
		exit 1; \
	fi
	$(PYTHON) scripts/line_sat_benchmark.py $(LINE_SAT_A_LT1_GAP_BENCHMARK_ARGS)

minizinc-impossible:
	@if [ ! -x "$(PYTHON)" ]; then \
		echo "Python environment missing. Run 'make python-env' to create it with uv."; \
		exit 1; \
	fi
	$(PYTHON) scripts/minizinc_impossible.py $(MINIZINC_ARGS)

scip-center-opt:
	@if [ ! -x "$(PYTHON)" ]; then \
		echo "Python environment missing. Run 'make python-env' to create it with uv."; \
		exit 1; \
	fi
	$(PYTHON) scripts/scip_center_opt.py $(SCIP_CENTER_ARGS)

cbc-center-opt:
	@if [ ! -x "$(PYTHON)" ]; then \
		echo "Python environment missing. Run 'make python-env' to create it with uv."; \
		exit 1; \
	fi
	$(PYTHON) scripts/scip_center_opt.py $(CBC_CENTER_ARGS)

sat-rotated-box-probe:
	@if [ ! -x "$(PYTHON)" ]; then \
		echo "Python environment missing. Run 'make python-env' to create it with uv."; \
		exit 1; \
	fi
	$(PYTHON) scripts/probe_rotated_box_cuts.py $(SAT_ROTATED_PROBE_ARGS)

check-cell-packing:
	$(CARGO) run --release --package square-packing-tools --bin check-cell-packing -- $(CELL_CHECK_ARGS)

corner-three-search:
	$(CARGO) run --release --package square-packing-tools --bin corner-three-search -- $(CORNER_THREE_ARGS)

packing-search:
	$(CARGO) run --release --package square-packing-tools --bin packing-search -- $(SEARCH_ARGS)

tighten-packing:
	$(CARGO) run --release --package square-packing-tools --bin tighten-packing -- $(TIGHTEN_ARGS)

certify-packing:
	$(CARGO) run --release --package square-packing-tools --bin certify-packing -- $(CERTIFY_ARGS)

certify-tightened-packing:
	$(CARGO) run --release --package square-packing-tools --bin certify-packing -- $(CERTIFY_TIGHTENED_ARGS)

certify-contained-packing:
	$(CARGO) run --release --package square-packing-tools --bin certify-packing -- --contained $(CERTIFY_ARGS)

certify-unavoidable:
	$(CARGO) run --release --package square-packing-tools --bin certify-unavoidable -- $(CERTIFY_UNAVOIDABLE_ARGS)

greedy-unavoidable:
	@if [ ! -x "$(PYTHON)" ]; then \
		echo "Python environment missing. Run 'make python-env' to create it with uv."; \
		exit 1; \
	fi
	$(PYTHON) scripts/greedy_unavoidable.py $(GREEDY_UNAVOIDABLE_ARGS)

cegar-unavoidable:
	@if [ ! -x "$(PYTHON)" ]; then \
		echo "Python environment missing. Run 'make python-env' to create it with uv."; \
		exit 1; \
	fi
	$(PYTHON) scripts/cegar_unavoidable.py $(CEGAR_UNAVOIDABLE_ARGS)

random-search-campaign: rust
	@if [ ! -x "$(PYTHON)" ]; then \
		echo "Python environment missing. Run 'make python-env' to create it with uv."; \
		exit 1; \
	fi
	$(PYTHON) scripts/random_search_campaign.py $(SEARCH_CAMPAIGN_ARGS)

witness: packing-search tighten-packing certify-tightened-packing atlas

rust:
	$(CARGO) build --release --package square-packing-tools

$(PDF): $(TEX_SOURCES) scripts/build-pdf.sh $(FIGURE_STAMP)
	@mkdir -p $(BUILD_DIR)
	@if command -v $(LATEXMK) >/dev/null 2>&1; then \
		$(LATEXMK) -pdf -interaction=nonstopmode -halt-on-error -file-line-error \
			-outdir=$(BUILD_DIR) $(TEX_MAIN); \
	else \
		scripts/build-pdf.sh $(TEX_MAIN) $(BUILD_DIR); \
	fi

lean:
	@if [ -x "$(LAKE)" ] || command -v "$(LAKE)" >/dev/null 2>&1; then \
		"$(LAKE)" build; \
	else \
		echo "lake not found. Install elan, or run with LAKE=/path/to/lake."; \
		exit 127; \
	fi

check: lean pdf rust
	@if rg -n "sorry|admit|axiom" SquareFacts; then \
		echo "Lean placeholder scan found matches."; \
		exit 1; \
	else \
		echo "No Lean placeholders found."; \
	fi

clean:
	rm -rf $(BUILD_DIR)
