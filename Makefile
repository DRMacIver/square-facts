BUILD_DIR := build
TEX_MAIN := doc/square_packing_book.tex
CONTINUITY_BOOK_SOURCES := \
	continuity-work/tex/01-threshold-basics.tex \
	continuity-work/tex/02-first-thresholds.tex \
	continuity-work/tex/03-exact-strip-ranges.tex \
	continuity-work/tex/04a-squeezing-and-inactive-minimizers.tex \
	continuity-work/tex/05-grid-patterns-not-jumps.tex \
	continuity-work/tex/08-book-status.tex
TEX_SOURCES := $(TEX_MAIN) $(wildcard doc/chapters/*.tex) $(CONTINUITY_BOOK_SOURCES)
TEX_JOB := $(basename $(notdir $(TEX_MAIN)))
PDF := $(BUILD_DIR)/$(TEX_JOB).pdf
CENTER_AREA_PAPER_TEX := doc/center_area_lemma_paper.tex
CENTER_AREA_PAPER_PDF := $(BUILD_DIR)/center_area_lemma_paper.pdf
S17_DEFECT_NOTE_TEX := doc/s17_4p6_lattice_defect.tex
S17_DEFECT_NOTE_PDF := $(BUILD_DIR)/s17_4p6_lattice_defect.pdf
S17_KITE_NOTE_TEX := doc/s17_four_center_kite_obstruction.tex
S17_KITE_NOTE_PDF := $(BUILD_DIR)/s17_four_center_kite_obstruction.pdf
S17_GREEN_DEFECT_NOTE_TEX := doc/s17_green_defect_endpoint.tex
S17_GREEN_DEFECT_NOTE_PDF := $(BUILD_DIR)/s17_green_defect_endpoint.pdf
S17_EFFECTIVE_NOTE_TEX := doc/s17_effective_lower_bound.tex
S17_EFFECTIVE_NOTE_PDF := $(BUILD_DIR)/s17_effective_lower_bound.pdf
S17_PERTURBED_GREEN_NOTE_TEX := doc/s17_perturbed_green_scaffold.tex
S17_PERTURBED_GREEN_NOTE_PDF := $(BUILD_DIR)/s17_perturbed_green_scaffold.pdf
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
CORNER_THREE_ARGS ?= --a 0.22 --b 1.98 --max-nodes 250000 --max-depth 65
DISCONTINUITY_ARGS ?= --log-dir $(BUILD_DIR)/discontinuity-search --seconds 600
DISCONTINUITY_LOG ?= $(BUILD_DIR)/discontinuity-search
DISCONTINUITY_IMPORT_ARGS ?=
FOUR_CENTER_SHARD_COUNT ?= 4
FOUR_CENTER_SHARD_INDEX ?= 0
export PDFLATEX

.PHONY: all pdf doc center-area-paper s17-defect-note s17-kite-note s17-green-defect-note s17-effective-note s17-perturbed-green-note verify-s17-effective-extraction verify-s17-effective-lower-bound verify-s17-green-near-triangulation verify-s17-green-adjacent-threading verify-s17-green-boundary-ledger verify-s17-green-r0-outer-loss verify-s17-green-l1-branch-pruning verify-s17-green-l1-central verify-s17-green-l1-escape-a-fminus verify-s17-green-l1-escape-a-gminus verify-s17-green-l1-lower-residual verify-s17-green-deformed-classification verify-s17-green-t13-loss verify-s17-green-t12-loss verify-s17-green-t12-l1-cohit verify-s17-green-top-channel-cohits verify-s17-green-top-channel-tube verify-s17-green-upper-middle-perturbation verify-s17-green-deformed-top-ledger verify-s17-green-perturbed-progress verify-s17-diagonal-cap verify-s17-axis-boundary verify-s17-diagonal-wall-elbow verify-s17-diagonal-wall-arc verify-s17-four-chain-diagonal verify-s17-endpoint-four-chain-diagonal verify-s17-endpoint-shallow-v-companion literature-sources python-env configure-atlas-merge-driver figures atlas s-area-floor-targets atlas-sources atlas-lowers atlas-direct atlas-enrich atlas-rotated-witnesses atlas-n-boundary atlas-n-boundary-stack atlas-n-separated atlas-n-layered-rows atlas-n-axis-zigzag atlas-n-quadratic-axis-zigzag verify-four-center-transition-core verify-four-center-transition-shard verify-four-center-transition verify-width-two-roof-common-frame corner-three-search discontinuity-search atlas-discontinuity-lowers rust packing-search tighten-packing certify-packing certify-tightened-packing certify-contained-packing certify-unavoidable greedy-unavoidable random-search-campaign witness lean check clean
.PHONY: verify-s17-green-l1-hard-global verify-s17-green-l1-upper-pruning verify-s17-green-l1-upper-weak verify-s17-green-l1-upper-owner-pruning verify-s17-green-l1-upper-projection verify-s17-green-middle-domino verify-s17-green-endpoint
.PHONY: verify-s17-green-adjacent-threading-perturbation verify-s17-green-defect-midpoint-cohits verify-s17-green-t12-escape-ledger verify-s17-green-deformed-outer-packages verify-s17-green-deformed-carrier-graph verify-s17-green-deformed-bound verify-s17-green-top-channel-tube-coarse
.PHONY: verify-s17-green-post-outer-ledger verify-s17-green-r0-disjunctive-loss verify-s17-green-l0-r0-p2-unused verify-s17-green-t13-p13-loss verify-s17-green-l2-t13-p13-unused verify-s17-green-deformed-outer-correlated-range
.PHONY: verify-s17-green-t12-endpoint-disjunction verify-s17-green-t12-p10-loss verify-s17-green-t12-p10-l1-tail verify-s17-green-t12-p13-midpoint-cohit verify-s17-green-r1-p6p11-cohit
.PHONY: verify-s17-green-t12-l1-p8-loss

all: lean pdf rust

pdf: $(PDF)

doc: pdf

center-area-paper: $(CENTER_AREA_PAPER_PDF)

s17-defect-note: $(S17_DEFECT_NOTE_PDF)

s17-kite-note: $(S17_KITE_NOTE_PDF)

s17-green-defect-note: $(S17_GREEN_DEFECT_NOTE_PDF)

s17-effective-note: $(S17_EFFECTIVE_NOTE_PDF)

s17-perturbed-green-note: $(S17_PERTURBED_GREEN_NOTE_PDF)

verify-s17-effective-extraction:
	$(PYTHON) scripts/s17_effective_lower_bound.py

verify-s17-green-deformed-classification:
	$(PYTHON) scripts/s17_green_deformed_classification.py

verify-s17-green-t13-loss:
	$(PYTHON) scripts/s17_green_t13_loss_correlated.py --certificate \
		doc/certificates/s17-green-t13-loss-correlated.cert.json

verify-s17-green-t12-loss:
	$(PYTHON) scripts/s17_green_t12_loss.py --certificate \
		doc/certificates/s17-green-t12-loss.cert.json

verify-s17-green-t12-endpoint-disjunction:
	$(PYTHON) scripts/s17_green_t12_endpoint_disjunction_correlated.py --certificate \
		doc/certificates/s17-green-t12-endpoint-disjunction-correlated.cert.json

verify-s17-green-t12-p10-loss:
	$(PYTHON) scripts/s17_green_t12_p10_loss_correlated.py --certificate \
		doc/certificates/s17-green-t12-p10-loss-correlated.cert.json

verify-s17-green-t12-p10-l1-tail:
	$(PYTHON) scripts/s17_green_t12_p10_l1_tail_correlated.py --certificate \
		doc/certificates/s17-green-t12-p10-l1-tail-correlated.cert.json.gz

verify-s17-green-t12-p13-midpoint-cohit:
	$(PYTHON) scripts/s17_green_t12_p13_midpoint_cohit_correlated.py --certificate \
		doc/certificates/s17-green-t12-p13-midpoint-cohit-correlated.cert.json

verify-s17-green-r1-p6p11-cohit:
	$(PYTHON) scripts/s17_green_r1_p6p11_cohit_correlated.py --certificate \
		doc/certificates/s17-green-r1-p6p11-cohit-correlated.cert.json

verify-s17-green-t12-l1-cohit:
	$(PYTHON) scripts/s17_green_t12_l1_cohit.py --certificate \
		doc/certificates/s17-green-t12-l1-cohit-correlated-range.cert.json

verify-s17-green-t12-l1-p8-loss:
	$(PYTHON) scripts/s17_green_t12_l1_p8_loss_correlated.py --certificate \
		doc/certificates/s17-green-t12-l1-p8-loss-correlated.cert.json

verify-s17-green-top-channel-cohits:
	$(PYTHON) scripts/s17_green_top_channel_midpoint.py
	$(PYTHON) scripts/s17_green_t12_cohit_counterexample.py

verify-s17-green-top-channel-tube:
	$(PYTHON) scripts/s17_green_top_channel_tube_direct.py

verify-s17-green-top-channel-tube-coarse:
	$(PYTHON) scripts/s17_green_top_channel_tube_incompatibility.py

verify-s17-green-upper-middle-perturbation:
	$(PYTHON) scripts/s17_green_upper_middle_correlated_range.py

verify-s17-green-deformed-top-ledger:
	$(PYTHON) scripts/s17_green_deformed_top_conditional_ledger.py

verify-s17-green-post-outer-ledger:
	$(PYTHON) scripts/s17_green_post_outer_conditional_ledger.py

verify-s17-green-r0-disjunctive-loss:
	$(PYTHON) scripts/s17_green_r0_disjunctive_loss_correlated.py --certificate \
		doc/certificates/s17-green-r0-disjunctive-loss-correlated.cert.json

verify-s17-green-l0-r0-p2-unused:
	$(PYTHON) scripts/s17_green_l0_r0_p2_unused_correlated.py --certificate \
		doc/certificates/s17-green-l0-r0-p2-unused-correlated.cert.json

verify-s17-green-t13-p13-loss:
	$(PYTHON) scripts/s17_green_t13_p13_loss_correlated.py --certificate \
		doc/certificates/s17-green-t13-p13-loss-correlated.cert.json

verify-s17-green-l2-t13-p13-unused:
	$(PYTHON) scripts/s17_green_l2_t13_p13_unused_correlated.py --certificate \
		doc/certificates/s17-green-l2-t13-p13-unused-correlated.cert.json

verify-s17-green-adjacent-threading-perturbation:
	$(PYTHON) scripts/s17_green_adjacent_threading_perturbation.py

verify-s17-green-deformed-outer-packages:
	$(PYTHON) scripts/s17_green_deformed_outer_retained.py --certificate \
		doc/certificates/s17-green-deformed-outer-retained.cert.json

verify-s17-green-deformed-outer-correlated-range:
	$(PYTHON) scripts/s17_green_deformed_outer_correlated_range.py

verify-s17-green-deformed-carrier-graph:
	$(PYTHON) scripts/s17_green_deformed_carrier_graph.py

verify-s17-green-deformed-bound:
	$(PYTHON) scripts/s17_green_deformed_bound.py

verify-s17-green-perturbed-progress: verify-s17-green-deformed-bound

verify-s17-green-near-triangulation:
	$(PYTHON) scripts/s17_green_near_triangulation.py

verify-s17-green-adjacent-threading:
	$(PYTHON) scripts/s17_green_adjacent_threading.py --certificate \
		doc/certificates/s17-green-adjacent-threading.cert.json

verify-s17-green-defect-midpoint-cohits:
	$(PYTHON) scripts/s17_green_defect_midpoint_cohits.py

verify-s17-green-t12-escape-ledger:
	$(PYTHON) scripts/s17_green_t12_escape_conditional_ledger.py

verify-s17-green-boundary-ledger:
	$(PYTHON) scripts/s17_green_boundary_carriers.py
	$(PYTHON) scripts/s17_green_boundary_charge_ledger.py --format text

verify-s17-green-r0-outer-loss:
	$(PYTHON) scripts/s17_green_r0_outer_loss.py --certificate \
		doc/certificates/s17-green-r0-outer-loss.cert.json

verify-s17-green-l1-branch-pruning:
	$(PYTHON) scripts/s17_green_l1_branch_pruning.py

verify-s17-green-l1-central:
	$(PYTHON) scripts/s17_green_l1_central.py
	$(PYTHON) scripts/s17_green_l1_eg_central.py --all

verify-s17-green-l1-escape-a-fminus:
	$(PYTHON) scripts/s17_green_l1_escape_a_fminus.py --all

verify-s17-green-l1-escape-a-gminus:
	$(PYTHON) scripts/s17_green_l1_escape_a_gminus.py --all

verify-s17-green-l1-hard-global:
	$(PYTHON) scripts/s17_green_l1_hard_global.py --all

verify-s17-green-l1-lower-residual:
	$(PYTHON) scripts/s17_green_l1_lower_residual.py --certificate \
		doc/certificates/s17-green-l1-lower-residual.cert.json

verify-s17-green-l1-upper-pruning:
	$(PYTHON) scripts/s17_green_l1_upper_pruning.py

verify-s17-green-l1-upper-weak:
	$(PYTHON) scripts/s17_green_l1_upper_weak.py

verify-s17-green-l1-upper-owner-pruning:
	$(PYTHON) scripts/s17_green_l1_upper_owner_pruning.py

verify-s17-green-l1-upper-projection:
	$(PYTHON) scripts/s17_green_l1_upper_projection.py

verify-s17-green-middle-domino: \
	verify-s17-green-l1-central \
	verify-s17-green-l1-branch-pruning \
	verify-s17-green-l1-hard-global \
	verify-s17-green-l1-escape-a-fminus \
	verify-s17-green-l1-escape-a-gminus \
	verify-s17-green-l1-lower-residual \
	verify-s17-green-l1-upper-pruning \
	verify-s17-green-l1-upper-weak \
	verify-s17-green-l1-upper-owner-pruning \
	verify-s17-green-l1-upper-projection

verify-s17-green-endpoint: \
	verify-s17-green-near-triangulation \
	verify-s17-green-adjacent-threading \
	verify-s17-green-boundary-ledger \
	verify-s17-green-r0-outer-loss \
	verify-s17-green-middle-domino

verify-s17-effective-lower-bound: \
	verify-s17-green-endpoint \
	verify-s17-effective-extraction

verify-s17-diagonal-cap:
	$(CARGO) run --release --package square-packing-tools --bin certify-unavoidable -- \
		s_witnesses/unavoidable_inputs/s17-diagonal-cap-four-point.json \
		--y-minus-x-min 0.695 \
		--coverage-half-width 0.495 \
		--max-nodes 10000000 \
		--max-depth 80
	$(CARGO) run --release --package square-packing-tools --bin certify-unavoidable -- \
		s_witnesses/unavoidable_inputs/s17-diagonal-large-cap-seven-point.json \
		--y-minus-x-min 0.3497 \
		--coverage-half-width 0.49 \
		--max-nodes 10000000 \
		--max-depth 80
	$(CARGO) run --release --package square-packing-tools --bin certify-unavoidable -- \
		s_witnesses/unavoidable_inputs/s17-diagonal-cap-three-point.json \
		--y-minus-x-min 1.25 \
		--coverage-half-width 0.49 \
		--max-nodes 10000000 \
		--max-depth 80
	$(CARGO) run --release --package square-packing-tools --bin certify-unavoidable -- \
		s_witnesses/unavoidable_inputs/s17-diagonal-cap-one-point.json \
		--y-minus-x-min 1.9 \
		--coverage-half-width 0.49 \
		--max-nodes 10000000 \
		--max-depth 80
	$(CARGO) run --release --package square-packing-tools --bin certify-unavoidable -- \
		s_witnesses/unavoidable_inputs/s17-diagonal-cap-two-point.json \
		--y-minus-x-min 1.75 \
		--coverage-half-width 0.49 \
		--max-nodes 10000000 \
		--max-depth 80

verify-s17-axis-boundary:
	$(CARGO) run --release --package square-packing-tools --bin certify-unavoidable -- \
		s_witnesses/unavoidable_inputs/s17-axis-boundary-four-point.json \
		--coverage-half-width 0.49 \
		--max-nodes 10000000 \
		--max-depth 100

verify-s17-diagonal-wall-elbow:
	$(CARGO) run --release --package square-packing-tools --bin certify-unavoidable -- \
		s_witnesses/unavoidable_inputs/s17-diagonal-wall-elbow-eleven-point.json \
		--coverage-half-width 0.49 \
		--max-nodes 5000000 \
		--max-depth 96

verify-s17-diagonal-wall-arc:
	$(CARGO) run --release --package square-packing-tools --bin certify-unavoidable -- \
		s_witnesses/unavoidable_inputs/s17-diagonal-wall-arc-eleven-point.json \
		--coverage-half-width 0.49 \
		--max-nodes 5000000 \
		--max-depth 96

verify-s17-four-chain-diagonal:
	$(CARGO) run --release --package square-packing-tools --bin certify-unavoidable -- \
		s_witnesses/unavoidable_inputs/s17-four-chain-diagonal-twelve-point.json \
		--coverage-half-width 0.49 \
		--max-nodes 5000000 \
		--max-depth 96

verify-s17-endpoint-four-chain-diagonal:
	$(CARGO) run --release --package square-packing-tools --bin certify-unavoidable -- \
		s_witnesses/unavoidable_inputs/s17-endpoint-four-chain-diagonal-twelve-point.json \
		--coverage-half-width 0.49 \
		--max-nodes 5000000 \
		--max-depth 100

verify-s17-endpoint-shallow-v-companion:
	$(CARGO) run --release --package square-packing-tools --bin certify-unavoidable -- \
		s_witnesses/unavoidable_inputs/s17-endpoint-shallow-v-companion-eleven-point.json \
		--coverage-half-width 0.49 \
		--max-nodes 5000000 \
		--max-depth 120

literature-sources:
	scripts/fetch_literature_sources.sh $(LITERATURE_SOURCE_DIR)

python-env:
	UV_CACHE_DIR=$(UV_CACHE_DIR) $(UV) sync

verify-four-center-transition-core:
	@if [ ! -x "$(PYTHON)" ]; then \
		echo "Python environment missing. Run 'make python-env' to create it with uv."; \
		exit 1; \
	fi
	$(PYTHON) scripts/verify_four_center_transition.py --family scalar-crossover
	$(PYTHON) scripts/verify_four_center_transition.py --family analytic-repairs
	$(PYTHON) scripts/verify_four_center_transition.py --family tangent-polynomial
	$(PYTHON) scripts/verify_four_center_transition.py --family narrow-asymmetric
	$(PYTHON) scripts/verify_four_center_transition.py --family lower-left-endpoint
	$(PYTHON) scripts/verify_four_center_transition.py --family common-angle
	$(PYTHON) scripts/verify_four_center_stationary.py
	$(PYTHON) scripts/verify_four_center_same_axis.py

verify-four-center-transition-shard:
	@if [ ! -x "$(PYTHON)" ]; then \
		echo "Python environment missing. Run 'make python-env' to create it with uv."; \
		exit 1; \
	fi
	$(PYTHON) scripts/verify_four_center_transition.py \
		--family mixed-residual \
		--shard-count $(FOUR_CENTER_SHARD_COUNT) \
		--shard-index $(FOUR_CENTER_SHARD_INDEX)
	$(PYTHON) scripts/verify_four_center_transition.py \
		--family same-axis-nontouching \
		--shard-count $(FOUR_CENTER_SHARD_COUNT) \
		--shard-index $(FOUR_CENTER_SHARD_INDEX)

verify-four-center-transition: verify-four-center-transition-core
	@for shard in 0 1 2 3; do \
		$(MAKE) verify-four-center-transition-shard \
			FOUR_CENTER_SHARD_COUNT=4 FOUR_CENTER_SHARD_INDEX=$$shard || exit 1; \
	done

verify-width-two-roof-common-frame:
	@if [ ! -x "$(PYTHON)" ]; then \
		echo "Python environment missing. Run 'make python-env' to create it with uv."; \
		exit 1; \
	fi
	$(PYTHON) continuity-work/scripts/verify_width_two_roof_common_frame.py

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

corner-three-search:
	$(CARGO) run --release --package square-packing-tools --bin corner-three-search -- $(CORNER_THREE_ARGS)

discontinuity-search:
	$(CARGO) run --release --package discontinuity-search --bin discontinuity-search -- $(DISCONTINUITY_ARGS)

atlas-discontinuity-lowers: rust
	@if [ ! -x "$(PYTHON)" ]; then \
		echo "Python environment missing. Run 'make python-env' to create it with uv."; \
		exit 1; \
	fi
	$(PYTHON) scripts/import_discontinuity_lowers.py $(DISCONTINUITY_LOG) $(DISCONTINUITY_IMPORT_ARGS)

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

random-search-campaign: rust
	@if [ ! -x "$(PYTHON)" ]; then \
		echo "Python environment missing. Run 'make python-env' to create it with uv."; \
		exit 1; \
	fi
	$(PYTHON) scripts/random_search_campaign.py $(SEARCH_CAMPAIGN_ARGS)

witness: packing-search tighten-packing certify-tightened-packing atlas

rust:
	$(CARGO) build --release --package square-packing-tools
	$(CARGO) build --release --package discontinuity-search

$(PDF): $(TEX_SOURCES) scripts/build-pdf.sh $(FIGURE_STAMP)
	@mkdir -p $(BUILD_DIR)
	@if command -v $(LATEXMK) >/dev/null 2>&1; then \
		$(LATEXMK) -pdf -interaction=nonstopmode -halt-on-error -file-line-error \
			-outdir=$(BUILD_DIR) $(TEX_MAIN); \
	else \
		scripts/build-pdf.sh $(TEX_MAIN) $(BUILD_DIR); \
	fi

$(CENTER_AREA_PAPER_PDF): $(CENTER_AREA_PAPER_TEX) scripts/build-pdf.sh
	@mkdir -p $(BUILD_DIR)
	@if command -v $(LATEXMK) >/dev/null 2>&1; then \
		$(LATEXMK) -pdf -interaction=nonstopmode -halt-on-error -file-line-error \
			-outdir=$(BUILD_DIR) $(CENTER_AREA_PAPER_TEX); \
	else \
		scripts/build-pdf.sh $(CENTER_AREA_PAPER_TEX) $(BUILD_DIR); \
	fi

$(S17_DEFECT_NOTE_PDF): $(S17_DEFECT_NOTE_TEX) scripts/build-pdf.sh
	@mkdir -p $(BUILD_DIR)
	@if command -v $(LATEXMK) >/dev/null 2>&1; then \
		$(LATEXMK) -pdf -interaction=nonstopmode -halt-on-error -file-line-error \
			-outdir=$(BUILD_DIR) $(S17_DEFECT_NOTE_TEX); \
	else \
		scripts/build-pdf.sh $(S17_DEFECT_NOTE_TEX) $(BUILD_DIR); \
	fi

$(S17_KITE_NOTE_PDF): $(S17_KITE_NOTE_TEX) scripts/build-pdf.sh
	@mkdir -p $(BUILD_DIR)
	@if command -v $(LATEXMK) >/dev/null 2>&1; then \
		$(LATEXMK) -pdf -interaction=nonstopmode -halt-on-error -file-line-error \
			-outdir=$(BUILD_DIR) $(S17_KITE_NOTE_TEX); \
	else \
		scripts/build-pdf.sh $(S17_KITE_NOTE_TEX) $(BUILD_DIR); \
	fi

$(S17_GREEN_DEFECT_NOTE_PDF): $(S17_GREEN_DEFECT_NOTE_TEX) scripts/build-pdf.sh
	@mkdir -p $(BUILD_DIR)
	@if command -v $(LATEXMK) >/dev/null 2>&1; then \
		$(LATEXMK) -pdf -interaction=nonstopmode -halt-on-error -file-line-error \
			-outdir=$(BUILD_DIR) $(S17_GREEN_DEFECT_NOTE_TEX); \
	else \
		scripts/build-pdf.sh $(S17_GREEN_DEFECT_NOTE_TEX) $(BUILD_DIR); \
	fi

$(S17_EFFECTIVE_NOTE_PDF): $(S17_EFFECTIVE_NOTE_TEX) scripts/build-pdf.sh
	@mkdir -p $(BUILD_DIR)
	@if command -v $(LATEXMK) >/dev/null 2>&1; then \
		$(LATEXMK) -pdf -interaction=nonstopmode -halt-on-error -file-line-error \
			-outdir=$(BUILD_DIR) $(S17_EFFECTIVE_NOTE_TEX); \
	else \
		scripts/build-pdf.sh $(S17_EFFECTIVE_NOTE_TEX) $(BUILD_DIR); \
	fi

$(S17_PERTURBED_GREEN_NOTE_PDF): $(S17_PERTURBED_GREEN_NOTE_TEX) scripts/build-pdf.sh
	@mkdir -p $(BUILD_DIR)
	@if command -v $(LATEXMK) >/dev/null 2>&1; then \
		$(LATEXMK) -pdf -interaction=nonstopmode -halt-on-error -file-line-error \
			-outdir=$(BUILD_DIR) $(S17_PERTURBED_GREEN_NOTE_TEX); \
	else \
		scripts/build-pdf.sh $(S17_PERTURBED_GREEN_NOTE_TEX) $(BUILD_DIR); \
	fi

lean:
	@if [ -x "$(LAKE)" ] || command -v "$(LAKE)" >/dev/null 2>&1; then \
		"$(LAKE)" build; \
	else \
		echo "lake not found. Install elan, or run with LAKE=/path/to/lake."; \
		exit 127; \
	fi

check: lean pdf rust
	@if rg -n "sorry|admit|axiom" SquareFacts CenterAreaLemma CenterAreaLemma.lean; then \
		echo "Lean placeholder scan found matches."; \
		exit 1; \
	else \
		echo "No Lean placeholders found."; \
	fi

clean:
	rm -rf $(BUILD_DIR)
