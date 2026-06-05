---
name: square-facts-computation
description: Computational workflow guidance for Square Facts witnesses, certificates, SAT abstractions, unavoidable sets, Rust packing search tools, random campaigns, generated search artifacts, and promotion of computational outputs into atlas source updates.
---

# Square Facts Computation

Use this for search, certification, SAT, and witness work. Keep exploratory artifacts separate from committed sources until they are worth preserving.

## Tool Map

- `make rust`: build Rust search and certificate tools.
- `make packing-search`: run the default explicit construction search.
- `make tighten-packing`: shrink a saved candidate rectangle.
- `make certify-packing`: interval-certify an `N_max` witness.
- `make certify-contained-packing`: certify an `S_max` contained witness.
- `make certify-unavoidable`: certify a contained-packing unavoidable point set.
- `make random-search-campaign`: sample high-gap atlas cells and try witnesses.
- `make sat-impossible`: run a targeted SAT abstraction.
- `make check-cell-packing`: interval-check a saved SAT cell model with rotations.
- `make greedy-unavoidable` and `make cegar-unavoidable`: generate unavoidable-set candidates.

## Artifact Conventions

- `witnesses/candidates/`: committed `N_max` construction candidates worth preserving.
- `witnesses/certificates/`: committed interval certificates for `N_max`.
- `s_witnesses/candidates/`: committed contained-packing candidates.
- `s_witnesses/certificates/`: committed contained-packing certificates.
- `witnesses/campaigns/`: campaign progress logs.
- `sat/survivors/`: SAT survivors that may seed search.
- `sat/certificates/` and `sat/proof_summaries/`: SAT upper-bound artifacts.
- `build/`: scratch and generated outputs; do not commit.

## Search To Source Flow

For a promising `N_max` witness:

```bash
make packing-search SEARCH_ARGS="--a A --b B --n N --seconds S --out build/search/name.json"
make tighten-packing TIGHTEN_ARGS="build/search/name.json --seconds S --out witnesses/candidates/name-tight.json"
make certify-packing CERTIFY_ARGS="witnesses/candidates/name-tight.json --cert-out witnesses/certificates/name-tight.cert.json"
make atlas-sources
```

For `S_max`, pass `--contained` in search, tighten, and certification paths, and place committed artifacts under `s_witnesses/`.

## SAT And Survivors

- Treat SAT output as an abstraction until checked or promoted.
- Use survivors to seed geometric search when appropriate:

```bash
make packing-search SEARCH_ARGS="--a A --b B --n N --seconds S --sat-seed sat/survivors/file.json --out build/search/from-sat.json"
```

- Prefer proof summaries and compact certificates over unstructured solver logs.
- When a SAT cut suggests a reusable inequality, move the result toward a theorem, script test, or documented source path.

## Promotion Rules

- Do not import new computational bounds through `make atlas` directly.
- After a certificate or source artifact is committed, use `make atlas-sources` to merge it into persisted CSVs, then closure runs.
- Inspect atlas CSV diffs before committing. A single witness can propagate many derived changes.

## Validation

- Build tools with `make rust` before relying on Rust binaries.
- Certify before committing a witness as evidence.
- Use `git diff --check`.
- For script changes, add or run focused tests where practical.
- Keep long-running campaigns opt-in and record command arguments in committed campaign logs or filenames.
