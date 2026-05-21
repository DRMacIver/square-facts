# Packing Witnesses

This directory stores persistent numerical witnesses found by search.

- `candidates/` contains square-center placements emitted by the Rust
  `packing-search` and `tighten-packing` tools.
- `certificates/` contains interval-arithmetic certificates emitted by
  `certify-packing`.
- `campaigns/` contains CSV logs from repeated random-search campaigns.

Only certified witnesses should be promoted into the persistent atlas
`atlas/bounds.csv`.  The atlas updater reads valid certificates from
`witnesses/certificates/` and merges their lower bounds.
