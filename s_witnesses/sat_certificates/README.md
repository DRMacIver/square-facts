Committed S_max SAT upper-bound certificates live here.

These are `scripts/sat_impossible.py` `unsat` outputs produced with
`--orientation-container A,B --orientation-container-offset 0.5,0.5`.  The SAT
rectangle is the shrunken center rectangle `(A-1) x (B-1)`, and the container
metadata records the original contained-packing rectangle.

`make atlas-sources` imports these as S_max upper bounds.  Do not put ordinary
center-only N_max SAT certificates here; those belong under `sat/certificates/`.
