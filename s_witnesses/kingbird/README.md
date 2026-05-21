# Kingbird Square-In-Square Import

The SVG files in `svg/` were downloaded from
<https://kingbird.myphotos.cc/packing/squares_in_squares.html> and are used as
external witness artifacts for `S_max(s,s) >= n`.

`manifest.csv` records all entries with side length at most `5` and `n <= 25`.
Rows whose `proved` field is `true` are also used as square-side threshold
upper bounds: if the source proves that `n` unit squares require side length
`s`, then every smaller square has `S_max <= n - 1`.
