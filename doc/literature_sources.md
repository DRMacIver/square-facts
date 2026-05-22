# Literature source cache

The LaTeX literature review uses primary sources that are useful to keep
locally while drafting, but the source files themselves live under the
gitignored `build/` directory.

Run:

```sh
make literature-sources
```

This downloads the currently used sources into `build/literature_sources/` and,
when `pdftotext` is available, also writes text extracts next to the PDFs.

Current source list:

- Erich Friedman, "Packing Unit Squares in Squares: A Survey and New Results",
  EJC Dynamic Survey DS7, 2009:
  `https://erich-friedman.github.io/papers/squares/squares.html`
- Friedman survey PDF:
  `https://erich-friedman.github.io/papers/squares.pdf`
- Michael J. Kearney and Peter Shiu, "Efficient Packing of Unit Squares in a
  Square", Electronic Journal of Combinatorics 9 (2002), R14:
  `https://www.combinatorics.org/ojs/index.php/eljc/article/download/v9i1r14/pdf/`
- Kearney-Shiu EUDML metadata page:
  `https://eudml.org/doc/122003`
- Walter Stromquist, "Packing 10 or 11 Unit Squares in a Square",
  Electronic Journal of Combinatorics 10 (2003), R8:
  `https://www.combinatorics.org/ojs/index.php/eljc/article/download/v10i1r8/pdf/`
- Hiroshi Nagamochi, "Packing Unit Squares in a Rectangle",
  Electronic Journal of Combinatorics 12 (2005), R37:
  `https://www.combinatorics.org/ojs/index.php/eljc/article/download/v12i1r37/pdf`
- Thierry Gensane and Philippe Ryckelynck, "Improved Dense Packings of
  Congruent Squares in a Square", Discrete & Computational Geometry 34 (2005),
  97-109:
  `https://link.springer.com/article/10.1007/s00454-004-1129-z`
  and `https://dblp.org/rec/journals/dcg/GensaneR05.html`.

The Gensane-Ryckelynck PDF is not fetched by `make literature-sources`; it was
supplied separately as `s00454-004-1129-z.pdf` and moved to
`build/literature_sources/gensane_ryckelynck_2005_improved_dense_packings.pdf`.
When `pdftotext` is available, the extracted text is stored next to it as
`gensane_ryckelynck_2005_improved_dense_packings.txt`.
