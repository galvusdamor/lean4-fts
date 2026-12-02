# lean4-fts

Lean 4 / Mathlib formalisation of SAT encodings for planning with factored transition
systems (FTS), and of FTS transformations (macro labels, label dropping, merging, baking,
collapse, the `mtauun` pipeline, ...), including an undecidability result for back-inference.

See the module docstring of [`FtsSat.lean`](FtsSat.lean) for an overview of all modules and
the main theorems.
[`FtsSat/Notions.lean`](FtsSat/Notions.lean) classifies the transformations by how plans are
reconstructed (`SoundBy`) and preserved (`CompleteBy`) (theorems `cls_*`). The development contains no `sorry`.

## Building

Requires [elan](https://github.com/leanprover/elan). Toolchain: `leanprover/lean4:v4.35.0`,
Mathlib `v4.35.0`.

```sh
lake exe cache get   # download prebuilt Mathlib
lake build
```

## Papers

`papers/` contains two write-ups of the formalised results (AAAI format, with PDFs):

- `FtsTransformations.tex` — *Notions of Transformation for Factored Transition Systems: A
  Machine-Checked Account* (reconstruction/completeness classification, replacement principle,
  collapse; corresponds mainly to `FtsSat/Notions.lean`).
- `Transformations.tex` — *Label Transformations for Factored Transition Systems: Macro Labels
  with Back-Inference, and Dropping Labels* (earlier report on macro labels and label dropping).

Build with `pdflatex X; bibtex X; pdflatex X; pdflatex X` inside `papers/`.
