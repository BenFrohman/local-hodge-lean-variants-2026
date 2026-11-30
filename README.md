# Local Hodge Lean Variants 2026

Local Lean 4 files from Drive/attachments, pushed for public provenance.

Author: Benjamin Stanley Frohman (ORCID 0009-0006-7068-3718).
These are working skeletons and certificates, not resolutions of open problems.
License: Apache-2.0.

## Built Lean files

Every tracked `.lean` file is built by `lake build` (Lean `v4.30.0-rc1`, Mathlib `v4.30.0-rc1`,
pinned in `lean-toolchain` and `lake-manifest.json`) and checked by the
`Kernel certificate` workflow: full build-log scan, coverage of every tracked `.lean` file,
sorry / admit / native_decide / axiom scan, `#print axioms` on every theorem (only `propext`,
`Classical.choice`, `Quot.sound` allowed), and an external kernel re-check of every module.

- `OpenCase.lean`: the proposition `ExtraRational22` ("every extra rational (2,2)-class is
  algebraic"), stated exactly as in the earlier skeleton, together with the theorem
  `not_extraRational22 : ¬ ExtraRational22`. The abstract `Fourfold` record has no geometry in
  it (cycles, classes, the cycle map and the Hodge predicate are arbitrary), so it admits a
  record with no cycles and one extra class, and the proposition is false. The hole `?z_of` of
  the earlier skeleton therefore cannot be filled.
  **The geometric question is untouched and remains OPEN**: whether every rational Hodge class
  of type (2,2) on a smooth complex projective fourfold, beyond multiples of `h²`, is algebraic
  is a case of the Hodge conjecture. Mathlib has no singular/de Rham cohomology of complex
  projective varieties with a Hodge decomposition, no Chow groups and no cycle class map, so
  that question is not stated here and no theorem here claims it.
- `NumberTheory/JacobiSymbol.lean`: a thin interface to Mathlib's Jacobi symbol (reciprocity and
  reduction of the top argument).
- `QuadraticResidues.lean`: header and module docstring only. The text recorded in its single
  `--` comment line (including a commented-out `axiom polya_vinogradov`) is not Lean code and is
  not compiled; the module declares nothing.

## historical/

Files that do not elaborate are kept, unchanged, under `historical/` with a `.lean.txt`
extension so that every tracked `.lean` file is a built module:

- `historical/OpenCase.unsolved-skeleton.lean.txt`: the earlier OpenCase skeleton with the
  unfilled hole `exact ?z_of` (it never compiled).
- `historical/CubicFourfoldHodge.placeholder.lean.txt` and
  `historical/FermatQuinticJacobian.placeholder.lean.txt`: placeholders (`PLACEHOLDER_CUBIC`,
  `PLACEHOLDER_FERM`); the source they stand for is not in this repository.
- `historical/NewHost.truncated.lean.txt`: a truncated copy ("Full content truncated in this
  call"); the complete file is not in this repository.

## Rebuild

```
lake exe cache get
lake build
```
