# Local Hodge Lean Variants 2026

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24190724.svg)](https://doi.org/10.5281/zenodo.24190724)

[![Kernel certificate](https://github.com/BenFrohman/./actions/workflows/kernel-certificate.yml/badge.svg?branch=main)](https://github.com/BenFrohman/./actions/workflows/kernel-certificate.yml) [![Layout and headers](https://github.com/BenFrohman/./actions/workflows/layout.yml/badge.svg?branch=main)](https://github.com/BenFrohman/./actions/workflows/layout.yml) [![Lean header](https://github.com/BenFrohman/./actions/workflows/lean-header.yml/badge.svg?branch=main)](https://github.com/BenFrohman/./actions/workflows/lean-header.yml) [![Truth gate](https://github.com/BenFrohman/./actions/workflows/truth-gate.yml/badge.svg?branch=main)](https://github.com/BenFrohman/./actions/workflows/truth-gate.yml) [![License: Apache-2.0](https://img.shields.io/badge/License-Apache%202.0-blue.svg)](LICENSE) [![ORCID](https://img.shields.io/badge/ORCID-0009--0006--7068--3718-brightgreen.svg)](https://orcid.org/0009-0006-7068-3718)

Author: [Benjamin Stanley Frohman](https://orcid.org/0009-0006-7068-3718) (ORCID 0009-0006-7068-3718). Licensed under [Apache-2.0](LICENSE); see [NOTICE](NOTICE) and [CITATION.cff](CITATION.cff).


Local Lean 4 files from Drive/attachments, pushed for public provenance.

Author: Benjamin Stanley Frohman (ORCID 0009-0006-7068-3718).
These are certificates and one refutation of an encoding, not resolutions of open problems.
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
  The underlying geometric question remains open: whether every rational Hodge class
  of type (2,2) on a smooth complex projective fourfold, beyond multiples of `h²`, is algebraic
  is a case of the Hodge conjecture. Mathlib has no singular/de Rham cohomology of complex
  projective varieties with a Hodge decomposition, no Chow groups and no cycle class map, so
  that question is not stated here and no theorem here claims it.
- `FermatQuinticJacobian.lean`: `F₅ = Σ xᵢ⁵` over any commutative ring; `∂ᵢ(xⱼ⁵) = 0` for
  `j ≠ i`, `∂ᵢ(xᵢ⁵) = 5xᵢ⁴`, `∂ᵢF₅ = 5xᵢ⁴`; over a field with `5 ≠ 0` the partials vanish together
  only at `0` (`partials_vanish_only_at_zero`), so `V(F₅) ⊂ ℙ⁵` has no singular point (`smooth`).
- `NewHost.lean`: Euler identity `Σ xᵢ∂ᵢF₅ = 5F₅`; Jacobian isolation; `xᵢ⁴` lies in the
  Jacobian ideal; the degree-4 monomials with all exponents `≤ 3` number exactly `120`
  (kernel-checked). The identification of this count with `h³'¹_prim` (Griffiths' residue
  theorem) is cited, not formalized.
- `CubicFourfoldHodge.lean`: no axioms. `hodge_of_inputs` derives "every rational (2,2) class is
  algebraic" from three explicit hypotheses (Beauville–Donagi surjectivity, Lefschetz (1,1) on the
  Fano variety, algebraicity of the correspondence) on abstract `ℚ`-vector spaces;
  `surj_needed` shows the surjectivity hypothesis cannot be dropped. This is the logical shape of
  Zucker's argument, not Zucker's theorem (Mathlib has no cohomology of projective varieties).
- `NumberTheory/JacobiSymbol.lean`: a thin interface to Mathlib's Jacobi symbol (reciprocity and
  reduction of the top argument).
- `QuadraticResidues.lean`: Legendre multiplicativity, quadratic reciprocity and Jacobi
  reciprocity from Mathlib. The earlier `axiom polya_vinogradov` is removed (Pólya–Vinogradov is
  not in Mathlib and is not stated).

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

## Semantics lock

`LocalHodge/Semantics.lean` transcribes the kernel-proved statements of Sections 1 to 4 of the
paper (`paper/Local_Hodge_Lean_Variants_and_Skeletons.tex`, version 1.0.2) and proves
`intended_correspondence`, their equivalence with the Lean theorems. `truth-gate.lock.json` pins the paper hashes and the Truth gate workflow checks it
(`scripts/verify_truth_gate.py --require-locked`). Not locked: `h^{3,1}_prim = 120` (cited
external input), the Jacobian-ring basis, the Jacobian criterion, Zucker's theorem and any case of
the Hodge conjecture.

## Citation

Please cite [CITATION.cff](CITATION.cff) and the published Zenodo record: [10.5281/zenodo.24190724](https://doi.org/10.5281/zenodo.24190724).
