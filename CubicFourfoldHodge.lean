/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib

/-!
# CubicFourfoldHodge

Conditional form of the logical shape of Zucker's theorem for a smooth cubic fourfold `X`
with Fano variety of lines `F`. No axioms are declared: the three classical inputs are explicit
hypotheses of `hodge_of_inputs`.

* `V` stands for `H⁴(X, ℚ)` with its subset `hodgeX` of rational `(2,2)` classes and its subspace
  `algX` of algebraic classes; `W` stands for `H²(F, ℚ)` with `hodgeF` and `algF`.
* `β : W →ₗ[ℚ] V` stands for the incidence correspondence `p_* q^*`.
* `surj` (Beauville–Donagi), `lefschetz` (Lefschetz `(1,1)` on `F`) and `alg_pres` (the
  correspondence is given by an algebraic cycle) are hypotheses.

The theorem is the implication "these three inputs ⟹ every rational `(2,2)` class on `X` is
algebraic". It is not Zucker's theorem: Mathlib has no cohomology of complex projective varieties,
so the inputs cannot be stated for an actual cubic fourfold here.
-/

namespace LocalHodge.CubicFourfold

/-- The three classical inputs, as hypotheses on abstract `ℚ`-vector spaces. -/
structure ZuckerInputs (V W : Type*) [AddCommGroup V] [Module ℚ V] [AddCommGroup W]
    [Module ℚ W] where
  hodgeX : Set V
  algX : Submodule ℚ V
  hodgeF : Set W
  algF : Submodule ℚ W
  β : W →ₗ[ℚ] V
  surj : ∀ v ∈ hodgeX, ∃ w ∈ hodgeF, β w = v
  lefschetz : hodgeF ⊆ algF
  alg_pres : ∀ w ∈ algF, β w ∈ algX

/-- From the three inputs, every rational Hodge class on `X` is algebraic. -/
theorem hodge_of_inputs {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W]
    [Module ℚ W] (Z : ZuckerInputs V W) : Z.hodgeX ⊆ Z.algX := by
  intro v hv
  obtain ⟨w, hw, rfl⟩ := Z.surj v hv
  exact Z.alg_pres w (Z.lefschetz hw)

/-- The surjectivity input cannot be dropped: with `β = 0` and `hodgeX = {v}`, `v ≠ 0`, the
other two inputs hold and the conclusion fails. -/
theorem surj_needed :
    ∃ (hodgeX : Set ℚ) (algX : Submodule ℚ ℚ) (hodgeF : Set ℚ) (algF : Submodule ℚ ℚ)
      (β : ℚ →ₗ[ℚ] ℚ), hodgeF ⊆ algF ∧ (∀ w ∈ algF, β w ∈ algX) ∧ ¬ hodgeX ⊆ algX := by
  refine ⟨{1}, ⊥, ∅, ⊥, 0, Set.empty_subset _, fun w _ => by simp, ?_⟩
  intro h
  have : (1 : ℚ) ∈ (⊥ : Submodule ℚ ℚ) := h (Set.mem_singleton 1)
  simp at this

end LocalHodge.CubicFourfold
