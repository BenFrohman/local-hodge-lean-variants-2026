/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib

/-!
# FermatQuinticJacobian

The Fermat quintic `F₅ = x₀⁵ + ⋯ + x₅⁵ ∈ R[x₀, …, x₅]`, its partial derivatives
`∂ᵢ(xⱼ⁵) = 0` (`j ≠ i`), `∂ᵢ(xᵢ⁵) = 5xᵢ⁴`, `∂ᵢF₅ = 5xᵢ⁴`, and the Jacobian criterion
certificate: over a field `K` with `5 ≠ 0`, the partials of `F₅` vanish simultaneously only at
`0`, so no point of `ℙ⁵(K)` is a singular point of `V(F₅)`.
-/

namespace LocalHodge.FermatQuintic

open MvPolynomial

/-- The Fermat quintic in six variables. -/
noncomputable def F5 (R : Type*) [CommRing R] : MvPolynomial (Fin 6) R :=
  ∑ j : Fin 6, X j ^ 5

variable {R : Type*} [CommRing R]

theorem pderiv_X_pow_five_self (i : Fin 6) :
    pderiv i (X i ^ 5 : MvPolynomial (Fin 6) R) = 5 * X i ^ 4 := by
  rw [pderiv_pow, pderiv_X_self, mul_one]
  norm_num

theorem pderiv_X_pow_five_of_ne {i j : Fin 6} (h : j ≠ i) :
    pderiv i (X j ^ 5 : MvPolynomial (Fin 6) R) = 0 := by
  rw [pderiv_pow, pderiv_X_of_ne h, mul_zero]

theorem pderiv_F5 (i : Fin 6) : pderiv i (F5 R) = 5 * X i ^ 4 := by
  rw [F5, map_sum, Finset.sum_eq_single i]
  · exact pderiv_X_pow_five_self i
  · intro j _ hj
    exact pderiv_X_pow_five_of_ne hj
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- Jacobian criterion certificate: the partials of `F₅` have no common zero except `0`. -/
theorem partials_vanish_only_at_zero {K : Type*} [Field K] (h5 : (5 : K) ≠ 0)
    (a : Fin 6 → K) (h : ∀ i, eval a (pderiv i (F5 K)) = 0) : a = 0 := by
  funext i
  have hi := h i
  simp only [pderiv_F5, map_mul, map_pow, eval_X, map_ofNat] at hi
  exact pow_eq_zero_iff (n := 4) (by norm_num) |>.mp ((mul_eq_zero.mp hi).resolve_left h5)

/-- Smoothness of `V(F₅) ⊂ ℙ⁵_K` when `5 ≠ 0`: at every non-zero point some partial is
non-zero. -/
theorem smooth {K : Type*} [Field K] (h5 : (5 : K) ≠ 0) (a : Fin 6 → K) (ha : a ≠ 0) :
    ∃ i, eval a (pderiv i (F5 K)) ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  exact ha (partials_vanish_only_at_zero h5 a hcon)

end LocalHodge.FermatQuintic
