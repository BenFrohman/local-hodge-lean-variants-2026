/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import FermatQuinticJacobian

/-!
# NewHost

Host certificate for the Fermat quintic fourfold `V(F₅) ⊂ ℙ⁵`:

* the Euler identity `∑ᵢ xᵢ ∂ᵢF₅ = 5 F₅` (`euler`);
* Jacobian isolation: over a field with `5 ≠ 0` the partials vanish together only at the origin
  (`jacobian_isolation`, from `FermatQuinticJacobian`);
* each `xᵢ⁴` lies in the Jacobian ideal `(∂₀F₅, …, ∂₅F₅)` (`X_pow_four_mem_jacobianIdeal`), and
  the degree-4 monomials not divisible by any `xᵢ⁴` (the monomial basis of the degree-4 part of
  the Jacobian ring `K[x]/(x₀⁴, …, x₅⁴)`) number exactly `120` (`jacobian_ring_deg4_count`).

The identification `H³'¹_prim(V(F₅)) ≅ (Jacobian ring)₄` is Griffiths' residue theorem; it is
cited, not formalized (Mathlib has no Hodge decomposition of projective varieties), so
`h³'¹ = 120` is a consequence of this count and that cited theorem, not a Lean theorem.
-/

namespace LocalHodge.FermatQuintic

open MvPolynomial

/-- Euler identity for the quintic form `F₅`. -/
theorem euler (R : Type*) [CommRing R] :
    ∑ i : Fin 6, X i * pderiv i (F5 R) = 5 * F5 R := by
  simp only [pderiv_F5]
  rw [F5, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem jacobian_isolation {K : Type*} [Field K] (h5 : (5 : K) ≠ 0) (a : Fin 6 → K)
    (h : ∀ i, eval a (pderiv i (F5 K)) = 0) : a = 0 :=
  partials_vanish_only_at_zero h5 a h

/-- `xᵢ⁴` lies in the Jacobian ideal of `F₅` when `5` is invertible. -/
theorem X_pow_four_mem_jacobianIdeal {K : Type*} [Field K] (h5 : (5 : K) ≠ 0) (i : Fin 6) :
    (X i ^ 4 : MvPolynomial (Fin 6) K) ∈ Ideal.span (Set.range fun j => pderiv j (F5 K)) := by
  have hmem : pderiv i (F5 K) ∈ Ideal.span (Set.range fun j => pderiv j (F5 K)) :=
    Ideal.subset_span ⟨i, rfl⟩
  have h1 : (C (5⁻¹ : K) : MvPolynomial (Fin 6) K) * 5 = 1 := by
    rw [show (5 : MvPolynomial (Fin 6) K) = C 5 from (map_ofNat C 5).symm, ← map_mul,
      inv_mul_cancel₀ h5, map_one]
  have h2 : (X i ^ 4 : MvPolynomial (Fin 6) K) = C (5⁻¹ : K) * pderiv i (F5 K) := by
    rw [pderiv_F5, ← mul_assoc, h1, one_mul]
  rw [h2]
  exact Ideal.mul_mem_left _ _ hmem

/-- All exponent vectors of degree-4 monomials in six variables: `C(9,5) = 126`. -/
theorem deg4_monomial_count : (Finset.Nat.antidiagonalTuple 6 4).card = 126 := by
  decide +kernel

/-- Degree-4 monomials in six variables with every exponent `≤ 3`: exactly `120`. -/
theorem jacobian_ring_deg4_count :
    ((Finset.Nat.antidiagonalTuple 6 4).filter (fun e => ∀ i, e i ≤ 3)).card = 120 := by
  decide +kernel

end LocalHodge.FermatQuintic
