/-
Copyright (c) 2026 Benjamin Stanley Frohman. Released under Apache 2.0 license.
Authors: Benjamin Stanley Frohman
-/

import OpenCase
import NewHost
import CubicFourfoldHodge

/-!
# LocalHodge.Semantics

Semantics lock (Truth Gate) for the kernel-proved statements of Sections 1 to 4 of the paper,
version 1.0.2:

* `paper/Local_Hodge_Lean_Variants_and_Skeletons.tex`, sha256
  `d591ae4496961929ebd95ceae4b02e74007f9a0833aac57a653ffd753432d17e`;
* `paper/Local_Hodge_Lean_Variants_and_Skeletons.pdf`, sha256
  `ab59bb879b96caaa046369cc54119fd48f45857c7c34e4ed121c4611190d46b1`.

STATUS: APPROVED by Benjamin Stanley Frohman (chat 2026-12-02 03:15 CT: "Yes approve for your
entire plan"); see `truth-gate.lock.json`. `paper_claim` is written from the English of the paper
with its own copy of the record of Section 1 (`PFourfold`) and of `F₅` (`PF5`); it never mentions
`formal_claim`. Not locked (the paper marks them as cited or not formalized):
`h^{3,1}_prim(V(F₅)) = 120`, the basis of the Jacobian ring, the Jacobian criterion, Zucker's
theorem, and any case of the Hodge conjecture.
-/

namespace LocalHodge.Semantics

open MvPolynomial

/-- What the Lean development proves: the statements of `OpenCase.not_extraRational22`,
`pderiv_F5`, `partials_vanish_only_at_zero`, `smooth`, `euler`, `X_pow_four_mem_jacobianIdeal`,
`deg4_monomial_count`, `jacobian_ring_deg4_count`, `hodge_of_inputs` and `surj_needed`. -/
def formal_claim : Prop :=
  ¬ OpenCase.ExtraRational22 ∧
  (∀ (R : Type) [CommRing R] (i : Fin 6),
    pderiv i (FermatQuintic.F5 R) = 5 * X i ^ 4) ∧
  (∀ (K : Type) [Field K], (5 : K) ≠ 0 → ∀ a : Fin 6 → K,
    (∀ i, eval a (pderiv i (FermatQuintic.F5 K)) = 0) → a = 0) ∧
  (∀ (K : Type) [Field K], (5 : K) ≠ 0 → ∀ a : Fin 6 → K, a ≠ 0 →
    ∃ i, eval a (pderiv i (FermatQuintic.F5 K)) ≠ 0) ∧
  (∀ (R : Type) [CommRing R],
    ∑ i : Fin 6, X i * pderiv i (FermatQuintic.F5 R) = 5 * FermatQuintic.F5 R) ∧
  (∀ (K : Type) [Field K], (5 : K) ≠ 0 → ∀ i : Fin 6,
    (X i ^ 4 : MvPolynomial (Fin 6) K) ∈
      Ideal.span (Set.range fun j => pderiv j (FermatQuintic.F5 K))) ∧
  (Finset.Nat.antidiagonalTuple 6 4).card = 126 ∧
  ((Finset.Nat.antidiagonalTuple 6 4).filter (fun e => ∀ i, e i ≤ 3)).card = 120 ∧
  (∀ (V W : Type) [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (Z : CubicFourfold.ZuckerInputs V W), Z.hodgeX ⊆ Z.algX) ∧
  (∃ (hodgeX : Set ℚ) (algX : Submodule ℚ ℚ) (hodgeF : Set ℚ) (algF : Submodule ℚ ℚ)
    (β : ℚ →ₗ[ℚ] ℚ), hodgeF ⊆ algF ∧ (∀ w ∈ algF, β w ∈ algX) ∧ ¬ hodgeX ⊆ algX)

/-- Section 1: "an abstract record `Fourfold` (types `Cycle`, `Class`, a map `cl`, a class `h2`,
predicates `isHodge22`, `isExtra`, and two proof fields: every extra class differs from `h2`, and
every extra class satisfies `isHodge22`)". -/
structure PFourfold where
  Cycle : Type
  Class : Type
  cl : Cycle → Class
  h2 : Class
  isHodge22 : Class → Prop
  isExtra : Class → Prop
  extra_ne_h2 : ∀ γ, isExtra γ → γ ≠ h2
  extra_hodge22 : ∀ γ, isExtra γ → isHodge22 γ

/-- Section 1: "`ExtraRational22` : ∀ X, ∀ γ, isExtra(γ) ⇒ ∃ z, cl(z) = γ". -/
def PExtraRational22 : Prop :=
  ∀ X : PFourfold, ∀ γ : X.Class, X.isExtra γ → ∃ z : X.Cycle, X.cl z = γ

/-- Section 2: "`F₅ = ∑_{i=0}^5 x_i^5` in `R[x₀, …, x₅]`". -/
noncomputable def PF5 (R : Type) [CommRing R] : MvPolynomial (Fin 6) R :=
  ∑ i : Fin 6, X i ^ 5

/-- Paper statement, transcribed directly from the English.

Source: `paper/Local_Hodge_Lean_Variants_and_Skeletons.tex` (version 1.0.2),
sha256 `d591ae4496961929ebd95ceae4b02e74007f9a0833aac57a653ffd753432d17e`.

* Section 1: "Lean proves `not_extraRational22 : ¬ExtraRational22`".
* Section 2: "over any commutative ring `R`, … `∂ᵢF₅ = 5xᵢ⁴`. Over a field `K` with `5 ≠ 0`, the
  partials vanish simultaneously only at `0`, so every non-zero point has a non-vanishing
  partial".
* Section 3: "the Euler identity `∑ᵢ xᵢ ∂ᵢF₅ = 5F₅`, …, that each `xᵢ⁴` lies in the Jacobian
  ideal `(∂₀F₅, …, ∂₅F₅)` when `5` is invertible, and, by a kernel-checked enumeration, that there
  are `126` degree-`4` monomials in six variables and exactly `120` of them have every exponent at
  most `3`" (a degree-4 monomial in six variables is its exponent vector, a 6-tuple of naturals
  with sum 4).
* Section 4: "if every Hodge class of `V` is `β` of a Hodge class of `W`, every Hodge class of `W`
  is algebraic, and `β` maps algebraic classes to algebraic classes, then every Hodge class of `V`
  is algebraic. `surj_needed` shows the first hypothesis cannot be dropped" (Hodge classes are
  subsets, algebraic classes are subspaces, `V`, `W` are `ℚ`-vector spaces). -/
def paper_claim : Prop :=
  ¬ PExtraRational22 ∧
  (∀ (R : Type) [CommRing R] (i : Fin 6), pderiv i (PF5 R) = 5 * X i ^ 4) ∧
  (∀ (K : Type) [Field K], (5 : K) ≠ 0 → ∀ a : Fin 6 → K,
    (∀ i, eval a (pderiv i (PF5 K)) = 0) → a = 0) ∧
  (∀ (K : Type) [Field K], (5 : K) ≠ 0 → ∀ a : Fin 6 → K, a ≠ 0 →
    ∃ i, eval a (pderiv i (PF5 K)) ≠ 0) ∧
  (∀ (R : Type) [CommRing R], ∑ i : Fin 6, X i * pderiv i (PF5 R) = 5 * PF5 R) ∧
  (∀ (K : Type) [Field K], (5 : K) ≠ 0 → ∀ i : Fin 6,
    (X i ^ 4 : MvPolynomial (Fin 6) K) ∈ Ideal.span (Set.range fun j => pderiv j (PF5 K))) ∧
  (Finset.Nat.antidiagonalTuple 6 4).card = 126 ∧
  ((Finset.Nat.antidiagonalTuple 6 4).filter (fun e => ∀ i, e i ≤ 3)).card = 120 ∧
  (∀ (V W : Type) [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (hodgeX : Set V) (algX : Submodule ℚ V) (hodgeF : Set W) (algF : Submodule ℚ W)
    (β : W →ₗ[ℚ] V),
    (∀ v ∈ hodgeX, ∃ w ∈ hodgeF, β w = v) → hodgeF ⊆ algF → (∀ w ∈ algF, β w ∈ algX) →
      hodgeX ⊆ algX) ∧
  (∃ (hodgeX : Set ℚ) (algX : Submodule ℚ ℚ) (hodgeF : Set ℚ) (algF : Submodule ℚ ℚ)
    (β : ℚ →ₗ[ℚ] ℚ), hodgeF ⊆ algF ∧ (∀ w ∈ algF, β w ∈ algX) ∧ ¬ hodgeX ⊆ algX)

theorem formal_claim_holds : formal_claim := by
  refine ⟨OpenCase.not_extraRational22, ?_, ?_, ?_, ?_, ?_,
    FermatQuintic.deg4_monomial_count, FermatQuintic.jacobian_ring_deg4_count, ?_,
    CubicFourfold.surj_needed⟩
  · intro R _ i
    exact FermatQuintic.pderiv_F5 i
  · intro K _ h5 a h
    exact FermatQuintic.partials_vanish_only_at_zero h5 a h
  · intro K _ h5 a ha
    exact FermatQuintic.smooth h5 a ha
  · intro R _
    exact FermatQuintic.euler R
  · intro K _ h5 i
    exact FermatQuintic.X_pow_four_mem_jacobianIdeal h5 i
  · intro V W _ _ _ _ Z
    exact CubicFourfold.hodge_of_inputs Z

theorem PF5_eq (R : Type) [CommRing R] : PF5 R = FermatQuintic.F5 R := rfl

/-- The paper's record and the Lean record carry the same data, so the two propositions agree. -/
theorem extra_iff : PExtraRational22 ↔ OpenCase.ExtraRational22 := by
  constructor
  · intro h X γ hγ
    exact h ⟨X.Cycle, X.Class, X.cl, X.h2, X.isHodge22, X.isExtra, X.extra_not_h2,
      X.extra_is_hodge⟩ γ hγ
  · intro h X γ hγ
    exact h ⟨X.Cycle, X.Class, X.cl, X.h2, X.isHodge22, X.isExtra, X.extra_ne_h2,
      X.extra_hodge22⟩ γ hγ

theorem paper_of_formal (h : formal_claim) : paper_claim := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  refine ⟨fun hp => h1 (extra_iff.mp hp), h2, h3, h4, h5, h6, h7, h8, ?_, h10⟩
  intro V W _ _ _ _ hX aX hF aF β hs hl ha
  exact h9 V W ⟨hX, aX, hF, aF, β, hs, hl, ha⟩

theorem formal_of_paper (h : paper_claim) : formal_claim := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  refine ⟨fun he => h1 (extra_iff.mpr he), h2, h3, h4, h5, h6, h7, h8, ?_, h10⟩
  intro V W _ _ _ _ Z
  exact h9 V W Z.hodgeX Z.algX Z.hodgeF Z.algF Z.β Z.surj Z.lefschetz Z.alg_pres

/-- `formal_claim ↔ paper_claim`, by `paper_of_formal` and `formal_of_paper`. -/
theorem intended_correspondence : formal_claim ↔ paper_claim :=
  ⟨paper_of_formal, formal_of_paper⟩

theorem paper_claim_holds : paper_claim := paper_of_formal formal_claim_holds

end LocalHodge.Semantics
