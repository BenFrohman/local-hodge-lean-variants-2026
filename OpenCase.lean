/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

/-!
# OpenCase

The proposition `ExtraRational22` is kept here exactly as it was stated in the earlier skeleton
(`historical/OpenCase.unsolved-skeleton.lean.txt`): the structure `Fourfold` and the definition
`ExtraRational22` are unchanged, character for character.

The earlier skeleton tried to prove `ExtraRational22` and left the hole `?z_of` open. That hole
can never be filled: this module proves `¬ ExtraRational22` (`not_extraRational22`).

Reason. `Fourfold` is an abstract record. `Cycle` and `Class` are arbitrary types, `cl` is an
arbitrary function, and `isHodge22` and `isExtra` are arbitrary predicates. Nothing ties them to
a complex projective fourfold, to rational cohomology `H⁴(X, ℚ)`, to the Hodge decomposition, to
algebraic cycles, or to a cycle class map. So the record admits the instance
`emptyCycleFourfold`, which has no cycles at all and one extra class, and for that instance the
conclusion `∃ z, X.cl z = γ` is false.

What this does NOT say. It says nothing about the geometric question the skeleton was meant to
encode, namely whether every rational Hodge class of type (2,2) on a smooth complex projective
fourfold that is not a multiple of `h²` is algebraic. That question is a case of the Hodge
conjecture for codimension-2 cycles on fourfolds and is OPEN in general. It is not stated in this
repository: stating it faithfully needs singular (or de Rham) cohomology of a complex projective
variety with its Hodge decomposition, Chow groups of algebraic cycles, and the cycle class map,
none of which exist in Mathlib. No theorem in this repository claims that question either way.
-/

namespace OpenCase

structure Fourfold where
  Cycle : Type
  Class : Type
  cl : Cycle → Class
  h2 : Class
  isHodge22 : Class → Prop
  isExtra : Class → Prop
  extra_not_h2 : ∀ γ, isExtra γ → γ ≠ h2
  extra_is_hodge : ∀ γ, isExtra γ → isHodge22 γ

/-- Every extra rational (2,2)-class is algebraic.

Status: this proposition, as encoded here, is FALSE; see `not_extraRational22`. It is kept
unchanged so that the refutation is about exactly the statement of the earlier skeleton. -/
def ExtraRational22 : Prop :=
  ∀ X : Fourfold,
    ∀ γ : X.Class,
      X.isExtra γ →
        ∃ z : X.Cycle, X.cl z = γ

/-- A `Fourfold` record with no cycles (`Cycle := Empty`), classes `Bool`, `h2 := false`,
and the single extra class `true`, which is declared Hodge of type (2,2). -/
def emptyCycleFourfold : Fourfold where
  Cycle := Empty
  Class := Bool
  cl := Empty.elim
  h2 := false
  isHodge22 := fun _ => True
  isExtra := fun γ => γ = true
  extra_not_h2 := by
    intro γ hγ hh
    have h1 : γ = true := hγ
    have h2 : γ = false := hh
    rw [h1] at h2
    cases h2
  extra_is_hodge := fun _ _ => True.intro

/-- In `emptyCycleFourfold`, the class `true` is extra. -/
theorem emptyCycleFourfold_true_isExtra : emptyCycleFourfold.isExtra true :=
  (rfl : true = true)

/-- In `emptyCycleFourfold`, no cycle maps to the extra class `true` (there are no cycles). -/
theorem emptyCycleFourfold_true_not_algebraic :
    ¬ ∃ z : emptyCycleFourfold.Cycle, emptyCycleFourfold.cl z = true := by
  intro h
  obtain ⟨z, _⟩ := h
  exact Empty.elim z

/-- The proposition `ExtraRational22`, exactly as stated in the skeleton, is false.
Hence the hole `?z_of` of the earlier skeleton cannot be filled by any proof. -/
theorem not_extraRational22 : ¬ ExtraRational22 := by
  intro h
  exact emptyCycleFourfold_true_not_algebraic
    (h emptyCycleFourfold true emptyCycleFourfold_true_isExtra)

end OpenCase
