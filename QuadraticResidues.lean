/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib

/-!
# QuadraticResidues

Three statements from Mathlib collected for local use: multiplicativity of the Legendre symbol,
quadratic reciprocity, and Jacobi reciprocity. No axioms are declared. (An earlier version of
this file declared `axiom polya_vinogradov`; the Pólya–Vinogradov inequality is not in Mathlib
and is not stated here.)
-/

namespace QuadraticResidues

theorem legendre_mul {p : ℕ} [Fact p.Prime] (a b : ℤ) :
    legendreSym p (a * b) = legendreSym p a * legendreSym p b :=
  legendreSym.mul p a b

theorem reciprocity {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : p ≠ 2) (hq : q ≠ 2) (hpq : p ≠ q) :
    legendreSym q p * legendreSym p q = (-1) ^ (p / 2 * (q / 2)) :=
  legendreSym.quadratic_reciprocity hp hq hpq

theorem jacobi_reciprocity {a b : ℕ} (ha : Odd a) (hb : Odd b) :
    jacobiSym a b = (-1) ^ (a / 2 * (b / 2)) * jacobiSym b a :=
  jacobiSym.quadratic_reciprocity ha hb

end QuadraticResidues
