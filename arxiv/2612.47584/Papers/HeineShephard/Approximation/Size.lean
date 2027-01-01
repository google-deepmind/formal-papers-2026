/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.HeineShephard.Approximation.Syntax

/-!
# Size of a sparse system of quadratic constraints

Charge one unit per equation or inequality and one per stored rational
monomial. Each charged monomial contains at most two variable occurrences.
The bound counts both sides of each row, including repeated terms.
-/

@[expose] public section

namespace Papers.HeineShephard.Approximation.Program

open VolumePolynomials CoeffSpace Finset

open Expr Rows

variable {V ι : Type}

/-- Total number of comparisons plus the total number of monomial records. -/
def cost (A : Rows V) : ℕ := (A.map fun r => 1 + r.2.1.length + r.2.2.length).sum

theorem cost_equal (a b : Expr V) : cost (equal a b) = 1 + a.length + b.length := by
  simp [cost, equal]

theorem cost_le (a b : Expr V) : cost (Rows.le a b) = 1 + a.length + b.length := by
  simp [cost, Rows.le]

theorem cost_both (A B : Rows V) : cost (both A B) = cost A + cost B := by
  simp [cost, both]

theorem cost_bound (a b : Expr V) : cost (bound a b) = 2 * (1 + a.length + b.length) := by
  simp [bound, cost_both, cost_le, Expr.scale, two_mul]

theorem cost_all [Fintype ι] (L : Listing ι) (f : ι → Rows V) :
    cost (all L f) = ∑ i, cost (f i) := by
  rw [← L.sum]
  unfold all
  generalize L.items = l
  induction l with
  | nil => simp [cost]
  | cons i l ih =>
    change cost (both (f i) (l.flatMap f)) = _
    rw [cost_both, ih, List.map_cons, List.sum_cons]

theorem length_sum [Fintype ι] (L : Listing ι) (f : ι → Expr V) :
    (total L f).length = ∑ i, (f i).length := by
  rw [total, List.length_flatMap, L.sum]

end Papers.HeineShephard.Approximation.Program
