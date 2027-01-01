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

public import Papers.HeineShephard.Approximation.CoefficientSize

/-!
# Height of the generated rational systems

The comparison graph stores sparse lists of monomials. Terms can repeat.
Consequently subtraction of two expressions only changes the signs of the
coefficients of the second, and summation never increases the height.
-/

@[expose] public section

namespace Papers.HeineShephard.Approximation.Program

open VolumePolynomials CoeffSpace Finset

variable {B : ℕ} {V ι : Type}

/-- Every stored coefficient of a sparse expression has height at most B. -/
def SmallExpr (B : ℕ) (a : Expr V) : Prop := ∀ t ∈ a, Small B t.1

/-- Both sides of every row use coefficients of bounded height. -/
def SmallRows (B : ℕ) (A : Rows V) : Prop :=
  ∀ r ∈ A, SmallExpr B r.2.1 ∧ SmallExpr B r.2.2

theorem small_add (a b : Expr V) :
    SmallExpr B (Expr.add a b) ↔ SmallExpr B a ∧ SmallExpr B b := by
  simp only [SmallExpr, Expr.add, List.forall_mem_append]

theorem small_scale_neg (a : Expr V) :
    SmallExpr B (Expr.scale (-1) a) ↔ SmallExpr B a := by
  simp only [SmallExpr, Expr.scale, List.forall_mem_map, neg_one_mul]
  exact ⟨fun h t ht => by simpa using (h t ht).neg, fun h t ht => (h t ht).neg⟩

theorem small_sub (a b : Expr V) :
    SmallExpr B (Expr.sub a b) ↔ SmallExpr B a ∧ SmallExpr B b := by
  rw [Expr.sub, small_add, small_scale_neg]

theorem small_total (L : Listing ι) (f : ι → Expr V) :
    SmallExpr B (Expr.total L f) ↔ ∀ i, SmallExpr B (f i) := by
  constructor
  · intro h i t ht
    exact h t (List.mem_flatMap.mpr ⟨i, L.includes i, ht⟩)
  intro h t ht
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp ht
  exact h i t hi

theorem small_scale_total (q : ℚ) (L : Listing ι) (f : ι → Expr V) :
    SmallExpr B (Expr.scale q (Expr.total L f)) ↔ ∀ i, SmallExpr B (Expr.scale q (f i)) := by
  have he : Expr.scale q (Expr.total L f) =
      Expr.total L (fun i => Expr.scale q (f i)) := by
    simp [Expr.scale, Expr.total, List.map_flatMap]
  rw [he, small_total]

theorem small_both (A C : Rows V) :
    SmallRows B (Rows.both A C) ↔ SmallRows B A ∧ SmallRows B C := by
  simp only [SmallRows, Rows.both, List.forall_mem_append]

theorem small_equal (a b : Expr V) :
    SmallRows B (Rows.equal a b) ↔ SmallExpr B a ∧ SmallExpr B b := by
  simp [SmallRows, Rows.equal]

theorem small_le (a b : Expr V) :
    SmallRows B (Rows.le a b) ↔ SmallExpr B a ∧ SmallExpr B b := by
  simp [SmallRows, Rows.le]

theorem small_bound (a b : Expr V) :
    SmallRows B (Rows.bound a b) ↔ SmallExpr B a ∧ SmallExpr B b := by
  simp [Rows.bound, small_both, small_le, small_scale_neg]

theorem small_all (L : Listing ι) (f : ι → Rows V) :
    SmallRows B (Rows.all L f) ↔ ∀ i, SmallRows B (f i) := by
  constructor
  · intro h i r hr
    exact h r (List.mem_flatMap.mpr ⟨i, L.includes i, hr⟩)
  intro h r hr
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hr
  exact h i r hi

end Papers.HeineShephard.Approximation.Program
