/-
Copyright (c) 2026 the Omega Institute and Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.MatrixStrongConcavity

/-!
# Posterior variance under permutations of the unselected labels

The diagonal case of Lemma 11 controls the squared distance of each posterior from the
extremal vector at the mean error. Adapted from the author's Lean companion to arXiv:2611.30220v1.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_30220.PosteriorStability

open Representations ClassicalCurve StrongConcavity
open scoped BigOperators

/-- For n=m+2 labels, the distinguished label receives 1-e and
each remaining label receives e/(n-1). -/
@[expose] def target {X : Type*} [DecidableEq X] (m : ℕ) (i : X) (e : ℝ) (x : X) : ℝ :=
  if x = i then 1 - e else e / (m + 1 : ℕ)

private theorem extremal_mean {Y : Type*} [Fintype Y] (m : ℕ)
    (q err : Y → ℝ) (hs : ∑ y, q y = 1) :
    ∑ y, q y • extremalVector m (err y) = extremalVector m (∑ y, q y * err y) := by
  funext i
  cases i with
  | none => simp [extremalVector, Finset.sum_apply, mul_sub, Finset.sum_sub_distrib, hs]
  | some i => simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, extremalVector,
      ← mul_div_assoc, ← Finset.sum_div]

/-- Weighted posterior variance on a finite alphabet. The choice of label
may depend on the outcome, and need not have a unique maximum. -/
theorem classical_posterior_stability {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    (m : ℕ) (hn : Fintype.card X = m + 2) (q : Y → ℝ) (hq : ∀ y, 0 ≤ q y)
    (hs : ∑ y, q y = 1) (b : Y → X → ℝ) (hb : ∀ y, b y ∈ Set.range (simplexCoordinates X))
    (selected : Y → X) (e : ℝ) (he : ∑ y, q y * (1 - b y (selected y)) = e) :
    mu (Fintype.card X) / 2 * (∑ y, q y * energy (b y - target m (selected y) e)) ≤
      phi m e - ∑ y, q y * classicalSubentropy (b y) := by
  let D := Option (Fin (m + 1))
  let a : D ≃ X := Fintype.equivOfCardEq (by simp [D, hn, Nat.add_assoc])
  let align (y : Y) := a.trans (Equiv.swap (a none) (selected y))
  have hi (y : Y) : align y none = selected y := by simp [align]
  let perm (y : Y) (j : Fin (m + 1)) := (tailShift m j).trans (align y)
  let P (z : Y × Fin (m + 1)) := b z.1 ∘ perm z.1 z.2
  let c := ((m + 1 : ℕ) : ℝ)⁻¹
  let w (z : Y × Fin (m + 1)) := q z.1 * c
  have hc : (∑ _j : Fin (m + 1), c) = 1 := by
    simp only [c, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)
  have sumW (f : Y → ℝ) :
      ∑ z : Y × Fin (m + 1), w z * f z.1 = ∑ y, q y * f y := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro y _
    change (∑ j : Fin (m + 1), q y * c * f y) = q y * f y
    rw [← Finset.sum_mul, ← Finset.mul_sum, hc, mul_one]
  have hw : ∑ z, w z = 1 := by
    simpa only [mul_one] using (sumW (fun _ ↦ 1)).trans (by simpa only [mul_one] using hs)
  have hp (z : Y × Fin (m + 1)) : P z ∈ Set.range (simplexCoordinates D) :=
    simplex_reindex _ (hb z.1) (perm z.1 z.2)
  have havg (y : Y) : ∑ j : Fin (m + 1), c • P (y, j) =
      extremalVector m (1 - b y (selected y)) := by
    have h := average_tail_shifts m (b y ∘ align y) (simplex_reindex _ (hb y) (align y))
    change (∑ j : Fin (m + 1), c • ((b y ∘ align y) ∘ tailShift m j)) = _
    simpa only [Function.comp_apply, hi, c] using h
  have hmean : ∑ z, w z • P z = extremalVector m e := by
    rw [Fintype.sum_prod_type]
    calc _ = ∑ y, q y • extremalVector m (1 - b y (selected y)) := by
           apply Finset.sum_congr rfl
           intro y _
           rw [← havg, Finset.smul_sum]
           simp only [w, smul_smul]
         _ = _ := (extremal_mean m q _ hs).trans (congrArg (extremalVector m) he)
  have pull (y : Y) (j : Fin (m + 1)) :
      target m (selected y) e ∘ perm y j = extremalVector m e := by
    have hnone : perm y j none = selected y := by simp [perm, tailShift, hi]
    funext i
    cases i with
    | none => simp [Function.comp_apply, target, hnone, extremalVector]
    | some i =>
      have hne : perm y j (some i) ≠ selected y := fun h ↦
        Option.some_ne_none i ((perm y j).injective (h.trans hnone.symm))
      simp [Function.comp_apply, target, hne, extremalVector]
  have hvar (z : Y × Fin (m + 1)) :
      energy (P z - extremalVector m e) = energy (b z.1 - target m (selected z.1) e) := by
    rw [← pull z.1 z.2]
    exact Equiv.sum_comp (perm z.1 z.2) (fun x ↦ (b z.1 x - target m (selected z.1) e x) ^ 2)
  have hQ (z : Y × Fin (m + 1)) : classicalSubentropy (P z) = classicalSubentropy (b z.1) :=
    classical_subentropy_reindex _ (perm z.1 z.2)
  have hd : Fintype.card D = Fintype.card X := Fintype.card_congr a
  have hd₂ : 2 ≤ Fintype.card D := by omega
  have hwpos (z : Y × Fin (m + 1)) : 0 ≤ w z := mul_nonneg (hq z.1) (by dsimp [c]; positivity)
  have h := posterior_strong_concavity hd₂ w hwpos hw P hp
  dsimp only at h
  rw [hmean] at h
  simp_rw [hvar, hQ] at h
  rw [sumW (fun y ↦ energy (b y - target m (selected y) e)),
    sumW (fun y ↦ classicalSubentropy (b y)), hd] at h
  exact h


end Papers.arxiv_2611_30220.PosteriorStability
