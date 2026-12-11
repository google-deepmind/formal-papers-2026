module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Lü and Yu Wang, "From Continuous to
   Fully Discrete Carleman Estimates: A Transfer Principle for Parabolic Schemes",
   arXiv:2610.02983v2, https://arxiv.org/abs/2610.02983v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Copyright (c) 2026 Yu Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yu Wang
-/

public import Papers.arxiv_2610_02983.Spatial.StretchedCartesianSteps
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Opposite orderings of a Kuhn star exchange the two transverse cell widths.
Their average cancels the terms of first order in the relative step contrasts. -/
public noncomputable section

open Finset
namespace Papers.arxiv_2610_02983.StretchedCartesian

private theorem paired_step (P Q x A t : ℝ) (hA : 1 ≤ A)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hx : |x| ≤ t)
    (hS : |(P + Q) / 2 - 1| ≤ A * t ^ 2) (hD : |(P - Q) / 2| ≤ A * t) :
    |((1+x)*P+(1-x)*Q)/2-1| ≤ (3*A)*t^2 ∧
    |((1+x)*P-(1-x)*Q)/2| ≤ (3*A)*t := by
  have hA' : 0 ≤ A := zero_le_one.trans hA
  have hmean : |(P+Q)/2| ≤ 1+A*t^2 := by
    calc
      _ = |1+((P+Q)/2-1)| := by ring_nf
      _ ≤ |(1:ℝ)|+|(P+Q)/2-1| := abs_add_le _ _
      _ ≤ _ := by simpa using add_le_add_left hS 1
  constructor
  · calc
      _ = |((P+Q)/2-1)+x*((P-Q)/2)| := by ring_nf
      _ ≤ |(P+Q)/2-1|+|x| * |(P-Q)/2| := by
        simpa only [abs_mul] using abs_add_le ((P+Q)/2-1) (x*((P-Q)/2))
      _ ≤ A*t^2+t*(A*t) := add_le_add hS (mul_le_mul hx hD (abs_nonneg _) ht)
      _ ≤ _ := by nlinarith only [mul_nonneg hA' (sq_nonneg t)]
  · have ht2 : t^2 ≤ 1 := by nlinarith only [mul_self_le_mul_self ht ht1]
    have hlinear := (mul_le_mul_of_nonneg_left ht2 hA')
    have hprod := mul_le_mul_of_nonneg_left (add_le_add_left hlinear 1) ht
    calc
      _ = |(P-Q)/2+x*((P+Q)/2)| := by ring_nf
      _ ≤ |(P-Q)/2|+|x| * |(P+Q)/2| := by
        simpa only [abs_mul] using abs_add_le ((P-Q)/2) (x*((P+Q)/2))
      _ ≤ A*t+t*(1+A*t^2) := add_le_add hD (mul_le_mul hx hmean (abs_nonneg _) ht)
      _ ≤ _ := by nlinarith only [hprod, mul_le_mul_of_nonneg_right hA ht]

/-- The relative defect of two opposite products is quadratic for any finite set of axes. -/
theorem opposite_width_products {ι : Type*} (s : Finset ι) (u : ι → ℝ) {t : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hu : ∀ i ∈ s, |u i| ≤ t) :
    |((∏ i ∈ s, (1+u i))+(∏ i ∈ s, (1-u i)))/2-1| ≤ 3^s.card*t^2 := by
  classical
  suffices h : ∀ r : Finset ι, (∀ i ∈ r, |u i| ≤ t) →
      |((∏ i ∈ r, (1+u i))+(∏ i ∈ r, (1-u i)))/2-1| ≤ 3^r.card*t^2 ∧
      |((∏ i ∈ r, (1+u i))-(∏ i ∈ r, (1-u i)))/2| ≤ 3^r.card*t by
    exact (h s hu).1
  intro r
  induction r using Finset.induction_on with
  | empty => intro _; simpa using And.intro (sq_nonneg t) ht
  | @insert i r hi ih =>
    intro hr
    obtain ⟨hS, hD⟩ := ih (fun j hj ↦ hr j (mem_insert_of_mem hj))
    simpa only [prod_insert hi, card_insert_of_notMem hi, pow_succ',
      Nat.cast_ofNat] using
      paired_step _ _ (u i) (3^r.card) t (one_le_pow₀ (by norm_num)) ht ht1
        (hr i (mem_insert_self i r)) hS hD

/-- A transverse width in a Kuhn simplex is the left width when its axis
precedes the longitudinal axis, and the right width when it follows. -/
@[expose] def transverseWidthProduct {d : ℕ} (r : Fin d) (u : Fin d → ℝ)
    (p : Equiv.Perm (Fin d)) : ℝ :=
  ∏ j ∈ univ.erase r, (1 + if p j < p r then -u j else u j)

/-- Averaging the transverse width products over all axis orders cancels their
linear variation, in any dimension. The widths are divided by their adjacent averages. -/
theorem kuhn_transverse_average {d : ℕ} (r : Fin d) (u : Fin d → ℝ) {t : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hu : ∀ j ≠ r, |u j| ≤ t) :
    |(∑ p : Equiv.Perm (Fin d), transverseWidthProduct r u p) /
        (Fintype.card (Equiv.Perm (Fin d)) : ℝ) - 1| ≤ 3^(univ.erase r).card*t^2 := by
  classical
  let rev (p : Equiv.Perm (Fin d)) := p.trans Fin.revPerm
  have hinv : Function.Involutive rev := fun p ↦ Equiv.ext fun j ↦ Fin.rev_rev (p j)
  let swap := hinv.toPerm rev
  let W := transverseWidthProduct r u
  let n : ℝ := Fintype.card (Equiv.Perm (Fin d))
  have hn : 0 < n := by
    dsimp only [n]
    exact_mod_cast (Fintype.card_pos (α := Equiv.Perm (Fin d)))
  have pair (p : Equiv.Perm (Fin d)) : |(W p + W (rev p))/2 - 1| ≤ 3^(univ.erase r).card*t^2 := by
    let v (j : Fin d) := if p j < p r then -u j else u j
    have hv (j : Fin d) (hj : j ∈ univ.erase r) : |v j| ≤ t := by
      dsimp only [v]; split <;> simpa using hu j (mem_erase.mp hj).1
    have hrev : W (rev p) = ∏ j ∈ univ.erase r, (1-v j) := by
      apply prod_congr rfl
      intro j hj
      have hne : p j ≠ p r := fun h ↦ (mem_erase.mp hj).1 (p.injective h)
      change (1 + if (p j).rev < (p r).rev then -u j else u j) = 1-v j
      rcases lt_or_gt_of_ne hne with h | h
      · simp [v, Fin.rev_lt_rev, h, h.not_gt]
      · simp [v, Fin.rev_lt_rev, h, h.not_gt, sub_eq_add_neg]
    rw [hrev]
    exact opposite_width_products (univ.erase r) v ht ht1 hv
  have hsum : (∑ p, W (rev p)) = ∑ p, W p :=
    Fintype.sum_equiv swap _ _ fun _ ↦ rfl
  let D (p : Equiv.Perm (Fin d)) := (W p + W (rev p))/2 - 1
  have hid : ∑ p, D p = (∑ p, W p)-n := by
    simp only [D, div_eq_mul_inv, sum_sub_distrib, ← sum_mul, sum_add_distrib, hsum, sum_const,
      card_univ, nsmul_eq_mul, mul_one, n]
    ring
  change |(∑ p, W p)/n-1| ≤ _
  rw [show (∑ p, W p)/n-1 = (∑ p, D p)/n by rw [hid]; field_simp, abs_div, abs_of_pos hn]
  apply (div_le_iff₀ hn).2
  calc
    _ ≤ ∑ p, |D p| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p : Equiv.Perm (Fin d), 3^(univ.erase r).card*t^2 := sum_le_sum fun p _ ↦ pair p
    _ = _ := by simp [n, mul_comm]

/-- The combinatorial Kuhn edge coefficient sums the incident transverse products
over the axis permutations, then divides by the length of the edge. -/
@[expose] def kuhnEdgeCoefficient {d : ℕ} (r : Fin d) (left right : Fin d → ℝ)
    (length : ℝ) : ℝ :=
  ((∑ p : Equiv.Perm (Fin d), ∏ j ∈ univ.erase r,
    (if p j < p r then left j else right j)) / Fintype.card (Equiv.Perm (Fin d))) / length

/-- The conservative difference stencil uses the averaged transverse widths. -/
@[expose] def conservativeEdgeCoefficient {d : ℕ} (r : Fin d) (left right : Fin d → ℝ)
    (length : ℝ) : ℝ :=
  (∏ j ∈ univ.erase r, ((left j + right j)/2)) / length

/-- On a complete transverse star the stiffness difference is at most a quadratic
relative contrast times the conservative edge coefficient, uniformly in the number of cells. -/
theorem edge_coefficient_defect {d : ℕ} (r : Fin d) (left right : Fin d → ℝ)
    {length t : ℝ} (hs : 0 < length) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hl : ∀ j ≠ r, 0 < left j) (hr : ∀ j ≠ r, 0 < right j)
    (hgap : ∀ j ≠ r, |right j - left j| / (right j + left j) ≤ t) :
    |kuhnEdgeCoefficient r left right length - conservativeEdgeCoefficient r left right length| ≤
      3^(univ.erase r).card*t^2*conservativeEdgeCoefficient r left right length := by
  classical
  let s := univ.erase r
  let A (j : Fin d) := (left j + right j)/2
  let u (j : Fin d) := (right j-left j)/(right j+left j)
  let M := ∏ j ∈ s, A j
  have hM : 0 ≤ M := prod_nonneg fun j hj ↦
    div_nonneg (add_nonneg (hl j (mem_erase.mp hj).1).le (hr j (mem_erase.mp hj).1).le)
      (by norm_num)
  have hlocal (p : Equiv.Perm (Fin d)) :
      (∏ j ∈ s, (if p j < p r then left j else right j)) =
      M * transverseWidthProduct r u p := by
    rw [transverseWidthProduct, ← prod_mul_distrib]
    apply prod_congr rfl
    intro j hj
    have hne := (add_pos (hr j (mem_erase.mp hj).1) (hl j (mem_erase.mp hj).1)).ne'
    dsimp only [A, u]
    split <;> field_simp <;> ring
  have hu (j : Fin d) (hj : j ≠ r) : |u j| ≤ t := by
    dsimp only [u]
    rw [abs_div, abs_of_pos (add_pos (hr j hj) (hl j hj))]
    exact hgap j hj
  let B := (∑ p : Equiv.Perm (Fin d), transverseWidthProduct r u p) /
    (Fintype.card (Equiv.Perm (Fin d)) : ℝ)
  have he : kuhnEdgeCoefficient r left right length = B*(M/length) := by
    change (∑ p : Equiv.Perm (Fin d), ∏ j ∈ s, (if p j < p r then left j else right j)) /
      (Fintype.card (Equiv.Perm (Fin d)) : ℝ) / length = B*(M/length)
    simp_rw [hlocal]
    rw [← mul_sum]
    dsimp only [B]
    ring
  change |kuhnEdgeCoefficient r left right length-M/length| ≤ _*(M/length)
  calc
    _ = |(B-1)*(M/length)| := congrArg abs (by rw [he]; ring)
    _ = |B-1| * (M/length) := by rw [abs_mul, abs_of_nonneg (div_nonneg hM hs.le)]
    _ ≤ _ := mul_le_mul_of_nonneg_right (kuhn_transverse_average r u ht ht1 hu)
        (div_nonneg hM hs.le)

/-- A fixed family of C² charts fixes the quadratic relative edge-coefficient defect
before the mesh, the edge, and the node indices are chosen. The transverse star is complete. -/
theorem chart_edge_coefficient_bound {d : ℕ} (F : Fin d → ℝ → ℝ) {c : ℝ} (hc : 0 < c)
    (hC : ∀ j, ContDiffOn ℝ 2 (F j) (Set.Icc 0 1))
    (hlow : ∀ j x, x ∈ Set.Ioo 0 1 → c ≤ deriv (F j) x) :
    ∃ C ≥ (0:ℝ), ∀ (r : Fin d) (N k : Fin d → ℕ), k r < N r →
      (∀ j ≠ r, k j+2 ≤ N j) →
      ∀ h : ℝ, (∀ j, step (F j) (N j) (k j) ≤ h) →
      let left := fun j => step (F j) (N j) (k j)
      let right := fun j => step (F j) (N j) (k j+1)
      |kuhnEdgeCoefficient r left right (left r) - conservativeEdgeCoefficient r left right
        (left r)| ≤ C*h^2*conservativeEdgeCoefficient r left right (left r) := by
  classical
  choose K hK hg using fun j ↦ adjacent_step_relative (hC j) hc (hlow j)
  let B := ∑ j, K j
  have hB : 0 ≤ B := sum_nonneg fun j _ ↦ hK j
  refine ⟨3^d*B^2, by positivity, ?_⟩
  intro r N k hNr hN h hmax left right
  have hpos (j : Fin d) (i : ℕ) (hi : i < N j) : 0 < step (F j) (N j) i := by
    have hn : (0:ℝ) < N j := by exact_mod_cast (by omega : 0 < N j)
    exact (div_pos hc hn).trans_le (step_lower (hC j) (hlow j) hi)
  have hL (j : Fin d) : 0 < left j := by
    by_cases h : j = r
    · subst j; exact hpos r _ hNr
    · exact hpos j _ (by have := hN j h; omega)
  have hR (j : Fin d) (hj : j ≠ r) : 0 < right j := hpos j _ (by have := hN j hj; omega)
  have hh : 0 ≤ h := (hL r).le.trans (hmax r)
  let t := min 1 (B*h)
  have ht : 0 ≤ t := le_min zero_le_one (mul_nonneg hB hh)
  have hgap (j : Fin d) (hj : j ≠ r) : |right j-left j|/(right j+left j) ≤ t := by
    refine le_min ((div_le_one (add_pos (hR j hj) (hL j))).2 (abs_le.mpr ⟨?_, ?_⟩)) ?_
    · linarith only [hR j hj]
    · linarith only [hL j]
    · have hsum : K j ≤ B := single_le_sum (fun i _ ↦ hK i) (mem_univ j)
      exact (hg j (N j) (k j) (hN j hj) h (hmax j)).trans (mul_le_mul_of_nonneg_right hsum hh)
  have hbound := edge_coefficient_defect r left right (hL r) ht (min_le_left _ _)
    (fun j _ ↦ hL j) hR hgap
  have hmass : 0 ≤ conservativeEdgeCoefficient r left right (left r) :=
    div_nonneg (prod_nonneg fun j hj ↦ div_nonneg (add_nonneg (hL j).le
      (hR j (mem_erase.mp hj).1).le) (by norm_num))
      (hL r).le
  apply hbound.trans
  apply mul_le_mul_of_nonneg_right _ hmass
  have hcard : (univ.erase r).card ≤ d := (card_le_card (erase_subset r univ)).trans_eq (by simp)
  have hpow : (3:ℝ)^(univ.erase r).card ≤ 3^d := pow_le_pow_right₀ (by norm_num) hcard
  have hsquare : t^2 ≤ (B*h)^2 := by
    simpa only [sq] using mul_self_le_mul_self ht (min_le_right 1 (B*h))
  calc
    _ ≤ 3^d*(B*h)^2 := mul_le_mul hpow hsquare (sq_nonneg _) (by positivity)
    _ = _ := by ring

end Papers.arxiv_2610_02983.StretchedCartesian
