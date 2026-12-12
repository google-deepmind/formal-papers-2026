module

/-
Copyright 2026 Chunyang Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Cslib.Probability.PMF
public import Papers.arxiv_2607_10119.Concentration
public import Papers.arxiv_2607_10119.PathStatistic
import Papers.arxiv_2607_10119.PathColoringExtend
import Papers.arxiv_2607_10119.PathVarianceAlgebra
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Concentration of the edge frequency at stationarity

The uniform path coloring extends by choosing uniformly from the colors other than its
terminal color. The covariance of the accumulated edge count with terminal color
membership obeys a one-dimensional recurrence with ratio at most one half in absolute value.
-/

namespace Papers.arxiv_2607_10119

public section

open SimpleGraph Cslib.Probability.PMF
open scoped BigOperators

variable {C : Type*} [DecidableEq C]

private noncomputable def colorBit (a x : C) : ℝ := if x = a then 1 else 0

private noncomputable def pairBit (a b x : C) : ℝ := colorBit a x + colorBit b x

private noncomputable def edgeBit (a b x y : C) : ℝ :=
  if ({x, y} : Finset C) = {a, b} then 1 else 0

private theorem edgeBit_eq_mul {a b x y : C} (hab : a ≠ b) (hxy : x ≠ y) :
    edgeBit a b x y = colorBit a x * colorBit b y + colorBit b x * colorBit a y := by
  have he : ({x, y} : Finset C) = {a, b} ↔ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
    constructor
    · intro h
      have hx : x ∈ ({a, b} : Finset C) := h ▸ Finset.mem_insert_self x {y}
      have hy : y ∈ ({a, b} : Finset C) :=
        h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton.mpr rfl)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact (hxy (hx.trans hy.symm)).elim
      · exact Or.inl ⟨hx, hy⟩
      · exact Or.inr ⟨hx, hy⟩
      · exact (hxy (hx.trans hy.symm)).elim
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rfl
      · exact Finset.pair_comm _ _
  simp only [edgeBit, he, colorBit]
  by_cases hxa : x = a <;> by_cases hxb : x = b <;>
    by_cases hya : y = a <;> by_cases hyb : y = b <;> simp_all

private theorem pairBit_nonneg (a b x : C) : 0 ≤ pairBit a b x := by
  simp only [pairBit, colorBit]
  positivity

private theorem pairBit_le_one {a b : C} (hab : a ≠ b) (x : C) : pairBit a b x ≤ 1 := by
  simp only [pairBit, colorBit]
  by_cases ha : x = a <;> by_cases hb : x = b <;> simp_all

private theorem edgeBit_sq (a b x y : C) : edgeBit a b x y ^ 2 = edgeBit a b x y := by
  simp only [edgeBit]
  split <;> norm_num

private theorem edgeBit_mul_pairBit (a b x y : C) (hab : a ≠ b) :
    edgeBit a b x y * pairBit a b y = edgeBit a b x y := by
  by_cases h : ({x, y} : Finset C) = {a, b}
  · have hy : y ∈ ({a, b} : Finset C) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton.mpr rfl)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> simp [edgeBit, h, pairBit, colorBit, hab, hab.symm]
  · simp [edgeBit, h]

private noncomputable def pathEdgeCount (a b : C) {n : ℕ}
    (σ : (pathGraph (n + 1)).Coloring C) : ℝ :=
  ∑ i : Fin n, edgeBit a b (σ i.castSucc) (σ i.succ)

private noncomputable def pathLastBit (a b : C) {n : ℕ}
    (σ : (pathGraph (n + 1)).Coloring C) : ℝ :=
  pairBit a b (σ (Fin.last n))

private theorem pathEdgeCount_append (a b : C) {n : ℕ} (σ : (pathGraph (n + 1)).Coloring C)
    (c : {c : C // c ≠ σ (Fin.last n)}) :
    pathEdgeCount a b (pathAppendColoring σ c) =
      pathEdgeCount a b σ + edgeBit a b (σ (Fin.last n)) c := by
  simp only [pathEdgeCount, Fin.sum_univ_castSucc, Fin.succ_last, pathAppendColoring_apply_last,
    pathAppendColoring_apply_castSucc]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [show i.castSucc.succ = i.succ.castSucc from Fin.ext rfl, pathAppendColoring_apply_castSucc]

private theorem pathFrequency_eq_pathEdgeCount (a b : C) (hab : a ≠ b) {n : ℕ}
    (σ : (pathGraph (n + 2)).Coloring C) :
    pathEdgeColorFrequency ⟨{a, b}, Finset.card_pair hab⟩ σ = pathEdgeCount a b σ / (n + 1) := by
  simp only [pathEdgeColorFrequency, pathEdgeCount, edgeBit, ← Subtype.val_inj, edgeColorPair_val]

variable [Fintype C]

private theorem sum_available_colorBit (x a : C) :
    (∑ c : {c : C // c ≠ x}, colorBit a c) = if x = a then 0 else 1 := by
  classical
  by_cases h : x = a
  · subst a
    simp [colorBit]
  · rw [ite_eq_right h, Finset.sum_eq_single ⟨a, Ne.symm h⟩]
    · simp [colorBit]
    · intro c _ hc
      have hca : c.val ≠ a := fun he ↦ hc (Subtype.ext he)
      simp [colorBit, hca]
    · simp

private theorem sum_available_pairBit (x a b : C) (hab : a ≠ b) :
    (∑ c : {c : C // c ≠ x}, pairBit a b c) = 2 - pairBit a b x := by
  simp only [pairBit, Finset.sum_add_distrib]
  rw [sum_available_colorBit x a, sum_available_colorBit x b]
  simp only [colorBit]
  by_cases ha : x = a <;> by_cases hb : x = b <;> simp_all <;> norm_num

private theorem sum_available_edgeBit (x a b : C) (hab : a ≠ b) :
    (∑ c : {c : C // c ≠ x}, edgeBit a b x c) = pairBit a b x := by
  simp_rw [show ∀ c : {c : C // c ≠ x},
    edgeBit a b x c = colorBit a x * colorBit b c + colorBit b x * colorBit a c from
    fun c ↦ edgeBit_eq_mul hab c.property.symm]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_available_colorBit x a, sum_available_colorBit x b]
  simp only [pairBit, colorBit]
  by_cases ha : x = a <;> by_cases hb : x = b <;> simp_all

private noncomputable def pathCovariance {n : ℕ} (μ : PMF ((pathGraph (n + 1)).Coloring C))
    (f g : (pathGraph (n + 1)).Coloring C → ℝ) : ℝ :=
  expectation μ (fun σ ↦ f σ * g σ) - expectation μ f * expectation μ g

private noncomputable def uniformPath (hq : 2 ≤ Fintype.card C) (n : ℕ) :
    PMF ((pathGraph (n + 1)).Coloring C) := by
  let : Nonempty ((pathGraph (n + 1)).Coloring C) := pathColoring_nonempty (n + 1) hq
  exact uniformOfFintype _

private theorem expectation_lastBit_bounds {a b : C} (hab : a ≠ b) {n : ℕ}
    (μ : PMF ((pathGraph (n + 1)).Coloring C)) :
    0 ≤ expectation μ (pathLastBit a b) ∧ expectation μ (pathLastBit a b) ≤ 1 := by
  constructor
  · rw [← expectation_const μ 0]
    exact expectation_mono μ (fun _ ↦ pairBit_nonneg _ _ _)
  · rw [← expectation_const μ 1]
    exact expectation_mono μ (fun _ ↦ pairBit_le_one hab _)

private theorem variance_pathEdgeCount_and_covariance (a b : C) (hab : a ≠ b)
    (hq : 3 ≤ Fintype.card C) (n : ℕ) :
    variance (uniformPath (by omega : 2 ≤ Fintype.card C) n) (pathEdgeCount a b) ≤ 3 * n ∧
      |pathCovariance (uniformPath (by omega : 2 ≤ Fintype.card C) n)
        (pathEdgeCount a b) (pathLastBit a b)| ≤ 2 := by
  let hq₂ : 2 ≤ Fintype.card C := by omega
  let r : ℝ := ((Fintype.card C - 1 : ℕ) : ℝ)
  have hr : 2 ≤ r := by dsimp [r]; exact_mod_cast (by omega : 2 ≤ Fintype.card C - 1)
  have hr₀ : 0 < r := by linarith
  induction n with
  | zero =>
    have hzero : pathEdgeCount a b (n := 0) = fun _ ↦ 0 := by
      funext σ
      simp [pathEdgeCount]
    simp [hzero, variance, pathCovariance, expectation_const]
  | succ n ih =>
    let μ := uniformPath hq₂ n
    let ν := uniformPath hq₂ (n + 1)
    let X := pathEdgeCount a b (n := n)
    let Y := pathLastBit a b (n := n)
    let X' := pathEdgeCount a b (n := n + 1)
    let Y' := pathLastBit a b (n := n + 1)
    let u := expectation μ X
    let v := expectation μ Y
    let z := expectation μ (fun σ ↦ X σ * Y σ)
    let A (σ : (pathGraph (n + 1)).Coloring C) := {c : C // c ≠ σ (Fin.last n)}
    have hext (f : (pathGraph (n + 2)).Coloring C → ℝ) :
        expectation ν f = expectation μ
          (fun σ ↦ (∑ c : A σ, f (pathAppendColoring σ c)) / r) := by
      let : Nonempty ((pathGraph (n + 1)).Coloring C) := pathColoring_nonempty (n + 1) hq₂
      let : Nonempty ((pathGraph (n + 2)).Coloring C) := pathColoring_nonempty (n + 2) hq₂
      exact expectation_uniform_pathColoring_extend f
    have hX (σ : (pathGraph (n + 1)).Coloring C) (c : A σ) :
        X' (pathAppendColoring σ c) = X σ + edgeBit a b (σ (Fin.last n)) c :=
      pathEdgeCount_append a b σ c
    have hY (σ : (pathGraph (n + 1)).Coloring C) (c : A σ) :
        Y' (pathAppendColoring σ c) = pairBit a b c := by
      simp only [Y', pathLastBit, pathAppendColoring_apply_last]
    have hsumZ (σ : (pathGraph (n + 1)).Coloring C) :
        (∑ c : A σ, edgeBit a b (σ (Fin.last n)) c) = Y σ :=
      sum_available_edgeBit _ a b hab
    have hsumL (σ : (pathGraph (n + 1)).Coloring C) :
        (∑ c : A σ, pairBit a b c) = 2 - Y σ :=
      sum_available_pairBit _ a b hab
    have hconst (σ : (pathGraph (n + 1)).Coloring C) (c : ℝ) :
        (∑ _d : A σ, c) = r * c := by
      simp only [A, Finset.sum_const, Finset.card_univ, card_pathAvailableColors, nsmul_eq_mul, r]
    have hx : expectation ν X' = u + v / r := by
      rw [hext]
      calc
        _ = expectation μ (fun σ ↦ X σ + Y σ / r) := by
          congr 1
          funext σ
          simp only [hX, Finset.sum_add_distrib, hconst, hsumZ, add_div,
            mul_div_cancel_left₀ _ hr₀.ne']
        _ = _ := by simp only [u, v, expectation_add, expectation_div_const]
    have hy : expectation ν Y' = (2 - v) / r := by
      rw [hext]
      simp only [hY, hsumL, expectation_div_const, expectation_sub, expectation_const, v]
    have hxx : expectation ν (fun ρ ↦ X' ρ ^ 2) =
        expectation μ (fun σ ↦ X σ ^ 2) + (2 * z + v) / r := by
      rw [hext]
      have hexpand (σ : (pathGraph (n + 1)).Coloring C) (c : A σ) :
          X' (pathAppendColoring σ c) ^ 2 = X σ ^ 2 +
            (2 * X σ + 1) * edgeBit a b (σ (Fin.last n)) c := by
        rw [hX, add_sq, edgeBit_sq]
        ring
      calc
        _ = expectation μ (fun σ ↦ X σ ^ 2 + (X σ * Y σ * 2 + Y σ) / r) := by
          congr 1
          funext σ
          simp only [hexpand, Finset.sum_add_distrib, hconst, ← Finset.mul_sum, hsumZ,
            add_div, mul_div_cancel_left₀ _ hr₀.ne']
          ring
        _ = _ := by
          simp only [expectation_add, expectation_div_const, expectation_mul_const, z, v]
          ring
    have hxy : expectation ν (fun ρ ↦ X' ρ * Y' ρ) = (u * 2 - z + v) / r := by
      rw [hext]
      calc
        _ = expectation μ (fun σ ↦ (X σ * 2 - X σ * Y σ + Y σ) / r) := by
          congr 1
          funext σ
          simp only [hX, hY, add_mul, edgeBit_mul_pairBit a b _ _ hab,
            Finset.sum_add_distrib, ← Finset.mul_sum, hsumL, hsumZ, mul_sub]
        _ = _ := by
          simp only [expectation_div_const, expectation_add, expectation_sub,
            expectation_mul_const, u, v, z]
    have hv : 0 ≤ v ∧ v ≤ 1 := expectation_lastBit_bounds hab μ
    have hv' : 0 ≤ expectation ν Y' ∧ expectation ν Y' ≤ 1 := expectation_lastBit_bounds hab ν
    have hp : 0 ≤ v / r ∧ v / r ≤ 1 :=
      ⟨div_nonneg hv.1 hr₀.le, (div_le_one hr₀).mpr (by linarith [hv.2])⟩
    have hcov : pathCovariance ν X' Y' =
        -pathCovariance μ X Y / r + v / r * (1 - expectation ν Y') := by
      simp only [pathCovariance, hxy, hx, hy, u, v, z]
      ring
    have hvar : variance ν X' = variance μ X +
        2 * (pathCovariance μ X Y / r) + v / r * (1 - v / r) := by
      simp only [variance, pathCovariance, hxx, hx, u, v, z]
      ring
    have hic : |pathCovariance μ X Y| ≤ 2 := ih.2
    have hcd : |pathCovariance μ X Y| / r ≤ 1 :=
      (div_le_one hr₀).mpr (hic.trans hr)
    have hcov' : |pathCovariance ν X' Y'| ≤ 2 := by
      have hnonneg : 0 ≤ v / r * (1 - expectation ν Y') :=
        mul_nonneg hp.1 (sub_nonneg.mpr hv'.2)
      have hle : v / r * (1 - expectation ν Y') ≤ 1 := by
        calc
          _ ≤ v / r * 1 := mul_le_mul_of_nonneg_left (by linarith [hv'.1]) hp.1
          _ ≤ _ := by simpa only [mul_one] using hp.2
      rw [hcov]
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg hnonneg, abs_div, abs_neg, abs_of_pos hr₀]
      linarith
    have hvar' : variance ν X' ≤ 3 * (n + 1 : ℝ) := by
      have hle : v / r * (1 - v / r) ≤ 1 := by
        calc
          _ ≤ v / r * 1 := mul_le_mul_of_nonneg_left (by linarith [hp.1]) hp.1
          _ ≤ _ := by simpa only [mul_one] using hp.2
      have hcd' : pathCovariance μ X Y / r ≤ 1 :=
        (div_le_div_of_nonneg_right (le_abs_self _) hr₀.le).trans hcd
      have hi : variance μ X ≤ 3 * (n : ℝ) := ih.1
      rw [hvar]
      linarith
    exact ⟨by simpa only [Nat.cast_succ] using hvar', hcov'⟩

/-- Lemma 5.3 with an explicit constant independent of the number of colors. -/
theorem variance_uniform_pathEdgeColorFrequency {n : ℕ}
    [Nonempty ((pathGraph (n + 2)).Coloring C)] (a b : C) (hab : a ≠ b)
    (hq : 3 ≤ Fintype.card C) :
    variance (uniformOfFintype ((pathGraph (n + 2)).Coloring C))
      (pathEdgeColorFrequency ⟨{a, b}, Finset.card_pair hab⟩) ≤ 3 / (n + 1 : ℝ) := by
  have hf : pathEdgeColorFrequency (n := n) ⟨{a, b}, Finset.card_pair hab⟩ =
      fun σ ↦ pathEdgeCount a b σ / (n + 1) :=
    funext (pathFrequency_eq_pathEdgeCount a b hab)
  have hv : variance (uniformOfFintype ((pathGraph (n + 2)).Coloring C)) (pathEdgeCount a b) ≤
      3 * (n + 1 : ℝ) := by
    simpa only [Nat.cast_succ, uniformPath] using
      (variance_pathEdgeCount_and_covariance a b hab hq (n + 1)).1
  rw [hf, variance_div_const]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [mul_le_mul_of_nonneg_right hv (by positivity : (0 : ℝ) ≤ n + 1)]

end

end Papers.arxiv_2607_10119
