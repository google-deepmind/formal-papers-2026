/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Hien Dang, Pratik Patil, and Alessandro Rinaldo, High-Dimensional Prediction with Covariate
Measurement Error: Minimax Rates and Spectral Instance Optimality (2026).
https://arxiv.org/abs/2612.42617v1 (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/).
Adapted from the authors' Lean companion at https://pratikpatil.io/lean/measurement-error/.
-/

public import Papers.arxiv_2612_42617.EffectiveDimension

/-! # Inverting a spectral counting limit at the clean crossover -/

@[expose] public section

open Filter
open scoped Topology

namespace Papers.arxiv_2612_42617

/-- The spectral count of a nonempty class decreases with the threshold,
including threshold equality at repeated eigenvalues. -/
theorem classEigenvalueCount_antitone {p : ℕ} {S : Set (Fin p → ℝ)}
    (hne : S.Nonempty) : Antitone (classEigenvalueCount S) := by
  intro s t h
  apply csSup_le (hne.image _)
  rintro _ ⟨d,hd,rfl⟩
  exact (eigenvalueCountAt_antitone d h).trans (eigenvalueCountAt_le_class hd s)

private theorem budget_at_multiple {n q : ℕ} {z R σ K ν : ℝ}
    (hn : 1 < n) (hz : 0 < z) (hR : 0 < R) (hK : 0 < K) (hν : 0 < ν) :
    R^2*(K*(z/n)^ν⁻¹)^ν ≤ σ*q/n ↔ K^ν ≤ σ*((q:ℝ)/z)/R^2 := by
  have hn₀ : 0<(n:ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Real.mul_rpow hK.le (Real.rpow_nonneg (div_nonneg hz.le hn₀.le) _),
    Real.rpow_inv_rpow (div_nonneg hz.le hn₀.le) hν.ne']
  field_simp [hn₀.ne',hz.ne']

/-- Suppose the class count at every fixed multiple of (zₙ/n)^(1/ν)
is asymptotic to D zₙ. Monotonicity of the count identifies the leading
constant for the crossover supremum even when the count has jumps. -/
theorem cleanCrossover_ratio_of_classCount_limit {p : ℕ → ℕ} {D R ν σ : ℝ}
    (S : (n : ℕ) → Set (Fin (p n) → ℝ)) (z : ℕ → ℝ)
    (hD : 0 < D) (hR : 0 < R) (hν : 0 < ν) (hσ : 0 < σ)
    (hz : ∀ᶠ n in atTop, 0 < z n) (hne : ∀ᶠ n in atTop, (S n).Nonempty)
    (ht : ∀ᶠ n in atTop, 0 < cleanCrossoverScale n (S n) R ν σ)
    (hcount : ∀ K : ℝ, 0 < K → Tendsto
      (fun n : ℕ => (classEigenvalueCount (S n) (K*(z n/n)^ν⁻¹):ℝ)/z n) atTop (𝓝 D)) :
    Tendsto (fun n : ℕ => cleanCrossoverScale n (S n) R ν σ/(z n/n)^ν⁻¹)
      atTop (𝓝 ((σ*D/R^2)^ν⁻¹)) := by
  let w := σ*D/R^2
  let y := w^ν⁻¹
  let x := fun n : ℕ => (z n/n)^ν⁻¹
  have hw : 0 < w := by dsimp [w]; positivity
  have hy : 0 < y := Real.rpow_pos_of_pos hw _
  have hyν : y^ν=w := Real.rpow_inv_rpow hw.le hν.ne'
  have hscore (K : ℝ) (hK : 0<K) :
      Tendsto (fun n : ℕ => σ*((classEigenvalueCount (S n) (K*x n):ℝ)/z n)/R^2)
        atTop (𝓝 w) := ((hcount K hK).const_mul σ).div_const (R^2)
  have hx : ∀ᶠ n in atTop, 0 < x n := by
    filter_upwards [hz,eventually_gt_atTop (0:ℕ)] with n hzn hn
    exact Real.rpow_pos_of_pos (div_pos hzn (Nat.cast_pos.mpr hn)) _
  apply tendsto_order.mpr
  constructor
  · intro b hb
    let K := (max b 0+y)/2
    have hmax : max b 0 < y := max_lt hb hy
    have hK : 0<K := by dsimp [K]; linarith [le_max_right b (0:ℝ)]
    have hbK : b<K := by dsimp [K]; linarith [le_max_left b (0:ℝ)]
    have hKy : K<y := by dsimp [K]; linarith
    have hsmall := (Real.rpow_lt_rpow hK.le hKy hν).trans_eq hyν
    filter_upwards [(hscore K hK).eventually_const_le hsmall, ht, hx, hz, eventually_gt_atTop (1:ℕ)]
      with n hscore' htn hxn hzn hn
    let B := {s : ℝ | 0<s ∧ R^2*s^ν ≤ σ*classEigenvalueCount (S n) s/n}
    have hBt : 0 < sSup B := htn
    have hbounded : BddAbove B := by
      by_contra h
      rw [Real.sSup_of_not_bddAbove h] at hBt
      exact (lt_irrefl 0) hBt
    have hmem : K*x n ∈ B := ⟨mul_pos hK hxn,(budget_at_multiple hn hzn hR hK hν).mpr hscore'⟩
    exact hbK.trans_le ((le_div_iff₀ hxn).mpr (le_csSup hbounded hmem))
  · intro b hb
    let K := (y+b)/2
    have hyK : y<K := by dsimp [K]; linarith
    have hKb : K<b := by dsimp [K]; linarith
    have hK := hy.trans hyK
    have hlarge := hyν.symm.trans_lt (Real.rpow_lt_rpow hy.le hyK hν)
    filter_upwards [(hscore K hK).eventually_lt_const hlarge, ht, hx,
      hz, hne, eventually_gt_atTop (1:ℕ)]
      with n hscore' htn hxn hzn hnes hn
    let B := {s : ℝ | 0<s ∧ R^2*s^ν ≤ σ*classEigenvalueCount (S n) s/n}
    have hBt : 0 < sSup B := htn
    have hB : B.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty.mp h,Real.sSup_empty] at hBt
      exact (lt_irrefl 0) hBt
    apply lt_of_le_of_lt _ hKb
    apply (div_le_iff₀ hxn).mpr
    apply csSup_le hB
    rintro z ⟨hz,hbudget⟩
    by_contra! hgt
    have hcnt : classEigenvalueCount (S n) z ≤ classEigenvalueCount (S n) (K*x n) := by
      exact classEigenvalueCount_antitone hnes hgt.le
    have hmono := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_pos
      hK hxn).le hgt.le hν.le) (sq_nonneg R)
    have hbudget' := hmono.trans (hbudget.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcnt) hσ.le) (Nat.cast_nonneg _)))
    exact (not_le_of_gt hscore') ((budget_at_multiple hn hzn hR hK hν).mp hbudget')

end Papers.arxiv_2612_42617
