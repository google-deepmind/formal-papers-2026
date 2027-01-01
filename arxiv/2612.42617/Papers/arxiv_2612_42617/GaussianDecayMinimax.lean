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

public import Papers.arxiv_2612_42617.GaussianDecayMatchingConditions
public import Papers.arxiv_2612_42617.GaussianDecayStructured
public import Papers.arxiv_2612_42617.MeasurementGap

/-! # Minimax learning under Gaussian eigenvalue decay -/

@[expose] public section

open Filter
open scoped Topology NNReal ENNReal

namespace Papers.arxiv_2612_42617

/-- Only a rough, measurement-dominated problem needs an eigenvalue near the
variance. A single member of the class suffices for its worst-case risk. -/
def GaussianDecayMeasurementAlignment {p : ℕ → ℕ} (S : (n : ℕ) → Set (Fin (p n) → ℝ))
    (c : ℕ → ℝ≥0) (ν a b : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ν < 2 → Real.sqrt (Real.log n)/n < (c n:ℝ)^ν →
    ∃ d ∈ S n, ∃ i, a*(c n:ℝ) ≤ d i ∧ d i ≤ b*(c n:ℝ)

/-- Smooth source balls automatically satisfy the conditional alignment premise. -/
theorem gaussianDecay_alignment_of_smooth {p : ℕ → ℕ} (S : (n : ℕ) → Set (Fin (p n) → ℝ))
    (c : ℕ → ℝ≥0) {ν : ℝ} (hν : 2 ≤ ν) (a b : ℝ) :
    GaussianDecayMeasurementAlignment S c ν a b :=
  .of_forall (fun _ h => False.elim (not_lt_of_ge hν h))

/-- The upper rate holds with arbitrary vanishing variances, including
those lying deep inside gaps in the clean spectrum. -/
theorem gaussianDecay_classMatchingRate_upper (σsq : ℝ≥0) {η L U R ν φlo φhi : ℝ}
    (hη : 0 < η) (hL : 0 < L) (hLU : L ≤ U) (hR : 0 < R) (hν : 1 ≤ ν)
    (hσ : 0 < σsq) (hφ : 0 < φlo) :
    ∃ M : ℝ, 0 < M ∧ ∀ {p : ℕ → ℕ} (S : (n : ℕ) → Set (Fin (p n) → ℝ)) (c : ℕ → ℝ≥0),
      GaussianDecayModel S c η L U φlo φhi → ∀ᶠ n : ℕ in atTop,
      classMatchingRate n (S n) (c n) σsq ν R ≤
        ENNReal.ofReal M * ENNReal.ofReal (Real.sqrt (Real.log n)/n + (c n:ℝ)^(min ν 2)) := by
  obtain ⟨_,u,_,hu,hstr⟩ := gaussianDecay_structuredRate_eventually σsq hη hL (hL.trans_le hLU) hR
    (zero_lt_one.trans_le hν) hσ
  let B := R^2*(max 1 U)^(ν-min ν 2)
  refine ⟨max u B,lt_max_of_lt_left hu,?_⟩
  intro p S c h
  filter_upwards [hstr hφ (h.aspect.mono (fun _ hn => hn.1)),h.spectra,
    h.vanishing.eventually_le_const zero_lt_one] with n hs hd hc
  let x := Real.sqrt (Real.log n)/n
  let P := (c n:ℝ)^(min ν 2)
  have hx : 0 ≤ x := div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
  have hP : 0 ≤ P := Real.rpow_nonneg (c n).val_nonneg _
  rw [← ENNReal.ofReal_mul ((le_max_left u B).trans' hu.le)]
  apply iSup_le fun d => iSup_le fun hm => ENNReal.ofReal_le_ofReal ?_
  have hspec := hd d hm
  have hS := (hs {d} (Set.singleton_nonempty _) (by simpa using hspec) (c n) hc).2
  have ceiling (i) : 0 ≤ d i ∧ d i ≤ U := by
    refine ⟨(mul_pos hL (Real.exp_pos _)).le.trans (hspec i).1,(hspec i).2.trans ?_⟩
    exact mul_le_of_le_one_right (hL.trans_le hLU).le
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hη.le) (sq_nonneg _)))
  have hN := boundedSpectrum_perturbation_upper (R:=R) (c n) ceiling hν
  change _ ≤ max u B*(x+P)
  rw [mul_add]
  exact add_le_add (hS.trans (mul_le_mul_of_nonneg_right (le_max_left ..) hx))
    (hN.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hP))

/-- Under the conditional gap assumption the paper's complete lower rate
holds at one common spectrum. In the smooth regime its first direction suffices. -/
theorem gaussianDecay_classMatchingRate_lower (σsq : ℝ≥0) {η L U R ν φlo φhi a b : ℝ}
    (hη : 0 < η) (hL : 0 < L) (hLU : L ≤ U) (hR : 0 < R) (hν : 1 ≤ ν)
    (hσ : 0 < σsq) (hφ : 0 < φlo) (ha : 0 < a) (hb : 0 < b) :
    ∃ m : ℝ, 0 < m ∧ ∀ {p : ℕ → ℕ} (S : (n : ℕ) → Set (Fin (p n) → ℝ)) (c : ℕ → ℝ≥0),
      GaussianDecayModel S c η L U φlo φhi → GaussianDecayMeasurementAlignment S c ν a b →
      ∀ᶠ n : ℕ in atTop, ENNReal.ofReal m * ENNReal.ofReal (Real.sqrt (Real.log n)/n +
        (c n:ℝ)^(min ν 2))
        ≤ classMatchingRate n (S n) (c n) σsq ν R := by
  obtain ⟨l,_,hl,_,hstr⟩ := gaussianDecay_structuredRate_eventually σsq hη hL (hL.trans_le hLU) hR
    (zero_lt_one.trans_le hν) hσ
  let D := L*Real.exp (-η)
  let H := R^2*D^(ν+1)/(U+1)^3
  let G := R^2*a^(ν+1)/(1+b)^3
  let m := min (l/2) (min H G)
  have hD : 0 < D := mul_pos hL (Real.exp_pos _)
  have hU := hL.trans_le hLU
  have hm : 0 < m := lt_min (half_pos hl) (lt_min (by dsimp [H]; positivity)
    (by dsimp [G]; positivity))
  have hml : m ≤ l := (min_le_left ..).trans (half_le_self hl.le)
  refine ⟨m,hm,?_⟩
  intro p S c h halign
  filter_upwards [hstr hφ (h.aspect.mono (fun _ hn => hn.1)),h.spectra,h.nonempty,h.aspect,halign,
    h.vanishing.eventually_le_const zero_lt_one] with n hs hd hne haspect hal hc
  let x := Real.sqrt (Real.log n)/n
  let P := (c n:ℝ)^(min ν 2)
  have hx : 0 ≤ x := div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
  have hP : 0 ≤ P := Real.rpow_nonneg (c n).val_nonneg _
  have hp : 0 < p n := by
    by_contra! h; simp [Nat.eq_zero_of_le_zero h] at haspect; linarith [haspect.1]
  have hstr' d (hd' : d ∈ S n) :=
    (hs {d} (Set.singleton_nonempty _) (by simpa using hd d hd') (c n) hc).1
  rw [← ENNReal.ofReal_mul hm.le]
  have use_pivot (d) (hd' : d ∈ S n) (hper : m*P ≤ sourcePerturbationRate d (c n) ν R) :
      ENNReal.ofReal (m*(x+P)) ≤ classMatchingRate n (S n) (c n) σsq ν R := by
    refine le_iSup_of_le d (le_iSup_of_le hd' (ENNReal.ofReal_le_ofReal ?_))
    rw [mul_add]
    exact add_le_add ((mul_le_mul_of_nonneg_right hml hx).trans (hstr' d hd')) hper
  by_cases hsub : ν < 2
  · have he : P = (c n:ℝ)^ν := by simp [P,min_eq_left hsub.le]
    by_cases hdom : x < P
    · obtain ⟨d,hd',i,hi,hj⟩ := hal hsub (he ▸ hdom)
      have hcpos : 0 < c n := by
        rcases eq_zero_or_pos (c n) with hz | hp
        · rw [he, hz, NNReal.coe_zero,Real.zero_rpow (zero_lt_one.trans_le hν).ne'] at hdom
          exact False.elim (not_lt_of_ge hx hdom)
        · exact hp
      apply use_pivot d hd'
      rw [he]
      exact (mul_le_mul_of_nonneg_right ((min_le_right ..).trans (min_le_right H G) : m ≤ G)
        (Real.rpow_nonneg (c n).val_nonneg ν)).trans (comparable_pivot_perturbation_lower d i
          (c n) ha hcpos hν hi hj)
    · obtain ⟨d,hd'⟩ := hne
      refine le_iSup_of_le d (le_iSup_of_le hd' (ENNReal.ofReal_le_ofReal ?_))
      have hlen : 0 ≤ sourcePerturbationRate d (c n) ν R := by
        unfold sourcePerturbationRate; positivity
      calc m*(x+P) ≤ (l/2)*(x+P) := mul_le_mul_of_nonneg_right (min_le_left ..) (add_nonneg hx hP)
           _ ≤ l*x := by nlinarith [mul_le_mul_of_nonneg_left (le_of_not_gt hdom) hl.le]
           _ ≤ _ := (hstr' d hd').trans (le_add_of_nonneg_right hlen)
  · obtain ⟨d,hd'⟩ := hne
    let i : Fin (p n) := ⟨0,hp⟩
    have hfirst := hd d hd' i
    have hdi : D ≤ d i ∧ d i ≤ U := by
      refine ⟨by simpa [D,i] using hfirst.1,hfirst.2.trans ?_⟩
      exact mul_le_of_le_one_right hU.le
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr hη.le) (sq_nonneg _)))
    apply use_pivot d hd'
    have he : P = (c n:ℝ)^2 := by simp [P,min_eq_right (le_of_not_gt hsub)]
    rw [he]
    exact (mul_le_mul_of_nonneg_right ((min_le_right ..).trans (min_le_left H G) : m ≤ H)
      (sq_nonneg _)).trans (pivot_perturbation_lower_head (c n) i hD hν hdi hc)

/-- Gaussian-decay minimax excess risk relative to prediction from a fresh noisy
feature. The infimum is over all measurable estimators. -/
theorem gaussianDecay_minimax_rate (σsq : ℝ≥0) {η L U R ν φlo φhi a b : ℝ}
    (hη : 0 < η) (hL : 0 < L) (hLU : L ≤ U) (hR : 0 < R) (hν : 1 ≤ ν)
    (hσ : 0 < σsq) (hφlo : 0 < φlo) (hφhi : 0 ≤ φhi) (ha : 0 < a) (hb : 0 < b) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ {p : ℕ → ℕ} (S : (n : ℕ) → Set (Fin (p n) → ℝ))
      (c : ℕ → ℝ≥0), GaussianDecayModel S c η L U φlo φhi →
        GaussianDecayMeasurementAlignment S c ν a b →
      ∀ᶠ n : ℕ in atTop,
        let rate := ENNReal.ofReal (Real.sqrt (Real.log n)/n+(c n:ℝ)^(min ν 2))
        let risk := minimaxLearningRisk n (S n) ν R (c n) σsq
        ENNReal.ofReal m*rate ≤ risk ∧ risk ≤ ENNReal.ofReal M*rate := by
  obtain ⟨E, hE, hconditions⟩ := gaussianDecay_matchingRateConditions
    (φhi:=φhi) σsq hη hL hLU hR hν hσ hφlo
  obtain ⟨m,M,hm,hM,hgeneral⟩ := minimax_matching_rate σsq hσ hR hν (half_pos hφlo)
    (hL.le.trans hLU) hφhi hE.le (by positivity : 0 ≤ 2*E)
  obtain ⟨l, hl, hlower⟩ := gaussianDecay_classMatchingRate_lower
    (φhi:=φhi) σsq hη hL hLU hR hν hσ hφlo ha hb
  obtain ⟨u, hu, hupper⟩ := gaussianDecay_classMatchingRate_upper
    (φhi:=φhi) σsq hη hL hLU hR hν hσ hφlo
  refine ⟨m*l,M*u,mul_pos hm hl,mul_pos hM hu,?_⟩
  intro p S c h hal
  filter_upwards [hgeneral S c _ (hconditions S c h), hlower S c h hal,
    hupper S c h] with n hg hlo hhi
  dsimp only at hg ⊢
  rw [ENNReal.ofReal_mul hm.le,ENNReal.ofReal_mul hM.le,mul_assoc,mul_assoc]
  exact ⟨(mul_le_mul_right hlo _).trans hg.1,hg.2.trans (mul_le_mul_right hhi _)⟩

end Papers.arxiv_2612_42617
