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

public import Papers.arxiv_2612_42617.MeasurementConsistency

/-! # The two polynomial precision boundaries, including constant variance -/

@[expose] public section

open Filter Asymptotics
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2612_42617

/-- An upper rate for a possibly infinite risk. Eventual finiteness prevents
the convention assigning zero to the real projection of infinity from hiding
a failure of the rate bound. -/
def RetainsPowerRate (Q : ℕ → ℝ≥0∞) (α : ℝ) : Prop :=
  (∀ᶠ n in atTop, Q n ≠ ∞) ∧
    (fun n => (Q n).toReal) =O[atTop] (fun n : ℕ => (n : ℝ)^(-α))

private theorem powerRate_iff {γ β : ℝ} :
    (fun n : ℕ => (n : ℝ)^(-γ)) =O[atTop] (fun n : ℕ => (n : ℝ)^(-β)) ↔ β ≤ γ := by
  constructor
  · intro h
    obtain ⟨C, _, hC⟩ := h.exists_pos
    by_contra! hlt
    have hlim := (tendsto_rpow_atTop (sub_pos.mpr hlt)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    obtain ⟨n, hn, hup, hlo⟩ := ((eventually_gt_atTop (0 : ℕ)).and
      (hC.bound.and (hlim.eventually (eventually_gt_atTop C)))).exists
    have hn' : 0 < (n : ℝ) := by positivity
    change C < (n : ℝ)^(β-γ) at hlo
    rw [show β-γ = -γ- -β by ring, Real.rpow_sub hn', lt_div_iff₀ (by positivity)] at hlo
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hup
    exact hlo.not_ge hup
  · intro h
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (neg_le_neg h)

/-- The precision test remains valid for all eventually bounded variances.
For a sequence that fails to vanish, the rotation bound applies along a subsequence. -/
theorem polynomial_bounded_precision {p : ℕ → ℕ} {S : (n : ℕ) → Set (Fin (p n) → ℝ)}
    {c : ℕ → ℝ≥0} {σsq : ℝ≥0} {a L U ν R φ Φ : ℝ}
    (ha : 1 < a) (hL : 0 < L) (hLU : L ≤ U) (hν : 1 ≤ ν) (hR : 0 < R)
    (hσ : 0 < σsq) (hφ : 0 < φ) (hΦ : 0 ≤ Φ)
    (haspect : ∀ᶠ n in atTop, φ ≤ (p n : ℝ) / n ∧ (p n : ℝ) / n ≤ Φ)
    (hne : ∀ᶠ n in atTop, (S n).Nonempty)
    (hs : ∀ᶠ n in atTop, ∀ d ∈ S n, HasPolynomialSpectrum d a L U)
    {u : ℝ} (hu : ∀ᶠ n in atTop, (c n : ℝ) ≤ u) :
    let α := a*ν/(a*ν+1)
    (RetainsPowerRate (fun n => minimaxLearningRisk n (S n) ν R (c n) σsq) α ↔
      (fun n => (c n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ)^(-(α/min ν 2)))) ∧
    (RetainsPowerRate (fun n => minimaxCleanExcessRisk n (S n) ν R (c n) σsq) α ↔
      (fun n => (c n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ)^(-α))) := by
  intro α
  have hν₀ := zero_lt_one.trans_le hν
  have ha₀ := zero_lt_one.trans ha
  have hα : 0 < α := by unfold α; positivity
  by_cases hzero : Tendsto (fun n => (c n : ℝ)) atTop (𝓝 0)
  · have hm : PolynomialModel S c a L U φ Φ := ⟨haspect,hzero,hne,hs⟩
    have hiff := polynomial_minimax_risk_precision σsq ha hL hLU hR hν hσ hφ hΦ S c hm
    obtain ⟨_,_,_,_,hr⟩ := polynomial_minimax_cleanExcess_rate σsq ha hL hLU hR hν hσ hφ hΦ
    have hfin : ∀ᶠ n in atTop, minimaxCleanExcessRisk n (S n) ν R (c n) σsq ≠ ∞ := by
      filter_upwards [hr S c hm] with n hn
      exact ne_of_lt (lt_of_le_of_lt hn.2 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        ENNReal.ofReal_lt_top))
    have hfin' : ∀ᶠ n in atTop, minimaxLearningRisk n (S n) ν R (c n) σsq ≠ ∞ :=
      hfin.mono fun n hn => ne_top_of_le_ne_top hn
        (minimaxLearningRisk_le_minimaxCleanExcessRisk n (S n) ν R (c n) σsq)
    exact ⟨(and_iff_right hfin').trans hiff.1, (and_iff_right hfin).trans hiff.2⟩
  have hfail (β : ℝ) (hβ : 0 < β) :
      ¬ (fun n => (c n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ)^(-β)) :=
    fun h => hzero (h.trans_tendsto ((tendsto_rpow_neg_atTop hβ).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))))
  have hbad (Q : ℕ → ℝ≥0∞)
      (hle : ∀ n, minimaxLearningRisk n (S n) ν R (c n) σsq ≤ Q n) :
      ¬ RetainsPowerRate Q α := by
    rintro ⟨hfin,ho⟩
    have ht := ho.trans_tendsto ((tendsto_rpow_neg_atTop hα).comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))
    apply hzero
    refine tendsto_order.mpr ⟨fun _ hl => Eventually.of_forall fun n =>
      hl.trans_le (c n).val_nonneg, ?_⟩
    intro l hl
    by_cases hlu : l ≤ u
    · obtain ⟨K,hK,hlo⟩ := polynomial_constant_measurement_lower ha hL hLU hσ hν hR hφ
        hl hlu (haspect.mono fun _ hn => hn.1) hne hs
      filter_upwards [hu, hlo, hfin, ht.eventually (gt_mem_nhds hK)] with n hcn hb hf hsmall
      apply lt_of_not_ge
      intro h
      have hge := ENNReal.toReal_mono hf ((hb (c n) h hcn).1.trans (hle n))
      rw [ENNReal.toReal_ofReal hK.le] at hge
      exact (not_le_of_gt hsmall) hge
    · exact hu.mono fun _ h => h.trans_lt (lt_of_not_ge hlu)
  exact ⟨iff_of_false (hbad _ (fun _ => le_rfl)) (hfail _ (by positivity)),
    iff_of_false (hbad _ (fun n =>
      minimaxLearningRisk_le_minimaxCleanExcessRisk n (S n) ν R (c n) σsq))
      (hfail _ hα)⟩

/-- The two critical exponents in Section 5. The assumption on the variance
itself implies vanishing when γ is positive. The proof for bounded variances
uses Theorem 4.1 to cover zero as well. -/
theorem polynomial_precision_phase {p : ℕ → ℕ} {S : (n : ℕ) → Set (Fin (p n) → ℝ)}
    {c : ℕ → ℝ≥0} {σsq : ℝ≥0} {a L U ν R φ Φ γ : ℝ}
    (ha : 1 < a) (hL : 0 < L) (hLU : L ≤ U) (hν : 1 ≤ ν) (hR : 0 < R)
    (hσ : 0 < σsq) (hφ : 0 < φ) (hΦ : 0 ≤ Φ)
    (haspect : ∀ᶠ n in atTop, φ ≤ (p n : ℝ) / n ∧ (p n : ℝ) / n ≤ Φ)
    (hne : ∀ᶠ n in atTop, (S n).Nonempty)
    (hs : ∀ᶠ n in atTop, ∀ d ∈ S n, HasPolynomialSpectrum d a L U)
    (hγ : 0 ≤ γ) (hc : (fun n => (c n : ℝ)) =Θ[atTop] (fun n : ℕ => (n : ℝ)^(-γ))) :
    let α := a*ν/(a*ν+1)
    (RetainsPowerRate (fun n => minimaxLearningRisk n (S n) ν R (c n) σsq) α ↔
      α/min ν 2 ≤ γ) ∧
    (RetainsPowerRate (fun n => minimaxCleanExcessRisk n (S n) ν R (c n) σsq) α ↔
      α ≤ γ) := by
  intro α
  obtain ⟨B,hB,hup⟩ := hc.isBigO.exists_pos
  have hu : ∀ᶠ n in atTop, (c n : ℝ) ≤ B := by
    filter_upwards [hup.bound, eventually_ge_atTop (1 : ℕ)] with n hn hn'
    rw [Real.norm_of_nonneg (show 0 ≤ (c n : ℝ) from (c n).val_nonneg),
      Real.norm_of_nonneg (by positivity)] at hn
    exact hn.trans (mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn') (neg_nonpos.mpr hγ)))
  have hiff := polynomial_bounded_precision ha hL hLU hν hR hσ hφ hΦ haspect hne hs hu
  exact ⟨hiff.1.trans (hc.isBigO_congr_left.trans powerRate_iff),
    hiff.2.trans (hc.isBigO_congr_left.trans powerRate_iff)⟩

/-- Shape and ordering of the phase boundaries for every polynomial exponent.
The noisy benchmark has its unique minimum at smoothness two. -/
theorem polynomial_precision_boundary_shape {a : ℝ} (ha : 1 < a) :
    let clean := fun ν : ℝ => a*ν/(a*ν+1)
    let noisy := fun ν : ℝ => clean ν / min ν 2
    StrictMonoOn clean (Set.Ici 1) ∧
    StrictAntiOn noisy (Set.Icc 1 2) ∧ StrictMonoOn noisy (Set.Ici 2) ∧
    noisy 1 = clean 1 ∧ (∀ ν > 1, noisy ν < clean ν) ∧
    noisy 2 = a/(2*a+1) ∧ clean 2 = 2*a/(2*a+1) := by
  intro clean noisy
  have ha₀ := zero_lt_one.trans ha
  have hclean : StrictMonoOn clean (Set.Ici 1) := by
    intro x hx y hy h
    have hx₀ := zero_lt_one.trans_le (Set.mem_Ici.mp hx)
    have hy₀ := hx₀.trans h
    unfold clean
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_lt_mul_of_pos_left h ha₀]
  refine ⟨hclean, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy h
    have hx₀ := zero_lt_one.trans_le hx.1
    have hy₀ := hx₀.trans h
    dsimp only [noisy, clean]
    rw [min_eq_left hx.2, min_eq_left hy.2, div_div, div_div]
    field_simp
    nlinarith
  · intro x hx y hy h
    have hx₂ := Set.mem_Ici.mp hx
    have hy₂ := Set.mem_Ici.mp hy
    dsimp only [noisy]
    rw [min_eq_right hx₂, min_eq_right hy₂]
    exact div_lt_div_of_pos_right (hclean (Set.mem_Ici.mpr (by linarith))
      (Set.mem_Ici.mpr (by linarith)) h) (by norm_num)
  · norm_num [noisy]
  · intro ν hν
    have hν₀ := zero_lt_one.trans hν
    exact div_lt_self (by unfold clean; positivity) (lt_min hν (by norm_num))
  · dsimp only [noisy, clean]
    rw [min_self]
    ring
  · dsimp only [clean]
    ring

/-- The two inequalities in the introduction are equivalent for arbitrary
positive repeat counts and fixed positive standard deviation. -/
theorem repeated_measurement_precision_iff {m : ℕ → ℕ} (hm : ∀ n, 0 < m n)
    {ω₀ : ℝ≥0} (hω : 0 < ω₀) (β : ℝ) :
    ((fun n => ((ω₀^2 / m n : ℝ≥0) : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ)^(-β))) ↔
    (fun n : ℕ => (n : ℝ)^β) =O[atTop] (fun n => (m n : ℝ)) := by
  have hw : 0 < (ω₀ : ℝ) := hω
  simp only [NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast]
  constructor
  · intro h
    obtain ⟨C,_,hC⟩ := h.exists_pos
    refine IsBigO.of_bound (C / (ω₀:ℝ)^2) ?_
    filter_upwards [hC.bound, eventually_gt_atTop (0 : ℕ)] with n hu hn
    have hp : 0 < (m n : ℝ) := by exact_mod_cast hm n
    have hn' : 0 < (n : ℝ) := by positivity
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      Real.rpow_neg hn'.le] at hu
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hp.le]
    field_simp at hu ⊢
    linarith only [hu]
  · intro h
    obtain ⟨C,_,hC⟩ := h.exists_pos
    refine IsBigO.of_bound (C * (ω₀:ℝ)^2) ?_
    filter_upwards [hC.bound, eventually_gt_atTop (0 : ℕ)] with n hu hn
    have hp : 0 < (m n : ℝ) := by exact_mod_cast hm n
    have hn' : 0 < (n : ℝ) := by positivity
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hp.le] at hu
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      Real.rpow_neg hn'.le]
    field_simp
    linarith only [hu, mul_le_mul_of_nonneg_left hu (sq_nonneg (ω₀ : ℝ))]

/-- Repeat counts needed to retain the clean rate at the two benchmarks.
The estimator observes the averages at both training and test time. -/
theorem polynomial_repeat_count_precision {p : ℕ → ℕ} {S : (n : ℕ) → Set (Fin (p n) → ℝ)}
    {σsq : ℝ≥0} {a L U ν R φ Φ : ℝ}
    (ha : 1 < a) (hL : 0 < L) (hLU : L ≤ U) (hν : 1 ≤ ν) (hR : 0 < R)
    (hσ : 0 < σsq) (hφ : 0 < φ) (hΦ : 0 ≤ Φ)
    (haspect : ∀ᶠ n in atTop, φ ≤ (p n : ℝ) / n ∧ (p n : ℝ) / n ≤ Φ)
    (hne : ∀ᶠ n in atTop, (S n).Nonempty)
    (hs : ∀ᶠ n in atTop, ∀ d ∈ S n, HasPolynomialSpectrum d a L U)
    {m : ℕ → ℕ} (hm : ∀ n, 0 < m n) {ω₀ : ℝ≥0} (hω : 0 < ω₀) :
    let α := a*ν/(a*ν+1)
    let c := fun n => ω₀^2 / m n
    (RetainsPowerRate (fun n => minimaxLearningRisk n (S n) ν R (c n) σsq) α ↔
      (fun n : ℕ => (n : ℝ)^(α/min ν 2)) =O[atTop] (fun n => (m n : ℝ))) ∧
    (RetainsPowerRate (fun n => minimaxCleanExcessRisk n (S n) ν R (c n) σsq) α ↔
      (fun n : ℕ => (n : ℝ)^α) =O[atTop] (fun n => (m n : ℝ))) := by
  intro α c
  have hu : ∀ᶠ n in atTop, (c n : ℝ) ≤ (ω₀ : ℝ)^2 := by
    apply Eventually.of_forall
    intro n
    simp only [c,NNReal.coe_div,NNReal.coe_pow,NNReal.coe_natCast]
    exact div_le_self (by positivity) (by exact_mod_cast hm n)
  have hiff := polynomial_bounded_precision ha hL hLU hν hR hσ hφ hΦ haspect hne hs hu
  exact ⟨hiff.1.trans (repeated_measurement_precision_iff hm hω _),
    hiff.2.trans (repeated_measurement_precision_iff hm hω _)⟩

end Papers.arxiv_2612_42617
