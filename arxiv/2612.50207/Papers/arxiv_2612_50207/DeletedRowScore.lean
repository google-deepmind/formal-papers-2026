/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.OmittedGaussianScore
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic

/-! # Gaussian scores for directions selected on retained observations

Row independence gives the product law of the retained data and an omitted
observation. Integrating the fixed-direction bound over each retained-data
event gives the conditional bound. A union bound allows overlapping fits.
-/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix WithLp MeasureTheory ProbabilityTheory Real Set
open scoped Matrix.Norms.L2Operator ENNReal

variable {p q n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
local notation "J" => Fin p ⊕ Fin q
local notation "E" => EuclideanSpace ℝ J

/-- The original observations restricted to the retained index set. -/
def retainedRows (R : Fin n → Ω → E) (s : Finset (Fin n)) (ω : Ω) (j : s) : E := R j ω

private theorem measurable_omitted (n : ℕ) :
    Measurable (fun a : (J → ℝ) × E ↦ omittedScore n a.1 a.2) := by
  let H (a : (J → ℝ) × E) := scoreMap (a.1 ∘ Sum.inl) (a.1 ∘ Sum.inr) *ᵥ ofLp a.2
  have hH : Measurable H := by
    apply Measurable.of_eval
    intro k
    fin_cases k <;> simp [H, scoreMap, mulVec, dotProduct] <;> fun_prop
  have h := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable.comp hH
  exact h.const_smul ((√(n:ℝ))⁻¹)

/-- Conditional tail in event form. The event G can depend on all retained observations. -/
theorem gaussian_omittedScore_tail_given_retained (P : Measure Ω) [IsProbabilityMeasure P]
    (R : Fin n → Ω → E) (S : Matrix J J ℝ) (hS : S.PosSemidef)
    (hi : iIndepFun R P) (hlaw : ∀ i, HasLaw (R i) (multivariateGaussian 0 S) P)
    (s : Finset (Fin n)) (i : Fin n) (hmiss : i ∉ s)
    (fit : (s → E) → J → ℝ) (hf : Measurable fit)
    {x y σ ℓ t : ℝ} (hx : ℓ ≤ x) (hy : ℓ ≤ y) (hσ : 0 < σ) (hM : ‖S‖ ≤ σ^2)
    (hℓ : 0 < ℓ) (ht : 0 ≤ t)
    (hw : ∀ᵐ ω ∂P,
      let z := retainedRows R s ω
      fit z ⬝ᵥ (retainedRidgeMatrix s z x y *ᵥ fit z) = 1)
    {G : Set (s → E)} (hG : MeasurableSet G) :
    P.real {ω | retainedRows R s ω ∈ G ∧
      (σ/√ℓ)*t/√n < ‖omittedScore n (fit (retainedRows R s ω)) (R i ω)‖}
      ≤ (4*exp (-t^2/2)) * P.real (retainedRows R s ⁻¹' G) := by
  let Z := retainedRows R s
  let ν := P.map Z
  let γ := multivariateGaussian 0 S
  let c := 4*exp (-t^2/2)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hZ : AEMeasurable Z P := AEMeasurable.of_eval fun j ↦ (hlaw j).aemeasurable
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hZ).2 inferInstance
  have hind : IndepFun Z (R i) P := by
    have hd : Disjoint s {i} := by simpa using hmiss
    have h := hi.indepFun_finset₀ s {i} hd (fun j ↦ (hlaw j).aemeasurable)
    exact h.comp measurable_id (measurable_pi_apply (⟨i, by simp⟩ : ↥({i} : Finset (Fin n))))
  have hp : P.map (fun ω ↦ (Z ω, R i ω)) = ν.prod γ := by
    rw [hind.map_prod_eq_prod_map_map hZ (hlaw i).aemeasurable, (hlaw i).map_eq]
  have hlen : ∀ᵐ z ∂ν, ℓ * ‖toLp 2 (fit z)‖^2 ≤ 1 := by
    have hmeas := (MeasurableEquiv.toLp 2 (J → ℝ)).measurable.comp hf
    apply (ae_map_iff hZ (measurableSet_le (measurable_const.mul (hmeas.norm.pow_const 2))
      measurable_const)).2
    filter_upwards [hw] with ω h
    exact retained_direction_normSq_bound s (Z ω) _ hx hy h
  let bad : Set ((s → E) × E) := {a | a.1 ∈ G ∧ (σ/√ℓ)*t/√n < ‖omittedScore n (fit a.1) a.2‖}
  have hbad : MeasurableSet bad := (hG.preimage measurable_fst).inter (measurableSet_lt
    measurable_const (((measurable_omitted n).comp ((hf.comp measurable_fst).prodMk measurable_snd)).norm))
  have hb : (ν.prod γ) bad ≤ ENNReal.ofReal c * ν G := by
    rw [Measure.prod_apply hbad]
    calc
      _ ≤ ∫⁻ z, G.indicator (fun _ ↦ ENNReal.ofReal c) z ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [hlen] with z hz
        by_cases h : z ∈ G
        · rw [Set.indicator_of_mem h]
          have hh := ENNReal.ofReal_le_ofReal (omittedScore_fixed_tail (n := n) S hS (fit z)
            hσ hM hℓ ht hz)
          rw [ofReal_measureReal] at hh
          simpa [bad, Set.preimage_ofPred_eq, h, γ, c] using hh
        · simp [bad, h]
      _ = _ := by rw [lintegral_indicator hG, lintegral_const]; simp
  have hr := ENNReal.toReal_mono (by finiteness : ENNReal.ofReal c * ν G ≠ ⊤) hb
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at hr
  change (ν.prod γ).real bad ≤ c * ν.real G at hr
  rw [← hp, map_measureReal_apply_of_aemeasurable (hZ.prodMk (hlaw i).aemeasurable) hbad] at hr
  rw [show ν.real G = P.real (Z ⁻¹' G) from map_measureReal_apply_of_aemeasurable hZ hG] at hr
  simpa only [bad, Set.preimage_ofPred_eq, c, Z] using hr

/-- A finite family of deletions, target rows, and measurable normalized fits.
The fits may share data, and the same omitted row may occur more than once. -/
theorem gaussian_omittedScore_family_tail {D : Type*} [Fintype D]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (R : Fin n → Ω → E) (S : Matrix J J ℝ) (hS : S.PosSemidef)
    (hi : iIndepFun R P) (hlaw : ∀ i, HasLaw (R i) (multivariateGaussian 0 S) P)
    (keep : D → Finset (Fin n)) (out : D → Fin n) (hmiss : ∀ d, out d ∉ keep d)
    (fit : ∀ d, (↥(keep d) → E) → J → ℝ) (hf : ∀ d, Measurable (fit d))
    {x y σ ℓ t : ℝ} (hx : ℓ ≤ x) (hy : ℓ ≤ y) (hσ : 0 < σ) (hM : ‖S‖ ≤ σ^2)
    (hℓ : 0 < ℓ) (ht : 0 ≤ t)
    (hw : ∀ d, ∀ᵐ ω ∂P,
      let z := retainedRows R (keep d) ω
      fit d z ⬝ᵥ (retainedRidgeMatrix (keep d) z x y *ᵥ fit d z) = 1) :
    P.real {ω | ∃ d, (σ/√ℓ)*t/√n < ‖omittedScore n (fit d (retainedRows R (keep d) ω)) (R (out d) ω)‖}
      ≤ Fintype.card D * (4*exp (-t^2/2)) := by
  rw [ofPred_exists]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  calc
    _ ≤ ∑ _ : D, 4*exp (-t^2/2) := by
      apply Finset.sum_le_sum
      intro d _
      simpa using gaussian_omittedScore_tail_given_retained P R S hS hi hlaw (keep d) (out d)
        (hmiss d) (fit d) (hf d) hx hy hσ hM hℓ ht (hw d) MeasurableSet.univ
    _ = _ := by simp

/-- All n leave-one-out scores at the logarithmic threshold, with failure probability at most 4/n. -/
theorem gaussian_leaveOneOutScore_log_bound (P : Measure Ω) [IsProbabilityMeasure P]
    (R : Fin n → Ω → E) (S : Matrix J J ℝ) (hS : S.PosSemidef)
    (hi : iIndepFun R P) (hlaw : ∀ i, HasLaw (R i) (multivariateGaussian 0 S) P)
    (fit : ∀ i : Fin n, (↥(Finset.univ.erase i) → E) → J → ℝ) (hf : ∀ i, Measurable (fit i))
    {x y σ ℓ : ℝ} (hx : ℓ ≤ x) (hy : ℓ ≤ y) (hσ : 0 < σ) (hM : ‖S‖ ≤ σ^2) (hℓ : 0 < ℓ)
    (hw : ∀ i, ∀ᵐ ω ∂P,
      let z := retainedRows R (Finset.univ.erase i) ω
      fit i z ⬝ᵥ (retainedRidgeMatrix _ z x y *ᵥ fit i z) = 1) (hn : 0 < n) :
    P.real {ω | ∃ i, (2*σ/√ℓ)*√(log n / n) <
      ‖omittedScore n (fit i (retainedRows R (Finset.univ.erase i) ω)) (R i ω)‖} ≤ 4/n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hl : 0 ≤ log n := Real.log_nonneg (by exact_mod_cast hn)
  let t := 2*√(log n)
  have h := gaussian_omittedScore_family_tail P R S hS hi hlaw (fun i ↦ Finset.univ.erase i) id
    (fun i ↦ Finset.notMem_erase i _) fit hf hx hy hσ hM hℓ (show 0 ≤ t by dsimp [t]; positivity) hw
  have he : exp (-t^2/2) = ((n:ℝ)^2)⁻¹ := by
    rw [show -t^2/2 = -(2*log n) by dsimp [t]; nlinarith [Real.sq_sqrt hl],
      Real.exp_neg, show 2*log n = log n + log n by ring, Real.exp_add, Real.exp_log hn', sq]
  have ht : (σ/√ℓ)*t/√n = (2*σ/√ℓ)*√(log n/n) := by rw [Real.sqrt_div hl]; dsimp [t]; ring
  rw [ht, he, Fintype.card_fin] at h
  exact h.trans_eq (by field_simp)

/-- An ordered pair (i,j) omits both rows and tests its first row. The diagonal
is a single deletion. Both omitted rows of each unordered pair are covered. -/
theorem gaussian_leaveTwoOutScore_log_bound (P : Measure Ω) [IsProbabilityMeasure P]
    (R : Fin n → Ω → E) (S : Matrix J J ℝ) (hS : S.PosSemidef)
    (hi : iIndepFun R P) (hlaw : ∀ i, HasLaw (R i) (multivariateGaussian 0 S) P)
    (fit : ∀ ij : Fin n × Fin n, (↥((Finset.univ.erase ij.1).erase ij.2) → E) → J → ℝ)
    (hf : ∀ ij, Measurable (fit ij))
    {x y σ ℓ : ℝ} (hx : ℓ ≤ x) (hy : ℓ ≤ y) (hσ : 0 < σ) (hM : ‖S‖ ≤ σ^2) (hℓ : 0 < ℓ)
    (hw : ∀ ij, ∀ᵐ ω ∂P,
      let z := retainedRows R ((Finset.univ.erase ij.1).erase ij.2) ω
      fit ij z ⬝ᵥ (retainedRidgeMatrix _ z x y *ᵥ fit ij z) = 1) (hn : 0 < n) :
    P.real {ω | ∃ ij, (√6*σ/√ℓ)*√(log n / n) < ‖omittedScore n
      (fit ij (retainedRows R ((Finset.univ.erase ij.1).erase ij.2) ω)) (R ij.1 ω)‖} ≤ 4/n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hl : 0 ≤ log n := Real.log_nonneg (by exact_mod_cast hn)
  let t := √6*√(log n)
  have h := gaussian_omittedScore_family_tail P R S hS hi hlaw
    (fun ij : Fin n × Fin n ↦ (Finset.univ.erase ij.1).erase ij.2) Prod.fst
    (fun ij h ↦ Finset.notMem_erase ij.1 _ (Finset.mem_of_mem_erase h))
    fit hf hx hy hσ hM hℓ (show 0 ≤ t by dsimp [t]; positivity) hw
  have he : exp (-t^2/2) = ((n:ℝ)^3)⁻¹ := by
    have ht2 : t^2 = 6*log n := by dsimp [t]; rw [mul_pow, sq_sqrt (by norm_num), sq_sqrt hl]
    rw [ht2, show -(6*log n)/2 = -(3*log n) by ring, Real.exp_neg,
      show 3*log n = log n + log n + log n by ring, Real.exp_add, Real.exp_add, Real.exp_log hn']
    ring
  have ht : (σ/√ℓ)*t/√n = (√6*σ/√ℓ)*√(log n/n) := by rw [Real.sqrt_div hl]; dsimp [t]; ring
  rw [ht, he, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at h
  exact h.trans_eq (by field_simp)

end Papers.arxiv_2612_50207
