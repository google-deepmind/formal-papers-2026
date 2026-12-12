module
/- Source paper attribution: Formalization of: Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold",
arXiv:2610.40510v2, https://arxiv.org/abs/2610.40510 (author-contributed under the Google CLA and
Apache-2.0). -/

public import Papers.arxiv_2610_40510.VariationalCore

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Hardcore Variational Conditions (Lemma 4.17)

Formalization of Lemma 4.17 (`lem:model-variational-conditions`, hardcore model) and reusable
product-measure pushforward/Fubini helpers from Section 4 of Chen–Wang–Zhang (arXiv:2610.40510v2).
-/

public section

namespace Papers.arxiv_2610_40510

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators ENNReal Finset ProbabilityTheory

/-! ### 1. Product-measure, pushforward, and supermodularity helpers -/

section ProductAndPushforward

/-- The product of `k` copies of a pushforward measure equals the pushforward of the product. -/
theorem pi_map_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {T : α → β} (hT : Measurable T) (k : ℕ) :
    Measure.pi (fun _ : Fin k => μ.map T) =
      (Measure.pi (fun _ : Fin k => μ)).map (fun f i => T (f i)) := by
  have : IsProbabilityMeasure (μ.map T) :=
    ⟨by rw [Measure.map_apply hT MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hmeas : Measurable (fun (f : Fin k → α) (i : Fin k) => T (f i)) :=
    measurable_pi_iff.mpr fun i => hT.comp (measurable_pi_apply i)
  refine Measure.pi_eq (μ := fun _ : Fin k => μ.map T) fun s hs => ?_
  rw [Measure.map_apply hmeas (.univ_pi hs)]
  have hpre : (fun (f : Fin k → α) (i : Fin k) => T (f i)) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i => T ⁻¹' s i) := by ext f; simp
  rw [hpre, Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ => (Measure.map_apply hT (hs i)).symm

/-- Change of variables for integrating over a `k`-fold product of pushforward measures. -/
theorem integral_pi_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {T : α → β} (hT : Measurable T) (k : ℕ)
    {f : (Fin k → β) → ℝ} (hf : AEStronglyMeasurable f (Measure.pi (fun _ : Fin k => μ.map T))) :
    ∫ y : Fin k → β, f y ∂Measure.pi (fun _ : Fin k => μ.map T) =
      ∫ x : Fin k → α, f (fun i => T (x i)) ∂Measure.pi (fun _ : Fin k => μ) := by
  have hmeas : Measurable (fun (x : Fin k → α) (i : Fin k) => T (x i)) :=
    measurable_pi_iff.mpr fun i => hT.comp (measurable_pi_apply i)
  rw [pi_map_eq hT k] at hf ⊢
  exact integral_map hmeas.aemeasurable hf

/-- Change of variables for integrating over the product of two copies of a pushforward measure. -/
theorem integral_prod_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {T : α → β} (hT : Measurable T)
    {f : β × β → ℝ} (hf : AEStronglyMeasurable f ((μ.map T).prod (μ.map T))) :
    ∫ p : β × β, f p ∂((μ.map T).prod (μ.map T)) =
      ∫ p : α × α, f (T p.1, T p.2) ∂(μ.prod μ) := by
  rw [Measure.map_prod_map μ μ hT hT] at hf ⊢
  exact integral_map (hT.prodMap hT).aemeasurable hf

/-- Factorization of the integral of a coordinatewise product under a `k`-fold product measure. -/
theorem integral_pi_prod_eq_prod {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] :
    ∀ (k : ℕ) (f : Fin k → α → ℝ),
      ∫ x : Fin k → α, (∏ i : Fin k, f i (x i)) ∂Measure.pi (fun _ : Fin k => μ) =
        ∏ i : Fin k, ∫ y : α, f i y ∂μ
  | 0, _ => by simp
  | k + 1, f => by
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => μ) (0 : Fin (k + 1))
    let g : α × (Fin k → α) → ℝ := fun p => f 0 p.1 * ∏ j : Fin k, f j.succ (p.2 j)
    have hcomp : (fun x : Fin (k + 1) → α => ∏ i : Fin (k + 1), f i (x i)) =
        fun x => g (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => α) 0 x) := by
      ext x; simp [g, Fin.prod_univ_succ, Fin.tail]
    rw [hcomp, hmp.integral_comp']
    change ∫ p : α × (Fin k → α), (f 0) p.1 * (fun z : Fin k → α => ∏ j, f j.succ (z j)) p.2
      ∂(μ.prod (Measure.pi fun _ : Fin k => μ)) = _
    rw [integral_prod_mul (f 0) (fun z : Fin k → α => ∏ j : Fin k, f j.succ (z j)),
      integral_pi_prod_eq_prod μ k, Fin.prod_univ_succ]

private lemma supermod_log_one_add_mul {c x x' y y' : ℝ}
    (hc : 0 ≤ c) (hx : 0 ≤ x) (hx' : 0 ≤ x') (hy : 0 ≤ y) (hy' : 0 ≤ y') :
    let val := (x - x') * (y - y') * (Real.log (1 + c * x * y) - Real.log (1 + c * x' * y) -
      Real.log (1 + c * x * y') + Real.log (1 + c * x' * y'))
    0 ≤ val ∧ (0 < c → x ≠ x' → y ≠ y' → 0 < val) := by
  intro val
  have h1 : 0 < 1 + c * x * y := by positivity
  have h2 : 0 < 1 + c * x' * y := by positivity
  have h3 : 0 < 1 + c * x * y' := by positivity
  have h4 : 0 < 1 + c * x' * y' := by positivity
  have hcomb : val = (x - x') * (y - y') *
      Real.log (((1 + c * x * y) * (1 + c * x' * y')) /
        ((1 + c * x' * y) * (1 + c * x * y'))) := by
    dsimp only [val]
    rw [Real.log_div (mul_pos h1 h4).ne' (mul_pos h2 h3).ne',
      Real.log_mul h1.ne' h4.ne', Real.log_mul h2.ne' h3.ne']; ring
  have hdiff : (1 + c * x * y) * (1 + c * x' * y') - (1 + c * x' * y) * (1 + c * x * y') =
      c * ((x - x') * (y - y')) := by ring
  rw [hcomb]
  constructor
  · rcases lt_trichotomy ((x - x') * (y - y')) 0 with hlt | heq | hgt
    · have hle : (1 + c * x * y) * (1 + c * x' * y') ≤ (1 + c * x' * y) * (1 + c * x * y') := by
        linarith [mul_nonpos_of_nonneg_of_nonpos hc hlt.le]
      exact mul_nonneg_of_nonpos_of_nonpos hlt.le (Real.log_nonpos
        (div_nonneg (mul_pos h1 h4).le (mul_pos h2 h3).le) ((div_le_one (mul_pos h2 h3)).mpr hle))
    · simp [heq]
    · have hge : (1 + c * x' * y) * (1 + c * x * y') ≤ (1 + c * x * y) * (1 + c * x' * y') := by
        linarith [mul_nonneg hc hgt.le]
      exact mul_nonneg hgt.le (Real.log_nonneg ((one_le_div (mul_pos h2 h3)).mpr hge))
  · intro hcpos hxd hyd
    have hne : (x - x') * (y - y') ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hxd) (sub_ne_zero.mpr hyd)
    rcases hne.lt_or_gt with hlt | hgt
    · have hlt' : (1 + c * x * y) * (1 + c * x' * y') < (1 + c * x' * y) * (1 + c * x * y') := by
        linarith [mul_neg_of_pos_of_neg hcpos hlt]
      exact mul_pos_of_neg_of_neg hlt (Real.log_neg
        (div_pos (mul_pos h1 h4) (mul_pos h2 h3)) ((div_lt_one (mul_pos h2 h3)).mpr hlt'))
    · have hgt' : (1 + c * x' * y) * (1 + c * x * y') < (1 + c * x * y) * (1 + c * x' * y') := by
        linarith [mul_pos hcpos hgt]
      exact mul_pos hgt (Real.log_pos ((one_lt_div (mul_pos h2 h3)).mpr hgt'))

private lemma prod_filter_lt_castSucc {n : ℕ} (w : Fin (n + 1) → ℝ) (a : Fin n) :
    ∏ i ∈ (Finset.univ : Finset (Fin (n + 1))).filter (· < a.castSucc), w i =
      ∏ i ∈ (Finset.univ : Finset (Fin n)).filter (· < a), w i.castSucc := by
  refine Finset.prod_bij
    (fun i hi => ⟨i.1, Nat.lt_trans (Fin.lt_def.mp (Finset.mem_filter.mp hi).2) a.isLt⟩)
    (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Fin.lt_def.mpr (Fin.lt_def.mp (Finset.mem_filter.mp hi).2)⟩)
    (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
    (fun j hj => ⟨j.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Fin.castSucc_lt_castSucc_iff.mpr (Finset.mem_filter.mp hj).2⟩, Fin.ext rfl⟩)
    (fun _ _ => rfl)

private lemma telescope_prod_sub_one : ∀ (n : ℕ) (w : Fin n → ℝ),
    ∑ a : Fin n, (∏ i ∈ Finset.univ.filter (· < a), w i) * (w a - 1) = (∏ i : Fin n, w i) - 1
  | 0, _ => by simp
  | n + 1, w => by
    rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
    have hlast : ∏ i ∈ (Finset.univ : Finset (Fin (n + 1))).filter (· < Fin.last n), w i =
        ∏ i : Fin n, w i.castSucc := by
      refine Finset.prod_bij
        (fun i hi => ⟨i.1, Fin.lt_def.mp (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨j.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Fin.castSucc_lt_last j⟩, Fin.ext rfl⟩)
        (fun _ _ => rfl)
    simp_rw [prod_filter_lt_castSucc w, hlast]
    rw [telescope_prod_sub_one n (fun i => w i.castSucc)]; ring

private lemma prod_sub_sum_add_eq_double_sum : ∀ (d : ℕ) (_hd : 1 ≤ d) (w : Fin d → ℝ),
    (∏ i : Fin d, w i) - (∑ i : Fin d, w i) + (d : ℝ) - 1 =
      ∑ a : Fin d, ∑ b : Fin d,
        if a < b then (∏ i ∈ Finset.univ.filter (· < a), w i) * (w a - 1) * (w b - 1) else 0
  | 0, hd, _ => by omega
  | 1, _, w => by simp
  | n + 2, _, w => by
    conv_lhs => rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    have hlast_a : ∑ b : Fin (n + 2),
        (if Fin.last (n + 1) < b then
          (∏ i ∈ Finset.univ.filter (· < Fin.last (n + 1)), w i) *
            (w (Fin.last (n + 1)) - 1) * (w b - 1) else 0) = 0 :=
      Finset.sum_eq_zero fun b _ => by simp [not_lt.mpr (Fin.le_last b)]
    rw [hlast_a, add_zero]
    rw [Finset.sum_congr rfl fun a _ => Fin.sum_univ_castSucc _, Finset.sum_add_distrib]
    have h1 : ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
        (if a.castSucc < b.castSucc then
          (∏ i ∈ Finset.univ.filter (· < a.castSucc), w i) *
            (w a.castSucc - 1) * (w b.castSucc - 1) else 0) =
        (∏ i : Fin (n + 1), w i.castSucc) - (∑ i : Fin (n + 1), w i.castSucc) +
          ((n + 1 : ℕ) : ℝ) - 1 := by
      rw [prod_sub_sum_add_eq_double_sum (n + 1) (by omega) (fun i => w i.castSucc)]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      simp [Fin.castSucc_lt_castSucc_iff, prod_filter_lt_castSucc w a]
    have h2 : ∑ a : Fin (n + 1),
        (if a.castSucc < Fin.last (n + 1) then
          (∏ i ∈ Finset.univ.filter (· < a.castSucc), w i) *
            (w a.castSucc - 1) * (w (Fin.last (n + 1)) - 1) else 0) =
        ((∏ i : Fin (n + 1), w i.castSucc) - 1) * (w (Fin.last (n + 1)) - 1) := by
      have hterm : ∀ a : Fin (n + 1),
          (if a.castSucc < Fin.last (n + 1) then
            (∏ i ∈ Finset.univ.filter (· < a.castSucc), w i) *
              (w a.castSucc - 1) * (w (Fin.last (n + 1)) - 1) else 0) =
          ((∏ i ∈ (Finset.univ : Finset (Fin (n + 1))).filter (· < a), w i.castSucc) *
            (w a.castSucc - 1)) * (w (Fin.last (n + 1)) - 1) := fun a => by
        simp [Fin.castSucc_lt_last a, prod_filter_lt_castSucc w a]
      simp_rw [hterm, ← Finset.sum_mul, telescope_prod_sub_one (n + 1) (fun i => w i.castSucc)]
    rw [h1, h2]; push_cast; ring

end ProductAndPushforward

/-! ### 2. Hardcore variational conditions and monotonicity (Lemma 4.17, hardcore) -/

section HardcoreVariational

/-- Real part of `hardcoreKernel` edge-marginal matrix has zero imaginary part at real `α`. -/
theorem hardcoreKernel_P_im (d : ℕ) (α : ℝ) (a b : Bool) :
    ((hardcoreKernel d).P (α : ℂ) a b).im = 0 := by
  cases a <;> cases b <;> simp [hardcoreKernel]

/-- Vertex marginal of `hardcoreKernel d` at real `α` is `(1 - α, α)`. -/
theorem hardcoreKernel_π_re (d : ℕ) (α : ℝ) :
    ((hardcoreKernel d).π (α : ℂ) false).re = 1 - α ∧
      ((hardcoreKernel d).π (α : ℂ) true).re = α := by
  simp [hardcoreKernel_π_false, hardcoreKernel_π_true]

/-- Real part of the normalized hardcore interaction kernel `M(α)` for `α ∈ (0, 1)`. -/
theorem hardcoreKernel_M_re (d : ℕ) {α : ℝ} (hα0 : α ≠ 0) (h1α : 1 - α ≠ 0) :
    ((hardcoreKernel d).M (α : ℂ) false false).re = (1 - 2 * α) / (1 - α) ^ 2 ∧
      ((hardcoreKernel d).M (α : ℂ) false true).re = 1 / (1 - α) ∧
      ((hardcoreKernel d).M (α : ℂ) true false).re = 1 / (1 - α) ∧
      ((hardcoreKernel d).M (α : ℂ) true true).re = 0 := by
  have h00 : (hardcoreKernel d).M (α : ℂ) false false = (((1 - 2 * α) / (1 - α) ^ 2 : ℝ) : ℂ) := by
    rw [BetheKernel.M, hardcoreKernel_π_false]; simp only [hardcoreKernel]; push_cast; ring
  have h01 : (hardcoreKernel d).M (α : ℂ) false true = ((1 / (1 - α) : ℝ) : ℂ) := by
    have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα0
    have h1C : (1 : ℂ) - (α : ℂ) ≠ 0 := by exact_mod_cast h1α
    rw [BetheKernel.M, hardcoreKernel_π_false, hardcoreKernel_π_true]
    simp only [hardcoreKernel]; push_cast; field_simp [hαC, h1C]
  have h10 : (hardcoreKernel d).M (α : ℂ) true false = ((1 / (1 - α) : ℝ) : ℂ) := by
    rw [BetheKernel.M_symm]; exact h01
  have h11 : (hardcoreKernel d).M (α : ℂ) true true = 0 := by
    simp [BetheKernel.M, hardcoreKernel]
  refine ⟨by rw [h00, Complex.ofReal_re], by rw [h01, Complex.ofReal_re],
    by rw [h10, Complex.ofReal_re], by rw [h11, Complex.zero_re]⟩

/-- Hardcore cavity vertex and edge factors in terms of the centered coordinate `h`. -/
theorem hardcore_factors_h (d k : ℕ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (μ : Fin k → Simplex Bool) (μ₁ μ₂ : Simplex Bool) :
    let α := θ / (1 + θ)
    let h : Simplex Bool → ℝ := fun m => (1 + θ) * m.1 true - θ
    cavityVertexFactor (hardcoreKernel d) k α μ =
      (∏ i : Fin k, (1 + θ * h (μ i)) + θ * ∏ i : Fin k, (1 - h (μ i))) / (1 + θ) ∧
    cavityEdgeFactor (hardcoreKernel d) α μ₁ μ₂ = 1 - h μ₁ * h μ₂ := by
  intro α h
  have hα0 : α ≠ 0 := (div_pos hθ0 (by linarith)).ne'
  have h1α_eq : 1 - α = 1 / (1 + θ) := by
    simp only [α]; field_simp [show 1 + θ ≠ 0 by linarith]; ring
  have h1α : 1 - α ≠ 0 := by rw [h1α_eq]; positivity
  obtain ⟨hM00, hM01, hM10, hM11⟩ := hardcoreKernel_M_re d hα0 h1α
  have hM00' : ((hardcoreKernel d).M (α : ℂ) false false).re = 1 - θ ^ 2 := by
    rw [hM00]; simp only [α]; field_simp [show 1 + θ ≠ 0 by linarith]; ring
  have hM01' : ((hardcoreKernel d).M (α : ℂ) false true).re = 1 + θ := by
    rw [hM01, h1α_eq]; field_simp [show 1 + θ ≠ 0 by linarith]
  have hM10' : ((hardcoreKernel d).M (α : ℂ) true false).re = 1 + θ := by
    rw [hM10, h1α_eq]; field_simp [show 1 + θ ≠ 0 by linarith]
  have hmf : ∀ m : Simplex Bool, m.1 false = 1 - m.1 true := fun m => by
    have := m.2.2; rw [Fintype.sum_bool] at this; linarith
  have hMrow0 : ∀ m : Simplex Bool,
      ∑ b : Bool, ((hardcoreKernel d).M (α : ℂ) false b).re * m.1 b = 1 + θ * h m := fun m => by
    rw [Fintype.sum_bool, hM00', hM01', hmf m]; simp only [h]; ring
  have hMrow1 : ∀ m : Simplex Bool,
      ∑ b : Bool, ((hardcoreKernel d).M (α : ℂ) true b).re * m.1 b = 1 - h m := fun m => by
    rw [Fintype.sum_bool, hM10', hM11, hmf m]; simp only [h]; ring
  constructor
  · rw [cavityVertexFactor, Fintype.sum_bool, (hardcoreKernel_π_re d α).1,
      (hardcoreKernel_π_re d α).2]
    simp_rw [hMrow0, hMrow1]
    rw [h1α_eq]; simp only [α]; ring
  · simp_rw [cavityEdgeFactor, mul_assoc, ← Finset.mul_sum]
    rw [Fintype.sum_bool, hMrow0, hMrow1, hmf μ₁]
    simp only [h]; field_simp [show 1 + θ ≠ 0 by linarith]; ring

private lemma hardcore_weighted_supermod {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {g W : α → ℝ}
    (hg_meas : Measurable g) (hW_meas : Measurable W)
    (hg_pos : ∀ x, 0 < g x) (hW_nonneg : ∀ x, 0 ≤ W x)
    (hg_bdd : ∃ C, ∀ x, g x ≤ C) (hW_bdd : ∃ C, ∀ x, W x ≤ C)
    (hg_int : ∫ x, g x ∂μ = 1) (hgW_int : ∫ x, g x * W x ∂μ = 1)
    {c : ℝ} (hc : 0 ≤ c) :
    let I := ∫ p : α × α, g p.1 * g p.2 * (W p.1 - 1) * (W p.2 - 1) *
      Real.log (1 + c * W p.1 * W p.2) ∂(μ.prod μ)
    0 ≤ I ∧ (0 < c → ¬ (∀ᵐ x ∂μ, W x = 1) → 0 < I) := by
  intro I
  obtain ⟨Cg, hCg⟩ := hg_bdd; obtain ⟨CW, hCW⟩ := hW_bdd
  have : Nonempty α := nonempty_of_isProbabilityMeasure μ
  have hCg0 : 0 ≤ Cg := (hg_pos (Classical.arbitrary α)).le.trans (hCg _)
  have hCW0 : 0 ≤ CW := (hW_nonneg (Classical.arbitrary α)).trans (hCW _)
  let φ : α → α → ℝ := fun x y => Real.log (1 + c * W x * W y)
  have hφ_nn : ∀ x y, 0 ≤ φ x y := fun x y =>
    Real.log_nonneg (by nlinarith [mul_nonneg (mul_nonneg hc (hW_nonneg x)) (hW_nonneg y)])
  have hφ_le : ∀ x y, φ x y ≤ c * CW * CW := fun x y => by
    have h0 : 0 < 1 + c * W x * W y := by
      nlinarith [mul_nonneg (mul_nonneg hc (hW_nonneg x)) (hW_nonneg y)]
    have h1 : 1 + c * W x * W y ≤ 1 + c * CW * CW := by
      have := mul_le_mul (hCW x) (hCW y) (hW_nonneg y) hCW0; nlinarith
    exact (Real.log_le_sub_one_of_pos h0).trans (by linarith)
  have hφ_meas : Measurable (fun p : α × α => φ p.1 p.2) :=
    Real.measurable_log.comp (measurable_const.add
      ((measurable_const.mul (hW_meas.comp measurable_fst)).mul (hW_meas.comp measurable_snd)))
  have hpt : ∀ x₁ x₂ y₁ y₂ u v,
      ‖g x₁ * g x₂ * g y₁ * g y₂ * (W x₁ - W x₂) * (W y₁ - W y₂) * φ u v‖ ≤
        Cg ^ 4 * CW ^ 2 * (c * CW * CW) := fun x₁ x₂ y₁ y₂ u v => by
    rw [Real.norm_eq_abs]; simp only [abs_mul, abs_of_pos (hg_pos _), abs_of_nonneg (hφ_nn _ _)]
    have hW1 : |W x₁ - W x₂| ≤ CW := abs_sub_le_iff.mpr
      ⟨by linarith [hCW x₁, hW_nonneg x₂], by linarith [hCW x₂, hW_nonneg x₁]⟩
    have hW2 : |W y₁ - W y₂| ≤ CW := abs_sub_le_iff.mpr
      ⟨by linarith [hCW y₁, hW_nonneg y₂], by linarith [hCW y₂, hW_nonneg y₁]⟩
    have hg4 : g x₁ * g x₂ * g y₁ * g y₂ ≤ Cg ^ 4 := by
      have h12 : g x₁ * g x₂ ≤ Cg * Cg := mul_le_mul (hCg _) (hCg _) (hg_pos _).le hCg0
      have h34 : g y₁ * g y₂ ≤ Cg * Cg := mul_le_mul (hCg _) (hCg _) (hg_pos _).le hCg0
      have hnn12 : 0 ≤ g x₁ * g x₂ := mul_nonneg (hg_pos _).le (hg_pos _).le
      have hnn34 : 0 ≤ g y₁ * g y₂ := mul_nonneg (hg_pos _).le (hg_pos _).le
      calc g x₁ * g x₂ * g y₁ * g y₂ = (g x₁ * g x₂) * (g y₁ * g y₂) := by ring
        _ ≤ (Cg * Cg) * (Cg * Cg) := mul_le_mul h12 h34 hnn34 (mul_nonneg hCg0 hCg0)
        _ = Cg ^ 4 := by ring
    have hw2 : |W x₁ - W x₂| * |W y₁ - W y₂| ≤ CW ^ 2 := by
      rw [sq]; exact mul_le_mul hW1 hW2 (abs_nonneg _) hCW0
    have hgnn : 0 ≤ g x₁ * g x₂ * g y₁ * g y₂ :=
      mul_nonneg (mul_nonneg (mul_nonneg (hg_pos _).le (hg_pos _).le) (hg_pos _).le) (hg_pos _).le
    calc g x₁ * g x₂ * g y₁ * g y₂ * |W x₁ - W x₂| * |W y₁ - W y₂| * φ u v
        = (g x₁ * g x₂ * g y₁ * g y₂) * (|W x₁ - W x₂| * |W y₁ - W y₂|) * φ u v := by ring
      _ ≤ Cg ^ 4 * CW ^ 2 * (c * CW * CW) :=
          mul_le_mul (mul_le_mul hg4 hw2 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
            (pow_nonneg hCg0 4)) (hφ_le _ _) (hφ_nn _ _)
            (mul_nonneg (pow_nonneg hCg0 4) (sq_nonneg CW))
  have hint_g : Integrable g μ := Integrable.of_bound hg_meas.aestronglyMeasurable Cg
    (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hg_pos x).le]; exact hCg x)
  have hint_gW : Integrable (fun x => g x * W x) μ :=
    Integrable.of_bound (hg_meas.mul hW_meas).aestronglyMeasurable (Cg * CW)
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (mul_nonneg (hg_pos x).le (hW_nonneg x))]
        exact mul_le_mul (hCg x) (hCW x) (hW_nonneg x) hCg0)
  let F4 : (α × α) × (α × α) → ℝ := fun q =>
    g q.1.1 * g q.1.2 * g q.2.1 * g q.2.2 * (W q.1.1 - W q.1.2) * (W q.2.1 - W q.2.2) *
      φ q.1.1 q.2.1
  let S4 : (α × α) × (α × α) → ℝ := fun q =>
    g q.1.1 * g q.1.2 * g q.2.1 * g q.2.2 * (W q.1.1 - W q.1.2) * (W q.2.1 - W q.2.2) *
      (φ q.1.1 q.2.1 - φ q.1.2 q.2.1 - φ q.1.1 q.2.2 + φ q.1.2 q.2.2)
  let M4 : Measure ((α × α) × (α × α)) := (μ.prod μ).prod (μ.prod μ)
  have hF_meas : ∀ (f1 f2 : (α × α) × (α × α) → α), Measurable f1 → Measurable f2 →
      Measurable (fun q => g q.1.1 * g q.1.2 * g q.2.1 * g q.2.2 *
        (W q.1.1 - W q.1.2) * (W q.2.1 - W q.2.2) * φ (f1 q) (f2 q)) := fun f1 f2 hf1 hf2 =>
    ((((((hg_meas.comp (measurable_fst.comp measurable_fst)).mul
      (hg_meas.comp (measurable_snd.comp measurable_fst))).mul
      (hg_meas.comp (measurable_fst.comp measurable_snd))).mul
      (hg_meas.comp (measurable_snd.comp measurable_snd))).mul
      ((hW_meas.comp (measurable_fst.comp measurable_fst)).sub
        (hW_meas.comp (measurable_snd.comp measurable_fst)))).mul
      ((hW_meas.comp (measurable_fst.comp measurable_snd)).sub
        (hW_meas.comp (measurable_snd.comp measurable_snd)))).mul
      (hφ_meas.comp (hf1.prodMk hf2))
  have hF_int : ∀ (f1 f2 : (α × α) × (α × α) → α), Measurable f1 → Measurable f2 →
      Integrable (fun q => g q.1.1 * g q.1.2 * g q.2.1 * g q.2.2 *
        (W q.1.1 - W q.1.2) * (W q.2.1 - W q.2.2) * φ (f1 q) (f2 q)) M4 := fun f1 f2 hf1 hf2 =>
    Integrable.of_bound (hF_meas f1 f2 hf1 hf2).aestronglyMeasurable
      (Cg ^ 4 * CW ^ 2 * (c * CW * CW)) (ae_of_all _ fun q => hpt _ _ _ _ _ _)
  have hF4_meas : Measurable F4 :=
    hF_meas (fun q => q.1.1) (fun q => q.2.1)
      (measurable_fst.comp measurable_fst) (measurable_fst.comp measurable_snd)
  have hI_eq : I = ∫ q, F4 q ∂M4 := by
    have hF4_int : Integrable F4 M4 :=
      hF_int (fun q => q.1.1) (fun q => q.2.1)
        (measurable_fst.comp measurable_fst) (measurable_fst.comp measurable_snd)
    rw [integral_prod _ hF4_int]
    have hinner : ∀ x : α × α, ∫ y : α × α, F4 (x, y) ∂(μ.prod μ) =
        g x.1 * g x.2 * (W x.1 - W x.2) *
          ∫ y₁ : α, g y₁ * (W y₁ - 1) * φ x.1 y₁ ∂μ := fun x => by
      have hfy_int : Integrable (fun y : α × α => F4 (x, y)) (μ.prod μ) :=
        Integrable.of_bound
          (hF4_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          (Cg ^ 4 * CW ^ 2 * (c * CW * CW)) (ae_of_all _ fun y => hpt _ _ _ _ _ _)
      rw [integral_prod _ hfy_int]
      have hstep : ∀ y₁ : α, ∫ y₂ : α, F4 (x, (y₁, y₂)) ∂μ =
          g x.1 * g x.2 * (W x.1 - W x.2) * (g y₁ * (W y₁ - 1) * φ x.1 y₁) := fun y₁ => by
        have hrew : ∀ y₂ : α, F4 (x, (y₁, y₂)) =
            (g x.1 * g x.2 * (W x.1 - W x.2) * g y₁ * φ x.1 y₁) *
              (W y₁ * g y₂ - g y₂ * W y₂) := fun y₂ => by simp only [F4]; ring
        simp_rw [hrew, integral_const_mul]
        rw [integral_sub (hint_g.const_mul _) hint_gW, integral_const_mul, hg_int, hgW_int]; ring
      simp_rw [hstep, integral_const_mul]
    simp_rw [hinner]
    rw [integral_prod _ (by simpa only [hinner] using hF4_int.integral_prod_left)]
    have houter : ∀ x₁ : α, ∫ x₂ : α,
        g x₁ * g x₂ * (W x₁ - W x₂) * (∫ y₁ : α, g y₁ * (W y₁ - 1) * φ x₁ y₁ ∂μ) ∂μ =
        ∫ y₁ : α, g x₁ * g y₁ * (W x₁ - 1) * (W y₁ - 1) * φ x₁ y₁ ∂μ := fun x₁ => by
      have hrew : ∀ x₂ : α,
          g x₁ * g x₂ * (W x₁ - W x₂) * (∫ y₁ : α, g y₁ * (W y₁ - 1) * φ x₁ y₁ ∂μ) =
          (g x₁ * ∫ y₁ : α, g y₁ * (W y₁ - 1) * φ x₁ y₁ ∂μ) * (W x₁ * g x₂ - g x₂ * W x₂) :=
        fun _ => by ring
      simp_rw [hrew, integral_const_mul]
      rw [integral_sub (hint_g.const_mul _) hint_gW, integral_const_mul, hg_int, hgW_int, mul_one]
      have hrew2 : ∀ y₁ : α, g x₁ * g y₁ * (W x₁ - 1) * (W y₁ - 1) * φ x₁ y₁ =
          (g x₁ * (W x₁ - 1)) * (g y₁ * (W y₁ - 1) * φ x₁ y₁) := fun _ => by ring
      simp_rw [hrew2, integral_const_mul]; ring
    simp_rw [houter]
    have hLHS_int : Integrable (fun p : α × α =>
        g p.1 * g p.2 * (W p.1 - 1) * (W p.2 - 1) * φ p.1 p.2) (μ.prod μ) :=
      Integrable.of_bound
        (((((hg_meas.comp measurable_fst).mul (hg_meas.comp measurable_snd)).mul
          ((hW_meas.comp measurable_fst).sub measurable_const)).mul
          ((hW_meas.comp measurable_snd).sub measurable_const)).mul hφ_meas).aestronglyMeasurable
        (Cg ^ 2 * (CW + 1) ^ 2 * (c * CW * CW)) (ae_of_all _ fun p => by
          rw [Real.norm_eq_abs]
          simp only [abs_mul, abs_of_pos (hg_pos _), abs_of_nonneg (hφ_nn _ _)]
          have hW1 : |W p.1 - 1| ≤ CW + 1 := abs_sub_le_iff.mpr
            ⟨by linarith [hCW p.1], by linarith [hW_nonneg p.1]⟩
          have hW2 : |W p.2 - 1| ≤ CW + 1 := abs_sub_le_iff.mpr
            ⟨by linarith [hCW p.2], by linarith [hW_nonneg p.2]⟩
          have hg2 : g p.1 * g p.2 ≤ Cg ^ 2 := by
            rw [sq]; exact mul_le_mul (hCg _) (hCg _) (hg_pos _).le hCg0
          have hw2 : |W p.1 - 1| * |W p.2 - 1| ≤ (CW + 1) ^ 2 := by
            rw [sq]; exact mul_le_mul hW1 hW2 (abs_nonneg _) (by linarith)
          calc g p.1 * g p.2 * |W p.1 - 1| * |W p.2 - 1| * φ p.1 p.2
              = (g p.1 * g p.2) * (|W p.1 - 1| * |W p.2 - 1|) * φ p.1 p.2 := by ring
            _ ≤ Cg ^ 2 * (CW + 1) ^ 2 * (c * CW * CW) :=
                mul_le_mul (mul_le_mul hg2 hw2 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
                  (sq_nonneg Cg)) (hφ_le _ _) (hφ_nn _ _)
                  (mul_nonneg (sq_nonneg Cg) (sq_nonneg (CW + 1))))
    exact integral_prod _ hLHS_int
  let swL : (α × α) × (α × α) ≃ᵐ (α × α) × (α × α) :=
    (MeasurableEquiv.prodComm (α := α) (β := α)).prodCongr (MeasurableEquiv.refl (α × α))
  let swR : (α × α) × (α × α) ≃ᵐ (α × α) × (α × α) :=
    (MeasurableEquiv.refl (α × α)).prodCongr (MeasurableEquiv.prodComm (α := α) (β := α))
  let swB : (α × α) × (α × α) ≃ᵐ (α × α) × (α × α) :=
    (MeasurableEquiv.prodComm (α := α) (β := α)).prodCongr
      (MeasurableEquiv.prodComm (α := α) (β := α))
  have hmpL : MeasurePreserving swL M4 M4 :=
    (Measure.measurePreserving_swap (μ := μ) (ν := μ)).prod (MeasurePreserving.id _)
  have hmpR : MeasurePreserving swR M4 M4 :=
    (MeasurePreserving.id _).prod (Measure.measurePreserving_swap (μ := μ) (ν := μ))
  have hmpB : MeasurePreserving swB M4 M4 :=
    (Measure.measurePreserving_swap (μ := μ) (ν := μ)).prod
      (Measure.measurePreserving_swap (μ := μ) (ν := μ))
  let f2 : (α × α) × (α × α) → ℝ := fun q => -(g q.1.1 * g q.1.2 * g q.2.1 * g q.2.2 *
    (W q.1.1 - W q.1.2) * (W q.2.1 - W q.2.2) * φ q.1.2 q.2.1)
  let f3 : (α × α) × (α × α) → ℝ := fun q => -(g q.1.1 * g q.1.2 * g q.2.1 * g q.2.2 *
    (W q.1.1 - W q.1.2) * (W q.2.1 - W q.2.2) * φ q.1.1 q.2.2)
  let f4 : (α × α) × (α × α) → ℝ := fun q => g q.1.1 * g q.1.2 * g q.2.1 * g q.2.2 *
    (W q.1.1 - W q.1.2) * (W q.2.1 - W q.2.2) * φ q.1.2 q.2.2
  have h1 : ∫ q, F4 q ∂M4 = ∫ q, f2 q ∂M4 := by
    rw [← hmpL.integral_comp' F4]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    change F4 ((q.1.2, q.1.1), (q.2.1, q.2.2)) = f2 q; simp only [F4, f2]; ring
  have h2 : ∫ q, F4 q ∂M4 = ∫ q, f3 q ∂M4 := by
    rw [← hmpR.integral_comp' F4]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    change F4 ((q.1.1, q.1.2), (q.2.2, q.2.1)) = f3 q; simp only [F4, f3]; ring
  have h3 : ∫ q, F4 q ∂M4 = ∫ q, f4 q ∂M4 := by
    rw [← hmpB.integral_comp' F4]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    change F4 ((q.1.2, q.1.1), (q.2.2, q.2.1)) = f4 q; simp only [F4, f4]; ring
  have i1 : Integrable F4 M4 :=
    hF_int (fun q => q.1.1) (fun q => q.2.1)
      (measurable_fst.comp measurable_fst) (measurable_fst.comp measurable_snd)
  have i2 : Integrable f2 M4 :=
    (hF_int (fun q => q.1.2) (fun q => q.2.1)
      (measurable_snd.comp measurable_fst) (measurable_fst.comp measurable_snd)).neg
  have i3 : Integrable f3 M4 :=
    (hF_int (fun q => q.1.1) (fun q => q.2.2)
      (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_snd)).neg
  have i4 : Integrable f4 M4 :=
    hF_int (fun q => q.1.2) (fun q => q.2.2)
      (measurable_snd.comp measurable_fst) (measurable_snd.comp measurable_snd)
  have i12 : Integrable (fun q => F4 q + f2 q) M4 := i1.add i2
  have i123 : Integrable (fun q => F4 q + f2 q + f3 q) M4 := i12.add i3
  have hS4_eq : ∀ q, S4 q = F4 q + f2 q + f3 q + f4 q := fun q => by
    simp only [S4, F4, f2, f3, f4]; ring
  have hS4_int : Integrable S4 M4 :=
    (i123.add i4).congr (ae_of_all _ fun q => (hS4_eq q).symm)
  have h4 : 4 * I = ∫ q, S4 q ∂M4 := by
    have hsum : ∫ q, S4 q ∂M4 =
        ∫ q, F4 q ∂M4 + ∫ q, f2 q ∂M4 + ∫ q, f3 q ∂M4 + ∫ q, f4 q ∂M4 := by
      simp_rw [hS4_eq]
      rw [integral_add i123 i4, integral_add i12 i3, integral_add i1 i2]
    rw [hI_eq, hsum, ← h1, ← h2, ← h3]; ring
  have hS4_fac : ∀ q, S4 q = (g q.1.1 * g q.1.2 * g q.2.1 * g q.2.2) *
      ((W q.1.1 - W q.1.2) * (W q.2.1 - W q.2.2) *
        (Real.log (1 + c * W q.1.1 * W q.2.1) - Real.log (1 + c * W q.1.2 * W q.2.1) -
          Real.log (1 + c * W q.1.1 * W q.2.2) + Real.log (1 + c * W q.1.2 * W q.2.2))) :=
    fun q => by simp only [S4, φ]; ring
  have hS4_nn : ∀ q, 0 ≤ S4 q := fun q => by
    rw [hS4_fac q]
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (hg_pos _).le (hg_pos _).le) (hg_pos _).le) (hg_pos _).le)
      (supermod_log_one_add_mul hc (hW_nonneg q.1.1) (hW_nonneg q.1.2)
        (hW_nonneg q.2.1) (hW_nonneg q.2.2)).1
  have hI_nn : 0 ≤ I := by have := integral_nonneg_of_ae (ae_of_all M4 hS4_nn); linarith
  refine ⟨hI_nn, fun hcpos hWne => ?_⟩
  by_contra hle; push Not at hle
  have hS4_ae : S4 =ᵐ[M4] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all M4 hS4_nn) hS4_int).mp (by linarith)
  let E : Set (α × α) := {p | W p.1 ≠ W p.2}
  have hsub : E ×ˢ E ⊆ {q | S4 q ≠ 0} := fun q hq => by
    change S4 q ≠ 0; rw [hS4_fac q]
    exact (mul_pos
      (mul_pos (mul_pos (mul_pos (hg_pos _) (hg_pos _)) (hg_pos _)) (hg_pos _))
      ((supermod_log_one_add_mul hc (hW_nonneg q.1.1) (hW_nonneg q.1.2)
        (hW_nonneg q.2.1) (hW_nonneg q.2.2)).2 hcpos hq.1 hq.2)).ne'
  have hM4_zero : M4 (E ×ˢ E) = 0 := measure_mono_null hsub (ae_iff.mp hS4_ae)
  have hE_zero : (μ.prod μ) E = 0 := by
    rw [Measure.prod_prod] at hM4_zero; exact mul_self_eq_zero.mp hM4_zero
  have hae_eq : ∀ᵐ p ∂(μ.prod μ), W p.1 = W p.2 := by rw [ae_iff]; simpa [E] using hE_zero
  refine hWne ?_
  filter_upwards [Measure.ae_ae_of_ae_prod hae_eq] with x hx
  have hmul : ∫ y, W x * g y ∂μ = ∫ y, g y * W y ∂μ :=
    integral_congr_ae (by filter_upwards [hx] with y hy; rw [hy]; ring)
  rwa [integral_const_mul, hg_int, hgW_int, mul_one] at hmul

/-- Fubini extraction of two distinct coordinates `a < b` from an `(m + 2)`-fold product measure. -/
theorem integral_pi_extract_two {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {m : ℕ}
    (a b : Fin (m + 2)) (_hab : a < b)
    {f : (Fin (m + 2) → α) → ℝ}
    (hf : Integrable f (Measure.pi (fun _ : Fin (m + 2) => μ))) :
    let b' : Fin (m + 1) := ⟨b.1 - 1, by have := b.isLt; omega⟩
    (∫ x : Fin (m + 2) → α, f x ∂Measure.pi (fun _ : Fin (m + 2) => μ) =
      ∫ z : Fin m → α,
        (∫ p : α × α, f (a.insertNth p.1 (b'.insertNth p.2 z)) ∂(μ.prod μ))
      ∂Measure.pi (fun _ : Fin m => μ)) ∧
    Integrable (fun z : Fin m → α =>
      ∫ p : α × α, f (a.insertNth p.1 (b'.insertNth p.2 z)) ∂(μ.prod μ))
      (Measure.pi (fun _ : Fin m => μ)) := by
  intro b'
  let e₁ := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => α) a).symm
  let e₂ := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => α) b').symm
  let e : (Fin m → α) × (α × α) ≃ᵐ (Fin (m + 2) → α) :=
    (MeasurableEquiv.prodComm.trans
      (MeasurableEquiv.prodAssoc.trans ((MeasurableEquiv.refl α).prodCongr e₂))).trans e₁
  have hmp : MeasurePreserving e
      ((Measure.pi (fun _ : Fin m => μ)).prod (μ.prod μ))
      (Measure.pi (fun _ : Fin (m + 2) => μ)) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 2) => μ) a).symm.comp
      (((MeasurePreserving.id μ).prod
        (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) b').symm).comp
        ((measurePreserving_prodAssoc μ μ (Measure.pi fun _ : Fin m => μ)).comp
          (Measure.measurePreserving_swap (μ := Measure.pi fun _ : Fin m => μ) (ν := μ.prod μ))))
  have hfe : Integrable (fun q => f (e q)) ((Measure.pi (fun _ : Fin m => μ)).prod (μ.prod μ)) :=
    (hmp.integrable_comp_emb e.measurableEmbedding).mpr hf
  exact ⟨by rw [← hmp.integral_comp' f, integral_prod _ hfe]; rfl, hfe.integral_prod_left⟩

private lemma hasDerivAt_prod_linear {ι : Type*} (s : Finset ι) (c : ι → ℝ) (θ : ℝ)
    (hpos : ∀ i ∈ s, 1 + θ * c i ≠ 0) :
    HasDerivAt (fun t : ℝ => ∏ i ∈ s, (1 + t * c i))
      ((∏ i ∈ s, (1 + θ * c i)) * ∑ i ∈ s, c i / (1 + θ * c i)) θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const θ (1 : ℝ)
  | insert a t ha ih =>
    have ha0 : 1 + θ * c a ≠ 0 := hpos a (Finset.mem_insert_self a t)
    have ht : HasDerivAt (fun x : ℝ => ∏ i ∈ t, (1 + x * c i))
        ((∏ i ∈ t, (1 + θ * c i)) * ∑ i ∈ t, c i / (1 + θ * c i)) θ :=
      ih fun i hi => hpos i (Finset.mem_insert_of_mem hi)
    have h1 : HasDerivAt (fun x : ℝ => 1 + x * c a) (c a) θ := by
      simpa using ((hasDerivAt_id' θ).mul_const (c a)).const_add 1
    have hmul := h1.fun_mul ht
    have hrew : (fun x : ℝ => ∏ i ∈ insert a t, (1 + x * c i)) =
        fun x => (1 + x * c a) * ∏ i ∈ t, (1 + x * c i) := by
      ext x; exact Finset.prod_insert ha
    rw [hrew, Finset.prod_insert ha, Finset.sum_insert ha]
    convert hmul using 1
    field_simp [ha0]

private lemma integral_pi_prod_sub_sum_mul_coord {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {d : ℕ} (hd : 1 ≤ d)
    {g W F : α → ℝ} (hg_meas : Measurable g) (hW_meas : Measurable W) (hF_meas : Measurable F)
    (hg_bdd : ∃ C, ∀ x, |g x| ≤ C) (hW_bdd : ∃ C, ∀ x, |W x| ≤ C) (hF_bdd : ∃ C, ∀ x, |F x| ≤ C)
    (hg_int : ∫ x, g x ∂μ = 1) (hgW_int : ∫ x, g x * W x ∂μ = 1) (j : Fin d) :
    ∫ x : Fin d → α,
        (∏ i : Fin d, g (x i)) * ((∏ i : Fin d, W (x i)) - (∑ k : Fin d, W (x k)) + (d : ℝ) - 1) *
          F (x j) ∂Measure.pi (fun _ : Fin d => μ) = 0 := by
  classical
  let P : Measure (Fin d → α) := Measure.pi (fun _ : Fin d => μ)
  obtain ⟨Cg, hCg⟩ := hg_bdd; obtain ⟨CW, hCW⟩ := hW_bdd; obtain ⟨CF, hCF⟩ := hF_bdd
  have : Nonempty α := nonempty_of_isProbabilityMeasure μ
  have hCg0 : 0 ≤ Cg := (abs_nonneg _).trans (hCg (Classical.arbitrary α))
  have hCW0 : 0 ≤ CW := (abs_nonneg _).trans (hCW (Classical.arbitrary α))
  have hCF0 : 0 ≤ CF := (abs_nonneg _).trans (hCF (Classical.arbitrary α))
  have hprod_int : ∀ (f : Fin d → α → ℝ), (∀ i, Measurable (f i)) →
      (∀ i, ∃ C, ∀ y, |f i y| ≤ C) → Integrable (fun x : Fin d → α => ∏ i, f i (x i)) P :=
    fun f hfm hfb => by
      choose B hB using hfb
      refine Integrable.of_bound
        (Finset.measurable_prod Finset.univ fun i _ =>
          (hfm i).comp (measurable_pi_apply i)).aestronglyMeasurable
        (∏ i : Fin d, B i) (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, Finset.abs_prod]
      exact Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => hB i (x i))
  let t1 : (Fin d → α) → ℝ := fun x =>
    ∏ i : Fin d, (if i = j then g (x i) * W (x i) * F (x i) else g (x i) * W (x i))
  let t2 : Fin d → (Fin d → α) → ℝ := fun k x =>
    ∏ i : Fin d,
      (if i = j then (if k = j then g (x i) * W (x i) * F (x i) else g (x i) * F (x i))
        else (if i = k then g (x i) * W (x i) else g (x i)))
  let t3 : (Fin d → α) → ℝ := fun x =>
    ∏ i : Fin d, (if i = j then g (x i) * F (x i) else g (x i))
  have ht1_eq : ∀ x : Fin d → α, t1 x = (∏ i : Fin d, g (x i)) * (∏ i : Fin d, W (x i)) * F (x j) :=
    fun x => by
      have hsplit : t1 x = (g (x j) * W (x j) * F (x j)) *
          ∏ i ∈ Finset.univ.erase j, g (x i) * W (x i) := by
        dsimp only [t1]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        simp only [↓reduceIte]
        congr 1; exact Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
      rw [hsplit, ← Finset.prod_mul_distrib,
        ← Finset.mul_prod_erase Finset.univ (fun i => g (x i) * W (x i)) (Finset.mem_univ j)]
      ring
  have ht2_eq : ∀ k (x : Fin d → α), t2 k x = (∏ i : Fin d, g (x i)) * W (x k) * F (x j) :=
    fun k x => by
      by_cases hkj : k = j
      · subst hkj
        have hsplit : t2 k x = (g (x k) * W (x k) * F (x k)) *
            ∏ i ∈ Finset.univ.erase k, g (x i) := by
          dsimp only [t2]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
          simp only [↓reduceIte]
          congr 1; exact Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
        rw [hsplit, ← Finset.mul_prod_erase Finset.univ (fun i => g (x i)) (Finset.mem_univ k)]
        ring
      · have hsplit1 : t2 k x = (g (x j) * F (x j)) *
            ∏ i ∈ Finset.univ.erase j, (if i = k then g (x i) * W (x i) else g (x i)) := by
          dsimp only [t2]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
          simp only [↓reduceIte, hkj]
          congr 1; exact Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
        have hk_in : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩
        have hsplit2 : ∏ i ∈ Finset.univ.erase j, (if i = k then g (x i) * W (x i) else g (x i)) =
            (g (x k) * W (x k)) * ∏ i ∈ (Finset.univ.erase j).erase k, g (x i) := by
          rw [← Finset.mul_prod_erase _ _ hk_in]; simp only [↓reduceIte]
          congr 1; exact Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
        have hg_split : ∏ i : Fin d, g (x i) =
            g (x j) * (g (x k) * ∏ i ∈ (Finset.univ.erase j).erase k, g (x i)) := by
          rw [← Finset.mul_prod_erase Finset.univ (fun i => g (x i)) (Finset.mem_univ j),
            ← Finset.mul_prod_erase (Finset.univ.erase j) (fun i => g (x i)) hk_in]
        rw [hsplit1, hsplit2, hg_split]; ring
  have ht3_eq : ∀ x : Fin d → α, t3 x = (∏ i : Fin d, g (x i)) * F (x j) := fun x => by
    have hsplit : t3 x = (g (x j) * F (x j)) * ∏ i ∈ Finset.univ.erase j, g (x i) := by
      dsimp only [t3]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]; simp only [↓reduceIte]
      congr 1; exact Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
    rw [hsplit, ← Finset.mul_prod_erase Finset.univ (fun i => g (x i)) (Finset.mem_univ j)]; ring
  have hbGW : ∀ y, |g y * W y| ≤ Cg * CW := fun y => by
    rw [abs_mul]; exact mul_le_mul (hCg y) (hCW y) (abs_nonneg _) hCg0
  have hbGF : ∀ y, |g y * F y| ≤ Cg * CF := fun y => by
    rw [abs_mul]; exact mul_le_mul (hCg y) (hCF y) (abs_nonneg _) hCg0
  have hbGWF : ∀ y, |g y * W y * F y| ≤ Cg * CW * CF := fun y => by
    rw [abs_mul]; exact mul_le_mul (hbGW y) (hCF y) (abs_nonneg _) (mul_nonneg hCg0 hCW0)
  have hint1 : Integrable t1 P := hprod_int
    (fun i y => if i = j then g y * W y * F y else g y * W y)
    (fun i => by split_ifs <;> fun_prop)
    (fun i => by split_ifs <;> [exact ⟨_, hbGWF⟩; exact ⟨_, hbGW⟩])
  have hint2 : ∀ k, Integrable (t2 k) P := fun k => hprod_int
    (fun i y => if i = j then (if k = j then g y * W y * F y else g y * F y)
      else (if i = k then g y * W y else g y))
    (fun i => by split_ifs <;> fun_prop)
    (fun i => by split_ifs <;> [exact ⟨_, hbGWF⟩; exact ⟨_, hbGF⟩; exact ⟨_, hbGW⟩; exact ⟨_, hCg⟩])
  have hint3 : Integrable t3 P := hprod_int
    (fun i y => if i = j then g y * F y else g y)
    (fun i => by split_ifs <;> fun_prop)
    (fun i => by split_ifs <;> [exact ⟨_, hbGF⟩; exact ⟨_, hCg⟩])
  have hrew : ∀ x : Fin d → α,
      (∏ i : Fin d, g (x i)) * ((∏ i : Fin d, W (x i)) - (∑ k : Fin d, W (x k)) + (d : ℝ) - 1) *
        F (x j) =
      t1 x - (∑ k : Fin d, t2 k x) + ((d : ℝ) - 1) * t3 x := fun x => by
    simp_rw [ht1_eq, ht2_eq, ht3_eq, ← Finset.sum_mul, ← Finset.mul_sum]; ring
  simp_rw [hrew]
  have hint2s : Integrable (fun x => ∑ k : Fin d, t2 k x) P :=
    integrable_finsetSum Finset.univ fun k _ => hint2 k
  have hint12 : Integrable (fun x => t1 x - ∑ k : Fin d, t2 k x) P := hint1.sub hint2s
  change ∫ x, (t1 x - ∑ k : Fin d, t2 k x) + ((d : ℝ) - 1) * t3 x ∂P = 0
  rw [integral_add hint12 (hint3.const_mul _), integral_sub hint1 hint2s,
    integral_finsetSum Finset.univ (fun k _ => hint2 k), integral_const_mul]
  have hI1 : ∫ x, t1 x ∂P = ∫ y, g y * W y * F y ∂μ :=
    (integral_pi_prod_eq_prod μ d (fun i y => if i = j then g y * W y * F y else g y * W y)).trans
      (by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]; simp only [↓reduceIte]
        rw [Finset.prod_eq_one fun i hi => by simp [(Finset.mem_erase.mp hi).1, hgW_int], mul_one])
  have hI3 : ∫ x, t3 x ∂P = ∫ y, g y * F y ∂μ :=
    (integral_pi_prod_eq_prod μ d (fun i y => if i = j then g y * F y else g y)).trans (by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]; simp only [↓reduceIte]
      rw [Finset.prod_eq_one fun i hi => by simp [(Finset.mem_erase.mp hi).1, hg_int], mul_one])
  have hI2 : ∀ k : Fin d, ∫ x, t2 k x ∂P =
      if k = j then ∫ y, g y * W y * F y ∂μ else ∫ y, g y * F y ∂μ := fun k =>
    (integral_pi_prod_eq_prod μ d (fun i y => if i = j then
      (if k = j then g y * W y * F y else g y * F y)
      else (if i = k then g y * W y else g y))).trans (by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      by_cases hkj : k = j
      · subst hkj; simp only [↓reduceIte]
        rw [Finset.prod_eq_one fun i hi => by simp [(Finset.mem_erase.mp hi).1, hg_int], mul_one]
      · simp only [↓reduceIte, hkj]
        rw [Finset.prod_eq_one fun i hi => by
          by_cases hik : i = k
          · simp [hik, hkj, hgW_int]
          · simp [(Finset.mem_erase.mp hi).1, hik, hg_int], mul_one])
  simp_rw [hI2]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
  simp only [↓reduceIte]
  have hsum_er : ∑ k ∈ Finset.univ.erase j,
      (if k = j then ∫ y, g y * W y * F y ∂μ else ∫ y, g y * F y ∂μ) =
      ((d : ℝ) - 1) * ∫ y, g y * F y ∂μ := by
    rw [Finset.sum_congr rfl (g := fun _ => ∫ y, g y * F y ∂μ)
        fun k hk => by simp only [(Finset.mem_erase.mp hk).1, ↓reduceIte],
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hd, Nat.cast_one]
  rw [hsum_er, hI1, hI3]; ring

private lemma hardcore_vertex_deriv_pos {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] (m : ℕ) {θ₀ θ : ℝ}
    (hθ₀_pos : 0 < θ₀) (hθ₀_lt_1 : θ₀ < 1) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {h : α → ℝ} (hh_meas : Measurable h) (hh_lo : ∀ x, -θ₀ ≤ h x) (hh_hi : ∀ x, h x ≤ 1)
    (hh_int : ∫ x, h x ∂μ = 0) (hh_ne0 : ¬ (∀ᵐ x ∂μ, h x = 0)) :
    let d' : ℕ := m + 2
    let g : α → ℝ := fun x => 1 + θ * h x
    let W : α → ℝ := fun x => (1 - h x) / (1 + θ * h x)
    let V : (Fin d' → α) → ℝ := fun y =>
      (∏ i : Fin d', g (y i) + θ * ∏ i : Fin d', (1 - h (y i))) / (1 + θ)
    let Bfn : (Fin d' → α) → ℝ := fun y =>
      (∏ i : Fin d', g (y i)) *
        ((∏ i : Fin d', W (y i)) - (∑ i : Fin d', W (y i)) + (d' : ℝ) - 1)
    0 < ∫ y : Fin d' → α, (Bfn y / (1 + θ) ^ 2) * (Real.log (V y) + 1)
      ∂Measure.pi (fun _ : Fin d' => μ) := by
  intro d' g W V Bfn
  let P : Measure (Fin d' → α) := Measure.pi (fun _ : Fin d' => μ)
  have hg_lo : ∀ x, 1 - θ₀ ≤ g x := fun x => by dsimp only [g]; nlinarith [hh_lo x]
  have hg_pos : ∀ x, 0 < g x := fun x => by linarith [hg_lo x]
  have hg_hi : ∀ x, g x ≤ 2 := fun x => by dsimp only [g]; nlinarith [hh_hi x]
  have hW_nn : ∀ x, 0 ≤ W x := fun x => div_nonneg (by linarith [hh_hi x]) (hg_pos x).le
  have hW_hi : ∀ x, W x ≤ 2 / (1 - θ₀) := fun x =>
    div_le_div₀ (by positivity) (by linarith [hh_lo x]) (by linarith) (hg_lo x)
  have hg_meas : Measurable g := measurable_const.add (measurable_const.mul hh_meas)
  have hW_meas : Measurable W := (measurable_const.sub hh_meas).div hg_meas
  have hB_meas : Measurable Bfn :=
    (Finset.measurable_prod Finset.univ fun i _ => hg_meas.comp (measurable_pi_apply i)).mul
      (((Finset.measurable_prod Finset.univ fun i _ => hW_meas.comp (measurable_pi_apply i)).sub
        (Finset.measurable_sum Finset.univ fun i _ =>
          hW_meas.comp (measurable_pi_apply i))).add measurable_const |>.sub measurable_const)
  have hgP_le : ∀ y : Fin d' → α, ∏ i : Fin d', g (y i) ≤ 2 ^ d' := fun y =>
    (Finset.prod_le_prod₀ (s := Finset.univ)
      (fun i _ => (hg_pos (y i)).le) (fun i _ => hg_hi (y i))).trans_eq (by simp)
  have hWP_le : ∀ y : Fin d' → α, ∏ i : Fin d', W (y i) ≤ (2 / (1 - θ₀)) ^ d' := fun y =>
    (Finset.prod_le_prod₀ (s := Finset.univ)
      (fun i _ => hW_nn (y i)) (fun i _ => hW_hi (y i))).trans_eq (by simp [div_pow])
  let Mv : ℝ := 2 ^ d' * ((2 / (1 - θ₀)) ^ d' + (d' : ℝ) * (2 / (1 - θ₀)) + (d' : ℝ) + 1)
  have hB_le : ∀ y : Fin d' → α, |Bfn y| ≤ Mv := fun y => by
    dsimp only [Bfn]; rw [abs_mul]
    have hgP : |∏ i : Fin d', g (y i)| ≤ 2 ^ d' := by
      rw [abs_of_pos (Finset.prod_pos fun i _ => hg_pos (y i))]; exact hgP_le y
    have hWP : |∏ i : Fin d', W (y i)| ≤ (2 / (1 - θ₀)) ^ d' := by
      rw [abs_of_nonneg (Finset.prod_nonneg fun i _ => hW_nn (y i))]; exact hWP_le y
    have hWS : |∑ i : Fin d', W (y i)| ≤ (d' : ℝ) * (2 / (1 - θ₀)) := by
      rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => hW_nn (y i))]
      simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hW_hi (y i)
    have hbr : |(∏ i : Fin d', W (y i)) - (∑ i : Fin d', W (y i)) + (d' : ℝ) - 1| ≤
        (2 / (1 - θ₀)) ^ d' + (d' : ℝ) * (2 / (1 - θ₀)) + (d' : ℝ) + 1 := by
      have h1' := abs_sub_le ((∏ i : Fin d', W (y i)) - (∑ i : Fin d', W (y i)) + (d' : ℝ)) 0 1
      have h2' := abs_add_le ((∏ i : Fin d', W (y i)) - (∑ i : Fin d', W (y i))) (d' : ℝ)
      have h3' := abs_sub (∏ i : Fin d', W (y i)) (∑ i : Fin d', W (y i))
      have hd'a : |(d' : ℝ)| = (d' : ℝ) := abs_of_nonneg (Nat.cast_nonneg d')
      rw [sub_zero, zero_sub, abs_neg, abs_one] at h1'; linarith
    exact mul_le_mul hgP hbr (abs_nonneg _) (by positivity)
  have hh_int' : Integrable h μ := Integrable.of_bound hh_meas.aestronglyMeasurable 2
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith [hh_lo x], by linarith [hh_hi x]⟩)
  have hg_int : ∫ x, g x ∂μ = 1 := by
    dsimp only [g]
    rw [integral_add (integrable_const 1) (hh_int'.const_mul θ), integral_const, probReal_univ,
      one_smul, integral_const_mul, hh_int, mul_zero, add_zero]
  have hgW_int : ∫ x, g x * W x ∂μ = 1 := by
    have hrew : ∀ x, g x * W x = 1 - h x := fun x => mul_div_cancel₀ _ (hg_pos x).ne'
    simp_rw [hrew]
    rw [integral_sub (integrable_const 1) hh_int', integral_const, probReal_univ, one_smul,
      hh_int, sub_zero]
  have hg_abdd : ∃ C, ∀ x, |g x| ≤ C := ⟨2, fun x => by rw [abs_of_pos (hg_pos x)]; exact hg_hi x⟩
  have hW_abdd : ∃ C, ∀ x, |W x| ≤ C :=
    ⟨2 / (1 - θ₀), fun x => by rw [abs_of_nonneg (hW_nn x)]; exact hW_hi x⟩
  have hlogV_split : ∀ y : Fin d' → α, Real.log (V y) + 1 =
      Real.log (1 + θ * ∏ i : Fin d', W (y i)) + (∑ j : Fin d', Real.log (g (y j))) +
        (1 - Real.log (1 + θ)) := fun y => by
    have hp_pos : 0 < ∏ i : Fin d', g (y i) := Finset.prod_pos fun i _ => hg_pos (y i)
    have hw_nn : 0 ≤ ∏ i : Fin d', W (y i) := Finset.prod_nonneg fun i _ => hW_nn (y i)
    have hV_fac : V y = (∏ i : Fin d', g (y i)) * (1 + θ * ∏ i : Fin d', W (y i)) / (1 + θ) := by
      dsimp only [V]; congr 1
      have hprodW : (∏ i : Fin d', g (y i)) * (∏ i : Fin d', W (y i)) =
          ∏ i : Fin d', (1 - h (y i)) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => mul_div_cancel₀ _ (hg_pos (y i)).ne'
      nlinarith [hprodW]
    rw [hV_fac, Real.log_div (mul_pos hp_pos (by nlinarith)).ne' (by linarith),
      Real.log_mul hp_pos.ne' (by nlinarith), Real.log_prod fun i _ => (hg_pos (y i)).ne']; ring
  have hcancel : ∫ y, (Bfn y / (1 + θ) ^ 2) * (Real.log (V y) + 1) ∂P = (1 / (1 + θ) ^ 2) *
      ∫ y, Bfn y * Real.log (1 + θ * ∏ i : Fin d', W (y i)) ∂P := by
    have hB_int_mul : ∀ (G : (Fin d' → α) → ℝ), Measurable G →
        (∃ C, ∀ y, |G y| ≤ C) → Integrable (fun y => Bfn y * G y) P := fun G hGm ⟨CG, hCG⟩ =>
      Integrable.of_bound (hB_meas.mul hGm).aestronglyMeasurable (Mv * CG) (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hB_le y) (hCG y) (abs_nonneg _) (by positivity))
    have hlogW_bdd : ∃ C, ∀ y : Fin d' → α, |Real.log (1 + θ * ∏ i : Fin d', W (y i))| ≤ C := by
      refine ⟨(2 / (1 - θ₀)) ^ d', fun y => ?_⟩
      have hnn : 0 ≤ θ * ∏ i : Fin d', W (y i) :=
        mul_nonneg hθ0.le (Finset.prod_nonneg fun i _ => hW_nn (y i))
      rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
      have hp : ∏ i : Fin d', W (y i) ≤ (2 / (1 - θ₀)) ^ d' := hWP_le y
      exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by nlinarith)
    have hlogg_bdd : ∃ C, ∀ x, |Real.log (g x)| ≤ C :=
      ⟨|Real.log (1 - θ₀)| + |Real.log 2|, fun x => abs_le.mpr
        ⟨by linarith [Real.log_le_log (by linarith) (hg_lo x),
            neg_abs_le (Real.log (1 - θ₀)), abs_nonneg (Real.log 2)],
          by linarith [Real.log_le_log (hg_pos x) (hg_hi x),
            le_abs_self (Real.log 2), abs_nonneg (Real.log (1 - θ₀))]⟩⟩
    have hlogW_int : Integrable (fun y => Bfn y * Real.log (1 + θ * ∏ i : Fin d', W (y i))) P :=
      hB_int_mul _ (Real.measurable_log.comp (measurable_const.add (measurable_const.mul
        (Finset.measurable_prod Finset.univ fun i _ => hW_meas.comp (measurable_pi_apply i)))))
        hlogW_bdd
    have hlogg_int : ∀ j : Fin d', Integrable (fun y => Bfn y * Real.log (g (y j))) P := fun j =>
      hB_int_mul _ (Real.measurable_log.comp (hg_meas.comp (measurable_pi_apply j)))
        (let ⟨C, hC⟩ := hlogg_bdd; ⟨C, fun y => hC (y j)⟩)
    have hconst_int : Integrable (fun y => Bfn y * (1 - Real.log (1 + θ))) P :=
      hB_int_mul _ measurable_const ⟨|1 - Real.log (1 + θ)|, fun _ => le_rfl⟩
    have hrew : ∀ y, (Bfn y / (1 + θ) ^ 2) * (Real.log (V y) + 1) = (1 / (1 + θ) ^ 2) *
        (Bfn y * Real.log (1 + θ * ∏ i : Fin d', W (y i)) +
          (∑ j : Fin d', Bfn y * Real.log (g (y j))) + Bfn y * (1 - Real.log (1 + θ))) :=
      fun y => by simp only [hlogV_split y, ← Finset.mul_sum]; ring
    simp_rw [hrew, integral_const_mul]
    have hsum_int : Integrable (fun y => ∑ j : Fin d', Bfn y * Real.log (g (y j))) P :=
      integrable_finsetSum Finset.univ fun j _ => hlogg_int j
    have hadd_int : Integrable (fun y =>
        Bfn y * Real.log (1 + θ * ∏ i : Fin d', W (y i)) +
          ∑ j : Fin d', Bfn y * Real.log (g (y j))) P := hlogW_int.add hsum_int
    rw [integral_add hadd_int hconst_int, integral_add hlogW_int hsum_int,
      integral_finsetSum Finset.univ fun j _ => hlogg_int j]
    have hsum0 : ∑ j : Fin d', ∫ y, Bfn y * Real.log (g (y j)) ∂P = 0 :=
      Finset.sum_eq_zero fun j _ =>
        integral_pi_prod_sub_sum_mul_coord (by omega) hg_meas hW_meas
          (Real.measurable_log.comp hg_meas) hg_abdd hW_abdd hlogg_bdd hg_int hgW_int j
    have hc0 : ∫ y, Bfn y * (1 - Real.log (1 + θ)) ∂P = 0 :=
      integral_pi_prod_sub_sum_mul_coord (by omega) hg_meas hW_meas measurable_const
        hg_abdd hW_abdd ⟨|1 - Real.log (1 + θ)|, fun _ => le_rfl⟩ hg_int hgW_int ⟨0, by omega⟩
    rw [hsum0, hc0, add_zero, add_zero]
  change 0 < ∫ y, (Bfn y / (1 + θ) ^ 2) * (Real.log (V y) + 1) ∂P
  rw [hcancel]
  refine mul_pos (by positivity) ?_
  let T_ab : Fin d' → Fin d' → (Fin d' → α) → ℝ := fun a b y =>
    if a < b then
      (∏ i : Fin d', g (y i)) * (∏ i ∈ Finset.univ.filter (· < a), W (y i)) *
        (W (y a) - 1) * (W (y b) - 1) * Real.log (1 + θ * ∏ i : Fin d', W (y i))
    else 0
  have hT_int : ∀ a b, Integrable (T_ab a b) P := fun a b => by
    by_cases hab : a < b
    · simp only [T_ab, hab, ↓reduceIte]
      refine Integrable.of_bound ?_ (2 ^ d' * (2 / (1 - θ₀)) ^ d' * (2 / (1 - θ₀) + 1) ^ 2 *
          (2 / (1 - θ₀)) ^ d') (ae_of_all _ fun y => ?_)
      · exact (((((Finset.measurable_prod Finset.univ fun i _ =>
          hg_meas.comp (measurable_pi_apply i)).mul
          (Finset.measurable_prod _ fun i _ => hW_meas.comp (measurable_pi_apply i))).mul
          ((hW_meas.comp (measurable_pi_apply a)).sub measurable_const)).mul
          ((hW_meas.comp (measurable_pi_apply b)).sub measurable_const)).mul
          (Real.measurable_log.comp (measurable_const.add (measurable_const.mul
            (Finset.measurable_prod Finset.univ fun i _ =>
              hW_meas.comp (measurable_pi_apply i)))))).aestronglyMeasurable
      · rw [Real.norm_eq_abs]
        have hgP : |∏ i : Fin d', g (y i)| ≤ 2 ^ d' := by
          rw [abs_of_pos (Finset.prod_pos fun i _ => hg_pos (y i))]; exact hgP_le y
        have hCW1 : 1 ≤ 2 / (1 - θ₀) := (one_le_div (by linarith)).mpr (by linarith)
        have hpreP : |∏ i ∈ Finset.univ.filter (· < a), W (y i)| ≤ (2 / (1 - θ₀)) ^ d' := by
          rw [abs_of_nonneg (Finset.prod_nonneg fun i _ => hW_nn (y i))]
          calc ∏ i ∈ Finset.univ.filter (· < a), W (y i)
              ≤ ∏ _i ∈ Finset.univ.filter (· < a), (2 / (1 - θ₀)) :=
                Finset.prod_le_prod₀ (fun i _ => hW_nn (y i)) (fun i _ => hW_hi (y i))
            _ = (2 / (1 - θ₀)) ^ #(Finset.univ.filter (· < a)) := by rw [Finset.prod_const]
            _ ≤ (2 / (1 - θ₀)) ^ d' := pow_le_pow_right₀ hCW1
                ((Finset.card_le_univ _).trans_eq (Fintype.card_fin d'))
        have hWa : |W (y a) - 1| ≤ 2 / (1 - θ₀) + 1 := abs_sub_le_iff.mpr
          ⟨by linarith [hW_hi (y a)], by linarith [hW_nn (y a)]⟩
        have hWb : |W (y b) - 1| ≤ 2 / (1 - θ₀) + 1 := abs_sub_le_iff.mpr
          ⟨by linarith [hW_hi (y b)], by linarith [hW_nn (y b)]⟩
        have hlogP : |Real.log (1 + θ * ∏ i : Fin d', W (y i))| ≤ (2 / (1 - θ₀)) ^ d' := by
          have hnn : 0 ≤ θ * ∏ i : Fin d', W (y i) :=
            mul_nonneg hθ0.le (Finset.prod_nonneg fun i _ => hW_nn (y i))
          rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
          have hp : ∏ i : Fin d', W (y i) ≤ (2 / (1 - θ₀)) ^ d' := hWP_le y
          exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by nlinarith)
        simp only [abs_mul]
        have h12 := mul_le_mul hgP hpreP (abs_nonneg _) (by positivity)
        have h34 : |W (y a) - 1| * |W (y b) - 1| ≤ (2 / (1 - θ₀) + 1) ^ 2 := by
          rw [sq]; exact mul_le_mul hWa hWb (abs_nonneg _) (by positivity)
        have h1234 := mul_le_mul h12 h34 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
        have h5 := mul_le_mul h1234 hlogP (abs_nonneg _) (by positivity)
        linarith [show |∏ i : Fin d', g (y i)| * |∏ i ∈ Finset.univ.filter (· < a), W (y i)| *
            |W (y a) - 1| * |W (y b) - 1| * |Real.log (1 + θ * ∏ i : Fin d', W (y i))| =
            (|∏ i : Fin d', g (y i)| * |∏ i ∈ Finset.univ.filter (· < a), W (y i)|) *
            (|W (y a) - 1| * |W (y b) - 1|) * |Real.log (1 + θ * ∏ i : Fin d', W (y i))| by ring]
    · simp only [T_ab, hab, ↓reduceIte]; exact integrable_zero _ _ _
  have hdouble : ∀ y, Bfn y * Real.log (1 + θ * ∏ i : Fin d', W (y i)) =
      ∑ a : Fin d', ∑ b : Fin d', T_ab a b y := fun y => by
    dsimp only [Bfn]
    rw [prod_sub_sum_add_eq_double_sum d' (by omega) (fun i => W (y i)),
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hab : a < b <;> simp only [T_ab, hab, ↓reduceIte] <;> ring
  simp_rw [hdouble]
  rw [integral_finsetSum Finset.univ fun a _ =>
    integrable_finsetSum Finset.univ fun b _ => hT_int a b]
  simp_rw [integral_finsetSum Finset.univ fun b _ => hT_int _ b]
  have hW_ne1 : ¬ (∀ᵐ x ∂μ, W x = 1) := fun hae => hh_ne0 (by
    filter_upwards [hae] with x hx
    have h1 : 1 - h x = 1 + θ * h x := (div_eq_one_iff_eq (hg_pos x).ne').mp hx
    nlinarith)
  have hpair_pt : ∀ (a b : Fin d') (hab : a < b) (z : Fin m → α) (p : α × α),
      let b' : Fin (m + 1) := ⟨b.1 - 1, by have := b.isLt; omega⟩
      let Cpre : ℝ := ∏ i ∈ ((Finset.univ : Finset (Fin d')).filter (· < a)).attach,
        W (z ⟨i.1.1, by
          have h1' := Fin.lt_def.mp (Finset.mem_filter.mp i.2).2
          have h2' := Fin.lt_def.mp hab; have h3' := b.isLt; omega⟩)
      T_ab a b (a.insertNth p.1 (b'.insertNth p.2 z)) =
        ((∏ k : Fin m, g (z k)) * Cpre) *
          (g p.1 * g p.2 * (W p.1 - 1) * (W p.2 - 1) *
            Real.log (1 + (θ * ∏ k : Fin m, W (z k)) * W p.1 * W p.2)) := fun a b hab z p => by
    intro b' Cpre
    let x : Fin d' → α := a.insertNth p.1 (b'.insertNth p.2 z)
    have hab' : a.succAbove b' = b := by
      have hle : ¬ b'.castSucc < a := by
        simp only [Fin.lt_def, Fin.val_castSucc]; dsimp only [b']; have := Fin.lt_def.mp hab; omega
      rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hle)]
      ext; simp only [Fin.val_succ, b']; have := Fin.lt_def.mp hab; omega
    have hxa : x a = p.1 := by simp only [x, Fin.insertNth_apply_same]
    have hxb : x b = p.2 := by
      rw [← hab']; dsimp only [x]; rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
    have hprodF : ∀ (F : α → ℝ), ∏ i : Fin d', F (x i) = F p.1 * F p.2 * ∏ k : Fin m, F (z k) :=
      fun F => by
        rw [Fin.prod_univ_succAbove _ a]
        simp only [x, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
        rw [Fin.prod_univ_succAbove _ b']
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]; ring
    have hpre : ∏ i ∈ Finset.univ.filter (· < a), W (x i) = Cpre := by
      rw [← Finset.prod_attach]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hi1 : i.1.1 < a.1 := Fin.lt_def.mp (Finset.mem_filter.mp i.2).2
      have h2' : a.1 < b.1 := Fin.lt_def.mp hab
      have h3' : b.1 < m + 2 := b.isLt
      let k : Fin m := ⟨i.1.1, by omega⟩
      have hkb : b'.succAbove k = ⟨i.1.1, by omega⟩ := by
        have hlt : k.castSucc < b' := by simp only [Fin.lt_def, Fin.val_castSucc, k, b']; omega
        rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; ext; rfl
      have hka : a.succAbove (b'.succAbove k) = i.1 := by
        rw [hkb]
        have hlt : (⟨i.1.1, by omega⟩ : Fin (m + 1)).castSucc < a := by
          simp only [Fin.lt_def, Fin.val_castSucc]; exact hi1
        rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; ext; rfl
      conv_lhs => rw [← hka]
      dsimp only [x]; rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
    have hlog_eq : Real.log (1 + θ * (W p.1 * W p.2 * ∏ k : Fin m, W (z k))) =
        Real.log (1 + (θ * ∏ k : Fin m, W (z k)) * W p.1 * W p.2) := by congr 1; ring
    change T_ab a b x = _
    simp only [T_ab, hab, ↓reduceIte, hxa, hxb, hprodF g, hprodF W, hpre, hlog_eq]; ring
  have hterm_nn : ∀ a b : Fin d', 0 ≤ ∫ y, T_ab a b y ∂P := fun a b => by
    by_cases hab : a < b
    · rw [(integral_pi_extract_two a b hab (hT_int a b)).1]
      refine integral_nonneg_of_ae (ae_of_all _ fun z => ?_)
      simp_rw [hpair_pt a b hab z, integral_const_mul]
      have hc_nn : 0 ≤ θ * ∏ k : Fin m, W (z k) :=
        mul_nonneg hθ0.le (Finset.prod_nonneg fun k _ => hW_nn (z k))
      have hsup := (hardcore_weighted_supermod hg_meas hW_meas hg_pos hW_nn
        ⟨2, hg_hi⟩ ⟨2 / (1 - θ₀), hW_hi⟩ hg_int hgW_int hc_nn).1
      have hfac_nn : 0 ≤ (∏ k : Fin m, g (z k)) *
          ∏ i ∈ ((Finset.univ : Finset (Fin d')).filter (· < a)).attach,
            W (z ⟨i.1.1, by
              have h1' := Fin.lt_def.mp (Finset.mem_filter.mp i.2).2
              have h2' := Fin.lt_def.mp hab; have h3' := b.isLt; omega⟩) :=
        mul_nonneg (Finset.prod_nonneg fun k _ => (hg_pos (z k)).le)
          (Finset.prod_nonneg fun i _ => hW_nn _)
      exact mul_nonneg hfac_nn hsup
    · simp only [T_ab, hab, ↓reduceIte, integral_zero, le_rfl]
  let a₀ : Fin d' := ⟨0, by omega⟩
  let b₀ : Fin d' := ⟨1, by omega⟩
  have hab₀ : a₀ < b₀ := Fin.lt_def.mpr Nat.zero_lt_one
  have h01_pos : 0 < ∫ y, T_ab a₀ b₀ y ∂P := by
    let Pm : Measure (Fin m → α) := Measure.pi (fun _ : Fin m => μ)
    let inner : (Fin m → α) → ℝ := fun z =>
      (∏ k : Fin m, g (z k)) *
        (∫ p : α × α, g p.1 * g p.2 * (W p.1 - 1) * (W p.2 - 1) *
          Real.log (1 + (θ * ∏ k : Fin m, W (z k)) * W p.1 * W p.2) ∂(μ.prod μ))
    have hpre0 : ∀ z : Fin m → α,
        ∏ i ∈ ((Finset.univ : Finset (Fin d')).filter (· < a₀)).attach,
          W (z ⟨i.1.1, by
            have h1' := Fin.lt_def.mp (Finset.mem_filter.mp i.2).2
            have h2' := Fin.lt_def.mp hab₀; have h3' := b₀.isLt; omega⟩) = 1 := fun _ =>
      Finset.prod_eq_one fun i _ => by
        exfalso; have := Fin.lt_def.mp (Finset.mem_filter.mp i.2).2; simp [a₀] at this
    obtain ⟨hext_eq, hext_int⟩ := integral_pi_extract_two a₀ b₀ hab₀ (hT_int a₀ b₀)
    have hinner_eq : ∀ z, ∫ p, T_ab a₀ b₀
        (a₀.insertNth p.1 ((⟨b₀.1 - 1, by have := b₀.isLt; omega⟩ : Fin (m + 1)).insertNth p.2 z))
        ∂(μ.prod μ) = inner z := fun z => by
      simp_rw [hpair_pt a₀ b₀ hab₀ z, hpre0 z, mul_one, integral_const_mul]; rfl
    have hinner_int : Integrable inner Pm := hext_int.congr (ae_of_all _ hinner_eq)
    rw [hext_eq, integral_congr_ae (ae_of_all _ hinner_eq)]
    have hinner_nn : ∀ z, 0 ≤ inner z := fun z =>
      mul_nonneg (Finset.prod_nonneg fun k _ => (hg_pos (z k)).le)
        (hardcore_weighted_supermod hg_meas hW_meas hg_pos hW_nn ⟨2, hg_hi⟩ ⟨2 / (1 - θ₀), hW_hi⟩
          hg_int hgW_int (mul_nonneg hθ0.le (Finset.prod_nonneg fun k _ => hW_nn (z k)))).1
    by_contra hle; push Not at hle
    have hz0 : ∫ z, inner z ∂Pm = 0 :=
      le_antisymm hle (integral_nonneg_of_ae (ae_of_all _ hinner_nn))
    have hae0 : inner =ᵐ[Pm] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hinner_nn) hinner_int).mp hz0
    have hgW_ae : ∀ᵐ z ∂Pm, ∏ k : Fin m, g (z k) * W (z k) = 0 := by
      filter_upwards [hae0] with z hz
      have hg_p : 0 < ∏ k : Fin m, g (z k) := Finset.prod_pos fun k _ => hg_pos (z k)
      have hI0 : ∫ p : α × α, g p.1 * g p.2 * (W p.1 - 1) * (W p.2 - 1) *
          Real.log (1 + (θ * ∏ k : Fin m, W (z k)) * W p.1 * W p.2) ∂(μ.prod μ) = 0 :=
        (mul_eq_zero.mp hz).resolve_left hg_p.ne'
      have hc_nn : 0 ≤ θ * ∏ k : Fin m, W (z k) :=
        mul_nonneg hθ0.le (Finset.prod_nonneg fun k _ => hW_nn (z k))
      have hW0 : ∏ k : Fin m, W (z k) = 0 := by
        by_contra hneW
        have hWpos : 0 < ∏ k : Fin m, W (z k) :=
          lt_of_le_of_ne (Finset.prod_nonneg fun k _ => hW_nn (z k)) (Ne.symm hneW)
        have hposI := (hardcore_weighted_supermod hg_meas hW_meas hg_pos hW_nn
          ⟨2, hg_hi⟩ ⟨2 / (1 - θ₀), hW_hi⟩ hg_int hgW_int hc_nn).2 (mul_pos hθ0 hWpos) hW_ne1
        linarith
      rw [Finset.prod_mul_distrib, hW0, mul_zero]
    have h1 : (1 : ℝ) = 0 := by
      calc (1 : ℝ) = ∏ _k : Fin m, (1 : ℝ) := by simp
        _ = ∏ _k : Fin m, ∫ y, g y * W y ∂μ := by simp_rw [hgW_int]
        _ = ∫ z, (∏ k : Fin m, g (z k) * W (z k)) ∂Pm := (integral_pi_prod_eq_prod μ m _).symm
        _ = ∫ _z, (0 : ℝ) ∂Pm := integral_congr_ae hgW_ae
        _ = 0 := integral_zero _ _
    norm_num at h1
  have hsum_ge : ∫ y, T_ab a₀ b₀ y ∂P ≤ ∑ a : Fin d', ∑ b : Fin d', ∫ y, T_ab a b y ∂P :=
    (Finset.single_le_sum (fun b _ => hterm_nn a₀ b) (Finset.mem_univ b₀)).trans
      (Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => hterm_nn a b)
        (Finset.mem_univ a₀))
  linarith

private lemma hardcore_vertex_strictMono {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] (m : ℕ) {θ₀ θ₁ : ℝ}
    (hθ₀_pos : 0 < θ₀) (hθ₀_lt_θ₁ : θ₀ < θ₁) (hθ₁_lt_1 : θ₁ < 1)
    {h : α → ℝ} (hh_meas : Measurable h) (hh_lo : ∀ x, -θ₀ ≤ h x) (hh_hi : ∀ x, h x ≤ 1)
    (hh_int : ∫ x, h x ∂μ = 0) (hh_ne0 : ¬ (∀ᵐ x ∂μ, h x = 0)) :
    let d' : ℕ := m + 2
    let V : ℝ → (Fin d' → α) → ℝ := fun θ y =>
      (∏ i : Fin d', (1 + θ * h (y i)) + θ * ∏ i : Fin d', (1 - h (y i))) / (1 + θ)
    (∫ y : Fin d' → α, V θ₀ y * Real.log (V θ₀ y) ∂Measure.pi (fun _ : Fin d' => μ)) <
      (∫ y : Fin d' → α, V θ₁ y * Real.log (V θ₁ y) ∂Measure.pi (fun _ : Fin d' => μ)) := by
  intro d' V
  have hθ₀_lt_1 : θ₀ < 1 := hθ₀_lt_θ₁.trans hθ₁_lt_1
  let P : Measure (Fin d' → α) := Measure.pi (fun _ : Fin d' => μ)
  let g : ℝ → α → ℝ := fun θ x => 1 + θ * h x
  let W : ℝ → α → ℝ := fun θ x => (1 - h x) / (1 + θ * h x)
  let Bfn : ℝ → (Fin d' → α) → ℝ := fun θ y =>
    (∏ i : Fin d', g θ (y i)) *
      ((∏ i : Fin d', W θ (y i)) - (∑ i : Fin d', W θ (y i)) + (d' : ℝ) - 1)
  let V' : ℝ → (Fin d' → α) → ℝ := fun θ y => Bfn θ y / (1 + θ) ^ 2
  let s : Set ℝ := Set.Ioo (θ₀ / 2) ((1 + θ₁) / 2)
  have hs_sub : ∀ θ ∈ s, 0 < θ ∧ θ < 1 := fun θ hθ => ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hg_lo : ∀ θ ∈ s, ∀ x, 1 - θ₀ ≤ g θ x := fun θ hθ x => by
    obtain ⟨h0, h1⟩ := hs_sub θ hθ; dsimp only [g]; nlinarith [hh_lo x]
  have hg_pos : ∀ θ ∈ s, ∀ x, 0 < g θ x := fun θ hθ x => by linarith [hg_lo θ hθ x]
  have hg_hi : ∀ θ ∈ s, ∀ x, g θ x ≤ 2 := fun θ hθ x => by
    obtain ⟨h0, h1⟩ := hs_sub θ hθ; dsimp only [g]; nlinarith [hh_hi x]
  have hW_nn : ∀ θ ∈ s, ∀ x, 0 ≤ W θ x := fun θ hθ x =>
    div_nonneg (by linarith [hh_hi x]) (hg_pos θ hθ x).le
  have hW_hi : ∀ θ ∈ s, ∀ x, W θ x ≤ 2 / (1 - θ₀) := fun θ hθ x =>
    div_le_div₀ (by positivity) (by linarith [hh_lo x]) (by linarith) (hg_lo θ hθ x)
  have hV_lo : ∀ θ ∈ s, ∀ y, (1 - θ₀) ^ d' / 2 ≤ V θ y := fun θ hθ y => by
    obtain ⟨h0, h1⟩ := hs_sub θ hθ
    have hp1 : (1 - θ₀) ^ d' ≤ ∏ i : Fin d', g θ (y i) := by
      calc (1 - θ₀) ^ d' = ∏ _i : Fin d', (1 - θ₀) := by simp
        _ ≤ ∏ i : Fin d', g θ (y i) :=
          Finset.prod_le_prod₀ (fun _ _ => by linarith) (fun i _ => hg_lo θ hθ (y i))
    have hp2 : 0 ≤ θ * ∏ i : Fin d', (1 - h (y i)) :=
      mul_nonneg h0.le (Finset.prod_nonneg fun i _ => by linarith [hh_hi (y i)])
    have hnum_nn : 0 ≤ ∏ i : Fin d', g θ (y i) + θ * ∏ i : Fin d', (1 - h (y i)) :=
      add_nonneg (Finset.prod_nonneg fun i _ => (hg_pos θ hθ (y i)).le) hp2
    exact div_le_div₀ hnum_nn (by linarith) (by linarith) (by linarith)
  have hV_pos : ∀ θ ∈ s, ∀ y, 0 < V θ y := fun θ hθ y =>
    lt_of_lt_of_le (div_pos (pow_pos (by linarith) _) two_pos) (hV_lo θ hθ y)
  have hgP_le : ∀ θ ∈ s, ∀ y : Fin d' → α, ∏ i : Fin d', g θ (y i) ≤ 2 ^ d' := fun θ hθ y =>
    (Finset.prod_le_prod₀ (s := Finset.univ)
      (fun i _ => (hg_pos θ hθ (y i)).le) (fun i _ => hg_hi θ hθ (y i))).trans_eq (by simp)
  have hWP_le : ∀ θ ∈ s, ∀ y : Fin d' → α, ∏ i : Fin d', W θ (y i) ≤ (2 / (1 - θ₀)) ^ d' :=
    fun θ hθ y => (Finset.prod_le_prod₀ (s := Finset.univ)
      (fun i _ => hW_nn θ hθ (y i)) (fun i _ => hW_hi θ hθ (y i))).trans_eq (by simp [div_pow])
  have hV_hi : ∀ θ ∈ s, ∀ y, V θ y ≤ 2 * 2 ^ d' := fun θ hθ y => by
    obtain ⟨h0, h1⟩ := hs_sub θ hθ
    have hp1 : ∏ i : Fin d', g θ (y i) ≤ 2 ^ d' := hgP_le θ hθ y
    have hp2 : ∏ i : Fin d', (1 - h (y i)) ≤ 2 ^ d' :=
      (Finset.prod_le_prod₀ (s := Finset.univ) (f := fun i : Fin d' => 1 - h (y i))
        (g := fun _ => (2 : ℝ))
        (fun i _ => by linarith [hh_hi (y i)]) (fun i _ => by linarith [hh_lo (y i)])).trans_eq
        (by simp)
    have hnum_nn : 0 ≤ ∏ i : Fin d', g θ (y i) + θ * ∏ i : Fin d', (1 - h (y i)) :=
      add_nonneg (Finset.prod_nonneg fun i _ => (hg_pos θ hθ (y i)).le)
        (mul_nonneg h0.le (Finset.prod_nonneg fun i _ => by linarith [hh_hi (y i)]))
    exact (div_le_self hnum_nn (by linarith)).trans
      (by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) d'])
  have hV_deriv : ∀ θ ∈ s, ∀ y, HasDerivAt (fun t => V t y) (V' θ y) θ := fun θ hθ y => by
    obtain ⟨h0, h1⟩ := hs_sub θ hθ
    have hA := hasDerivAt_prod_linear Finset.univ (fun i => h (y i)) θ
      (fun i _ => (hg_pos θ hθ (y i)).ne')
    have hB : HasDerivAt (fun t => t * ∏ i : Fin d', (1 - h (y i)))
        (∏ i : Fin d', (1 - h (y i))) θ := by
      simpa using (hasDerivAt_id' θ).mul_const (∏ i : Fin d', (1 - h (y i)))
    have hden : HasDerivAt (fun t : ℝ => 1 + t) 1 θ := (hasDerivAt_id' θ).const_add 1
    convert (hA.fun_add hB).fun_div hden (by linarith) using 1
    have hprodW : (∏ i : Fin d', g θ (y i)) * (∏ i : Fin d', W θ (y i)) =
        ∏ i : Fin d', (1 - h (y i)) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => mul_div_cancel₀ _ (hg_pos θ hθ (y i)).ne'
    have hsumW : (1 + θ) * ∑ i : Fin d', h (y i) / (1 + θ * h (y i)) =
        (d' : ℝ) - ∑ i : Fin d', W θ (y i) := by
      rw [Finset.mul_sum]
      have hterm : ∀ i : Fin d', (1 + θ) * (h (y i) / (1 + θ * h (y i))) = 1 - W θ (y i) :=
        fun i => by
          have hgne : 1 + θ * h (y i) ≠ 0 := (hg_pos θ hθ (y i)).ne'
          dsimp only [W]; field_simp [hgne]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    dsimp only [V', Bfn]
    have h1θ : (1 + θ) ^ 2 ≠ 0 := by positivity
    field_simp [h1θ]
    calc (∏ i, g θ (y i)) * ((∏ i, W θ (y i)) - ∑ i, W θ (y i) + (d' : ℝ) - 1)
        = (∏ i, g θ (y i)) * ((d' : ℝ) - ∑ i, W θ (y i)) +
            (∏ i, g θ (y i)) * (∏ i, W θ (y i)) - (∏ i, g θ (y i)) := by ring
      _ = (∏ i, g θ (y i)) * ((1 + θ) * ∑ i, h (y i) / (1 + θ * h (y i))) +
            (∏ i, (1 - h (y i))) - (∏ i, g θ (y i)) := by rw [← hsumW, hprodW]
      _ = (1 + θ) * ((∏ i, (1 + θ * h (y i))) * (∑ i, h (y i) / (1 + θ * h (y i))) +
            ∏ i, (1 - h (y i))) -
          (∏ i, (1 + θ * h (y i)) + θ * ∏ i, (1 - h (y i))) := by dsimp only [g]; ring
  let Φ : ℝ → (Fin d' → α) → ℝ := fun θ y => V θ y * Real.log (V θ y)
  let Φ' : ℝ → (Fin d' → α) → ℝ := fun θ y => V' θ y * (Real.log (V θ y) + 1)
  let F : ℝ → ℝ := fun θ => ∫ y, Φ θ y ∂P
  have hΦ_deriv : ∀ θ ∈ s, ∀ y, HasDerivAt (fun t => Φ t y) (Φ' θ y) θ := fun θ hθ y => by
    have hv := hV_deriv θ hθ y; have hvp := (hV_pos θ hθ y).ne'
    convert hv.fun_mul (hv.log hvp) using 1; dsimp only [Φ']; field_simp [hvp]
  let cmin : ℝ := (1 - θ₀) ^ d' / 2
  let Mlog : ℝ := |Real.log cmin| + |Real.log (2 * 2 ^ d')| + 1
  let Mv : ℝ := 2 ^ d' * ((2 / (1 - θ₀)) ^ d' + (d' : ℝ) * (2 / (1 - θ₀)) + (d' : ℝ) + 1)
  have hlogV_abs : ∀ θ ∈ s, ∀ y, |Real.log (V θ y)| ≤ |Real.log cmin| + |Real.log (2 * 2 ^ d')| :=
    fun θ hθ y => abs_le.mpr
      ⟨by linarith [Real.log_le_log (by positivity) (hV_lo θ hθ y),
          neg_abs_le (Real.log cmin), abs_nonneg (Real.log (2 * 2 ^ d'))],
        by linarith [Real.log_le_log (hV_pos θ hθ y) (hV_hi θ hθ y),
          le_abs_self (Real.log (2 * 2 ^ d')), abs_nonneg (Real.log cmin)]⟩
  have hΦ'_bound : ∀ θ ∈ s, ∀ y, ‖Φ' θ y‖ ≤ Mv * Mlog := fun θ hθ y => by
    obtain ⟨h0, h1⟩ := hs_sub θ hθ
    rw [Real.norm_eq_abs, abs_mul]
    have hlog_le : |Real.log (V θ y) + 1| ≤ Mlog :=
      (abs_add_le _ _).trans (by rw [abs_one]; linarith [hlogV_abs θ hθ y])
    have hB_le : |Bfn θ y| ≤ Mv := by
      dsimp only [Bfn]; rw [abs_mul]
      have hgP : |∏ i : Fin d', g θ (y i)| ≤ 2 ^ d' := by
        rw [abs_of_pos (Finset.prod_pos fun i _ => hg_pos θ hθ (y i))]; exact hgP_le θ hθ y
      have hWP : |∏ i : Fin d', W θ (y i)| ≤ (2 / (1 - θ₀)) ^ d' := by
        rw [abs_of_nonneg (Finset.prod_nonneg fun i _ => hW_nn θ hθ (y i))]; exact hWP_le θ hθ y
      have hWS : |∑ i : Fin d', W θ (y i)| ≤ (d' : ℝ) * (2 / (1 - θ₀)) := by
        rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => hW_nn θ hθ (y i))]
        simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hW_hi θ hθ (y i)
      have hbr : |(∏ i : Fin d', W θ (y i)) - (∑ i : Fin d', W θ (y i)) + (d' : ℝ) - 1| ≤
          (2 / (1 - θ₀)) ^ d' + (d' : ℝ) * (2 / (1 - θ₀)) + (d' : ℝ) + 1 := by
        have h1' := abs_sub_le
          ((∏ i : Fin d', W θ (y i)) - (∑ i : Fin d', W θ (y i)) + (d' : ℝ)) 0 1
        have h2' := abs_add_le ((∏ i : Fin d', W θ (y i)) - (∑ i : Fin d', W θ (y i))) (d' : ℝ)
        have h3' := abs_sub (∏ i : Fin d', W θ (y i)) (∑ i : Fin d', W θ (y i))
        have hd'a : |(d' : ℝ)| = (d' : ℝ) := abs_of_nonneg (Nat.cast_nonneg d')
        rw [sub_zero, zero_sub, abs_neg, abs_one] at h1'; linarith
      exact mul_le_mul hgP hbr (abs_nonneg _) (by positivity)
    have hV'_le : |V' θ y| ≤ Mv := by
      dsimp only [V']; rw [abs_div, abs_of_pos (by positivity : 0 < (1 + θ) ^ 2)]
      exact (div_le_self (abs_nonneg _) (by nlinarith)).trans hB_le
    exact mul_le_mul hV'_le hlog_le (abs_nonneg _) (by positivity)
  have hg_meas : ∀ θ, Measurable (g θ) := fun θ =>
    measurable_const.add (measurable_const.mul hh_meas)
  have hW_meas : ∀ θ, Measurable (W θ) := fun θ => (measurable_const.sub hh_meas).div (hg_meas θ)
  have hV_meas : ∀ θ, Measurable (V θ) := fun θ =>
    ((Finset.measurable_prod Finset.univ fun i _ => (hg_meas θ).comp (measurable_pi_apply i)).add
      (measurable_const.mul (Finset.measurable_prod Finset.univ fun i _ =>
        (measurable_const.sub hh_meas).comp (measurable_pi_apply i)))).div measurable_const
  have hV'_meas : ∀ θ, Measurable (V' θ) := fun θ =>
    ((Finset.measurable_prod Finset.univ fun i _ => (hg_meas θ).comp (measurable_pi_apply i)).mul
      (((Finset.measurable_prod Finset.univ fun i _ => (hW_meas θ).comp (measurable_pi_apply i)).sub
        (Finset.measurable_sum Finset.univ fun i _ =>
          (hW_meas θ).comp (measurable_pi_apply i))).add measurable_const |>.sub
        measurable_const)).div measurable_const
  have hΦ_meas : ∀ θ, Measurable (Φ θ) := fun θ =>
    (hV_meas θ).mul (Real.measurable_log.comp (hV_meas θ))
  have hΦ'_meas : ∀ θ, Measurable (Φ' θ) := fun θ =>
    (hV'_meas θ).mul ((Real.measurable_log.comp (hV_meas θ)).add measurable_const)
  have hF_deriv : ∀ θ ∈ s, HasDerivAt F (∫ y, Φ' θ y ∂P) θ := fun θ hθ => by
    have hΦ_int : Integrable (Φ θ) P := Integrable.of_bound (hΦ_meas θ).aestronglyMeasurable
      (2 * 2 ^ d' * Mlog) (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hV_pos θ hθ y)]
        exact mul_le_mul (hV_hi θ hθ y) (by linarith [hlogV_abs θ hθ y])
          (abs_nonneg _) (by positivity))
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (isOpen_Ioo.mem_nhds hθ)
      (Eventually.of_forall fun t => (hΦ_meas t).aestronglyMeasurable) hΦ_int
      (hΦ'_meas θ).aestronglyMeasurable (ae_of_all _ fun y t ht => hΦ'_bound t ht y)
      (integrable_const (Mv * Mlog)) (ae_of_all _ fun y t ht => hΦ_deriv t ht y)).2
  have hIcc_sub : Set.Icc θ₀ θ₁ ⊆ s := fun θ hθ => ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  obtain ⟨c, hc_mem, hslope⟩ := exists_hasDerivAt_eq_slope F (fun θ => ∫ y, Φ' θ y ∂P) hθ₀_lt_θ₁
    (fun θ hθ => (hF_deriv θ (hIcc_sub hθ)).continuousAt.continuousWithinAt)
    (fun θ hθ => hF_deriv θ (hIcc_sub ⟨hθ.1.le, hθ.2.le⟩))
  have hpos : 0 < ∫ y, Φ' c y ∂P :=
    hardcore_vertex_deriv_pos m hθ₀_pos hθ₀_lt_1 (by linarith [hc_mem.1]) (by linarith [hc_mem.2])
      hh_meas hh_lo hh_hi hh_int hh_ne0
  rw [hslope] at hpos
  exact sub_pos.mp (by nlinarith [div_mul_cancel₀ (F θ₁ - F θ₀) (sub_ne_zero.mpr hθ₀_lt_θ₁.ne')])

/-- **Strict monotonicity of the hardcore Bethe functional (Lemma 4.17, core step)**:
for `d ≥ 2`, `0 < α < α' < 1/2`, and any non-Dirac `ν ∈ 𝒫_{π_α}`, there exists `ν' ∈ 𝒫_{π_{α'}}`
with `ℬ_{d,α}(ν) < ℬ_{d,α'}(ν')`. -/
theorem hardcore_betheFunctional_strictMono {d : ℕ} (hd : 2 ≤ d) {α α' : ℝ}
    (hα0 : 0 < α) (hαα' : α < α') (hα'2 : α' < 1 / 2)
    {ν : ProbabilityMeasure (Simplex Bool)}
    (hν : ν ∈ CavityMessageDist (fun a => ((hardcoreKernel d).π (α : ℂ) a).re))
    (hne : ∀ π₀ : Simplex Bool,
      π₀.1 = (fun a => ((hardcoreKernel d).π (α : ℂ) a).re) → ν ≠ diracMessageDist π₀) :
    ∃ ν' ∈ CavityMessageDist (fun a => ((hardcoreKernel d).π (α' : ℂ) a).re),
      betheFunctionalInt (hardcoreKernel d) d α ν <
        betheFunctionalInt (hardcoreKernel d) d α' ν' := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  let d' : ℕ := m + 2
  let θ₀ : ℝ := α / (1 - α)
  let θ₁ : ℝ := α' / (1 - α')
  have hθ₀_pos : 0 < θ₀ := div_pos hα0 (by linarith)
  have hθ₀_lt_θ₁ : θ₀ < θ₁ := by
    simp only [θ₀, θ₁]; rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hθ₁_lt_1 : θ₁ < 1 := by simp only [θ₁]; rw [div_lt_one (by linarith)]; linarith
  have hθ₀_lt_1 : θ₀ < 1 := hθ₀_lt_θ₁.trans hθ₁_lt_1
  have hα_eq : θ₀ / (1 + θ₀) = α := by
    simp only [θ₀]; field_simp [show 1 - α ≠ 0 by linarith]; ring
  have hα'_eq : θ₁ / (1 + θ₁) = α' := by
    simp only [θ₁]; field_simp [show 1 - α' ≠ 0 by linarith]; ring
  let h : Simplex Bool → ℝ := fun x => (1 + θ₀) * x.1 true - θ₀
  have hh_meas : Measurable h :=
    ((continuous_const.mul (continuous_simplex_coord true)).sub continuous_const).measurable
  have hh_lo : ∀ x : Simplex Bool, -θ₀ ≤ h x := fun x => by
    have := x.2.1 true; dsimp only [h]; nlinarith
  have hh_hi : ∀ x : Simplex Bool, h x ≤ 1 := fun x => by
    have := simplex_coord_le_one x true; dsimp only [h]; nlinarith
  have hh_int : ∫ x, h x ∂(ν : Measure (Simplex Bool)) = 0 := by
    have hct : Integrable (fun x : Simplex Bool => x.1 true) (ν : Measure (Simplex Bool)) :=
      Integrable.of_bound (continuous_simplex_coord true).aestronglyMeasurable 1
        (ae_of_all _ fun x => by
          rw [Real.norm_of_nonneg (x.2.1 true)]; exact simplex_coord_le_one x true)
    simp only [h]
    rw [integral_sub (hct.const_mul _) (integrable_const _), integral_const_mul, integral_const,
      probReal_univ, one_smul, hν true]
    dsimp only; rw [(hardcoreKernel_π_re d' α).2]
    simp only [θ₀]; field_simp [show 1 - α ≠ 0 by linarith]; ring
  have hh_int' : Integrable h (ν : Measure (Simplex Bool)) := Integrable.of_bound
    hh_meas.aestronglyMeasurable 2 (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith [hh_lo x], by linarith [hh_hi x]⟩)
  have hh_ne0 : ¬ (∀ᵐ x ∂(ν : Measure (Simplex Bool)), h x = 0) := by
    intro hae
    let π₀ : Simplex Bool := ⟨fun a => ((hardcoreKernel d').π (α : ℂ) a).re,
      fun a => by cases a <;> simp <;> linarith, by rw [Fintype.sum_bool]; simp⟩
    obtain ⟨a, ha⟩ := exists_sq_integral_pos_of_ne_dirac (hne π₀ rfl)
    have hae0 : ∀ᵐ x ∂(ν : Measure (Simplex Bool)), (x.1 a - π₀.1 a) ^ 2 = 0 := by
      filter_upwards [hae] with x hx
      have hxt : x.1 true = α := by
        have : (1 + θ₀) * x.1 true = θ₀ := by dsimp only [h] at hx; linarith
        rw [← hα_eq]; exact eq_div_of_mul_eq (by linarith) (by linarith)
      have hxf : x.1 false = 1 - α := by
        have := x.2.2; rw [Fintype.sum_bool] at this; linarith
      cases a <;> simp [π₀, hxt, hxf]
    rw [integral_congr_ae hae0, integral_zero] at ha; exact lt_irrefl 0 ha
  have hF_lt := hardcore_vertex_strictMono (μ := (ν : Measure (Simplex Bool))) m
    hθ₀_pos hθ₀_lt_θ₁ hθ₁_lt_1 hh_meas hh_lo hh_hi hh_int hh_ne0
  let T : Simplex Bool → Simplex Bool := fun x =>
    ⟨fun b => if b then (h x + θ₁) / (1 + θ₁) else (1 - h x) / (1 + θ₁),
      fun b => by
        cases b
        · exact div_nonneg (by linarith [hh_hi x]) (by linarith)
        · exact div_nonneg (by linarith [hh_lo x]) (by linarith),
      by rw [Fintype.sum_bool]; simp only [↓reduceIte, Bool.false_eq_true]
         field_simp [show 1 + θ₁ ≠ 0 by linarith]; ring⟩
  have hT_meas : Measurable T := by
    refine Continuous.measurable (Continuous.subtype_mk (continuous_pi fun b => ?_) _)
    cases b
    · exact (continuous_const.sub ((continuous_const.mul (continuous_simplex_coord true)).sub
        continuous_const)).div_const _
    · exact (((continuous_const.mul (continuous_simplex_coord true)).sub
        continuous_const).add continuous_const).div_const _
  let ν' : ProbabilityMeasure (Simplex Bool) :=
    ⟨(ν : Measure (Simplex Bool)).map T,
      ⟨by rw [Measure.map_apply hT_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩⟩
  have hν'_mem : ν' ∈ CavityMessageDist (fun a => ((hardcoreKernel d').π (α' : ℂ) a).re) :=
    fun a => by
      change ∫ y, y.1 a ∂((ν : Measure (Simplex Bool)).map T) = _
      rw [integral_map hT_meas.aemeasurable (continuous_simplex_coord a).aestronglyMeasurable]
      cases a
      · simp only [T, Bool.false_eq_true, ↓reduceIte, (hardcoreKernel_π_re d' α').1]
        rw [integral_div, integral_sub (integrable_const 1) hh_int', integral_const, probReal_univ,
          one_smul, hh_int, sub_zero, ← hα'_eq]
        field_simp [show 1 + θ₁ ≠ 0 by linarith]; ring
      · simp only [T, ↓reduceIte, (hardcoreKernel_π_re d' α').2]
        rw [integral_div, integral_add hh_int' (integrable_const θ₁), hh_int, zero_add,
          integral_const, probReal_univ, one_smul, hα'_eq]
  have hTh : ∀ x : Simplex Bool, (1 + θ₁) * (T x).1 true - θ₁ = h x := fun x => by
    simp only [T, ↓reduceIte]; field_simp [show 1 + θ₁ ≠ 0 by linarith]; ring
  have hV_α : ∀ μ : Fin d' → Simplex Bool,
      cavityVertexFactor (hardcoreKernel d') d' α μ =
        (∏ i : Fin d', (1 + θ₀ * h (μ i)) + θ₀ * ∏ i : Fin d', (1 - h (μ i))) / (1 + θ₀) :=
    fun μ => by
      have := (hardcore_factors_h d' d' hθ₀_pos hθ₀_lt_1 μ (μ ⟨0, by omega⟩) (μ ⟨0, by omega⟩)).1
      rwa [hα_eq] at this
  have hV_α' : ∀ μ : Fin d' → Simplex Bool,
      cavityVertexFactor (hardcoreKernel d') d' α' (fun i => T (μ i)) =
        (∏ i : Fin d', (1 + θ₁ * h (μ i)) + θ₁ * ∏ i : Fin d', (1 - h (μ i))) / (1 + θ₁) :=
    fun μ => by
      have := (hardcore_factors_h d' d' (hθ₀_pos.trans hθ₀_lt_θ₁) hθ₁_lt_1
        (fun i => T (μ i)) (T (μ ⟨0, by omega⟩)) (T (μ ⟨0, by omega⟩))).1
      simp only [hα'_eq, hTh] at this; exact this
  have hE_eq : ∀ μ₁ μ₂ : Simplex Bool,
      cavityEdgeFactor (hardcoreKernel d') α' (T μ₁) (T μ₂) =
        cavityEdgeFactor (hardcoreKernel d') α μ₁ μ₂ := fun μ₁ μ₂ => by
    have h1 := (hardcore_factors_h d' d' hθ₀_pos hθ₀_lt_1 (fun _ => μ₁) μ₁ μ₂).2
    have h2 := (hardcore_factors_h d' d' (hθ₀_pos.trans hθ₀_lt_θ₁) hθ₁_lt_1
      (fun _ => T μ₁) (T μ₁) (T μ₂)).2
    simp only [hα_eq] at h1; simp only [hα'_eq, hTh] at h2; rw [h1, h2]
  have hV_meas_fn : Measurable (fun μ : Fin d' → Simplex Bool =>
      cavityVertexFactor (hardcoreKernel d') d' α' μ *
        Real.log (cavityVertexFactor (hardcoreKernel d') d' α' μ)) := by
    have hmV : Measurable (cavityVertexFactor (hardcoreKernel d') d' α') := by
      unfold cavityVertexFactor
      exact Finset.measurable_sum Finset.univ fun a _ => measurable_const.mul
        (Finset.measurable_prod Finset.univ fun i _ => Finset.measurable_sum Finset.univ fun b _ =>
          measurable_const.mul
            ((continuous_simplex_coord b).measurable.comp (measurable_pi_apply i)))
    exact hmV.mul (Real.measurable_log.comp hmV)
  have hE_meas_fn : Measurable (fun p : Simplex Bool × Simplex Bool =>
      cavityEdgeFactor (hardcoreKernel d') α' p.1 p.2 *
        Real.log (cavityEdgeFactor (hardcoreKernel d') α' p.1 p.2)) := by
    have hmE : Measurable (fun p : Simplex Bool × Simplex Bool =>
        cavityEdgeFactor (hardcoreKernel d') α' p.1 p.2) := by
      unfold cavityEdgeFactor
      exact Finset.measurable_sum Finset.univ fun a _ =>
        Finset.measurable_sum Finset.univ fun b _ =>
          (((continuous_simplex_coord a).measurable.comp measurable_fst).mul measurable_const).mul
            ((continuous_simplex_coord b).measurable.comp measurable_snd)
    exact hmE.mul (Real.measurable_log.comp hmE)
  refine ⟨ν', hν'_mem, ?_⟩
  unfold betheFunctionalInt
  have hv0 : ∫ μ : Fin d' → Simplex Bool,
      cavityVertexFactor (hardcoreKernel d') d' α μ *
        Real.log (cavityVertexFactor (hardcoreKernel d') d' α μ)
      ∂Measure.pi (fun _ : Fin d' => (ν : Measure (Simplex Bool))) =
    ∫ μ : Fin d' → Simplex Bool,
      ((∏ i : Fin d', (1 + θ₀ * h (μ i)) + θ₀ * ∏ i : Fin d', (1 - h (μ i))) / (1 + θ₀)) *
        Real.log ((∏ i : Fin d', (1 + θ₀ * h (μ i)) +
          θ₀ * ∏ i : Fin d', (1 - h (μ i))) / (1 + θ₀))
      ∂Measure.pi (fun _ : Fin d' => (ν : Measure (Simplex Bool))) := by simp_rw [hV_α]
  have hv1 : ∫ μ : Fin d' → Simplex Bool,
      cavityVertexFactor (hardcoreKernel d') d' α' μ *
        Real.log (cavityVertexFactor (hardcoreKernel d') d' α' μ)
      ∂Measure.pi (fun _ : Fin d' => (ν' : Measure (Simplex Bool))) =
    ∫ μ : Fin d' → Simplex Bool,
      ((∏ i : Fin d', (1 + θ₁ * h (μ i)) + θ₁ * ∏ i : Fin d', (1 - h (μ i))) / (1 + θ₁)) *
        Real.log ((∏ i : Fin d', (1 + θ₁ * h (μ i)) +
          θ₁ * ∏ i : Fin d', (1 - h (μ i))) / (1 + θ₁))
      ∂Measure.pi (fun _ : Fin d' => (ν : Measure (Simplex Bool))) := by
    change ∫ μ, _ ∂Measure.pi (fun _ : Fin d' => (ν : Measure (Simplex Bool)).map T) = _
    rw [integral_pi_map hT_meas d' hV_meas_fn.aestronglyMeasurable]
    simp_rw [hV_α']
  have he1 : ∫ p : Simplex Bool × Simplex Bool,
      cavityEdgeFactor (hardcoreKernel d') α' p.1 p.2 *
        Real.log (cavityEdgeFactor (hardcoreKernel d') α' p.1 p.2)
      ∂((ν' : Measure (Simplex Bool)).prod (ν' : Measure (Simplex Bool))) =
    ∫ p : Simplex Bool × Simplex Bool,
      cavityEdgeFactor (hardcoreKernel d') α p.1 p.2 *
        Real.log (cavityEdgeFactor (hardcoreKernel d') α p.1 p.2)
      ∂((ν : Measure (Simplex Bool)).prod (ν : Measure (Simplex Bool))) := by
    change ∫ p, _ ∂(((ν : Measure (Simplex Bool)).map T).prod
      ((ν : Measure (Simplex Bool)).map T)) = _
    rw [integral_prod_map hT_meas hE_meas_fn.aestronglyMeasurable]
    simp_rw [hE_eq]
  change (∫ μ, _ ∂Measure.pi (fun _ : Fin d' => (ν : Measure (Simplex Bool)))) - _ < _
  rw [hv0, hv1, he1]; linarith

/-- **Hardcore monotonicity of variational RS (Lemma 4.17)**:
if `IsVariationalRS (hardcoreKernel d) d α'` holds at `α' ∈ (0, 1/2)`, then it holds for all
`α ∈ (0, α']`. -/
theorem hardcore_isVariationalRS_antitone {d : ℕ} (hd : 2 ≤ d) {α α' : ℝ}
    (hα0 : 0 < α) (hαα' : α ≤ α') (hα'2 : α' < 1 / 2)
    (hRS : IsVariationalRS (hardcoreKernel d) (d : ℝ) α') :
    IsVariationalRS (hardcoreKernel d) (d : ℝ) α := by
  rcases hαα'.eq_or_lt with rfl | hlt
  · exact hRS
  · intro ν hν
    rw [betheFunctional_natCast]
    by_cases hdir : ∃ π₀ : Simplex Bool,
        π₀.1 = (fun a => ((hardcoreKernel d).π (α : ℂ) a).re) ∧ ν = diracMessageDist π₀
    · rcases hdir with ⟨π₀, hπ₀, rfl⟩
      have h0 := betheFunctional_dirac (hardcoreKernel d) (hardcoreKernel_P_im d α)
        (fun a => by cases a <;> simp <;> linarith)
        (by rw [Fintype.sum_bool]; simp) (d : ℝ)
      have hEq : π₀ = ⟨fun a => ((hardcoreKernel d).π (α : ℂ) a).re,
          fun a => by cases a <;> simp <;> linarith,
          by rw [Fintype.sum_bool]; simp⟩ := Subtype.ext hπ₀
      rw [hEq, ← betheFunctional_natCast, h0]
    · push Not at hdir
      obtain ⟨ν', hν', hlt'⟩ := hardcore_betheFunctional_strictMono hd hα0 hlt hα'2 hν hdir
      have hle' := hRS ν' hν'
      rw [betheFunctional_natCast] at hle'
      linarith

/-- **Lemma 4.17 (hardcore variational conditions)**: if `d ≥ 2`, `0 < α < α' < 1/2`, and
`IsVariationalRS (hardcoreKernel d) d α'`, then both Condition 1 (`UniqueVariationalMaximizer`)
and Condition 2 (`StrictKS`) hold at `(d, α)`. -/
theorem hardcore_variational_conditions {d : ℕ} (hd : 2 ≤ d) {α α' : ℝ}
    (hα0 : 0 < α) (hαα' : α < α') (hα'2 : α' < 1 / 2)
    (hRS : IsVariationalRS (hardcoreKernel d) (d : ℝ) α') :
    UniqueVariationalMaximizer (hardcoreKernel d) d α ∧ StrictKS (hardcoreKernel d) d α := by
  refine ⟨fun ν hν hne => ?_, ?_⟩
  · obtain ⟨ν', hν', hlt⟩ := hardcore_betheFunctional_strictMono hd hα0 hαα' hα'2 hν hne
    have hle := hRS ν' hν'
    rw [betheFunctional_natCast] at hle
    linarith
  · rw [strictKS_hardcore_iff d hα0 (hαα'.trans hα'2)]
    have hα'C : (α' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hα0.trans hαα').ne'
    have h1α'C : (1 : ℂ) - (α' : ℂ) ≠ 0 := by exact_mod_cast (show (1 : ℝ) - α' ≠ 0 by linarith)
    have horth : ∑ a : Bool, (hardcoreKernel d).π (α' : ℂ) a *
        (if a then (1 - (α' : ℂ)) else -(α' : ℂ)) = 0 := by
      simp only [Fintype.sum_bool, hardcoreKernel_π_false, hardcoreKernel_π_true, ↓reduceIte,
        Bool.false_eq_true]; ring
    have heig : IsNonconstantEigenvalue (hardcoreKernel d) (α' : ℂ) (hardcoreKappa (α' : ℂ)) :=
      ⟨fun b => if b then (1 - (α' : ℂ)) else -(α' : ℂ),
        fun h0 => hα'C (neg_eq_zero.mp (by simpa using congrFun h0 false)),
        horth, hardcoreKernel_eigenvalue d hα'C h1α'C horth⟩
    have hks' := ks_le_one_of_isVariationalRS_nat (hardcoreKernel d) (by omega)
      (hardcoreKernel_P_im d α')
      (fun a => by cases a <;> simp <;> linarith)
      (by rw [Fintype.sum_bool]; simp) hRS heig
    have hnorm : ‖hardcoreKappa (α' : ℂ)‖ = α' / (1 - α') := by
      have hEq : hardcoreKappa (α' : ℂ) = ((-α' / (1 - α') : ℝ) : ℂ) := by simp [hardcoreKappa]
      rw [hEq, Complex.norm_real, Real.norm_eq_abs, neg_div, abs_neg,
        abs_of_pos (div_pos (hα0.trans hαα') (by linarith))]
    rw [hnorm] at hks'
    have hratio : α / (1 - α) < α' / (1 - α') := by
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
    have hsq : (α / (1 - α)) ^ 2 < (α' / (1 - α')) ^ 2 :=
      pow_lt_pow_left₀ hratio (div_nonneg hα0.le (by linarith)) two_ne_zero
    have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd; linarith
    exact (mul_lt_mul_of_pos_left hsq hd1).trans_le hks'

end HardcoreVariational

end Papers.arxiv_2610_40510
