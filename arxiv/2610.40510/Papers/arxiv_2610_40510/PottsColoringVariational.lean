module
/- Source paper attribution: Formalization of: Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold",
arXiv:2610.40510v2, https://arxiv.org/abs/2610.40510 (author-contributed under the Google CLA and
Apache-2.0). -/

public import Papers.arxiv_2610_40510.VariationalCore

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Potts and Proper Coloring Variational Conditions

Formalization of Lemma 4.17 (`lem:model-variational-conditions`, antiferromagnetic Potts model) and
Lemma 4.27 (`lem:coloring-variational-conditions`, proper `q`-colorings at `β = 0`) from Section 4
of Chen–Wang–Zhang (arXiv:2610.40510v2).
-/

public section

namespace Papers.arxiv_2610_40510

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators ENNReal Finset ProbabilityTheory

/-! ### 1. Private product-measure and entropy helpers -/

section PrivateHelpers

private lemma pc_pi_map_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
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

private lemma pc_integral_pi_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {T : α → β} (hT : Measurable T) (k : ℕ)
    {f : (Fin k → β) → ℝ} (hf : AEStronglyMeasurable f (Measure.pi (fun _ : Fin k => μ.map T))) :
    ∫ y : Fin k → β, f y ∂Measure.pi (fun _ : Fin k => μ.map T) =
      ∫ x : Fin k → α, f (fun i => T (x i)) ∂Measure.pi (fun _ : Fin k => μ) := by
  have hmeas : Measurable (fun (x : Fin k → α) (i : Fin k) => T (x i)) :=
    measurable_pi_iff.mpr fun i => hT.comp (measurable_pi_apply i)
  rw [pc_pi_map_eq hT k] at hf ⊢
  exact integral_map hmeas.aemeasurable hf

private lemma pc_integral_prod_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {T : α → β} (hT : Measurable T)
    {f : β × β → ℝ} (hf : AEStronglyMeasurable f ((μ.map T).prod (μ.map T))) :
    ∫ p : β × β, f p ∂((μ.map T).prod (μ.map T)) =
      ∫ p : α × α, f (T p.1, T p.2) ∂(μ.prod μ) := by
  rw [Measure.map_prod_map μ μ hT hT] at hf ⊢
  exact integral_map (hT.prodMap hT).aemeasurable hf

private lemma pc_integral_pi_extract01 {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] (k : ℕ)
    {f : (Fin (k + 2) → α) → ℝ}
    (hf : Integrable f (Measure.pi (fun _ : Fin (k + 2) => μ))) :
    ∫ x : Fin (k + 2) → α, f x ∂Measure.pi (fun _ : Fin (k + 2) => μ) =
      ∫ z : Fin k → α,
        (∫ p : α × α, f ((0 : Fin (k + 2)).insertNth p.1 ((0 : Fin (k + 1)).insertNth p.2 z))
          ∂(μ.prod μ))
      ∂Measure.pi (fun _ : Fin k => μ) := by
  let e₁ := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) => α) (0 : Fin (k + 2))).symm
  let e₂ := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => α) (0 : Fin (k + 1))).symm
  let e : (Fin k → α) × (α × α) ≃ᵐ (Fin (k + 2) → α) :=
    (MeasurableEquiv.prodComm.trans
      (MeasurableEquiv.prodAssoc.trans ((MeasurableEquiv.refl α).prodCongr e₂))).trans e₁
  have hmp : MeasurePreserving e
      ((Measure.pi (fun _ : Fin k => μ)).prod (μ.prod μ))
      (Measure.pi (fun _ : Fin (k + 2) => μ)) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 2) => μ) (0 : Fin (k + 2))).symm.comp
      (((MeasurePreserving.id μ).prod
        (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => μ) (0 : Fin (k + 1))).symm).comp
        ((measurePreserving_prodAssoc μ μ (Measure.pi fun _ : Fin k => μ)).comp
          (Measure.measurePreserving_swap (μ := Measure.pi fun _ : Fin k => μ) (ν := μ.prod μ))))
  have hfe : Integrable (fun q => f (e q)) ((Measure.pi (fun _ : Fin k => μ)).prod (μ.prod μ)) :=
    (hmp.integrable_comp_emb e.measurableEmbedding).mpr hf
  rw [← hmp.integral_comp' f, integral_prod _ hfe]; rfl

private lemma pc_integral_pi_extract0 {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] (k : ℕ)
    {f : (Fin (k + 1) → α) → ℝ}
    (hf : Integrable f (Measure.pi (fun _ : Fin (k + 1) => μ))) :
    ∫ x : Fin (k + 1) → α, f x ∂Measure.pi (fun _ : Fin (k + 1) => μ) =
      ∫ z : Fin k → α, (∫ y : α, f ((0 : Fin (k + 1)).insertNth y z) ∂μ)
        ∂Measure.pi (fun _ : Fin k => μ) := by
  let e := (MeasurableEquiv.prodComm (α := Fin k → α) (β := α)).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => α) (0 : Fin (k + 1))).symm
  have hmp : MeasurePreserving e
      ((Measure.pi (fun _ : Fin k => μ)).prod μ)
      (Measure.pi (fun _ : Fin (k + 1) => μ)) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => μ) (0 : Fin (k + 1))).symm.comp
      (Measure.measurePreserving_swap (μ := Measure.pi fun _ : Fin k => μ) (ν := μ))
  have hfe : Integrable (fun q => f (e q)) ((Measure.pi (fun _ : Fin k => μ)).prod μ) :=
    (hmp.integrable_comp_emb e.measurableEmbedding).mpr hf
  rw [← hmp.integral_comp' f, integral_prod _ hfe]; rfl

private lemma abs_mul_log_le_sq {u C : ℝ} (hu : 0 ≤ u) (huC : u ≤ C) (hC : 1 ≤ C) :
    |u * Real.log u| ≤ C ^ 2 := by
  have hhi : u * Real.log u ≤ C ^ 2 := by
    have h1 := xlogx_sub_le_sq hu
    nlinarith [sq_nonneg u]
  have hlo : -(C ^ 2) ≤ u * Real.log u := by
    rcases le_or_gt u 1 with hu1 | hu1
    · have h1 := xlogx_sub_ge_quarter_sq hu (by linarith)
      nlinarith [sq_nonneg (u - 1)]
    · have hnn : 0 ≤ u * Real.log u := mul_nonneg hu (Real.log_nonneg hu1.le)
      nlinarith [sq_nonneg C]
  exact abs_le.mpr ⟨hlo, hhi⟩

private lemma conv_xlogx_with_one {c e : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (he : 0 ≤ e) :
    ((1 - c) + c * e) * Real.log ((1 - c) + c * e) ≤ c * (e * Real.log e) := by
  set u := (1 - c) + c * e
  have hu : 0 < u := by nlinarith
  have h1 := gibbs_ineq_pointwise (z := 1) (w := u) zero_le_one hu.le (fun h => absurd h hu.ne')
  have h2 := gibbs_ineq_pointwise (z := e) (w := u) he hu.le (fun h => absurd h hu.ne')
  rw [Real.log_one, mul_zero, one_mul, zero_sub] at h1
  have hcomb : (1 - c) * (1 - u) + c * (e - u) ≤
      (1 - c) * (-Real.log u) + c * (e * Real.log e - e * Real.log u) :=
    add_le_add (mul_le_mul_of_nonneg_left h1 (by linarith))
      (mul_le_mul_of_nonneg_left h2 hc0.le)
  have hlhs : (1 - c) * (1 - u) + c * (e - u) = 0 := by dsimp only [u]; ring
  have hrhs : (1 - c) * (-Real.log u) + c * (e * Real.log e - e * Real.log u) =
      c * (e * Real.log e) - u * Real.log u := by dsimp only [u]; ring
  linarith

end PrivateHelpers

/-! ### 2. Potts kernel structure, factor bounds, and strict edge entropy -/

section PottsStructure

/-- The edge-marginal matrix of `pottsKernel d q` does not depend on `d`. -/
theorem pottsKernel_P_eq (d₁ d₂ q : ℕ) (β : ℂ) (a b : Fin q) :
    (pottsKernel d₁ q).P β a b = (pottsKernel d₂ q).P β a b := rfl

-- A direct reflexivity proof after substituting the two Potts kernels forces kernel
-- replay to reduce integrals. Compare their integrands with the kernels still abstract.
private lemma betheFunctionalInt_of_P_eq {q : ℕ} (a b : BetheKernel (Fin q))
    (h : a.P = b.P) (k : ℕ) (β : ℝ) (ν : ProbabilityMeasure (Simplex (Fin q))) :
    betheFunctionalInt a k β ν = betheFunctionalInt b k β ν := by
  simp only [betheFunctionalInt, cavityVertexFactor, cavityEdgeFactor, BetheKernel.M,
    BetheKernel.π, h]

private lemma betheFunctional_of_P_eq {q : ℕ} (a b : BetheKernel (Fin q))
    (h : a.P = b.P) (r β : ℝ) (ν : ProbabilityMeasure (Simplex (Fin q))) :
    betheFunctional a r β ν = betheFunctional b r β ν := by
  simp only [betheFunctional, betheFunctionalInt_of_P_eq a b h]

private lemma variationalRS_of_P_eq {q : ℕ} (a b : BetheKernel (Fin q))
    (h : a.P = b.P) (r β : ℝ) : IsVariationalRS a r β ↔ IsVariationalRS b r β := by
  simp only [IsVariationalRS, BetheKernel.π, h, betheFunctional_of_P_eq a b h]

private lemma uniqueMax_of_P_eq {q : ℕ} (a b : BetheKernel (Fin q))
    (h : a.P = b.P) (d : ℕ) (β : ℝ) :
    UniqueVariationalMaximizer a d β ↔ UniqueVariationalMaximizer b d β := by
  simp only [UniqueVariationalMaximizer, BetheKernel.π, h, betheFunctionalInt_of_P_eq a b h]

private lemma strictKS_of_P_eq {q : ℕ} (a b : BetheKernel (Fin q))
    (h : a.P = b.P) (d : ℕ) (β : ℝ) : StrictKS a d β ↔ StrictKS b d β := by
  simp only [StrictKS, IsNonconstantEigenvalue, BetheKernel.K, BetheKernel.π, h]

/-- The Bethe functional of `pottsKernel d q` does not depend on the kernel's degree tag `d`. -/
theorem pottsKernel_betheFunctionalInt_eq (d₁ d₂ q k : ℕ) (β : ℝ)
    (ν : ProbabilityMeasure (Simplex (Fin q))) :
    betheFunctionalInt (pottsKernel d₁ q) k β ν =
      betheFunctionalInt (pottsKernel d₂ q) k β ν :=
  betheFunctionalInt_of_P_eq (pottsKernel d₁ q) (pottsKernel d₂ q) rfl k β ν

/-- The real-degree Bethe functional of `pottsKernel d q` is independent of `d`. -/
theorem pottsKernel_betheFunctional_eq (d₁ d₂ q : ℕ) (r β : ℝ)
    (ν : ProbabilityMeasure (Simplex (Fin q))) :
    betheFunctional (pottsKernel d₁ q) r β ν =
      betheFunctional (pottsKernel d₂ q) r β ν :=
  betheFunctional_of_P_eq (pottsKernel d₁ q) (pottsKernel d₂ q) rfl r β ν

/-- `IsVariationalRS (pottsKernel d q) r β` is independent of the kernel's degree tag `d`. -/
theorem pottsKernel_isVariationalRS_iff (d₁ d₂ q : ℕ) (r β : ℝ) :
    IsVariationalRS (pottsKernel d₁ q) r β ↔ IsVariationalRS (pottsKernel d₂ q) r β :=
  variationalRS_of_P_eq (pottsKernel d₁ q) (pottsKernel d₂ q) rfl r β

/-- `UniqueVariationalMaximizer (pottsKernel d₀ q) d β` is independent of `d₀`. -/
theorem pottsKernel_uniqueVariationalMaximizer_iff (d₁ d₂ q d : ℕ) (β : ℝ) :
    UniqueVariationalMaximizer (pottsKernel d₁ q) d β ↔
      UniqueVariationalMaximizer (pottsKernel d₂ q) d β :=
  uniqueMax_of_P_eq (pottsKernel d₁ q) (pottsKernel d₂ q) rfl d β

/-- `StrictKS (pottsKernel d₀ q) d β` is independent of `d₀`. -/
theorem pottsKernel_strictKS_iff (d₁ d₂ q d : ℕ) (β : ℝ) :
    StrictKS (pottsKernel d₁ q) d β ↔ StrictKS (pottsKernel d₂ q) d β :=
  strictKS_of_P_eq (pottsKernel d₁ q) (pottsKernel d₂ q) rfl d β

/-- At real `β`, the Potts edge-marginal matrix `P(β)` has zero imaginary part. -/
theorem pottsKernel_P_im (d q : ℕ) (β : ℝ) (a b : Fin q) :
    ((pottsKernel d q).P (β : ℂ) a b).im = 0 := by
  have hEq : (pottsKernel d q).P (β : ℂ) a b =
      (((if a = b then β else 1) / ((q : ℝ) * ((q : ℝ) - 1 + β)) : ℝ) : ℂ) := by
    simp only [pottsKernel]; split_ifs <;> push_cast <;> rfl
  rw [hEq, Complex.ofReal_im]

/-- At `q ≥ 2` and `β ≥ 0`, the real vertex marginal of `pottsKernel d q` is uniform `1 / q`. -/
theorem pottsKernel_π_re (d : ℕ) {q : ℕ} (hq : 2 ≤ q) {β : ℝ} (hβ0 : 0 ≤ β) (a : Fin q) :
    ((pottsKernel d q).π (β : ℂ) a).re = 1 / (q : ℝ) := by
  have hdenR : 0 < (q : ℝ) - 1 + β := by have : (2 : ℝ) ≤ q := Nat.cast_le.mpr hq; linarith
  have hdenC : (q : ℂ) - 1 + (β : ℂ) ≠ 0 := by exact_mod_cast hdenR.ne'
  rw [pottsKernel_π d (by omega) hdenC a]
  have hEq : (1 : ℂ) / (q : ℂ) = ((1 / (q : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  rw [hEq, Complex.ofReal_re]

/-- At `q ≥ 2` and `β ≥ 0`, the real interaction entry `M(β)_{ab}` is
`q * (if a = b then β else 1) / (q - 1 + β)`. -/
theorem pottsKernel_M_re (d : ℕ) {q : ℕ} (hq : 2 ≤ q) {β : ℝ} (hβ0 : 0 ≤ β) (a b : Fin q) :
    ((pottsKernel d q).M (β : ℂ) a b).re =
      (q : ℝ) * (if a = b then β else 1) / ((q : ℝ) - 1 + β) := by
  have hdenR : 0 < (q : ℝ) - 1 + β := by have : (2 : ℝ) ≤ q := Nat.cast_le.mpr hq; linarith
  have hdenC : (q : ℂ) - 1 + (β : ℂ) ≠ 0 := by exact_mod_cast hdenR.ne'
  rw [pottsKernel_M d (by omega) hdenC a b]
  have hEq : (q : ℂ) * (if a = b then (β : ℂ) else 1) / ((q : ℂ) - 1 + (β : ℂ)) =
      (((q : ℝ) * (if a = b then β else 1) / ((q : ℝ) - 1 + β) : ℝ) : ℂ) := by
    split_ifs <;> push_cast <;> rfl
  rw [hEq, Complex.ofReal_re]

/-- Application of the normalized Potts kernel `M(β)` to a simplex message `μ`. -/
theorem potts_M_apply (d : ℕ) {q : ℕ} (hq : 2 ≤ q) {β : ℝ} (hβ0 : 0 ≤ β)
    (a : Fin q) (μ : Simplex (Fin q)) :
    ∑ b : Fin q, ((pottsKernel d q).M (β : ℂ) a b).re * μ.1 b =
      1 + (q : ℝ) * (-(1 - β) / ((q : ℝ) - 1 + β)) * (μ.1 a - 1 / (q : ℝ)) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by positivity
  have hdenR : 0 < (q : ℝ) - 1 + β := by have : (2 : ℝ) ≤ q := Nat.cast_le.mpr hq; linarith
  simp_rw [pottsKernel_M_re d hq hβ0, div_mul_eq_mul_div, ← Finset.sum_div, mul_assoc,
    ← Finset.mul_sum]
  have hsum : ∑ b : Fin q, (if a = b then β else 1) * μ.1 b = 1 - (1 - β) * μ.1 a := by
    have hsplit : ∑ b : Fin q, (if a = b then β else 1) * μ.1 b =
        (∑ b : Fin q, if b = a then (β - 1) * μ.1 b else 0) + ∑ b : Fin q, μ.1 b := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases h : a = b <;> simp [h, eq_comm]; ring
    rw [hsplit, Finset.sum_ite_eq', μ.2.2]; simp only [Finset.mem_univ, ↓reduceIte]; ring
  rw [hsum]; field_simp [hqR.ne', hdenR.ne']; ring

/-- Uniform bounds `0 ≤ (M(β) μ)_a ≤ 2` for antiferromagnetic Potts (`q ≥ 2`, `β ∈ [0, 1]`). -/
theorem potts_M_apply_bounds (d : ℕ) {q : ℕ} (hq : 2 ≤ q) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (a : Fin q) (μ : Simplex (Fin q)) :
    0 ≤ (∑ b : Fin q, ((pottsKernel d q).M (β : ℂ) a b).re * μ.1 b) ∧
      (∑ b : Fin q, ((pottsKernel d q).M (β : ℂ) a b).re * μ.1 b) ≤ 2 := by
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq
  have hdenR : 0 < (q : ℝ) - 1 + β := by linarith
  have hqR : (0 : ℝ) < (q : ℝ) := by linarith
  have hμ0 : 0 ≤ μ.1 a := μ.2.1 a
  have hμ1 : μ.1 a ≤ 1 := simplex_coord_le_one μ a
  rw [potts_M_apply d hq hβ0]
  have hrew : 1 + (q : ℝ) * (-(1 - β) / ((q : ℝ) - 1 + β)) * (μ.1 a - 1 / (q : ℝ)) =
      (q : ℝ) * (1 - (1 - β) * μ.1 a) / ((q : ℝ) - 1 + β) := by
    field_simp [hqR.ne', hdenR.ne']; ring
  rw [hrew]
  refine ⟨div_nonneg (mul_nonneg hqR.le (by nlinarith)) hdenR.le, ?_⟩
  rw [div_le_iff₀ hdenR]
  have hprod : 0 ≤ (1 - β) * μ.1 a := mul_nonneg (by linarith) hμ0
  nlinarith

/-- Centered inner-product formula for the Potts cavity edge factor `E_β(μ₁, μ₂)`. -/
theorem potts_edge_eq (d : ℕ) {q : ℕ} (hq : 2 ≤ q) {β : ℝ} (hβ0 : 0 ≤ β)
    (μ₁ μ₂ : Simplex (Fin q)) :
    cavityEdgeFactor (pottsKernel d q) β μ₁ μ₂ =
      1 + (q : ℝ) * (-(1 - β) / ((q : ℝ) - 1 + β)) *
        ∑ a : Fin q, (μ₁.1 a - 1 / (q : ℝ)) * (μ₂.1 a - 1 / (q : ℝ)) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by positivity
  simp_rw [cavityEdgeFactor, mul_assoc, ← Finset.mul_sum, potts_M_apply d hq hβ0,
    mul_add, mul_one, Finset.sum_add_distrib, μ₁.2.2]
  congr 1
  have hzero : ∑ a : Fin q, (μ₂.1 a - 1 / (q : ℝ)) = 0 := by
    rw [Finset.sum_sub_distrib, μ₂.2.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one_div_cancel hqR.ne', sub_self]
  have hsum : ∑ a : Fin q, μ₁.1 a *
      ((q : ℝ) * (-(1 - β) / ((q : ℝ) - 1 + β)) * (μ₂.1 a - 1 / (q : ℝ))) =
      (q : ℝ) * (-(1 - β) / ((q : ℝ) - 1 + β)) *
        ∑ a : Fin q, (μ₁.1 a - 1 / (q : ℝ)) * (μ₂.1 a - 1 / (q : ℝ)) := by
    rw [Finset.mul_sum]
    calc ∑ a : Fin q, μ₁.1 a *
          ((q : ℝ) * (-(1 - β) / ((q : ℝ) - 1 + β)) * (μ₂.1 a - 1 / (q : ℝ)))
        = ∑ a : Fin q, (q : ℝ) * (-(1 - β) / ((q : ℝ) - 1 + β)) *
            (μ₁.1 a * (μ₂.1 a - 1 / (q : ℝ))) :=
          Finset.sum_congr rfl fun a _ => by ring
      _ = ∑ a : Fin q, (q : ℝ) * (-(1 - β) / ((q : ℝ) - 1 + β)) *
            ((μ₁.1 a - 1 / (q : ℝ)) * (μ₂.1 a - 1 / (q : ℝ))) +
          (q : ℝ) * (-(1 - β) / ((q : ℝ) - 1 + β)) * (1 / (q : ℝ)) *
            ∑ a : Fin q, (μ₂.1 a - 1 / (q : ℝ)) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun a _ => by ring
      _ = ∑ a : Fin q, (q : ℝ) * (-(1 - β) / ((q : ℝ) - 1 + β)) *
            ((μ₁.1 a - 1 / (q : ℝ)) * (μ₂.1 a - 1 / (q : ℝ))) := by
          rw [hzero, mul_zero, add_zero]
  rw [← mul_assoc]; exact hsum

/-- Uniform bounds `0 ≤ E_β(μ₁, μ₂) ≤ 2` on the Potts cavity edge factor (`q ≥ 2`, `β ∈ [0, 1]`). -/
theorem potts_edge_bounds (d : ℕ) {q : ℕ} (hq : 2 ≤ q) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (μ₁ μ₂ : Simplex (Fin q)) :
    0 ≤ cavityEdgeFactor (pottsKernel d q) β μ₁ μ₂ ∧
      cavityEdgeFactor (pottsKernel d q) β μ₁ μ₂ ≤ 2 := by
  simp_rw [cavityEdgeFactor, mul_assoc, ← Finset.mul_sum]
  constructor
  · exact Finset.sum_nonneg fun a _ =>
      mul_nonneg (μ₁.2.1 a) (potts_M_apply_bounds d hq hβ0 hβ1 a μ₂).1
  · calc ∑ a : Fin q, μ₁.1 a * ∑ b : Fin q, ((pottsKernel d q).M (β : ℂ) a b).re * μ₂.1 b
        ≤ ∑ a : Fin q, μ₁.1 a * 2 := Finset.sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_left (potts_M_apply_bounds d hq hβ0 hβ1 a μ₂).2 (μ₁.2.1 a)
      _ = 2 := by rw [← Finset.sum_mul, μ₁.2.2, one_mul]

/-- Uniform bounds `0 ≤ V_{k,β}(μ) ≤ 2^k` on the Potts cavity vertex factor (`q ≥ 2`, `β ∈ [0, 1]`).
-/
theorem potts_vertex_bounds (d k : ℕ) {q : ℕ} (hq : 2 ≤ q) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (μ : Fin k → Simplex (Fin q)) :
    0 ≤ cavityVertexFactor (pottsKernel d q) k β μ ∧
      cavityVertexFactor (pottsKernel d q) k β μ ≤ 2 ^ k := by
  have hqR : (0 : ℝ) < (q : ℝ) := by positivity
  simp_rw [cavityVertexFactor, pottsKernel_π_re d hq hβ0]
  constructor
  · exact Finset.sum_nonneg fun a _ => mul_nonneg (by positivity)
      (Finset.prod_nonneg fun i _ => (potts_M_apply_bounds d hq hβ0 hβ1 a (μ i)).1)
  · calc ∑ a : Fin q, (1 / (q : ℝ)) *
          ∏ i : Fin k, ∑ b : Fin q, ((pottsKernel d q).M (β : ℂ) a b).re * (μ i).1 b
        ≤ ∑ _a : Fin q, (1 / (q : ℝ)) * (2 : ℝ) ^ k := Finset.sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_left
            ((Finset.prod_le_prod₀ (s := Finset.univ)
              (fun i _ => (potts_M_apply_bounds d hq hβ0 hβ1 a (μ i)).1)
              (fun i _ => (potts_M_apply_bounds d hq hβ0 hβ1 a (μ i)).2)).trans_eq (by simp))
            (by positivity)
      _ = 2 ^ k := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            mul_one_div_cancel hqR.ne', one_mul]

/-- Strict positivity of the Potts cavity edge entropy `𝔼[E_β log E_β] > 0` for every non-Dirac
`ν ∈ 𝒫_{U_q}` when `q ≥ 2` and `0 ≤ β < 1` (including proper colorings `β = 0`). -/
theorem potts_edge_entropy_pos (d : ℕ) {q : ℕ} (hq : 2 ≤ q) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) {ν : ProbabilityMeasure (Simplex (Fin q))}
    (hν : ν ∈ CavityMessageDist (fun a => ((pottsKernel d q).π (β : ℂ) a).re))
    (hne : ∀ π₀ : Simplex (Fin q),
      π₀.1 = (fun a => ((pottsKernel d q).π (β : ℂ) a).re) → ν ≠ diracMessageDist π₀) :
    0 < ∫ p : Simplex (Fin q) × Simplex (Fin q),
      cavityEdgeFactor (pottsKernel d q) β p.1 p.2 *
        Real.log (cavityEdgeFactor (pottsKernel d q) β p.1 p.2)
      ∂((ν : Measure (Simplex (Fin q))).prod (ν : Measure (Simplex (Fin q)))) := by
  let μm : Measure (Simplex (Fin q)) := (ν : Measure (Simplex (Fin q)))
  let P2 : Measure (Simplex (Fin q) × Simplex (Fin q)) := μm.prod μm
  let κ : ℝ := -(1 - β) / ((q : ℝ) - 1 + β)
  let δ : Fin q → Simplex (Fin q) → ℝ := fun a x => x.1 a - 1 / (q : ℝ)
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq
  have hqR : (0 : ℝ) < (q : ℝ) := by linarith
  have hdenR : 0 < (q : ℝ) - 1 + β := by linarith
  have hκ_ne : κ ≠ 0 := div_ne_zero (by linarith) hdenR.ne'
  have hδ_meas : ∀ a, Measurable (δ a) := fun a =>
    ((continuous_simplex_coord a).sub continuous_const).measurable
  have hδ_bdd : ∀ a x, |δ a x| ≤ 2 := fun a x => abs_sub_le_iff.mpr
    ⟨by linarith [simplex_coord_le_one x a, show (0 : ℝ) ≤ 1 / (q : ℝ) by positivity],
     by linarith [x.2.1 a, show (1 : ℝ) / (q : ℝ) ≤ 1 by rw [div_le_one hqR]; linarith]⟩
  have hδ_int0 : ∀ a, ∫ x, δ a x ∂μm = 0 := fun a => by
    have hc : Integrable (fun x : Simplex (Fin q) => x.1 a) μm :=
      Integrable.of_bound (continuous_simplex_coord a).aestronglyMeasurable 1
        (ae_of_all _ fun x => by
          rw [Real.norm_of_nonneg (x.2.1 a)]; exact simplex_coord_le_one x a)
    dsimp only [δ]
    rw [integral_sub hc (integrable_const _), integral_const, probReal_univ, one_smul, hν a]
    dsimp only
    rw [pottsKernel_π_re d hq hβ0 a, sub_self]
  let E : Simplex (Fin q) × Simplex (Fin q) → ℝ :=
    fun p => cavityEdgeFactor (pottsKernel d q) β p.1 p.2
  have hE_meas : Measurable E := by
    unfold E cavityEdgeFactor
    exact Finset.measurable_sum Finset.univ fun a _ => Finset.measurable_sum Finset.univ fun b _ =>
      (((continuous_simplex_coord a).measurable.comp measurable_fst).mul measurable_const).mul
        ((continuous_simplex_coord b).measurable.comp measurable_snd)
  have hE_int : Integrable (fun p => E p - 1) P2 :=
    Integrable.of_bound (hE_meas.sub measurable_const).aestronglyMeasurable 2
      (ae_of_all _ fun p => by
        obtain ⟨h0, h2⟩ := potts_edge_bounds d hq hβ0 hβ1.le p.1 p.2
        rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith, by linarith⟩)
  have hEsq_int : Integrable (fun p => (E p - 1) ^ 2) P2 :=
    Integrable.of_bound ((hE_meas.sub measurable_const).pow_const 2).aestronglyMeasurable 4
      (ae_of_all _ fun p => by
        obtain ⟨h0, h2⟩ := potts_edge_bounds d hq hβ0 hβ1.le p.1 p.2
        rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith)
  have hElog_int : Integrable (fun p => E p * Real.log (E p)) P2 :=
    Integrable.of_bound (hE_meas.mul (Real.measurable_log.comp hE_meas)).aestronglyMeasurable 4
      (ae_of_all _ fun p => by
        obtain ⟨h0, h2⟩ := potts_edge_bounds d hq hβ0 hβ1.le p.1 p.2
        rw [Real.norm_eq_abs]
        exact (abs_mul_log_le_sq h0 h2 (by norm_num : (1 : ℝ) ≤ 2)).trans (by norm_num))
  have hpt : ∀ p, (1 / 4 : ℝ) * (E p - 1) ^ 2 + (E p - 1) ≤ E p * Real.log (E p) := fun p => by
    obtain ⟨h0, h2⟩ := potts_edge_bounds d hq hβ0 hβ1.le p.1 p.2
    linarith [xlogx_sub_ge_quarter_sq h0 h2]
  have hmean0 : ∫ p, (E p - 1) ∂P2 = 0 := by
    have hrew : ∀ p, E p - 1 = ((q : ℝ) * κ) * ∑ a : Fin q, δ a p.1 * δ a p.2 := fun p => by
      dsimp only [E, κ, δ]; rw [potts_edge_eq d hq hβ0]; ring
    simp_rw [hrew, integral_const_mul]
    have hδp_int : ∀ a : Fin q,
        Integrable (fun p : Simplex (Fin q) × Simplex (Fin q) => δ a p.1 * δ a p.2) P2 :=
      fun a => by
        have hm : Measurable (fun p : Simplex (Fin q) × Simplex (Fin q) => δ a p.1 * δ a p.2) :=
          ((hδ_meas a).comp measurable_fst).mul ((hδ_meas a).comp measurable_snd)
        exact Integrable.of_bound hm.aestronglyMeasurable 4 (ae_of_all _ fun p => by
          rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul (hδ_bdd a p.1) (hδ_bdd a p.2) (abs_nonneg _) (by norm_num)).trans
            (by norm_num))
    rw [integral_finsetSum Finset.univ fun a _ => hδp_int a]
    have hsum0 : ∑ a : Fin q, ∫ p : Simplex (Fin q) × Simplex (Fin q), δ a p.1 * δ a p.2 ∂P2 = 0 :=
      Finset.sum_eq_zero fun a _ => by
        rw [integral_prod_mul (δ a) (δ a), hδ_int0 a, mul_zero]
    rw [hsum0, mul_zero]
  have hsq_eq : ∫ p, (E p - 1) ^ 2 ∂P2 =
      ((q : ℝ) * κ) ^ 2 * ∑ a : Fin q, ∑ b : Fin q, (∫ x, δ a x * δ b x ∂μm) ^ 2 := by
    have hrew : ∀ p, (E p - 1) ^ 2 =
        ((q : ℝ) * κ) ^ 2 * ∑ a : Fin q, ∑ b : Fin q, (δ a p.1 * δ b p.1) * (δ a p.2 * δ b p.2) :=
      fun p => by
        have h1 : E p - 1 = ((q : ℝ) * κ) * ∑ a : Fin q, δ a p.1 * δ a p.2 := by
          dsimp only [E, κ, δ]; rw [potts_edge_eq d hq hβ0]; ring
        rw [h1, mul_pow]; congr 1; rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
    simp_rw [hrew, integral_const_mul]
    congr 1
    have hterm_int : ∀ a b : Fin q,
        Integrable (fun p : Simplex (Fin q) × Simplex (Fin q) =>
          (δ a p.1 * δ b p.1) * (δ a p.2 * δ b p.2)) P2 := fun a b => by
      have hm : Measurable (fun p : Simplex (Fin q) × Simplex (Fin q) =>
          (δ a p.1 * δ b p.1) * (δ a p.2 * δ b p.2)) :=
        (((hδ_meas a).comp measurable_fst).mul ((hδ_meas b).comp measurable_fst)).mul
          (((hδ_meas a).comp measurable_snd).mul ((hδ_meas b).comp measurable_snd))
      exact Integrable.of_bound hm.aestronglyMeasurable 16 (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
        have h12 : |δ a p.1| * |δ b p.1| ≤ 4 :=
          (mul_le_mul (hδ_bdd a p.1) (hδ_bdd b p.1) (abs_nonneg _) (by norm_num)).trans
            (by norm_num)
        have h34 : |δ a p.2| * |δ b p.2| ≤ 4 :=
          (mul_le_mul (hδ_bdd a p.2) (hδ_bdd b p.2) (abs_nonneg _) (by norm_num)).trans
            (by norm_num)
        exact (mul_le_mul h12 h34 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)).trans
          (by norm_num))
    rw [integral_finsetSum Finset.univ fun a _ =>
      integrable_finsetSum Finset.univ fun b _ => hterm_int a b]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum Finset.univ fun b _ => hterm_int a b]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_prod_mul (fun x => δ a x * δ b x) (fun x => δ a x * δ b x), sq]
  let π₀ : Simplex (Fin q) := ⟨fun _ => 1 / (q : ℝ), fun _ => by positivity, by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel hqR.ne']⟩
  have hπ₀_eq : π₀.1 = fun a => ((pottsKernel d q).π (β : ℂ) a).re :=
    funext fun a => (pottsKernel_π_re d hq hβ0 a).symm
  obtain ⟨a₀, ha₀⟩ := exists_sq_integral_pos_of_ne_dirac (hne π₀ hπ₀_eq)
  have hdiag : (∫ x, δ a₀ x * δ a₀ x ∂μm) ^ 2 ≤
      ∑ a : Fin q, ∑ b : Fin q, (∫ x, δ a x * δ b x ∂μm) ^ 2 :=
    (Finset.single_le_sum (f := fun b => (∫ x, δ a₀ x * δ b x ∂μm) ^ 2)
      (fun b _ => sq_nonneg _) (Finset.mem_univ a₀)).trans
      (Finset.single_le_sum (f := fun a => ∑ b : Fin q, (∫ x, δ a x * δ b x ∂μm) ^ 2)
        (fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _) (Finset.mem_univ a₀))
  have hdiag_pos : 0 < (∫ x, δ a₀ x * δ a₀ x ∂μm) ^ 2 := by
    have hsq_rew : (∫ x, δ a₀ x * δ a₀ x ∂μm) = ∫ x, (x.1 a₀ - π₀.1 a₀) ^ 2 ∂μm := by
      simp_rw [sq]; rfl
    rw [hsq_rew]; exact sq_pos_of_pos ha₀
  have hsq_pos : 0 < ∫ p, (E p - 1) ^ 2 ∂P2 := by
    rw [hsq_eq]
    exact mul_pos (sq_pos_of_ne_zero (mul_ne_zero hqR.ne' hκ_ne)) (lt_of_lt_of_le hdiag_pos hdiag)
  have hle : ∫ p, ((1 / 4 : ℝ) * (E p - 1) ^ 2 + (E p - 1)) ∂P2 ≤
      ∫ p, E p * Real.log (E p) ∂P2 :=
    integral_mono ((hEsq_int.const_mul _).add hE_int) hElog_int hpt
  rw [integral_add (hEsq_int.const_mul _) hE_int, integral_const_mul, hmean0, add_zero] at hle
  linarith

end PottsStructure

/-! ### 3. Antiferromagnetic Potts variational conditions (Lemma 4.17, Potts) -/

section PottsVariational

/-- At `β = 1`, the Potts Bethe functional vanishes identically on `𝒫_{U_q}`. -/
theorem potts_betheFunctionalInt_one (d k : ℕ) {q : ℕ} (hq : 2 ≤ q)
    (ν : ProbabilityMeasure (Simplex (Fin q))) :
    betheFunctionalInt (pottsKernel d q) k 1 ν = 0 := by
  have hqR : (0 : ℝ) < (q : ℝ) := by positivity
  have hM1 : ∀ a b : Fin q, ((pottsKernel d q).M ((1 : ℝ) : ℂ) a b).re = 1 := fun a b => by
    rw [pottsKernel_M_re d hq zero_le_one a b]; split_ifs <;> field_simp [hqR.ne'] <;> ring
  have hV1 : ∀ μ : Fin k → Simplex (Fin q), cavityVertexFactor (pottsKernel d q) k 1 μ = 1 :=
    fun μ => by
      unfold cavityVertexFactor
      simp_rw [pottsKernel_π_re d hq zero_le_one, hM1, one_mul,
        fun i => (μ i).2.2, Finset.prod_const_one, mul_one, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one_div_cancel hqR.ne']
  have hE1 : ∀ μ₁ μ₂ : Simplex (Fin q), cavityEdgeFactor (pottsKernel d q) 1 μ₁ μ₂ = 1 :=
    fun μ₁ μ₂ => by
      unfold cavityEdgeFactor
      simp_rw [hM1, mul_one, ← Finset.mul_sum, μ₂.2.2, mul_one, μ₁.2.2]
  simp only [betheFunctionalInt, hV1, hE1, Real.log_one, mul_zero, integral_zero, sub_self]

/-- At `β = 1`, variational replica symmetry holds unconditionally for every real degree `r`. -/
theorem potts_isVariationalRS_one (d : ℕ) {q : ℕ} (hq : 2 ≤ q) (r : ℝ) :
    IsVariationalRS (pottsKernel d q) r 1 := fun ν _ => by
  simp [betheFunctional, potts_betheFunctionalInt_one d _ hq]

/-- **Potts temperature contraction inequality (Lemma 4.17, core step)**:
for `q ≥ 2`, `0 ≤ β' < β < 1`, and `ν ∈ 𝒫_{U_q}`, there exists `ν' ∈ 𝒫_{U_q}` with
`ℬ_{k,β}(ν) ≤ ℬ_{k,β'}(ν') - (k/2)(1 - c) 𝔼_ν[E_β log E_β]` where `c = κ_β / κ_{β'} ∈ (0, 1)`. -/
theorem potts_betheFunctional_le_pushforward (d k : ℕ) {q : ℕ} (hq : 2 ≤ q) {β' β : ℝ}
    (hβ'0 : 0 ≤ β') (hβ'β : β' < β) (hβ1 : β < 1)
    {ν : ProbabilityMeasure (Simplex (Fin q))}
    (hν : ν ∈ CavityMessageDist (fun a => ((pottsKernel d q).π (β : ℂ) a).re)) :
    let c : ℝ := ((1 - β) / ((q : ℝ) - 1 + β)) / ((1 - β') / ((q : ℝ) - 1 + β'))
    0 < c ∧ c < 1 ∧
      ∃ ν' ∈ CavityMessageDist (fun a => ((pottsKernel d q).π (β' : ℂ) a).re),
        betheFunctionalInt (pottsKernel d q) k β ν ≤
          betheFunctionalInt (pottsKernel d q) k β' ν' -
            ((k : ℝ) / 2) * (1 - c) *
              (∫ p : Simplex (Fin q) × Simplex (Fin q),
                cavityEdgeFactor (pottsKernel d q) β p.1 p.2 *
                  Real.log (cavityEdgeFactor (pottsKernel d q) β p.1 p.2)
                ∂((ν : Measure (Simplex (Fin q))).prod (ν : Measure (Simplex (Fin q))))) := by
  intro c
  have hqR : (0 : ℝ) < (q : ℝ) := by positivity
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq
  have hden : 0 < (q : ℝ) - 1 + β := by linarith
  have hden' : 0 < (q : ℝ) - 1 + β' := by linarith
  have ha_pos : 0 < (1 - β) / ((q : ℝ) - 1 + β) := div_pos (by linarith) hden
  have ha'_pos : 0 < (1 - β') / ((q : ℝ) - 1 + β') := div_pos (by linarith) hden'
  have hc0 : 0 < c := div_pos ha_pos ha'_pos
  have hc1 : c < 1 := by
    dsimp only [c]; rw [div_lt_one ha'_pos, div_lt_div_iff₀ hden hden']; nlinarith
  have hκ_ratio : (-(1 - β') / ((q : ℝ) - 1 + β')) * c = -(1 - β) / ((q : ℝ) - 1 + β) := by
    dsimp only [c]; field_simp [hden.ne', hden'.ne', show 1 - β' ≠ 0 by linarith]
  let T : Simplex (Fin q) → Simplex (Fin q) := fun x =>
    ⟨fun a => (1 - c) * (1 / (q : ℝ)) + c * x.1 a,
      fun a => add_nonneg (mul_nonneg (by linarith) (by positivity)) (mul_nonneg hc0.le (x.2.1 a)),
      by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum, x.2.2, mul_one]
         field_simp [hqR.ne']; ring⟩
  have hT_meas : Measurable T := Continuous.measurable (Continuous.subtype_mk
    (continuous_pi fun a =>
      continuous_const.add (continuous_const.mul (continuous_simplex_coord a))) _)
  let ν' : ProbabilityMeasure (Simplex (Fin q)) :=
    ⟨(ν : Measure (Simplex (Fin q))).map T,
      ⟨by rw [Measure.map_apply hT_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩⟩
  have hν'_mem : ν' ∈ CavityMessageDist (fun a => ((pottsKernel d q).π (β' : ℂ) a).re) :=
    fun a => by
      change ∫ y, y.1 a ∂((ν : Measure (Simplex (Fin q))).map T) = _
      rw [integral_map hT_meas.aemeasurable (continuous_simplex_coord a).aestronglyMeasurable]
      have hcint : Integrable (fun x : Simplex (Fin q) => x.1 a) (ν : Measure (Simplex (Fin q))) :=
        Integrable.of_bound (continuous_simplex_coord a).aestronglyMeasurable 1
          (ae_of_all _ fun x => by
            rw [Real.norm_of_nonneg (x.2.1 a)]; exact simplex_coord_le_one x a)
      simp only [T]
      rw [integral_add (integrable_const _) (hcint.const_mul c), integral_const, probReal_univ,
        one_smul, integral_const_mul, hν a]
      dsimp only
      rw [pottsKernel_π_re d hq (hβ'0.trans hβ'β.le) a, pottsKernel_π_re d hq hβ'0 a]
      ring
  have hT_M : ∀ a (x : Simplex (Fin q)),
      ∑ b : Fin q, ((pottsKernel d q).M (β' : ℂ) a b).re * (T x).1 b =
        ∑ b : Fin q, ((pottsKernel d q).M (β : ℂ) a b).re * x.1 b := fun a x => by
    rw [potts_M_apply d hq hβ'0, potts_M_apply d hq (hβ'0.trans hβ'β.le)]
    have hsub : (T x).1 a - 1 / (q : ℝ) = c * (x.1 a - 1 / (q : ℝ)) := by simp only [T]; ring
    rw [hsub]
    calc 1 + (q : ℝ) * (-(1 - β') / ((q : ℝ) - 1 + β')) * (c * (x.1 a - 1 / (q : ℝ)))
        = 1 + (q : ℝ) * ((-(1 - β') / ((q : ℝ) - 1 + β')) * c) * (x.1 a - 1 / (q : ℝ)) := by ring
      _ = 1 + (q : ℝ) * (-(1 - β) / ((q : ℝ) - 1 + β)) * (x.1 a - 1 / (q : ℝ)) := by rw [hκ_ratio]
  have hV_eq : ∀ μ : Fin k → Simplex (Fin q),
      cavityVertexFactor (pottsKernel d q) k β' (fun i => T (μ i)) =
        cavityVertexFactor (pottsKernel d q) k β μ := fun μ => by
    simp_rw [cavityVertexFactor, pottsKernel_π_re d hq hβ'0,
      pottsKernel_π_re d hq (hβ'0.trans hβ'β.le), hT_M]
  have hE_eq : ∀ μ₁ μ₂ : Simplex (Fin q),
      cavityEdgeFactor (pottsKernel d q) β' (T μ₁) (T μ₂) =
        (1 - c) + c * cavityEdgeFactor (pottsKernel d q) β μ₁ μ₂ := fun μ₁ μ₂ => by
    rw [potts_edge_eq d hq hβ'0, potts_edge_eq d hq (hβ'0.trans hβ'β.le)]
    have hsum : ∑ a : Fin q, ((T μ₁).1 a - 1 / (q : ℝ)) * ((T μ₂).1 a - 1 / (q : ℝ)) =
        c ^ 2 * ∑ a : Fin q, (μ₁.1 a - 1 / (q : ℝ)) * (μ₂.1 a - 1 / (q : ℝ)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by simp only [T]; ring
    rw [hsum]
    calc 1 + (q : ℝ) * (-(1 - β') / ((q : ℝ) - 1 + β')) *
          (c ^ 2 * ∑ a : Fin q, (μ₁.1 a - 1 / (q : ℝ)) * (μ₂.1 a - 1 / (q : ℝ)))
        = 1 + c * ((q : ℝ) * ((-(1 - β') / ((q : ℝ) - 1 + β')) * c) *
            ∑ a : Fin q, (μ₁.1 a - 1 / (q : ℝ)) * (μ₂.1 a - 1 / (q : ℝ))) := by ring
      _ = (1 - c) + c * (1 + (q : ℝ) * (-(1 - β) / ((q : ℝ) - 1 + β)) *
            ∑ a : Fin q, (μ₁.1 a - 1 / (q : ℝ)) * (μ₂.1 a - 1 / (q : ℝ))) := by
          rw [hκ_ratio]; ring
  have hV_meas : ∀ t : ℝ, Measurable (fun μ : Fin k → Simplex (Fin q) =>
      cavityVertexFactor (pottsKernel d q) k t μ *
        Real.log (cavityVertexFactor (pottsKernel d q) k t μ)) := fun t => by
    have hm : Measurable (cavityVertexFactor (pottsKernel d q) k t) := by
      unfold cavityVertexFactor
      exact Finset.measurable_sum Finset.univ fun a _ => measurable_const.mul
        (Finset.measurable_prod Finset.univ fun i _ => Finset.measurable_sum Finset.univ fun b _ =>
          measurable_const.mul
            ((continuous_simplex_coord b).measurable.comp (measurable_pi_apply i)))
    exact hm.mul (Real.measurable_log.comp hm)
  have hE_meas : ∀ t : ℝ, Measurable (fun p : Simplex (Fin q) × Simplex (Fin q) =>
      cavityEdgeFactor (pottsKernel d q) t p.1 p.2) := fun t => by
    unfold cavityEdgeFactor
    exact Finset.measurable_sum Finset.univ fun a _ => Finset.measurable_sum Finset.univ fun b _ =>
      (((continuous_simplex_coord a).measurable.comp measurable_fst).mul measurable_const).mul
        ((continuous_simplex_coord b).measurable.comp measurable_snd)
  have hElog_meas : ∀ t : ℝ, Measurable (fun p : Simplex (Fin q) × Simplex (Fin q) =>
      cavityEdgeFactor (pottsKernel d q) t p.1 p.2 *
        Real.log (cavityEdgeFactor (pottsKernel d q) t p.1 p.2)) := fun t =>
    (hE_meas t).mul (Real.measurable_log.comp (hE_meas t))
  refine ⟨hc0, hc1, ν', hν'_mem, ?_⟩
  unfold betheFunctionalInt
  have hVint_eq :
      (∫ μ : Fin k → Simplex (Fin q), cavityVertexFactor (pottsKernel d q) k β' μ *
          Real.log (cavityVertexFactor (pottsKernel d q) k β' μ)
        ∂Measure.pi (fun _ : Fin k => (ν' : Measure (Simplex (Fin q))))) =
      (∫ μ : Fin k → Simplex (Fin q), cavityVertexFactor (pottsKernel d q) k β μ *
          Real.log (cavityVertexFactor (pottsKernel d q) k β μ)
        ∂Measure.pi (fun _ : Fin k => (ν : Measure (Simplex (Fin q))))) := by
    change ∫ μ, _ ∂Measure.pi (fun _ : Fin k => (ν : Measure (Simplex (Fin q))).map T) = _
    rw [pc_integral_pi_map hT_meas k (hV_meas β').aestronglyMeasurable]
    simp_rw [hV_eq]
  have hEint_le :
      (∫ p : Simplex (Fin q) × Simplex (Fin q), cavityEdgeFactor (pottsKernel d q) β' p.1 p.2 *
          Real.log (cavityEdgeFactor (pottsKernel d q) β' p.1 p.2)
        ∂((ν' : Measure (Simplex (Fin q))).prod (ν' : Measure (Simplex (Fin q))))) ≤
      c * (∫ p : Simplex (Fin q) × Simplex (Fin q), cavityEdgeFactor (pottsKernel d q) β p.1 p.2 *
          Real.log (cavityEdgeFactor (pottsKernel d q) β p.1 p.2)
        ∂((ν : Measure (Simplex (Fin q))).prod (ν : Measure (Simplex (Fin q))))) := by
    change ∫ p, _ ∂(((ν : Measure (Simplex (Fin q))).map T).prod
      ((ν : Measure (Simplex (Fin q))).map T)) ≤ _
    rw [pc_integral_prod_map hT_meas (hElog_meas β').aestronglyMeasurable, ← integral_const_mul]
    have hint1 : Integrable (fun p : Simplex (Fin q) × Simplex (Fin q) =>
        cavityEdgeFactor (pottsKernel d q) β' (T p.1) (T p.2) *
          Real.log (cavityEdgeFactor (pottsKernel d q) β' (T p.1) (T p.2)))
        ((ν : Measure (Simplex (Fin q))).prod (ν : Measure (Simplex (Fin q)))) :=
      Integrable.of_bound ((hElog_meas β').comp (hT_meas.prodMap hT_meas)).aestronglyMeasurable 4
        (ae_of_all _ fun p => by
          obtain ⟨h0, h2⟩ := potts_edge_bounds d hq hβ'0 (hβ'β.trans hβ1).le (T p.1) (T p.2)
          rw [Real.norm_eq_abs]
          exact (abs_mul_log_le_sq h0 h2 (by norm_num : (1 : ℝ) ≤ 2)).trans (by norm_num))
    have hint2 : Integrable (fun p : Simplex (Fin q) × Simplex (Fin q) =>
        c * (cavityEdgeFactor (pottsKernel d q) β p.1 p.2 *
          Real.log (cavityEdgeFactor (pottsKernel d q) β p.1 p.2)))
        ((ν : Measure (Simplex (Fin q))).prod (ν : Measure (Simplex (Fin q)))) :=
      (Integrable.of_bound (hElog_meas β).aestronglyMeasurable 4 (ae_of_all _ fun p => by
        obtain ⟨h0, h2⟩ := potts_edge_bounds d hq (hβ'0.trans hβ'β.le) hβ1.le p.1 p.2
        rw [Real.norm_eq_abs]
        exact (abs_mul_log_le_sq h0 h2 (by norm_num : (1 : ℝ) ≤ 2)).trans (by norm_num)))
        |>.const_mul c
    refine integral_mono hint1 hint2 fun p => ?_
    rw [hE_eq p.1 p.2]
    exact conv_xlogx_with_one hc0 hc1
      (potts_edge_bounds d hq (hβ'0.trans hβ'β.le) hβ1.le p.1 p.2).1
  rw [hVint_eq]
  have hk0 : (0 : ℝ) ≤ (k : ℝ) / 2 := by positivity
  nlinarith

/-- **Potts monotonicity of variational RS (Lemma 4.17)**:
if `IsVariationalRS (pottsKernel d q) d β'` holds at `β' ∈ [0, 1]`, then it holds for all
`β ∈ [β', 1]`. -/
theorem potts_isVariationalRS_mono {d q : ℕ} (hd : 1 ≤ d) (hq : 2 ≤ q) {β' β : ℝ}
    (hβ'0 : 0 ≤ β') (hβ'β : β' ≤ β) (hβ1 : β ≤ 1)
    (hRS : IsVariationalRS (pottsKernel d q) (d : ℝ) β') :
    IsVariationalRS (pottsKernel d q) (d : ℝ) β := by
  rcases hβ1.eq_or_lt with rfl | hβ_lt1
  · exact potts_isVariationalRS_one d hq (d : ℝ)
  · rcases hβ'β.eq_or_lt with rfl | hlt
    · exact hRS
    · intro ν hν
      rw [betheFunctional_natCast]
      obtain ⟨hc0, hc1, ν', hν', hle⟩ :=
        potts_betheFunctional_le_pushforward d d hq hβ'0 hlt hβ_lt1 hν
      have hRS' := hRS ν' hν'
      rw [betheFunctional_natCast] at hRS'
      by_cases hdir : ∃ π₀ : Simplex (Fin q),
          π₀.1 = (fun a => ((pottsKernel d q).π (β : ℂ) a).re) ∧ ν = diracMessageDist π₀
      · rcases hdir with ⟨π₀, hπ₀, rfl⟩
        have hqR : (0 : ℝ) < (q : ℝ) := by positivity
        have hπsum : ∑ a : Fin q, ((pottsKernel d q).π (β : ℂ) a).re = 1 := by
          simp_rw [pottsKernel_π_re d hq (hβ'0.trans hlt.le), Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one_div_cancel hqR.ne']
        have h0 := betheFunctional_dirac (pottsKernel d q) (pottsKernel_P_im d q β)
          (fun a => by rw [pottsKernel_π_re d hq (hβ'0.trans hlt.le) a]; positivity) hπsum (d : ℝ)
        have hEq : π₀ = ⟨fun a => ((pottsKernel d q).π (β : ℂ) a).re,
            fun a => by dsimp only; rw [pottsKernel_π_re d hq (hβ'0.trans hlt.le) a]; positivity,
            hπsum⟩ :=
          Subtype.ext hπ₀
        rw [hEq, ← betheFunctional_natCast, h0]
      · push Not at hdir
        have hEpos := potts_edge_entropy_pos d hq (hβ'0.trans hlt.le) hβ_lt1 hν hdir
        have hd0 : (0 : ℝ) < (d : ℝ) / 2 := by positivity
        have hdrop : 0 < ((d : ℝ) / 2) * (1 - ((1 - β) / ((q : ℝ) - 1 + β)) /
            ((1 - β') / ((q : ℝ) - 1 + β'))) *
            ∫ p : Simplex (Fin q) × Simplex (Fin q),
              cavityEdgeFactor (pottsKernel d q) β p.1 p.2 *
                Real.log (cavityEdgeFactor (pottsKernel d q) β p.1 p.2)
              ∂((ν : Measure (Simplex (Fin q))).prod (ν : Measure (Simplex (Fin q)))) :=
          mul_pos (mul_pos hd0 (by linarith)) hEpos
        linarith

/-- **Lemma 4.17 (Potts variational conditions)**: if `d ≥ 1`, `q ≥ 2`, `0 ≤ β' < β < 1`, and
`IsVariationalRS (pottsKernel d q) d β'`, then both Condition 1 (`UniqueVariationalMaximizer`)
and Condition 2 (`StrictKS`) hold at `(d, β)`. -/
theorem potts_variational_conditions {d q : ℕ} (hd : 1 ≤ d) (hq : 2 ≤ q) {β' β : ℝ}
    (hβ'0 : 0 ≤ β') (hβ'β : β' < β) (hβ1 : β < 1)
    (hRS : IsVariationalRS (pottsKernel d q) (d : ℝ) β') :
    UniqueVariationalMaximizer (pottsKernel d q) d β ∧ StrictKS (pottsKernel d q) d β := by
  have hqR : (0 : ℝ) < (q : ℝ) := by positivity
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq
  refine ⟨fun ν hν hne => ?_, ?_⟩
  · obtain ⟨hc0, hc1, ν', hν', hle⟩ :=
      potts_betheFunctional_le_pushforward d d hq hβ'0 hβ'β hβ1 hν
    have hRS' := hRS ν' hν'
    rw [betheFunctional_natCast] at hRS'
    have hEpos := potts_edge_entropy_pos d hq (hβ'0.trans hβ'β.le) hβ1 hν hne
    have hd0 : (0 : ℝ) < (d : ℝ) / 2 := by positivity
    have hdrop : 0 < ((d : ℝ) / 2) * (1 - ((1 - β) / ((q : ℝ) - 1 + β)) /
        ((1 - β') / ((q : ℝ) - 1 + β'))) *
        ∫ p : Simplex (Fin q) × Simplex (Fin q),
          cavityEdgeFactor (pottsKernel d q) β p.1 p.2 *
            Real.log (cavityEdgeFactor (pottsKernel d q) β p.1 p.2)
          ∂((ν : Measure (Simplex (Fin q))).prod (ν : Measure (Simplex (Fin q)))) :=
      mul_pos (mul_pos hd0 (by linarith)) hEpos
    linarith
  · rw [strictKS_potts_iff d hq (hβ'0.trans hβ'β.le) hβ1.le]
    have hden' : 0 < (q : ℝ) - 1 + β' := by linarith
    have hden : 0 < (q : ℝ) - 1 + β := by linarith
    have hdenC : (q : ℂ) - 1 + (β' : ℂ) ≠ 0 := by exact_mod_cast hden'.ne'
    let i0 : Fin q := ⟨0, by omega⟩; let i1 : Fin q := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := fun h => Nat.zero_ne_one (congrArg Fin.val h)
    let v : Fin q → ℂ := fun a => if a = i0 then 1 else if a = i1 then -1 else 0
    have hvorth : ∑ a : Fin q, (pottsKernel d q).π (β' : ℂ) a * v a = 0 := by
      simp_rw [pottsKernel_π d (by omega) hdenC, ← Finset.mul_sum]
      have hsum : ∑ a : Fin q, v a = 0 := by
        rw [← Finset.sum_subset (Finset.subset_univ ({i0, i1} : Finset (Fin q)))
          (fun a _ ha => by simp_all [v]), Finset.sum_pair hi01]; simp [v, hi01.symm]
      rw [hsum, mul_zero]
    have heig : IsNonconstantEigenvalue (pottsKernel d q) (β' : ℂ) (pottsKappa q (β' : ℂ)) :=
      ⟨v, fun h0 => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [v] using congrFun h0 i0),
        hvorth, pottsKernel_eigenvalue d (by omega) hdenC hvorth⟩
    have hπsum' : ∑ a : Fin q, ((pottsKernel d q).π (β' : ℂ) a).re = 1 := by
      simp_rw [pottsKernel_π_re d hq hβ'0, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one_div_cancel hqR.ne']
    have hks' := ks_le_one_of_isVariationalRS_nat (pottsKernel d q) hd
      (pottsKernel_P_im d q β')
      (fun a => by rw [pottsKernel_π_re d hq hβ'0 a]; positivity) hπsum' hRS heig
    have hnorm : ‖pottsKappa q (β' : ℂ)‖ = (1 - β') / ((q : ℝ) - 1 + β') := by
      have hEq : pottsKappa q (β' : ℂ) = ((-(1 - β') / ((q : ℝ) - 1 + β') : ℝ) : ℂ) := by
        simp [pottsKappa]
      rw [hEq, Complex.norm_real, Real.norm_eq_abs, neg_div, abs_neg,
        abs_of_nonneg (div_nonneg (by linarith) hden'.le)]
    rw [hnorm] at hks'
    have hratio : (1 - β) / ((q : ℝ) - 1 + β) < (1 - β') / ((q : ℝ) - 1 + β') := by
      rw [div_lt_div_iff₀ hden hden']; nlinarith
    have hsq : ((1 - β) / ((q : ℝ) - 1 + β)) ^ 2 < ((1 - β') / ((q : ℝ) - 1 + β')) ^ 2 :=
      pow_lt_pow_left₀ hratio (div_nonneg (by linarith) hden.le) two_ne_zero
    rcases Nat.eq_or_lt_of_le hd with rfl | hd2
    · simp
    · have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd2; linarith
      exact (mul_lt_mul_of_pos_left hsq hd1).trans_le hks'

end PottsVariational

/-! ### 4. Proper `q`-coloring convexity and variational conditions (Lemma 4.27) -/

section ColoringVariational

private lemma coloring_vertex_discrete_convex (d₀ : ℕ) {q : ℕ} (hq : 2 ≤ q)
    {ν : ProbabilityMeasure (Simplex (Fin q))}
    (hν : ν ∈ CavityMessageDist (fun a => ((pottsKernel d₀ q).π ((0 : ℝ) : ℂ) a).re)) (k : ℕ) :
    let V : (m : ℕ) → (Fin m → Simplex (Fin q)) → ℝ :=
      fun m μ => cavityVertexFactor (pottsKernel d₀ q) m 0 μ
    let A : ℕ → ℝ := fun m => ∫ μ : Fin m → Simplex (Fin q), V m μ * Real.log (V m μ)
      ∂Measure.pi (fun _ : Fin m => (ν : Measure (Simplex (Fin q))))
    2 * A (k + 1) ≤ A k + A (k + 2) := by
  intro V A
  let μm : Measure (Simplex (Fin q)) := (ν : Measure (Simplex (Fin q)))
  let Pk : Measure (Fin k → Simplex (Fin q)) := Measure.pi (fun _ : Fin k => μm)
  let P2 : Measure (Simplex (Fin q) × Simplex (Fin q)) := μm.prod μm
  let f : Fin q → Simplex (Fin q) → ℝ := fun a x =>
    ∑ b : Fin q, ((pottsKernel d₀ q).M ((0 : ℝ) : ℂ) a b).re * x.1 b
  have hqR : (0 : ℝ) < (q : ℝ) := by positivity
  have hf_meas : ∀ a, Measurable (f a) := fun a =>
    Finset.measurable_sum Finset.univ fun b _ =>
      measurable_const.mul (continuous_simplex_coord b).measurable
  have hf_nn : ∀ a x, 0 ≤ f a x := fun a x =>
    (potts_M_apply_bounds d₀ hq le_rfl zero_le_one a x).1
  have hf_le2 : ∀ a x, f a x ≤ 2 := fun a x =>
    (potts_M_apply_bounds d₀ hq le_rfl zero_le_one a x).2
  have hf_int : ∀ a, Integrable (f a) μm := fun a =>
    Integrable.of_bound (hf_meas a).aestronglyMeasurable 2
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hf_nn a x)]; exact hf_le2 a x)
  have hf_int1 : ∀ a, ∫ x, f a x ∂μm = 1 := fun a => by
    have hrew : ∀ x : Simplex (Fin q), f a x =
        1 + (q : ℝ) * (-1 / ((q : ℝ) - 1)) * (x.1 a - 1 / (q : ℝ)) := fun x => by
      dsimp only [f]; rw [potts_M_apply d₀ hq le_rfl]; ring
    simp_rw [hrew]
    have hc : Integrable (fun x : Simplex (Fin q) => x.1 a) μm :=
      Integrable.of_bound (continuous_simplex_coord a).aestronglyMeasurable 1
        (ae_of_all _ fun x => by
          rw [Real.norm_of_nonneg (x.2.1 a)]; exact simplex_coord_le_one x a)
    have hsub : Integrable (fun x : Simplex (Fin q) => x.1 a - 1 / (q : ℝ)) μm :=
      hc.sub (integrable_const _)
    have hmul : Integrable (fun x : Simplex (Fin q) =>
        (q : ℝ) * (-1 / ((q : ℝ) - 1)) * (x.1 a - 1 / (q : ℝ))) μm := hsub.const_mul _
    rw [integral_add (integrable_const 1) hmul, integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_sub hc (integrable_const _), integral_const, probReal_univ,
      one_smul, hν a]
    dsimp only
    rw [pottsKernel_π_re d₀ hq le_rfl a, sub_self, mul_zero, add_zero]
  have hV_eq : ∀ (m : ℕ) (μ : Fin m → Simplex (Fin q)),
      V m μ = (1 / (q : ℝ)) * ∑ a : Fin q, ∏ i : Fin m, f a (μ i) := fun m μ => by
    dsimp only [V, f]; unfold cavityVertexFactor
    simp_rw [pottsKernel_π_re d₀ hq le_rfl, ← Finset.mul_sum]
  have hV_meas : ∀ m, Measurable (V m) := fun m => by
    have : V m = fun μ => (1 / (q : ℝ)) * ∑ a : Fin q, ∏ i : Fin m, f a (μ i) :=
      funext (hV_eq m)
    rw [this]
    exact measurable_const.mul (Finset.measurable_sum Finset.univ fun a _ =>
      Finset.measurable_prod Finset.univ fun i _ => (hf_meas a).comp (measurable_pi_apply i))
  have hVlog_int : ∀ m, Integrable (fun μ => V m μ * Real.log (V m μ))
      (Measure.pi (fun _ : Fin m => μm)) := fun m =>
    Integrable.of_bound
      ((hV_meas m).mul (Real.measurable_log.comp (hV_meas m))).aestronglyMeasurable
      ((2 ^ m) ^ 2) (ae_of_all _ fun μ => by
        obtain ⟨h0, h2⟩ := potts_vertex_bounds d₀ m hq le_rfl zero_le_one μ
        rw [Real.norm_eq_abs]
        exact abs_mul_log_le_sq h0 h2 (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)))
  have hA2 : A (k + 2) = ∫ z : Fin k → Simplex (Fin q),
      (∫ p : Simplex (Fin q) × Simplex (Fin q),
        V (k + 2) ((0 : Fin (k + 2)).insertNth p.1 ((0 : Fin (k + 1)).insertNth p.2 z)) *
          Real.log (V (k + 2)
            ((0 : Fin (k + 2)).insertNth p.1 ((0 : Fin (k + 1)).insertNth p.2 z))) ∂P2) ∂Pk :=
    pc_integral_pi_extract01 k (hVlog_int (k + 2))
  have hA1 : A (k + 1) = ∫ z : Fin k → Simplex (Fin q),
      (∫ y : Simplex (Fin q),
        V (k + 1) ((0 : Fin (k + 1)).insertNth y z) *
          Real.log (V (k + 1) ((0 : Fin (k + 1)).insertNth y z)) ∂μm) ∂Pk :=
    pc_integral_pi_extract0 k (hVlog_int (k + 1))
  let I2 : (Fin k → Simplex (Fin q)) → ℝ := fun z =>
    ∫ p : Simplex (Fin q) × Simplex (Fin q),
      V (k + 2) ((0 : Fin (k + 2)).insertNth p.1 ((0 : Fin (k + 1)).insertNth p.2 z)) *
        Real.log (V (k + 2)
          ((0 : Fin (k + 2)).insertNth p.1 ((0 : Fin (k + 1)).insertNth p.2 z))) ∂P2
  let I1 : (Fin k → Simplex (Fin q)) → ℝ := fun z =>
    ∫ y : Simplex (Fin q),
      V (k + 1) ((0 : Fin (k + 1)).insertNth y z) *
        Real.log (V (k + 1) ((0 : Fin (k + 1)).insertNth y z)) ∂μm
  let I0 : (Fin k → Simplex (Fin q)) → ℝ := fun z => V k z * Real.log (V k z)
  have hI2_int : Integrable I2 Pk := by
    let e₁ := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) => Simplex (Fin q)) 0).symm
    let e₂ := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Simplex (Fin q)) 0).symm
    let e : (Fin k → Simplex (Fin q)) × (Simplex (Fin q) × Simplex (Fin q)) ≃ᵐ
        (Fin (k + 2) → Simplex (Fin q)) :=
      (MeasurableEquiv.prodComm.trans
        (MeasurableEquiv.prodAssoc.trans
          ((MeasurableEquiv.refl (Simplex (Fin q))).prodCongr e₂))).trans e₁
    have hmp : MeasurePreserving e (Pk.prod P2) (Measure.pi fun _ : Fin (k + 2) => μm) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 2) => μm) 0).symm.comp
        (((MeasurePreserving.id μm).prod
          (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => μm) 0).symm).comp
          ((measurePreserving_prodAssoc μm μm Pk).comp
            (Measure.measurePreserving_swap (μ := Pk) (ν := P2))))
    exact ((hmp.integrable_comp_emb e.measurableEmbedding).mpr
      (hVlog_int (k + 2))).integral_prod_left
  have hI1_int : Integrable I1 Pk := by
    let e := (MeasurableEquiv.prodComm (α := Fin k → Simplex (Fin q)) (β := Simplex (Fin q))).trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Simplex (Fin q)) 0).symm
    have hmp : MeasurePreserving e (Pk.prod μm) (Measure.pi fun _ : Fin (k + 1) => μm) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => μm) 0).symm.comp
        (Measure.measurePreserving_swap (μ := Pk) (ν := μm))
    exact ((hmp.integrable_comp_emb e.measurableEmbedding).mpr
      (hVlog_int (k + 1))).integral_prod_left
  have hpt : ∀ z : Fin k → Simplex (Fin q), 2 * I1 z ≤ I0 z + I2 z := fun z => by
    have hVk_nn : 0 ≤ V k z := (potts_vertex_bounds d₀ k hq le_rfl zero_le_one z).1
    have hV1_fac : ∀ x : Simplex (Fin q),
        V (k + 1) ((0 : Fin (k + 1)).insertNth x z) =
          (1 / (q : ℝ)) * ∑ a : Fin q, f a x * ∏ i : Fin k, f a (z i) := fun x => by
      rw [hV_eq]; congr 1; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Fin.prod_univ_succAbove _ 0]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    have hV2_fac : ∀ p : Simplex (Fin q) × Simplex (Fin q),
        V (k + 2) ((0 : Fin (k + 2)).insertNth p.1 ((0 : Fin (k + 1)).insertNth p.2 z)) =
          (1 / (q : ℝ)) * ∑ a : Fin q, f a p.1 * f a p.2 * ∏ i : Fin k, f a (z i) := fun p => by
      rw [hV_eq]; congr 1; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Fin.prod_univ_succAbove _ 0]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      rw [Fin.prod_univ_succAbove _ 0]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]; ring
    rcases hVk_nn.eq_or_lt with hVk0 | hVk_pos
    · have hprod0 : ∀ a : Fin q, ∏ i : Fin k, f a (z i) = 0 := fun a => by
        have hsum0 : ∑ b : Fin q, ∏ i : Fin k, f b (z i) = 0 := by
          have := hV_eq k z; rw [← hVk0] at this
          exact (mul_eq_zero.mp this.symm).resolve_left (by positivity)
        exact (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
          Finset.prod_nonneg fun i _ => hf_nn b (z i)).mp hsum0 a (Finset.mem_univ a)
      have hI0z : I0 z = 0 := by simp [I0, ← hVk0]
      have hI1z : I1 z = 0 := by
        dsimp only [I1]
        simp_rw [hV1_fac, hprod0, mul_zero, Finset.sum_const_zero, mul_zero, zero_mul,
          integral_zero]
      have hI2z : I2 z = 0 := by
        dsimp only [I2]
        simp_rw [hV2_fac, hprod0, mul_zero, Finset.sum_const_zero, mul_zero, zero_mul,
          integral_zero]
      rw [hI0z, hI1z, hI2z]; norm_num
    · let w : Fin q → ℝ := fun a => (1 / (q : ℝ)) * (∏ i : Fin k, f a (z i)) / V k z
      have hw_nn : ∀ a, 0 ≤ w a := fun a =>
        div_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => hf_nn a (z i)))
          hVk_pos.le
      have hw_sum : ∑ a : Fin q, w a = 1 := by
        dsimp only [w]
        rw [← Finset.sum_div, ← Finset.mul_sum, ← hV_eq k z, div_self hVk_pos.ne']
      let X : Simplex (Fin q) → ℝ := fun x => ∑ a : Fin q, w a * f a x
      let Z : Simplex (Fin q) × Simplex (Fin q) → ℝ := fun p => ∑ a : Fin q, w a * f a p.1 * f a p.2
      have hX_meas : Measurable X :=
        Finset.measurable_sum Finset.univ fun a _ => measurable_const.mul (hf_meas a)
      have hZ_meas : Measurable Z := Finset.measurable_sum Finset.univ fun a _ =>
        (measurable_const.mul ((hf_meas a).comp measurable_fst)).mul
          ((hf_meas a).comp measurable_snd)
      have hX_nn : ∀ x, 0 ≤ X x := fun x =>
        Finset.sum_nonneg fun a _ => mul_nonneg (hw_nn a) (hf_nn a x)
      have hX_le2 : ∀ x, X x ≤ 2 := fun x =>
        (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hf_le2 a x) (hw_nn a)).trans_eq
          (by rw [← Finset.sum_mul, hw_sum, one_mul])
      have hZ_nn : ∀ p, 0 ≤ Z p := fun p => Finset.sum_nonneg fun a _ =>
        mul_nonneg (mul_nonneg (hw_nn a) (hf_nn a p.1)) (hf_nn a p.2)
      have hZ_le_2X1 : ∀ p, Z p ≤ 2 * X p.1 := fun p => by
        dsimp only [Z, X]; rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun a _ => ?_
        have := mul_le_mul_of_nonneg_left (hf_le2 a p.2) (mul_nonneg (hw_nn a) (hf_nn a p.1))
        linarith
      have hZ_le_2X2 : ∀ p, Z p ≤ 2 * X p.2 := fun p => by
        dsimp only [Z, X]; rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun a _ => ?_
        have := mul_le_mul_of_nonneg_left (hf_le2 a p.1) (mul_nonneg (hw_nn a) (hf_nn a p.2))
        linarith
      have hZ_le4 : ∀ p, Z p ≤ 4 := fun p => (hZ_le_2X1 p).trans (by linarith [hX_le2 p.1])
      have hV1_X : ∀ x, V (k + 1) ((0 : Fin (k + 1)).insertNth x z) = V k z * X x := fun x => by
        rw [hV1_fac x]; dsimp only [X, w]
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        field_simp [hVk_pos.ne']
      have hV2_Z : ∀ p,
          V (k + 2) ((0 : Fin (k + 2)).insertNth p.1 ((0 : Fin (k + 1)).insertNth p.2 z)) =
            V k z * Z p := fun p => by
        rw [hV2_fac p]; dsimp only [Z, w]
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        field_simp [hVk_pos.ne']
      have hX_int1 : ∫ x, X x ∂μm = 1 := by
        dsimp only [X]
        rw [integral_finsetSum Finset.univ fun a _ => (hf_int a).const_mul (w a)]
        simp_rw [integral_const_mul, hf_int1, mul_one]; exact hw_sum
      have hZ_int_y : ∀ x, ∫ y, Z (x, y) ∂μm = X x := fun x => by
        dsimp only [Z, X]
        rw [integral_finsetSum Finset.univ fun a _ => (hf_int a).const_mul (w a * f a x)]
        simp_rw [integral_const_mul, hf_int1, mul_one]
      have hZ_int_x : ∀ y, ∫ x, Z (x, y) ∂μm = X y := fun y => by
        have hrew : ∀ x, Z (x, y) = ∑ a : Fin q, (w a * f a y) * f a x := fun x =>
          Finset.sum_congr rfl fun a _ => by ring
        simp_rw [hrew]
        rw [integral_finsetSum Finset.univ fun a _ => (hf_int a).const_mul (w a * f a y)]
        simp_rw [integral_const_mul, hf_int1, mul_one]; rfl
      have hZ_int : Integrable Z P2 := Integrable.of_bound hZ_meas.aestronglyMeasurable 4
        (ae_of_all _ fun p => by rw [Real.norm_of_nonneg (hZ_nn p)]; exact hZ_le4 p)
      have hZ_int1 : ∫ p, Z p ∂P2 = 1 := by
        rw [integral_prod _ hZ_int]; simp_rw [hZ_int_y]; exact hX_int1
      have hXX_int : Integrable (fun p : Simplex (Fin q) × Simplex (Fin q) => X p.1 * X p.2) P2 :=
        Integrable.of_bound ((hX_meas.comp measurable_fst).mul
          (hX_meas.comp measurable_snd)).aestronglyMeasurable 4 (ae_of_all _ fun p => by
            rw [Real.norm_of_nonneg (mul_nonneg (hX_nn p.1) (hX_nn p.2))]
            exact (mul_le_mul (hX_le2 p.1) (hX_le2 p.2) (hX_nn p.2) (by norm_num)).trans
              (by norm_num))
      have hXX_int1 : ∫ p, X p.1 * X p.2 ∂P2 = 1 := by
        rw [integral_prod_mul X X, hX_int1, mul_one]
      have hZlogX1_int : Integrable (fun p => Z p * Real.log (X p.1)) P2 := by
        have hm : Measurable (fun p => Z p * Real.log (X p.1)) :=
          hZ_meas.mul (Real.measurable_log.comp (hX_meas.comp measurable_fst))
        exact Integrable.of_bound hm.aestronglyMeasurable 8 (ae_of_all _ fun p => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hZ_nn p)]
          calc Z p * |Real.log (X p.1)| ≤ (2 * X p.1) * |Real.log (X p.1)| :=
                mul_le_mul_of_nonneg_right (hZ_le_2X1 p) (abs_nonneg _)
            _ = 2 * |X p.1 * Real.log (X p.1)| := by
                rw [abs_mul, abs_of_nonneg (hX_nn p.1)]; ring
            _ ≤ 2 * 2 ^ 2 := mul_le_mul_of_nonneg_left
                (abs_mul_log_le_sq (hX_nn p.1) (hX_le2 p.1) (by norm_num : (1 : ℝ) ≤ 2))
                (by norm_num)
            _ = 8 := by norm_num)
      have hZlogX2_int : Integrable (fun p => Z p * Real.log (X p.2)) P2 := by
        have hm : Measurable (fun p => Z p * Real.log (X p.2)) :=
          hZ_meas.mul (Real.measurable_log.comp (hX_meas.comp measurable_snd))
        exact Integrable.of_bound hm.aestronglyMeasurable 8 (ae_of_all _ fun p => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hZ_nn p)]
          calc Z p * |Real.log (X p.2)| ≤ (2 * X p.2) * |Real.log (X p.2)| :=
                mul_le_mul_of_nonneg_right (hZ_le_2X2 p) (abs_nonneg _)
            _ = 2 * |X p.2 * Real.log (X p.2)| := by
                rw [abs_mul, abs_of_nonneg (hX_nn p.2)]; ring
            _ ≤ 2 * 2 ^ 2 := mul_le_mul_of_nonneg_left
                (abs_mul_log_le_sq (hX_nn p.2) (hX_le2 p.2) (by norm_num : (1 : ℝ) ≤ 2))
                (by norm_num)
            _ = 8 := by norm_num)
      have hZlogZ_int : Integrable (fun p => Z p * Real.log (Z p)) P2 :=
        Integrable.of_bound (hZ_meas.mul (Real.measurable_log.comp hZ_meas)).aestronglyMeasurable 16
          (ae_of_all _ fun p => by
            rw [Real.norm_eq_abs]
            exact (abs_mul_log_le_sq (hZ_nn p) (hZ_le4 p) (by norm_num : (1 : ℝ) ≤ 4)).trans
              (by norm_num))
      have hXlogX_int : Integrable (fun x => X x * Real.log (X x)) μm :=
        Integrable.of_bound (hX_meas.mul (Real.measurable_log.comp hX_meas)).aestronglyMeasurable 4
          (ae_of_all _ fun x => by
            rw [Real.norm_eq_abs]
            exact (abs_mul_log_le_sq (hX_nn x) (hX_le2 x) (by norm_num : (1 : ℝ) ≤ 2)).trans
              (by norm_num))
      have hZlogX1_eq : ∫ p, Z p * Real.log (X p.1) ∂P2 = ∫ x, X x * Real.log (X x) ∂μm := by
        rw [integral_prod _ hZlogX1_int]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        dsimp only; rw [integral_mul_const, hZ_int_y x]
      have hZlogX2_eq : ∫ p, Z p * Real.log (X p.2) ∂P2 = ∫ y, X y * Real.log (X y) ∂μm := by
        rw [integral_prod_symm _ hZlogX2_int]
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        dsimp only; rw [integral_mul_const, hZ_int_x y]
      have hgibbs_pt : ∀ p, Z p - X p.1 * X p.2 ≤
          Z p * Real.log (Z p) - Z p * Real.log (X p.1) - Z p * Real.log (X p.2) := fun p => by
        have hzero : X p.1 * X p.2 = 0 → Z p = 0 := fun h0 => by
          rcases mul_eq_zero.mp h0 with h1 | h2
          · exact le_antisymm ((hZ_le_2X1 p).trans (by rw [h1, mul_zero])) (hZ_nn p)
          · exact le_antisymm ((hZ_le_2X2 p).trans (by rw [h2, mul_zero])) (hZ_nn p)
        have hg := gibbs_ineq_pointwise (hZ_nn p) (mul_nonneg (hX_nn p.1) (hX_nn p.2)) hzero
        rcases (hX_nn p.1).eq_or_lt with hx1 | hx1
        · have hz0 := hzero (by rw [← hx1, zero_mul]); simp [hz0, ← hx1]
        · rcases (hX_nn p.2).eq_or_lt with hx2 | hx2
          · have hz0 := hzero (by rw [← hx2, mul_zero]); simp [hz0, ← hx2]
          · rw [Real.log_mul hx1.ne' hx2.ne'] at hg; linarith
      have hgibbs_int : 0 ≤ ∫ p, Z p * Real.log (Z p) ∂P2 -
          2 * ∫ x, X x * Real.log (X x) ∂μm := by
        have hL : Integrable (fun p => Z p - X p.1 * X p.2) P2 := hZ_int.sub hXX_int
        have hR1 : Integrable (fun p => Z p * Real.log (Z p) - Z p * Real.log (X p.1)) P2 :=
          hZlogZ_int.sub hZlogX1_int
        have hR : Integrable (fun p =>
            Z p * Real.log (Z p) - Z p * Real.log (X p.1) - Z p * Real.log (X p.2)) P2 :=
          hR1.sub hZlogX2_int
        have hm := integral_mono hL hR hgibbs_pt
        rw [integral_sub hZ_int hXX_int, hZ_int1, hXX_int1, sub_self,
          integral_sub hR1 hZlogX2_int, integral_sub hZlogZ_int hZlogX1_int,
          hZlogX1_eq, hZlogX2_eq] at hm
        linarith
      have hmul_log : ∀ u : ℝ, 0 ≤ u →
          (V k z * u) * Real.log (V k z * u) =
            (V k z * Real.log (V k z)) * u + V k z * (u * Real.log u) := fun u hu => by
        rcases hu.eq_or_lt with rfl | hupos
        · simp
        · rw [Real.log_mul hVk_pos.ne' hupos.ne']; ring
      have hI1_eval : I1 z = I0 z + V k z * ∫ x, X x * Real.log (X x) ∂μm := by
        dsimp only [I1, I0]
        simp_rw [hV1_X, fun x => hmul_log (X x) (hX_nn x)]
        have hX_int : Integrable X μm := Integrable.of_bound hX_meas.aestronglyMeasurable 2
          (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hX_nn x)]; exact hX_le2 x)
        rw [integral_add (hX_int.const_mul _) (hXlogX_int.const_mul _),
          integral_const_mul, integral_const_mul, hX_int1, mul_one]
      have hI2_eval : I2 z = I0 z + V k z * ∫ p, Z p * Real.log (Z p) ∂P2 := by
        dsimp only [I2, I0]
        simp_rw [hV2_Z, fun p => hmul_log (Z p) (hZ_nn p)]
        rw [integral_add (hZ_int.const_mul _) (hZlogZ_int.const_mul _),
          integral_const_mul, integral_const_mul, hZ_int1, mul_one]
      rw [hI1_eval, hI2_eval]
      nlinarith
  have hI0_int : Integrable I0 Pk := hVlog_int k
  have hL : Integrable (fun z => 2 * I1 z) Pk := hI1_int.const_mul 2
  have hR : Integrable (fun z => I0 z + I2 z) Pk := hI0_int.add hI2_int
  have hmono := integral_mono hL hR hpt
  rw [integral_const_mul, integral_add hI0_int hI2_int] at hmono
  rw [hA1, hA2]
  exact hmono

/-- **Convexity of the proper-coloring Bethe functional in degree `s ≥ 0` (Lemma 4.27)**:
for `q ≥ 2` and `ν ∈ 𝒫_{U_q}`, `s ↦ ℬ_{s,0}(ν)` is convex on `[0, ∞)` with `ℬ_{0,0}(ν) = 0`,
and `ℬ_{1,0}(ν) < 0` whenever `ν ≠ δ_{U_q}`. -/
theorem coloring_betheFunctional_convexOn (d₀ : ℕ) {q : ℕ} (hq : 2 ≤ q)
    {ν : ProbabilityMeasure (Simplex (Fin q))}
    (hν : ν ∈ CavityMessageDist (fun a => ((pottsKernel d₀ q).π ((0 : ℝ) : ℂ) a).re)) :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun s => betheFunctional (pottsKernel d₀ q) s 0 ν) ∧
      betheFunctional (pottsKernel d₀ q) 0 0 ν = 0 ∧
      ((∀ π₀ : Simplex (Fin q),
          π₀.1 = (fun a => ((pottsKernel d₀ q).π ((0 : ℝ) : ℂ) a).re) →
            ν ≠ diracMessageDist π₀) →
        betheFunctional (pottsKernel d₀ q) 1 0 ν < 0) := by
  let A : ℕ → ℝ := fun m =>
    ∫ μ : Fin m → Simplex (Fin q),
      cavityVertexFactor (pottsKernel d₀ q) m 0 μ *
        Real.log (cavityVertexFactor (pottsKernel d₀ q) m 0 μ)
      ∂Measure.pi (fun _ : Fin m => (ν : Measure (Simplex (Fin q))))
  let E0 : ℝ := ∫ p : Simplex (Fin q) × Simplex (Fin q),
    cavityEdgeFactor (pottsKernel d₀ q) 0 p.1 p.2 *
      Real.log (cavityEdgeFactor (pottsKernel d₀ q) 0 p.1 p.2)
    ∂((ν : Measure (Simplex (Fin q))).prod (ν : Measure (Simplex (Fin q))))
  have hqR : (0 : ℝ) < (q : ℝ) := by positivity
  have hB_split : ∀ s : ℝ, betheFunctional (pottsKernel d₀ q) s 0 ν =
      ((1 - s + ((Nat.floor s : ℕ) : ℝ)) * A (Nat.floor s) +
        (s - ((Nat.floor s : ℕ) : ℝ)) * A (Nat.floor s + 1)) - (s / 2) * E0 := fun s => by
    simp only [betheFunctional, betheFunctionalInt, A, E0]; push_cast; ring
  have hPL_conv := convexOn_piecewiseLinear_of_convex (a := A)
    (fun k => coloring_vertex_discrete_convex d₀ hq hν k)
  have hConv : ConvexOn ℝ (Set.Ici (0 : ℝ))
      (fun s => betheFunctional (pottsKernel d₀ q) s 0 ν) := by
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
    simp_rw [hB_split, smul_eq_mul]
    have h1 := hPL_conv.2 hx hy ha hb hab
    simp only [smul_eq_mul] at h1
    linarith
  have hA0 : A 0 = 0 := by
    have hV0 : ∀ μ : Fin 0 → Simplex (Fin q), cavityVertexFactor (pottsKernel d₀ q) 0 0 μ = 1 :=
      fun _ => by
        unfold cavityVertexFactor
        simp_rw [pottsKernel_π_re d₀ hq le_rfl, Fin.prod_univ_zero, mul_one,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one_div_cancel hqR.ne']
    simp [A, hV0]
  have hA1 : A 1 = 0 := by
    have hdenR : (q : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq; linarith
    have hV1 : ∀ μ : Fin 1 → Simplex (Fin q), cavityVertexFactor (pottsKernel d₀ q) 1 0 μ = 1 :=
      fun μ => by
        unfold cavityVertexFactor
        simp_rw [pottsKernel_π_re d₀ hq le_rfl, Fin.prod_univ_one, potts_M_apply d₀ hq le_rfl]
        have hsum : ∑ a : Fin q, ((μ 0).1 a - 1 / (q : ℝ)) = 0 := by
          rw [Finset.sum_sub_distrib, (μ 0).2.2, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one_div_cancel hqR.ne', sub_self]
        calc ∑ a : Fin q, (1 / (q : ℝ)) *
              (1 + (q : ℝ) * (-(1 - 0) / ((q : ℝ) - 1 + 0)) * ((μ 0).1 a - 1 / (q : ℝ)))
            = (∑ _a : Fin q, (1 / (q : ℝ))) +
              (-(1 : ℝ) / ((q : ℝ) - 1)) * ∑ a : Fin q, ((μ 0).1 a - 1 / (q : ℝ)) := by
                rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun a _ => ?_
                field_simp [hqR.ne', hdenR]; ring
          _ = 1 := by
                rw [hsum, mul_zero, add_zero, Finset.sum_const, Finset.card_univ,
                  Fintype.card_fin, nsmul_eq_mul, mul_one_div_cancel hqR.ne']
    simp [A, hV1]
  refine ⟨hConv, ?_, fun hne => ?_⟩
  · have h0 := betheFunctional_natCast (pottsKernel d₀ q) 0 0 ν
    rw [Nat.cast_zero] at h0
    rw [h0]
    change A 0 - ((0 : ℕ) : ℝ) / 2 * E0 = 0
    simp [hA0]
  · have h1 := betheFunctional_natCast (pottsKernel d₀ q) 1 0 ν
    rw [Nat.cast_one] at h1
    rw [h1]
    change A 1 - ((1 : ℕ) : ℝ) / 2 * E0 < 0
    have hE0_pos : 0 < E0 := potts_edge_entropy_pos d₀ hq le_rfl zero_lt_one hν hne
    rw [hA1]; norm_num; linarith

/-- **Coloring monotonicity of variational RS in real degree (Lemma 4.27)**:
if `q ≥ 2`, `1 ≤ s ≤ r`, and `IsVariationalRS (pottsKernel d₀ q) r 0`, then
`IsVariationalRS (pottsKernel d₀ q) s 0`. -/
theorem coloring_isVariationalRS_antitone (d₀ : ℕ) {q : ℕ} (hq : 2 ≤ q) {s r : ℝ}
    (hs1 : 1 ≤ s) (hsr : s ≤ r)
    (hRS : IsVariationalRS (pottsKernel d₀ q) r 0) :
    IsVariationalRS (pottsKernel d₀ q) s 0 := by
  rcases hsr.eq_or_lt with rfl | hlt
  · exact hRS
  · intro ν hν
    obtain ⟨hConv, _, h1neg⟩ := coloring_betheFunctional_convexOn d₀ hq hν
    have hr_le : betheFunctional (pottsKernel d₀ q) r 0 ν ≤ 0 := hRS ν hν
    have h1_le : betheFunctional (pottsKernel d₀ q) 1 0 ν ≤ 0 := by
      by_cases hdir : ∃ π₀ : Simplex (Fin q),
          π₀.1 = (fun a => ((pottsKernel d₀ q).π ((0 : ℝ) : ℂ) a).re) ∧ ν = diracMessageDist π₀
      · rcases hdir with ⟨π₀, hπ₀, rfl⟩
        have hqR : (0 : ℝ) < (q : ℝ) := by positivity
        have hπsum : ∑ a : Fin q, ((pottsKernel d₀ q).π ((0 : ℝ) : ℂ) a).re = 1 := by
          simp_rw [pottsKernel_π_re d₀ hq le_rfl, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one_div_cancel hqR.ne']
        have h0 := betheFunctional_dirac (pottsKernel d₀ q) (pottsKernel_P_im d₀ q 0)
          (fun a => by rw [pottsKernel_π_re d₀ hq le_rfl a]; positivity) hπsum 1
        have hEq : π₀ = ⟨fun a => ((pottsKernel d₀ q).π ((0 : ℝ) : ℂ) a).re,
            fun a => by dsimp only; rw [pottsKernel_π_re d₀ hq le_rfl a]; positivity, hπsum⟩ :=
          Subtype.ext hπ₀
        rw [hEq, h0]
      · push Not at hdir; exact (h1neg hdir).le
    let t : ℝ := (s - 1) / (r - 1)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hcomb : (1 - t) • (1 : ℝ) + t • r = s := by
      simp only [smul_eq_mul, t]; field_simp [show r - 1 ≠ 0 by linarith]; ring
    have hc := hConv.2 (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1))
      (Set.mem_Ici.mpr (by linarith : (0 : ℝ) ≤ r)) (by linarith : 0 ≤ 1 - t) ht0 (by ring)
    rw [hcomb] at hc
    simp only [smul_eq_mul] at hc
    nlinarith

/-- **Lemma 4.27 (proper `q`-coloring variational conditions)**:
if `q ≥ 2`, `d ≥ 2`, and `IsVariationalRS (pottsKernel d₀ q) r 0` holds for some real `r > d`,
then both Condition 1 (`UniqueVariationalMaximizer`) and Condition 2 (`StrictKS`) hold at `(d, 0)`.
-/
theorem coloring_variational_conditions (d₀ : ℕ) {q d : ℕ} (hq : 2 ≤ q) (hd : 2 ≤ d) {r : ℝ}
    (hdr : (d : ℝ) < r) (hRS : IsVariationalRS (pottsKernel d₀ q) r 0) :
    UniqueVariationalMaximizer (pottsKernel d q) d 0 ∧ StrictKS (pottsKernel d q) d 0 := by
  have hRS := (pottsKernel_isVariationalRS_iff d₀ d q r 0).mp hRS
  have hqR : (0 : ℝ) < (q : ℝ) := by positivity
  have hd2R : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
  refine ⟨fun ν hν hne => ?_, ?_⟩
  · obtain ⟨hConv, _, h1neg⟩ := coloring_betheFunctional_convexOn d hq hν
    have h1 : betheFunctional (pottsKernel d q) 1 0 ν < 0 := h1neg hne
    have hr : betheFunctional (pottsKernel d q) r 0 ν ≤ 0 := hRS ν hν
    let t : ℝ := ((d : ℝ) - 1) / (r - 1)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have ht1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hcomb : (1 - t) • (1 : ℝ) + t • r = (d : ℝ) := by
      simp only [smul_eq_mul, t]; field_simp [show r - 1 ≠ 0 by linarith]; ring
    have hc := hConv.2 (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1))
      (Set.mem_Ici.mpr (by linarith : (0 : ℝ) ≤ r)) (by linarith : 0 ≤ 1 - t) ht0 (by ring)
    rw [hcomb] at hc
    dsimp only at hc
    rw [betheFunctional_natCast] at hc
    simp only [smul_eq_mul] at hc
    nlinarith
  · rw [strictKS_potts_iff d hq le_rfl zero_le_one]
    have hden : 0 < (q : ℝ) - 1 + 0 := by have : (2 : ℝ) ≤ q := Nat.cast_le.mpr hq; linarith
    have hdenC : (q : ℂ) - 1 + ((0 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hden.ne'
    let i0 : Fin q := ⟨0, by omega⟩; let i1 : Fin q := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := fun h => Nat.zero_ne_one (congrArg Fin.val h)
    let v : Fin q → ℂ := fun a => if a = i0 then 1 else if a = i1 then -1 else 0
    have hvorth : ∑ a : Fin q, (pottsKernel d q).π ((0 : ℝ) : ℂ) a * v a = 0 := by
      simp_rw [pottsKernel_π d (by omega) hdenC, ← Finset.mul_sum]
      have hsum : ∑ a : Fin q, v a = 0 := by
        rw [← Finset.sum_subset (Finset.subset_univ ({i0, i1} : Finset (Fin q)))
          (fun a _ ha => by simp_all [v]), Finset.sum_pair hi01]; simp [v, hi01.symm]
      rw [hsum, mul_zero]
    have heig : IsNonconstantEigenvalue (pottsKernel d q) ((0 : ℝ) : ℂ)
        (pottsKappa q ((0 : ℝ) : ℂ)) :=
      ⟨v, fun h0 => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [v] using congrFun h0 i0),
        hvorth, pottsKernel_eigenvalue d (by omega) hdenC hvorth⟩
    have hπsum : ∑ a : Fin q, ((pottsKernel d q).π ((0 : ℝ) : ℂ) a).re = 1 := by
      simp_rw [pottsKernel_π_re d hq le_rfl, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one_div_cancel hqR.ne']
    have hks_r := ks_le_one_of_isVariationalRS (pottsKernel d q) (by linarith : 0 < r)
      (pottsKernel_P_im d q 0)
      (fun a => by rw [pottsKernel_π_re d hq le_rfl a]; positivity) hπsum hRS heig
    have hnorm : ‖pottsKappa q ((0 : ℝ) : ℂ)‖ = (1 - 0) / ((q : ℝ) - 1 + 0) := by
      have hEq : pottsKappa q ((0 : ℝ) : ℂ) = ((-(1 - 0) / ((q : ℝ) - 1 + 0) : ℝ) : ℂ) := by
        simp [pottsKappa]
      rw [hEq, Complex.norm_real, Real.norm_eq_abs, neg_div, abs_neg,
        abs_of_nonneg (div_nonneg (by norm_num) hden.le)]
    rw [hnorm] at hks_r
    have hsq_pos : 0 < ((1 - 0) / ((q : ℝ) - 1 + 0)) ^ 2 :=
      sq_pos_of_pos (div_pos (by norm_num) hden)
    nlinarith

end ColoringVariational

end Papers.arxiv_2610_40510
