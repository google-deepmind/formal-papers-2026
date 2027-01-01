module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.WeakGrid
import Papers.arxiv_2611_05981.WeakGraph

/-!
# Barycenters and errors on randomized cells
-/

namespace Papers.arxiv_2611_05981.Weak

public section

noncomputable section

open Real Filter MeasureTheory Pinning
open scoped Topology ENNReal

namespace Cell

variable (c : Cell) (μ : ProbabilityMeasure Observation) {f g : Observation → ℝ}

/-- Weighted integral on a cell. -/
@[expose] def sum (f : Observation → ℝ) := mean μ (fun x ↦ c.weight x * f x)

/-- Probability assigned to this cell. -/
@[expose] def size := mean μ c.weight

/-- Conditional mean. An unused cell receives a fair prior. -/
@[expose] def average (f : Observation → ℝ) :=
  if size c μ = 0 then 1 / 2 else sum c μ f / size c μ

theorem size_nonneg : 0 ≤ c.size μ := integral_nonneg c.pos

theorem sum_finite (hf : Integrable f (μ : Measure Observation)) :
    Integrable (fun x ↦ c.weight x * f x) (μ : Measure Observation) := by
  obtain ⟨C, _, h⟩ := Weak.bounded c.cont
  exact hf.bdd_mul c.cont.aestronglyMeasurable
    (c := C) (Eventually.of_forall fun x ↦ by rw [norm_eq_abs]; exact h x)

theorem sum_const (b : ℝ) : c.sum μ (fun _ ↦ b) = c.size μ * b :=
  integral_mul_const _ _

theorem sum_linear (hf : Continuous f) (u v : ℝ) :
    c.sum μ (fun x ↦ u + v * f x) = c.size μ * u + v * c.sum μ f := by
  unfold sum size mean
  rw [← integral_mul_const, ← integral_const_mul]
  refine Eq.trans ?_ (integral_add ((Weak.integrable μ c.cont).mul_const u)
    ((Weak.integrable μ (c.cont.mul hf)).const_mul v))
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)

theorem sum_mono (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, 0 < c.weight x → f x ≤ g x) : c.sum μ f ≤ c.sum μ g := by
  refine integral_mono (Weak.integrable μ (c.cont.mul hf))
    (Weak.integrable μ (c.cont.mul hg)) fun x ↦ ?_
  rcases (c.pos x).eq_or_lt with he|hp
  · simp [← he]
  exact mul_le_mul_of_nonneg_left (h x hp) hp.le

theorem sum_zero (hs : c.size μ = 0) (f : Observation → ℝ) : c.sum μ f = 0 := by
  have hz := (integral_eq_zero_iff_of_nonneg c.pos (Weak.integrable μ c.cont)).mp hs
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hz] with x hx
  exact (congrArg (· * f x) hx).trans (zero_mul _)

theorem size_average (f : Observation → ℝ) : c.size μ * c.average μ f = c.sum μ f := by
  by_cases he : c.size μ = 0
  · rw [he, zero_mul, c.sum_zero μ he]
  rw [average, ite_eq_right he, mul_div_cancel₀ _ he]

theorem range (hs : 0 < c.size μ) (hf : Continuous f) {a b : ℝ}
    (h : ∀ x, 0 < c.weight x → f x ∈ Set.Icc a b) :
    c.average μ f ∈ Set.Icc a b := by
  have hlo := c.sum_mono μ continuous_const hf (fun x hx ↦ (h x hx).1)
  have hhi := c.sum_mono μ hf continuous_const (fun x hx ↦ (h x hx).2)
  rw [sum_const, ← size_average] at hlo
  rw [sum_const, ← size_average] at hhi
  exact ⟨le_of_mul_le_mul_left hlo hs, le_of_mul_le_mul_left hhi hs⟩

theorem unit (hf : Continuous f) (h : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    c.average μ f ∈ Set.Icc (0 : ℝ) 1 := by
  rcases (c.size_nonneg μ).eq_or_lt with he|hp
  · rw [average, ite_eq_left he.symm]
    constructor <;> norm_num
  exact c.range μ hp hf fun _ _ ↦ h _

theorem sum_strict (hs : 0 < c.size μ) (hf : Continuous f) (hp : ∀ x, 0 ≤ f x)
    (ha : ∀ᵐ x ∂(μ : Measure Observation), 0 < f x) : 0 < c.sum μ f := by
  have h : 0 ≤ fun x ↦ c.weight x * f x := fun x ↦ mul_nonneg (c.pos x) (hp x)
  refine (integral_nonneg h).lt_of_ne fun he ↦ hs.ne ?_
  have hz := (integral_eq_zero_iff_of_nonneg h (Weak.integrable μ (c.cont.mul hf))).mp he.symm
  symm
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ha, hz] with x hx he
  exact (mul_eq_zero.mp he).resolve_right hx.ne'

theorem interior (ha : ∀ᵐ x ∂(μ : Measure Observation), pre x ∈ Set.Ioo (0 : ℝ) 1) :
    c.average μ pre ∈ Set.Ioo (0 : ℝ) 1 := by
  rcases (c.size_nonneg μ).eq_or_lt with he|hs
  · rw [average, ite_eq_left he.symm]
    constructor <;> norm_num
  have h₁ := c.sum_strict μ hs continuous_pre (fun x ↦ x.1.property.1)
    (ha.mono fun _ h ↦ h.1)
  have h₂ := c.sum_strict μ hs (continuous_const.sub continuous_pre)
    (fun x ↦ sub_nonneg.mpr x.1.property.2) (ha.mono fun _ h ↦ sub_pos.mpr h.2)
  have hh : c.sum μ (fun x ↦ 1 - pre x) = c.size μ - c.sum μ pre := by
    simpa only [mul_one, neg_one_mul, sub_eq_add_neg] using c.sum_linear μ continuous_pre 1 (-1)
  change 0 < c.sum μ (fun x ↦ 1 - pre x) at h₂
  rw [hh] at h₂
  rw [average, ite_eq_right hs.ne']
  exact ⟨div_pos h₁ hs, (div_lt_one hs).mpr (sub_pos.mp h₂)⟩

end Cell

end

end

end Papers.arxiv_2611_05981.Weak
