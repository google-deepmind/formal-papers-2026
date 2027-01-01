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

public import Papers.arxiv_2611_05981.SoftFieldLaw
public import Papers.arxiv_2611_05981.SoftFieldPoisson
public import Papers.arxiv_2611_05981.SoftFieldScalar
import Mathlib.Tactic.NormNum

/-!
# The countably supported soft-field recursion of Definition 4.2
-/

namespace Papers.arxiv_2611_05981.SoftField

public section

noncomputable section

open Real

/-- The intensity on histories pushes forward under the field value to
the intensity with density `w` in the paper. -/
@[expose] def Law.intensity (L : Law) (i : L.Sample) := L.mass i * w (L.value i)

/-- The displacement associated to a single point of the cloud. -/
@[expose] def Law.jump (L : Law) (i : L.Sample) := a (L.value i)

/-- The weighted functional `h`. -/
@[expose] def Law.h (L : Law) := ∑' i, L.mass i * ratio (L.value i)

/-- The unfrozen mass `u`. -/
@[expose] def Law.u (L : Law) := ∑' i, L.mass i * cosh (L.value i)

theorem Law.h_eq (L : Law) :
    L.h = ∑' i, L.mass i * cosh (L.value i) *
      (2 * (√(q (L.value i)) + √(1 - q (L.value i)) - 1)) := by
  simp only [Law.h, ratio_eq, mul_assoc]

variable {L : Law}

theorem Regular.h_finite (h : Regular L) :
    Summable (fun i ↦ L.mass i * ratio (L.value i)) := by
  refine Summable.of_nonneg_of_le ?_ ?_ h.finite
  · exact fun i ↦ mul_nonneg (h.nonneg i) ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans
      (half_le.trans (ratio_bounds _).1))
  · exact fun i ↦ mul_le_of_le_one_right (h.nonneg i) (ratio_bounds _).2

theorem Regular.h_bounds (h : Regular L) : c₀ * L.total ≤ L.h ∧ L.h ≤ L.total := by
  constructor
  · rw [Law.total, Law.h, ← tsum_mul_left]
    exact (h.finite.mul_left _).tsum_le_tsum
      (fun i ↦ (mul_comm _ _).le.trans
        (mul_le_mul_of_nonneg_left (ratio_bounds _).1 (h.nonneg i))) h.h_finite
  · exact h.h_finite.tsum_le_tsum
      (fun i ↦ mul_le_of_le_one_right (h.nonneg i) (ratio_bounds _).2) h.finite

theorem Regular.p_nonneg (h : Regular L) (i : L.Sample) : 0 ≤ L.intensity i :=
  mul_nonneg (h.nonneg _) (w_nonneg _)

private theorem Regular.weighted (h : Regular L) (g : ℝ → ℝ)
    (hg : ∀ z, 0 ≤ g z) (hu : ∀ z, g z ≤ exp z + exp (-z)) :
    Summable (fun i ↦ L.mass i * g (L.value i)) := by
  refine Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (h.nonneg i) (hg _)) ?_ (h.plus.add h.minus)
  intro i
  simpa only [mul_add] using mul_le_mul_of_nonneg_left (hu (L.value i)) (h.nonneg i)

theorem Regular.p_finite (h : Regular L) : Summable L.intensity :=
  h.weighted w w_nonneg w_le

theorem Regular.jump_plus (h : Regular L) :
    Summable (fun i ↦ L.intensity i * exp (L.jump i)) := by
  simp only [Law.intensity, Law.jump, mul_assoc]
  exact h.weighted (fun z ↦ w z * exp (a z))
    (fun z ↦ mul_nonneg (w_nonneg z) (exp_pos _).le) plus_le

theorem Regular.jump_minus (h : Regular L) :
    Summable (fun i ↦ L.intensity i * exp (-L.jump i)) := by
  simp only [Law.intensity, Law.jump, mul_assoc]
  exact h.weighted (fun z ↦ w z * exp (-a z))
    (fun z ↦ mul_nonneg (w_nonneg z) (exp_pos _).le) minus_le

/-- Two independent Poisson clouds, each with intensity `w ν`, give the
difference of shifts. Multiply its law by the prescribed scale. -/
@[expose] def update (β : ℝ) (L : Law) : Law :=
  difference (weight L.intensity) (shift L.jump) (β * exp L.h)

theorem update_mass (h : Regular L) (β : ℝ) :
    (update β L).total = β * exp L.h :=
  difference_total (weight_total h.p_nonneg h.p_finite) _ _

theorem update_regular (h : Regular L) {β : ℝ} (hβ : 0 ≤ β) : Regular (update β L) := by
  refine difference_regular (weight_total h.p_nonneg h.p_finite)
    (weight_nonneg h.p_nonneg) (mul_nonneg hβ (exp_pos _).le)
    (weight_exp h.p_nonneg h.p_finite h.jump_plus) ?_
  have hm := weight_exp (a := fun i ↦ -L.jump i) h.p_nonneg h.p_finite h.jump_minus
  simpa only [shift, Finset.sum_neg_distrib] using hm

end

end

end Papers.arxiv_2611_05981.SoftField
