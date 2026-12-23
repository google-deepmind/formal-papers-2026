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

public import Papers.arxiv_2611_05981.SquareCompose
public import Papers.arxiv_2611_05981.SoftFieldScale

/-!
# Square-root tests in field coordinates and their intensities
-/

namespace Papers.arxiv_2611_05981.Square

public section

noncomputable section

open Finset Real Pinning

open SoftField

theorem q_mem (z : ℝ) : q z ∈ Set.Icc (0 : ℝ) 1 := ⟨(q_pos _).le, (q_lt_one _).le⟩

theorem q_right (z : ℝ) : (2 * cosh z) * q z = exp z := by
  rw [q, cosh_eq, two_mul z, exp_add, exp_neg]
  field_simp
  ring

theorem q_left (z : ℝ) : (2 * cosh z) * (1 - q z) = exp (-z) := by
  rw [← q_neg, ← cosh_neg z]
  exact q_right _

/-- Weight of an unfrozen sample before multiplication by the fidelity function. -/
@[expose] def mass (L : Law) (i : L.Sample) := L.mass i * cosh (L.value i)

theorem mass_nonneg {L : Law} (h : Regular L) (i : L.Sample) :
    0 ≤ mass L i := mul_nonneg (h.nonneg _) (cosh_pos _).le

theorem mass_mean {L : Law} (h : Regular L) :
    HasSum (fun i ↦ mass L i * q (L.value i)) (L.u / 2) := by
  obtain ⟨e, he, hv⟩ := h.symm
  let f := fun i ↦ mass L i * q (L.value i)
  have hs : Summable f := Summable.of_nonneg_of_le
    (fun i ↦ mul_nonneg (mass_nonneg h i) (q_pos _).le)
    (fun i ↦ mul_le_of_le_one_right (mass_nonneg h i) (q_lt_one _).le) h.cosh
  have ht : HasSum (fun i ↦ f i + f (e i)) (L.u) := by
    refine h.cosh.hasSum.congr_fun fun i ↦ ?_
    simp only [f, mass, he, hv, q_neg, cosh_neg]
    ring
  have hh := ht.unique (hs.hasSum.add (e.hasSum_iff.mpr hs.hasSum))
  rw [hh, add_self_div_two]
  exact hs.hasSum

namespace Form

variable (R : Form) {L : Law}

/-- Restrict the homogeneous test to positive pairs with product one. -/
@[expose] def field (t : ℝ) := R.value (exp (-t)) (exp t)

theorem field_zero : R.field 0 = R.value 1 1 := by simp [field]

theorem field_probe : Probe R.field := by
  refine ⟨fun t ↦ R.nonneg (exp_pos _).le (exp_pos _).le, √R.delta, fun t ↦ ?_⟩
  apply le_sqrt_of_sq_le
  simpa only [← exp_add, neg_add_cancel, exp_zero, one_mul] using!
    R.square_le (exp_pos (-t)).le (exp_pos t).le

theorem field_eq (z : ℝ) : R.field z = 2 * cosh z * R.test (q z) := by
  rw [test, ← R.homogeneous (mul_nonneg (by norm_num) (cosh_pos _).le), q_left, q_right]
  rfl

/-- Test integral against an unfrozen field law. -/
@[expose] def eval (L : Law) := ∑' i, mass L i * R.test (q (L.value i))

theorem eval_sum (h : Regular L) :
    Summable (fun i ↦ mass L i * R.test (q (L.value i))) :=
  Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (mass_nonneg h i) (R.test_pos (q_mem _)))
    (fun i ↦ mul_le_mul_of_nonneg_left (R.test_le (q_mem _)) (mass_nonneg h i))
    (h.cosh.mul_right (R.value 1 1))

theorem eval_nonneg (h : Regular L) : 0 ≤ R.eval L :=
  tsum_nonneg fun i ↦ mul_nonneg (mass_nonneg h i) (R.test_pos (q_mem _))

theorem eval_swap (h : Regular L) : R.swap.eval L = R.eval L := by
  obtain ⟨e, he, hv⟩ := h.symm
  rw [eval, eval, ← e.tsum_eq (fun i ↦ mass L i * R.test (q (L.value i)))]
  simp only [mass, he, hv, q_neg, cosh_neg, swap_test]

theorem eval_field (L : Law) : (2 : ℝ) * R.eval L = L.pair R.field := by
  rw [eval, Law.pair, ← tsum_mul_left]
  exact tsum_congr fun i ↦ by rw [field_eq, mass]; ring

theorem eval_scale (L : Law) (c : ℝ) : R.eval (L.scale c) = c * R.eval L := by
  simp only [eval, mass, Law.scale, mul_assoc, tsum_mul_left]

theorem eval_frozen : R.eval frozen = 0 := by simp [eval, mass, frozen]

end Form

end

end

end Papers.arxiv_2611_05981.Square
