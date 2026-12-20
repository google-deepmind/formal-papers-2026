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

public import Papers.arxiv_2611_05981.SquarePlant

/-!
# Reference intensities and the square-root test generator
-/

namespace Papers.arxiv_2611_05981.Square

public section

noncomputable section

open Finset Real Pinning

open SoftField

variable {L : Law}

/-- The reference kernel combines positive and negative jumps of the critical recursion. -/
@[expose] def reference (h : Regular L) : Kernel where
  Mark := L.Sample ⊕ L.Sample
  wt := Sum.elim L.intensity L.intensity
  jump := Sum.elim L.jump (fun i ↦ -L.jump i)
  offset := 2 * L.base
  pos := by
    rintro (i|i) <;> exact h.p_nonneg i
  finite := Summable.sum _ h.p_finite h.p_finite
  nonneg := mul_nonneg (by norm_num) h.base_nonneg

theorem reference_split (h : Regular L) :
    Split (reference h).wt (reference h).jump L.intensity L.jump L.intensity
      (fun i ↦ -L.jump i) := by
  intro f hf
  exact Summable.tsum_sum (f := fun i ↦ (reference h).wt i * f ((reference h).jump i))
    (hf.weighted_sum h.p_nonneg h.p_finite L.jump)
    (hf.weighted_sum h.p_nonneg h.p_finite (fun i ↦ -L.jump i))

theorem reference_offset (h : Regular L) :
    (∑' i, (reference h).wt i) - (reference h).offset = L.h := by
  rw [(reference_split h).mass]
  change _ - 2 * L.base = _
  linarith only [h.base_eq]

theorem reference_jump (z : ℝ) (b : Bool) :
    jump b (1 - q z) = if b then -a z else a z := by
  rw [jump, sub_sub_cancel, a]
  split <;> ring

theorem pointwise (R : Form) (t z : ℝ) (b : Bool) :
    2 * cosh z * (R.clause b t).swap.test (q z) =
      w z * R.field (t + if b then -a z else a z) - exp z * R.field t := by
  have hs : 1 - q z ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (q_mem z).2, sub_le_self _ (q_mem z).1⟩
  rw [Form.swap_test, R.clause_shift hs b t, reference_jump, sub_sub_cancel, mul_sub,
    ← mul_assoc, ← mul_assoc (2 * cosh z) (q z), q_right, w_eq]
  ring

theorem signed_gen (h : Regular L) (R : Form) (t : ℝ) (b : Bool) :
    applyShifts L.intensity (fun i ↦ if b then -L.jump i else L.jump i) R.field t -
      L.base * R.field t = 2 * (R.clause b t).eval L := by
  rw [← (R.clause b t).eval_swap h]
  have hs := R.field_probe.weighted_sum h.p_nonneg h.p_finite
    (fun i ↦ t + if b then -L.jump i else L.jump i)
  rw [applyShifts, Law.base, ← tsum_mul_right, ← hs.tsum_sub (h.plus.mul_right _),
    Form.eval, ← tsum_mul_left]
  refine tsum_congr fun i ↦ ?_
  simp only [Law.jump, Law.intensity, mass]
  linarith only [congrArg (L.mass i * ·) (pointwise R t (L.value i) b)]

theorem reference_gen (h : Regular L) (R : Form) (t : ℝ) :
    (reference h).gen R.field t = 2 * ∑ b, (R.clause b t).eval L := by
  have he := reference_split h _ (R.field_probe.comp fun x ↦ t + x)
  change applyShifts _ _ R.field t = applyShifts _ _ R.field t + applyShifts _ _ R.field t at he
  have hf := signed_gen h R t false
  have ht := signed_gen h R t true
  simp only [Bool.false_eq_true, ↓reduceIte] at hf ht
  rw [Kernel.gen, he, Fintype.sum_bool, show (reference h).offset = 2 * L.base from rfl]
  linarith only [hf, ht]

end

end

end Papers.arxiv_2611_05981.Square
