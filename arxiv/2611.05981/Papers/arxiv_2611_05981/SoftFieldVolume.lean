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

public import Papers.arxiv_2611_05981.SoftFieldFamily
import Mathlib.Tactic.Linarith

/-!
# The weighted unrevealed size inequality of Lemma 4.9
-/

namespace Papers.arxiv_2611_05981.SoftField

public section

noncomputable section

open Real

variable {X : MarkedLaw} {P : Params}

theorem Measured.raw_size (h : Measured P X) :
    HasSum (fun i ↦ (P.raw X.law).mass i * (X.family i : ℝ))
      ((P.raw X.law).total * (1 + 2 * (X.scale (P.siblings X.law)).childMean)) :=
  (h.scale h.valid.siblings).family_sum _

theorem Measured.parent_finite (h : Measured P X) :
    Summable (fun i ↦ (X.parent P).law.mass i * ((X.parent P).size i : ℝ)) :=
  Summable.of_nonneg_of_le
    (fun i ↦ mul_nonneg (h.valid.step.reg.nonneg i) (Nat.cast_nonneg _))
    (fun i ↦ mul_le_mul_of_nonneg_right (h.valid.raw.clip_le P.T i).2 (Nat.cast_nonneg _))
    h.raw_size.summable

theorem Measured.parent (h : Measured P X) : Measured P (X.parent P) := by
  refine ⟨h.valid.step, ?_, h.parent_finite, ⟨Equiv.prodComm _ _, ?_, ?_, ?_⟩⟩
  · exact fun i ↦ Nat.add_pos_left Nat.one_pos _
  · rintro ⟨i, j⟩
    change ((P.raw X.law).clip P.T).mass (j, i) = ((P.raw X.law).clip P.T).mass (i, j)
    simp only [Params.raw, Law.clip, update, difference, abs_sub_comm, mul_comm]
  · exact fun i ↦ (neg_sub _ _).symm
  · exact fun _ ↦ congrArg (1 + ·) (add_comm _ _)

theorem Params.measured (P : Params) (r : ℕ) : Measured P (P.marked r) := by
  induction r with
  | zero => exact boundary_measured P
  | succ r ih => rw [marked]; exact ih.parent

/-- Bound the descendants alone, retaining the exact parent contribution. -/
theorem Measured.descendants (h : Measured P X) :
    (X.parent P).volume - (X.parent P).law.total ≤
      (P.raw X.law).total * (2 * (X.scale (P.siblings X.law)).childMean) := by
  let Y := X.parent P
  let F := P.raw X.law
  have hs : Summable fun i : F.Sample ↦ Y.law.mass i * (Y.size i : ℝ) := h.parent_finite
  have hf : Summable fun i ↦ F.mass i * (X.family i : ℝ) := h.raw_size.summable
  have hv : Summable (fun i : F.Sample ↦ Y.law.mass i) := h.parent.valid.reg.finite
  have hu : Summable F.mass := h.valid.raw.finite
  have hi (i : F.Sample) :
      Y.law.mass i * (Y.size i : ℝ) - Y.law.mass i ≤
        F.mass i * (X.family i : ℝ) - F.mass i := by
    change Y.law.mass i * (X.family i : ℝ) - _ ≤ _
    rw [← mul_sub_one, ← mul_sub_one]
    have hc : (1 : ℝ) ≤ X.family i := by exact_mod_cast h.parent.pos i
    exact mul_le_mul_of_nonneg_right (h.valid.raw.clip_le P.T i).2 (sub_nonneg.mpr hc)
  have he := (hs.sub hv).tsum_le_tsum hi (hf.sub hu)
  rw [hs.tsum_sub hv, hf.tsum_sub hu] at he
  refine he.trans_eq ?_
  change (∑' i, (P.raw X.law).mass i * (X.family i : ℝ)) - (P.raw X.law).total = _
  rw [h.raw_size.tsum_eq]
  ring

theorem Measured.volume_step (h : Measured P X) :
    (X.parent P).volume ≤ (X.parent P).law.total +
      4 * exp P.T * P.siblings X.law * (P.raw X.law).total * X.volume := by
  have hu := (h.scale h.valid.siblings).childMean_le
  rw [MarkedLaw.scale_volume] at hu
  have he := mul_le_mul_of_nonneg_left hu h.valid.raw.total_nonneg
  linarith only [h.descendants, he]

end

end

end Papers.arxiv_2611_05981.SoftField
