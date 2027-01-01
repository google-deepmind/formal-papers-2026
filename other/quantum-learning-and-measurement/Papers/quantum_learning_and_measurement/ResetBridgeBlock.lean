/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.ResetBridgeMove

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A finite-outcome block bound with a signed residual

The first term carries the only singular factor on the segment.  The
normalization error of an arbitrary Hermitian split is charged against
the support of its residual.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {F X D Y Z C R E : Mat n}
variable {M : ℕ} {Ω : Type} [Fintype Ω] {H : Ω → Mat (Fin M → n)}

variable {t : ℝ}

lemma test_defect (hv : traceless V) (hx : proc V X) (hy : proc V Y)
    (hs : Y - X = E + R) (hf : tester V F) : |rp F E| ≤ support V R := by
  have h := difference_zero hx hy F hf
  rw [hs,add_mul,trace_add] at h
  rw [rp_comm,rp,eq_neg_of_add_eq_zero_left h,Complex.neg_re,abs_neg]
  exact (Complex.abs_re_le_norm _).trans (hf.cross_self.norm_le_support hv R)

lemma error_signal (hv : traceless V) (hs : D = E + R) (hz : cross V Z) (M : ℕ) :
    signal E M Z ≤ signal D M Z + M * support V R := by
  rw [signal,signal,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hd : (E*Z).trace = (D*Z).trace - (R*Z).trace := by rw [hs,add_mul,trace_add,
      add_sub_cancel_right]
  rw [hd]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl (hz.norm_le_support hv _))

lemma info_nonneg (hv : traceless V) (hc : C.PosDef) (he : E.IsHermitian) :
    0 ≤ jOne V C E := by
  obtain ⟨U,hU⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp hc.posSemidef.nonneg
  rw [star_eq_conjTranspose] at hU
  exact jOne_nonneg hv hU (admissible_of_posDef hc he hU).choose_spec

lemma infoWeight_pos : 0 < infoWeight := by unfold infoWeight; positivity
lemma phaseWeight_pos : 0 < phaseWeight := by unfold phaseWeight; positivity
lemma defectWeight_gt : 1 < defectWeight := by
  unfold defectWeight
  linarith [Real.sqrt_nonneg 2]

/-- `blockLimit` is given by `infoWeight * Real.sqrt M * a + 2 * phaseWeight * b + (2 *
defectWeight - 2) * M * r`. -/
def blockLimit (a b r : ℝ) (M : ℕ) : ℝ :=
  infoWeight * Real.sqrt M * a + 2 * phaseWeight * b + (2 * defectWeight - 2) * M * r

lemma blockLimit_nonneg {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) (M : ℕ) :
    0 ≤ blockLimit a b r M := by
  have hi := infoWeight_pos
  have hp := phaseWeight_pos
  have hr' : 0 ≤ 2 * defectWeight - 2 := by linarith [defectWeight_gt]
  unfold blockLimit
  positivity

theorem block_bound (hv : traceless V) (hx : proc V X) (hy : proc V Y)
    (hc : (mid X Y).PosDef) (hp : (blend X Y t).PosDef)
    (he : E.IsHermitian) (hs : Y - X = E + R) (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hb : blockValue V (mid X Y) (Y - X) M ≤ 9 / 50)
    (hH : ∀ y, (H y).PosSemidef) (hT : normalized V (∑ y, H y)) :
    Real.sqrt (fisher H (blend X Y t) E) ≤
      blockLimit (Real.sqrt (jOne V (mid X Y) E) / Real.sqrt (2 * min t (1-t)))
      (blockValue V (mid X Y) (Y-X) M) (support V R) M := by
  obtain ⟨U,hU⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp hp.posSemidef.nonneg
  rw [star_eq_conjTranspose] at hU
  have had := admissible_of_posDef hp he hU
  have hp' := hx.blend hy ht.1.le ht.2.le
  have hr := support_nonneg hv R
  have hi := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left (info_move hv hx hy hc he ht) (Nat.cast_nonneg (α := ℝ) M)))
    infoWeight_pos.le
  rw [Real.sqrt_mul (Nat.cast_nonneg M) (jOne V (mid X Y) E / _),
    Real.sqrt_div (info_nonneg hv hc he),← mul_assoc infoWeight (Real.sqrt M)] at hi
  unfold blockLimit
  rcases lt_or_ge M 3 with hm|hm
  · have h1 := phaseWeight_pos
    have h2 := block_nonneg hv (hx.mid hy) (Y-X) M
    have h3 : 0 ≤ 2*defectWeight-2 := by linarith [defectWeight_gt]
    refine ((small_block hm hv hp' hU had hH hT).trans hi).trans ?_
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨q,hq,Z,hz,hl,hb'⟩ := recover_block hm hv hp' hU had hr
    (fun _ hf => test_defect hv hx hy hs hf) hH hT
  have hq0 := zero_le_one.trans (cq_ge q)
  have ha := compensated_phase hv hx hy ⟨ht.1.le,ht.2.le⟩ hq hz hl hb
  have ha' := mul_le_mul_of_nonneg_left (error_signal hv hs hz M) hq0
  have hh := mul_le_mul_of_nonneg_right (cq_tight q) (mul_nonneg (Nat.cast_nonneg M) hr)
  unfold phaseWeight defectWeight
  unfold signal at ha ha'
  linarith only [ha,ha',hh,hi,hb']

end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
