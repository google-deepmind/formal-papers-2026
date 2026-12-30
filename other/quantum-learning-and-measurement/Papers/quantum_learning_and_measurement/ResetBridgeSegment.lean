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

public import Papers.quantum_learning_and_measurement.ResetBridgeSplit

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The full single-block estimate without regularity hypotheses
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

theorem segment_information (hv : traceless V) (hx : proc V X) (hy : proc V Y)
    (hc : respects (mid X Y) E) (he : E.IsHermitian) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    jOne V (blend X Y t) E ≤ jOne V (mid X Y) E/(2*min t (1-t)) := by
  obtain ⟨U,hU⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp (hx.mid hy).1.nonneg
  rw [star_eq_conjTranspose] at hU
  obtain ⟨W,hW⟩ := hc.lift (hx.mid hy).1.isHermitian he hU
  have hp : 0 < 2*min t (1-t) := mul_pos (by norm_num) (lt_min ht.1 (sub_pos.mpr ht.2))
  apply csSup_le (oneValues_nonempty hv _ _)
  rintro _ ⟨m,G,hG,hg,rfl⟩
  refine le_trans ?_ (div_le_div_of_nonneg_right (oneFisher_le_jOne hU hW hG hg) hp.le)
  rw [oneFisher,oneFisher,Finset.sum_div]
  apply Finset.sum_le_sum
  intro i _
  rcases (rp_nonneg (hG i) (hx.mid hy).1).eq_or_lt with h0|hpos
  · rw [null_slope (hG i) hU hW h0.symm]
    simp
  rw [show ∀ a b c : ℝ, a / b / c = a / (c*b) by intros; simp only [div_eq_mul_inv,
      _root_.mul_inv_rev,mul_assoc]]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hp hpos)
    (probability_move hx.1 hy.1 (hG i) t)

lemma information_nonneg (hv : traceless V) (hp : C.PosSemidef) (hc : respects C E) (he :
    E.IsHermitian) :
    0 ≤ jOne V C E := by
  obtain ⟨U,hU⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp hp.nonneg
  rw [star_eq_conjTranspose] at hU
  exact jOne_nonneg hv hU (hc.lift hp.isHermitian he hU).choose_spec

theorem segment_block (hv : traceless V) (hx : proc V X) (hy : proc V Y)
    (hc : respects (mid X Y) E)
    (he : E.IsHermitian) (hs : Y - X = E + R) (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hb : blockValue V (mid X Y) (Y - X) M ≤ 9 / 50)
    (hH : ∀ y, (H y).PosSemidef) (hT : normalized V (∑ y, H y)) :
    Real.sqrt (fisher H (blend X Y t) E) ≤
      blockLimit (Real.sqrt (jOne V (mid X Y) E) / Real.sqrt (2 * min t (1-t)))
      (blockValue V (mid X Y) (Y-X) M) (support V R) M := by
  obtain ⟨U,hU⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp (hx.blend hy ht.1.le
      ht.2.le).1.nonneg
  rw [star_eq_conjTranspose] at hU
  have had := (hc.move hx.1 hy.1 ht).lift (hx.blend hy ht.1.le ht.2.le).1.isHermitian he hU
  have hp' := hx.blend hy ht.1.le ht.2.le
  have hr := support_nonneg hv R
  have hi := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left (segment_information hv hx hy hc he ht) (Nat.cast_nonneg (α :=
        ℝ) M)))
    infoWeight_pos.le
  rw [Real.sqrt_mul (Nat.cast_nonneg M) (jOne V (mid X Y) E / _),
    Real.sqrt_div (information_nonneg hv (hx.mid hy).1 hc he),← mul_assoc infoWeight (Real.sqrt M)]
        at hi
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
