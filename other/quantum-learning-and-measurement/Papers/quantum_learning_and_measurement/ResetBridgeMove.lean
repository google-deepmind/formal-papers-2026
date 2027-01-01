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

public import Papers.quantum_learning_and_measurement.ResetBridgePhase
public import Papers.quantum_learning_and_measurement.FisherBounds

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Moving the Fisher and phase constraints along the binary segment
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

omit [Nonempty n] [DecidableEq n] in
lemma null_slope {k : Type} [Fintype k] {U W : Matrix n k ℂ} (hf : F.PosSemidef)
    (hx : X = U * Uᴴ) (hd : D = W * Uᴴ + U * Wᴴ) (hz : rp F X = 0) : rp F D = 0 := by
  have h := block_cauchy hf (gram_block U W)
  rw [← hx,hz,mul_zero] at h
  have h0 : ‖(F*(W*Uᴴ)).trace‖ = 0 := by nlinarith
  have he : U*Wᴴ = (W*Uᴴ)ᴴ := by rw [conjTranspose_mul,conjTranspose_conjTranspose]
  rw [hd,he,rp_add,rp_conj hf.isHermitian,rp,norm_eq_zero.mp h0]
  simp

omit [Nonempty n] [DecidableEq n] in
lemma probability_move (hx : X.PosSemidef) (hy : Y.PosSemidef) (hf : F.PosSemidef)
    (t : ℝ) :
    2 * min t (1-t) * rp F (mid X Y) ≤ rp F (blend X Y t) := by
  rw [mid,blend,rp_smul,rp_add,rp_add,rp_smul,rp_smul]
  linarith only [mul_le_mul_of_nonneg_right (min_le_left t (1-t)) (rp_nonneg hf hy),
    mul_le_mul_of_nonneg_right (min_le_right t (1-t)) (rp_nonneg hf hx)]

theorem info_move (hv : traceless V) (hx : proc V X) (hy : proc V Y)
    (hc : (mid X Y).PosDef) (he : E.IsHermitian) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    jOne V (blend X Y t) E ≤ jOne V (mid X Y) E/(2*min t (1-t)) := by
  obtain ⟨U,hU⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp hc.posSemidef.nonneg
  rw [star_eq_conjTranspose] at hU
  obtain ⟨W,hW⟩ := admissible_of_posDef hc he hU
  have hp : 0 < 2*min t (1-t) := mul_pos (by norm_num) (lt_min ht.1 (sub_pos.mpr ht.2))
  apply csSup_le (oneValues_nonempty hv _ _)
  rintro _ ⟨m,G,hG,hg,rfl⟩
  refine le_trans ?_ (div_le_div_of_nonneg_right (oneFisher_le_jOne hU hW hG hg) hp.le)
  rw [oneFisher,oneFisher,Finset.sum_div]
  apply Finset.sum_le_sum
  intro i _
  rcases (rp_nonneg (hG i) hc.posSemidef).eq_or_lt with h0|hpos
  · rw [null_slope (hG i) hU hW h0.symm]
    simp
  rw [show ∀ a b c : ℝ, a / b / c = a / (c*b) by intros; simp only [div_eq_mul_inv,
      _root_.mul_inv_rev,mul_assoc]]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hp hpos)
    (probability_move hx.1 hy.1 (hG i) t)

omit [Nonempty n] [DecidableEq n] in
lemma loss_move (X Y Z : Mat n) (M : ℕ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    scaledLoss M (mid X Y) Z ≤ scaledLoss M (blend X Y t) Z + signal (Y-X) M Z / 2 := by
  have hd : rp Y Z - rp X Z = ((Y-X)*Z).trace.re := by
    rw [sub_mul,trace_sub,Complex.sub_re]
    rfl
  have hs : (t-1/2)*(rp Y Z-rp X Z) ≤ (1/2)*‖((Y-X)*Z).trace‖ := by
    rw [hd]
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul (abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩)
      (Complex.abs_re_le_norm _) (abs_nonneg _) (by norm_num)
  rw [scaledLoss,scaledLoss,mid_loss,blend_loss,signal]
  linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) M)]

omit [Nonempty n] in
lemma difference_zero (hx : proc V X) (hy : proc V Y) (F : Mat n) (hf : tester V F) :
    ((Y-X)*F).trace = 0 := by
  rw [sub_mul,trace_sub,hf.2 _ hx,hf.2 _ hy,sub_self]

lemma cq_tight (q : ℝ) : cq q ≤ 1 + Real.sqrt 2 := by
  unfold cq
  exact add_le_add le_rfl (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg q]))

lemma cq_cost {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) : cq q * (q/cq q)^2 ≤ 1 := by
  have hc := cq_ge q
  have hp : 0 < cq q := by linarith
  rw [show cq q * (q/cq q)^2 = q^2/cq q by field_simp,div_le_iff₀ hp]
  nlinarith [hq.1,hq.2]

theorem compensated_phase {q : ℝ} (hv : traceless V) (hx : proc V X) (hy : proc V Y)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hz : cross V Z) (hl : scaledLoss M (blend X Y t) Z = 9 / 20 * (q / cq q) ^ 2)
    (hb : blockValue V (mid X Y) (Y - X) M ≤ 9 / 50) :
    cq q * signal (Y-X) M Z ≤ (1+Real.sqrt 2)*blockValue V (mid X Y) (Y-X) M := by
  have hc := hx.mid hy
  have hq0 := zero_le_one.trans (cq_ge q)
  have hd := phase_dilution hv hc (difference_zero hx hy) hz M
  have hm := loss_move X Y Z M ht
  rw [hl] at hm
  have hs := bridged_phase hq0 (cq_tight q) (cq_cost hq) hb
    (show scaledLoss M (mid X Y) Z ≤ 9*(q/cq q)^2/20 +
      blockValue V (mid X Y) (Y-X) M / 2 * max 1 (scaledLoss M (mid X Y) Z / (7/25)) by
        linarith only [hm,hd])
  refine (mul_le_mul_of_nonneg_left hd hq0).trans ?_
  rw [mul_left_comm,mul_comm (1+Real.sqrt 2)]
  exact mul_le_mul_of_nonneg_left hs (block_nonneg hv hc _ M)

end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
