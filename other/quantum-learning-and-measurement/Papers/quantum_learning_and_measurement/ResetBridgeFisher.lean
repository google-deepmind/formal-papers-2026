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

public import Papers.quantum_learning_and_measurement.FisherUpper
public import Papers.quantum_learning_and_measurement.ResetConstants

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A signed tangent in a single reset block

The derivative can change the total weight.  Keep the actual cross block
returned by the gauge minimax argument, including its midpoint loss.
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

variable {k : Type} [Fintype k] {U : Matrix n k ℂ} {r : ℝ}

theorem recover_block (hm : 3 ≤ M) (hv : traceless V) (hx : proc V X)
    (hX : X = U * Uᴴ) (had : ∃ W : Matrix n k ℂ, E = W * Uᴴ + U * Wᴴ)
    (hr : 0 ≤ r) (hr' : ∀ F, tester V F → |rp F E| ≤ r)
    (hH : ∀ y, (H y).PosSemidef) (ht : normalized V (∑ y, H y)) :
    ∃ q ∈ Set.Icc (0:ℝ) 1, ∃ Z, cross V Z ∧
      scaledLoss M X Z = 9/20 * (q / cq q)^2 ∧
      Real.sqrt (fisher H X E) ≤
        infoWeight * Real.sqrt (M*jOne V X E) +
        (5/3) * cq q * (M * ‖(E*Z).trace‖) + cq q * M * r := by
  classical
  obtain ⟨B,s,hE,hs,ha,hj⟩ := optimal_amplitude hv hX had
  obtain ⟨q,hq,Y,T,hy,hsig,hb⟩ :=
    fisher_double (by omega : 0 < M) hv hx hX hE (show 0 ≤ r/2 by positivity)
      (fun F hf => by linarith only [hr' F hf]) hH ht
  have hm' : 3 ≤ (M:ℝ) := by exact_mod_cast hm
  have hp : 0 < (M:ℝ) := by linarith
  obtain ⟨Z,hc,hz,hi⟩ := recovered_phase hx hX hE hs ha (allowance_nonneg M hq)
    (allowance_small hm' hq) hy hsig hb
  refine ⟨q,hq,Z,hc,recovered_loss hp hz,?_⟩
  have hroot : Real.sqrt (M*jOne V X E) = 2*Real.sqrt M*s := by
    rw [← hj,show (M:ℝ)*(4*s^2) = (2*Real.sqrt M*s)^2 by
      rw [mul_pow,mul_pow,Real.sq_sqrt hp.le];ring,Real.sqrt_sq (by positivity)]
  rw [hroot,infoWeight]
  have hc' : 0 < cq q := lt_of_lt_of_le zero_lt_one (cq_ge q)
  exact (undo_hurdle hp hq hi).trans (by
    linarith only [mul_le_mul_of_nonneg_right hq.2
      (show 0 ≤ (1+Real.sqrt (5/2))*(2*Real.sqrt M*s) by positivity),
      mul_le_mul_of_nonneg_left (Complex.im_le_norm (E*Z).trace)
        (show 0 ≤ (5/3)*cq q*M by positivity)])

theorem small_block (hm : M < 3) (hv : traceless V) (hx : proc V X)
    (hX : X = U * Uᴴ) (had : ∃ W : Matrix n k ℂ, E = W * Uᴴ + U * Wᴴ)
    (hH : ∀ y, (H y).PosSemidef) (ht : normalized V (∑ y, H y)) :
    Real.sqrt (fisher H X E) ≤ infoWeight * Real.sqrt (M*jOne V X E) := by
  have hj := jOne_nonneg hv hX had.choose_spec
  have hs : (M:ℝ) ≤ 2 := by exact_mod_cast (by omega : M ≤ 2)
  have hh : (M:ℝ)^2 ≤ 4*M := by nlinarith [Nat.cast_nonneg (α := ℝ) M]
  have hc := (fisher_crude hv hx hX had hH ht).trans (mul_le_mul_of_nonneg_right hh hj)
  have hp : Real.sqrt (fisher H X E) ≤ 2*Real.sqrt (M*jOne V X E) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (fisher_nonneg hx.1 hH E),mul_pow,Real.sq_sqrt (by positivity)]
    linarith only [hc]
  apply hp.trans (mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _))
  unfold infoWeight
  linarith [Real.le_sqrt_of_sq_le (by norm_num : (1:ℝ)^2 ≤ 5/2)]

end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
