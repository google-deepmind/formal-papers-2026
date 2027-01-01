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

public import Papers.quantum_learning_and_measurement.EchoRotation
public import Papers.quantum_learning_and_measurement.EchoScale
public import Papers.quantum_learning_and_measurement.EchoTraceWitness

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Tensorization of trace distance at the fluctuation scale
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.UnitaryMemory



open QuantumLearning.Block.Lower
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X Y E F : Mat ι}

theorem turn_size {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) (he : IsStarProjection E)
    (hx : X.PosSemidef) (tx : X.trace = 1) :
    1-t^2 ≤ ‖(turnTest E t * X).trace‖ ∧ ‖(turnTest E t * X).trace‖ ≤ 1 := by
  have hp := Matrix.nonneg_iff_posSemidef.mp he.nonneg
  have hq := Matrix.nonneg_iff_posSemidef.mp he.one_sub_nonneg
  have h1 := rp_nonneg hx hp
  have h2 := rp_nonneg hx hq
  rw [rp_complement _ tx] at h2
  have hs : 0 ≤ 1-t^2 := by nlinarith
  rw [turn_eval hp hx tx]
  have hh : (2*rp X E - 1)^2 ≤ 1 := by nlinarith
  constructor
  · apply le_trans (show 1-t^2 ≤ Real.sqrt (1-t^2) from Real.le_sqrt_of_sq_le
        (by nlinarith [mul_nonneg hs (sq_nonneg t)]))
    exact le_trans (le_of_eq (by simp)) (Complex.re_le_norm _)
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).mp
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [← sq,Real.sq_sqrt hs]
  nlinarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg t)]

theorem turn_gap {t : ℝ} (ht : 0 ≤ t) (he : E.PosSemidef) (hx : X.PosSemidef)
    (hy : Y.PosSemidef) (tx : X.trace = 1) (ty : Y.trace = 1) :
    ‖(turnTest E t * X).trace - (turnTest E t * Y).trace‖ = 2*t*|rp X E - rp Y E| := by
  rw [turn_eval he hx tx,turn_eval he hy ty,add_sub_add_left_eq_sub,
      ← _root_.sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_I,mul_one,
      Complex.norm_real,Real.norm_eq_abs]
  rw [show t*(2*rp X E-1)-t*(2*rp Y E-1) = 2*t*(rp X E-rp Y E) by ring,
      abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*t)]

theorem collective_distance (hx : X.PosSemidef) (hy : Y.PosSemidef) (tx : X.trace = 1)
    (ty : Y.trace = 1) {n : ℕ} (hn : 1 ≤ n) :
    min 1 (Real.sqrt n * (traceNorm (X-Y)/2)) / 10 ≤
      traceNorm (copies n X - copies n Y)/2 := by
  have hh : IsSelfAdjoint (X-Y) := by
    change (X-Y)ᴴ = X-Y
    rw [conjTranspose_sub,hx.isHermitian.eq,hy.isHermitian.eq]
  obtain ⟨E,he,hs⟩ := helstrom hh
  have hp : ∀ R : Mat ι, pair R (X-Y) = rp X R - rp Y R := by
    intro R
    rw [rp_comm X R,rp_comm Y R]
    change (R*(X-Y)).trace.re = (R*X).trace.re - (R*Y).trace.re
    rw [Matrix.mul_sub,trace_sub,Complex.sub_re]
  rw [hp,hp,rp_complement _ tx,rp_complement _ ty,
    show 1-rp X E - (1-rp Y E) = -(rp X E-rp Y E) by ring,abs_neg] at hs
  rw [show traceNorm (X-Y)/2 = |rp X E - rp Y E| by linarith]
  obtain ⟨t,ht,hu,h1,hf⟩ := centered_scale (abs_nonneg (rp X E - rp Y E)) hn
  have h2 := turn_size ht hu he hx tx
  have h3 := turn_size ht hu he hy ty
  have h4 := turn_gap ht (Matrix.nonneg_iff_posSemidef.mp he.nonneg) hx hy tx ty
  have h5 := char_lift (abs_nonneg _) ht h1 hf h2.2 h3.2 h3.1 h4
  have h6 := powers_test (turn_unit ht hu he) n X Y
  linarith only [h5,h6]

end Phase.UnitaryMemory


end

end Papers.quantum_learning_and_measurement
