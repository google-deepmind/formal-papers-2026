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

public import Papers.quantum_learning_and_measurement.BlockMetric

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Trace and strategy norm bounds in operator norm

This gives the two inequalities of the tester norm comparison with
the unnormalized Choi convention. Continuity also holds for raw models
outside the affine space.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

universe u v

namespace Lower

variable {D : Type u} [Fintype D] [DecidableEq D] {E X Y : Mat D}

theorem effect_pair (he : 0 ≤ E) (X : Mat D) :
    |pair E X| ≤ (Matrix.trace E).re * ‖X‖ := by
  by_cases hz : X = 0
  · simp [hz, pair]
  have hn := norm_pos_iff.mpr hz
  let K := ‖X‖⁻¹ • X
  have hk : ‖K‖ ≤ 1 := by
    simp [K, norm_smul, inv_mul_cancel₀ hn.ne']
  have hb : |pair K E| ≤ (Matrix.trace E).re := by
    have hp : traceNorm E = (Matrix.trace E).re := by
      rw [traceNorm, CFC.abs_of_nonneg E he]
    have h₁ := trace_dual_bound E hk
    have h₂ := trace_dual_bound E (K := -K) (by rwa [norm_neg])
    rw [hp] at h₁ h₂
    rw [show pair (-K) E = -pair K E by rw [pair, neg_mul, trace_neg, Complex.neg_re, pair]] at h₂
    exact abs_le.mpr ⟨neg_le.mp h₂, h₁⟩
  have h : pair K E = ‖X‖⁻¹ * pair E X := by
    rw [pair, show K = _ from rfl, smul_mul_assoc, trace_smul, Complex.real_smul,
      Complex.re_ofReal_mul, trace_mul_comm, pair]
  rwa [h, abs_mul, abs_of_pos (inv_pos.mpr hn), inv_mul_le_iff₀ hn, mul_comm ‖X‖] at hb

theorem traceNorm_le_op (X : Mat D) :
    traceNorm X ≤ (Fintype.card D : ℝ) * ‖X‖ := by
  obtain ⟨K, hk, he⟩ := trace_dual X
  have hp := effect_pair (zero_le_one (α := Mat D)) (K * X)
  rw [pair, one_mul, trace_one, Complex.natCast_re] at hp
  rw [← he, pair]
  exact (le_abs_self _).trans (hp.trans (mul_le_mul_of_nonneg_left
    ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hk)) (by positivity)))

theorem traceNorm_diff (X Y : Mat D) :
    traceNorm X - traceNorm Y ≤ (Fintype.card D : ℝ) * ‖X - Y‖ := by
  have h := traceNorm_add_le (X - Y) Y
  rw [sub_add_cancel] at h
  exact (sub_le_iff_le_add.mpr h).trans (traceNorm_le_op _)

theorem traceNorm_continuous : Continuous (traceNorm : Mat D → ℝ) := by
  apply LipschitzWith.continuous (K := Fintype.card D)
  apply LipschitzWith.of_dist_le_mul
  intro X Y
  rw [Real.dist_eq, dist_eq_norm]
  simp only [NNReal.coe_natCast]
  exact abs_le.mpr ⟨by rw [neg_le, neg_sub, norm_sub_rev]; exact traceNorm_diff _ _,
    traceNorm_diff _ _⟩

end Lower

namespace Last

open Lower

variable {T A B : Type u} [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B]
  {Ω : Type v} [Fintype Ω] {pre : Earlier T}
  {E F X Y : Mat (B × T × A)}

theorem strategy_le_op (pre : Earlier T) (X : Mat (B × T × A)) :
    strategyNorm pre X ≤ ‖X‖ := by
  apply strategy_le_iff.mpr
  intro E F h
  apply (add_le_add (effect_pair h.1 X) (effect_pair h.2.1 X)).trans
  rw [← add_mul, ← Complex.add_re, ← trace_add, h.2.2.trace, one_mul]

theorem Earlier.dist_le_op (pre : Earlier T) (X Y : Mat (B × T × A)) :
    pre.dist X Y ≤ ‖X - Y‖ := strategy_le_op pre _

omit [DecidableEq B] in
theorem Earlier.dist_continuous (pre : Earlier T) (X : Mat (B × T × A)) :
    Continuous (pre.dist X) := by
  classical
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro Y Z
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]
  have h₁ := pre.dist_triangle X Z Y
  rw [pre.dist_symm Z Y] at h₁
  exact abs_le.mpr (by constructor <;>
    linarith only [h₁, pre.dist_triangle X Y Z, pre.dist_le_op Y Z])

end Last


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
