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

public import Papers.quantum_learning_and_measurement.BlockGeneralLoss
public import Papers.quantum_learning_and_measurement.BlockConverse

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The continuous-outcome strategy and trace-distance converses

The estimator is Borel measurable. Its values may be arbitrary matrices.
Only its success probability on the hard process family enters.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

universe u v

namespace Last

open Lower

variable {T A B : Type u} [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B]
  {Ω : Type v} [MeasurableSpace Ω] {pre : Earlier T} {ε : ℝ}
  {n r : ℕ} {p : Source B (T × A) → Set Ω → ℝ}

theorem Earlier.binary_of_dist (pre : Earlier T) {X Y : Mat (B × T × A)}
    (h : pre.dist X Y ≤ ε) : BinaryClose X Y ε := by
  rw [← close_normalized]
  intro E F he hf ht
  have h₀ := ((bell_binary pre he hf ht).le (X - Y)).trans h
  rw [bell_pair, bell_pair] at h₀
  have hh : normalized (X - Y) = normalized X - normalized Y := by
    rw [normalized, smul_sub, normalized, normalized]
  rwa [hh, pair_sub, pair_sub] at h₀

namespace Learner

theorem strategy (h : Learner r n p) (hb : 2 ≤ Fintype.card B)
    (he : 0 < ε) (he' : scale * ε < 1 / 2)
    {Y : Ω → Mat (B × T × A)} (hm : Measurable Y)
    (hs : ∀ X, 1 / 2 ≤ p X {y | pre.dist X.val (Y y) ≤ ε}) :
    let D : ℝ := (pre.dimension * Fintype.card A * Fintype.card B : ℕ)
    D ^ 2 ≤ 18 * scale ^ 2 * n * ε ^ 2 ∧
    D ^ 3 ≤ 324 * scale ^ 2 * n * Real.sqrt r * ε ^ 2 := by
  rw [← pre.full_card A B]
  refine h.tradeoff hb he he' Y (fun X y => pre.dist X.val (Y y)) ?_ ?_ hs
    (fun _ _ _ => pre.binary_of_dist)
  · exact fun X Z y => (pre.dist_triangle _ _ _).trans
      (add_le_add (pre.dist_le_op _ _) le_rfl)
  · exact fun X _ => measurableSet_le
      ((pre.dist_continuous X.val).measurable.comp hm) measurable_const

theorem trace_lower (h : Learner r n p) (hb : 2 ≤ Fintype.card B)
    (he : 0 < ε) (he' : scale * ε < 1 / 2)
    {Y : Ω → Mat (B × T × A)} (hm : Measurable Y)
    (hs : ∀ X, 1 / 2 ≤ p X {y | traceNorm (pre.test X.val - Y y) ≤ ε}) :
    let D : ℝ := (pre.dimension * Fintype.card A * Fintype.card B : ℕ)
    D ^ 2 ≤ 18 * scale ^ 2 * n * ε ^ 2 ∧
    D ^ 3 ≤ 324 * scale ^ 2 * n * Real.sqrt r * ε ^ 2 := by
  rw [← pre.full_card A B]
  refine h.tradeoff hb he he' (fun y => (Fintype.card (B × T × A) : ℂ) • Y y)
    (fun X y => traceNorm (pre.test X.val - Y y)) ?_ ?_ hs ?_
  · intro X Z y
    have hd := (Earlier.trace_le_dist (pre.of_device X.property)
      (pre.of_device Z.property)).trans (pre.dist_le_op _ _)
    have hh := traceNorm_add_le (normalized X.val - normalized Z.val)
      (normalized Z.val - Y y)
    rw [sub_add_sub_cancel] at hh
    rw [pre.output, pre.output]
    exact hh.trans (add_le_add hd le_rfl)
  · intro X e
    have hc : Continuous (fun Z => traceNorm (pre.test X.val - Z)) :=
      traceNorm_continuous.comp (continuous_const.sub continuous_id)
    exact measurableSet_le (hc.measurable.comp hm) measurable_const
  · intro X y e hh
    rw [← close_normalized, normalized_scale, ← pre.output]
    exact traceNorm_close hh

end Learner
end Last


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
