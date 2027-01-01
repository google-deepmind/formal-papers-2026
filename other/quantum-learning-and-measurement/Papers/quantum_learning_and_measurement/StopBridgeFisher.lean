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

public import Papers.quantum_learning_and_measurement.StopBridgeReplica

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix QuantumLearning.CombFactor Finset
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.UnitaryMemory
open Phase.VectorMemory

variable {r p h m : ℕ} {n : Type} [Fintype n] [DecidableEq n]
  {f : (Fin p → ℝ) → Mat n} {A : Option (Fin p) → Mat n}
  {u : Fin h → ℝ} {G : Matrix (Fin h) (Fin p) ℝ}
  {P : (Fin p → ℝ) → Fin h → ℝ} {J : Fin h → Mat (Slots m n)}

/-- `recordFisher` is given by `Matrix.of fun i j => ∑ w, G w i * G w j / u w`. -/
def recordFisher (u : Fin h → ℝ) (G : Matrix (Fin h) (Fin p) ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j => ∑ w, G w i * G w j / u w

/-- `squareRows` is given by `diagonal (fun w => (Real.sqrt (u w))⁻¹) * G`. -/
def squareRows (u : Fin h → ℝ) (G : Matrix (Fin h) (Fin p) ℝ) :=
  diagonal (fun w => (Real.sqrt (u w))⁻¹) * G

theorem Matches.fisher_factor (he : Matches u G P) :
    recordFisher u G = (squareRows u G)ᵀ * squareRows u G := by
  ext i j
  rw [recordFisher,Matrix.of_apply,Matrix.mul_apply]
  simp only [transpose_apply,squareRows,Matrix.diagonal_mul]
  refine sum_congr rfl fun w _ => ?_
  have hn : 0 ≤ u w := he.nominal ▸ he.positive 0 w
  rw [div_eq_mul_inv,← Real.sq_sqrt hn,Real.sqrt_sq (Real.sqrt_nonneg _),← inv_pow]
  ring

theorem Matches.fisher_rank (he : Matches u G P) :
    (recordFisher u G).rank = G.rank := by
  rw [he.fisher_factor,Matrix.rank_transpose_mul_self]
  refine le_antisymm (Matrix.rank_mul_le_right _ _) ?_
  have hh : diagonal (fun w => Real.sqrt (u w)) * squareRows u G = G := by
    ext w i
    rw [Matrix.diagonal_mul,squareRows,Matrix.diagonal_mul]
    have hn : 0 ≤ u w := he.nominal ▸ he.positive 0 w
    rcases hn.eq_or_lt with hz|hp
    · simp [he.null hz.symm i]
    · rw [← mul_assoc,mul_inv_cancel₀ (Real.sqrt_pos.mpr hp).ne',one_mul]
  exact (congrArg Matrix.rank hh.symm).trans_le (Matrix.rank_mul_le_right _ _)

theorem Matches.fixed_draw (he : Matches u G P) (hr : (recordFisher u G).rank = 0) :
    Matches u G (fun _ => u) := by
  let v := Pi.basisFun ℝ (Fin h)
  let w := Pi.basisFun ℝ (Fin p)
  rw [he.fisher_rank,Matrix.rank_eq_finrank_range_toLin G v w,Submodule.finrank_eq_zero,
    LinearMap.range_eq_bot] at hr
  have hz : G = 0 := (Matrix.toLin w v).injective (by rw [hr,map_zero])
  refine ⟨fun _ => ?_,fun _ => ?_,rfl,?_⟩
  · rw [← he.nominal]
    exact he.positive 0
  · rw [← he.nominal]
    exact he.total 0
  · intro i w
    rw [hz,Matrix.zero_apply]
    exact hasDerivAt_const _ _

theorem reproduce_fisher (hu : Sensor f A) (ht : JointTester J) (hm : 0 < m)
    (hr : (recordFisher (outputLaw J f 0) (gradients (outputLaw J f))).rank = r) :
    Replicates f m r (outputLaw J f 0) (gradients (outputLaw J f)) ∧
    ∃ T : Fin h → Mat (Slots m n), JointTester T ∧
      outputLaw T f 0 = outputLaw J f 0 ∧
      gradients (outputLaw T f) = gradients (outputLaw J f) ∧
      ∃ (W : Matrix (n × PureAux n r p) (Direction r) ℂ)
        (M : Matrix (Fin h) (Direction r) ℝ),
          Wᴴ * W = 1 ∧ Mᵀ * M = 1 ∧
          outputLaw T f = repeatedLaw (controlledGate W f) M m := by
  have := ht.nonempty_input hm
  rw [(matches_joint hu hm ht).fisher_rank] at hr
  have hk := reproduce hu ht hm hr
  refine ⟨hk,?_⟩
  obtain ⟨W,D,M,hw,_,hh,he⟩ := hk
  obtain ⟨T,hs,hl⟩ := repeated_joint hu hw hh m
  refine ⟨T,hs,?_,?_,W,M,hw,hh,hl⟩
  · rw [hl,he.nominal]
  · rw [hl,he.gradient]

end Phase.UnitaryMemory
end

end Papers.quantum_learning_and_measurement
