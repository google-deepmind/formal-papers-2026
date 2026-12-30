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

public import Papers.quantum_learning_and_measurement.StopBridgeNumerical

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Matrix Finset Module QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Radius
open Phase.UnitaryMemory Phase.Certification QuantumLearning.Block.Lower

variable {D A B R κ η ω ι : Type} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ι] [DecidableEq ι]
  {m n j : ℕ}

theorem numerical_vector (M : Mat D) {r : Ket D} (hr : ‖r‖ = 1) :
    ∃ v : Ket D, ‖v‖ = 1 ∧ ‖M‖ ≤ 2 * ‖⟪v,act M v⟫_ℂ‖ := by
  let T := Matrix.toEuclideanLin M
  have ht : Continuous (fun x => ‖diagValue T x‖) :=
    (continuous_id.inner T.continuous_of_finiteDimensional).norm
  obtain ⟨v,hv,he⟩ := (isCompact_sphere (0 : Ket D) 1).exists_isMaxOn
    ⟨r,by simp [hr]⟩ ht.continuousOn
  refine ⟨v,by simpa using hv,channel_norm_of_unit (by positivity) ?_⟩
  exact numerical_bound (T:=T) (norm_nonneg (diagValue T v))
    (fun x hx => he (show x ∈ Metric.sphere 0 1 by simp [hx]))

theorem unitary_action {U : Mat D} (hu : Uᴴ * U = 1) (x y : Ket D) :
    ⟪act U x, act U y⟫_ℂ = ⟪x,y⟫_ℂ := by
  rw [act_inner,hu,Matrix.one_mulVec,EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]

theorem unitary_norm {U : Mat D} (hu : Uᴴ * U = 1) {x : Ket D} (hx : ‖x‖ = 1) :
    ‖act U x‖ = 1 := by
  have he := congrArg RCLike.re (unitary_action hu x x)
  rw [inner_self_eq_norm_sq,inner_self_eq_norm_sq,hx] at he
  nlinarith only [he,norm_nonneg (act U x)]

theorem unitary_vector (B : Mat D) {U : Mat D} (hu : Uᴴ * U = 1)
    {r : Ket D} (hr : ‖r‖ = 1) :
    ∃ v : Ket D, ‖v‖ = 1 ∧ ‖U-B‖ ≤ 2 * ‖1 - ⟪act U v,act B v⟫_ℂ‖ := by
  let M := Uᴴ * (U-B)
  obtain ⟨v,hv,h⟩ := numerical_vector M hr
  have hm : U*M = U-B := by
    rw [show M = Uᴴ*(U-B) from rfl,← Matrix.mul_assoc,mul_eq_one_comm.mp hu,Matrix.one_mul]
  have hn := (norm_mul_le U M).trans (mul_le_of_le_one_left (norm_nonneg _)
    (channel_iso_norm hu))
  rw [hm] at hn
  have he : ⟪act U v,act U v⟫_ℂ = 1 := by
    rw [unitary_action hu,inner_self_eq_norm_sq_to_K,hv]
    simp
  rw [← unitary_action hu,← act_mul,hm,channel_act_sub,inner_sub_right,he] at h
  exact ⟨v,hv,hn.trans h⟩

omit [DecidableEq κ] in
theorem unitary_overlap (K : κ → Mat D) (hk : ∑ j, (K j)ᴴ * K j = 1)
    {U : Mat D} (hu : Uᴴ * U = 1) {r : Ket D} (hr : ‖r‖ = 1) :
    ∃ v : Ket D, ‖v‖ = 1 ∧
      echoHalfDiamond (∑ j, choiOp (K j)) (choiOp U) ≤
        4 * ‖1 - ⟪act U v,act (certAmplitude K U r) v⟫_ℂ‖ := by
  obtain ⟨v,hv,he⟩ := unitary_vector (certAmplitude K U r) hu hr
  have hb : echoHalfDiamond (∑ j, choiOp (K j)) (choiOp U) ≤
      2 * ‖U - certAmplitude K U r‖ := cert_unitary K hk hu hr
  exact ⟨v,hv,by linarith only [he,hb]⟩

end Phase.Radius
end

end Papers.quantum_learning_and_measurement
