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

public import Papers.quantum_learning_and_measurement.ResetBridgeJoint

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Linear maps of a vector estimate and singular directions
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open QuantumLearning.StopBridge

noncomputable section
namespace QuantumLearning.Reset.Precision

variable {p h r : ℕ} {Ω : Type} [Fintype Ω]
variable {P : Ω → (Fin p → ℝ) → ℝ} {Y : Fin h → Ω → ℝ}
variable {μ : Fin h → ℝ}
variable {G : Matrix (Fin h) (Fin p) ℝ} {V : Matrix (Fin h) (Fin h) ℝ}
variable {b : ℝ} {B : Procedures (Fin p → ℝ)}


open Phase.UnitaryMemory (mix mix_mean)

lemma mix_coordinates (P : Ω → ℝ) (Y : Fin h → Ω → ℝ)
    (R : Matrix (Fin r) (Fin h) ℝ) (i : Fin r) :
    ∑ y, mix R Y i y * P y = ∑ j, R i j * ∑ y, Y j y * P y := by
  simp only [mix,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

theorem Centered.transform (hj : Centered P Y G V) (R : Matrix (Fin r) (Fin h) ℝ) :
    Centered P (mix R Y) (R*G) (R*V*Rᵀ) := by
  constructor
  · intro i
    rw [mix_mean (fun y => P y 0)]
    simp [hj.zero]
  · intro i v
    rw [coordinate_apply,← mulVec_mulVec]
    rw [show StopBridge.mean (mix R Y i) (observe v P) =
      fun t => ∑ j, R i j * StopBridge.mean (Y j) (observe v P) t from
        funext fun t => mix_coordinates (fun y => observe v P y t) Y R i]
    exact HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hj.response j v).const_mul _
  intro i j
  rw [mix_mean (fun y => P y 0 * mix R Y i y) Y R j,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [transpose_apply,mul_comm (R j k),Matrix.mul_apply]
  congr 1
  simp only [Phase.UnitaryMemory.mix,Finset.mul_sum,Finset.sum_mul,← hj.covariance]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- `singleRow` is given by `Matrix.of fun _ j => x j`. -/
def singleRow (x : Fin h → ℝ) : Matrix (Fin 1) (Fin h) ℝ := Matrix.of fun _ j => x j

lemma singleRow_diagonal (x : Fin h → ℝ) (V : Matrix (Fin h) (Fin h) ℝ) :
    (singleRow x * V * (singleRow x)ᵀ) 0 0 = x ⬝ᵥ V *ᵥ x := by
  rw [Matrix.mul_assoc,Matrix.mul_apply]
  rfl

theorem Centered.positive (hj : Centered P Y G V) (hp : Law P) : V.PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · rw [Matrix.IsHermitian]
    ext i j
    simp only [conjTranspose_apply,star_trivial,← hj.covariance]
    exact Finset.sum_congr rfl fun _ _ => by ring
  intro x
  rw [star_trivial,← singleRow_diagonal,← (hj.transform (singleRow x)).risk]
  exact hp.risk_nonnegative _

theorem Centered.null_row (hj : Centered P Y G V) (hp : Law P) {i : Fin h}
    (hi : V i i = 0) (j : Fin p) : G i j = 0 := by
  let v : Fin p → ℝ := Pi.single j (1:ℝ)
  have hh := (hp.smooth v).calibration (hp.observed_total v) (Y i)
  rw [(hj.response i v).deriv,← risk_eq,hj.risk,hi,zero_mul,coordinate_apply,
    mulVec_single_one] at hh
  change (G i j) ^ 2 ≤ 0 at hh
  nlinarith only [hh]

theorem Centered.kernel (hj : Centered P Y G V) (hp : Law P)
    {x : Fin h → ℝ} (hx : V *ᵥ x = 0) : Gᵀ *ᵥ x = 0 := by
  have hz : (singleRow x * V * (singleRow x)ᵀ) 0 0 = 0 := by
    rw [singleRow_diagonal,hx,dotProduct_zero]
  ext j
  have hh := (hj.transform (singleRow x)).null_row hp hz j
  rw [Pi.zero_apply,← hh,Matrix.mul_apply]
  change ∑ i, G i j * x i = ∑ i, x i * G i j
  exact Finset.sum_congr rfl fun i _ => mul_comm (G i j) (x i)

end QuantumLearning.Reset.Precision

end

end Papers.quantum_learning_and_measurement
