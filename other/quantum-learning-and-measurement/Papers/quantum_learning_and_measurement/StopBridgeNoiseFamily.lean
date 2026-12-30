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

public import Papers.quantum_learning_and_measurement.StopBridgePathHorizon

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}

open Transcript
variable {F : Mat D → Y → ℂ} {T : Y → ℝ} {ε η p q : ℝ}

namespace Noise
variable {B : Bool → Mat (Slots n D)} {C : Mat (D × D)} {E : Mat D}

/-- `branch` is given by `(3:ℂ)⁻¹ • (z • (1:Mat D) + E)`. -/
def branch (E : Mat D) (z : ℂ) := (3:ℂ)⁻¹ • (z • (1:Mat D) + E)

/-- `reversed` is given by `(3:ℂ)⁻¹ • ((1:Mat D) + z • E)`. -/
def reversed (E : Mat D) (z : ℂ) := (3:ℂ)⁻¹ • ((1:Mat D) + z • E)

/-- `Witness` is given by `∀ z : ℂ, ‖z‖ = 1 → ∃ C : Mat (D × D), Channel C ∧ 1 ≤ echoHalfDiamond C
(choiOp 1) ∧ choiOp (branch E z) ≤ C`. -/
def Witness (E : Mat D) :=
  ∀ z : ℂ, ‖z‖ = 1 → ∃ C : Mat (D × D), Channel C ∧
    1 ≤ echoHalfDiamond C (choiOp 1) ∧ choiOp (branch E z) ≤ C

/-- `ChannelConfidence` is given by `∀ C, Channel C → ε ≤ echoHalfDiamond C (choiOp 1) → rp (B
true) (copies n C) ≤ η`. -/
def ChannelConfidence (B : Bool → Mat (Slots n D)) (ε η : ℝ) :=
  ∀ C, Channel C → ε ≤ echoHalfDiamond C (choiOp 1) → rp (B true) (copies n C) ≤ η

omit [Fintype D] in
theorem reversed_zero (E : Mat D) : reversed E 0 = (3:ℂ)⁻¹ • (1:Mat D) := by
  simp [reversed]

omit [Fintype D] in
theorem reversed_identity (E : Mat D) (hz : ‖z‖ = 1) :
    reversed E z = z • branch E (conj z) := by
  rw [branch,reversed,smul_comm z,smul_add z,smul_smul z,Complex.mul_conj',
    hz,Complex.ofReal_one,one_pow,one_smul]

omit [Fintype D] [DecidableEq D] in
theorem choi_phase (V : Mat D) (hz : ‖z‖ = 1) : choiOp (z • V) = choiOp V := by
  ext i j
  simp only [choiOp,choiKet,vecMulVec_apply,Pi.star_apply,Complex.star_def,
    Matrix.smul_apply,smul_eq_mul,map_mul]
  have he := Complex.mul_conj' z
  rw [hz,Complex.ofReal_one,one_pow] at he
  linear_combination (V i.1 i.2 * conj (V j.1 j.2)) * he

theorem Witness.minor (hw : Witness E) (hz : ‖z‖ = 1) :
    ∃ C : Mat (D × D), Channel C ∧ 1 ≤ echoHalfDiamond C (choiOp 1) ∧
      choiOp (reversed E z) ≤ C := by
  rw [reversed_identity E hz,choi_phase _ hz]
  exact hw _ (by rw [Complex.norm_conj,hz])

omit [DecidableEq D] [Fintype D] in
theorem copies_mono [Finite D] {V : Mat D} (h : choiOp V ≤ C) (n : ℕ) :
    copies n (choiOp V) ≤ copies n C := by
  classical
  let _ := Fintype.ofFinite D
  exact QuantumLearning.WordFamily.tensor_mono (n:=fun _ : Fin n => D × D)
    (X:=fun _ => choiOp V) (Y:=fun _ => C)
    (fun _ => posSemidef_vecMulVec_self_star _) (fun _ => h)

theorem ChannelConfidence.minor (hc : ChannelConfidence B ε η) (ht : JointTester B)
    (hw : Witness E) (he : ε ≤ 1) (hz : ‖z‖ = 1) : law B (reversed E z) true ≤ η := by
  obtain ⟨C,hC,hd,hm⟩ := hw.minor hz
  have hh := rp_nonneg (ht.positive true) (Matrix.le_iff.mp (copies_mono hm n))
  rw [rp,Matrix.mul_sub,trace_sub,Complex.sub_re] at hh
  exact (sub_nonneg.mp hh).trans (hc C hC (he.trans hd))

theorem ChannelConfidence.unitary (hc : ChannelConfidence B ε η) : confidence B ε η :=
  fun V hv => hc _ (unitary_channel V hv.1) hv.2

end Noise
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
