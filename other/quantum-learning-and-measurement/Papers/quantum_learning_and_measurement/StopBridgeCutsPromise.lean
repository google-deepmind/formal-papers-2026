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

public import Papers.quantum_learning_and_measurement.StopBridgeCutsMix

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


namespace Cuts

variable {B C E : Type} [Fintype B] [Fintype C] [Fintype E]
  [DecidableEq B] [DecidableEq C] [DecidableEq E]
  {q : X → ℝ} {v : X → Col D} {u : Col D} {W : Matrix (D × E) B ℂ}
  {c S R k ε η : ℝ}

/-- `attach` is given by `if j.2 = i then a j.1 () else 0`. -/
def attach (i : D) (a : Col D) (j : D × D) := if j.2 = i then a j.1 () else 0

theorem attach_pair (i : D) (a b : Col D) :
    star (attach i a) ⬝ᵥ attach i b = pair a b := by
  simp only [dotProduct,attach,Fintype.sum_prod_type,Pi.star_apply,Complex.star_def,
    mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true,pair_sum]

theorem attach_unit (i : D) {a : Col D} (ha : weight a = 1) : Probe.unit (attach i a) := by
  rw [Probe.unit,attach_pair,pair_self,ha,Complex.ofReal_one]

theorem attach_matrix (i : D) (a : Col D) (A : Mat D) :
    channelTail A *ᵥ attach i a = attach i (A*a) := by
  ext ⟨j,k⟩ : 1
  simp [channelTail,attach,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
    Matrix.mul_apply,Matrix.one_apply,mul_ite,ite_mul]

theorem attach_channel (i : D) (a : Col D) (A : Mat D) :
    echoAmplified (choiOp A) (Probe.ket (attach i a)) = Probe.ket (attach i (A*a)) := by
  rw [cert_choi_apply,channelTarget,Probe.ket,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,
    ← Matrix.star_mulVec,attach_matrix]
  rfl

theorem pure_lower {A : Mat D} {a : Col D} (i : D) (hA : Aᴴ * A = 1)
    (ha : weight a = 1) (hh : 1 - ‖pair a (A * a)‖ ^ 2 = ε ^ 2) :
    ε ≤ echoHalfDiamond (choiOp A) (choiOp 1) := by
  have ht := QuantumLearning.Reset.Testing.Diamond.pure_norm _ (attach_unit i ha).trace
  have hi := echoHalfDiamond_bound (X:=Probe.ket (attach i a)) (choiOp A) (choiOp 1) ht.le
  rw [attach_channel,attach_channel,Matrix.one_mul] at hi
  refine (Probe.distance_lower (attach_unit i (by rw [weight_isometry hA,ha] : weight (A*a) = 1))
    (attach_unit i ha) ?_).trans hi
  rw [attach_pair,← pair_adj,Complex.norm_conj,hh]

theorem turn_diamond (hd : 2 ≤ Fintype.card D) (hu : weight u = 1) (hz : ‖z‖ = 1) :
    ‖z-1‖/2 ≤ echoHalfDiamond (choiOp (turn u z)) (choiOp 1) := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card D by omega)
  obtain ⟨y,hy,ho⟩ := orthogonal hd hu
  apply pure_lower i (unitary hu hz) (mix_unit hu hy ho)
  rw [mix_overlap hu hy ho,Probe.separation hz]

theorem turn_qualifies (hd : 2 ≤ Fintype.card D) (hu : weight u = 1) (hz : ‖z‖ = 1)
    (hs : 2 * ε ≤ ‖z - 1‖) : qualifies ε (turn u z) :=
  ⟨unitary hu hz,(by linarith : ε ≤ ‖z-1‖/2).trans (turn_diamond hd hu hz)⟩

end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
