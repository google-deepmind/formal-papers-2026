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

public import Papers.quantum_learning_and_measurement.StopBridgeMinimax

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Radius
open Phase.UnitaryMemory Phase.Certification QuantumLearning.Block.Lower

variable {D A B R κ η ω ι : Type} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ι] [DecidableEq ι]
  {m n j : ℕ}

variable {δ : ℝ}

theorem state_radius (hm : 2 ≤ m) (hn : 0 < n) (hd : 0 ≤ δ) :
    stateScale m n δ / 38880 ≤ stateRisk m n δ ∧
      stateRisk m n δ ≤ 3/2 * stateScale m n δ := by
  unfold stateRisk
  apply minimax
  · intro e
    exact ⟨e.U,e.unitary,by simpa using hd⟩
  · intro e S V
    exact ⟨div_nonneg (norm_nonneg' _) (by norm_num),
      (installed_valid S m e.unitary V.property.1).bound
        (state_valid e.experiment V.property.1) n⟩
  · obtain ⟨K,_,hk,hh⟩ := common_lower hm
    let e : StateTask m :=
      { D := Qubit, B := Qubit, ι := Qubit, U := 1, unitary := by simp,
        K := channelSlice K plus, experiment := hk }
    refine ⟨e,fun S => ?_⟩
    obtain ⟨V,hv,hb⟩ := (hh n δ hn hd).1 S
    exact ⟨⟨V,hv⟩,hb⟩
  · intro e
    obtain ⟨S,_,h⟩ := state_upper (by omega : 0 < m) e.experiment e.unitary
    exact ⟨S,fun V => h n δ V.val V.property.1 V.property.2⟩

theorem channel_radius (hm : 2 ≤ m) (hn : 0 < n) (hd : 0 ≤ δ) :
    channelScale m n δ / 38880 ≤ channelRisk m n δ ∧
      channelRisk m n δ ≤ 3/2 * channelScale m n δ := by
  unfold channelRisk
  apply minimax
  · intro e
    exact ⟨e.U,e.unitary,by simpa using hd⟩
  · intro e S V
    exact ⟨distance_nonneg _ _,
      distance_many_le (S.install_valid m e.unitary V.property.1)
        (output_valid (by omega : 0 < m) e.experiment V.property.1) n⟩
  · obtain ⟨K,hk,_,hh⟩ := common_lower hm
    let e : ChannelTask m :=
      { D := Qubit, A := Qubit, B := Qubit, ι := Qubit, U := 1, unitary := by simp,
        K := K, experiment := hk }
    refine ⟨e,fun S => ?_⟩
    obtain ⟨V,hv,hb⟩ := (hh n δ hn hd).2 S
    exact ⟨⟨V,hv⟩,hb⟩
  · intro e
    obtain ⟨S,_,h⟩ := channel_upper (by omega : 0 < m) e.experiment e.unitary
    exact ⟨S,fun V => (h n δ V.val V.property.1 V.property.2).1⟩

theorem radius (hm : 2 ≤ m) (hn : 0 < n) (hd : 0 ≤ δ) :
    (min 1 (Real.sqrt n * (m*δ)^2) / 38880 ≤ stateRisk m n δ ∧
      stateRisk m n δ ≤ 3/2 * min 1 (Real.sqrt n * (m*δ)^2)) ∧
    (min 1 (n * (m*δ)^2) / 38880 ≤ channelRisk m n δ ∧
      channelRisk m n δ ≤ 3/2 * min 1 (n * (m*δ)^2)) :=
  ⟨state_radius hm hn hd,channel_radius hm hn hd⟩

end Phase.Radius
end

end Papers.quantum_learning_and_measurement
