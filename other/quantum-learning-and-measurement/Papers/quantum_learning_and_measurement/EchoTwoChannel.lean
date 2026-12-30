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

public import Papers.quantum_learning_and_measurement.EchoTwoPlus

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Single-use channel witness for the two-group experiment
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.UnitaryMemory
open QuantumLearning.Block.Lower

theorem echoTwoChannel_witness {m : ℕ} (hm : 2 ≤ m) {δ : ℝ} (hd : 0 ≤ δ)
    (F : Mat (Fin 2 × Fin 2) →ₗ[ℂ] Mat (Fin 2 × Fin 2))
    (hf : ∀ C, Channel C → Channel (F C)) :
    ∃ V : Mat (Fin 2), Vᴴ * V = 1 ∧ ‖V - 1‖ ≤ δ ∧
      min 1 (((m : ℝ)*δ)^2) / 972 ≤
        ‖2 * echoTwoPlus (F (echoChoi (pureGate m 1 V))) 0 1 -
          2 * echoTwoPlus (echoChoi (echoTwo m V)) 0 1‖ := by
  have hp (W : Mat (Fin 2)) (hw : Wᴴ * W = 1) :=
    hf _ (unitary_channel _ hw)
  obtain ⟨V,hv,hball,he⟩ := echoTwoState_witness hm hd (echoTwoPlus.comp F)
    (fun W hw => ⟨echoTwoPlus_psd (hp W hw).1,echoTwoPlus_trace (hp W hw)⟩)
  refine ⟨V,hv,hball,?_⟩
  rw [echoTwoPlus_choi]
  exact le_trans (by linarith only [(echoTwo_cutoff hm hd).2.2.2]) he

theorem echoTwoChannel_trace {m : ℕ} (hm : 2 ≤ m) {δ : ℝ} (hd : 0 ≤ δ)
    (F : Mat (Fin 2 × Fin 2) →ₗ[ℂ] Mat (Fin 2 × Fin 2))
    (hf : ∀ C, Channel C → Channel (F C)) :
    ∃ V : Mat (Fin 2), Vᴴ * V = 1 ∧ ‖V - 1‖ ≤ δ ∧
      min 1 (((m : ℝ)*δ)^2) / 3888 ≤
        traceNorm (echoTwoPlus (F (echoChoi (pureGate m 1 V))) - echoPlusOut (echoTwo m V))/2 := by
  obtain ⟨V,hv,hball,he⟩ := echoTwoChannel_witness hm hd F hf
  rw [echoTwoPlus_choi, ← _root_.mul_sub, norm_mul, Complex.norm_ofNat] at he
  refine ⟨V,hv,hball,?_⟩
  have hh := bound_entry
    (echoTwoPlus (F (echoChoi (pureGate m 1 V))) - echoPlusOut (echoTwo m V)) 0 1
  rw [Matrix.sub_apply] at hh
  linarith only [hh,he]

theorem echoTwoChannelLower {m : ℕ} (hm : 2 ≤ m) {δ : ℝ} (hd : 0 ≤ δ)
    (F : Mat (Fin 2 × Fin 2) →ₗ[ℂ] Mat (Fin 2 × Fin 2))
    (hf : ∀ C, Channel C → Channel (F C)) :
    ∃ V : Mat (Fin 2), Vᴴ * V = 1 ∧ ‖V - 1‖ ≤ δ ∧
      min 1 (((m : ℝ)*δ)^2) / 3888 ≤
        echoHalfDiamond (F (echoChoi (pureGate m 1 V))) (echoChoi (echoTwo m V)) := by
  obtain ⟨V,hv,hball,he⟩ := echoTwoChannel_witness hm hd F hf
  exact ⟨V,hv,hball,le_trans (by linarith only [he]) (echoTwoPlus_diamond _ _)⟩


end Phase.UnitaryMemory
end

end Papers.quantum_learning_and_measurement
