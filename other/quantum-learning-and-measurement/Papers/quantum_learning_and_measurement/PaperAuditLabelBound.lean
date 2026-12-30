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

public import Papers.quantum_learning_and_measurement.PaperAuditLabelSeparate

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The unrestricted bound from conditional label experiments
-/

noncomputable section
namespace QuantumLearning.PaperAudit.Independent

open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Stream
open _root_.Papers.quantum_learning_and_measurement.Phase.Metrology (effects_psd)
open QuantumLearning.Reset.Labels
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

variable {ι n Λ Ω : Type} [Fintype ι] [Fintype Λ] [DecidableEq n]
  {V : Submodule ℝ (Mat n)} (s : ι → Source Λ V)

variable [DecidableEq ι]

variable [Fintype n] [Fintype Ω] {H : Ω → Mat (ι → n)}

theorem information_from_labels (hh : ∀ y, (H y).PosSemidef)
    (ht : normalized (fun _ : ι => V) (∑ y, H y))
    {C d : ι → ℝ} (hC : ∀ i, 0 < C i) (hd : ∀ i, 0 ≤ d i)
    (hK : ∀ i, (s i).K = 1 / C i)
    (hJ : ∀ i, (s i).J = 1 / (1 + C i)) :
    fisher H (basePoint s) (fun i => d i • (s i).D) ≤ GuardedPhase.relaxedValue d C := by
  let X := tensor (basePoint s)
  let D := tangent (basePoint s) (fun i => d i • (s i).D)
  obtain ⟨h,hd₁,hd₂⟩ := information_report (A:=H) X D
  refine GuardedPhase.residual_bound (r := response s (report H h)) hd hC ?_ ?_
  · have he : report H h D = GuardedPhase.signal d (response s (report H h)) := by
      simp only [D,tangent,slot_smul_real,map_sum,map_smul,smul_eq_mul,GuardedPhase.signal,response]
    exact he.symm.trans hd₁
  · intro i
    exact (residual s hh ht hC hK hJ i h).trans_eq hd₂

open QuantumLearning.GuardedPhase (Valid channelSpace channel_traceless noise noise_pos
  noise_identity phaseSpaces nominal phaseDerivative lossRatios velocities unrestricted
      relaxedValue)
open QuantumLearning.GuardedPhase.Visibility (hidden hidden_information hidden_nominal
  hidden_derivative visible)

theorem by_conditioning {v d : ι → ℝ} (hv : ∀ i, Valid (v i)) (hd : ∀ i, 0 ≤ d i) :
    unrestricted v d ≤ relaxedValue d (lossRatios v) := by
  refine Stream.jAll_le (V:=phaseSpaces ι) (fun _ => channel_traceless) ?_
  intro m E hh ht
  have hk (i : ι) : (hidden (hv i)).K = 1 / lossRatios v i := by
    rw [hidden_information,lossRatios,noise,one_div,inv_div]
  have hj (i : ι) : (hidden (hv i)).J = 1 / (1+lossRatios v i) := by
    rw [Source.J,hidden_nominal,hidden_derivative,(visible (hv i)).single,
      lossRatios,one_div,add_comm,noise_identity (hv i)]
  have he := information_from_labels (fun i => hidden (hv i)) hh ht
    (C:=lossRatios v) (fun i => noise_pos (hv i)) hd hk hj
  have hn : basePoint (fun i => hidden (hv i)) = nominal v := by
    funext i
    exact hidden_nominal (hv i)
  simp only [hn,hidden_derivative] at he
  exact he

end QuantumLearning.PaperAudit.Independent

end

end Papers.quantum_learning_and_measurement
