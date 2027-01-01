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

public import Papers.quantum_learning_and_measurement.PaperWitnessSlotsTest
public import Papers.quantum_learning_and_measurement.ResetBridgeOutputTripleMany

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! Two repeated calls at a positive radius. The state simulator uses the
normalized qubit (3/5,4/5). The channel simulator keeps the input open. -/

open Matrix Phase Phase.UnitaryMemory Phase.VectorMemory Phase.MemorySchedule
open Phase.Radius Phase.Radius.Slot Phase.EchoMemory Phase.Certification
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.PaperWitness.RadiusTest

open CombFactor hiding traceNorm
open StopBridge Register SlotsTest Block.Lower Reset.Output


/-- Abbreviation for `Fin 2`. -/
abbrev Bit := Fin 2
/-- `prep` is given by `Matrix.of fun i j => if i.1 = j then 1 else 0`. -/
def prep : Matrix (Bit × Unit) Bit ℂ := Matrix.of fun i j => if i.1 = j then 1 else 0
/-- `post` is given by `prepᴴ`. -/
def post (_ : Unit) := prepᴴ
/-- `spin` is given by `Matrix.of fun i _ => if i.1 = 0 then 3/5 else 4/5`. -/
def spin : Matrix (Bit × Unit) Unit ℂ := Matrix.of fun i _ => if i.1 = 0 then 3/5 else 4/5

theorem normalized_prep : prepᴴ * prep = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [prep,Bit,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two]

theorem normalized_spin : spinᴴ * spin = 1 := by
  ext i j
  cases i
  cases j
  norm_num [spin,Bit,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two]

theorem normalized_post : ∑ i, (post i)ᴴ * post i = 1 := by
  ext ⟨i,u⟩ ⟨j,v⟩
  cases u
  cases v
  fin_cases i <;> fin_cases j <;>
    norm_num [post,prep,Bit,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]

/-- `state` in the companion construction. -/
def state : Simulator Bit Unit Bit where
  R := Unit
  κ := Unit
  prep := spin
  post := post
  isometry := normalized_spin
  complete := normalized_post

/-- `channel` in the companion construction. -/
def channel : Simulator Bit Bit Bit where
  R := Unit
  κ := Unit
  prep := prep
  post := post
  isometry := normalized_prep
  complete := normalized_post

theorem state_gap :
    ∃ V, Around 1 (1/10) V ∧ 0 < traceNorm
      (copies 4 (source (state.install 2 1 V)) - copies 4 (echoPlusOut (echoTwo 2 V))) / 2 := by
  obtain ⟨t,_,hc,h⟩ := triple_state_many (show 2 ≤ (2:ℕ) by decide)
    (show 0 ≤ (1/10:ℝ) by norm_num) state
  refine ⟨_,hc,lt_of_lt_of_le ?_ (h 4 (by decide))⟩
  unfold stateScale
  positivity

theorem channel_gap :
    ∃ V, Around 1 (1/10) V ∧ 0 < distance
      (many 4 (channel.install 2 1 V)) (many 4 (choiOp (echoTwo 2 V))) := by
  obtain ⟨t,_,hc,h⟩ := triple_channel_many (show 2 ≤ (2:ℕ) by decide)
    (show 0 ≤ (1/10:ℝ) by norm_num) channel
  refine ⟨_,hc,lt_of_lt_of_le ?_ (h 4 (by decide))⟩
  unfold channelScale
  positivity

theorem upper :
    ∃ (H : Type) (_ : Fintype H) (_ : DecidableEq H) (J : Register.Experiment H),
      JointTester J ∧ (infoMatrix (outputs J)).rank = 2 ∧
      ∃ S T : Simulator Model Unit H,
        Radius.Matches U (source ∘ S.install 2 U) (original (Slot.record J)) ∧
        Radius.Matches U (T.install 2 U) (original (experiment J)) ∧
        ∀ (n : ℕ) (δ : ℝ) (V : Mat Model), Vᴴ * V = 1 → ‖V - U‖ ≤ δ →
          traceNorm (copies n (source (S.install 2 U V)) -
            copies n (original (Slot.record J) V)) / 2 ≤ 3/2 * stateScale 2 n δ ∧
          distance (many n (T.install 2 U V)) (many n (original (experiment J) V)) ≤
            3/2 * channelScale 2 n δ := by
  classical
  obtain ⟨H,_,J,hj,hi⟩ := active
  have hn : Nonempty H := by
    by_contra he
    have : IsEmpty H := not_nonempty_iff.mp he
    have hh := hj.normalized (fun _ => choiOp U) (fun _ => unitary_channel U unitary)
    simp at hh
  have hf := tester_experiment hj
  obtain ⟨S,hs,hs'⟩ := hf.radius (by decide) unitary
  obtain ⟨T,ht,ht'⟩ := hf.experiment.radius (by decide) unitary
  exact ⟨H,_,_,J,hj,hi,S,T,hs,ht,fun n δ V hv hd =>
    ⟨hs' n δ V hv hd,(ht' n δ V hv hd).1⟩⟩


end QuantumLearning.PaperWitness.RadiusTest
end

end Papers.quantum_learning_and_measurement
