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

public import Papers.quantum_learning_and_measurement.StopBridgeCapacityEmulator

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open QuantumLearning.StopBridge
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.MemorySchedule.Capacity
open Phase.VectorMemory Phase.UnitaryMemory
open Phase.Radius

variable {A B D R ι Ω Θ : Type} [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
  [Fintype ι] [Fintype Ω] {p k : ℕ} {ks : List ℕ}
variable {H : Type} [Fintype H] {f : Θ → Mat D} {Z : H → Θ → Mat A}
theorem History.total [hnΘ : Nonempty Θ] (h : History f (ks ++ [k]) Z)
    (hu : ∀ θ, (f θ)ᴴ * f θ = 1)
    (hmass : ∀ θ, ∑ i, (Z i θ).trace.re = 1) :
    Physical f ks (fun i θ => (Z i θ).trace.re) := by
  classical
  have hn : Nonempty H := by
    by_contra he
    let _ := not_nonempty_iff.mp he
    have ht := hmass (Classical.choice hnΘ)
    simp at ht
  let a : H := Classical.choice hn
  let M (i : H) (y : H) : Mat A := if y = i then 1 else 0
  have hm (i : H) : POVM (M i) := by
    refine ⟨fun _ => ?_,by simp [M]⟩
    unfold M
    split
    · exact .one
    exact .zero
  let Q (i : H) (y : H) (θ : Θ) := rp (M i y) (Z i θ)
  have hq (i : H) : Suffix f H [] (Z i) (Q i) := by
    rw [Suffix,ite_eq_left rfl]
    exact ⟨M i,hm i,rfl⟩
  obtain ⟨P,hp,he⟩ := h a [] Q hq
  rw [List.append_nil] at hp
  have hl := hp.plan (by simp)
  rw [List.dropLast_concat] at hl
  have hs (i : H) (hi : i ≠ a) (θ : Θ) : P i θ = (Z i θ).trace.re := by
    rw [he _ hi]
    rw [marginal,sum_eq_single i]
    · simp [Q,rp,M]
    · exact fun j _ hj => by simp [Q,rp,M,Ne.symm hj]
    exact fun hni => False.elim (hni (mem_univ _))
  have hr : P = (fun i θ => (Z i θ).trace.re) := by
    funext i θ
    by_cases hi : i = a
    · subst i
      have ht := (hl.distribution hu (fun _ => Matrix.PosSemidef.one)).total θ
      simp only [trace_one,Fintype.card_unit,Nat.cast_one,Complex.one_re] at ht
      have ht' := ht.trans (hmass θ).symm
      rw [← add_sum_erase univ _ (mem_univ a),← add_sum_erase univ
        (fun j => (Z j θ).trace.re) (mem_univ a)] at ht'
      have he' : ∑ j ∈ univ.erase a, P j θ =
          ∑ j ∈ univ.erase a, (Z j θ).trace.re :=
        sum_congr rfl fun j hj => hs j (ne_of_mem_erase hj) θ
      rw [he'] at ht'
      exact add_right_cancel ht'
    exact hs i hi θ
  rw [← hr]
  exact ⟨Unit,inferInstance,inferInstance,1,.one,by simp,hl.program⟩

end Phase.MemorySchedule.Capacity
end

end Papers.quantum_learning_and_measurement
