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

public import Papers.quantum_learning_and_measurement.ResetBridgeStateSpan

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Product states determine an arbitrary joint linear functional
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open Phase Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset.Testing

universe u v
variable {n : Type u} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y F G Z J S T : Mat n} {M : ℕ}
variable {Ω : Type v} [Fintype Ω]
namespace State
open QuantumLearning.Block.Lower

variable {H K D : Mat (Fin M → n)}


theorem extend (h : ∀ Y : Fin M → Mat n, (∀ t, proc (space n) (Y t)) →
    (D * tensor Y).trace = 0) (s : Finset (Fin M))
    (Y : Fin M → Mat n) (hy : ∀ t ∉ s, proc (space n) (Y t)) :
    (D * tensor Y).trace = 0 := by
  induction s using Finset.induction_on generalizing Y with
  | empty => exact h _ fun t => hy t (by simp)
  | @insert t s _ ih =>
    have hz (X : Mat n) (hx : proc (space n) X) : insert D Y t X = 0 := by
      apply ih (Function.update Y t X)
      intro j hj
      by_cases he : j = t
      · subst j
        rwa [Function.update_self]
      · rw [Function.update_of_ne he]
        exact hy j (by simp [he,hj])
    have e := span_all _ hz (Y t)
    change (D * tensor (Function.update Y t (Y t))).trace = 0 at e
    rwa [Function.update_eq_self] at e

omit [Fintype n] [Nonempty n] in
theorem units (i j : Fin M → n) :
    tensor (fun t => Matrix.single (i t) (j t) (1 : ℂ)) = Matrix.single i j 1 := by
  ext k l
  rw [Matrix.single_apply]
  change ∏ t, Matrix.single (i t) (j t) (1 : ℂ) (k t) (l t) = _
  split_ifs with h
  · obtain ⟨rfl,rfl⟩ := h
    simp
  · obtain ⟨t,ht⟩ : ∃ t, ¬ (i t = k t ∧ j t = l t) := by
      by_contra! q
      exact h ⟨funext fun t => (q t).1,funext fun t => (q t).2⟩
    exact Finset.prod_eq_zero (Finset.mem_univ t) (by rw [Matrix.single_apply,ite_eq_right ht])

theorem tomography (h : ∀ Y : Fin M → Mat n, (∀ t, proc (space n) (Y t)) →
    (D * tensor Y).trace = 0) : D = 0 := by
  ext i j
  have he := extend h Finset.univ (fun t => Matrix.single (j t) (i t) 1)
    (by intro t ht; simp at ht)
  rw [units,trace_mul_comm,trace_single_mul,one_smul] at he
  exact he

omit [Nonempty n] in
theorem tensor_valid (Y : Fin M → Mat n) (hy : ∀ t, proc (space n) (Y t)) :
    proc (space (Fin M → n)) (tensor Y) := by
  rw [normalized]
  refine ⟨tensor_psd Y fun t => (hy t).1,?_⟩
  rw [trace_tensor]
  simp [fun t => (normalized.mp (hy t)).2]

theorem joint_flat : _root_.Papers.quantum_learning_and_measurement.Phase.normalized (space n) D ↔
    D = flat (Fin M → n) := by
  have hf : _root_.Papers.quantum_learning_and_measurement.Phase.normalized (space n) (flat (Fin M
      → n)) := by
    intro Y hy
    rw [trace_mul_comm]
    exact (flat_valid _).2 _ (tensor_valid Y hy)
  refine ⟨fun hd => sub_eq_zero.mp (tomography ?_),fun h => h.symm ▸ hf⟩
  intro Y hy
  rw [Matrix.sub_mul,trace_sub,hd Y hy,hf Y hy,sub_self]

theorem joint_iff : joint (space n) H K ↔
    H.PosSemidef ∧ K.PosSemidef ∧ tester (space (Fin M → n)) (H+K) := by
  rw [joint,joint_flat,tester_eq]

end State
end QuantumLearning.Reset.Testing

end

end Papers.quantum_learning_and_measurement
