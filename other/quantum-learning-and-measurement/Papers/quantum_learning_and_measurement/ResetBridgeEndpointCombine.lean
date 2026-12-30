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

public import Papers.quantum_learning_and_measurement.ResetBridgeTerminal

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Balanced measurements on successive endpoint laws

The same split at a boundary is used for every possible future word.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


open Finset ResetInventory StopTail
namespace Endpoint

variable {m : Menu} {s : Schedule} {γ : Angle}


namespace Slots

variable (e : Slots s m)


variable {Ω : Type} [Fintype Ω] {next : Fin m.L → Tree}
variable {w z : Fin s.R → Ω → ℝ}

lemma joint {p : m.Path} (h : Weak s γ)
    (hp : ∀ j, (p.stop (e.ix j)).a = s.q j ∧ (p.stop (e.ix j)).b = s.q j ∧
      (p.stop (e.ix j)).c ≤ s.q j * multiplier s γ j)
    (hw : ∀ j i, 0 ≤ w j i)
    (hy : ∀ j, (next (e.ix j)).Yields (w j) (z j))
    (G : Gram) (hr : G.c ^ 2 = G.a * G.b) :
    (∑ j : Fin s.R, ∑ i, s.q j * w j i * G.score (multiplier s γ j*z j i)) ≤
      Tree.after next false false G p := by
  unfold Tree.after
  rw [Gram.keep_rank_one _ hr]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (subset_univ (univ.image e.ix)) (fun i _ _ => (next i).nonnegative _ _ _))
  rw [sum_image e.strict.injective.injOn]
  refine sum_le_sum fun j _ => le_trans ?_ (hy j _)
  have hk : multiplier s γ j ∈ Set.Icc (0:ℝ) 1 := by
    unfold multiplier
    split
    · exact h.ending_range
    · exact ⟨zero_le_one,le_rfl⟩
  apply sum_le_sum
  intro i _
  rw [mul_comm (s.q j),mul_assoc]
  exact mul_le_mul_of_nonneg_left (G.product_score (s.mass.positive j) hk (hp j) _) (hw _ _)

theorem combine (hγ : ∀ i, m.γ i = γ) (h : Weak s γ)
    (hw : ∀ j i, 0 ≤ w j i)
    (hy : ∀ j, (next (e.ix j)).Yields (w j) (z j))
    (G : Gram) :
    (∑ j : Fin s.R, ∑ i, s.q j * w j i * G.score (multiplier s γ j*z j i)) ≤
      (Tree.node m next).value false false G := by
  obtain ⟨p,hp⟩ := e.terminal_pair hγ h
  obtain ⟨P,Q,hG,hP,hQ,_,hs⟩ := G.balanced
  have ha := e.joint h hp hw hy P hP
  have hb := e.joint h hp hw hy Q hQ
  have ht := Tree.finite_labels (next := next) (p := fun _ => p)
    (a := false) (d := false) hG.bool (fun _ hh => (Bool.false_ne_true hh).elim)
  simp only [Fintype.sum_bool,Bool.false_eq_true,↓reduceIte] at ht
  refine le_trans ?_ ((add_le_add ha hb).trans ((add_comm _ _).trans_le ht))
  simp only [← Finset.sum_add_distrib,← mul_add,hs]
  exact le_rfl

end Slots
end Endpoint
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
