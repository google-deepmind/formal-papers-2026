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

public import Papers.quantum_learning_and_measurement.ResetBridgeWords

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The word bound inside the actual permutation tree

When a reserve runs out the remaining calls may be used in any legal
order and their outputs ignored. The lower bound drops those records.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


open Finset ResetInventory StopTail
namespace Endpoint

variable {m : Menu} {s : Schedule} {γ : Angle}


variable {l : List ℕ} {n : ℕ}


variable {t : Tree}

lemma slots_exist
    (ha : ∀ i, m.allowed i ↔ i.val + 1 ∈ l)
    (hs : ∀ j ∈ l, 0 < j ∧ j ≤ m.L)
    (hh : ∀ j, s.duration j ∈ l) : Nonempty (Slots s m) := by
  have he (j : Fin s.R) : ∃ i : Fin m.L, i.val + 1 = s.duration j := by
    obtain ⟨hp,hb⟩ := hs _ (hh j)
    exact ⟨⟨s.duration j-1,by omega⟩,Nat.sub_add_cancel hp⟩
  choose ix hx using he
  exact ⟨⟨ix,hx,fun j => (ha _).mpr (by rw [hx]; exact hh j)⟩⟩

lemma failed {G : Gram} (h : ¬ ∀ j, s.duration j ∈ l) (ω : Word n s.R) :
    payoffMass s l ω * G.score (traceFactor s γ ω) = 0 := by
  have hh : ¬ supplied s l ω :=
    fun hu => h fun j => List.count_pos_iff.mp (Nat.zero_lt_of_lt (hu j))
  rw [payoffMass,ite_eq_right hh,zero_mul]

theorem attempts_bound (hs : Tree.Stack γ t l) (h : Weak s γ) (n : ℕ) :
    t.Yields (payoffMass (n := n) s l) (traceFactor s γ) := by
  classical
  induction n generalizing t l with
  | zero =>
    intro G
    refine le_trans ?_ (t.ignore_calls _ _ G)
    calc
      _ ≤ ∑ ω : Word 0 s.R, ResetInventory.weight (fun j => s.q j) ω * G.score 1 := by
        apply sum_le_sum
        intro ω _
        have he : traceFactor s γ ω = 1 := by simp [traceFactor,ResetInventory.count]
        rw [he,payoffMass]
        split
        · exact le_rfl
        · exact mul_le_mul_of_nonneg_right (s.mass.weight_nonnegative _) (G.score_nonneg _)
      _ = _ := by rw [← sum_mul,s.mass.normalized,one_mul]
  | succ n ih =>
    intro G
    by_cases hh : ∀ j, s.duration j ∈ l
    · cases hs with
      | done => exact False.elim ((List.not_mem_nil (a := _)) (hh s.terminal))
      | @node m next l hg ha hl hc _ =>
        obtain ⟨e⟩ := slots_exist ha hl hh
        have hh' (j) : (next (e.ix j)).Yields
            (payoffMass (n := n) s (l.erase (s.duration j))) (traceFactor s γ) := by
          rw [← e.duration]
          exact ih (hc _ (e.allowed j))
        rw [front_sum s]
        simp only [front_mass,front_factor]
        exact e.combine hg h (fun _ => payoff_nonneg _ _) hh' G
    · rw [sum_eq_zero (fun ω _ => failed hh ω)]
      exact t.nonnegative _ _ _

end Endpoint
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
