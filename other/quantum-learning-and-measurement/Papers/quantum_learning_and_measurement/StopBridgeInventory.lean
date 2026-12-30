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

public import Papers.quantum_learning_and_measurement.StopBridgeDeck

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Finset Filter Topology
noncomputable section
namespace QuantumLearning.ResetInventory
open StopTail


/-- `Schedule.duration` is given by `s.grid.b (j + 1)`. -/
def Schedule.duration (s : Schedule) (j : Fin s.R) := s.grid.b (j + 1)

/-- `supply` is given by `reserve m s j`. -/
def supply (m : ℕ) (s : Schedule) (j : Fin s.R) := reserve m s j

/-- `inventory` is given by `(Deck.blocks (supply m s)).map s.duration ++ List.replicate (spare m
s) 1`. -/
def inventory (m : ℕ) (s : Schedule) :=
  (Deck.blocks (supply m s)).map s.duration ++ List.replicate (spare m s) 1

/-- `actual` is given by `(Deck.run (supply m s) (List.ofFn ω)).map s.duration ++ List.replicate
(spare m s) 1`. -/
def actual (m : ℕ) (s : Schedule) (ω : Word (attempts m) s.R) :=
  (Deck.run (supply m s) (List.ofFn ω)).map s.duration ++ List.replicate (spare m s) 1

/-- `played` is given by `Deck.used (supply m s) (List.ofFn ω)`. -/
def played (m : ℕ) (s : Schedule) (ω : Word (attempts m) s.R) :=
  Deck.used (supply m s) (List.ofFn ω)

/-- `squares` is given by `(l.map fun j : ℕ => j ^ 2).sum`. -/
def squares (l : List ℕ) := (l.map fun j : ℕ => j ^ 2).sum

variable {m : ℕ} {s : Schedule}

theorem inventory_sum (m : ℕ) (s : Schedule) :
    (inventory m s).sum = occupied m s + spare m s := by
  rw [inventory,List.sum_append,Deck.total,List.sum_replicate,occupied,sum_range]
  simp only [smul_eq_mul,mul_one]
  rfl

theorem inventory_squares (m : ℕ) (s : Schedule) : squares (inventory m s) = W m s := by
  rw [squares,inventory,List.map_append,List.map_map,List.sum_append,Deck.total,
    List.map_replicate,List.sum_replicate,W,sum_range]
  simp only [one_pow,smul_eq_mul,mul_one]
  rfl

theorem inventory_positive (m : ℕ) (s : Schedule) : ∀ j ∈ inventory m s, 0 < j := by
  intro j hj
  rcases List.mem_append.mp hj with hh | hh
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hh
    exact Nat.zero_lt_of_lt (s.grid.step _ i.isLt)
  · rw [(List.mem_replicate.mp hh).2]
    decide

theorem actual_perm (m : ℕ) (s : Schedule) (ω : Word (attempts m) s.R) :
    (actual m s ω).Perm (inventory m s) :=
  ((Deck.permutation _ _).map s.duration).append_right _

theorem actual_enough {ω : Word (attempts m) s.R} (h : ¬ Over m s ω) :
    played m s ω = attempts m ∧ (List.ofFn ω).map s.duration <+: actual m s ω := by
  have hh (i) : (List.ofFn ω).count i < supply m s i := by
    rw [List.count_ofFn]
    exact lt_of_not_ge fun hi => h ⟨i,hi⟩
  obtain ⟨hu,hp⟩ := Deck.enough _ _ hh
  refine ⟨hu.trans List.length_ofFn,?_⟩
  obtain ⟨l,hl⟩ := hp.map s.duration
  exact ⟨l ++ List.replicate (spare m s) 1,by rw [← List.append_assoc,hl]; rfl⟩

theorem Sequence.paths (S : Sequence) :
    ∀ᶠ m in atTop, ∀ l : List ℕ, l.Perm (inventory m (S.schedule m)) →
      l.sum = m ∧ (∀ j ∈ l, 0 < j) ∧ squares l = W m (S.schedule m) := by
  filter_upwards [S.filler] with m h
  intro l hl
  exact ⟨hl.sum_eq.trans ((inventory_sum _ _).trans h.1),
    fun j hj => inventory_positive _ _ j (hl.mem_iff.mp hj),
    (hl.map (fun j => j ^ 2)).sum_eq.trans (inventory_squares _ _)⟩

theorem Sequence.coupling (S : Sequence) :
    ∀ᶠ m in atTop, ∀ r : Fin (S.schedule m).R → ℝ,
      Mass r → Near m (S.schedule m) r →
      chance r (fun ω => played m (S.schedule m) ω < attempts m) ≤ tailBound m := by
  filter_upwards [S.quota] with m h
  intro r hr hn
  refine (hr.chance_mono ?_).trans (h r hr hn)
  intro ω hw
  by_contra hh
  exact hw.ne (actual_enough hh).1

end QuantumLearning.ResetInventory
end

end Papers.quantum_learning_and_measurement
