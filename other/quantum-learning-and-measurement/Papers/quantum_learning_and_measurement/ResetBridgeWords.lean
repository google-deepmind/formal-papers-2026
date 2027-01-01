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

public import Papers.quantum_learning_and_measurement.ResetBridgeEndpointCombine

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Finite sums over successful duration words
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


/-- `supplied` is given by `∀ j, ResetInventory.count ω j < l.count (s.duration j)`. -/
def supplied (s : Schedule) (l : List ℕ) (ω : Word n s.R) : Prop :=
  ∀ j, ResetInventory.count ω j < l.count (s.duration j)

open Classical in
/-- `payoffMass` is given by `if supplied s l ω then ResetInventory.weight (fun j => s.q j) ω else
0`. -/
def payoffMass (s : Schedule) (l : List ℕ) (ω : Word n s.R) :=
  if supplied s l ω then ResetInventory.weight (fun j => s.q j) ω else 0

/-- `traceFactor` is given by `ending s γ ^ ResetInventory.count ω s.terminal`. -/
def traceFactor (s : Schedule) (γ : Angle) (ω : Word n s.R) :=
  ending s γ ^ ResetInventory.count ω s.terminal

open Classical in
lemma payoff_nonneg (s : Schedule) (l : List ℕ) (ω : Word n s.R) :
    0 ≤ payoffMass s l ω :=
  ite_nonneg (s.mass.weight_nonnegative _) le_rfl

/-- `front` is given by `Fin.cons j ω`. -/
def front (s : Schedule) (j : Fin s.R) (ω : Word n s.R) : Word (n+1) s.R :=
  Fin.cons j ω

lemma front_sum (s : Schedule) (f : Word (n + 1) s.R → ℝ) :
    (∑ ω, f ω) = ∑ j : Fin s.R, ∑ ω : Word n s.R, f (front s j ω) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Fin s.R)).sum_comp f,Fintype.sum_prod_type]
  rfl

lemma front_count (s : Schedule) (j i : Fin s.R) (ω : Word n s.R) :
    ResetInventory.count (front s j ω) i =
      ResetInventory.count ω i + if j = i then 1 else 0 := by
  unfold ResetInventory.count
  rw [← List.count_ofFn,← List.count_ofFn,List.ofFn_succ,List.count_cons]
  simp [front,add_comm]

lemma front_supply (s : Schedule) (j : Fin s.R) (ω : Word n s.R) (l : List ℕ) :
    supplied s l (front s j ω) ↔ supplied s (l.erase (s.duration j)) ω := by
  unfold supplied
  apply forall_congr'
  intro i
  simp only [front_count,List.count_erase,beq_iff_eq,(strict s).injective.eq_iff]
  split <;> omega

lemma front_mass (s : Schedule) (j : Fin s.R) (ω : Word n s.R) (l : List ℕ) :
    payoffMass s l (front s j ω) = s.q j*payoffMass s (l.erase (s.duration j)) ω := by
  unfold payoffMass
  by_cases h : supplied s l (front s j ω)
  · rw [ite_eq_left h,ite_eq_left ((front_supply _ _ _ _).mp h)]
    rw [ResetInventory.weight,Fin.prod_univ_succ]
    simp [front,ResetInventory.weight]
  · rw [ite_eq_right h,ite_eq_right (mt (front_supply _ _ _ _).mpr h),mul_zero]

lemma front_factor (s : Schedule) (γ : Angle) (j : Fin s.R) (ω : Word n s.R) :
    traceFactor s γ (front s j ω) = multiplier s γ j * traceFactor s γ ω := by
  rw [traceFactor,front_count,pow_add,traceFactor,multiplier]
  split <;> simp [mul_comm]

lemma enough {m : ℕ} {ω : Word (attempts m) s.R} (h : ¬ Over m s ω) :
    supplied s (inventory m s) ω := by
  intro j
  have hl : ResetInventory.count ω j < supply m s j :=
    lt_of_not_ge fun hj => h ⟨j,hj⟩
  rw [inventory,List.count_append,List.count_map_of_injective _ _ (strict s).injective,
    Deck.counts]
  exact hl.trans_le (Nat.le_add_right _ _)

end Endpoint
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
