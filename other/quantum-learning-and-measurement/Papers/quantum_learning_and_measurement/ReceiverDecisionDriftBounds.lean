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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionDriftSum

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A fitted upper bound and a simultaneous lower bound on every fit
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Drift

open Set Filter Topology
open scoped RealInnerProductSpace Real


/-- Fields of `Guarantee` for A fitted upper bound and a simultaneous lower bound on every fit:
`lower`, `upper`, `baseLo`, `baseHi`. -/
structure Guarantee (p : FitData) (xs : List Sample) (s : Stats) : Prop where
  /-- `Guarantee.lower` has type `∀ z, (s.lo:ℝ) - (eval s.moments z).re ≤ (p.u:ℝ) * cost p.m xs
  z`. -/
  lower : ∀ z, (s.lo:ℝ) - (eval s.moments z).re ≤ (p.u:ℝ) * cost p.m xs z
  /-- `Guarantee.upper` has type `(p.d:ℝ) * cost p.m xs (trial p.b p.d) ≤ (s.hi:ℝ)`. -/
  upper : (p.d:ℝ) * cost p.m xs (trial p.b p.d) ≤ (s.hi:ℝ)
  /-- `Guarantee.baseLo` has type `(s.baseLo:ℝ) ≤ base xs`. -/
  baseLo : (s.baseLo:ℝ) ≤ base xs
  /-- `Guarantee.baseHi` has type `base xs ≤ (s.baseHi:ℝ)`. -/
  baseHi : base xs ≤ (s.baseHi:ℝ)

theorem extend {p : FitData} {a : Sample} {g : Test} {xs : List Sample} {s : Stats}
    (hd : 0 < p.d) (h : passes p a g = true) (hs : Guarantee p xs s) :
    Guarantee p (a::xs) (tally p a g s) := by
  have hw : (0:ℝ) ≤ a.w := Nat.cast_nonneg _
  constructor
  · intro z
    rw [step,cost,List.map_cons,List.sum_cons,mul_add,mul_left_comm]
    exact add_le_add (mul_le_mul_of_nonneg_left (support_bound h _) hw) (hs.lower z)
  · simp only [cost,List.map_cons,List.sum_cons,tally,Nat.cast_add,Nat.cast_mul]
    rw [mul_add,mul_left_comm]
    exact add_le_add (mul_le_mul_of_nonneg_left (fit_bound hd h) hw) hs.upper
  · simp only [base,List.map_cons,List.sum_cons,tally,Nat.cast_add,Nat.cast_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (base_bound h).1 hw) hs.baseLo
  · simp only [base,List.map_cons,List.sum_cons,tally,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    exact add_le_add (mul_le_mul_of_nonneg_left (base_bound h).2 hw) hs.baseHi

theorem run_valid {p : FitData} (hd : 0 < p.d)
    {xs : List Sample} {gs : List Test} (h : (run p xs gs).ok = true) :
    Guarantee p xs (run p xs gs) := by
  induction xs generalizing gs with
  | nil =>
    cases gs with
    | nil => constructor <;> simp [cost,base,run,empty,eval_zero]
    | cons => simp [run,empty] at h
  | cons a xs ih =>
    cases gs with
    | nil => simp [run,empty] at h
    | cons g gs =>
      rw [run] at h ⊢
      obtain ⟨ha,hs⟩ := Bool.and_eq_true _ _ |>.mp h
      exact extend hd ha (ih hs)

end QuantumLearning.Receiver.Decision.Drift


end

end Papers.quantum_learning_and_measurement
