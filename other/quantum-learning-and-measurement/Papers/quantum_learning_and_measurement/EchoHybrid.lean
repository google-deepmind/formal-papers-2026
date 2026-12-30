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

public import Papers.quantum_learning_and_measurement.EchoCore
public import Papers.quantum_learning_and_measurement.EchoPower
public import Papers.quantum_learning_and_measurement.EchoProduct

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Switching sensor slots one at a time

The profile indexed by a finite set uses V on that set and U elsewhere.
A difference of profiles differing at one slot gives an exact insertion
of V - U. With a second marked slot this yields a norm bound quadratic
in the operator distance.
-/

open Matrix QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.UnitaryMemory

variable {n h : Type} {m : ℕ}

/-- `echoProfile` is given by `if j ∈ s then V else U`. -/
def echoProfile (U V : Mat n) (s : Finset (Fin m)) (j : Fin m) :=
  if j ∈ s then V else U

lemma echoProfile_update (U V : Mat n) (s : Finset (Fin m)) (a : Fin m) :
    echoProfile U V (insert a s) = Function.update (echoProfile U V s) a V := by
  funext j
  by_cases ha : j = a
  · simp [ha, echoProfile]
  · simp [echoProfile, ha]

lemma echoProfile_same (U V : Mat n) {s : Finset (Fin m)} {a : Fin m} (ha : a ∉ s) :
    Function.update (echoProfile U V s) a U = echoProfile U V s := by
  have he : echoProfile U V s a = U := by simp [echoProfile, ha]
  exact (congrArg (Function.update (echoProfile U V s) a) he.symm).trans
    (Function.update_eq_self _ _)

lemma echo_update_product (X : Fin m → Mat n) (a : Fin m) (T : Mat n) (s : Slots m n) :
    (∏ j, choiKet (Function.update X a T j) (s j)) =
      choiKet T (s a) * ∏ j ∈ Finset.univ.erase a, choiKet (X j) (s j) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

variable [Fintype n] {K : Matrix h (Slots m n) ℂ}

lemma echo_update_sub (K : Matrix h (Slots m n) ℂ) (X : Fin m → Mat n)
    (a : Fin m) (S T : Mat n) :
    echoProduct K (Function.update X a S) - echoProduct K (Function.update X a T) =
      echoProduct K (Function.update X a (S - T)) := by
  unfold echoProduct
  rw [← WithLp.toLp_sub, ← Matrix.mulVec_sub]
  congr 2
  funext s
  rw [Pi.sub_apply, echo_update_product, echo_update_product, echo_update_product, ← sub_mul]
  rfl

/-- `echoMarked` is given by `echoProduct K (Function.update (echoProfile U V s) i (V - U))`. -/
def echoMarked (K : Matrix h (Slots m n) ℂ) (U V : Mat n)
    (s : Finset (Fin m)) (i : Fin m) :=
  echoProduct K (Function.update (echoProfile U V s) i (V - U))

lemma echo_step (K : Matrix h (Slots m n) ℂ) (U V : Mat n)
    {s : Finset (Fin m)} {a : Fin m} (ha : a ∉ s) :
    echoProduct K (echoProfile U V (insert a s)) - echoProduct K (echoProfile U V s) =
      echoMarked K U V s a := by
  rw [echoProfile_update, echoMarked, ← echo_update_sub, echoProfile_same U V ha]

lemma echo_mark_step (K : Matrix h (Slots m n) ℂ) (U V : Mat n)
    {s : Finset (Fin m)} {a i : Fin m} (ha : a ∉ s) (hai : a ≠ i) :
    echoMarked K U V (insert a s) i - echoMarked K U V s i =
      echoProduct K (Function.update
        (Function.update (echoProfile U V s) i (V - U)) a (V - U)) := by
  unfold echoMarked
  rw [echoProfile_update, Function.update_comm hai, ← echo_update_sub K _ a,
    Function.update_comm hai.symm (V - U) U (echoProfile U V s), echoProfile_same U V ha]

variable [DecidableEq n]

lemma echo_update_weight {α : Type} [Norm α] {s : Finset (Fin m)} {a : Fin m} (ha : a ∈ s)
    (X : Fin m → α) (T : α) :
    ∏ j ∈ s, ‖Function.update X a T j‖ =
      ‖T‖ * ∏ j ∈ s.erase a, ‖X j‖ := by
  rw [← Finset.mul_prod_erase _ _ ha, Function.update_self]
  refine congrArg (‖T‖ * ·) ?_
  exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

variable [Fintype h] {U V : Mat n}

theorem echo_mark_step_bound (ht : JointTester (fun _ : Unit => Kᴴ * K))
    (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1)
    {s : Finset (Fin m)} {a i : Fin m} (ha : a ∉ s) (hai : a ≠ i) :
    ‖echoMarked K U V (insert a s) i - echoMarked K U V s i‖ ≤ ‖V - U‖ ^ 2 := by
  rw [echo_mark_step K U V ha hai]
  refine (echoProduct_bound ht _).trans ?_
  rw [echo_update_weight (Finset.mem_univ a),
    echo_update_weight (Finset.mem_erase.mpr ⟨hai.symm, Finset.mem_univ _⟩), sq]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply mul_le_of_le_one_right (norm_nonneg _)
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => ?_)
  rw [echoProfile]
  split
  · exact echo_op_unitary hv
  · exact echo_op_unitary hu

theorem echo_mark_bound (ht : JointTester (fun _ : Unit => Kᴴ * K))
    (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1)
    {s : Finset (Fin m)} {i : Fin m} (hi : i ∉ s) :
    ‖echoMarked K U V s i - echoMarked K U V ∅ i‖ ≤ (s.card : ℝ) * ‖V - U‖ ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hai : a ≠ i := fun h => hi (h ▸ Finset.mem_insert_self _ _)
    have hi' : i ∉ s := fun he => hi (Finset.mem_insert_of_mem he)
    have h := norm_add_le_of_le (echo_mark_step_bound ht hu hv ha hai) (ih hi')
    rw [sub_add_sub_cancel] at h
    rw [Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    exact h.trans_eq (by ring)


end Phase.UnitaryMemory
end

end Papers.quantum_learning_and_measurement
