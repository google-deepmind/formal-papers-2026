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

public import Papers.quantum_learning_and_measurement.ReceiverBoundary

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Telescoping through an arbitrary number of middle panels
-/

noncomputable section
namespace QuantumLearning.Receiver

/-- `Endpoints` is given by `∀ k : ℕ, 1 ≤ k → k < ds.length → EndBounds ds v M k`. -/
def Endpoints (ds v : List ℕ) (M : ℕ) :=
  ∀ k : ℕ, 1 ≤ k → k < ds.length → EndBounds ds v M k

variable {ds v : List ℕ} {M : ℕ}

theorem getD_middle (a b : List ℕ) (x : ℕ) : (a ++ x::b).getD a.length 0 = x := by
  induction a with
  | nil => rfl
  | cons z a ih =>
    simp only [List.cons_append,List.length_cons]
    exact ih

theorem Endpoints.walk (he : Endpoints ds v M)
    {a b c : List ℕ} (hd : ds = a ++ b ++ c) (ha : a ≠ []) (hc : c ≠ []) :
    (credit v a.length : ℝ) + 92/5 * squareSum b ≤ credit v (a.length+b.length) := by
  induction b generalizing a with
  | nil => simp [squareSum]
  | cons x b ih =>
    have h1 : 0 < a.length := List.length_pos_iff.mpr ha
    have h2 : 0 < c.length := List.length_pos_iff.mpr hc
    have hh : a.length + 1 < ds.length := by
      rw [hd,List.length_append,List.length_append,List.length_cons]
      omega
    have hx := (he a.length h1 (by omega)).2.2.2 hh
    rw [hd,List.append_assoc,List.cons_append,getD_middle] at hx
    have hi := ih (a := a ++ [x]) (by simpa [List.append_assoc] using hd) (by simp)
    have hr : (a ++ [x]).length + b.length = a.length + (x::b).length := by
      simp; omega
    rw [hr,List.length_append,List.length_singleton] at hi
    have hv : squareSum (x::b) = x^2 + squareSum b := rfl
    rw [hv,Nat.cast_add,Nat.cast_pow]
    linarith only [hx,hi]

theorem Endpoints.interior (he : Endpoints ds v M) {a b c : List ℕ}
    (hd : ds = a ++ b ++ c) (ha : a ≠ []) (hc : c ≠ []) :
    PriceBound b ((credit v (a.length+b.length):ℝ) - credit v a.length) := by
  apply PriceBound.mono (middle_bound b)
  rw [le_sub_iff_add_le,add_comm]
  exact he.walk hd ha hc

end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
