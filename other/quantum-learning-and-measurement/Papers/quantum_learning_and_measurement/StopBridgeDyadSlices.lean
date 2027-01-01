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

public import Papers.quantum_learning_and_measurement.StopBridgeDyadChange

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.StopBridge.Dyadic
open WordFamily StopTail

variable {A B Ω : Type} [Fintype A] [Fintype B] [Fintype Ω]
  {n m k l i j N : ℕ}

open QuantumLearning.Reset.Precision
variable [DecidableEq A] [Nonempty A] {V : Submodule ℝ (Mat A)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → Mat A}
  {D : E →L[ℝ] Mat A} {v : E}

variable {depth : Ω → ℕ} {H : ∀ z, Mat (Fin (depth z) → A)}


/-- `patch` is given by `if n ≤ i ∧ i < n+m then T else 0`. -/
def patch (T : Mat A) (n m i : ℕ) := if n ≤ i ∧ i < n+m then T else 0

/-- `velocity` is given by `rp (H z) (Stream.tangent (fun _ : Fin (depth z) => X) (fun i => T
i))`. -/
def velocity {depth : Ω → ℕ} (H : ∀ z, Mat (Fin (depth z) → A)) (z : Ω) (X : Mat A)
    (T : ℕ → Mat A) := rp (H z) (Stream.tangent (fun _ : Fin (depth z) => X) (fun i => T i))

omit [Fintype Ω] [Nonempty A] in
theorem shift_formula (s : Surface V f D) (H : ∀ z, Mat (Fin (depth z) → A))
    (v : E) (n m : ℕ) (z : Ω) :
    shift H f v n m z = velocity H z (f 0) (patch (D v) n m) := by
  let F (x : ℝ) (i : Fin (depth z)) :=
    feed (f 0) n (fun _ : Fin m => line v f x) i
  have hd (i : Fin (depth z)) :
      HasDerivAt (fun x => F x i) (patch (D v) n m i) 0 := by
    by_cases hi : n ≤ i.val ∧ i.val < n+m
    · simp only [F,feed,dite_eq_left hi,patch,ite_eq_left hi]
      exact s.slope v
    simp only [F,feed,dite_eq_right hi,patch,ite_eq_right hi]
    exact hasDerivAt_const _ _
  have h0 : F 0 = fun _ => f 0 := by
    funext i
    simp only [F,at_origin,feed_equal]
  have hh := hasDerivAt_rp (Stream.tensor_derivative (f:=F) hd) (H z)
  rw [h0] at hh
  exact hh.deriv

omit [Fintype A] [DecidableEq A] [Nonempty A] in
lemma slot_add (X T S : Mat A) (i : Fin l) :
    Stream.slot (fun _ : Fin l => X) i (T+S) =
      Stream.slot (fun _ : Fin l => X) i T + Stream.slot (fun _ : Fin l => X) i S := by
  ext x y
  simp only [Stream.slot_apply,Matrix.add_apply,add_mul]

omit [DecidableEq A] [Nonempty A] [Fintype Ω] in
lemma velocity_add (H : ∀ z, Mat (Fin (depth z) → A)) (z : Ω) (X : Mat A)
    (T S : ℕ → Mat A) :
    velocity H z X (fun i => T i + S i) = velocity H z X T + velocity H z X S := by
  simp only [velocity,Stream.tangent,slot_add,sum_add_distrib,rp_add]

omit [Fintype A] [DecidableEq A] [Nonempty A] in
lemma patch_add (T : Mat A) (n m : ℕ) :
    patch T 0 (n+m) = fun i => patch T 0 n i + patch T n m i := by
  funext i
  unfold patch
  split_ifs <;> first | omega | simp

omit [Fintype Ω] [Nonempty A] in
lemma shift_add (s : Surface V f D) (H : ∀ z, Mat (Fin (depth z) → A))
    (v : E) (n m : ℕ) (z : Ω) :
    shift H f v 0 (n+m) z = shift H f v 0 n z + shift H f v n m z := by
  rw [shift_formula s,shift_formula s,shift_formula s,patch_add,velocity_add]

omit [Fintype Ω] [Nonempty A] in
lemma shift_zero (s : Surface V f D) (H : ∀ z, Mat (Fin (depth z) → A)) (v : E) (z : Ω) :
    shift H f v 0 0 z = 0 := by
  have hh := shift_add s H v 0 0 z
  linarith

end QuantumLearning.StopBridge.Dyadic
end

end Papers.quantum_learning_and_measurement
