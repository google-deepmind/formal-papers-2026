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

public import Papers.quantum_learning_and_measurement.StopBridgeInstrument

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Prefix instruments with a quantum output for each duration

Only the trace of the combined instrument is normalized. The operating
point can be singular. The bound applies before the output is measured.
-/

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge

open WordFamily StopHull StopHull.Tester StopTail

variable {m : ℕ} {g : Grid m} {n : ℕ → Type} [∀ i, Fintype (n i)]
  {A : Fin m → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  {C : ∀ i, Operation (Row n (calls g i)) (A i)} {X D : ∀ i, Mat (n i)}
  {f : ℝ → ∀ i, Mat (n i)} {S : Stream.Spaces n} {s : ℕ → ℝ}

/-- `outputAt` is given by `(C i).push (Stream.tensor (onWord (calls g i) X))`. -/
def outputAt (g : Grid m) (C : ∀ i, Operation (Row n (calls g i)) (A i))
    (X : ∀ i, Mat (n i)) (i : Fin m) : Mat (A i) :=
  (C i).push (Stream.tensor (onWord (calls g i) X))

/-- `fresh` is given by `outputAt g C (f x) i`. -/
def fresh (g : Grid m) (C : ∀ i, Operation (Row n (calls g i)) (A i))
    (f : ℝ → ∀ i, Mat (n i)) (i : Fin m) (x : ℝ) := outputAt g C (f x) i

/-- `weights` is given by `if hj : j < m then (outputAt g C X ⟨j,hj⟩).trace.re else 0`. -/
def weights (g : Grid m) (C : ∀ i, Operation (Row n (calls g i)) (A i))
    (X : ∀ i, Mat (n i)) (j : ℕ) : ℝ :=
  if hj : j < m then (outputAt g C X ⟨j,hj⟩).trace.re else 0

omit [∀ i, DecidableEq (A i)] in
theorem weights_apply (g : Grid m) (C : ∀ i, Operation (Row n (calls g i)) (A i))
    (f : ℝ → ∀ i, Mat (n i)) (i : Fin m) :
    weights g C (f 0) i = mass (fresh g C f i) 0 := by
  rw [weights,dite_eq_left i.isLt]
  rfl

variable [∀ i, DecidableEq (n i)]

/-- `Prefix` is given by `∀ X : ∀ i, Mat (n i), (∀ i, proc (S i) (X i)) → ∑ i, (outputAt g C X
i).trace = 1`. -/
def Prefix (g : Grid m) (S : Stream.Spaces n)
    (C : ∀ i, Operation (Row n (calls g i)) (A i)) :=
  ∀ X : ∀ i, Mat (n i), (∀ i, proc (S i) (X i)) → ∑ i, (outputAt g C X i).trace = 1

omit [∀ i, DecidableEq (A i)] [∀ i, Fintype (A i)] in
theorem fresh_regular (g : Grid m) (C : ∀ i, Operation (Row n (calls g i)) (A i))
    (hp : ∀ x i, proc (S i) (f x i)) (hd : ∀ i, HasDerivAt (fun x => f x i) (D i) 0)
    (i : Fin m) : Regular (fresh g C f i) := by
  let F := fun t => Stream.tensor (onWord (calls g i) (f t))
  have hF : Regular F := by
    refine ⟨fun t => Stream.tensor_psd (fun j => (hp t j).1),?_⟩
    exact (Stream.tensor_derivative (f := fun t => onWord (calls g i) (f t))
      (D := onWord (calls g i) D) (fun j => hd j)).differentiableAt
  exact (C i).regular hF

namespace Prefix

omit [∀ i, DecidableEq (A i)] in
theorem normalized (hc : Prefix g S C) (hp : ∀ x i, proc (S i) (f x i)) (t : ℝ) :
    ∑ i, mass (fresh g C f i) t = 1 := by
  simpa only [mass,fresh,Complex.re_sum,Complex.one_re] using congrArg Complex.re (hc _ (hp t))

theorem measured (hc : Prefix g S C) {H : ∀ i, A i → Mat (A i)}
    (hh : ∀ i, POVM (H i)) :
    Test (calls g) S (fun i j => (C i).pull (H i j)) := by
  refine ⟨fun i j => (C i).pull_psd ((hh i).positive j),fun X hx => ?_⟩
  refine Eq.trans (sum_congr rfl fun i _ => ?_) (hc X hx)
  rw [← trace_sum,← Matrix.sum_mul,(C i).pull_sum (H i),(hh i).total,Operation.pairing,
    one_mul]
  rfl

omit [∀ i, DecidableEq (n i)] in
theorem measured_weights (g : Grid m) (C : ∀ i, Operation (Row n (calls g i)) (A i))
    {H : ∀ i, A i → Mat (A i)} (hh : ∀ i, POVM (H i)) (X : ∀ i, Mat (n i)) :
    duration g (fun i j => (C i).pull (H i j)) X = weights g C X := by
  funext j
  by_cases hj : j < m
  · let i : Fin m := ⟨j,hj⟩
    rw [duration,weights,dite_eq_left hj,dite_eq_left hj,weight,(C i).pull_sum (H i),
      (hh i).total,rp,Operation.pairing,one_mul]
    rfl
  rw [duration,weights,dite_eq_right hj,dite_eq_right hj]

omit [∀ i, DecidableEq (n i)] [∀ i, DecidableEq (A i)] in
theorem measured_information (g : Grid m) (C : ∀ i, Operation (Row n (calls g i)) (A i))
    (H : ∀ i, A i → Mat (A i)) (f : ℝ → ∀ i, Mat (n i)) :
    information (calls g) (fun i j => (C i).pull (H i j)) f 0 =
      ∑ i, StopFilter.information (read (H i) (fresh g C f i)) := by
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have he : WordFamily.law (calls g) (fun i j => (C i).pull (H i j)) f i j =
      read (H i) (fresh g C f i) j := by
    funext t
    exact congrArg Complex.re ((C i).pairing _ _)
  rw [he]
  rfl

omit [∀ i, DecidableEq (A i)] in
theorem quantum (hc : Prefix g S C) (hp : ∀ x i, proc (S i) (f x i))
    (hd : ∀ i, HasDerivAt (fun x => f x i) (D i) 0)
    (L : ∀ i, Lift (S i) (f 0 i) (D i) (s i)) :
    IsLaw m (weights g C (f 0)) ∧
      ∑ i, qfi (fresh g C f i) ≤ response m (cumulative g s) (weights g C (f 0)) ^ 2 := by
  classical
  choose H hh he using fun i => (fresh_regular g C hp hd i).measured
  have h := hc.measured hh
  have hb := prefix_information h hd L
  have hl := duration_law h (hp 0)
  rw [measured_weights g C hh] at hl hb
  rw [measured_information g C H f] at hb
  exact ⟨hl,by simpa only [he] using hb⟩

end Prefix


end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
