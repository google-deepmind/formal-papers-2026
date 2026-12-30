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

public import Papers.quantum_learning_and_measurement.StopBridgeTime

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge


namespace Exclusive
open WordFamily StopHull.Tester

variable {ι Ω α : Type} [DecidableEq ι] [Fintype Ω] [Fintype α] [DecidableEq α]
  {n : ι → Type} [∀ i, Fintype (n i)]
  {slots : Ω → Finset ι} {S : Stream.Spaces n}
  {C : ∀ w, Operation (Row n (slots w)) α}
  {D : ∀ i, Mat (n i)} {s : ι → ℝ} {d : ℕ → ℝ} {m : ℕ} {time : ι → ℕ}
  {f : ℝ → ∀ i, Mat (n i)}

/-- `branch` is given by `(C w).push (Stream.tensor (onWord (slots w) X))`. -/
def branch (slots : Ω → Finset ι) (C : ∀ w, Operation (Row n (slots w)) α)
    (X : ∀ i, Mat (n i)) (w : Ω) := (C w).push (Stream.tensor (onWord (slots w) X))

/-- `output` is given by `∑ w, branch slots C X w`. -/
def output (slots : Ω → Finset ι) (C : ∀ w, Operation (Row n (slots w)) α)
    (X : ∀ i, Mat (n i)) := ∑ w, branch slots C X w

variable [∀ i, DecidableEq (n i)]

/-- `Normalized` is given by `∀ X : ∀ i, Mat (n i), (∀ i, proc (S i) (X i)) → ∑ w, (branch slots C
X w).trace = 1`. -/
def Normalized (slots : Ω → Finset ι) (S : Stream.Spaces n)
    (C : ∀ w, Operation (Row n (slots w)) α) :=
  ∀ X : ∀ i, Mat (n i), (∀ i, proc (S i) (X i)) → ∑ w, (branch slots C X w).trace = 1

theorem Normalized.measured (h : Normalized slots S C) {H : α → Mat α} (hh : POVM H) :
    Test slots S (fun w y => (C w).pull (H y)) := by
  refine ⟨fun w y => (C w).pull_psd (hh.positive y),fun X hx => ?_⟩
  refine Eq.trans (sum_congr rfl fun w _ => ?_) (h X hx)
  rw [← trace_sum,← Matrix.sum_mul,(C w).pull_sum,hh.total,(C w).pairing,one_mul]
  rfl

omit [Fintype Ω] [DecidableEq α] [Fintype α] in
theorem branch_regular (slots : Ω → Finset ι) (C : ∀ w, Operation (Row n (slots w)) α)
    (hp : ∀ t i, proc (S i) (f t i)) (hf : ∀ i, HasDerivAt (fun t => f t i) (D i) 0)
    (w : Ω) : Regular fun t => branch slots C (f t) w := by
  let F := fun t => Stream.tensor (onWord (slots w) (f t))
  have hF : Regular F := by
    refine ⟨fun t => Stream.tensor_psd (fun i => (hp t i).1),?_⟩
    exact (Stream.tensor_derivative (f := fun t => onWord (slots w) (f t))
      (D := onWord (slots w) D) (fun i => hf i)).differentiableAt
  exact (C w).regular hF

omit [DecidableEq α] [Fintype α] in
theorem output_regular (slots : Ω → Finset ι) (C : ∀ w, Operation (Row n (slots w)) α)
    (hp : ∀ t i, proc (S i) (f t i)) (hf : ∀ i, HasDerivAt (fun t => f t i) (D i) 0) :
    Regular (output slots C ∘ f) := by
  have hr := branch_regular slots C hp hf
  exact ⟨fun t => posSemidef_sum _ fun w _ => (hr w).psd t,
    DifferentiableAt.fun_sum (u := univ) fun w _ => (hr w).diff⟩

omit [DecidableEq α] in
theorem Normalized.mass_one (h : Normalized slots S C)
    (hp : ∀ t i, proc (S i) (f t i)) (t : ℝ) : mass (output slots C ∘ f) t = 1 := by
  rw [mass,Function.comp_apply,output,trace_sum,h _ (hp t),Complex.one_re]

omit [DecidableEq α] [∀ i, DecidableEq (n i)] in
theorem read_branches (slots : Ω → Finset ι) (C : ∀ w, Operation (Row n (slots w)) α)
    (f : ℝ → ∀ i, Mat (n i)) (H : α → Mat α) :
    read H (output slots C ∘ f) = merge (fun w => read H fun t => branch slots C (f t) w) := by
  funext y t
  simp only [read, Function.comp_apply,output,merge,rp,Matrix.mul_sum,trace_sum,Complex.re_sum]

omit [DecidableEq α] [∀ i, DecidableEq (n i)] in
theorem read_information (slots : Ω → Finset ι) (C : ∀ w, Operation (Row n (slots w)) α)
    (f : ℝ → ∀ i, Mat (n i)) (H : α → Mat α) :
    information slots (fun w y => (C w).pull (H y)) f 0 =
      ∑ w, StopFilter.information (read H fun t => branch slots C (f t) w) := by
  refine sum_congr rfl fun w _ => sum_congr rfl fun y _ => ?_
  have he : WordFamily.law slots (fun w y => (C w).pull (H y)) f w y =
      read H (fun t => branch slots C (f t) w) y := by
    funext t
    exact congrArg Complex.re ((C w).pairing _ _)
  rw [he]
  rfl

variable [Fintype ι]

omit [DecidableEq α] [Fintype ι] in
theorem ClassicalTimes.quantum [Finite ι] (ht : ClassicalTimes slots time m) (h : Normalized slots
    S C)
    (hp : ∀ t i, proc (S i) (f t i)) (hf : ∀ i, HasDerivAt (fun t => f t i) (D i) 0)
    (L : ∀ i, Lift (S i) (f 0 i) (D i) (s i)) (hd : ∀ j < m, 0 ≤ d j)
    (hle : ∀ i, s i ≤ d (time i)) :
    qfi (output slots C ∘ f) ≤ (∑ j ∈ range m, d j) ^ 2 := by
  classical
  let _ := Fintype.ofFinite ι
  obtain ⟨H,hh,he⟩ := (output_regular slots C hp hf).measured
  have hb := ht.information (h.measured hh) hf L hd hle
  rw [read_information] at hb
  rw [← he,read_branches]
  refine (merge_information (fun w => ?_)).trans hb
  have hr := branch_regular slots C hp hf w
  exact ⟨fun y t => rp_nonneg (hh.positive y) (hr.psd t),
    fun y => (hasDerivAt_rp hr.diff.hasDerivAt (H y)).differentiableAt⟩

end Exclusive
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
