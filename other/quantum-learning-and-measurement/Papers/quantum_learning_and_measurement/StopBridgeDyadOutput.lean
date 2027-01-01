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

public import Papers.quantum_learning_and_measurement.StopBridgeDyadCount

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

variable {ι : Type} [Fintype ι] {depth : ι → ℕ} {β : ι → Type}
  [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
  {C : ∀ i, Operation (Fin (depth i) → A) (β i)}


/-- `output` is given by `(C i).push (copies (depth i) (f x))`. -/
def output (depth : ι → ℕ) (C : ∀ i, Operation (Fin (depth i) → A) (β i))
    (f : E → Mat A) (i : ι) (x : E) := (C i).push (copies (depth i) (f x))

/-- `Valid` is given by `∀ Y : ℕ → Mat A, (∀ i, proc V (Y i)) → ∑ i, ((C i).push (tape (depth i)
Y)).trace = 1`. -/
def Valid (V : Submodule ℝ (Mat A)) (depth : ι → ℕ)
    (C : ∀ i, Operation (Fin (depth i) → A) (β i)) :=
  ∀ Y : ℕ → Mat A, (∀ i, proc V (Y i)) → ∑ i, ((C i).push (tape (depth i) Y)).trace = 1

omit [Fintype ι] [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] [Nonempty A] in
theorem output_regular (s : Surface V f D) (v : E) (i : ι) :
    Regular (line v (output depth C f i)) := by
  apply (C i).regular (f := fun t => copies (depth i) (line v f t))
  exact ⟨fun t => copies_psd _ (s.valid _).1,(copies_derivative (s.slope v) _).differentiableAt⟩

omit [∀ i, DecidableEq (β i)] [Nonempty A] in
theorem Valid.total (h : Valid V depth C) (s : Surface V f D) (v : E) (t : ℝ) :
    ∑ i, mass (line v (output depth C f i)) t = 1 := by
  have ht := congrArg Complex.re (h (fun _ => f (t • v)) (fun _ => s.valid _))
  rw [Complex.re_sum,Complex.one_re] at ht
  exact ht

/-- `effects` is given by `(C z.1).pull (H z.1 z.2)`. -/
def effects (depth : ι → ℕ) (C : ∀ i, Operation (Fin (depth i) → A) (β i))
    (H : ∀ i, β i → Mat (β i)) (z : Sigma β) :=
  (C z.1).pull (H z.1 z.2)

variable {H : ∀ i, β i → Mat (β i)}

omit [DecidableEq A] [Nonempty A] [Fintype ι] [∀ i, DecidableEq (β i)] in
lemma measure_eq (H : ∀ i, β i → Mat (β i)) (Y : ℕ → Mat A) (i : ι) (y : β i) :
    prob (depth := fun z : Sigma β => depth z.1) (effects depth C H) ⟨i,y⟩ Y =
      rp (H i y) ((C i).push (tape (depth i) Y)) :=
  congrArg Complex.re ((C i).pairing _ _)

omit [DecidableEq A] [Nonempty A] [Fintype ι] in
lemma measure_total (hh : ∀ i, POVM (H i)) (Y : ℕ → Mat A) (i : ι) :
    (∑ y, prob (depth := fun z : Sigma β => depth z.1) (effects depth C H) ⟨i,y⟩ Y) =
      ((C i).push (tape (depth i) Y)).trace.re := by
  simp only [measure_eq]
  exact (hh i).read_total (fun _ => (C i).push (tape (depth i) Y)) 0

omit [Nonempty A] in
theorem Valid.measured (h : Valid V depth C) (hh : ∀ i, POVM (H i)) :
    Readout V (fun z : Sigma β => depth z.1) (effects depth C H) := by
  refine ⟨fun z => (C z.1).pull_psd ((hh z.1).positive z.2),fun Y hy => ?_⟩
  rw [Fintype.sum_sigma]
  simp only [measure_total hh,← Complex.re_sum,h Y hy,Complex.one_re]

end QuantumLearning.StopBridge.Dyadic
end

end Papers.quantum_learning_and_measurement
