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

public import Papers.quantum_learning_and_measurement.PaperAuditJointInformation
public import Papers.quantum_learning_and_measurement.PaperAuditJointSupport

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A joint tester can select a sequence while observing the devices
-/

noncomputable section
namespace QuantumLearning.Several

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology Matrix WordFamily Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate


open StopBridge Reset.Precision
variable {ι E : Type} {n : ι → Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    {S : Stream.Spaces n} {f : E → ∀ i, Mat (n i)} {D : ∀ i, E →L[ℝ] Mat (n i)}
variable {Ω : Type} [Fintype Ω] {A : Ω → Type} [∀ w, Fintype (A w)]
    [DecidableEq ι] {slots : Ω → Finset ι} {H : ∀ w, A w → Mat (Row n (slots w))}

/-- Preserve the full classical record, including the chosen sequence. -/
def transcript (slots : Ω → Finset ι) (H : ∀ w, A w → Mat (Row n (slots w)))
    (f : E → ∀ i, Mat (n i)) (y : Σ w, A w) (x : E) :=
  rp (H y.1 y.2) (Stream.tensor (onWord (slots y.1) (f x)))

theorem regular (h : Test slots S H)
    (hp : ∀ x i, proc (S i) (f x i))
    (hf : ∀ v i, HasDerivAt (fun t : ℝ => f (t • v) i) (D i v) 0) :
    StopBridge.Law (transcript slots H f) := by
  constructor
  · intro v
    constructor
    · exact fun y t => h.law_nonneg (f := fun t : ℝ => f (t • v)) (t := t)
        (hp (t • v)) y.1 y.2
    intro y
    exact (Stream.law_derivative (f := fun t : ℝ => onWord (slots y.1) (f (t • v)))
      (D := onWord (slots y.1) (fun i => D i v)) (fun i => hf v i) (H y.1) y.2).differentiableAt
  intro x
  rw [Fintype.sum_sigma]
  exact h.law_total (f := fun _ => f x) (t := 0) (hp x)

/-- `envelope` is given by `benchmark slots S (f 0) (fun i => D i v)`. -/
def envelope (slots : Ω → Finset ι) [Nonempty Ω] (S : Stream.Spaces n)
    (f : E → ∀ i, Mat (n i)) (D : ∀ i, E →L[ℝ] Mat (n i)) (v : E) :=
  benchmark slots S (f 0) (fun i => D i v)

theorem bounded [Nonempty Ω] [∀ i, Nonempty (n i)] (h : Test slots S H)
    (hv : ∀ i, traceless (S i)) (hp : ∀ x i, proc (S i) (f x i))
    (hf : ∀ v i, HasDerivAt (fun t : ℝ => f (t • v) i) (D i v) 0) :
    LawBound (transcript slots H f) (fun v => 8.982 * envelope slots S f D v) := by
  refine ⟨regular h hp hf,?_⟩
  intro v
  have hi := information_cap h (f := fun t : ℝ => f (t • v)) (D := fun i => D i v) hv
    (show (0:ℝ) ∈ Ioo (-1:ℝ) 1 by constructor <;> norm_num)
    (fun t _ => hp (t • v)) (hf v)
  rw [zero_smul] at hi
  unfold StopFilter.information
  rw [Fintype.sum_sigma]
  exact hi

end QuantumLearning.Several
end

end Papers.quantum_learning_and_measurement
