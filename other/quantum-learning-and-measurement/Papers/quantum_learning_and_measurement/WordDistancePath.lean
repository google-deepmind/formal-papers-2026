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

public import Papers.quantum_learning_and_measurement.WordDistanceDesign

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The entire observation path under otherwise unrestricted measurements
-/

noncomputable section
namespace QuantumLearning.WordDistance

open Set Filter Topology Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate


open Receiver.Decision WordFamily
open scoped Matrix.Norms.L2Operator
variable {ι Ω : Type} {n : ι → Type} [∀ i, Fintype (n i)]
    [∀ i, DecidableEq (n i)]
    {V : Stream.Spaces n} {X Y : ∀ i, Mat (n i)}
    {t r : ℝ}

variable [DecidableEq ι] {slots : Ω → Finset ι} {A : Ω → Type}
    {H : ∀ w, A w → Mat (Row n (slots w))}
    [Fintype Ω] [∀ w, Fintype (A w)]

/-- `output` is given by `rp (H p.1 p.2) (Stream.tensor (onWord (slots p.1) X))`. -/
def output (slots : Ω → Finset ι) (H : ∀ w, A w → Mat (Row n (slots w)))
    (X : ∀ i, Mat (n i)) (p : Σ w, A w) : ℝ :=
  rp (H p.1 p.2) (Stream.tensor (onWord (slots p.1) X))

/-- `both` is given by `⟨Σ w, A w, inferInstance,output slots H X,output slots H Y⟩`. -/
def both (slots : Ω → Finset ι) (H : ∀ w, A w → Mat (Row n (slots w)))
    (X Y : ∀ i, Mat (n i)) : Record :=
  ⟨Σ w, A w, inferInstance,output slots H X,output slots H Y⟩

theorem normalized (h : Test slots V H) (hx : ∀ i, proc (V i) (X i)) :
    Law (output slots H X) := by
  refine ⟨fun p => rp_nonneg (h.positive _ _) (Stream.tensor_psd (fun i => (hx i).1)),?_⟩
  rw [Fintype.sum_sigma]
  exact h.law_total (f := fun _ => X) (t := 0) hx

omit [Fintype Ω] [∀ w, Fintype (A w)] in
omit [∀ i, DecidableEq (n i)] in
theorem smooth (slots : Ω → Finset ι) (H : ∀ w, A w → Mat (Row n (slots w)))
    (X Y : ∀ i, Mat (n i)) (p : Σ w, A w) :
    Differentiable ℝ (fun t => output slots H (segment X Y t) p) := by
  classical
  intro t
  exact (Stream.law_derivative
    (f := fun t => onWord (slots p.1) (segment X Y t))
    (D := onWord (slots p.1) (delta X Y)) (t := t)
    (fun i => diff X Y t i) (H p.1) p.2).differentiableAt

theorem lawful (h : Test slots V H) (hx : ∀ i, proc (V i) (X i))
    (hy : ∀ i, proc (V i) (Y i)) (ht : t ∈ Icc (0 : ℝ) 1) :
    Law (output slots H (segment X Y t)) :=
  normalized h (fun i => (hx i).blend (hy i) ht.1 ht.2)

/-- `Available` is given by `∃ w, Fixed (onWord (slots w) V) (onWord (slots w) X) (onWord (slots
w) Y) d`. -/
def Available (slots : Ω → Finset ι) (V : Stream.Spaces n) (X Y : ∀ i, Mat (n i))
    (d : Record) : Prop :=
  ∃ w, Fixed (onWord (slots w) V) (onWord (slots w) X) (onWord (slots w) Y) d

theorem upper [Nonempty Ω] [∀ i, Nonempty (n i)] (h : Test slots V H)
    (hv : ∀ i, traceless (V i)) (hx : ∀ i, proc (V i) (X i))
    (hy : ∀ i, proc (V i) (Y i)) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hr : r ∈ Icc (0 : ℝ) (1 / 100)) (hh : ∀ d, Available slots V X Y d → d.h ≤ r) :
    scale t * information slots H (segment X Y) t ≤ 600*r := by
  have h1 := le_optimum hv ht (process hx hy) (diff X Y t) (h.mem (segment X Y) t)
  have h2 := (ten hv ht (process hx hy) (diff X Y t) slots).2
  obtain ⟨w,he⟩ := winning_word slots V (segment X Y t) (delta X Y)
  rw [he] at h2
  have h3 := word (I := slots w) hv hx hy ht hr (fun d hd => hh d ⟨w,hd⟩)
  have h4 := mul_le_mul_of_nonneg_left (h1.trans h2) (scale_pos ht).le
  linarith only [h3,h4]

end QuantumLearning.WordDistance


end

end Papers.quantum_learning_and_measurement
