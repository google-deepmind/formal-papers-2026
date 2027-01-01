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

public import Papers.quantum_learning_and_measurement.WordSpectralFamilyChoi

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A single readout reproduces the Kraus output for every label, on both assignments
-/

noncomputable section
namespace QuantumLearning.WordSpectral

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory
open Real

variable {ι Ω : Type} {n : ι → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  {slots : Ω → Finset ι} {o : Ω → Type} [DecidableEq ι] [Fintype Ω] [∀ w, Fintype (o w)]

variable {U V : Gates n} (P : ∀ i, Pair (U i) (V i))

variable {d : Ω → Type} [∀ w, Fintype (d w)]

/-- Abbreviation for `∀ w, d w → Matrix (o w) (Row n (slots w)) ℂ`. -/
abbrev Family (n : ι → Type) (slots : Ω → Finset ι) (o d : Ω → Type) :=
  ∀ w, d w → Matrix (o w) (Row n (slots w)) ℂ

/-- `Physical` is given by `∀ C : Channels n, (∀ i, Channel (C i)) → ∑ w, (operators (L w)
(inputMatrix (slots w) C)).trace = 1`. -/
def Physical (L : Family n slots o d) :=
  ∀ C : Channels n, (∀ i, Channel (C i)) →
    ∑ w, (operators (L w) (inputMatrix (slots w) C)).trace = 1

lemma Physical.joint {L : Family n slots o d} (h : Physical L) :
    Joint (slots := slots) (o := fun w => o w × d w) (n:=n) (fun w => stack (L w)) := by
  intro C hc
  have ho (w : Ω) := marginal_trace
    (stack (L w) * inputMatrix (slots w) C * (stack (L w))ᴴ)
  simp_rw [stacked] at ho
  exact (Finset.sum_congr rfl fun w _ => (ho w).symm).trans (h C hc)

open QuantumLearning.CombFactor
variable {a : Type} [Fintype a] [DecidableEq a] {x y : Ket a}

/-- `Same` in A single readout reproduces the Kraus output for every label, on both assignments.
-/
def Same (x y : Ket a) (U V : Gates n) (L : Family n slots o d) :=
  ∃ R : Matrix ((Σ w, o w × d w) × Bool × a) a ℂ, Rᴴ * R = 1 ∧
    (∀ w, marginal (discard (act R x) w) =
      operators (L w) (inputMatrix (slots w) (fun i => choiOp (U i)))) ∧
    ∀ w, marginal (discard (act R y) w) =
      operators (L w) (inputMatrix (slots w) (fun i => choiOp (V i)))

omit [∀ i, DecidableEq (n i)] in
theorem read_family {L : Family n slots o d}
    (h : Reproduces x y (response (slots := slots) (o := fun w => o w × d w)
      (fun w => stack (L w)) U) (response (slots := slots) (o := fun w => o w × d w)
      (fun w => stack (L w)) V)) : Same x y U V L := by
  obtain ⟨R,hr,hs,ht⟩ := h
  exact ⟨R,hr,fun w => by rw [hs,reduced_as_matrix,stacked],
    fun w => by rw [ht,reduced_as_matrix,stacked]⟩

theorem two_assignments [Nonempty Ω] [∀ i, Nonempty (n i)]
    (hu : Valid U) (hv : Valid V) (slots : Ω → Finset ι) :
    ∃ (w : Ω) (B : Probe (fun i : slots w => n i)),
      Covered slots (fun i => (P i).b) (∑ i ∈ slots w, (P i).b) ∧
      ‖⟪B.state (select (slots w) U),B.state (select (slots w) V)⟫_ℂ‖ =
        cos (min (π/2) (∑ i ∈ slots w, (P i).b)) ∧
      ∀ {o d : Ω → Type} [∀ w, Fintype (o w)] [∀ w, Fintype (d w)]
        (L : Family n slots o d), Physical L →
        Same (B.state (select (slots w) U)) (B.state (select (slots w) V)) U V L := by
  obtain ⟨w,B,hw,hB,h⟩ := spectral_comparison P hu hv slots
  refine ⟨w,B,hw,hB,?_⟩
  intro o d fo fd L hL
  exact read_family (h _ hL.joint.normalizes)

end QuantumLearning.WordSpectral



end

end Papers.quantum_learning_and_measurement
