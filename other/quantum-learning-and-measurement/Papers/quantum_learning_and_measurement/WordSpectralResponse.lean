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

public import Papers.quantum_learning_and_measurement.WordSpectralProduct
public import Papers.quantum_learning_and_measurement.UnitaryTester

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Joint responses on a family of unitary assignments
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

/-- Abbreviation for `∀ i : I, n i × n i`. -/
abbrev Row (n : ι → Type) (I : Finset ι) := ∀ i : I, n i × n i
/-- Abbreviation for `∀ i, Mat (n i)`. -/
abbrev Gates (n : ι → Type) := ∀ i, Mat (n i)
/-- Abbreviation for `∀ w, Matrix (o w) (Row n (slots w)) ℂ`. -/
abbrev Blocks (n : ι → Type) (slots : Ω → Finset ι) (o : Ω → Type) :=
  ∀ w, Matrix (o w) (Row n (slots w)) ℂ
/-- Abbreviation for `EuclideanSpace ℂ (Σ w, o w)`. -/
abbrev Output (o : Ω → Type) := EuclideanSpace ℂ (Σ w, o w)

/-- `input` is given by `∏ i : I, choiKet (U i) (j i)`. -/
def input (I : Finset ι) (U : Gates n) (j : Row n I) : ℂ :=
  ∏ i : I, choiKet (U i) (j i)

/-- `response` is given by `WithLp.toLp 2 (fun p => (A p.1 *ᵥ input (slots p.1) U) p.2)`. -/
def response (A : Blocks n slots o) (U : Gates n) : Output o :=
  WithLp.toLp 2 (fun p => (A p.1 *ᵥ input (slots p.1) U) p.2)

/-- `Valid` is given by `∀ i, (U i)ᴴ * (U i) = 1`. -/
def Valid (U : Gates n) := ∀ i, (U i)ᴴ * (U i) = 1

/-- `Normalized` is given by `∀ U, Valid U → ‖response A U‖^2 = 1`. -/
def Normalized (A : Blocks n slots o) :=
  ∀ U, Valid U → ‖response A U‖^2 = 1

/-- `Covered` is given by `∀ w, ∑ i ∈ slots w, a i ≤ b`. -/
def Covered (slots : Ω → Finset ι) (a : ι → ℝ) (b : ℝ) :=
  ∀ w, ∑ i ∈ slots w, a i ≤ b

variable {a : ι → ℝ} {b : ℝ} {A : Blocks n slots o} {U : ℝ → Gates n}

omit [∀ i, DecidableEq (n i)] in
theorem response_band (hc : Covered slots a b)
    (hu : ∀ i j k, Band (a i) (fun t => U t i j k)) :
    Band b (fun t => response A (U t)) := by
  apply ket_band
  rintro ⟨w,l⟩
  have hp (j : Row n (slots w)) : Band b (fun t => input (slots w) (U t) j) := by
    have h := prod_band (a := fun i : slots w => a i)
      (h := fun i t => choiKet (U t i) (j i))
      (fun i => hu i (j i).1 (j i).2) Finset.univ
    exact h.mono ((Finset.sum_coe_sort (slots w) a).trans_le (hc w))
  exact sum_band (g := fun j t => A w l j * input (slots w) (U t) j)
    (fun j => (hp j).const_mul _)

theorem Normalized.upper (h : Normalized A) (hc : Covered slots a b)
    (hu : ∀ i j k, Band (a i) (fun t => U t i j k)) (hv : ∀ t, Valid (U t)) :
    (b ≤ π/2 →
      cos b ≤ (⟪response A (U (-1/2)), response A (U (1/2))⟫_ℂ).re) ∧
    ‖deriv (fun t => response A (U t)) 0‖^2 ≤ b^2 := by
  have ha := response_band (A := A) hc hu
  have hn (t : ℝ) := h _ (hv t)
  exact ⟨fun hb => ha.endpoint_bound hb hn,ha.deriv_bound hn⟩

end QuantumLearning.WordSpectral


end

end Papers.quantum_learning_and_measurement
