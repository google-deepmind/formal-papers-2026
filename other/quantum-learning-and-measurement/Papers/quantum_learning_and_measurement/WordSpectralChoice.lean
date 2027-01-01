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

public import Papers.quantum_learning_and_measurement.WordSpectralIsometry

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Choosing the most separated allowed parallel input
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

variable [∀ i, Nonempty (n i)] [Nonempty Ω]

/-- `select` is given by `fun i => U i`. -/
def select (I : Finset ι) (U : Gates n) : Gates (fun i : I => n i) :=
  fun i => U i

omit [DecidableEq ι] [∀ i, Nonempty (n i)] in
lemma select_valid (I : Finset ι) (h : Valid U) : Valid (select I U) :=
  fun i => h i

omit [DecidableEq ι] [∀ i, Nonempty (n i)] in
omit [Fintype Ω] in
lemma largest [Finite Ω] (slots : Ω → Finset ι) (a : ι → ℝ) :
    ∃ w : Ω, Covered slots a (∑ i ∈ slots w, a i) := by
  let _ := Fintype.ofFinite Ω
  obtain ⟨w,_,h⟩ := Finset.univ.exists_max_image (fun w => ∑ i ∈ slots w, a i)
    Finset.univ_nonempty
  exact ⟨w,fun j => h j (Finset.mem_univ _)⟩

omit [Fintype Ω] in
theorem best [Finite Ω] (slots : Ω → Finset ι) :
    ∃ (w : Ω) (B : Probe (fun i : slots w => n i)),
      Covered slots (fun i => (P i).b) (∑ i ∈ slots w, (P i).b) ∧
      ‖⟪B.state (select (slots w) U),B.state (select (slots w) V)⟫_ℂ‖ =
        cos (min (π/2) (∑ i ∈ slots w, (P i).b)) := by
  let _ := Fintype.ofFinite Ω
  obtain ⟨w,hw⟩ := largest slots (fun i => (P i).b)
  obtain ⟨B,hB⟩ := attain (U:=select (slots w) U) (V:=select (slots w) V)
    (fun i => P i)
  exact ⟨w,B,hw,hB.trans (by rw [Finset.sum_coe_sort (slots w) (fun i => (P i).b)])⟩

end QuantumLearning.WordSpectral


end

end Papers.quantum_learning_and_measurement
