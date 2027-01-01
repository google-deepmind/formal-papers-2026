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

public import Papers.quantum_learning_and_measurement.WordSpectralReadout

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# One parallel strategy for all quantum responses and all selections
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

theorem Normalized.unit {A : Blocks n slots o} (h : Normalized A) (hu : Valid U) :
    ‖response A U‖ = 1 := by
  nlinarith [h U hu,norm_nonneg (response A U)]

instance probeDecision [Fintype ι] (B : Probe n) : DecidableEq B.register :=
    Classical.typeDecidableEq _

variable [∀ i, Nonempty (n i)] [Nonempty Ω]

theorem spectral_comparison (hu : Valid U) (hv : Valid V) (slots : Ω → Finset ι) :
    ∃ (w : Ω) (B : Probe (fun i : slots w => n i)),
      Covered slots (fun i => (P i).b) (∑ i ∈ slots w, (P i).b) ∧
      ‖⟪B.state (select (slots w) U),B.state (select (slots w) V)⟫_ℂ‖ =
        cos (min (π/2) (∑ i ∈ slots w, (P i).b)) ∧
      ∀ {o : Ω → Type} [∀ w, Fintype (o w)] (A : Blocks n slots o), Normalized A →
        Reproduces (B.state (select (slots w) U)) (B.state (select (slots w) V))
          (response A U) (response A V) := by
  obtain ⟨w,B,hw,hB⟩ := best P slots
  refine ⟨w,B,hw,hB,?_⟩
  intro o ho A h
  exact readout (simulate (B.state_unit (select_valid _ hu)) (B.state_unit (select_valid _ hv))
    (h.unit hu) (h.unit (center_valid P hv)) (hB.trans_le (h.overlap P hu hw)))
      (center_reduced P A)

theorem universal (hu : Valid U) (hv : Valid V) (slots : Ω → Finset ι) :
    ∃ (w : Ω) (B : Probe (fun i : slots w => n i)),
      ∀ {o : Ω → Type} [∀ w, Fintype (o w)] (A : Blocks n slots o), Normalized A →
        Reproduces (B.state (select (slots w) U)) (B.state (select (slots w) V))
          (response A U) (response A V) := by
  let p i := Classical.choice (choosePair (hu i) (hv i))
  obtain ⟨w,B,_,_,h⟩ := spectral_comparison p hu hv slots
  exact ⟨w,B,h⟩

end QuantumLearning.WordSpectral


end

end Papers.quantum_learning_and_measurement
