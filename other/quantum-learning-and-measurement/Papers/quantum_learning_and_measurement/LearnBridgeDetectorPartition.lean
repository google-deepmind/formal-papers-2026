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

public import Papers.quantum_learning_and_measurement.LearnBridgeDetectorCombine

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact joint probabilities of all cells, for all requested spectra
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick
namespace During

open Control.Readout (Detector effect state)
open Control.Feedback (Instrument)


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {G B C a b c : ℝ} {L K : List (Stamp ι)} {d : Bool} {P Q : Spectrum ι M}
open Readout (Budget)
open Control.Feedback (Stack exitAt enter branches exit_branches branches_small multiplex
    small_comp)
open Control.Probe (Op)
variable {I : Type} [Fintype I]

open ProbabilityTheory Calibration
open Control.Feedback (comp_apply real_integrable real_integral mix_vanishing)
variable {X : Type} {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {D : X → Spectrum ι M} {A : Budget ι G} {μ : X → Measure Ω} {ν : Measure Y}
    {l r : ℝ} [FiniteDimensional ℂ H] [FiniteDimensional ℂ F]
    {v : Hold ι H} {V J : Type} [Fintype V] [Fintype J]



open scoped Classical in
omit [Fintype J] in
theorem Tree.partition [Finite J] (h : Tree D A r l v μ) (z : J → X)
    (f : Ω → V) (hf : ∀ j, MeasurableSet (f ⁻¹' {j})) :
    ∃ W : Bundle ι H V, ∀ i j, (W.atCell j).run A (D (z i)) l r v =
      (μ (z i)).real (f ⁻¹' {j}) := by
  let _ := Fintype.ofFinite J
  induction h with
  | endAt _ v S B _ law =>
    exact ⟨Bundle.single S (cells B f hf),fun i j => (law (z i) _ (hf j)).symm⟩
  | @branch H F _ _ _ _ _ _ _ _ l b hl hr v S Y _ ν _ I K tail ih =>
    have ht := fun y => (tail y).realized
    have hμ := Realized.mix S I K ht
    let q (y : Y) (p : J × V) := (K (z p.1) y).real (f ⁻¹' {p.2})
    have hq (p : J × V) : Integrable (fun y => q y p) ν :=
      real_integrable _ (hf _) (hμ _)
    obtain ⟨n,c,w,hw,hA,he⟩ := I.quadrature (q := q) hq
    choose W hW using fun j => ih (c j)
    refine ⟨Bundle.combine S (fun j => I.stack (c j)) w W b hw hA,fun i j => ?_⟩
    rw [Bundle.combine_run _ _ _ _ _ _ _ _ _ hl hr]
    refine Eq.trans (b := ∑ k, w k * q (c k) (i,j)) ?_ ((he (i,j)).trans
      (real_integral _ _ (hf j) (fun y => (ht y).finite (z i))))
    exact sum_congr rfl fun k _ => congrArg (w k * ·) (hW k i j)

open Lines (Line admissible spike Physical records)
open ProductTest

open scoped Classical in
omit [Fintype J] in
theorem Recorded.partition [Finite J] (h : Recorded G D μ) (i : ι) (z : J → X)
    (u : J → {q // admissible M s q}) (hu : ∀ j, D (z j) = spike i (u j).property)
    (f : Ω → V) (hf : ∀ j, MeasurableSet (f ⁻¹' {j})) :
    ∃ (L : Line → Law V), Physical G none V L ∧
      ∀ j k, (L (u j).val).p k = (μ (z j)).real (f ⁻¹' {k}) := by
  let _ := Fintype.ofFinite J
  obtain ⟨-,H,nH,iH,cH,fH,A,x,hx,ht⟩ := h
  obtain ⟨W,hW⟩ := ht.partition z f hf
  have hw := (W.core.embed.norm_map x).trans hx
  let T := W.core.system.receiver A hw W.core.accept W.core.small
  let S := Lines.Expansion.setting T i hw
  refine ⟨records S W.read,.ideal S W.read,fun j k => ?_⟩
  rw [← hW,hu]
  let R := W.core.system.receiver A hw (W.read.test k) (W.atCell k).small
  exact (Lines.Expansion.output_effect R i hw (u j).property (W.read.test k) rfl).symm.trans
    (W.core.system.event_eq A _ hw _ (W.atCell k).small).symm


end During
end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
