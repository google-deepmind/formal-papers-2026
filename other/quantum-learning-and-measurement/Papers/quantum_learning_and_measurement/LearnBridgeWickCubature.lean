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

public import Papers.quantum_learning_and_measurement.LearnBridgeWickHistory

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact finite realization on any prescribed family of spectra and any final event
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
    {v : Hold ι H}

omit [FiniteDimensional ℂ F] in
open scoped Classical in
theorem Realized.mix (S : Program ι H)
    (I : Instrument ν H F) (K : X → Kernel Y Ω)
    (h : ∀ y, Realized D A r b ((v.advance S l b).push (I.stack y)) (fun x => K x y))
    (x : X) : IsFiniteMeasure (K x ∘ₘ ν) where
  measure_univ_lt_top := by
    rw [comp_apply _ _ MeasurableSet.univ]
    refine (lintegral_mono (branch_bound S I K h x)).trans_lt ?_
    exact (I.weight_integrable.mul_const _).lintegral_lt_top

open scoped Classical in
theorem Tree.realized (h : Tree D A r l v μ) : Realized D A r l v μ := by
  induction h with
  | endAt _ v S B hf law =>
    refine ⟨hf,fun z s hs => ?_⟩
    exact ⟨Witness.single S (B.branch s) (B.small hs),fun i => (law (z i) s hs).symm⟩
  | @branch H F _ _ _ _ _ _ _ _ l b hl hr v S Y _ ν _ I K tail ih =>
    have hf := Realized.mix S I K ih
    refine ⟨hf,?_⟩
    intro J hJ z s hs
    let q : Y → J → ℝ := fun y i => (K (z i) y).real s
    have hq (i : J) : Integrable (fun y => q y i) ν := real_integrable _ hs (hf (z i))
    obtain ⟨n,c,w,hw,hA,he⟩ := I.quadrature (q := q) hq
    choose W hW using fun j => (ih (c j)).reduce z hs
    refine ⟨Witness.combine S (fun j => I.stack (c j)) w W b hw hA,fun i => ?_⟩
    rw [Witness.combine_run _ _ _ _ _ _ _ _ _ hl hr]
    refine Eq.trans (b := ∑ j, w j * q (c j) i) ?_ ((he i).trans
      (real_integral _ _ hs (fun y => (ih y).finite (z i))))
    exact sum_congr rfl (fun j _ => congrArg (w j * ·) (hW j i))


end During
end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
