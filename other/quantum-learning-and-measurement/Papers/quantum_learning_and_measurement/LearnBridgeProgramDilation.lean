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

public import Papers.quantum_learning_and_measurement.LearnBridgeCombineSlice

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A coherent implementation for any finite weighted instrument and its continuations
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

namespace Witness

variable (S : Program ι H) (K : I → H →L[ℂ] F) (w : I → ℝ) (D : I → Witness ι F)
    (hw : ∀ i, 0 ≤ w i) (hK : ∑ i, w i • effect (K i) = (1 : Op H))

variable (v : Hold ι H) (A : Budget ι G) (P : Spectrum ι M)

include hw hK in
open scoped Classical in
theorem combine_run (h : a ≤ b) (h' : b ≤ c) :
    (combine S K w D b hw hK).run A P a c v =
      ∑ i, w i * (D i).run A P b c ((v.advance S a b).push (K i)) := by
  let X (i : I) := (D i).close b c ((v.advance S a b).push (K i))
  have hh := score_sum A P (fun i => (w i : ℂ)) (fun i => (X i).tested)
  rw [run,value,funext (test_split S K w D hw hK v h h')]
  refine Eq.trans (congrArg Complex.re hh) ?_
  rw [Complex.re_sum]
  exact sum_congr rfl fun i _ => by
    rw [Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re, zero_mul, sub_zero]
    rfl

include hw hK in
open scoped Classical in
theorem combine_bound (h : a ≤ b) (h' : b ≤ c) :
    ∑ i, w i * (D i).run A P b c ((v.advance S a b).push (K i)) ≤
      v.cap^2 * Real.exp (Receiver.growth M G) := by
  rw [← combine_run S K w D hw hK v A P h h']
  exact run_bound _ _ _ _ _ _


end Witness
end During
end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
