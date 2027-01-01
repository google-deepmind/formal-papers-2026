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

public import Papers.quantum_learning_and_measurement.LearnBridgeCombineWitness

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact splitting of each ordered system word at the intervention time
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
theorem split_slice (h : a ≤ b) (h' : b ≤ c) (hl : L.Pairwise (· ≤ ·))
    (d : Bool) (x : H) (i : I) :
    exitAt i ((splice (retain K w D hw hK) S b (fun i => (D i).system)).slice d a c L
      ((retain K w D hw hK).toContinuousLinearMap x)) =
      (Real.sqrt (w i) : ℂ) • ((D i).system.slice d b c L
        ((D i).embed.toContinuousLinearMap (K i (S.slice d a b L x)))) := by
  let W := retain K w D hw hK
  let Z := fun i => (D i).system
  let T := splice W S b Z
  have he := S.transfer T W.toContinuousLinearMap d (a := a) (b := b)
    (fun j _ ht y => first_control W S Z ht.2 j y) L x
  have ht := T.transfer (Z i) (exitAt i) d (a := b) (b := c)
    (fun j _ hs y => last_control W S Z hs.1 j y i) L
  change exitAt i (T.slice d a c L (W.toContinuousLinearMap x)) = _
  rw [T.slice_split d h h' hl,Program.prod_apply,← he,ht]
  unfold W
  rw [exit_retain,map_smul]

include hw hK in
open scoped Classical in
theorem close_split (h : a ≤ b) (h' : b ≤ c) (hl : L.Pairwise (· ≤ ·))
    (d : Bool) (i : I) :
    exitAt i (((combine S K w D b hw hK).close a c v).ket d L) =
      (Real.sqrt (w i) : ℂ) •
        ((D i).close b c ((v.advance S a b).push (K i))).ket d L := by
  refine Eq.trans (congrArg (D i).accept (split_slice S K w D hw hK h h' hl d (v.ket d L) i)) ?_
  exact map_smul _ _ _

include hw hK in
open scoped Classical in
theorem test_split (h : a ≤ b) (h' : b ≤ c) (L : List (Stamp ι)) :
    ((combine S K w D b hw hK).close a c v).test L =
      ∑ i, (w i : ℂ) * ((D i).close b c ((v.advance S a b).push (K i))).test L := by
  let X := (combine S K w D b hw hK).close a c v
  have hs : (sorted L).Pairwise (· ≤ ·) := List.pairwise_insertionSort _ _
  refine Eq.trans (PiLp.inner_apply (𝕜 := ℂ) (f := fun i => (D i).Y)
    (X.ket false (sorted L)) (X.ket true (sorted L))) ?_
  refine sum_congr rfl fun i _ => ?_
  change inner ℂ (exitAt i (X.ket false (sorted L))) (exitAt i (X.ket true (sorted L))) = _
  unfold X
  rw [close_split S K w D hw hK v h h' hs,close_split S K w D hw hK v h h' hs,
    inner_smul_left,inner_smul_right,Complex.conj_ofReal,← mul_assoc,← sq,← Complex.ofReal_pow,
    Real.sq_sqrt (hw i)]
  rfl


end Witness
end During
end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
