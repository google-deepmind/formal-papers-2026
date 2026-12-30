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

public import Papers.quantum_learning_and_measurement.LearnBridgeFockEmbed

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A single program with a selected operation between two time slots
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real TensorProduct
noncomputable section
namespace QuantumLearning.Stationary
namespace Boson
open QuantumLearning.Control (Joint)
open QuantumLearning.Control.Joint
open QuantumLearning.Control.Probe (Op)
open UniformSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {n m k q l : ℕ} {x y f g : E}
open QuantumLearning.Control.Volterra
open QuantumLearning.Control.Series (bound)
variable {a b c t r : ℝ}
open QuantumLearning.Control.Setting
open QuantumLearning.Control.Readout (sendL send_le atom_eq)

open Wick During
open Wick.Readout (Budget)
open QuantumLearning.Control.Readout (Detector effect state)
open QuantumLearning.Control.Feedback (Instrument action_slide send_comp exitAt enter Stack
    small_comp)
variable {ι : Type} [Fintype ι] {M G s d : ℝ}
    (A : Budget ι G) (P : Spectrum ι M) (S : Program ι H)
namespace Dilation
variable (W : H →L[ℂ] F)
variable (U : Program ι F) [FiniteDimensional ℂ H] [FiniteDimensional ℂ F]

/-- `controls` in A single program with a selected operation between two time slots. -/
def controls : (i : Bool) → Program ι (Cell H F i)
  | false => S
  | true => U

/-- `join` is given by `splice (store W) S t (controls S U)`. -/
def join (t : ℝ) : Program ι (Register H F) :=
  splice (store W) S t (controls S U)

omit [Fintype ι] in
theorem earlier (hu : a < t) (i : ι) (x : H) :
    (store W).toContinuousLinearMap (S.field i a x) =
      (join S W U t).field i a ((store W).toContinuousLinearMap x) :=
  first_control (store W) S (controls S U) hu i x

omit [Fintype ι] in
theorem later (hu : t ≤ a) (i : ι) (x : Register H F) :
    extract W ((join S W U t).field i a x) = U.field i a (extract W x) := by
  let V : Register H F →L[ℂ] F := exitAt (R := Cell H F) true
  change (divisor W : ℂ) • V _ = U.field i a ((divisor W : ℂ) • V x)
  rw [map_smul]
  have he : V ((join S W U t).field i a x) = U.field i a (V x) :=
    last_control (store W) S (controls S U) hu i x true
  rw [he]

theorem sliced (ht : 0 ≤ t) (hr : t ≤ r)
    {L : List (Stamp ι)} (hl : L.Pairwise (· ≤ ·)) (e : Bool) (x : H) :
    extract W ((join S W U t).slice e 0 r L ((store W).toContinuousLinearMap x)) =
      U.slice e t r L (W (S.slice e 0 t L x)) := by
  let T := join S W U t
  have h₁ := S.transfer T (store W).toContinuousLinearMap e (a := 0) (b := t)
    (fun i _ h => earlier S W U h.2 i) L x
  have h₂ := T.transfer U (extract W) e (a := t) (b := r)
    (fun i _ h => later S W U h.1 i) L
  change extract W (T.slice e 0 r L _) = _
  rw [T.slice_split e ht hr hl,Program.prod_apply,← h₁,h₂,recover]

theorem evolved (ht : 0 ≤ t) (hr : t ≤ r) (x : Joint (Space P.Space) H) :
    send (extract W) (transit A P (join S W U t) 0 r (send (store W).toContinuousLinearMap x)) =
      transit A P U t r (send W (transit A P S 0 t x)) := by
  let T := join S W U t
  have h₁ := transit_move A P S T (store W).toContinuousLinearMap (le_refl 0) ht
    (fun i _ h => earlier S W U h.2 i) x
  have h₂ := transit_move A P T U (extract W) ht hr (fun i _ h => later S W U h.1 i)
  change send (extract W) (transit A P T 0 r _) = _
  rw [transit_split A P T ht,Program.prod_apply,← h₁,h₂,recover_joint]


end Dilation
end Boson
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
