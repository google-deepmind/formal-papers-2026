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

public import Papers.quantum_learning_and_measurement.LearnBridgeFockTracking

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact Born mass after an arbitrary sequence of local operations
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

variable {X : Type} {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {D : X → Spectrum ι M} {μ : X → Measure Ω} {ν : Measure Y}
    {v : Hold ι H} {V : ∀ x, Joint (Space (D x).Space) H} {A}
open ProbabilityTheory

omit [CompleteSpace H] [CompleteSpace F] in
theorem restored_value (A : Budget ι G) (W : H →L[ℂ] F) :
    value A P (v.push W) = divisor W ^ 2 * value A P (v.push (shrink W)) := by
  have he (K : List (Stamp ι)) :
      (v.push W).test K = ((divisor W ^ 2 : ℝ) : ℂ) * (v.push (shrink W)).test K := by
    let x := v.ket false (sorted K)
    let y := v.ket true (sorted K)
    change inner ℂ (W x) (W y) = _ * inner ℂ (shrink W x) (shrink W y)
    conv_lhs => rw [← shrink_cancel W x,← shrink_cancel W y]
    rw [inner_smul_left,inner_smul_right,Complex.conj_ofReal,Complex.ofReal_pow,sq,mul_assoc]
  have hs := score_sum A P (fun _ : Unit => ((divisor W ^ 2 : ℝ) : ℂ))
    (fun _ => (v.push (shrink W)).tested)
  simp only [Fintype.sum_unique] at hs
  rw [value,value,funext he,hs,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero]

theorem single_value (A : Budget ι G) {u : H} (hu : ‖u‖ = 1) (W : H →L[ℂ] F) :
    value A P (((Hold.start u).advance S 0 1).push W) =
      ‖send W (transit A P S 0 1 (atom (vacuum P.Space) u))‖^2 := by
  rw [restored_value,restored,S.event_eq A P hu _ (shrink_small W),
    transit_prepared A P S hu _ (shrink_small W)]
  refine congrArg (_ * ·) ?_
  let R := S.receiver A hu (shrink W) (shrink_small W)
  exact ((observed_response P R).symm.trans
    (Control.Readout.reduced_effect (prepared P R) (shrink W)))

theorem Tracked.mass (h : Tracked D A 1 v V) (x : X) :
    value A (D x) v = ‖V x‖^2 := by
  obtain ⟨L,nL,iL,cL,dL,u,S,W,hu,hk,hv⟩ := h
  rw [hv x,← single_value (D x) S A hu W]
  refine congrArg Complex.re (score_congr A (D x) fun K _ => ?_)
  have hs : (sorted K).Pairwise (· ≤ ·) := List.pairwise_insertionSort _ _
  exact congrArg₂ (inner ℂ) (hk false _ hs) (hk true _ hs)

theorem Tracked.event (h : Tracked D A 1 v V) (L : Detector Ω H F) (x : X)
    {s : Set Ω} (hs : MeasurableSet s) :
    (L.localLaw (V x)).real s = value A (D x) (v.push (L.branch s)) := by
  rw [Measure.real,L.local_apply _ hs,ENNReal.toReal_ofReal (sq_nonneg _)]
  exact ((h.push (L.branch s)).mass x).symm


end Boson
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
