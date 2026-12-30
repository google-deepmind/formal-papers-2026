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

public import Papers.quantum_learning_and_measurement.ResetBridgeCircuitInfo

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Centering a differentiable model on any neighborhood
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Precision

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X D : Mat n} {M : ℕ}

open QuantumLearning.StopBridge
open scoped Kronecker
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → Mat n} {A : E →L[ℝ] Mat n} {v : E}
variable {ι Ω : Type} [Fintype ι] [Fintype Ω]
variable {L : Set (List ℕ)} {l : List ℕ} {P : Ω → E → ℝ}

open QuantumLearning.CombFactor
variable {d : List Port} {c : E → Circuit d} {z : E → ℂ}


open Filter Topology


variable {t : E} {U : Set E}

open scoped Classical in
/-- `center` is given by `if t+x ∈ U then t+x else t`. -/
def center (t : E) (U : Set E) (x : E) := if t+x ∈ U then t+x else t

omit [NormedSpace ℝ E] in
open scoped Classical in
lemma center_mem (hu : U ∈ 𝓝 t) (x : E) : center t U x ∈ U := by
  unfold center
  split
  · assumption
  · exact mem_of_mem_nhds hu

omit [NormedSpace ℝ E] in
open scoped Classical in
lemma center_eq (hu : U ∈ 𝓝 t) : center t U =ᶠ[𝓝 0] (fun x => t+x) := by
  have h : Tendsto (fun x => t+x) (𝓝 0) (𝓝 t) := by
    have he : ContinuousAt (fun x => t+x) (0:E) := by fun_prop
    simpa only [add_zero] using he.tendsto
  filter_upwards [h hu] with x hx
  exact ite_eq_left hx

open scoped Classical in
lemma centered_deriv (hu : U ∈ 𝓝 t) (v : E) :
    HasDerivAt (fun s : ℝ => center t U (s • v)) v 0 := by
  have hd : HasDerivAt (fun s : ℝ => s • v) v 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const v
  have hp : Tendsto (fun s : ℝ => s • v) (𝓝 0) (𝓝 0) := by
    simpa using hd.continuousAt.tendsto
  exact (hd.const_add t).congr_of_eventuallyEq ((center_eq hu).comp_tendsto hp)

omit [DecidableEq n] [Nonempty n] in
open scoped Classical in
omit [Fintype n] in
theorem local_slope [Finite n] (hu : U ∈ 𝓝 t) (hf : HasFDerivAt f A t) (v : E) :
    HasDerivAt (StopBridge.line v (f ∘ center t U)) (A v) 0 := by
  let _ := Fintype.ofFinite n
  have he : center t U ((0:ℝ) • v) = t := by simp [center]
  exact (show HasFDerivAt f A (center t U ((0:ℝ) • v)) by rwa [he]).comp_hasDerivAt
    (f := fun s : ℝ => center t U (s • v)) 0 (centered_deriv hu v)

omit [Nonempty n] in
open scoped Classical in
theorem local_model (hv : traceless V) (hu : U ∈ 𝓝 t)
    (hp : ∀ x ∈ U, proc V (f x)) (hf : HasFDerivAt f A t) :
    Surface V (f ∘ center t U) A :=
  ⟨hv,fun x => hp _ (center_mem hu x),local_slope hu hf⟩

open scoped Classical in
theorem neighborhood_ten (ha : inputDim d ≠ 0) (ho : outputDim d ≠ 0)
    (hu : U ∈ 𝓝 t) (hc : ∀ x ∈ U, (c x).ValidAt (z x)) (hl : Schedules M L) (v : E)
    {A : E →L[ℝ] Sq d ℂ} (hf : HasFDerivAt (data c z) A t) :
    let Y := data c z ∘ center t U
    ∃ l ∈ L, ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → E → ℝ),
      Run (Receiver (c ∘ center t U) (z ∘ center t U)) l P ∧ Laboratory (portSpace d) Y L P ∧
      optimum (portSpace d) Y L v / 10 ≤ earned P v ∧ earned P v ≤ optimum (portSpace d) Y L v := by
  obtain ⟨l,hs,Ω,_,P,hp,hr,_,hj,hb,hk⟩ :=
    circuit_ten (c := c ∘ center t U) (z := z ∘ center t U) ha ho
      (fun x => hc _ (center_mem hu x)) hl v (A := A) (local_slope hu hf)
  exact ⟨l,hs,Ω,_,P,hp,hr,hj.trans hb,hk⟩

open scoped Classical in
theorem interval_ten {t a b : ℝ} {D : Sq d ℂ} {c : ℝ → Circuit d} {z : ℝ → ℂ}
    (ha : inputDim d ≠ 0) (ho : outputDim d ≠ 0)
    (ht : t ∈ Set.Ioo a b) (hc : ∀ x ∈ Set.Ioo a b, (c x).ValidAt (z x))
    (hl : Schedules M L) (hf : HasDerivAt (data c z) D t) :
    let shift := center t (Set.Ioo a b)
    let Y := data c z ∘ shift
    ∃ l ∈ L, ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → ℝ → ℝ),
      Run (Receiver (c ∘ shift) (z ∘ shift)) l P ∧ Laboratory (portSpace d) Y L P ∧
      optimum (portSpace d) Y L 1 / 10 ≤ earned P 1 ∧ earned P 1 ≤ optimum (portSpace d) Y L 1 :=
  neighborhood_ten ha ho (isOpen_Ioo.mem_nhds ht) hc hl 1 hf.hasFDerivAt

end Precision
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
