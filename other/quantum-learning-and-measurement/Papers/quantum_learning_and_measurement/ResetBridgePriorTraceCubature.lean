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

public import Papers.quantum_learning_and_measurement.ResetBridgePriorTraceVector

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix MeasureTheory Filter Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
    ENNReal
noncomputable section
namespace QuantumLearning.Reset.CosinePrior
open QuantumLearning.Block QuantumLearning.Block.Lower QuantumLearning.Block.Last
variable {B A T P κ Ω : Type}
  [Fintype B] [DecidableEq B] [Nonempty B]
  [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype P] [DecidableEq P] [Nonempty P]
  [Fintype κ] [DecidableEq κ] [Fintype Ω]
  {ε γ N : ℝ} {n r : ℕ} {pre : Earlier T}
variable {W I : Type} [MeasurableSpace W] [Fintype I]
  {q : Coordinates (Half B × P) κ} {p : Source B P → Set W → ℝ}
  {u : W → I} {h M : ℝ} {t : W → κ → ℝ}
open QuantumLearning.CombFactor QuantumLearning.Reset.FinitePorts
variable {p' : List Port} {S : Mat (B × P) → Sq p' ℂ}
variable {H : Mat (Half B × P)} {x : κ → ℝ}


omit [DecidableEq κ] in
theorem trace_cubature (J : JointMeasure p' n W)
    (ht : Measurable t) (hm : ∀ y, t y ∈ box κ M) :
    ∃ (k : ℕ) (u : Fin k → κ → ℝ) (F : Fin k → Mat (Fin n → history p')),
    Joint p' F ∧ ∑ j, traceVector (u j) (F j) =
      ∫ y, traceVector (t y) (J.traced.density y) ∂J.traced.reference := by
  have hi := traceVector_integrable J ht hm
  obtain ⟨k,b,w,hw,_,hb⟩ := Block.Cubature.quadrature hi
  let F j := w j • J.traced.density (b j)
  refine ⟨k,t ∘ b,F,⟨fun y => (J.traced.psd _).smul (hw y),?_⟩,?_⟩
  · let L : (Option κ → Mat (Fin n → history p')) →L[ℝ] Mat (Fin n → history p') :=
      ContinuousLinearMap.proj none
    have hu := congrArg L hb
    rw [map_sum,← L.integral_comp_comm hi] at hu
    simp only [map_smul] at hu
    change (∑ j, F j) = (∫ y, J.traced.density y ∂J.traced.reference) at hu
    rw [hu,J.traced.total]
    exact J.total
  · simp only [F,Function.comp_apply,traceVector_scale]
    exact hb

theorem trace_exchange (J : JointMeasure p' n W)
    (ht : Measurable t) (hm : ∀ y, t y ∈ box κ M)
    {u : Ω → κ → ℝ} {F : Ω → Mat (Fin n → history p')} (hf : Joint p' F)
    (he : ∑ j, traceVector (u j) (F j) =
      ∫ y, traceVector (t y) (J.traced.density y) ∂J.traced.reference)
    (hh : 0 < h) (hr : 2 * radius (Fintype.card (B × P)) h ≤ 1 / 2)
    (g : Packing n S) (hu : S 1 = 1)
    (hc : DifferentiableAt ℝ (cut (split P (halves B)) q h) x) :
    Integrable (fun y => traceMoment S q h (t y) (J.traced.density y) x) J.traced.reference ∧
      (∫ y, traceMoment S q h (t y) (J.traced.density y) x ∂J.traced.reference) =
        ∑ j, traceMoment S q h (u j) (F j) x := by
  let L := traceMap (traceTangent n S q h x) x
  have hi := traceVector_integrable J ht hm
  have hx (a : κ → ℝ) (E : Mat (Fin n → history p')) (hp : E.PosSemidef) :
      traceMoment S q h a E x = L (traceVector a E) :=
    (trace_linear hh hr g hu hc hp a).trans (traceMap_eq _ _ _ _).symm
  simp only [hx _ _ (J.traced.psd _),hx _ _ (hf.1 _)]
  exact ⟨L.integrable_comp hi,(L.integral_comp_comm hi).trans
    ((congrArg L he.symm).trans (map_sum L _ _))⟩

end QuantumLearning.Reset.CosinePrior

end

end Papers.quantum_learning_and_measurement
