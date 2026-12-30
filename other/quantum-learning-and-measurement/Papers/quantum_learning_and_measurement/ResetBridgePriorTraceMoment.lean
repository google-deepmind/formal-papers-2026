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

public import Papers.quantum_learning_and_measurement.ResetBridgePriorTraceCubature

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


omit [Nonempty B] [Nonempty P] in
theorem trace_sum {u : Ω → κ → ℝ} {F : Ω → Mat (Fin n → history p')} (hf : Joint p' F)
    (g : Packing n S) (q : Coordinates (Half B × P) κ) (x : κ → ℝ) (h : ℝ) :
    (∑ j, traceMoment S q h (u j) (F j) x) =
      logMoment (split P (halves B)) q h (jointLaw (measurePacked g hf.1)
        (Registers.wires (Fin n) (B × P))) u x := by
  have he (j : Ω) : likelihood q (jointLaw (measurePacked g hf.1)
      (Registers.wires (Fin n) (B × P))) j = traceLikelihood S q (F j) := by
    funext z
    rw [likelihood,hf.law g]
    rfl
  simp only [logMoment,traceMoment,he,traceScore,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    mul_left_comm _ _ _

theorem trace_logMoment (J : JointMeasure p' n W)
    (ht : Measurable t) (hm : ∀ y, t y ∈ box κ M)
    (hh : 0 < h) (hr : 2 * radius (Fintype.card (B × P)) h ≤ 1 / 2)
    (g : Packing n S) (hu : S 1 = 1)
    (hs : ∀ X, Block.Last.Device X → FinitePorts.Physical p' (S X))
    (q : Coordinates (Half B × P) κ) :
    (∀ᵐ x ∂volume.restrict (box κ h),
      Integrable (fun y => traceMoment S q h (t y) (J.traced.density y) x) J.traced.reference) ∧
    IntegrableOn (fun x => ∫ y, traceMoment S q h (t y) (J.traced.density y) x
        ∂J.traced.reference) (box κ h) ∧
    (∫ x in box κ h, ∫ y, traceMoment S q h (t y) (J.traced.density y) x ∂J.traced.reference)
      = Fintype.card κ := by
  obtain ⟨k,u,F,hf,he⟩ := trace_cubature J ht hm
  have hi := (hf.independent g hs).regular q
  have hb := logMoment_exact (doubles P (halves B)) hh hr hi u
  have hd := ae_restrict_of_ae (s := box κ h) (ae_cut (split P (halves B)) q h)
  refine ⟨?_,?_⟩
  · filter_upwards [hd] with x hx
    exact (trace_exchange J ht hm hf he hh hr g hu hx).1
  have hea : (fun x => ∫ y, traceMoment S q h (t y) (J.traced.density y) x ∂J.traced.reference)
      =ᵐ[volume.restrict (box κ h)]
        logMoment (split P (halves B)) q h (jointLaw (measurePacked g hf.1)
          (Registers.wires (Fin n) (B × P))) u := by
    filter_upwards [hd] with x hx
    exact (trace_exchange J ht hm hf he hh hr g hu hx).2.trans (trace_sum hf g q x h)
  exact ⟨hb.1.congr hea.symm,(integral_congr_ae hea).trans hb.2⟩

end QuantumLearning.Reset.CosinePrior

end

end Papers.quantum_learning_and_measurement
