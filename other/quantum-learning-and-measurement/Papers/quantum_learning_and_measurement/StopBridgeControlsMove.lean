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

public import Papers.quantum_learning_and_measurement.StopBridgeControlsFinite

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Phase Phase.Metrology Finset MeasureTheory Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology

noncomputable section
namespace QuantumLearning.StopBridge.Circle
namespace Controls
open WordFamily StopHull StopTail Prices MeasurablePolicy
open MeasurablePolicy.Schedules.Settings

variable {Ω α ι : Type} [Fintype Ω] [Fintype α] [DecidableEq α]
  {P : Ω → ℝ → ℝ} {W : Submodule ℝ (ℝ → ℝ)} {X : ℝ → Mat α}
  {n : ℕ} {G : Grid n} {B : Multiset ℕ} {flex : Bool}
  {β : Fin n → Type} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
open Real
variable {d : ℝ → ℝ} {b ε : ℝ} {μ : ℝ → Measure ℝ}
/-- `Circular` is given by `∀ x y : ℝ, (x : Real.Angle) = (y : Real.Angle) → d x = d y`. -/
def Circular (d : ℝ → ℝ) := ∀ x y : ℝ, (x : Real.Angle) = (y : Real.Angle) → d x = d y

theorem angular_circular : Circular angular := fun _ _ h => same_angle h

theorem chord_circular : Circular chord := by
  intro x y h
  unfold chord
  rw [← Real.Angle.cos_coe,h,Real.Angle.cos_coe]

theorem shift_bound (hd : Circular d) (ht : Continuous d) (he : 0 < ε) :
    ∃ r > 0, ∀ a b θ : ℝ, |wrap (a-b)| < r → d (a-θ) ≤ d (b-θ) + ε := by
  let K := Set.Icc (-(2*π)) (2*π)
  obtain ⟨r,hr,hh⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := K) ht.continuousOn) ε he
  refine ⟨r,hr,fun a b θ h => ?_⟩
  have hm : wrap (b-θ) ∈ K :=
    abs_le.mp ((wrap_abs _).trans (by linarith only [Real.pi_pos]))
  have hn : wrap (a-b) + wrap (b-θ) ∈ K :=
    abs_le.mp ((abs_add_le _ _).trans ((add_le_add (wrap_abs _) (wrap_abs _)).trans_eq
      (two_mul π).symm))
  have hx := hh _ hn _ hm (by rwa [Real.dist_eq,add_sub_cancel_right])
  rw [Real.dist_eq] at hx
  have h₁ := hd (wrap (a-b)+wrap (b-θ)) (a-θ) (by
    simp only [Real.Angle.coe_add,Real.Angle.coe_sub,wrap_coe]
    abel)
  have h₂ := hd (wrap (b-θ)) (b-θ) (wrap_coe _)
  rw [h₁,h₂] at hx
  linarith only [(abs_lt.mp hx).2]

theorem quantizer (hd : Circular d) (ht : Continuous d) (he : 0 < ε) :
    ∃ (Ω : Type) (_ : Fintype Ω) (q : Bins Ω) (g : Ω → ℝ),
      ∀ x θ, d (g (q.index x)-θ) ≤ d (x-θ) + ε := by
  obtain ⟨r,hr,hh⟩ := shift_bound hd ht he
  have hp : 0 < (π/2)^2 := by positivity
  obtain ⟨Ω,_,q,g,hq⟩ := quantize
    (show 0 < (r/2)^2 / (π/2)^2 from div_pos (by positivity) hp)
  refine ⟨Ω,inferInstance,q,g,fun x θ => hh _ _ _ ?_⟩
  have h := hq x x
  rw [sub_self,show chord 0 = 0 by simp [chord],zero_add] at h
  have h' := (angular_chord _).trans ((le_div_iff₀' hp).mp h)
  have ha := sq_le_sq.mp h'
  rw [abs_of_pos (half_pos hr)] at ha
  exact ha.trans_lt (half_lt_self hr)

end Controls
end QuantumLearning.StopBridge.Circle
end

end Papers.quantum_learning_and_measurement
