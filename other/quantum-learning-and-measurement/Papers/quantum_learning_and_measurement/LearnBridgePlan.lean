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

public import Papers.quantum_learning_and_measurement.LearnBridgeFiniteDirection
public import Papers.quantum_learning_and_measurement.LearnBridgeTemporal

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A finite direction-only implementation at the matching rate

This specializes the net argument to preselected angular moments.
The measurement returns actual unit directions and is unbiased as
a matrix before projection back to the physical set.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block.Learn

open Last Lower
open scoped Kronecker

universe u

variable {T A B : Type u} [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B]
  {pre : Earlier T} {X Y H : Mat (B × T × A)}

variable {ε η : ℝ} {R : ℕ}

theorem directional_plan (pre : Earlier T) (A B : Type u)
    [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B]
    (hr : 0 < R) (hε : 0 < ε) (hε' : ε ≤ 1) (hη : 0 < η) :
    let D := B × T × A
    let d := Fintype.card D
    let t := length d R
    let n := count d R ε η
    (n:ℝ)*t ≤ constant η * target d R ε ∧
    ∃ (Ω : Type) (_ : Fintype Ω) (L : Readout D t Ω),
      L.Directional ∧ L.Unbiased ∧
      PortTree (pre.start A) R (fun X => L.prob (normalized X)) (fun _ => t)
        .empty 0 univ (fun _ => bell PUnit.{u+1}) ∧
      (∀ w : Fin n → Ω, pre.Deterministic (L.fit pre w)) ∧
      ∀ X, pre.Deterministic X →
      1-η ≤ chance (L.law X) (fun w : Fin n → Ω => pre.dist X (L.fit pre w)/2 ≤ ε) := by
  classical
  intro D d t n
  have hd : 0 < d := Fintype.card_pos
  have ht : 0 < t := length_pos hd hr
  have hn : 0 < n := count_pos hd hr hε hη
  have htd : t ≤ d^2 := min_le_right _ _
  have htd' : (t:ℝ) ≤ (d:ℝ)^2 := by exact_mod_cast htd
  let δ := ε/16
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1 := by unfold δ; linarith
  obtain ⟨F, hf, hall⟩ := uniform_tests D (show 0 < (d:ℝ)⁻¹ by positivity)
  let s := tilt d t δ
  have hs : |s| ≤ 1/4 := (tilt_range (by positivity) htd' hδ.le hδ').2
  let v : F × Bool → Vec D := fun x => x.1
  let z : F × Bool → ℝ := fun x => if x.2 then s else -s
  have hz (x : F × Bool) : |z x| ≤ 1/4 := by
    unfold z
    split
    · exact hs
    · rwa [abs_neg]
  obtain ⟨Ω, hΩ, L, hL, hu, hc⟩ := finite_directional ht v z (fun x => hf _ x.1.property) hz
  refine ⟨count_bound hd hr hε hε' hη, Ω, hΩ, L, hL, hu, L.port_block pre (min_le_left _ _),
    fun _ => nearest_physical _ _, ?_⟩
  intro X hx
  apply L.success hx
  let ρ := normalized X
  have hρ : Mixed ρ := hx.state
  obtain ⟨S, hS, hsize, htest⟩ := hall ρ hρ
  let err := fun (x : Vec D) (w : Fin n → Ω) =>
    δ * (mass (ray x) ρ + (d:ℝ)⁻¹) < |mass (ray x) (L.estimate w - ρ)|
  have hi (x) (hx' : x ∈ S) :
      chance (iid (L.prob ρ)) (err x) ≤ 2 * Real.exp (-((confidence η+8) * d)) :=
    L.one_direction hρ (ray_nonneg x) ht htd hδ hδ' hn (length_budget d R ε η)
      (hc (⟨x, hS hx'⟩, true)) (hc (⟨x, hS hx'⟩, false))
  have hp := iid_nonneg (t := n) (L.prob_nonneg hρ)
  refine (chance_mono hp ?_).trans ((chance_union hp hi).trans ?_)
  · intro w hw
    by_contra! h
    apply hw
    exact htest _ ((L.estimate_self w).sub hρ.1.isSelfAdjoint) δ hδ.le
      fun x hx' => le_of_not_gt (h x hx')
  · have ha : 0 ≤ confidence η := by unfold confidence; positivity
    apply le_trans _ ((uniform_tail hd ha).trans (confidence_tail hη))
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsize) (by positivity)


end QuantumLearning.Block.Learn
end

end Papers.quantum_learning_and_measurement
