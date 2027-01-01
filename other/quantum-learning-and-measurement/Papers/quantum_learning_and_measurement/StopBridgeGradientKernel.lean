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

public import Papers.quantum_learning_and_measurement.StopBridgeGradientMatrix

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge
namespace Gradient
open StopHull StopTail
variable {E α β Ω ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype Ω]
  {X : E → Mat α} {Y : E → Mat β} {P : Ω → E → ℝ} {Z : Ω → ℝ}
  {g : E →L[ℝ] ℝ} {T : Layout E}
open Reference
variable {κ : Type} [Fintype κ] [DecidableEq κ]
  (R : Reference (ℝ × (κ → ℝ)) Ω)
variable {F : ℝ × (κ → ℝ) → ℝ} {K : Set ((ℝ × (κ → ℝ)) →L[ℝ] ℝ)}

/-- `objective` is given by `F (1,-u) + u ⬝ᵥ (fisher R *ᵥ u)`. -/
def objective (F : ℝ × (κ → ℝ) → ℝ) (u : κ → ℝ) :=
  F (1,-u) + u ⬝ᵥ (fisher R *ᵥ u)

theorem target_value (hb : R.Blind) (h : Supports K F) :
    IsLeast (Set.range (objective R F))
      (unitPrecision (target (κ → ℝ)) (fun v => R.info v + F v)) := by
  have he : objective R F = R.criterion F := by
    funext u
    rw [objective,criterion,quadratic]
  obtain ⟨u,hu,ht⟩ := R.criterion_minimum hb h
  rw [he,ht]
  refine ⟨Set.mem_range_self _,?_⟩
  rintro _ ⟨w,rfl⟩
  exact hu w

theorem unchanged (hb : R.Blind) (h : Supports K F) :
    unitPrecision (target (κ → ℝ)) (fun v => R.info v + F v) =
      unitPrecision (target (κ → ℝ)) F ↔
    ∃ u, (∀ w, F (1,-u) ≤ F (1,-w)) ∧ fisher R *ᵥ u = 0 := by
  rw [R.no_gain_iff h _ target_nonzero]
  constructor
  · rintro ⟨⟨x,y⟩,hx,hf,hz⟩
    change x = 1 at hx
    subst x
    obtain ⟨_,_,_,hm⟩ := h.precision (target (κ → ℝ)) target_nonzero
    refine ⟨-y,fun w => ?_,(kernel R _).mpr ?_⟩
    · rw [neg_neg,hf]
      exact hm (1,-w) rfl
    rw [← R.blind_info hb,neg_neg]
    exact (R.nullspace _).mpr hz
  rintro ⟨u,hu,hk⟩
  refine ⟨(1,-u),rfl,(precision_at rfl ?_).symm,(R.nullspace _).mp ?_⟩
  · rintro ⟨x,y⟩ hx
    change x = 1 at hx
    subst x
    simpa only [neg_neg] using hu (-y)
  rw [R.blind_info hb]
  exact (kernel R _).mp hk

end Gradient
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
