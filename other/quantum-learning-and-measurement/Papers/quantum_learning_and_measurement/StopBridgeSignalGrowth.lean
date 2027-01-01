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

public import Papers.quantum_learning_and_measurement.StopBridgeColumnKick

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.MemorySchedule
open Phase.VectorMemory

variable {p : ℕ}

variable {W E : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem clean_tangent {x : E} (hx : x ≠ 0) (y : E) :
    clean x y = phaseTangent x y - (((⟪x,y⟫_ℂ).re / ‖x‖^2 : ℝ) : ℂ) • x := by
  have he : clean x (phaseTangent x y) = clean x y := by
    simp only [phaseTangent,map_sub,map_smul,clean_self,smul_zero,sub_zero]
  rw [← he,clean_formula hx,tangent_inner,Complex.ofReal_div]

theorem preserved_cross (V : E →ₗᵢ[ℂ] Probe p W) (x y : E) (i : Fin p) :
    (⟪V (phaseTangent x y),kick i (V x)⟫_ℂ).re =
      (⟪V (clean x y),kick i (V x)⟫_ℂ).re := by
  by_cases hx : x = 0
  · have hk : kick i (0 : Probe p W) = 0 := by ext (_|j) <;> simp [kick]
    simp [hx,hk]
  rw [clean_tangent hx,map_sub,map_smul,inner_sub_left,inner_smul_left,Complex.conj_ofReal,
    Complex.sub_re,Complex.mul_re,Complex.ofReal_im,kick_skew]
  ring

theorem exact_change (V : E →ₗᵢ[ℂ] Probe p W) (x : E) (y : Fin p → E) (i : Fin p) :
    ‖V (phaseTangent x (y i)) + kick i (V x)‖^2 =
      ‖phaseTangent x (y i)‖^2 + ‖incoming V x y i‖^2 - ‖clean x (y i)‖^2 := by
  rw [incoming,norm_add_sq (𝕜:=ℂ),norm_add_sq (𝕜:=ℂ),
    RCLike.re_to_complex,RCLike.re_to_complex,preserved_cross,V.norm_map,V.norm_map]
  ring

variable [FiniteDimensional ℂ E]

/-- `scales` is given by `spectrum (retained x y)`. -/
def scales (x : E) (y : Fin p → E) := spectrum (retained x y)

/-- `trial` is given by `fun i => (‖x‖ + root (scales x y) i)^2`. -/
def trial (x : E) (y : Fin p → E) : Profile p :=
  fun i => (‖x‖ + root (scales x y) i)^2

theorem before_instrument (V : E →ₗᵢ[ℂ] Probe p W) (x : E) (y : Fin p → E) :
    budget (V x) (callTangent V x y) ≤
      budget x y + (∑ i, trial x y i) - ∑ i, scales x y i := by
  refine (afterCall_cost _ _ _).trans ?_
  simp only [exact_change V,sum_sub_distrib,sum_add_distrib]
  have he : (∑ i, scales x y i) = ∑ i, ‖clean x (y i)‖^2 :=
    columns_spectrum _
  rw [he,← columns_total (frame (retained x y)) (incoming V x y)]
  exact sub_le_sub (add_le_add_right (sum_le_sum
    (fun i _ => incoming_value V x y i)) _) le_rfl

end Phase.MemorySchedule
end

end Papers.quantum_learning_and_measurement
