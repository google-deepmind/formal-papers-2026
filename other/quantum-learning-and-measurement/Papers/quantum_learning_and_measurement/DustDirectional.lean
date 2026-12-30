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

public import Papers.quantum_learning_and_measurement.DustReversal

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A smooth law for any fixed direction on the sky
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Population

open Set MeasureTheory
open scoped ComplexConjugate



variable {r : ℝ} {c d : ℂ → ℝ} {s : Set ℂ}

open scoped Real

/-- `response` is given by `‖endpoint w‖^2/detPlane^3`. -/
def response (w : ℂ) := ‖endpoint w‖^2/detPlane^3
/-- `law` is given by `1-ε/(4*r^2)*(wedge z w)^2`. -/
def law (r ε : ℝ) (w z : ℂ) := 1-ε/(4*r^2)*(wedge z w)^2

theorem coordinates (z : ℂ) :
    transport z = z.re • endpoint 1 + z.im • endpoint Complex.I := by
  have hv : z = z.re • (1:ℂ) + z.im • Complex.I := by simp [Complex.real_smul]
  conv_lhs => rw [hv,map_add,map_smul,map_smul]
  rfl

theorem area_scaled (z w : ℂ) :
    wedge (transport z) (endpoint w) = detPlane*wedge z w := by
  change wedge (transport z) (transport w) = _
  rw [coordinates,coordinates,plane_formula]
  simp only [wedge,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.real_smul,Complex.add_re,Complex.add_im,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem directional_moment (hr : 0 < r) (w : ℂ) :
    (∫ z in meets r, wedge z w^2) = response w * (π*r^4/4) := by
  have he := transport_integral r (wedge_cont (endpoint w))
  simp only [area_scaled,mul_pow,integral_const_mul,wedge_moment hr] at he
  have hp := area_positive
  apply mul_left_cancel₀ (pow_ne_zero 2 hp.ne')
  rw [he]
  unfold response
  field_simp

theorem law_smooth (r ε : ℝ) (w : ℂ) : ContDiff ℝ ⊤ (law r ε w) := by
  have hf : ContDiff ℝ ⊤ (fun z => wedge z w) := by
    simp only [wedge,Complex.mul_im,Complex.conj_re,Complex.conj_im]
    exact (Complex.reCLM.contDiff.mul contDiff_const).add
      (Complex.imCLM.contDiff.neg.mul contDiff_const)
  exact contDiff_const.sub (contDiff_const.mul (hf.pow 2))

theorem law_integral (r ε : ℝ) (w : ℂ) : IntegrableOn (law r ε w) (impact r) :=
  (law_smooth r ε w).continuous.continuousOn.integrableOn_compact (isCompact_closedBall _ _)

variable {w : ℂ}

theorem law_permitted (hr : 0 < r) (hw : ‖w‖ = 1) {ε : ℝ} (he : 0 ≤ ε) :
    law r ε w ∈ permitted r (1-ε) 1 := by
  refine ⟨law_integral _ _ _,?_⟩
  intro z hz
  have hb := wedge_bound z w
  rw [hw,mul_one] at hb
  have ht := pow_le_pow_left₀ (abs_nonneg _) (hb.trans (impact_member.mp hz)) 2
  rw [sq_abs] at ht
  have hh : ε/(4*r^2)*wedge z w^2 ≤ ε := by
    apply (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ ε/(4*r^2))).trans
    field_simp
    linarith
  exact ⟨sub_le_sub_left hh _,sub_le_self _ (by positivity)⟩

end QuantumLearning.Receiver.Grain.Population


end

end Papers.quantum_learning_and_measurement
