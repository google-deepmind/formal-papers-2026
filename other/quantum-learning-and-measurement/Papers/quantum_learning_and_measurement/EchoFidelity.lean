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

public import Papers.quantum_learning_and_measurement.UnitaryPureSpace

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Fourth-order infidelity with a fixed nominal reset
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.UnitaryMemory



open scoped InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- After the success operation, output the fixed nominal state in
every failure. This expression is the overlap with the pure target. -/
def resetFidelity (T S A : E) : ℝ :=
  ‖⟪T,S⟫_ℂ‖^2 + (1-‖S‖^2)*‖⟪T,A⟫_ℂ‖^2

theorem orthogonal_deficit {T : E} (ht : ‖T‖ = 1) (S : E) :
    ‖S‖^2 - ‖⟪T,S⟫_ℂ‖^2 ≤ ‖S-T‖^2 := by
  rw [norm_sub_rev,norm_sub_sq (𝕜:=ℂ),ht,RCLike.re_to_complex,Complex.sq_norm,
    Complex.normSq_apply]
  nlinarith [sq_nonneg ((⟪T,S⟫_ℂ).re - 1),sq_nonneg (⟪T,S⟫_ℂ).im]

theorem echo_overlap {T S A : E} {b x : ℝ} (ht : ‖T‖ = 1) (ha : ‖A‖ = 1)
    (hs : ‖S‖ ≤ 1) (hb : ‖S - T‖ ≤ b) (hx : ‖A - T‖ ≤ x)
    (hp : 1 - ‖S‖ ^ 2 ≤ x ^ 2) :
    1 - resetFidelity T S A ≤ b^2 + x^4 := by
  have hn : 0 ≤ 1-‖S‖^2 := by nlinarith [norm_nonneg S]
  have hu : ‖S‖^2 - ‖⟪T,S⟫_ℂ‖^2 ≤ b^2 :=
    (orthogonal_deficit ht S).trans (pow_le_pow_left₀ (norm_nonneg _) hb 2)
  have hv := (orthogonal_deficit ht A).trans (pow_le_pow_left₀ (norm_nonneg _) hx 2)
  rw [ha,one_pow] at hv
  have hw := (mul_le_mul_of_nonneg_left hv hn).trans (mul_le_mul_of_nonneg_right hp (sq_nonneg _))
  unfold resetFidelity
  nlinarith only [hu,hw]

theorem resetFidelity_nonneg {T S A : E} (hs : ‖S‖ ≤ 1) :
    0 ≤ resetFidelity T S A := by
  exact add_nonneg (sq_nonneg _) (mul_nonneg (by nlinarith [norm_nonneg S]) (sq_nonneg _))

theorem repeat_deficit {f e : ℝ} (hf : 0 ≤ f) (he : 1 - f ≤ e) (n : ℕ) :
    1 - f^n ≤ (n:ℝ) * e := by
  have hh := one_add_mul_le_pow (a := f-1) (by linarith) n
  rw [add_sub_cancel] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) n)]

end Phase.UnitaryMemory


end

end Papers.quantum_learning_and_measurement
