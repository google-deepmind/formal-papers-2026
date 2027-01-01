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

public import Papers.quantum_learning_and_measurement.LearnBridgeDyadicIteration

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A Hilbert-valued ordered covariance test at every integer frequency exponent
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {a b c : ℝ} {I J : Set ℝ} {f g : ℝ → E}

open Bessel
namespace Dual

variable {p : ℕ} {d u r : ℝ} {q : ℤ → ℂ}
variable {F : ℝ → ℂ} {M : ℝ}
variable {θ : ℝ}
variable [CompleteSpace E]

/-- `constant` is given by `18 * factor p`. -/
def constant (p : ℕ) := 18 * factor p

theorem constant_pos (hp : 1 ≤ p) : 0 < constant p :=
  mul_pos (by norm_num) (factor_pos hp)

theorem Data.bound (h : Data F f g p d M) :
    cost F f g (triangle 0 1) ≤ constant p * d := by
  obtain ⟨q,hF,-⟩ := h.series
  have hθ := shrink_pow h.hp
  have h₁ := h.triangle_price (shrink_pos p) (x := 0) (y := 1/2)
    le_rfl (by norm_num) (by rw [hθ,sub_zero]) hθ.le
  have h₂ := h.triangle_price (shrink_pos p) (x := 1/2) (y := 1)
    (by norm_num) le_rfl (by rw [hθ]; norm_num) hθ.le
  have h₃ := h.corner_price (shrink_pos p) hθ.le
  rw [hθ] at h₁ h₂ h₃
  rw [corner,show 1-(1/2:ℝ) = 1/2 by norm_num] at h₃
  refine (triangle_split hF h.hf h.hg le_rfl le_rfl (l := 1/2)
    ⟨by norm_num,by norm_num⟩).trans ((add_le_add (add_le_add h₁ h₂) h₃).trans ?_)
  have h₄ := mul_le_of_le_one_right (mul_nonneg (factor_pos h.hp).le h.hd.le)
    (shrink_lt h.hp).le
  unfold constant
  linarith

theorem ordered (hF : Expansion F q M) (hp : 1 ≤ p) (hd : 0 ≤ d) (hq : Price p d q)
    (hf : Test time f 1) (hg : Test time g 1) :
    ‖∫ z in triangle 0 1, F (z.1-z.2) * inner ℂ (f z.1) (g z.2)‖ ≤ constant p * d := by
  have hlim : Tendsto (fun x : ℝ => constant p * x) (𝓝[>] d) (𝓝 (constant p * d)) :=
    (continuous_const.mul continuous_id).continuousWithinAt
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hdx : d < x := hx
  exact Data.bound (M := M) ⟨hp,hd.trans_lt hdx,hf,hg,
    q,hF,fun s => (hq s).trans (pow_le_pow_left₀ hd hdx.le p)⟩


end Dual
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
