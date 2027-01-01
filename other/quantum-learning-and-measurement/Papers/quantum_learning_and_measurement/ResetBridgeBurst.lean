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

public import Papers.quantum_learning_and_measurement.ResetBridgeSlots

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A common-duration block whose terminal overlap has the sharp weak-angle cost
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


open Finset ResetInventory StopTail
namespace Endpoint

variable {m : Menu} {s : Schedule} {γ : Angle}


/-- `burst` is given by `(γ.θ*s.H)^2 / s.pLast`. -/
def burst (s : Schedule) (γ : Angle) := (γ.θ*s.H)^2 / s.pLast

/-- `slope` is given by `1 - γ.θ^2/6`. -/
def slope (γ : Angle) := 1 - γ.θ^2/6

/-- `rate` is given by `slope γ ^ 2 * (1 - burst s γ)/2`. -/
def rate (s : Schedule) (γ : Angle) := slope γ ^ 2 * (1 - burst s γ)/2

/-- `ending` is given by `1 - rate s γ * burst s γ`. -/
def ending (s : Schedule) (γ : Angle) := 1 - rate s γ * burst s γ

/-- Fields of `Weak` for A common-duration block whose terminal overlap has the sharp weak-angle
cost: `pos`, `angle`, `bounded`. -/
structure Weak (s : Schedule) (γ : Angle) : Prop where
  /-- `Weak.pos` has type `0 < s.pLast`. -/
  pos : 0 < s.pLast
  /-- `Weak.angle` has type `γ.θ ≤ 1`. -/
  angle : γ.θ ≤ 1
  /-- `Weak.bounded` has type `burst s γ ≤ 1`. -/
  bounded : burst s γ ≤ 1

namespace Weak

variable (h : Weak s γ)
include h

lemma burst_nonneg : 0 ≤ burst s γ := div_nonneg (sq_nonneg _) h.pos.le

lemma slope_range : slope γ ∈ Set.Icc (0:ℝ) 1 := by
  have h₁ := pow_le_pow_left₀ γ.nonneg h.angle 2
  unfold slope
  exact ⟨by linarith,sub_le_self _ (by positivity)⟩

lemma rate_range : rate s γ ∈ Set.Icc (0:ℝ) 1 := by
  have hs := h.slope_range
  have hb := sub_nonneg.mpr h.bounded
  have h₁ := pow_le_pow_left₀ hs.1 hs.2 2
  have he := mul_le_mul h₁ (sub_le_self (1:ℝ) h.burst_nonneg) hb (by norm_num)
  unfold rate
  exact ⟨by positivity,by linarith⟩

lemma ending_range : ending s γ ∈ Set.Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr ((mul_le_of_le_one_right h.rate_range.1 h.bounded).trans h.rate_range.2),
    sub_le_self _ (mul_nonneg h.rate_range.1 h.burst_nonneg)⟩

lemma small {p S : ℝ} (hp : s.pLast ≤ p) (hs : S ∈ Set.Icc (0 : ℝ) (γ.θ * s.H)) :
    rate s γ * S^2 ≤ burst s γ * p := by
  calc
    _ ≤ S^2 := mul_le_of_le_one_left (sq_nonneg _) h.rate_range.2
    _ ≤ (γ.θ*s.H)^2 := pow_le_pow_left₀ hs.1 hs.2 2
    _ = burst s γ * s.pLast := (div_mul_cancel₀ _ h.pos.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hp h.burst_nonneg

lemma reserve {p S : ℝ} (hp : s.pLast ≤ p) (hs : S ∈ Set.Icc (0 : ℝ) (γ.θ * s.H)) :
    rate s γ * S^2 ≤ p :=
  (h.small hp hs).trans (mul_le_of_le_one_left (h.pos.le.trans hp) h.bounded)

lemma gain {p S : ℝ} (hp : s.pLast ≤ p) (hs : S ∈ Set.Icc (0 : ℝ) (γ.θ * s.H))
    (hs' : S + γ.θ * Real.sqrt p ∈ Set.Icc (0 : ℝ) (γ.θ * s.H))
    (hc : 0 ≤ p - rate s γ * S ^ 2) (hr : p - rate s γ * S ^ 2 ≤ p) :
    (Gram.common hc hr).cut γ ≤ p-rate s γ*(S+γ.θ*Real.sqrt p)^2 := by
  refine Gram.gain (a := rate s γ) (r := slope γ) h.rate_range.1
    (h.pos.le.trans hp) h.slope_range.1 γ.nonneg hc ?_ ?_
      (sub_nonneg.mpr (h.reserve hp hs'))
  · have hh := h.small hp hs
    have he : 2*rate s γ*p = slope γ^2*((1-burst s γ)*p) := by rw [rate];ring
    rw [he]
    exact mul_le_mul_of_nonneg_left (by linarith only [hh]) (sq_nonneg _)
  · exact le_trans (by unfold slope; ring_nf; exact le_rfl) (Real.sin_ge_sub_cube γ.nonneg)

omit h in
lemma ending_exp : ending s γ ≤ Real.exp (-(rate s γ * burst s γ)) := by
  rw [ending,sub_eq_add_neg,add_comm]
  exact Real.add_one_le_exp _

end Weak
end Endpoint
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
