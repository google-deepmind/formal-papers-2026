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

public import Papers.quantum_learning_and_measurement.StopBridgeBiasRate

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Real Finset Filter MeasureTheory
open scoped Topology
noncomputable section
namespace QuantumLearning.StopBridge.Circle

variable {Ω ι : Type} [Fintype Ω] [Fintype ι]
  {P : Ω → ℝ → ℝ} {g : Ω → ℝ} {J a b x y t θ : ℝ} {m k n L : ℕ}

open Prices StopTail
variable {p : Ω → ℝ} {q : ι → ℝ} {f : Ω → ℝ} {B : Multiset ℕ}
  {flex : Bool} {ε : ℝ}

open ResetInventory
variable {s : Schedule}


theorem Guarantees.weaken {d : ℝ → ℝ} (h : Guarantees d flex B a) (hab : a ≤ b) :
    Guarantees d flex B b := by
  rcases h with ⟨Ω,inst,P,g,hp,hb⟩ | ⟨μ,hm,hb⟩
  · exact .inl ⟨Ω,inst,P,g,hp,fun θ => (hb θ).trans hab⟩
  exact .inr ⟨μ,hm,fun θ => (hb θ).trans hab⟩

namespace Stage
variable (h : Stage m s) {d : ℝ → ℝ}
include h

theorem declared_guarantee (hd : Loss d) (flex : Bool) :
    Guarantees d flex (full m s) (1/energy (remaining m s) + penalty m) := by
  have hp := h.residual
  have hb : 0 ≤ 1/energy (remaining m s) + miss m :=
    add_nonneg (by positivity) (miss_nonneg _)
  have hc := h.withPilot (B := remaining m s) hd hb (Fixed.law (remaining m s))
    (Fixed.report (remaining m s)) (Fixed.feasible (remaining_pos _ _) flex)
    (fun a θ hθ => (Fixed.conditional hp h.rest_limit hd a θ).trans
      (add_le_add_right (h.fixed_charge hθ) _))
  rw [← h.decompose] at hc
  refine hc.weaken ?_
  rw [penalty,mul_add]
  have he : 0 ≤ tailBound m := (Real.exp_pos _).le
  linarith only [mul_nonneg (sq_nonneg π) he]

theorem information_lower (hd : Loss d) (ht : Continuous d) (flex : Bool) :
    1 / (1 + rate flex (length m) * W m s) ≤ minimax d flex (full m s) := by
  rw [← full_energy]
  exact (h.declared_guarantee hd flex).minimax_bound hd ht h.full_limit

theorem declared_risk (hd : Loss d) (ht : Continuous d) :
    1/(1+(W m s:ℝ)) ≤ minimax d false (full m s) ∧
      minimax d false (full m s) ≤ 1 / ((W m s:ℝ) - singles m) + penalty m := by
  constructor
  · simpa only [rate,Bool.false_eq_true,ite_false,one_mul] using h.information_lower hd ht false
  rw [← h.rest_energy]
  exact (h.declared_guarantee hd false).le hd ht

theorem flexible_lower (hd : Loss d) (ht : Continuous d) :
    1 / (1 + (1 + Real.log m / 4) * W m s) ≤ minimax d true (full m s) := by
  refine le_trans ?_ (h.information_lower hd ht true)
  apply one_div_le_one_div_of_le
  · exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg (rate_nonneg _ _) (Nat.cast_nonneg _))
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  have hh := Real.log_le_log (Nat.cast_pos.mpr h.L_pos) (show (length m : ℝ) ≤ Real.sqrt m from
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (by linarith [h.logs] :
      1 ≤ Real.log m) (n := 6))).trans h.width_bound)
  rw [Real.log_sqrt h.real_pos.le] at hh
  change shifted (length m) 0 ≤ _
  linarith only [hh,shifted_zero_upper (length m)]

end Stage
end QuantumLearning.StopBridge.Circle
end

end Papers.quantum_learning_and_measurement
