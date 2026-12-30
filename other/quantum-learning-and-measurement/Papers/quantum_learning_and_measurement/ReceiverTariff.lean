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

public import Papers.quantum_learning_and_measurement.ReceiverDesign

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A one-coordinate integer certificate for the protected response
-/

noncomputable section
namespace QuantumLearning.Receiver

open GuardedPhase

/-- `high` is given by `199*T ≤ 10000*w`. -/
def high (T w : ℕ) := 199*T ≤ 10000*w
instance (T w : ℕ) : Decidable (high T w) := by unfold high; infer_instance

/-- `charge` is given by `if high T w then 9801*T else 10000*(T-w)`. -/
def charge (T w : ℕ) := if high T w then 9801*T else 10000*(T-w)

/-- `quote` is given by `decide (0 < w) && if high T w then decide (x^2*T^2 ≤ J*w^2) else decide
(x^2*T^2*9801 ≤ J*199*w*(T-w))`. -/
def quote (T J x w : ℕ) : Bool :=
  decide (0 < w) && if high T w then decide (x^2*T^2 ≤ J*w^2)
    else decide (x^2*T^2*9801 ≤ J*199*w*(T-w))

/-- `mass` is given by `(w:ℝ)/T`. -/
def mass (T w : ℕ) : ℝ := (w:ℝ)/T

variable {T J x w : ℕ}

theorem mass_high (ht : 0 < T) :
    costRatio * (1 - mass T w) ≤ mass T w ↔ high T w := by
  have hp : 0 < (T:ℝ) := Nat.cast_pos.mpr ht
  have he : high T w ↔ 199*(T:ℝ) ≤ 10000*(w:ℝ) := by unfold high; norm_cast
  rw [he, costRatio, mass]
  field_simp
  constructor <;> intro h <;> linarith

theorem weight_lt (h : ¬high T w) : w < T := by unfold high at h; omega

theorem interior_eq (ht : 0 < T) (hw : ¬ high T w) :
    (cap costRatio (mass T w))^2 = 9801*(w:ℝ)/(199*(T-(w:ℝ))) := by
  have hp : 0 < (T:ℝ) := Nat.cast_pos.mpr ht
  have hd : (w:ℝ) < T := by exact_mod_cast weight_lt hw
  have hp' : mass T w < 1 := (div_lt_one hp).mpr hd
  rw [cap, ite_eq_right ((mass_high ht).not.mpr hw), Real.sq_sqrt]
  · rw [mass,costRatio]
    have hs := sub_pos.mpr hd
    field_simp
  · exact div_nonneg (div_nonneg (Nat.cast_nonneg _) hp.le)
      (mul_nonneg costRatio_pos.le (sub_nonneg.mpr hp'.le))

theorem tariff_eq (ht : 0 < T) (w : ℕ) :
    (1 + costRatio * cap costRatio (mass T w)^2)⁻¹ =
      (charge T w : ℝ)/(10000*(T:ℝ)) := by
  have hp : 0 < (T:ℝ) := Nat.cast_pos.mpr ht
  by_cases hw : high T w
  · rw [charge,ite_eq_left hw,cap,ite_eq_left ((mass_high ht).mpr hw),costRatio]
    push_cast
    field_simp
    ring
  · have hs : 0 < (T:ℝ)-w := sub_pos.mpr (by exact_mod_cast weight_lt hw)
    rw [charge, ite_eq_right hw, interior_eq ht hw, costRatio,Nat.cast_mul,
        Nat.cast_sub (weight_lt hw).le,Nat.cast_ofNat]
    have he : 1 + 199/9801 * (9801*(w:ℝ)/(199*(T-w))) = T/((T:ℝ)-w) := by
      field_simp
      ring
    rw [he,inv_div]
    field_simp

end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
