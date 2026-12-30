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

public import Papers.quantum_learning_and_measurement.ReceiverLimitDot

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# An angular bound uniform in the nominal fit
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust


variable {δ : ℝ} {w : Fit} {p : Pulse} {t : Tick}
variable {ps : List Pulse} {xs : List (List Pulse)} {r : Row} {rs : List Row}

theorem projection_low (hw : Window storeFit.center storedRadius w)
    (h : t.small = true) (hn : t.near = true) :
    99999/100000 ≤
      (t.x.along w).x*(orient t h).x + (t.x.along w).y*(orient t h).y := by
  have hp := dot_lower h hn
  have hd := (abs_le.mp ((orient t h).increment t.x hw)).1
  have he : 99999/100000 * (t.d + (pad:ℝ)) ≤ (orient t h).rate t.x (probe w) := by
    linarith only [hp,hd]
  have hs : 0 < t.x.length w := by
    have hb := (le_abs_self _).trans ((orient t h).maximum t.x w)
    exact lt_of_lt_of_le (by unfold pad; positivity) (he.trans hb)
  simp only [Tick.near,Bool.and_eq_true,decide_eq_true_eq] at hn
  have hh : t.x.length storeFit.center ≤ (t.d:ℝ) := by
    apply le_of_sq_le_sq _ (Nat.cast_nonneg _)
    rw [central_length]
    exact_mod_cast hn.1.2
  have hk : (pad:ℝ) = 2*storedRadius+1 := by unfold pad; push_cast; rfl
  have hx : t.x.length w ≤ t.d+(pad:ℝ) := by
    linarith only [hh,hk,t.x.increment hw]
  apply le_of_mul_le_mul_left _ hs
  rw [mul_comm (t.x.along w).x,mul_comm (t.x.along w).y,direction_identity]
  linarith only [he,hx]

theorem signed_charge (hw : Window storeFit.center storedRadius w)
    (hd : 0 ≤ δ) (ht : t.valid = true) :
    correction (t.x.along w) (t.change δ) ≤ allowance δ * ((t.cost:ℝ)/100000) := by
  rw [Tick.valid,Bool.and_eq_true,Bool.or_eq_true] at ht
  have hh := allowance_nonneg hd
  rw [along_change ht.1,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hh
  by_cases hu : t.up = true
  · simp only [Tick.pm,Tick.cost,hu,ite_true,Int.cast_one,one_mul,Int.cast_ofNat]
    exact (projection_high ht.1 w).trans_eq (by norm_num)
  · norm_num [Tick.pm,Tick.cost,hu]
    linarith only [projection_low hw ht.1 (ht.2.resolve_left hu)]

end QuantumLearning.Receiver.Robust


end

end Papers.quantum_learning_and_measurement
