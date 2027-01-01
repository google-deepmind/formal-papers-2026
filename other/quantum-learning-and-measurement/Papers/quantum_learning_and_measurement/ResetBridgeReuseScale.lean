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

public import Papers.quantum_learning_and_measurement.ResetBridgeOptimalInfo
public import Papers.quantum_learning_and_measurement.ResetBridgeCombPOVM

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The midpoint information proxy and the charge for a future block
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Reuse
open QuantumLearning.StopBridge

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y D C Z : Mat n}
variable {t w : ℝ} {m k b : ℕ}


/-- `tau` is given by `2 * min t (1-t)`. -/
def tau (t : ℝ) := 2 * min t (1-t)
/-- `charge` is given by `(m:ℝ) * max 1 ((m:ℝ)/b)`. -/
def charge (b m : ℕ) := (m:ℝ) * max 1 ((m:ℝ)/b)
/-- `weight` is given by `Declared.cost (charge b) l`. -/
def weight (b : ℕ) (l : List ℕ) := Declared.cost (charge b) l
/-- `proxySq` is given by `max (jOne V (mid X Y) (Y-X)) (R V b (mid X Y) (Y-X) ^ 2 / (b:ℝ))`. -/
def proxySq (V : Submodule ℝ (Mat n)) (X Y : Mat n) (b : ℕ) :=
  max (jOne V (mid X Y) (Y-X)) (R V b (mid X Y) (Y-X) ^ 2 / (b:ℝ))
/-- `proxy` is given by `√(proxySq V X Y b)`. -/
def proxy (V : Submodule ℝ (Mat n)) (X Y : Mat n) (b : ℕ) := √(proxySq V X Y b)

lemma tau_pos (ht : t ∈ Set.Ioo (0 : ℝ) 1) : 0 < tau t :=
  mul_pos (by norm_num) (lt_min ht.1 (sub_pos.mpr ht.2))

lemma tau_le (t : ℝ) : tau t ≤ 1 := by
  unfold tau
  linarith only [min_le_left t (1-t),min_le_right t (1-t)]

lemma charge_le (b m : ℕ) : (m:ℝ) ≤ charge b m :=
  le_mul_of_one_le_right (Nat.cast_nonneg _) (le_max_left _ _)

lemma charge_nonneg (b m : ℕ) : 0 ≤ charge b m := (Nat.cast_nonneg _).trans (charge_le b m)

lemma charge_short (hb : 0 < b) (hm : m ≤ b) : charge b m = m := by
  rw [charge,max_eq_left ((div_le_one (by positivity : 0 < (b:ℝ))).mpr
    (Nat.cast_le.mpr hm)),mul_one]

lemma charge_long (hb : 0 < b) (hm : b ≤ m) : charge b m = (m:ℝ)^2/b := by
  rw [charge,max_eq_right ((one_le_div (by positivity : 0 < (b:ℝ))).mpr
    (Nat.cast_le.mpr hm)),← mul_div_assoc,sq]

lemma weight_ge (b : ℕ) (l : List ℕ) : (l.sum:ℝ) ≤ weight b l := by
  induction l with
  | nil => simp [weight,Declared.cost]
  | cons i l ih =>
    rw [List.sum_cons,Nat.cast_add]
    exact add_le_add (charge_le b i) ih

lemma weight_nonneg (b : ℕ) (l : List ℕ) : 0 ≤ weight b l :=
  (Nat.cast_nonneg _).trans (weight_ge b l)

omit [Nonempty n] in
lemma proxy_nonneg (V : Submodule ℝ (Mat n)) (X Y : Mat n) (b : ℕ) :
    0 ≤ proxy V X Y b := Real.sqrt_nonneg _

omit [Nonempty n] in
lemma proxy_sq (V : Submodule ℝ (Mat n)) (X Y : Mat n) (b : ℕ) :
    proxy V X Y b ^ 2 = proxySq V X Y b :=
  Real.sq_sqrt ((div_nonneg (sq_nonneg _) (Nat.cast_nonneg b)).trans (le_max_right _ _))

end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
