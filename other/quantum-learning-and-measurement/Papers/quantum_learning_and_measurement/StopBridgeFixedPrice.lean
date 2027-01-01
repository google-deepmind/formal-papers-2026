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

public import Papers.quantum_learning_and_measurement.StopBridgeHalfLength

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Finset
noncomputable section
namespace QuantumLearning.StopBridge.Prices
open StopTail StopHull

variable {n m k i j L : ℕ}
variable {B : Multiset ℕ} {a b : ℕ} {t : Tree} {q : ℕ → ℝ}

/-- `sharpStock` is given by `filled m (halfLength (m/2))`. -/
def sharpStock (m : ℕ) := filled m (halfLength (m/2))

lemma sharp_positive (hm : 2 ≤ m) : Positive (sharpStock m) :=
  filled_positive m (halfLength_pos (by omega))

lemma sharp_sum (m : ℕ) : (sharpStock m).sum = m := filled_sum _ _

lemma sharp_cap (hm : 2 ≤ m) : Cap (sharpStock m) (halfLength (m/2)) :=
  filled_cap m (halfLength_pos (by omega))

lemma sharp_energy (hm : 2 ≤ m) :
    energy (sharpStock m) ≤ ((m/2:ℕ):ℝ) * shifted (halfLength (m/2)) 0 + 3*((m/2:ℕ):ℝ) :=
  (filled_energy m _).trans (add_le_add le_rfl
    (by exact_mod_cast (by omega : m ≤ 3*(m/2))))

theorem sharp_ratio (hm : 2 ≤ m) (ht : Stock (sharpStock m) t) :
    Real.log m / 4 - 15/2 ≤ t.ratio := by
  have hn : 0 < m/2 := by omega
  have hp : 0 < energy (sharpStock m) :=
    (Nat.cast_pos.mpr (show 0 < (sharpStock m).sum by rw [sharp_sum]; omega)).trans_le (energy_ge _)
  let L := halfLength (m/2)
  have hs : √((m/2:ℕ):ℝ) * shifted L 0 - 2*√((m/2:ℕ):ℝ) ≤ √t.stopped := by
    refine le_trans ?_ (ht.inventory (sharp_cap hm)).1
    have hh : √((m/2:ℕ):ℝ) * shifted L 0 - L ≤ totalRoot L (sharpStock m) :=
      filled_root _ _
    linarith [show (L:ℝ) ≤ √((m/2:ℕ):ℝ) from halfLength_le _]
  rw [Tree.ratio,ht.fixed_cost]
  refine le_trans ?_ (ratio_lower_aux (Nat.cast_pos.mpr hn) hp t.nonneg (sharp_energy hm) hs)
  linarith [halfLength_log hm]

theorem fixed_lower (hm : 2 ≤ m) : Real.log m / 4 - 15/2 ≤ rho m := by
  obtain ⟨t,ht⟩ := (sharp_positive hm).tree
  exact (sharp_ratio hm ht).trans ((fixed_max m).2 ⟨_,t,sharp_sum m,ht,rfl⟩)

theorem fixed_sharp (hm : 2 ≤ m) : |rho m - Real.log m / 4| ≤ 15/2 := by
  exact abs_le.mpr ⟨by linarith [fixed_lower hm],by linarith [fixed_upper (show 0 < m by omega)]⟩

open Filter Asymptotics

theorem fixed_asymptotic :
    (fun m : ℕ => rho m - Real.log m / 4) =O[atTop] (fun _ => (1:ℝ)) := by
  apply Asymptotics.IsBigO.of_bound (15/2)
  filter_upwards [eventually_ge_atTop 2] with m hm
  simpa only [Real.norm_eq_abs,abs_one,mul_one] using fixed_sharp hm

end QuantumLearning.StopBridge.Prices
end

end Papers.quantum_learning_and_measurement
