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

public import Papers.quantum_learning_and_measurement.ResetBridgeFitAxes

@[expose] public section

namespace Papers.quantum_learning_and_measurement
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

namespace Fit

variable {Ω : Type} [Fintype Ω] {H : Ω → Mat n} {f : Ω → ℝ}
variable {h η ξ : ℝ}
variable {A B W : Mat n} {u v : ℂ}
lemma reach {a b c d x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : 0 ≤ η) (he' : η ≤ 1 / 8)
    (hu : a < b) (hd : d ≤ η / 2 * b)
    (hx : b - x ≤ 1 / 8 * (2 * a + b)) (hw : x - c ≤ d) :
    d ≤ η * (a+c) := by
  have h : d ≤ 1/16*b := hd.trans (mul_le_mul_of_nonneg_right (by linarith) hb)
  exact hd.trans (by nlinarith only [mul_nonneg he (show 0 ≤ a+c-b/2 by linarith)])

theorem extend (hv : traceless V) (hm : 0 < m) (hk : m ≤ 2 * k)
    (hx : proc V X) (hy : proc V Y) (hw : proc V W)
    (ha : m ≠ 1 → Coherent V k (1 / 8) X Y) (he : 0 ≤ η) (he' : η ≤ 1 / 8)
    (hfit : ∀ Z ∈ low V m Y, ‖z Z X - z Z W‖ ≤ η / 2 * (1 / (m : ℝ))) :
    Coherent V m η X W := by
  intro Z hz
  have hu : 0 ≤ 1 / (m:ℝ) := by positivity
  have hc : 0 ≤ loss Z W := hz.loss_nonneg hw
  by_cases h : Z ∈ low V m Y
  · exact (hfit Z h).trans (mul_le_mul (by linarith) (le_add_of_nonneg_right hc) hu he)
  obtain ⟨hne,hgt,_,_⟩ := outside hm hz h
  have hk' : 0 < k := by omega
  have hscale : 1 / (k:ℝ) ≤ 2 * (1 / (m:ℝ)) := by
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast hk
  apply reach (x := loss Z X) (b := loss Z Y) hu (hz.loss_nonneg hy) he he' hgt
    (extend_outside hv hm hx hy hw hfit hz h)
  · exact (loss_bound Z X Y).trans ((ha hne Z hz).trans (by linarith))
  rw [norm_sub_rev]
  exact loss_bound Z W X

end Fit
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
