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

public import Papers.quantum_learning_and_measurement.ResetBridgeReuseScale

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Moving a phase design simultaneously in time and in block length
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


theorem phase_short (hv : traceless V) (hx : proc V X) (hy : proc V Y)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hm : 0 < m) (h : m ≤ b) :
    R V m (blend X Y t) (Y-X)^2 ≤ (m:ℝ) / (tau t * b) * R V b (mid X Y) (Y-X)^2 := by
  have hu := hx.blend hy ht.1.le ht.2.le
  have hd := hy.1.isHermitian.sub hx.1.isHermitian
  have hp := tau_pos ht
  have hh := R_transfer hv hu (hx.mid hy) hd hm h hp (tau_le _)
    (fun _ hz => hz.segment_loss hx hy t)
  have hs := pow_le_pow_left₀ (R_nonneg _ hv hu hd) hh 2
  rw [mul_pow,Real.sq_sqrt (by positivity)] at hs
  exact hs

theorem phase_segment (hv : traceless V) (hx : proc V X) (hy : proc V Y)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hm : 0 < m) (hb : 0 < b) :
    R V m (blend X Y t) (Y-X)^2 ≤
      charge b m * (R V b (mid X Y) (Y-X)^2 / b) / tau t := by
  have hp := tau_pos ht
  rcases le_total m b with h|h
  · rw [charge_short hb h]
    exact (phase_short hv hx hy ht hm h).trans_eq (by field_simp)
  have hu := hx.blend hy ht.1.le ht.2.le
  have hd := hy.1.isHermitian.sub hx.1.isHermitian
  have hh := pow_le_pow_left₀ (R_nonneg _ hv hu hd) (R_interpolation hv hu hd hb h).2 2
  rw [mul_pow] at hh
  rw [charge_long hb h]
  refine hh.trans ((mul_le_mul_of_nonneg_left (phase_short hv hx hy ht hb le_rfl)
    (sq_nonneg _)).trans_eq ?_)
  field_simp

theorem proxy_phase (hv : traceless V) (hx : proc V X) (hy : proc V Y)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hm : 0 < m) (hb : 0 < b) :
    R V m (blend X Y t) (Y-X)^2 ≤ charge b m * proxy V X Y b^2 / tau t := by
  rw [proxy_sq]
  exact (phase_segment hv hx hy ht hm hb).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (charge_nonneg b m)) (tau_pos ht).le)

end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
