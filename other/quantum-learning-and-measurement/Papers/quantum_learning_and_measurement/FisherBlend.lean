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

public import Papers.quantum_learning_and_measurement.FisherScore

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Combining the one-copy scale with the parity scale
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Metrology

variable {n k : Type} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
variable {F G H S X D : Mat n} {U W : Matrix n k ℂ} {V : Submodule ℝ (Mat n)}

variable {m q b s r e z x : ℝ}

theorem undo_hurdle (hm : 0 < m) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hb : hurdle m r b q ≤ allowance m q * s +
      5 / 6 * (e + 2 * s * radius (allowance m q))) :
    b ≤ (1+Real.sqrt (5/2))*q*(2*Real.sqrt m*s)+(5/3)*cq q*(m*e)+2*cq q*m*r := by
  have hc : 0 < cq q := lt_of_lt_of_le zero_lt_one (cq_ge q)
  rw [hurdle,sub_le_iff_le_add,div_le_iff₀ (by positivity)] at hb
  refine hb.trans (le_of_eq ?_)
  have h1 := radius_cost (allowance_nonneg m hq)
  have h2 := allowance_cost hm q
  linear_combination 2 * cq q*m*s*h1 + 2*(1+Real.sqrt (5/2))*s*h2

theorem blend_bound (hm : 0 < m) (hq : q ∈ Set.Icc (0 : ℝ) 1) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hb : hurdle m r b q ≤ allowance m q * s +
      5 / 6 * (e + 2 * s * radius (allowance m q)))
    (hz : m * e * attenuation q ≤ z) :
    b ≤ 547/100 * max (2*Real.sqrt m*s) z + 5*m*r := by
  have hp := attenuation_pos hq
  have hc : 0 < cq q := lt_of_lt_of_le zero_lt_one (cq_ge q)
  have hq' := hq.1
  let L := max (2*Real.sqrt m*s) z
  have h1 : 2*Real.sqrt m*s ≤ L := le_max_left _ _
  have h2 : m*e ≤ L / attenuation q := (le_div_iff₀ hp).mpr (hz.trans (le_max_right _ _))
  have hl : 0 ≤ L := le_trans (by positivity) h1
  have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (1+Real.sqrt (5/2))*q by positivity)
  have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 5/3*cq q by positivity)
  rw [← mul_div_assoc, mul_comm _ L, mul_div_assoc, mul_comm L] at h4
  have h5 : ((1+Real.sqrt (5/2))*q + 5/3*cq q/attenuation q)*L ≤ 547/100*L :=
    mul_le_mul_of_nonneg_right (coefficient_sum hq) hl
  change b ≤ 547/100*L+5*m*r
  linarith only [undo_hurdle hm hq hb,h3,h4,h5,
    mul_le_mul_of_nonneg_right (cq_le q) (mul_nonneg hm.le hr)]

end Phase.Metrology


end

end Papers.quantum_learning_and_measurement
