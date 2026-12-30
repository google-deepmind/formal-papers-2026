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

public import Papers.quantum_learning_and_measurement.FisherDouble
public import Papers.quantum_learning_and_measurement.FisherWeights
public import Papers.quantum_learning_and_measurement.PhaseCurve

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Feasibility and exact curvature of the recovered phase
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Metrology

variable {n k : Type} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
variable {F G H S X D : Mat n} {U W : Matrix n k ℂ} {V : Submodule ℝ (Mat n)}

variable {m r q b s δ j : ℝ} {M : ℕ} {Z : Mat n}

/-- `attenuation` is given by `(1-3*(q/cq q)^2/20)^3`. -/
def attenuation (q : ℝ) : ℝ := (1-3*(q/cq q)^2/20)^3

theorem attenuation_pos (hq : q ∈ Set.Icc (0 : ℝ) 1) : 0 < attenuation q := by
  obtain ⟨h0,h1⟩ := ratio_unit hq
  have hp : 0 < 1-3*(q/cq q)^2/20 := by nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
  exact pow_pos hp _

theorem radius_cost (hd : 0 ≤ δ) :
    5/3 * radius δ = Real.sqrt (5/2)*δ := by
  have ht : 0 ≤ radius δ := Real.sqrt_nonneg _
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,radius_sq,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5/2)]
  ring

theorem allowance_cost (hm : 0 < m) (q : ℝ) :
    cq q * m * allowance m q = q*Real.sqrt m := by
  have hc : 0 < cq q := lt_of_lt_of_le zero_lt_one (cq_ge q)
  have ht : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  unfold allowance
  field_simp
  rw [Real.sq_sqrt hm.le,mul_comm m]

omit [DecidableEq n] in
theorem recovered_loss (hm : 0 < (M : ℝ))
    (hz : rp X Z = 1 - radius (allowance M q) ^ 2 / 2) :
    scaledLoss M X Z = 9/20*(q/cq q)^2 := by
  rw [scaledLoss,hz,radius_sq,allowance,div_pow,Real.sq_sqrt hm.le]
  field_simp
  ring

theorem recovered_score [Nonempty n] (hm : 0 < (M : ℝ)) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hv : traceless V) (hx : proc V X) (hc : cross V Z)
    (hz : rp X Z = 1 - radius (allowance M q) ^ 2 / 2) (D : Mat n) :
    M * (D*Z).trace.im * attenuation q ≤ R V M X D := by
  have hy := recovered_loss hm hz
  have hs : scaledLoss M X Z ≤ 1/2 := by
    rw [hy]
    obtain ⟨h0,h1⟩ := ratio_unit hq
    nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
  refine le_trans (le_of_eq ?_) (rScore_le_R hv hx D hc hs)
  rw [rScore,hy,attenuation]
  ring

end Phase.Metrology


end

end Papers.quantum_learning_and_measurement
