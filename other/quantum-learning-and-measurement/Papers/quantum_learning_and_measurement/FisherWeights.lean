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

public import Papers.quantum_learning_and_measurement.FisherCenter

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact mixture weights for the private Hellinger distance
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Metrology

variable {n k : Type} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
variable {F G H S X D : Mat n} {U W : Matrix n k ℂ} {V : Submodule ℝ (Mat n)}

variable {p t δ w : ℝ}

/-- Share of the common tester on one arm. -/
def reserve (p : ℝ) := 1 - 6/5*p

/-- `radius` is given by `Real.sqrt (9/10*δ^2)`. -/
def radius (δ : ℝ) := Real.sqrt (9/10*δ^2)

theorem radius_sq (δ : ℝ) : radius δ ^ 2 = 9/10*δ^2 :=
  Real.sq_sqrt (by positivity)

theorem reserve_nonneg (he : p + t = 1) (hw : (p - t) ^ 2 ≤ δ ^ 2) (hd : δ ^ 2 ≤ 1 / 3) :
    0 ≤ reserve p := by
  unfold reserve
  nlinarith [sq_nonneg (p-t-2/3)]

theorem reserve_sum (he : p + t = 1) : reserve p+reserve t = 4/5 := by
  unfold reserve
  linarith

theorem reserve_difference (p t : ℝ) : reserve p-reserve t = -(6/5)*(p-t) := by
  unfold reserve
  ring

theorem weight_root {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : d ≤ a + b) :
    d*(Real.sqrt a-Real.sqrt b)^2 ≤ (a-b)^2 := by
  have he : a-b = (Real.sqrt a-Real.sqrt b)*(Real.sqrt a+Real.sqrt b) := by
    nlinarith only [Real.sq_sqrt ha,Real.sq_sqrt hb]
  rw [he,mul_pow,mul_comm d]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [add_sq,Real.sq_sqrt ha,Real.sq_sqrt hb]
  linarith only [hd,show 0 ≤ 2*Real.sqrt a*Real.sqrt b by positivity]

theorem weight_error (he : p + t = 1) (hw : (p - t) ^ 2 ≤ δ ^ 2) (hd : δ ^ 2 ≤ 1 / 3) :
    (6/5)^2*(δ^2-(p-t)^2) ≤
      radius δ ^2 * (Real.sqrt (reserve p)+Real.sqrt (reserve t))^2 := by
  have hp := reserve_nonneg he hw hd
  have ht := reserve_nonneg (show t+p=1 by linarith) (show (t-p)^2 ≤ δ^2 by nlinarith) hd
  have hl : radius δ ^2 ≤ reserve p + reserve t := by
    rw [radius_sq,reserve_sum he]
    linarith
  have h1 := weight_root hp ht hl
  have h2 : (Real.sqrt (reserve p)+Real.sqrt (reserve t))^2 +
      (Real.sqrt (reserve p)-Real.sqrt (reserve t))^2 = 8/5 := by
    linarith only [Real.sq_sqrt hp,Real.sq_sqrt ht,reserve_sum he]
  rw [reserve_difference,radius_sq] at h1
  rw [radius_sq]
  linarith only [h1,congrArg (fun u => 9/10*δ^2*u) h2]

end Phase.Metrology


end

end Papers.quantum_learning_and_measurement
