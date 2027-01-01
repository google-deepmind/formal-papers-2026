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

public import Papers.quantum_learning_and_measurement.FisherSaddle

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The private imbalance bound forced by arbitrarily large gauges
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Metrology

variable {n k : Type} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
variable {F G H S X D : Mat n} {U W : Matrix n k ℂ} {V : Submodule ℝ (Mat n)}

variable {δ b : ℝ} {h : Mat k}

theorem recession_bound {x y : ℝ} (h : ∀ t : ℝ, 0 ≤ t → t*x ≤ y) : x ≤ 0 := by
  by_contra! hx
  have hs := h ((|y|+1)/x) (by positivity)
  rw [div_mul_cancel₀ _ hx.ne'] at hs
  linarith [le_abs_self y]

omit [DecidableEq n] [DecidableEq k] in
theorem twist_stretch (hf : F.PosSemidef) (U W : Matrix n k ℂ)
    (h : Mat k) {t : ℝ} (ht : 0 ≤ t) :
    amp F (twist U W (t • h)) ≤ amp F W + t*amp F (U*h) := by
  rw [twist,Matrix.mul_smul]
  apply (amp_triangle hf W _).trans
  rw [amp_I,amp_scale hf _ ht]

omit [DecidableEq n] [DecidableEq k] in
theorem stretched_upper (hf : H.PosSemidef) (hd : 0 ≤ δ)
    (hb : ∀ g : Mat k, g.IsHermitian → b ≤ fit U W δ (H,S) g)
    (hh : h.IsHermitian) :
    rp (privateState U S) h ≤ δ * amp H (U*h) := by
  apply sub_nonpos.mp
  apply recession_bound (y := δ*amp H W+tag U W S-b)
  intro t ht
  have h1 := hb _ (hh.smul (IsSelfAdjoint.all t))
  rw [fit,twist_tag U W (hh.smul (IsSelfAdjoint.all t)),rp_smul] at h1
  linarith only [h1,mul_le_mul_of_nonneg_left (twist_stretch hf U W h ht) hd]

omit [DecidableEq n] [DecidableEq k] in
theorem private_energy (U : Matrix n k ℂ) (F : Mat n) (hh : h.IsHermitian) :
    ampSq F (U*h) = rp (privateState U F) (h*h) := by
  rw [ampSq_re,conjTranspose_mul,hh.eq,privateState,rp,← Matrix.mul_assoc (Uᴴ*F*U),
    trace_mul_cycle (Uᴴ*F*U) h h]
  simp only [Matrix.mul_assoc]

omit [DecidableEq n] [DecidableEq k] in
theorem private_bound (hf : H.PosSemidef) (hd : 0 ≤ δ)
    (hb : ∀ g : Mat k, g.IsHermitian → b ≤ fit U W δ (H,S) g)
    (hh : h.IsHermitian) :
    rp (privateState U S) h ^ 2 ≤ δ^2 * rp (privateState U H) (h*h) := by
  have hs := stretched_upper hf hd hb hh
  have ht := stretched_upper hf hd hb hh.neg
  have he : amp H (U * -h) = amp H (U*h) := by
    simp [amp,ampSq]
  rw [he,show rp (privateState U S) (-h) = -rp (privateState U S) h by simp [rp]] at ht
  rw [← private_energy U H hh,← amp_sq hf,← mul_pow]
  exact sq_le_sq' (neg_le.mp ht) hs

end Phase.Metrology


end

end Papers.quantum_learning_and_measurement
