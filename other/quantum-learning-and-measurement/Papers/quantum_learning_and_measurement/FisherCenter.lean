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

public import Papers.quantum_learning_and_measurement.FisherChange

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Centering on the identity in a possibly degenerate seminorm
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Metrology

variable {n k : Type} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
variable {F G H S X D : Mat n} {U W : Matrix n k ℂ} {V : Submodule ℝ (Mat n)}

theorem centered_discriminant {x y w c δ : ℝ} (hw : w ^ 2 ≤ δ ^ 2)
    (hs : ∀ t : ℝ, (x+t*w)^2 ≤ δ^2*(c+2*t*y+t^2)) :
    (x-w*y)^2 ≤ (δ^2-w^2)*c := by
  by_cases hz : δ = 0
  · subst δ
    have hw' : w = 0 := by nlinarith
    subst w
    simpa using hs 0
  have hd : ∀ t : ℝ, 0 ≤ (δ^2-w^2)*(t*t) + (2*(δ^2*y-x*w))*t + (δ^2*c-x^2) := by
    intro t
    linarith only [hs t]
  have he := discrim_le_zero hd
  unfold discrim at he
  apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero hz)
  linarith only [he, mul_nonneg (mul_nonneg (sq_nonneg δ) (sub_nonneg.mpr hw)) (sq_nonneg y)]

variable {B L : Mat k} {w δ : ℝ}

omit [DecidableEq k] in
theorem centered_pairing (B L h : Mat k) (w : ℝ) :
    rp (B-w • L) h = rp B h - w*rp L h := by
  simp [rp,Matrix.sub_mul,Matrix.smul_mul]

theorem centered_energy {h : Mat k} (hl : L.trace.re = 1) (t : ℝ) :
    rp L ((h+t • 1)*(h+t • 1)) = rp L (h*h)+2*t*rp L h + t^2 := by
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_one,
    Matrix.one_mul,rp_add,rp_smul,rp_one,hl]
  ring

omit [DecidableEq k] in
theorem centered_bound (hb : B.trace.re = w) (hl : L.trace.re = 1)
    (hs : ∀ h : Mat k, h.IsHermitian → rp B h ^ 2 ≤ δ^2*rp L (h*h)) :
    w^2 ≤ δ^2 ∧ ∀ h : Mat k, h.IsHermitian →
      rp (B-w • L) h ^ 2 ≤ (δ^2-w^2)*rp L (h*h) := by
  classical
  have hw : w^2 ≤ δ^2 := by
    simpa only [Matrix.one_mul,rp_one,hb,hl,mul_one] using hs _ Matrix.isHermitian_one
  refine ⟨hw,?_⟩
  intro h hh
  rw [centered_pairing]
  apply centered_discriminant hw
  intro t
  have he := hs _ (hh.add (Matrix.isHermitian_one.smul (IsSelfAdjoint.all t)))
  rwa [centered_energy hl,rp_add,rp_smul,rp_one,hb] at he

end Phase.Metrology


end

end Papers.quantum_learning_and_measurement
