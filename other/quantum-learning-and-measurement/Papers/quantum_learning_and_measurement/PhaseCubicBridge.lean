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

public import Papers.quantum_learning_and_measurement.PhaseParityBlock

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Binary regularization and the metrological slope

For the same maximizing block, the powered coherence has derivative of
modulus at least the cubic objective, including length one.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase

variable {n : Type*} [Fintype n] {X X₀ X₁ Y D Z : Mat n} {m : ℕ} {η : ℝ}

/-- The modulus of the derivative of the powered coherence at one block. -/
def sScore (m : ℕ) (X D Z : Mat n) : ℝ :=
  m * ‖(X*Z).trace‖^(m-1) * ‖(D*Z).trace‖

lemma continuous_sScore (m : ℕ) (X D : Mat n) : Continuous (sScore m X D) :=
  (continuous_const.mul ((continuous_trace_mul X).norm.pow (m-1))).mul (continuous_trace_mul D).norm

variable [DecidableEq n] {V : Submodule ℝ (Mat n)}

/-- The unrestricted parity slope program. -/
def S (V : Submodule ℝ (Mat n)) (m : ℕ) (X D : Mat n) : ℝ :=
  sSup (sScore m X D '' {Z | cross V Z})

lemma cubic_le_visibility (hm : 1 ≤ m) (hx : proc V X) (hz : cross V Z)
    (hy : scaledLoss m X Z ≤ 1 / 2) :
    (1-scaledLoss m X Z/3)^3 ≤ ‖(X*Z).trace‖^(m-1) := by
  exact (cubic_le_exp hy).trans
    (QuantumLearning.Phase.visibility m hm _ _ (hz.scaledLoss_nonneg m hx) (by linarith)
      (norm_nonneg _) (mul_le_mul_of_nonneg_left (sub_le_sub_left (Complex.re_le_norm _) _)
        (Nat.cast_nonneg _)))

theorem rScore_le_sScore (hm : 1 ≤ m) (hx : proc V X) (hz : cross V Z)
    (hy : scaledLoss m X Z ≤ 1 / 2) (D : Mat n) : rScore m X D Z ≤ sScore m X D Z :=
  mul_le_mul_of_nonneg (mul_le_mul_of_nonneg_left (cubic_le_visibility hm hx hz hy)
    (Nat.cast_nonneg _)) ((le_abs_self _).trans (Complex.abs_im_le_norm _))
      (mul_nonneg (Nat.cast_nonneg _) (weight_nonneg hy)) (norm_nonneg _)

omit [DecidableEq n] in
lemma powered_derivative {f : ℝ → Mat n} {t : ℝ} (hd : HasDerivAt f D t)
    (m : ℕ) (Z : Mat n) :
    HasDerivAt (fun x => (f x * Z).trace^m) ((m:ℂ)*(f t * Z).trace^(m-1)*(D*Z).trace) t := by
  classical
  have ht : HasDerivAt (fun x => (f x * Z).trace) (D*Z).trace t :=
    (traceLinearMap n ℝ ℂ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hd.mul_const Z)
  exact ht.fun_pow m

omit [DecidableEq n] in
/-- The readout angle attains the derivative of the signed mean. -/
theorem slope_axis {f : ℝ → Mat n} {t : ℝ} (hd : HasDerivAt f D t) (m : ℕ) (Z : Mat n) :
    ∃ u : ℂ, u * conj u = 1 ∧
      HasDerivAt (fun x => (u * (f x * Z).trace^m).re) (sScore m (f t) D Z) t := by
  classical
  obtain ⟨u,hu,he⟩ := align ((m:ℂ)*(f t * Z).trace^(m-1)*(D*Z).trace)
  have h := (powered_derivative hd m Z).const_mul u
  rw [he, norm_mul, norm_mul, Complex.norm_natCast, norm_pow] at h
  exact ⟨u,hu,Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h⟩

variable [Nonempty n]

theorem S_greatest (hv : traceless V) (m : ℕ) (X D : Mat n) :
    IsGreatest (sScore m X D '' {Z | cross V Z}) (S V m X D) :=
  cross_attains hv (continuous_sScore m X D).continuousOn

theorem S_attained (hv : traceless V) (m : ℕ) (X D : Mat n) :
    ∃ Z, cross V Z ∧ sScore m X D Z = S V m X D := (S_greatest hv m X D).1

theorem R_le_S (hv : traceless V) (hm : 1 ≤ m) (hx : proc V X) (D : Mat n) :
    R V m X D ≤ S V m X D := by
  obtain ⟨Z,hz,hy,he⟩ := R_attained m hv hx D
  rw [← he]
  exact (rScore_le_sScore hm hx hz hy D).trans ((S_greatest hv m X D).2 ⟨Z,hz,rfl⟩)

/-- A common deterministic background of weight 1-η contracts the binary
score by at least the square-root factor. -/
theorem R_pair_mixture (m : ℕ) (hv : traceless V)
    (h₀ : proc V X₀) (h₁ : proc V X₁) (hy : proc V Y) (hη : 0 ≤ η) (hη' : η ≤ 1) :
    R V m (mid (blend Y X₀ η) (blend Y X₁ η)) (blend Y X₁ η - blend Y X₀ η) ≤
      Real.sqrt η * R V m (mid X₀ X₁) (X₁-X₀) ∧
    R V m (mid (blend Y X₀ η) (blend Y X₁ η)) (blend Y X₁ η - blend Y X₀ η) ≤
      R V m (mid X₀ X₁) (X₁-X₀) := by
  have hd := h₁.1.isHermitian.sub h₀.1.isHermitian
  have hc := h₀.mid h₁
  have hs := R_mixture m hv hc hy hd hη hη'
  rw [show mid (blend Y X₀ η) (blend Y X₁ η) = blend Y (mid X₀ X₁) η by
    unfold mid blend; module,
    show blend Y X₁ η - blend Y X₀ η = η • (X₁-X₀) by unfold blend; module]
  exact ⟨hs,hs.trans (mul_le_of_le_one_left (R_nonneg m hv hc hd) (Real.sqrt_le_one.mpr hη'))⟩


end Phase
end

end Papers.quantum_learning_and_measurement
