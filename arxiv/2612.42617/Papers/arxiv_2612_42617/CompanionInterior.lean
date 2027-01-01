/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Hien Dang, Pratik Patil, and Alessandro Rinaldo, High-Dimensional Prediction with Covariate
Measurement Error: Minimax Rates and Spectral Instance Optimality (2026).
https://arxiv.org/abs/2612.42617v1 (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/).
Adapted from the authors' Lean companion at https://pratikpatil.io/lean/measurement-error/.
-/

public import Papers.arxiv_2612_42617.CompanionStieltjesRoot
public import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Tactic

/-! # Boundary value of the companion transform inside the bulk

The square root of `4z − (z+1−φ)²` is continuous near an interior real
point because its argument there is positive. This gives the branch approached
from the upper half-plane and its explicit, positive imaginary part.
-/

@[expose] public section

open Filter
open scoped Topology ComplexConjugate ComplexOrder

namespace Papers.arxiv_2612_42617

/-- The interior real-axis root with positive imaginary part. -/
noncomputable def companionBoundaryRoot (E φ : ℝ) : ℂ :=
  (-((E+1-φ : ℝ) : ℂ) + Complex.I * (Real.sqrt (4*E-(E+1-φ)^2) : ℂ)) /
    ((2*E : ℝ) : ℂ)

theorem companionBoundaryRoot_im (E φ : ℝ) :
    (companionBoundaryRoot E φ).im = Real.sqrt (4*E-(E+1-φ)^2)/(2*E) := by
  rw [companionBoundaryRoot, Complex.div_ofReal_im]
  simp

theorem companionBoundaryRoot_im_pos {E φ : ℝ} (hE : 0 < E) (hd : (E + 1 - φ) ^ 2 < 4 * E) :
    0 < (companionBoundaryRoot E φ).im := by
  rw [companionBoundaryRoot_im]
  exact div_pos (Real.sqrt_pos.2 (sub_pos.2 hd)) (by positivity)

/-- The interior of the Marchenko–Pastur interval is exactly where the
quadratic has two nonreal conjugate roots at a real spectral parameter. -/
theorem companion_bulk_discriminant {E φ : ℝ} (hφ : 0 < φ) :
    (E+1-φ)^2 < 4*E ↔ (1-Real.sqrt φ)^2 < E ∧ E < (1+Real.sqrt φ)^2 := by
  have hs := Real.sq_sqrt hφ.le
  have hs' := Real.sqrt_pos.2 hφ
  have hfac : 4*E-(E+1-φ)^2 = (E-(1-Real.sqrt φ)^2)*((1+Real.sqrt φ)^2-E) := by
    calc
      _ = 4*E-(E+1-(Real.sqrt φ)^2)^2 := by rw [hs]
      _ = _ := by ring
  rw [← sub_pos, hfac, mul_pos_iff]
  constructor
  · rintro (h|h)
    · exact ⟨sub_pos.mp h.1, sub_pos.mp h.2⟩
    · nlinarith [h.1, h.2]
  · rintro ⟨hl, hr⟩
    exact Or.inl ⟨sub_pos.mpr hl, sub_pos.mpr hr⟩

private noncomputable def localBranch (z : ℂ) (φ : ℝ) : ℂ :=
  (-(z+1-φ) + Complex.I * (4*z-(z+1-φ)^2).sqrt)/(2*z)

private noncomputable def secondBranch (z : ℂ) (φ : ℝ) : ℂ :=
  (-(z+1-φ) - Complex.I * (4*z-(z+1-φ)^2).sqrt)/(2*z)

private theorem local_branch_factor {z : ℂ} (hz : z ≠ 0) (φ : ℝ) (m : ℂ) :
    companionPolynomial z φ m = z*(m-localBranch z φ)*(m-secondBranch z φ) := by
  let b := z+1-(φ : ℂ)
  let D := 4*z-b^2
  have hs : D.sqrt^2 = D := Complex.cpow_nat_inv_pow _ (by decide : (2 : ℕ) ≠ 0)
  have hsq : (Complex.I*D.sqrt)^2 = b^2-4*z := by rw [mul_pow, Complex.I_sq, hs]; dsimp [D]; ring
  change z*m^2+b*m+1 = z*(m-(-b+Complex.I*D.sqrt)/(2*z))*(m-(-b-Complex.I*D.sqrt)/(2*z))
  calc
    _ = ((2*z*m+b)^2-(Complex.I*D.sqrt)^2)/(4*z) := by rw [hsq]; field_simp; ring
    _ = _ := by field_simp; ring

private theorem branch_values_at_real {E φ : ℝ} (hd : (E + 1 - φ) ^ 2 < 4 * E) :
    localBranch (E : ℂ) φ = companionBoundaryRoot E φ ∧
    secondBranch (E : ℂ) φ = conj (companionBoundaryRoot E φ) := by
  let D := 4*E-(E+1-φ)^2
  have hD : (4*(E : ℂ)-((E : ℂ)+1-φ)^2) = (D : ℂ) := by dsimp [D]; push_cast; ring
  have hs : (D : ℂ).sqrt = (Real.sqrt D : ℂ) := by
    have hnon : 0 ≤ D := (sub_pos.2 hd).le
    rw [Complex.sqrt_of_nonneg (by exact_mod_cast hnon : (0 : ℂ) ≤ (D : ℂ))]
    simp
  simp only [localBranch, secondBranch, hD, hs, companionBoundaryRoot, map_div₀, map_neg,
    map_mul, map_add, Complex.conj_I, Complex.conj_ofReal]
  dsimp [D]
  push_cast
  constructor <;> ring

/-- At an interior real energy the two zeros are the explicit upper root and
its conjugate. -/
theorem companionPolynomial_boundary_factor {E φ : ℝ} (hE : 0 < E) (hd : (E + 1 - φ) ^ 2 < 4 * E)
    (m : ℂ) :
    companionPolynomial (E : ℂ) φ m =
      E * (m-companionBoundaryRoot E φ) * (m-conj (companionBoundaryRoot E φ)) := by
  rw [local_branch_factor (by exact_mod_cast hE.ne'), (branch_values_at_real hd).1,
    (branch_values_at_real hd).2]

private theorem continuousAt_localBranch {E φ : ℝ} (hE : 0 < E) (hd : (E + 1 - φ) ^ 2 < 4 * E) :
    ContinuousAt (fun z : ℂ => localBranch z φ) (E : ℂ) := by
  let D := fun z : ℂ => 4*z-(z+1-(φ : ℂ))^2
  have hD : ContinuousAt D (E : ℂ) := by dsimp [D]; fun_prop
  have hreal : D (E : ℂ) = ((4*E-(E+1-φ)^2 : ℝ) : ℂ) := by dsimp [D]; push_cast; ring
  have hs : ContinuousAt (fun z => (D z).sqrt) (E : ℂ) :=
    (Complex.continuousAt_sqrt (Or.inl (by rw [hreal, Complex.ofReal_re]; linarith))).comp hD
  change ContinuousAt (fun z : ℂ => (-(z+1-φ)+Complex.I*(D z).sqrt)/(2*z)) (E : ℂ)
  apply ContinuousAt.div
  · fun_prop
  · fun_prop
  · exact mul_ne_zero (by norm_num) (by exact_mod_cast hE.ne')

/-- As the imaginary part tends to zero from above, the Stieltjes root at
an interior energy tends to its explicit boundary value. -/
theorem companionStieltjesRoot_tendsto_boundary {E φ : ℝ}
    (hE : 0 < E) (hφ : 0 < φ) (hd : (E + 1 - φ) ^ 2 < 4 * E) :
    Tendsto (fun η : ℝ => companionStieltjesRoot (Complex.mk E η) φ)
      (𝓝[>] 0) (𝓝 (companionBoundaryRoot E φ)) := by
  have hc : ContinuousAt (fun η : ℝ => Complex.mk E η) 0 := by
    simp only [Complex.mk_eq_add_mul_I]
    fun_prop
  have hlim : Tendsto (fun η : ℝ => localBranch (Complex.mk E η) φ)
      (𝓝[>] 0) (𝓝 (companionBoundaryRoot E φ)) := by
    rw [← (branch_values_at_real hd).1]
    exact (continuousAt_localBranch hE hd).tendsto.comp (hc.tendsto.mono_left nhdsWithin_le_nhds)
  have hupper := (Complex.continuous_im.continuousAt.tendsto.comp hlim).eventually_const_lt
    (companionBoundaryRoot_im_pos hE hd)
  apply hlim.congr'
  filter_upwards [hupper, self_mem_nhdsWithin] with η hu hη
  change 0 < η at hη
  have hz : 0 < (Complex.mk E η).im := hη
  have hne : Complex.mk E η ≠ 0 := by intro h; rw [h] at hz; exact lt_irrefl _ hz
  apply (existsUnique_companion_upper_root hz hφ).unique _ (companionStieltjesRoot_spec hz hφ)
  exact ⟨hu, by rw [local_branch_factor hne]; simp⟩

end Papers.arxiv_2612_42617
