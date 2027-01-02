/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! # Mean square of an average of dependent residuals -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open MeasureTheory Real

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem abs_integral_product_le {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P)
    {A B : ℝ} (hA : (∫ ω, (f ω)^2 ∂P) ≤ A) (hB : (∫ ω, (g ω)^2 ∂P) ≤ B) :
    |(∫ ω, f ω * g ω ∂P)| ≤ √A * √B := by
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := P) (f := f) (g := g)
    Real.HolderConjugate.two_two (by simpa using hf) (by simpa using hg)
  calc
    |(∫ ω, f ω * g ω ∂P)| ≤ ∫ ω, ‖f ω * g ω‖ ∂P := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := P) (fun ω ↦ f ω * g ω)
    _ ≤ √(∫ ω, (f ω)^2 ∂P) * √(∫ ω, (g ω)^2 ∂P) := by
      simpa only [norm_mul, Real.rpow_two, Real.norm_eq_abs, sq_abs, Real.sqrt_eq_rpow] using h
    _ ≤ _ := mul_le_mul (sqrt_le_sqrt hA) (sqrt_le_sqrt hB) (sqrt_nonneg _) (sqrt_nonneg _)

/-- Orthogonality of the two-deletion comparison gives a Cauchy–Schwarz bound on
the absolute cross moment of the original residuals. -/
theorem residualCrossMoment_abs_le {n : ℕ} (P : Measure Ω)
    (e : Fin n → Ω → ℝ) (d : Fin n → Fin n → Ω → ℝ) {C δ : ℝ}
    (he : ∀ i, MemLp (e i) 2 P) (hd : ∀ i j, i ≠ j → MemLp (d i j) 2 P)
    (he₂ : ∀ i, (∫ ω, (e i ω)^2 ∂P) ≤ C)
    (hd₂ : ∀ i j, i ≠ j → (∫ ω, (d i j ω)^2 ∂P) ≤ C)
    (herr : ∀ i j, i ≠ j → (∫ ω, (e i ω - d i j ω)^2 ∂P) ≤ δ)
    (horth : ∀ i j, i ≠ j → (∫ ω, d i j ω * d j i ω ∂P) = 0) {i j : Fin n}
    (hij : i ≠ j) : |∫ ω, e i ω * e j ω ∂P| ≤ 2*√C*√δ := by
  let f := e i - d i j
  let g := e j - d j i
  have hf : MemLp f 2 P := (he i).sub (hd i j hij)
  have hg : MemLp g 2 P := (he j).sub (hd j i hij.symm)
  have h₁ := abs_integral_product_le hf (he j) (herr i j hij) (he₂ j)
  have h₂ := abs_integral_product_le (hd i j hij) hg (hd₂ i j hij) (herr j i hij.symm)
  let X := fun ω ↦ f ω * e j ω
  let Y := fun ω ↦ d i j ω * g ω
  let Z := fun ω ↦ d i j ω * d j i ω
  have hX : Integrable X P := hf.integrable_mul (he j)
  have hY : Integrable Y P := (hd i j hij).integrable_mul hg
  have hZ : Integrable Z P := (hd i j hij).integrable_mul (hd j i hij.symm)
  have hsum : Integrable (fun ω ↦ X ω + Y ω) P := hX.add hY
  have heq : (∫ ω, e i ω * e j ω ∂P) = (∫ ω, X ω ∂P) + ∫ ω, Y ω ∂P := calc
    _ = ∫ ω, (X ω + Y ω) + Z ω ∂P := by
      apply integral_congr_ae
      filter_upwards with ω
      change _ = ((e i ω - d i j ω) * _ + _ * (e j ω - d j i ω)) + _
      ring
    _ = _ := by
      rw [integral_add hsum hZ, integral_add hX hY, show (∫ ω, Z ω ∂P) = 0 from horth i j hij,
        add_zero]
  rw [heq]
  exact (abs_add_le ..).trans ((add_le_add h₁ h₂).trans_eq (by ring))

/-- If deleting a second row changes each residual by at most δ in mean square,
and the two residuals from that common fit are orthogonal, their original
average has mean square at most C/n + 2√C√δ. Here C bounds second moments. -/
theorem residualAverage_sq_le {n : ℕ} (P : Measure Ω)
    (e : Fin n → Ω → ℝ) (d : Fin n → Fin n → Ω → ℝ) {C δ : ℝ} (hn : 0 < n)
    (he : ∀ i, MemLp (e i) 2 P) (hd : ∀ i j, i ≠ j → MemLp (d i j) 2 P)
    (he₂ : ∀ i, (∫ ω, (e i ω)^2 ∂P) ≤ C)
    (hd₂ : ∀ i j, i ≠ j → (∫ ω, (d i j ω)^2 ∂P) ≤ C)
    (herr : ∀ i j, i ≠ j → (∫ ω, (e i ω - d i j ω)^2 ∂P) ≤ δ)
    (horth : ∀ i j, i ≠ j → (∫ ω, d i j ω * d j i ω ∂P) = 0) :
    (∫ ω, ((n : ℝ)⁻¹ * ∑ i, e i ω)^2 ∂P) ≤ C/n + 2*√C*√δ := by
  let b := 2*√C*√δ
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hab (i j : Fin n) : (∫ ω, e i ω * e j ω ∂P) ≤ (if j = i then C else 0) + b := by
    by_cases hij : j = i
    · subst j
      simpa [← sq] using (le_add_of_le_of_nonneg (he₂ i) hb)
    · simpa [hij] using (le_abs_self _).trans
        (residualCrossMoment_abs_le P e d he hd he₂ hd₂ herr horth (Ne.symm hij))
  have hm (ω : Ω) : ((n : ℝ)⁻¹ * ∑ i, e i ω)^2 =
      (n : ℝ)⁻¹^2 * ∑ i, ∑ j, e i ω * e j ω := by
    rw [mul_pow, sq (∑ i, e i ω), Fintype.sum_mul_sum]
  have hi (i j : Fin n) : Integrable (fun ω ↦ e i ω * e j ω) P :=
    (he i).integrable_mul (he j)
  calc
    _ = (n : ℝ)⁻¹^2 * ∑ i, ∑ j, ∫ ω, e i ω * e j ω ∂P := by
      simp_rw [hm]
      rw [integral_const_mul, integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hi i j))]
      simp_rw [integral_finsetSum _ (fun j _ ↦ hi _ j)]
    _ ≤ (n : ℝ)⁻¹^2 * ∑ i, ∑ j, ((if j = i then C else 0) + b) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
        Finset.sum_le_sum fun j _ ↦ hab i j) (sq_nonneg _)
    _ = _ := by
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp [b]
      field_simp

end Papers.arxiv_2612_50207
