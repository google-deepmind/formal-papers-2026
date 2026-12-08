/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.QuadraticCurve
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.Linarith

/-!
# Quadratic comparison with measurement posteriors

The squared off-block entries of a Gram matrix give the purity difference in Section 6.1.
This finite convexity argument adapts the author's Lean companion for arXiv:2611.30220v1.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_30220.Quadratic

open Matrix Set
open scoped BigOperators ComplexOrder

variable {X B Y : Type*} [Fintype X]
  [Fintype B] [Fintype Y]

/-- The real trace of a Gram piece, equal to the probability of its measurement outcome. -/
@[expose] def mass (G : Matrix (X × B) (X × B) ℂ) : ℝ := G.trace.re

/-- Trace of the diagonal block indexed by the classical label `x`, taking its real part. -/
@[expose] def labelMass (G : Matrix (X × B) (X × B) ℂ) (x : X) : ℝ :=
  (∑ b, G (x, b) (x, b)).re

/-- Conditional label weight obtained by dividing its block mass by the outcome probability. -/
@[expose] def labelPosterior (G : Matrix (X × B) (X × B) ℂ) (x : X) : ℝ :=
  labelMass G x / mass G

theorem psd_trace_eq_real_mass (G : Matrix (X × B) (X × B) ℂ)
    (hG : G.PosSemidef) : G.trace = (mass G : ℂ) := by
  apply Complex.ext
  · rfl
  · exact (RCLike.nonneg_iff.mp hG.trace_nonneg).2

theorem mass_nonneg (G : Matrix (X × B) (X × B) ℂ) (hG : G.PosSemidef) :
    0 ≤ mass G := (RCLike.nonneg_iff.mp hG.trace_nonneg).1

theorem psd_eq_zero_of_mass_zero (G : Matrix (X × B) (X × B) ℂ)
    (hG : G.PosSemidef) (hz : mass G = 0) : G = 0 := by
  apply hG.trace_eq_zero_iff.mp
  rw [psd_trace_eq_real_mass G hG, hz]
  rfl

omit [Fintype X] in
theorem labelMass_nonneg (G : Matrix (X × B) (X × B) ℂ)
    (hG : G.PosSemidef) (x : X) : 0 ≤ labelMass G x := by
  unfold labelMass
  rw [Complex.re_sum]
  exact Finset.sum_nonneg fun b _ ↦ (RCLike.nonneg_iff.mp (hG.diag_nonneg (i := (x, b)))).1

theorem sum_labelMass (G : Matrix (X × B) (X × B) ℂ) :
    ∑ x, labelMass G x = mass G := by
  simp only [labelMass, mass, Matrix.trace, Matrix.diag_apply,
    Fintype.sum_prod_type, Complex.re_sum]

theorem labelPosterior_probability (G : Matrix (X × B) (X × B) ℂ)
    (hG : G.PosSemidef) (hpos : 0 < mass G) :
    (∀ x, 0 ≤ labelPosterior G x) ∧ ∑ x, labelPosterior G x = 1 := by
  refine ⟨fun x ↦ div_nonneg (labelMass_nonneg G hG x) hpos.le, ?_⟩
  simp only [labelPosterior, ← Finset.sum_div, sum_labelMass, div_self (ne_of_gt hpos)]

omit [Fintype X] in
theorem labelMass_smul (a : ℝ) (G : Matrix (X × B) (X × B) ℂ) (x : X) :
    labelMass (a • G) x = a * labelMass G x := by
  unfold labelMass
  simp only [Matrix.smul_apply, Complex.re_sum]
  simp only [Complex.smul_re, smul_eq_mul, Finset.mul_sum]


variable [DecidableEq X]

/-- Ordered pairs of distinct labels. Each unordered pair occurs twice. -/
@[expose] def distinctPairs (X : Type*) [Fintype X] [DecidableEq X] :=
  (Finset.univ : Finset (X × X)).filter (fun z ↦ z.1 ≠ z.2)
/-- Sum of squared entry norms in one block of the Gram matrix. -/
@[expose] def blockSquare (H : Matrix (X × B) (X × B) ℂ) (xz : X × X) :=
  ∑ k : B × B, Complex.normSq (H (xz.1, k.1) (xz.2, k.2))
/-- Squared Hilbert–Schmidt norm of the entries outside the diagonal label blocks. -/
@[expose] def offSquare (H : Matrix (X × B) (X × B) ℂ) :=
  ∑ xz ∈ distinctPairs X, blockSquare H xz

theorem distinct_sum (f : X → X → ℝ) :
    (∑ z ∈ distinctPairs X, f z.1 z.2) = (∑ x, ∑ z, f x z) - ∑ x, f x x := by
  have h (x z) : f x z = (if x ≠ z then f x z else 0) + (if x = z then f x z else 0) := by
    by_cases hz : x = z <;> simp [hz]
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ ↦
    Finset.sum_congr (s₁ := Finset.univ) rfl (fun z _ ↦ h x z))
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hs
  simp only [distinctPairs, Finset.sum_filter, Fintype.sum_prod_type]
  linarith

theorem offSquare_nonneg (H : Matrix (X × B) (X × B) ℂ) : 0 ≤ offSquare H :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _

private theorem entry_bound {D : Type*} {H : Matrix D D ℂ} (hH : H.PosSemidef) (i j : D) :
    Complex.normSq (H i j) ≤ (H i i).re * (H j j).re := by
  let f : Fin 2 → D := ![i, j]
  have h := (RCLike.nonneg_iff.mp ((hH.submatrix f).det_nonneg)).1
  have hd (a : D) : (H a a).im = 0 := (RCLike.nonneg_iff.mp (hH.diag_nonneg (i := a))).2
  have hh : H j i = star (H i j) := (hH.isHermitian.apply j i).symm
  rw [Matrix.det_fin_two (H.submatrix f f)] at h
  simpa [Matrix.submatrix_apply, f, hh, Complex.mul_re, Complex.normSq_apply, hd] using h

omit [Fintype X] [DecidableEq X] in
theorem blockSquare_le (H : Matrix (X × B) (X × B) ℂ) (hH : H.PosSemidef) (xz : X × X) :
    blockSquare H xz ≤ labelMass H xz.1 * labelMass H xz.2 := by
  unfold blockSquare labelMass
  simp only [Complex.re_sum, Fintype.sum_prod_type, Finset.sum_mul]
  simp only [Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ entry_bound hH _ _

private theorem normSq_mean (q : Y → ℝ) (hq : ∀ y, 0 ≤ q y) (hs : ∑ y, q y = 1)
    (z : Y → ℂ) : Complex.normSq (∑ y, q y • z y) ≤ ∑ y, q y * Complex.normSq (z y) := by
  have hsquare (a : Y → ℝ) : (∑ y, q y * a y) ^ 2 ≤ ∑ y, q y * (a y) ^ 2 := by
    have h := (even_two.convexOn_pow (𝕜 := ℝ)).map_sum_le
      (t := Finset.univ) (w := q) (p := a) (fun y _ ↦ hq y) hs (fun _ _ ↦ Set.mem_univ _)
    simpa only [smul_eq_mul] using h
  simp only [Complex.normSq_apply, Complex.re_sum, Complex.im_sum, Complex.smul_re,
    Complex.smul_im, smul_eq_mul, mul_add, Finset.sum_add_distrib, ← sq]
  exact add_le_add (hsquare fun y ↦ (z y).re) (hsquare fun y ↦ (z y).im)

theorem offSquare_mean (q : Y → ℝ) (hq : ∀ y, 0 ≤ q y) (hs : ∑ y, q y = 1)
    (H : Y → Matrix (X × B) (X × B) ℂ) :
    offSquare (∑ y, q y • H y) ≤ ∑ y, q y * offSquare (H y) := by
  unfold offSquare blockSquare
  simp only [Matrix.sum_apply, Matrix.smul_apply, Finset.mul_sum]
  calc
    _ ≤ ∑ xz ∈ distinctPairs X, ∑ k : B × B, ∑ y,
          q y * Complex.normSq (H y (xz.1, k.1) (xz.2, k.2)) :=
      Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ normSq_mean q hq hs _
    _ = _ := by
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (B × B)))
        (t := (Finset.univ : Finset Y))]
      rw [Finset.sum_comm]

private theorem one_piece (H : Matrix (X × B) (X × B) ℂ) (hH : H.PosSemidef)
    (hs : mass H = 1) : offSquare H / 2 ≤ collisionGap (labelMass H) := by
  have h := Finset.sum_le_sum (s := distinctPairs X) (fun z _ ↦ blockSquare_le H hH z)
  change offSquare H ≤ ∑ z ∈ distinctPairs X, labelMass H z.1 * labelMass H z.2 at h
  rw [distinct_sum (fun x z ↦ labelMass H x * labelMass H z)] at h
  simp only [← Finset.mul_sum, sum_labelMass, hs, mul_one, ← sq] at h
  unfold collisionGap
  linarith

theorem gram_posterior_bound (G : Y → Matrix (X × B) (X × B) ℂ) (hG : ∀ y, (G y).PosSemidef)
    (hs : ∑ y, mass (G y) = 1) :
    offSquare (∑ y, G y) / 2 ≤ ∑ y, mass (G y) * collisionGap (labelPosterior (G y)) := by
  let q y := mass (G y)
  let H y := (q y)⁻¹ • G y
  have hq y : 0 ≤ q y := mass_nonneg _ (hG y)
  have hpiece y : q y • H y = G y := by
    by_cases hz : q y = 0
    · rw [hz, zero_smul, psd_eq_zero_of_mass_zero _ (hG y) hz]
    · simp [H, smul_smul, hz]
  have h := offSquare_mean q hq hs H
  simp_rw [hpiece] at h
  have hu (y : Y) : q y * offSquare (H y) ≤ 2 * (q y * collisionGap (labelPosterior (G y))) := by
    by_cases hz : q y = 0
    · simp [hz]
    have hm : mass (H y) = 1 := by
      simp only [H, mass, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
      change (q y)⁻¹ * q y = 1
      exact inv_mul_cancel₀ hz
    have hl : labelMass (H y) = labelPosterior (G y) := by
      funext x
      rw [show H y = (q y)⁻¹ • G y from rfl, labelMass_smul]
      unfold labelPosterior
      change (q y)⁻¹ * _ = _ / q y
      ring
    have hb := one_piece (H y) ((hG y).smul (inv_nonneg.mpr (hq y))) hm
    rw [hl] at hb
    nlinarith [mul_nonneg (hq y) (sub_nonneg.mpr hb)]
  have ht := h.trans (Finset.sum_le_sum fun y _ ↦ hu y)
  rw [← Finset.mul_sum] at ht
  change _ ≤ ∑ y, q y * _
  linarith


end Papers.arxiv_2611_30220.Quadratic
