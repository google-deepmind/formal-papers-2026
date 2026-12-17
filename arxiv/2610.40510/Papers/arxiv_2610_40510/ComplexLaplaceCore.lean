module

/-
Source paper: Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold",
arXiv:2610.40510v2 (2026), Appendix C (Analytic Tools), Lemma C.1 (`lem:complex-discrete-laplace`).
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Integral.Pi
import PaperLib.Analysis.Asymptotics.MultivariateGaussianSum

/-!
# Complex Discrete Laplace Method — Core Definitions, Gaussian Integrals, and Abel–Plana Bounds

Core infrastructure for **Lemma C.1** (`lem:complex-discrete-laplace`) from
Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
*Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold*
(arXiv:2610.40510v2, Appendix C).

## Main declarations

* `Papers.arxiv_2610_40510.ofRealVec`, `openBox`, `closedBox`, `latticeIntPoints`, `latticePoints`:
  real-to-complex embedding, coordinate boxes, and scaled lattice subsets `B ∩ n⁻¹ ℤ^k`.
* `Papers.arxiv_2610_40510.complexHessian`, `complexQuadForm`, `halfInt`:
  complex Hessian, complex quadratic form, and shifted half-integer endpoints `(m - 1/2) / n`.
* `Papers.arxiv_2610_40510.complex_gaussian_integral_sq`:
  `(∫ exp (-½ uᵀ H u) du)² = (2π)^k / det H` for complex symmetric `H` with `Re H ≻ 0`.
* `Papers.arxiv_2610_40510.differentiableOn_of_sq_eq`:
  holomorphy of a continuous zero-free square root branch.
* `Papers.arxiv_2610_40510.abelPlana_shift_bound_pi`:
  $k$-dimensional Abel–Plana lattice-sum-to-shifted-integral bound via the Poisson kernel
  and Cauchy's rectangle theorem.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped BigOperators Matrix

namespace Papers.arxiv_2610_40510

/-! ### 0. Basic Definitions -/

/-- Coordinatewise embedding of a real vector `x : Fin k → ℝ` into `Fin k → ℂ`. -/
@[expose] def ofRealVec {k : ℕ} (x : Fin k → ℝ) : Fin k → ℂ := fun j ↦ (x j : ℂ)

/-- Open coordinate box `∏ j, (a j, b j)` in `Fin k → ℝ`. -/
@[expose] def openBox {k : ℕ} (a b : Fin k → ℝ) : Set (Fin k → ℝ) :=
  Set.univ.pi fun j ↦ Set.Ioo (a j) (b j)

/-- Closed coordinate box `∏ j, [a j, b j]` in `Fin k → ℝ`. -/
@[expose] def closedBox {k : ℕ} (a b : Fin k → ℝ) : Set (Fin k → ℝ) :=
  Set.univ.pi fun j ↦ Set.Icc (a j) (b j)

/-- Integer lattice indices `m : Fin k → ℤ` with `m j / n ∈ (a j, b j)` for all `j`.
Returns `∅` when `n = 0`. -/
@[expose] noncomputable def latticeIntPoints {k : ℕ} (a b : Fin k → ℝ) (n : ℕ) :
    Finset (Fin k → ℤ) :=
  if n = 0 then ∅
  else Fintype.piFinset fun j ↦ Finset.Ico (⌊(n : ℝ) * a j⌋ + 1) ⌈(n : ℝ) * b j⌉

/-- Scaled lattice points `B ∩ n⁻¹ ℤ^k` for the open box `B = openBox a b`, as a `Finset` in
`Fin k → ℝ`. Returns `∅` when `n = 0`. -/
@[expose] noncomputable def latticePoints {k : ℕ} (a b : Fin k → ℝ) (n : ℕ) :
    Finset (Fin k → ℝ) :=
  (latticeIntPoints a b n).image fun m j ↦ (m j : ℝ) / (n : ℝ)

/-- Complex Hessian matrix `(∂² φ / ∂x_i ∂x_j)(w)` of `φ : (Fin k → ℂ) → ℂ` at `w`, defined via
the second Fréchet derivative `iteratedFDeriv ℂ 2 φ w`. -/
@[expose] noncomputable def complexHessian {k : ℕ} (φ : (Fin k → ℂ) → ℂ) (w : Fin k → ℂ) :
    Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j ↦
    iteratedFDeriv ℂ 2 φ w ![Pi.single i (1 : ℂ), Pi.single j (1 : ℂ)]

/-- Complex quadratic form `uᵀ H u` evaluated on a real vector `u : Fin k → ℝ`. -/
@[expose] def complexQuadForm {k : ℕ} (H : Matrix (Fin k) (Fin k) ℂ) (u : Fin k → ℝ) : ℂ :=
  dotProduct (ofRealVec u) (H.mulVec (ofRealVec u))

/-- Membership characterization for `latticeIntPoints` when `n ≠ 0`. -/
lemma mem_latticeIntPoints_iff {k : ℕ} {a b : Fin k → ℝ} {n : ℕ} (hn : n ≠ 0) {m : Fin k → ℤ} :
    m ∈ latticeIntPoints a b n ↔
      ∀ j : Fin k, a j < (m j : ℝ) / (n : ℝ) ∧ (m j : ℝ) / (n : ℝ) < b j := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  simp only [latticeIntPoints, hn, ↓reduceIte, Fintype.mem_piFinset, Finset.mem_Ico]
  refine forall_congr' fun j ↦ ?_
  rw [Int.add_one_le_iff, Int.floor_lt, Int.lt_ceil, lt_div_iff₀ hn_pos, div_lt_iff₀ hn_pos,
    mul_comm (a j), mul_comm (b j)]

/-- Membership characterization for `latticePoints` when `n ≠ 0`: it is `openBox a b ∩ n⁻¹ ℤ^k`. -/
lemma mem_latticePoints_iff {k : ℕ} {a b : Fin k → ℝ} {n : ℕ} (hn : n ≠ 0) {x : Fin k → ℝ} :
    x ∈ latticePoints a b n ↔
      x ∈ openBox a b ∧ ∃ m : Fin k → ℤ, ∀ j : Fin k, x j = (m j : ℝ) / (n : ℝ) := by
  simp only [latticePoints, Finset.mem_image, mem_latticeIntPoints_iff hn, openBox,
    Set.mem_univ_pi, Set.mem_Ioo]
  exact ⟨fun ⟨m, hm, hx⟩ ↦ ⟨hx ▸ hm, m, fun j ↦ (congr_fun hx j).symm⟩,
    fun ⟨hx, m, hm⟩ ↦ ⟨m, fun j ↦ by simpa [hm j] using hx j, funext fun j ↦ (hm j).symm⟩⟩

/-- Rewriting a sum over `latticePoints a b n` as a sum over `latticeIntPoints a b n`. -/
lemma sum_latticePoints_eq {k : ℕ} {E : Type*} [AddCommMonoid E]
    (a b : Fin k → ℝ) {n : ℕ} (hn : n ≠ 0) (F : (Fin k → ℝ) → E) :
    ∑ x ∈ latticePoints a b n, F x =
      ∑ m ∈ latticeIntPoints a b n, F (fun j ↦ (m j : ℝ) / (n : ℝ)) := by
  refine Finset.sum_image fun m₁ _ m₂ _ h ↦ funext fun j ↦ ?_
  exact_mod_cast (div_left_inj₀ (Nat.cast_ne_zero.mpr hn)).mp (congr_fun h j)

/-! ### 1. Complex Multivariate Gaussian Integral and Holomorphic Square Root Branch -/

/-- The real part of `complexQuadForm H u` equals the real quadratic form of `H.map Complex.re`. -/
lemma re_complexQuadForm {k : ℕ} (H : Matrix (Fin k) (Fin k) ℂ) (u : Fin k → ℝ) :
    (complexQuadForm H u).re = dotProduct u ((H.map Complex.re).mulVec u) := by
  simp [complexQuadForm, ofRealVec, dotProduct, Matrix.mulVec, Matrix.map_apply,
    Complex.re_sum, Complex.mul_re]

/-- A real symmetric positive-definite matrix satisfies a uniform coercive quadratic lower bound. -/
lemma posDef_quadForm_lower_bound {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : Fin k → ℝ, c * ∑ i : Fin k, u i ^ 2 ≤ dotProduct u (A.mulVec u) := by
  have hA' := (Matrix.posDef_iff_dotProduct_mulVec).mp hA
  by_cases hk : k = 0
  · subst hk; exact ⟨1, one_pos, fun u ↦ by simp [dotProduct]⟩
  · have hS_comp : IsCompact {u : Fin k → ℝ | ∑ i : Fin k, u i ^ 2 = 1} := by
      refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq (by fun_prop) continuous_const) ?_
      rw [Metric.isBounded_iff_subset_closedBall (0 : Fin k → ℝ)]
      refine ⟨1, fun u hu ↦ ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      have hsq : u i ^ 2 ≤ 1 := le_trans
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg (u j)) (Finset.mem_univ i)) hu.le
      rw [Real.norm_eq_abs]; nlinarith [sq_abs (u i), abs_nonneg (u i)]
    have hS_ne : ({u : Fin k → ℝ | ∑ i : Fin k, u i ^ 2 = 1}).Nonempty :=
      ⟨Pi.single ⟨0, Nat.pos_of_ne_zero hk⟩ 1, by simp [Pi.single_apply]⟩
    have hcont : Continuous fun u : Fin k → ℝ ↦ dotProduct u (A.mulVec u) := by
      simp only [dotProduct, Matrix.mulVec]; fun_prop
    obtain ⟨u0, hu0_mem, hu0_min⟩ := hS_comp.exists_isMinOn hS_ne hcont.continuousOn
    have hu0_ne : u0 ≠ 0 := fun h0 ↦ by rw [h0] at hu0_mem; simp at hu0_mem
    refine ⟨dotProduct u0 (A.mulVec u0), by simpa [star_trivial] using hA'.2 hu0_ne, fun u ↦ ?_⟩
    by_cases hu : u = 0
    · simp [hu]
    · set s : ℝ := ∑ i : Fin k, u i ^ 2
      have hs_pos : 0 < s := by
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
        exact lt_of_lt_of_le (sq_pos_of_ne_zero hi)
          (Finset.single_le_sum (fun j _ ↦ sq_nonneg (u j)) (Finset.mem_univ i))
      set v : Fin k → ℝ := (Real.sqrt s)⁻¹ • u
      have hv_mem : v ∈ {x : Fin k → ℝ | ∑ i : Fin k, x i ^ 2 = 1} := by
        change ∑ i : Fin k, v i ^ 2 = 1
        simp only [v, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
        rw [inv_pow, Real.sq_sqrt hs_pos.le, inv_mul_cancel₀ hs_pos.ne']
      have hv_quad : dotProduct v (A.mulVec v) = s⁻¹ * dotProduct u (A.mulVec u) := by
        simp only [v, dotProduct, Matrix.mulVec, Pi.smul_apply, smul_eq_mul]
        calc ∑ i : Fin k, (Real.sqrt s)⁻¹ * u i * ∑ j : Fin k, A i j * ((Real.sqrt s)⁻¹ * u j)
            = ((Real.sqrt s)⁻¹ ^ 2) * ∑ i : Fin k, u i * ∑ j : Fin k, A i j * u j := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = s⁻¹ * dotProduct u (A.mulVec u) := by rw [inv_pow, Real.sq_sqrt hs_pos.le]; rfl
      have hmin : dotProduct u0 (A.mulVec u0) ≤ s⁻¹ * dotProduct u (A.mulVec u) :=
        hv_quad ▸ hu0_min hv_mem
      have hmul := mul_le_mul_of_nonneg_right hmin hs_pos.le
      have hcancel : s⁻¹ * dotProduct u (A.mulVec u) * s = dotProduct u (A.mulVec u) := by
        field_simp [hs_pos.ne']
      rwa [hcancel] at hmul

/-- Integrability of the isotropic Gaussian `u ↦ exp (-c * ∑ u_i²)` on `ℝ^k` for `c > 0`. -/
lemma integrable_exp_neg_mul_sum_sq {k : ℕ} {c : ℝ} (hc : 0 < c) :
    Integrable (fun u : Fin k → ℝ ↦ Real.exp (-c * ∑ i : Fin k, u i ^ 2)) := by
  have heq : (fun u : Fin k → ℝ ↦ Real.exp (-c * ∑ i : Fin k, u i ^ 2)) =
      fun u : Fin k → ℝ ↦ ∏ i : Fin k, Real.exp (-c * u i ^ 2) := by
    ext u; rw [Finset.mul_sum, Real.exp_sum]
  rw [heq]; exact Integrable.fintype_prod fun _ ↦ integrable_exp_neg_mul_sq hc

/-- Integrability of `u ↦ exp (-½ uᵀ H u)` on `ℝ^k` whenever `Re H ≻ 0`. -/
theorem integrable_cexp_neg_half_quadForm {k : ℕ} {H : Matrix (Fin k) (Fin k) ℂ}
    (hH : (H.map Complex.re).PosDef) :
    Integrable (fun u : Fin k → ℝ ↦ Complex.exp (-(1 / 2 : ℂ) * complexQuadForm H u)) := by
  obtain ⟨c, hc, hlb⟩ := posDef_quadForm_lower_bound hH
  refine (integrable_exp_neg_mul_sum_sq (k := k) (half_pos hc)).mono' ?_ (Eventually.of_forall ?_)
  · refine Continuous.aestronglyMeasurable ?_
    simp only [complexQuadForm, ofRealVec, dotProduct, Matrix.mulVec]; fun_prop
  · intro u
    rw [Complex.norm_exp]
    have hre : (-(1 / 2 : ℂ) * complexQuadForm H u).re =
        -(1 / 2 : ℝ) * dotProduct u ((H.map Complex.re).mulVec u) := by
      rw [← re_complexQuadForm]; simp [Complex.mul_re]
    rw [hre]; exact Real.exp_le_exp.mpr (by nlinarith [hlb u])

private def schurMat {k : ℕ} (H : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) :
    Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j ↦ H i.succ j.succ - H 0 i.succ * H 0 j.succ / H 0 0

private lemma schurMat_isSymm {k : ℕ} {H : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}
    (hSymm : H.IsSymm) : (schurMat H).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, schurMat, Matrix.of_apply]
  rw [hSymm.apply i.succ j.succ, mul_comm (H 0 j.succ)]

private lemma complexQuadForm_schurMat {k : ℕ} (H : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
    (v : Fin k → ℝ) :
    complexQuadForm (schurMat H) v =
      complexQuadForm (Matrix.of fun i j : Fin k ↦ H i.succ j.succ) v -
        (∑ j : Fin k, H 0 j.succ * (v j : ℂ)) ^ 2 / H 0 0 := by
  set w : ℂ := ∑ j : Fin k, H 0 j.succ * (v j : ℂ)
  simp only [complexQuadForm, ofRealVec, dotProduct, Matrix.mulVec, schurMat, Matrix.of_apply]
  calc ∑ i : Fin k, (v i : ℂ) * ∑ j : Fin k,
          (H i.succ j.succ - H 0 i.succ * H 0 j.succ / H 0 0) * (v j : ℂ)
      = ∑ i : Fin k, ((v i : ℂ) * ∑ j : Fin k, H i.succ j.succ * (v j : ℂ) -
          (H 0 i.succ * (v i : ℂ)) * w / H 0 0) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp_rw [sub_mul, Finset.sum_sub_distrib, mul_sub]; congr 1
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul, sq]

private lemma complexQuadForm_cons {k : ℕ} {H : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}
    (hSymm : H.IsSymm) (u0 : ℝ) (u' : Fin k → ℝ) :
    complexQuadForm H (Fin.cons u0 u') =
      H 0 0 * (u0 : ℂ) ^ 2 + 2 * (∑ j : Fin k, H 0 j.succ * (u' j : ℂ)) * (u0 : ℂ) +
        complexQuadForm (Matrix.of fun i j : Fin k ↦ H i.succ j.succ) u' := by
  set w : ℂ := ∑ j : Fin k, H 0 j.succ * (u' j : ℂ)
  simp only [complexQuadForm, ofRealVec, dotProduct, Matrix.mulVec, Fin.sum_univ_succ,
    Fin.cons_zero, Fin.cons_succ, Matrix.of_apply]
  have hcross : ∑ i : Fin k, (u' i : ℂ) *
      (H i.succ 0 * (u0 : ℂ) + ∑ j : Fin k, H i.succ j.succ * (u' j : ℂ)) =
      w * (u0 : ℂ) + ∑ i : Fin k, (u' i : ℂ) * ∑ j : Fin k, H i.succ j.succ * (u' j : ℂ) := by
    simp_rw [mul_add, Finset.sum_add_distrib]; congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [hSymm.apply 0 i.succ]; ring
  rw [hcross]
  change (u0 : ℂ) * (H 0 0 * (u0 : ℂ) + w) + _ = _
  ring

private lemma schur_re_posDef {k : ℕ} {H : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}
    (hSymm : H.IsSymm) (hRe : (H.map Complex.re).PosDef) :
    0 < (H 0 0).re ∧ ((schurMat H).map Complex.re).PosDef := by
  have hRe' := (Matrix.posDef_iff_dotProduct_mulVec).mp hRe
  have ha_pos : 0 < (H 0 0).re := by
    have h0 : (Pi.single (0 : Fin (k + 1)) (1 : ℝ) : Fin (k + 1) → ℝ) ≠ 0 := fun h ↦ by
      have := congr_fun h 0; simp at this
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply, star_trivial] using hRe'.2 h0
  refine ⟨ha_pos, (Matrix.posDef_iff_dotProduct_mulVec).mpr ⟨?_, fun {v} hv ↦ ?_⟩⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, star_trivial]
    exact congrArg Complex.re ((schurMat_isSymm hSymm).apply i j)
  · set w : ℂ := ∑ j : Fin k, H 0 j.succ * (v j : ℂ)
    set t0 : ℝ := -w.re / (H 0 0).re
    set vtilde : Fin (k + 1) → ℝ := Fin.cons t0 v
    have hvtilde_ne : vtilde ≠ 0 := fun h0 ↦ hv (funext fun j ↦ by
      have := congr_fun h0 j.succ; simpa [vtilde] using this)
    have hpos_tilde : 0 < (complexQuadForm H vtilde).re := by
      rw [re_complexQuadForm]; simpa [star_trivial] using hRe'.2 hvtilde_ne
    have htilde_re : (complexQuadForm H vtilde).re =
        (complexQuadForm (Matrix.of fun i j : Fin k ↦ H i.succ j.succ) v).re -
          w.re ^ 2 / (H 0 0).re := by
      rw [complexQuadForm_cons hSymm t0 v]
      have hsq_cast : (t0 : ℂ) ^ 2 = ((t0 ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hsq_cast]
      change (H 0 0 * ((t0 ^ 2 : ℝ) : ℂ) + 2 * w * (t0 : ℂ) +
        complexQuadForm (Matrix.of fun i j : Fin k ↦ H i.succ j.succ) v).re = _
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.re_ofNat, Complex.im_ofNat, t0]
      have ha_ne : (H 0 0).re ≠ 0 := ha_pos.ne'
      field_simp [ha_ne]; ring
    have hre_div : (w ^ 2 / H 0 0).re ≤ w.re ^ 2 / (H 0 0).re := by
      have hnp : 0 < Complex.normSq (H 0 0) := by
        rw [Complex.normSq_apply]; nlinarith [sq_nonneg (H 0 0).im]
      have hre : (w ^ 2 / H 0 0).re =
          ((H 0 0).re * (w.re ^ 2 - w.im ^ 2) + 2 * (H 0 0).im * w.re * w.im) /
            Complex.normSq (H 0 0) := by
        rw [Complex.div_re, sq, Complex.mul_re, Complex.mul_im]; ring
      rw [hre, div_le_div_iff₀ hnp ha_pos, Complex.normSq_apply]
      nlinarith [sq_nonneg ((H 0 0).im * w.re - (H 0 0).re * w.im)]
    have hS_re := congrArg Complex.re (complexQuadForm_schurMat H v)
    rw [re_complexQuadForm, Complex.sub_re] at hS_re
    rw [star_trivial, hS_re]; linarith

private lemma schur_det_eq {k : ℕ} {H : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}
    (hSymm : H.IsSymm) (ha : H 0 0 ≠ 0) :
    H.det = H 0 0 * (schurMat H).det := by
  let e : Fin (k + 1) ≃ Fin 1 ⊕ Fin k :=
    (finCongr (Nat.add_comm k 1)).trans finSumFinEquiv.symm
  have he0 : e.symm (Sum.inl 0) = 0 := by ext; simp [e]
  have heS : ∀ i : Fin k, e.symm (Sum.inr i) = i.succ := fun i ↦ by ext; simp [e]
  rw [(Matrix.det_reindex_self e H).symm]
  let A : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ H 0 0
  let B : Matrix (Fin 1) (Fin k) ℂ := Matrix.of fun _ j ↦ H 0 j.succ
  let C : Matrix (Fin k) (Fin 1) ℂ := Matrix.of fun i _ ↦ H i.succ 0
  let D : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun i j ↦ H i.succ j.succ
  have hblock : Matrix.reindex e e H = Matrix.fromBlocks A B C D := by
    ext x y; rcases x with x | x <;> rcases y with y | y
    · fin_cases x; fin_cases y; simp [A, Matrix.reindex_apply, he0]
    · fin_cases x; simp [B, Matrix.reindex_apply, he0, heS y]
    · fin_cases y; simp [C, Matrix.reindex_apply, he0, heS x]
    · simp [D, Matrix.reindex_apply, heS x, heS y]
  have : Invertible A :=
    ⟨Matrix.of fun _ _ ↦ (H 0 0)⁻¹,
      by ext i j; fin_cases i; fin_cases j; simp [A, Matrix.mul_apply, inv_mul_cancel₀ ha],
      by ext i j; fin_cases i; fin_cases j; simp [A, Matrix.mul_apply, mul_inv_cancel₀ ha]⟩
  have hinvA : ⅟A 0 0 = (H 0 0)⁻¹ := by
    have hmul := congr_fun (congr_fun (invOf_mul_self A) 0) 0
    simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.one_apply_eq, A, Matrix.of_apply] at hmul
    exact eq_inv_of_mul_eq_one_left hmul
  rw [hblock, Matrix.det_fromBlocks₁₁]
  have hschur : D - C * ⅟A * B = schurMat H := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, D, C, B, schurMat, Matrix.of_apply, hSymm.apply 0 i.succ, hinvA]
    ring
  rw [hschur]; simp [A]

/-- **Complex multivariate Gaussian integral squared identity**: for every complex symmetric
`k × k` matrix `H` whose real part is positive definite,
`(∫_{ℝ^k} exp (-½ uᵀ H u) du)² = (2π)^k / det H`. -/
theorem complex_gaussian_integral_sq {k : ℕ} {H : Matrix (Fin k) (Fin k) ℂ}
    (hSymm : H.IsSymm) (hRe : (H.map Complex.re).PosDef) :
    (∫ u : Fin k → ℝ, Complex.exp (-(1 / 2 : ℂ) * complexQuadForm H u)) ^ 2 =
      (2 * (Real.pi : ℂ)) ^ k / H.det := by
  induction k with
  | zero =>
    have hvol : (volume (Set.univ : Set (Fin 0 → ℝ))) = 1 :=
      Measure.pi_empty_univ (fun _ : Fin 0 ↦ (volume : Measure ℝ))
    simp [complexQuadForm, dotProduct, measureReal_def, hvol]
  | succ k ih =>
    obtain ⟨ha_pos, hS_pos⟩ := schur_re_posDef hSymm hRe
    have ha_ne : H 0 0 ≠ 0 := by
      intro h0; rw [h0, Complex.zero_re] at ha_pos; exact lt_irrefl 0 ha_pos
    have hInt := integrable_cexp_neg_half_quadForm hRe
    have hFubini :
        ∫ u : Fin (k + 1) → ℝ, Complex.exp (-(1 / 2 : ℂ) * complexQuadForm H u) =
          ∫ u' : Fin k → ℝ, ∫ u0 : ℝ,
            Complex.exp (-(1 / 2 : ℂ) * complexQuadForm H (Fin.cons u0 u')) := by
      have hmp := (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0).symm
      rw [← hmp.integral_comp']
      have hInt_prod : Integrable (fun p : ℝ × (Fin k → ℝ) ↦
          Complex.exp (-(1 / 2 : ℂ) * complexQuadForm H (Fin.cons p.1 p.2)))
          (volume.prod volume) := by
        have h1 := (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hInt
        rw [Measure.volume_eq_prod] at h1
        simpa [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero,
          Function.comp_def] using h1
      rw [Measure.volume_eq_prod]
      simpa [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero]
        using MeasureTheory.integral_prod_symm _ hInt_prod
    have hInner : ∀ u' : Fin k → ℝ,
        ∫ u0 : ℝ, Complex.exp (-(1 / 2 : ℂ) * complexQuadForm H (Fin.cons u0 u')) =
          (2 * (Real.pi : ℂ) / H 0 0) ^ (1 / 2 : ℂ) *
            Complex.exp (-(1 / 2 : ℂ) * complexQuadForm (schurMat H) u') := by
      intro u'
      set w : ℂ := ∑ j : Fin k, H 0 j.succ * (u' j : ℂ)
      set qC : ℂ := complexQuadForm (Matrix.of fun i j : Fin k ↦ H i.succ j.succ) u'
      have hquad : ∀ u0 : ℝ, -(1 / 2 : ℂ) * complexQuadForm H (Fin.cons u0 u') =
          (-(H 0 0 / 2)) * (u0 : ℂ) ^ 2 + (-w) * (u0 : ℂ) + (-(1 / 2 : ℂ) * qC) := fun u0 ↦ by
        rw [complexQuadForm_cons hSymm u0 u']; ring
      simp_rw [hquad]
      have hb_re : (-(H 0 0 / 2)).re < 0 := by
        simp only [Complex.neg_re, Complex.div_ofNat_re]; linarith
      rw [integral_cexp_quadratic hb_re]
      congr 1
      · congr 1; field_simp [ha_ne]
      · congr 1; rw [complexQuadForm_schurMat]; field_simp [ha_ne]; ring
    rw [hFubini]; simp_rw [hInner]
    rw [MeasureTheory.integral_const_mul, mul_pow]
    have hcoeff_ne : 2 * (Real.pi : ℂ) / H 0 0 ≠ 0 :=
      div_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) ha_ne
    have hsq_half : ((2 * (Real.pi : ℂ) / H 0 0) ^ (1 / 2 : ℂ)) ^ 2 =
        2 * (Real.pi : ℂ) / H 0 0 := by
      rw [sq, ← Complex.cpow_add _ _ hcoeff_ne]; norm_num
    rw [hsq_half, ih (schurMat_isSymm hSymm) hS_pos, schur_det_eq hSymm ha_ne]; ring

/-- A complex symmetric matrix with positive-definite real part has nonzero determinant. -/
theorem det_ne_zero_of_re_posDef {k : ℕ} {H : Matrix (Fin k) (Fin k) ℂ}
    (hSymm : H.IsSymm) (hRe : (H.map Complex.re).PosDef) : H.det ≠ 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨ha_pos, hS_pos⟩ := schur_re_posDef hSymm hRe
    have ha_ne : H 0 0 ≠ 0 := by
      intro h0; rw [h0, Complex.zero_re] at ha_pos; exact lt_irrefl 0 ha_pos
    rw [schur_det_eq hSymm ha_ne]
    exact mul_ne_zero ha_ne (ih (schurMat_isSymm hSymm) hS_pos)

/-- The complex Gaussian integral is nonzero whenever `H` is complex symmetric with `Re H ≻ 0`. -/
theorem complex_gaussian_integral_ne_zero {k : ℕ} {H : Matrix (Fin k) (Fin k) ℂ}
    (hSymm : H.IsSymm) (hRe : (H.map Complex.re).PosDef) :
    (∫ u : Fin k → ℝ, Complex.exp (-(1 / 2 : ℂ) * complexQuadForm H u)) ≠ 0 := by
  intro h0
  have hsq := complex_gaussian_integral_sq hSymm hRe
  rw [h0, zero_pow two_ne_zero] at hsq
  have hnum : (2 * (Real.pi : ℂ)) ^ k ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  exact div_ne_zero hnum (det_ne_zero_of_re_posDef hSymm hRe) hsq.symm

/-- For a real symmetric positive-definite matrix `A`, the complex Gaussian integral evaluates to
the positive real constant `(2π)^(k/2) / √(det A)`. -/
theorem complex_gaussian_integral_ofReal {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef) :
    ∫ u : Fin k → ℝ, Complex.exp (-(1 / 2 : ℂ) * complexQuadForm (A.map Complex.ofReal) u) =
      (((2 * Real.pi) ^ ((k : ℝ) / 2) / Real.sqrt A.det : ℝ) : ℂ) := by
  have heq : (fun u : Fin k → ℝ ↦
      Complex.exp (-(1 / 2 : ℂ) * complexQuadForm (A.map Complex.ofReal) u)) =
      fun u : Fin k → ℝ ↦
        Complex.ofRealCLM (Real.exp (-(1 / 2 : ℝ) * dotProduct u (A.mulVec u))) := by
    ext u
    change Complex.exp _ = ((Real.exp _ : ℝ) : ℂ)
    rw [Complex.ofReal_exp]; congr 1
    simp only [complexQuadForm, ofRealVec, dotProduct, Matrix.mulVec, Matrix.map_apply]
    push_cast; rfl
  rw [heq, Complex.ofRealCLM.integral_comp_comm
    (Asymptotics.integrable_exp_neg_half_quadForm_of_posDef hA),
    Asymptotics.integral_exp_neg_half_quadForm_of_posDef hA]
  rfl

/-- If `s : E → ℂ` is continuous and zero-free on an open set `U`, `s z ^ 2 = D z` on `U`, and
`D` is holomorphic (`DifferentiableOn ℂ`) on `U`, then `s` is holomorphic on `U`. -/
lemma differentiableOn_of_sq_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} (hU : IsOpen U) {s D : E → ℂ} (hs_cont : ContinuousOn s U)
    (hs_ne : ∀ z ∈ U, s z ≠ 0) (hsq : ∀ z ∈ U, s z ^ 2 = D z) (hD : DifferentiableOn ℂ D U) :
    DifferentiableOn ℂ s U := by
  intro z0 hz0
  have hs0 : s z0 ≠ 0 := hs_ne z0 hz0
  have hD0 : D z0 ≠ 0 := by rw [← hsq z0 hz0]; exact pow_ne_zero 2 hs0
  have hloc : s =ᶠ[𝓝 z0] fun z ↦ s z0 * Complex.exp (Complex.log (D z / D z0) / 2) := by
    have hcont_q : ContinuousAt (fun z ↦ s z / s z0) z0 :=
      (hs_cont.continuousAt (hU.mem_nhds hz0)).div_const _
    have hre_pos : ∀ᶠ z in 𝓝 z0, 0 < (s z / s z0).re := by
      have h1 : 0 < (s z0 / s z0).re := by simp [div_self hs0]
      exact (Complex.continuous_re.continuousAt.comp hcont_q).eventually (lt_mem_nhds h1)
    filter_upwards [hU.mem_nhds hz0, hre_pos] with z hz hre
    set w : ℂ := s z / s z0
    set v : ℂ := Complex.exp (Complex.log (D z / D z0) / 2)
    have hwsq : w ^ 2 = D z / D z0 := by
      simp only [w, div_pow, hsq z hz, hsq z0 hz0]
    have hne : D z / D z0 ≠ 0 := div_ne_zero (hsq z hz ▸ pow_ne_zero 2 (hs_ne z hz)) hD0
    have hvsq : v ^ 2 = w ^ 2 := by
      rw [hwsq, sq, ← Complex.exp_add, add_halves, Complex.exp_log hne]
    have hvre : 0 < v.re := by
      rw [Complex.exp_re]
      have him : (Complex.log (D z / D z0) / 2).im = Complex.arg (D z / D z0) / 2 := by
        simp [Complex.log_im]
      rw [him]
      have harg_ne : Complex.arg (D z / D z0) ≠ Real.pi := by
        intro hpi
        have hneg := Complex.arg_eq_pi_iff.mp hpi
        rw [← hwsq, sq, Complex.mul_re, Complex.mul_im] at hneg
        have him0 : w.im = 0 := by nlinarith
        rw [him0] at hneg; nlinarith
      have hlt : Complex.arg (D z / D z0) / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
        have hgt := Complex.neg_pi_lt_arg (D z / D z0)
        have hlt_pi := lt_of_le_of_ne (Complex.arg_le_pi (D z / D z0)) harg_ne
        exact ⟨by linarith, by linarith⟩
      exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo hlt)
    have hvw : v = w := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hvsq with h | h
      · exact h
      · exfalso; have := congrArg Complex.re h; simp at this; linarith
    calc s z = s z0 * w := by simp only [w]; field_simp [hs0]
      _ = s z0 * v := by rw [hvw]
  have hdiff_rhs :
      DifferentiableAt ℂ (fun z ↦ s z0 * Complex.exp (Complex.log (D z / D z0) / 2)) z0 := by
    have hD_at : DifferentiableAt ℂ D z0 := hD.differentiableAt (hU.mem_nhds hz0)
    have hlog : DifferentiableAt ℂ Complex.log (D z0 / D z0) :=
      Complex.differentiableAt_log (by rw [div_self hD0]; exact Or.inl one_pos)
    have hdiv : DifferentiableAt ℂ (fun z ↦ Complex.log (D z / D z0) / (2 : ℂ)) z0 := by
      simp_rw [div_eq_mul_inv]
      exact (hlog.comp z0 (hD_at.mul_const (D z0)⁻¹)).mul_const (2 : ℂ)⁻¹
    exact (differentiableAt_const _).mul (Complex.differentiableAt_exp.comp z0 hdiv)
  exact (hdiff_rhs.congr_of_eventuallyEq hloc).differentiableWithinAt

/-! ### 2. 1D Abel–Plana Bound via Poisson Kernel and Cauchy's Rectangle Theorem -/

/-- Shifted half-integer grid endpoint `(m - 1/2) / n`. -/
abbrev halfInt (m : ℤ) (n : ℕ) : ℝ := ((m : ℝ) - 1 / 2) / (n : ℝ)

private def poissonPos (r : ℝ) (u : ℂ) : ℂ :=
  (r : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * I * u) /
    (1 - (r : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * I * u))

private def poissonKernel (r : ℝ) (u : ℂ) : ℂ :=
  1 + poissonPos r u + poissonPos r (-u)

private lemma norm_exp_two_pi_I_mul (x y : ℝ) :
    ‖Complex.exp (2 * (Real.pi : ℂ) * I * ((x : ℂ) + (y : ℂ) * I))‖ =
      Real.exp (-2 * Real.pi * y) := by
  rw [Complex.norm_exp]; congr 1
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]; ring

private lemma one_sub_mul_ne_zero_of_norm_le_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {w : ℂ}
    (hw : ‖w‖ ≤ 1) : (1 : ℂ) - (r : ℂ) * w ≠ 0 := fun h0 ↦ by
  have h1 : ‖(r : ℂ) * w‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0] at h1
  nlinarith

private lemma rect_horiz_sub_bound {a b y₁ y₂ M_v : ℝ} (hab : a ≤ b)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (Set.Icc a b ×ℂ Set.uIcc y₁ y₂))
    (hvert : ∀ y ∈ Set.uIcc y₁ y₂,
      ‖F ((a : ℂ) + (y : ℂ) * I)‖ ≤ M_v ∧ ‖F ((b : ℂ) + (y : ℂ) * I)‖ ≤ M_v) :
    ‖(∫ x : ℝ in a..b, F ((x : ℂ) + (y₁ : ℂ) * I)) -
        (∫ x : ℝ in a..b, F ((x : ℂ) + (y₂ : ℂ) * I))‖ ≤ 2 * |y₂ - y₁| * M_v := by
  have hc := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F
    ((a : ℂ) + (y₁ : ℂ) * I) ((b : ℂ) + (y₂ : ℂ) * I)
    (by simpa [Complex.add_re, Complex.add_im, Set.uIcc_of_le hab] using hF)
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    sub_zero, add_zero, zero_add, smul_eq_mul] at hc
  have heq : (∫ x : ℝ in a..b, F ((x : ℂ) + (y₁ : ℂ) * I)) -
      (∫ x : ℝ in a..b, F ((x : ℂ) + (y₂ : ℂ) * I)) =
      I * (∫ y : ℝ in y₁..y₂, F ((a : ℂ) + (y : ℂ) * I)) -
        I * (∫ y : ℝ in y₁..y₂, F ((b : ℂ) + (y : ℂ) * I)) := by linear_combination hc
  rw [heq]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := M_v)
    (f := fun y : ℝ ↦ F ((a : ℂ) + (y : ℂ) * I)) (a := y₁) (b := y₂) fun y hy ↦
      (hvert y (Set.uIoc_subset_uIcc hy)).1
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (C := M_v)
    (f := fun y : ℝ ↦ F ((b : ℂ) + (y : ℂ) * I)) (a := y₁) (b := y₂) fun y hy ↦
      (hvert y (Set.uIoc_subset_uIcc hy)).2
  have htri := norm_sub_le (I * ∫ y : ℝ in y₁..y₂, F ((a : ℂ) + (y : ℂ) * I))
    (I * ∫ y : ℝ in y₁..y₂, F ((b : ℂ) + (y : ℂ) * I))
  simp only [norm_mul, Complex.norm_I, one_mul] at htri; nlinarith

private lemma poissonPos_top_norm_le {n : ℕ} (hn : 0 < n) {r x s : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hs : 0 < s) :
    ‖poissonPos r ((n : ℂ) * ((x : ℂ) + (s : ℂ) * I))‖ ≤
      Real.exp (-2 * Real.pi * (n : ℝ) * s) / (1 - Real.exp (-2 * Real.pi * (n : ℝ) * s)) := by
  set e : ℂ := Complex.exp (2 * (Real.pi : ℂ) * I * ((n : ℂ) * ((x : ℂ) + (s : ℂ) * I)))
  set q : ℝ := Real.exp (-2 * Real.pi * (n : ℝ) * s)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnorm_e : ‖e‖ = q := by
    have hrew : (n : ℂ) * ((x : ℂ) + (s : ℂ) * I) =
        (((n : ℝ) * x : ℝ) : ℂ) + (((n : ℝ) * s : ℝ) : ℂ) * I := by push_cast; ring
    simp only [e, hrew, norm_exp_two_pi_I_mul, q]; congr 1; ring
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, mul_pos hn_pos hs])
  have hlb : 1 - r * q ≤ ‖1 - (r : ℂ) * e‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) ((r : ℂ) * e)
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, hnorm_e] at h1
    exact h1
  change ‖(r : ℂ) * e / (1 - (r : ℂ) * e)‖ ≤ q / (1 - q)
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, hnorm_e]
  calc r * q / ‖1 - (r : ℂ) * e‖
      ≤ r * q / (1 - r * q) := div_le_div_of_nonneg_left (by positivity) (by nlinarith) hlb
    _ ≤ q / (1 - q) := by rw [div_le_div_iff₀ (by nlinarith) (by linarith)]; nlinarith

private lemma poissonPos_halfInt_norm_le {n : ℕ} (hn : 0 < n) {r : ℝ} (hr0 : 0 < r) (m : ℤ)
    (y : ℝ) :
    ‖poissonPos r ((n : ℂ) * ((halfInt m n : ℂ) + (y : ℂ) * I))‖ ≤ 1 := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  set ρ : ℝ := Real.exp (-2 * Real.pi * (n : ℝ) * y)
  have hρ_pos : 0 < ρ := Real.exp_pos _
  have hexp : Complex.exp (2 * (Real.pi : ℂ) * I *
      ((n : ℂ) * ((halfInt m n : ℂ) + (y : ℂ) * I))) = -(ρ : ℂ) := by
    have harg : 2 * (Real.pi : ℂ) * I * ((n : ℂ) * ((halfInt m n : ℂ) + (y : ℂ) * I)) =
        (m : ℂ) * (2 * (Real.pi : ℂ) * I) - (Real.pi : ℂ) * I +
          ((-2 * Real.pi * (n : ℝ) * y : ℝ) : ℂ) := by
      simp only [halfInt]; push_cast; field_simp [hn']; ring_nf; rw [Complex.I_sq]; ring
    rw [harg, Complex.exp_add, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I,
      Complex.exp_pi_mul_I, Complex.ofReal_exp]; simp
  simp only [poissonPos, hexp]
  have hrew : (r : ℂ) * -(ρ : ℂ) / (1 - (r : ℂ) * -(ρ : ℂ)) =
      ((-(r * ρ) / (1 + r * ρ) : ℝ) : ℂ) := by push_cast; ring
  rw [hrew, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg,
    abs_of_pos (mul_pos hr0 hρ_pos), abs_of_pos (by positivity : 0 < 1 + r * ρ),
    div_le_one (by positivity)]
  linarith [mul_pos hr0 hρ_pos]

private lemma poissonKernel_real_eq {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (t : ℝ) :
    poissonKernel r (t : ℂ) =
      (((1 - r ^ 2) / ((1 - r) ^ 2 + 4 * r * Real.sin (Real.pi * t) ^ 2) : ℝ) : ℂ) := by
  set z : ℂ := Complex.exp (2 * (Real.pi : ℂ) * I * (t : ℂ))
  have hz_neg : Complex.exp (2 * (Real.pi : ℂ) * I * (-(t : ℂ))) = z⁻¹ := by
    rw [← Complex.exp_neg]; congr 1; ring
  have hnorm_z : ‖z‖ = 1 := by simpa [z] using norm_exp_two_pi_I_mul t 0
  have h1 := one_sub_mul_ne_zero_of_norm_le_one hr0 hr1 hnorm_z.le
  have h2 := one_sub_mul_ne_zero_of_norm_le_one hr0 hr1 (by rw [norm_inv, hnorm_z, inv_one])
  have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
  have hcos : z + z⁻¹ = (2 * Real.cos (2 * Real.pi * t) : ℝ) := by
    have h1' : z = Complex.exp ((2 * Real.pi * t : ℝ) * I) := by
      simp only [z]; congr 1; push_cast; ring
    rw [h1', ← Complex.exp_neg, Complex.exp_mul_I, ← neg_mul, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg]; push_cast; ring
  have htrig : 1 - 2 * r * Real.cos (2 * Real.pi * t) + r ^ 2 =
      (1 - r) ^ 2 + 4 * r * Real.sin (Real.pi * t) ^ 2 := by
    have := Real.cos_two_mul' (Real.pi * t)
    have hsq := Real.sin_sq_add_cos_sq (Real.pi * t)
    rw [show 2 * (Real.pi * t) = 2 * Real.pi * t by ring] at this; nlinarith
  have hden_eq : (1 - (r : ℂ) * z) * (1 - (r : ℂ) * z⁻¹) =
      (((1 - r) ^ 2 + 4 * r * Real.sin (Real.pi * t) ^ 2 : ℝ) : ℂ) := by
    rw [← htrig]
    calc (1 - (r : ℂ) * z) * (1 - (r : ℂ) * z⁻¹)
        = 1 - (r : ℂ) * (z + z⁻¹) + (r : ℂ) ^ 2 * (z * z⁻¹) := by ring
      _ = 1 - (r : ℂ) * ((2 * Real.cos (2 * Real.pi * t) : ℝ) : ℂ) + (r : ℂ) ^ 2 := by
          rw [hcos, mul_inv_cancel₀ hz_ne, mul_one]
      _ = _ := by push_cast; ring
  simp only [poissonKernel, poissonPos, hz_neg]
  change 1 + (r : ℂ) * z / (1 - (r : ℂ) * z) + (r : ℂ) * z⁻¹ / (1 - (r : ℂ) * z⁻¹) = _
  have hlhs : 1 + (r : ℂ) * z / (1 - (r : ℂ) * z) + (r : ℂ) * z⁻¹ / (1 - (r : ℂ) * z⁻¹) =
      (1 - (r : ℂ) ^ 2) / ((1 - (r : ℂ) * z) * (1 - (r : ℂ) * z⁻¹)) := by
    have hmul : z * z⁻¹ = 1 := mul_inv_cancel₀ hz_ne
    rw [add_assoc, div_add_div _ _ h1 h2, one_add_div (mul_ne_zero h1 h2)]
    congr 1; linear_combination -(r : ℂ) ^ 2 * hmul
  rw [hlhs, hden_eq]; push_cast; rfl

private lemma integral_poissonKernel_eq_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∫ t : ℝ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), poissonKernel r (t : ℂ) = 1 := by
  have hcont_pos : Continuous fun t : ℝ ↦ poissonPos r (t : ℂ) :=
    Continuous.div (by fun_prop) (by fun_prop) fun t ↦
      one_sub_mul_ne_zero_of_norm_le_one hr0 hr1 (by simpa using (norm_exp_two_pi_I_mul t 0).le)
  have hint_pos : ∫ t : ℝ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), poissonPos r (t : ℂ) = 0 := by
    have hper : ∀ t : ℝ, poissonPos r (((t + 1 : ℝ) : ℂ)) = poissonPos r (t : ℂ) := fun t ↦ by
      simp only [poissonPos]
      have harg : 2 * (Real.pi : ℂ) * I * ((t + 1 : ℝ) : ℂ) =
          2 * (Real.pi : ℂ) * I * (t : ℂ) + 2 * (Real.pi : ℂ) * I := by push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have hshift : ∫ t : ℝ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), poissonPos r (t : ℂ) =
        ∫ t : ℝ in (0 : ℝ)..1, poissonPos r (t : ℂ) := by
      have h1 := (intervalIntegral.integral_add_adjacent_intervals
        (hcont_pos.intervalIntegrable (μ := volume) (-1 / 2) 0)
        (hcont_pos.intervalIntegrable (μ := volume) 0 (1 / 2))).symm
      have h2 := (intervalIntegral.integral_add_adjacent_intervals
        (hcont_pos.intervalIntegrable (μ := volume) 0 (1 / 2))
        (hcont_pos.intervalIntegrable (μ := volume) (1 / 2) 1)).symm
      have h3 : ∫ t : ℝ in (-1 / 2 : ℝ)..0, poissonPos r (t : ℂ) =
          ∫ t : ℝ in (1 / 2 : ℝ)..1, poissonPos r (t : ℂ) := by
        have := intervalIntegral.integral_comp_add_right (a := (-1 / 2 : ℝ)) (b := 0)
          (f := fun t : ℝ ↦ poissonPos r (t : ℂ)) 1
        simp_rw [hper] at this
        simpa [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] using this
      rw [h1, h2, h3, add_comm]
    rw [hshift]
    have hsub := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
      (f := fun θ : ℝ ↦
        (r : ℂ) * Complex.exp (I * (θ : ℂ)) / (1 - (r : ℂ) * Complex.exp (I * (θ : ℂ))))
      (c := 2 * Real.pi) (by positivity : 2 * Real.pi ≠ 0)
    have hf_eq : (fun t : ℝ ↦ poissonPos r (t : ℂ)) =
        fun t : ℝ ↦ (r : ℂ) * Complex.exp (I * ((2 * Real.pi * t : ℝ) : ℂ)) /
          (1 - (r : ℂ) * Complex.exp (I * ((2 * Real.pi * t : ℝ) : ℂ))) := by
      ext t; simp only [poissonPos]; congr 2 <;> (congr 1; push_cast; ring)
    rw [hf_eq, hsub, mul_zero, mul_one]
    have hcirc : ∮ w in C(0, 1), ((r : ℂ) / (1 - (r : ℂ) * w)) = 0 :=
      DiffContOnCl.circleIntegral_eq_zero zero_le_one ⟨
        DifferentiableOn.div (differentiableOn_const _)
          ((differentiableOn_const _).sub ((differentiableOn_const _).mul differentiableOn_id))
          fun w hw ↦ one_sub_mul_ne_zero_of_norm_le_one hr0 hr1
            (by rw [Metric.mem_ball, dist_zero_right] at hw; exact hw.le),
        ContinuousOn.div continuousOn_const
          (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
          fun w hw ↦ one_sub_mul_ne_zero_of_norm_le_one hr0 hr1
            (by rwa [closure_ball 0 one_ne_zero, Metric.mem_closedBall, dist_zero_right] at hw)⟩
    have hcirc_eq : ∮ w in C(0, 1), ((r : ℂ) / (1 - (r : ℂ) * w)) =
        I * ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
          (r : ℂ) * Complex.exp (I * (θ : ℂ)) / (1 - (r : ℂ) * Complex.exp (I * (θ : ℂ))) := by
      simp only [circleIntegral, circleMap, deriv_circleMap, zero_add, Complex.ofReal_one, one_mul,
        smul_eq_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_; rw [mul_comm (θ : ℂ) I]; ring
    rw [hcirc_eq] at hcirc
    rw [(mul_eq_zero.mp hcirc).resolve_left Complex.I_ne_zero, smul_zero]
  have hcast_neg : (fun t : ℝ ↦ poissonPos r (-(t : ℂ))) =
      fun t : ℝ ↦ poissonPos r ((-t : ℝ) : ℂ) := by ext t; simp
  have hint_neg : ∫ t : ℝ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), poissonPos r (-(t : ℂ)) = 0 := by
    rw [hcast_neg, intervalIntegral.integral_comp_neg (f := fun t : ℝ ↦ poissonPos r (t : ℂ))]
    simpa [neg_div] using hint_pos
  have hcont_neg : Continuous fun t : ℝ ↦ poissonPos r (-(t : ℂ)) := by
    rw [hcast_neg]; exact hcont_pos.comp continuous_neg
  unfold poissonKernel
  rw [intervalIntegral.integral_add ((continuous_const.intervalIntegrable _ _).add
      (hcont_pos.intervalIntegrable _ _)) (hcont_neg.intervalIntegrable _ _),
    intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
      (hcont_pos.intervalIntegrable _ _), hint_pos, hint_neg]
  simp; norm_num

private lemma tendsto_integral_poissonKernel {φ : ℝ → ℂ}
    (hφ : ContinuousOn φ (Set.Icc (-1 / 2 : ℝ) (1 / 2 : ℝ))) :
    Tendsto (fun r : ℝ ↦ ∫ t : ℝ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), φ t * poissonKernel r (t : ℂ))
      (𝓝[<] 1) (𝓝 (φ 0)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ0, hδ0_pos, hδ0⟩ := Metric.continuousAt_iff.mp
    (hφ.continuousAt (x := 0) (Icc_mem_nhds (by norm_num) (by norm_num))) (ε / 2) (half_pos hε)
  set δ : ℝ := min δ0 (1 / 4)
  have hδ_pos : 0 < δ := lt_min hδ0_pos (by norm_num)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hφ.sub continuousOn_const : ContinuousOn (fun t ↦ φ t - φ 0) _)
  set M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hsin_pos : 0 < Real.sin (Real.pi * δ) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hδ_pos)
      (by nlinarith [Real.pi_pos, min_le_right δ0 (1 / 4)])
  set η : ℝ := min (1 / 2) (ε * Real.sin (Real.pi * δ) ^ 2 / (2 * M'))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  filter_upwards [Ioo_mem_nhdsLT (show 1 - η < 1 by linarith)] with r hr
  have hr_half : 1 / 2 < r := by
    linarith [hr.1, min_le_left (1 / 2 : ℝ) (ε * Real.sin (Real.pi * δ) ^ 2 / (2 * M'))]
  have hr0 : 0 < r := by linarith
  have hr1 : r < 1 := hr.2
  set P : ℝ → ℝ := fun t ↦ (1 - r ^ 2) / ((1 - r) ^ 2 + 4 * r * Real.sin (Real.pi * t) ^ 2)
  have hP_pos : ∀ t : ℝ, 0 ≤ P t := fun t ↦ div_nonneg (by nlinarith) (by positivity)
  have hP_cont : Continuous P := continuous_const.div (by fun_prop) fun t ↦ by positivity
  have hPK : ∀ t : ℝ, poissonKernel r (t : ℂ) = (P t : ℂ) := fun t ↦ poissonKernel_real_eq hr0 hr1 t
  have hP_int : ∫ t : ℝ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), P t = 1 := by
    have h1 := integral_poissonKernel_eq_one hr0 hr1
    simp_rw [hPK] at h1
    exact Complex.ofReal_injective
      ((Complex.ofRealCLM.intervalIntegral_comp_comm
        (hP_cont.intervalIntegrable (μ := volume) (-1 / 2) (1 / 2))).symm.trans h1)
  have hdiff : (∫ t : ℝ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), φ t * poissonKernel r (t : ℂ)) - φ 0 =
      ∫ t : ℝ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (φ t - φ 0) * (P t : ℂ) := by
    simp_rw [hPK]
    have h1 : IntervalIntegrable (fun t : ℝ ↦ φ t * (P t : ℂ)) volume (-1 / 2) (1 / 2) :=
      (hφ.mul (Complex.continuous_ofReal.comp hP_cont).continuousOn).intervalIntegrable_of_Icc
        (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)
    have h2 : IntervalIntegrable (fun t : ℝ ↦ φ 0 * (P t : ℂ)) volume (-1 / 2) (1 / 2) :=
      (continuousOn_const.mul
        (Complex.continuous_ofReal.comp hP_cont).continuousOn).intervalIntegrable_of_Icc
        (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)
    have h0 : ∫ t : ℝ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), φ 0 * (P t : ℂ) = φ 0 := by
      rw [intervalIntegral.integral_const_mul]
      have h2' := Complex.ofRealCLM.intervalIntegral_comp_comm
        (hP_cont.intervalIntegrable (μ := volume) (-1 / 2) (1 / 2))
      change φ 0 * (∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), Complex.ofRealCLM (P t)) = φ 0
      rw [h2', hP_int]; simp
    conv_lhs => rw [← h0]
    rw [← intervalIntegral.integral_sub h1 h2]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [dist_eq_norm, hdiff]
  set tailC : ℝ := M' * ((1 - r ^ 2) / (4 * r * Real.sin (Real.pi * δ) ^ 2))
  have htc : 0 ≤ tailC := mul_nonneg hM'_pos.le (div_nonneg (by nlinarith) (by positivity))
  have hbd : ∀ t ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ),
      ‖(φ t - φ 0) * (P t : ℂ)‖ ≤ (ε / 2) * P t + tailC := by
    intro t ht
    have htIcc : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2 : ℝ) := ⟨ht.1.le, ht.2⟩
    have htabs : |t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [htIcc.1], htIcc.2⟩
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hP_pos t)]
    by_cases htd : |t| < δ
    · have hsmall : ‖φ t - φ 0‖ ≤ ε / 2 := by
        have := hδ0 (by simpa [Real.dist_eq] using lt_of_lt_of_le htd (min_le_left _ _))
        rw [dist_eq_norm] at this; exact this.le
      nlinarith [hP_pos t]
    · have hsin_ge : Real.sin (Real.pi * δ) ≤ |Real.sin (Real.pi * t)| := by
        have habs : |Real.sin (Real.pi * t)| = Real.sin (Real.pi * |t|) := by
          rcases le_total 0 t with ht0 | ht0
          · rw [abs_of_nonneg ht0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
              (by positivity) (by nlinarith [Real.pi_pos, htIcc.2]))]
          · have hsn : 0 ≤ Real.sin (Real.pi * -t) := Real.sin_nonneg_of_nonneg_of_le_pi
              (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos, htIcc.1])
            rw [abs_of_nonpos ht0, mul_neg, Real.sin_neg]
            exact abs_of_nonpos (by rw [mul_neg, Real.sin_neg] at hsn; linarith)
        rw [habs]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two
          (by nlinarith [Real.pi_pos, hδ_pos]) (by nlinarith [htabs, Real.pi_pos])
          (mul_le_mul_of_nonneg_left (le_of_not_gt htd) Real.pi_pos.le)
      have hP_le : P t ≤ (1 - r ^ 2) / (4 * r * Real.sin (Real.pi * δ) ^ 2) := by
        refine div_le_div_of_nonneg_left (by nlinarith) (by positivity) ?_
        have hsq : Real.sin (Real.pi * δ) ^ 2 ≤ Real.sin (Real.pi * t) ^ 2 := by
          rw [← sq_abs (Real.sin (Real.pi * t))]
          exact pow_le_pow_left₀ hsin_pos.le hsin_ge 2
        nlinarith [sq_nonneg (1 - r)]
      have h1 : ‖φ t - φ 0‖ * P t ≤ tailC :=
        mul_le_mul (le_trans (hM t htIcc) (le_max_left _ _)) hP_le (hP_pos t) hM'_pos.le
      nlinarith [hP_pos t, half_pos hε]
  have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
    (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (Eventually.of_forall hbd)
    (((hP_cont.const_mul (ε / 2)).add continuous_const).intervalIntegrable _ _)
  rw [intervalIntegral.integral_add ((hP_cont.const_mul (ε / 2)).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, hP_int, intervalIntegral.integral_const] at hle
  have htail_lt : tailC < ε / 2 := by
    have h1r : 1 - r < ε * Real.sin (Real.pi * δ) ^ 2 / (2 * M') :=
      lt_of_lt_of_le (sub_lt_comm.mp hr.1) (min_le_right _ _)
    have hq : (1 - r ^ 2) / (4 * r * Real.sin (Real.pi * δ) ^ 2) <
        (2 * (1 - r)) / (2 * Real.sin (Real.pi * δ) ^ 2) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos (sub_pos.mpr hr1) (sq_pos_of_pos hsin_pos)]
    have hq2 : (2 * (1 - r)) / (2 * Real.sin (Real.pi * δ) ^ 2) < ε / (2 * M') := by
      rw [mul_div_mul_left _ _ two_ne_zero, div_lt_iff₀ (sq_pos_of_pos hsin_pos)]
      have := (lt_div_iff₀ (by positivity : 0 < 2 * M')).mp h1r
      rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity : 0 < 2 * M')]; linarith
    calc tailC < M' * (ε / (2 * M')) := mul_lt_mul_of_pos_left (lt_trans hq hq2) hM'_pos
      _ = ε / 2 := by field_simp [hM'_pos.ne']
  have hsmul : ((1 / 2 : ℝ) - (-1 / 2 : ℝ)) • tailC = tailC := by norm_num
  rw [hsmul] at hle; linarith

/-- Monotonicity of `halfInt m n` in `m`. -/
lemma halfInt_mono {m₁ m₂ : ℤ} (hm : m₁ ≤ m₂) (n : ℕ) :
    halfInt m₁ n ≤ halfInt m₂ n :=
  div_le_div_of_nonneg_right
    (by linarith [(Int.cast_le.mpr hm : (m₁ : ℝ) ≤ m₂)]) (Nat.cast_nonneg n)

private lemma poissonPos_integral_bound {n : ℕ} (hn : 0 < n) {m₁ m₂ : ℤ} (hm : m₁ ≤ m₂)
    {s r M_vert M_horiz : ℝ} (hs : 0 < s) (hr0 : 0 < r) (hr1 : r < 1)
    (hMv : 0 ≤ M_vert) (hMh : 0 ≤ M_horiz) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Set.Icc (halfInt m₁ n) (halfInt m₂ n) ×ℂ Set.Icc 0 s))
    (hvert : ∀ y ∈ Set.Icc (0 : ℝ) s,
      ‖h ((halfInt m₁ n : ℂ) + (y : ℂ) * I)‖ ≤ M_vert ∧
        ‖h ((halfInt m₂ n : ℂ) + (y : ℂ) * I)‖ ≤ M_vert)
    (htop : ∀ x ∈ Set.Icc (halfInt m₁ n) (halfInt m₂ n),
      ‖h ((x : ℂ) + (s : ℂ) * I)‖ ≤ M_horiz) :
    ‖∫ x : ℝ in halfInt m₁ n..halfInt m₂ n, h (x : ℂ) * poissonPos r ((n : ℂ) * (x : ℂ))‖ ≤
      2 * s * M_vert + (halfInt m₂ n - halfInt m₁ n) *
        (Real.exp (-2 * Real.pi * (n : ℝ) * s) / (1 - Real.exp (-2 * Real.pi * (n : ℝ) * s))) *
        M_horiz := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hab : halfInt m₁ n ≤ halfInt m₂ n := halfInt_mono hm n
  set E : ℝ := Real.exp (-2 * Real.pi * (n : ℝ) * s) / (1 - Real.exp (-2 * Real.pi * (n : ℝ) * s))
  have hP_diff : DifferentiableOn ℂ (fun u : ℂ ↦ poissonPos r ((n : ℂ) * u))
      (Set.Icc (halfInt m₁ n) (halfInt m₂ n) ×ℂ Set.Icc 0 s) := by
    refine DifferentiableOn.div (by fun_prop) (by fun_prop) fun u hu ↦
      one_sub_mul_ne_zero_of_norm_le_one hr0 hr1 ?_
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    have hre : (2 * (Real.pi : ℂ) * I * ((n : ℂ) * u)).re = -2 * Real.pi * (n : ℝ) * u.im := by
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.natCast_re, Complex.natCast_im, Complex.I_re, Complex.I_im,
        Complex.re_ofNat, Complex.im_ofNat]; ring
    rw [hre]; nlinarith [Real.pi_pos, mul_nonneg hn_pos.le hu.2.1]
  have hrect := rect_horiz_sub_bound hab (F := fun u : ℂ ↦ h u * poissonPos r ((n : ℂ) * u))
    (by rw [Set.uIcc_of_le hs.le]; exact hh.mul hP_diff) fun y hy ↦ by
      rw [Set.uIcc_of_le hs.le] at hy
      exact ⟨by rw [norm_mul]; exact le_trans (mul_le_mul (hvert y hy).1
          (poissonPos_halfInt_norm_le hn hr0 m₁ y) (norm_nonneg _) hMv) (by rw [mul_one]),
        by rw [norm_mul]; exact le_trans (mul_le_mul (hvert y hy).2
          (poissonPos_halfInt_norm_le hn hr0 m₂ y) (norm_nonneg _) hMv) (by rw [mul_one])⟩
  simp only [Complex.ofReal_zero, zero_mul, add_zero, sub_zero, abs_of_pos hs] at hrect
  have ht : ‖∫ x : ℝ in halfInt m₁ n..halfInt m₂ n, h ((x : ℂ) + (s : ℂ) * I) *
      poissonPos r ((n : ℂ) * ((x : ℂ) + (s : ℂ) * I))‖ ≤
      (halfInt m₂ n - halfInt m₁ n) * E * M_horiz := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (C := M_horiz * E)
      (f := fun x : ℝ ↦
        h ((x : ℂ) + (s : ℂ) * I) * poissonPos r ((n : ℂ) * ((x : ℂ) + (s : ℂ) * I)))
      (a := halfInt m₁ n) (b := halfInt m₂ n) fun x hx ↦ by
        rw [Set.uIoc_of_le hab] at hx; rw [norm_mul]
        exact mul_le_mul (htop x ⟨hx.1.le, hx.2⟩) (poissonPos_top_norm_le hn hr0 hr1 hs)
          (norm_nonneg _) hMh
    simpa [abs_of_nonneg (sub_nonneg.mpr hab), mul_assoc, mul_comm, mul_left_comm] using this
  have htri := norm_sub_norm_le
    (∫ x : ℝ in halfInt m₁ n..halfInt m₂ n, h (x : ℂ) * poissonPos r ((n : ℂ) * (x : ℂ)))
    (∫ x : ℝ in halfInt m₁ n..halfInt m₂ n, h ((x : ℂ) + (s : ℂ) * I) *
      poissonPos r ((n : ℂ) * ((x : ℂ) + (s : ℂ) * I)))
  linarith

/-- **1D Abel–Plana lattice-sum-to-shifted-integral bound**: compares the lattice sum
`∑ j ∈ Ico m₁ m₂, h (j / n)` with the contour-shifted integral `n * ∫_{a_n}^{b_n} h (x + i η) dx`
for `|η| ≤ s`, where `a_n = halfInt m₁ n` and `b_n = halfInt m₂ n`. -/
private lemma abelPlana_shift_bound_1D {n : ℕ} (hn : 0 < n) {m₁ m₂ : ℤ} (hm : m₁ ≤ m₂)
    {s η M_vert M_horiz : ℝ} (hs : 0 < s) (hη : |η| ≤ s)
    (hMv : 0 ≤ M_vert) (hMh : 0 ≤ M_horiz) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Set.Icc (halfInt m₁ n) (halfInt m₂ n) ×ℂ Set.Icc (-s) s))
    (hvert : ∀ y ∈ Set.Icc (-s) s,
      ‖h ((halfInt m₁ n : ℂ) + (y : ℂ) * I)‖ ≤ M_vert ∧
        ‖h ((halfInt m₂ n : ℂ) + (y : ℂ) * I)‖ ≤ M_vert)
    (hhoriz : ∀ x ∈ Set.Icc (halfInt m₁ n) (halfInt m₂ n),
      ‖h ((x : ℂ) + (-s : ℝ) * I)‖ ≤ M_horiz ∧ ‖h ((x : ℂ) + (s : ℝ) * I)‖ ≤ M_horiz) :
    ‖(∑ j ∈ Finset.Ico m₁ m₂, h (((j : ℝ) / (n : ℝ) : ℝ) : ℂ)) -
        (n : ℂ) * ∫ x : ℝ in halfInt m₁ n..halfInt m₂ n, h ((x : ℂ) + (η : ℂ) * I)‖ ≤
      6 * (n : ℝ) * s * M_vert +
        (n : ℝ) * (halfInt m₂ n - halfInt m₁ n) *
          (2 * Real.exp (-2 * Real.pi * (n : ℝ) * s) /
            (1 - Real.exp (-2 * Real.pi * (n : ℝ) * s))) * M_horiz := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hab : halfInt m₁ n ≤ halfInt m₂ n := halfInt_mono hm n
  have hη_le : -s ≤ η ∧ η ≤ s := abs_le.mp hη
  set E : ℝ := Real.exp (-2 * Real.pi * (n : ℝ) * s) / (1 - Real.exp (-2 * Real.pi * (n : ℝ) * s))
  have hh_real : ContinuousOn (fun x : ℝ ↦ h (x : ℂ)) (Set.Icc (halfInt m₁ n) (halfInt m₂ n)) :=
    hh.continuousOn.comp Complex.continuous_ofReal.continuousOn fun x hx ↦ ⟨hx, by simp [hs.le]⟩
  have hneg_bd : ∀ r : ℝ, 0 < r → r < 1 →
      ‖∫ x : ℝ in halfInt m₁ n..halfInt m₂ n, h (x : ℂ) * poissonPos r (-((n : ℂ) * (x : ℂ)))‖ ≤
        2 * s * M_vert + (halfInt m₂ n - halfInt m₁ n) * E * M_horiz := by
    intro r hr0 hr1
    let g : ℂ → ℂ := fun u ↦ h (-u)
    have ha_neg : -halfInt m₂ n = halfInt (1 - m₂) n := by simp only [halfInt]; push_cast; ring
    have hb_neg : -halfInt m₁ n = halfInt (1 - m₁) n := by simp only [halfInt]; push_cast; ring
    have hrew : (∫ x : ℝ in halfInt m₁ n..halfInt m₂ n,
        h (x : ℂ) * poissonPos r (-((n : ℂ) * (x : ℂ)))) =
        ∫ x : ℝ in halfInt (1 - m₂) n..halfInt (1 - m₁) n,
          g (x : ℂ) * poissonPos r ((n : ℂ) * (x : ℂ)) := by
      rw [← ha_neg, ← hb_neg]
      simpa [g, mul_neg] using intervalIntegral.integral_comp_neg (a := halfInt m₁ n)
        (b := halfInt m₂ n) (f := fun x : ℝ ↦ g (x : ℂ) * poissonPos r ((n : ℂ) * (x : ℂ)))
    rw [hrew]
    have hg_diff : DifferentiableOn ℂ g
        (Set.Icc (halfInt (1 - m₂) n) (halfInt (1 - m₁) n) ×ℂ Set.Icc 0 s) := by
      refine hh.comp differentiable_neg.differentiableOn fun u hu ↦ ?_
      rw [← ha_neg, ← hb_neg] at hu
      exact ⟨⟨by rw [Complex.neg_re]; linarith [hu.1.2], by rw [Complex.neg_re]; linarith [hu.1.1]⟩,
        ⟨by rw [Complex.neg_im]; linarith [hu.2.2], by rw [Complex.neg_im]; linarith [hu.2.1]⟩⟩
    have hbd := poissonPos_integral_bound hn (m₁ := 1 - m₂) (m₂ := 1 - m₁) (by omega) hs hr0 hr1
      hMv hMh hg_diff
      (fun y hy ↦ by
        have h1 : -((halfInt (1 - m₂) n : ℂ) + (y : ℂ) * I) =
            (halfInt m₂ n : ℂ) + ((-y : ℝ) : ℂ) * I := by rw [← ha_neg]; push_cast; ring
        have h2 : -((halfInt (1 - m₁) n : ℂ) + (y : ℂ) * I) =
            (halfInt m₁ n : ℂ) + ((-y : ℝ) : ℂ) * I := by rw [← hb_neg]; push_cast; ring
        exact ⟨by simpa only [g, h1] using (hvert (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩).2,
          by simpa only [g, h2] using (hvert (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩).1⟩)
      (fun x hx ↦ by
        rw [← ha_neg, ← hb_neg] at hx
        have h1 : -((x : ℂ) + (s : ℂ) * I) = ((-x : ℝ) : ℂ) + (-s : ℝ) * I := by push_cast; ring
        simpa only [g, h1] using (hhoriz (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩).1)
    have hdiff : halfInt (1 - m₁) n - halfInt (1 - m₂) n = halfInt m₂ n - halfInt m₁ n := by
      rw [← ha_neg, ← hb_neg]; ring
    rwa [hdiff] at hbd
  have hpois_bd : ∀ r : ℝ, 0 < r → r < 1 →
      ‖(n : ℂ) * (∫ x : ℝ in halfInt m₁ n..halfInt m₂ n,
            h (x : ℂ) * poissonKernel r ((n : ℂ) * (x : ℂ))) -
          (n : ℂ) * ∫ x : ℝ in halfInt m₁ n..halfInt m₂ n, h (x : ℂ)‖ ≤
        4 * (n : ℝ) * s * M_vert + (n : ℝ) * (halfInt m₂ n - halfInt m₁ n) * (2 * E) * M_horiz := by
    intro r hr0 hr1
    have hp_c : Continuous fun x : ℝ ↦ poissonPos r ((n : ℂ) * (x : ℂ)) :=
      Continuous.div (by fun_prop) (by fun_prop) fun x ↦
        one_sub_mul_ne_zero_of_norm_le_one hr0 hr1
          (by simpa [Complex.ofReal_mul] using (norm_exp_two_pi_I_mul ((n : ℝ) * x) 0).le)
    have hn_c : Continuous fun x : ℝ ↦ poissonPos r (-((n : ℂ) * (x : ℂ))) := by
      have heq : (fun x : ℝ ↦ poissonPos r (-((n : ℂ) * (x : ℂ)))) =
          fun x : ℝ ↦ poissonPos r ((n : ℂ) * ((-x : ℝ) : ℂ)) := by ext x; push_cast; ring_nf
      rw [heq]; exact hp_c.comp continuous_neg
    have hmul_int : ∀ {g : ℝ → ℂ}, Continuous g →
        IntervalIntegrable (fun x : ℝ ↦ h (x : ℂ) * g x) volume (halfInt m₁ n) (halfInt m₂ n) :=
      fun hg ↦ (hh_real.mul hg.continuousOn).intervalIntegrable_of_Icc hab
    have hdiff_int : (∫ x : ℝ in halfInt m₁ n..halfInt m₂ n,
          h (x : ℂ) * poissonKernel r ((n : ℂ) * (x : ℂ))) -
        (∫ x : ℝ in halfInt m₁ n..halfInt m₂ n, h (x : ℂ)) =
        (∫ x : ℝ in halfInt m₁ n..halfInt m₂ n, h (x : ℂ) * poissonPos r ((n : ℂ) * (x : ℂ))) +
        (∫ x : ℝ in halfInt m₁ n..halfInt m₂ n,
          h (x : ℂ) * poissonPos r (-((n : ℂ) * (x : ℂ)))) := by
      rw [← intervalIntegral.integral_add (hmul_int hp_c) (hmul_int hn_c),
        ← intervalIntegral.integral_sub
          (hmul_int (show Continuous fun x : ℝ ↦ poissonKernel r ((n : ℂ) * (x : ℂ)) from
            (continuous_const.add hp_c).add hn_c))
          (hh_real.intervalIntegrable_of_Icc hab)]
      congr 1; ext x; simp only [poissonKernel]; ring
    rw [← mul_sub, hdiff_int, norm_mul, Complex.norm_natCast]
    have hpb := poissonPos_integral_bound hn hm hs hr0 hr1 hMv hMh
      (hh.mono fun u hu ↦ ⟨hu.1, ⟨by linarith [hu.2.1], hu.2.2⟩⟩)
      (fun y hy ↦ hvert y ⟨by linarith [hy.1], hy.2⟩) (fun x hx ↦ (hhoriz x hx).2)
    have htri := norm_add_le
      (∫ x : ℝ in halfInt m₁ n..halfInt m₂ n, h (x : ℂ) * poissonPos r ((n : ℂ) * (x : ℂ)))
      (∫ x : ℝ in halfInt m₁ n..halfInt m₂ n, h (x : ℂ) * poissonPos r (-((n : ℂ) * (x : ℂ))))
    nlinarith [hneg_bd r hr0 hr1]
  have hpois_lim : Tendsto (fun r : ℝ ↦ (n : ℂ) * ∫ x : ℝ in halfInt m₁ n..halfInt m₂ n,
        h (x : ℂ) * poissonKernel r ((n : ℂ) * (x : ℂ)))
      (𝓝[<] 1) (𝓝 (∑ j ∈ Finset.Ico m₁ m₂, h (((j : ℝ) / (n : ℝ) : ℝ) : ℂ))) := by
    have hdecomp : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
        (n : ℂ) * ∫ x : ℝ in halfInt m₁ n..halfInt m₂ n,
          h (x : ℂ) * poissonKernel r ((n : ℂ) * (x : ℂ)) =
          ∑ j ∈ Finset.Ico m₁ m₂, ∫ t : ℝ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
            h ((((j : ℝ) + t) / (n : ℝ) : ℝ) : ℂ) * poissonKernel r (t : ℂ) := by
      intro r hr
      set F : ℝ → ℂ := fun x ↦ h (x : ℂ) * poissonKernel r ((n : ℂ) * (x : ℂ))
      have hF_cont : ContinuousOn F (Set.Icc (halfInt m₁ n) (halfInt m₂ n)) := by
        refine hh_real.mul ?_
        have hPK : ∀ x : ℝ, poissonKernel r ((n : ℂ) * (x : ℂ)) =
            (((1 - r ^ 2) / ((1 - r) ^ 2 +
              4 * r * Real.sin (Real.pi * ((n : ℝ) * x)) ^ 2) : ℝ) : ℂ) :=
          fun x ↦ by simpa [Complex.ofReal_mul] using poissonKernel_real_eq hr.1 hr.2 ((n : ℝ) * x)
        simp_rw [hPK]
        exact (Complex.continuous_ofReal.comp (continuous_const.div (by fun_prop) fun x ↦ by
          have := hr.1; have := hr.2; positivity)).continuousOn
      have hsplit_all : ∫ x : ℝ in halfInt m₁ n..halfInt m₂ n, F x =
          ∑ j ∈ Finset.Ico m₁ m₂, ∫ x : ℝ in halfInt j n..halfInt (j + 1) n, F x := by
        have h1 := intervalIntegral.sum_integral_adjacent_intervals
          (a := fun d : ℕ ↦ halfInt (m₁ + d) n) (n := (m₂ - m₁).toNat) (f := F) (μ := volume)
          fun d hd ↦ (hF_cont.mono fun x hx ↦ by
            rw [Set.uIcc_of_le (halfInt_mono (by omega) n)] at hx
            exact ⟨(halfInt_mono (by omega) n).trans hx.1,
              hx.2.trans (halfInt_mono (by omega) n)⟩).intervalIntegrable
        rw [Nat.cast_zero, add_zero, show m₁ + ((m₂ - m₁).toNat : ℤ) = m₂ by omega] at h1
        rw [← h1]
        refine Finset.sum_nbij' (fun d ↦ m₁ + d) (fun j ↦ (j - m₁).toNat)
          (fun d hd ↦ by simp only [Finset.mem_range, Finset.mem_Ico] at hd ⊢; omega)
          (fun j hj ↦ by simp only [Finset.mem_range, Finset.mem_Ico] at hj ⊢; omega)
          (fun d _ ↦ by omega) (fun j hj ↦ by rw [Finset.mem_Ico] at hj; omega)
          fun d _ ↦ by congr 1; simp [add_assoc]
      change (n : ℂ) * ∫ x : ℝ in halfInt m₁ n..halfInt m₂ n, F x = _
      rw [hsplit_all, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsub := intervalIntegral.integral_comp_mul_add (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
        (f := F) (c := (n : ℝ)⁻¹) (d := (j : ℝ) / (n : ℝ)) (inv_ne_zero hn_pos.ne')
      have ha_eq : (n : ℝ)⁻¹ * (-1 / 2 : ℝ) + (j : ℝ) / (n : ℝ) = halfInt j n := by
        simp only [halfInt]; field_simp [hn_pos.ne']; ring
      have hb_eq : (n : ℝ)⁻¹ * (1 / 2 : ℝ) + (j : ℝ) / (n : ℝ) = halfInt (j + 1) n := by
        simp only [halfInt]; push_cast; field_simp [hn_pos.ne']; ring
      rw [ha_eq, hb_eq, inv_inv] at hsub
      have hF_per : ∀ t : ℝ, F ((n : ℝ)⁻¹ * t + (j : ℝ) / (n : ℝ)) =
          h ((((j : ℝ) + t) / (n : ℝ) : ℝ) : ℂ) * poissonKernel r (t : ℂ) := fun t ↦ by
        simp only [F]
        rw [show (n : ℝ)⁻¹ * t + (j : ℝ) / (n : ℝ) = ((j : ℝ) + t) / (n : ℝ) by
          field_simp [hn_pos.ne']; ring]
        congr 1; simp only [poissonKernel, poissonPos]
        have he1 : Complex.exp (2 * (Real.pi : ℂ) * I *
            ((n : ℂ) * ((((j : ℝ) + t) / (n : ℝ) : ℝ) : ℂ))) =
            Complex.exp (2 * (Real.pi : ℂ) * I * (t : ℂ)) := by
          have harg : 2 * (Real.pi : ℂ) * I * ((n : ℂ) * ((((j : ℝ) + t) / (n : ℝ) : ℝ) : ℂ)) =
              2 * (Real.pi : ℂ) * I * (t : ℂ) + (j : ℂ) * (2 * (Real.pi : ℂ) * I) := by
            push_cast; field_simp [Nat.cast_ne_zero.mpr hn.ne']; ring
          rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
        have he2 : Complex.exp (2 * (Real.pi : ℂ) * I *
            -((n : ℂ) * ((((j : ℝ) + t) / (n : ℝ) : ℝ) : ℂ))) =
            Complex.exp (2 * (Real.pi : ℂ) * I * -(t : ℂ)) := by
          rw [mul_neg, Complex.exp_neg, he1, ← Complex.exp_neg, ← mul_neg]
        rw [he1, he2]
      calc (n : ℂ) * ∫ x : ℝ in halfInt j n..halfInt (j + 1) n, F x
          = (n : ℝ) • ∫ x : ℝ in halfInt j n..halfInt (j + 1) n, F x := by
            rw [Complex.real_smul]; simp
        _ = ∫ t : ℝ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), F ((n : ℝ)⁻¹ * t + (j : ℝ) / (n : ℝ)) :=
            hsub.symm
        _ = _ := intervalIntegral.integral_congr fun t _ ↦ hF_per t
    have hsum_lim : Tendsto (fun r : ℝ ↦ ∑ j ∈ Finset.Ico m₁ m₂,
        ∫ t : ℝ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          h ((((j : ℝ) + t) / (n : ℝ) : ℝ) : ℂ) * poissonKernel r (t : ℂ))
        (𝓝[<] 1) (𝓝 (∑ j ∈ Finset.Ico m₁ m₂, h (((j : ℝ) / (n : ℝ) : ℝ) : ℂ))) := by
      have hgen : ∀ T : Finset ℤ, (∀ j ∈ T, Tendsto (fun r : ℝ ↦
          ∫ t : ℝ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
            h ((((j : ℝ) + t) / (n : ℝ) : ℝ) : ℂ) * poissonKernel r (t : ℂ))
          (𝓝[<] 1) (𝓝 (h (((j : ℝ) / (n : ℝ) : ℝ) : ℂ)))) →
          Tendsto (fun r : ℝ ↦ ∑ j ∈ T, ∫ t : ℝ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
            h ((((j : ℝ) + t) / (n : ℝ) : ℝ) : ℂ) * poissonKernel r (t : ℂ))
            (𝓝[<] 1) (𝓝 (∑ j ∈ T, h (((j : ℝ) / (n : ℝ) : ℝ) : ℂ))) := fun T ↦
        Finset.induction_on T (fun _ ↦ by simp) fun j s hj ih hpt ↦ by
          simp_rw [Finset.sum_insert hj]
          exact (hpt j (Finset.mem_insert_self j s)).add
            (ih fun k hk ↦ hpt k (Finset.mem_insert_of_mem hk))
      refine hgen _ fun j hj ↦ ?_
      have hcont_j : ContinuousOn (fun t : ℝ ↦ h ((((j : ℝ) + t) / (n : ℝ) : ℝ) : ℂ))
          (Set.Icc (-1 / 2 : ℝ) (1 / 2 : ℝ)) := by
        refine hh.continuousOn.comp (by fun_prop) fun t ht ↦ ⟨?_, by simp [hs.le]⟩
        rw [Finset.mem_Ico] at hj
        have h1 : (m₁ : ℝ) ≤ j := Int.cast_le.mpr hj.1
        have h2 : (j : ℝ) + 1 ≤ m₂ := by exact_mod_cast hj.2
        exact ⟨div_le_div_of_nonneg_right (by linarith [ht.1]) hn_pos.le,
          div_le_div_of_nonneg_right (by linarith [ht.2]) hn_pos.le⟩
      simpa using tendsto_integral_poissonKernel hcont_j
    exact hsum_lim.congr'
      (by filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr; exact (hdecomp r hr).symm)
  have hreal_bd :
      ‖(∑ j ∈ Finset.Ico m₁ m₂, h (((j : ℝ) / (n : ℝ) : ℝ) : ℂ)) -
          (n : ℂ) * ∫ x : ℝ in halfInt m₁ n..halfInt m₂ n, h (x : ℂ)‖ ≤
        4 * (n : ℝ) * s * M_vert + (n : ℝ) * (halfInt m₂ n - halfInt m₁ n) * (2 * E) * M_horiz :=
    le_of_tendsto ((hpois_lim.sub tendsto_const_nhds).norm)
      (by filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr; exact hpois_bd r hr.1 hr.2)
  have hshift_bd :
      ‖(n : ℂ) * (∫ x : ℝ in halfInt m₁ n..halfInt m₂ n, h (x : ℂ)) -
          (n : ℂ) * (∫ x : ℝ in halfInt m₁ n..halfInt m₂ n, h ((x : ℂ) + (η : ℂ) * I))‖ ≤
        2 * (n : ℝ) * s * M_vert := by
    have hrect := rect_horiz_sub_bound hab
      (hh.mono fun u hu ↦ ⟨hu.1, Set.uIcc_subset_Icc ⟨by linarith, hs.le⟩ hη_le hu.2⟩)
      fun y hy ↦ hvert y (Set.uIcc_subset_Icc ⟨by linarith, hs.le⟩ hη_le hy)
    simp only [Complex.ofReal_zero, zero_mul, add_zero, sub_zero] at hrect
    rw [← mul_sub, norm_mul, Complex.norm_natCast]
    have hle : 2 * |η| * M_vert ≤ 2 * s * M_vert := by nlinarith
    nlinarith
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (∑ j ∈ Finset.Ico m₁ m₂, h (((j : ℝ) / (n : ℝ) : ℝ) : ℂ))
    ((n : ℂ) * ∫ x : ℝ in halfInt m₁ n..halfInt m₂ n, h (x : ℂ))
    ((n : ℂ) * ∫ x : ℝ in halfInt m₁ n..halfInt m₂ n, h ((x : ℂ) + (η : ℂ) * I))
  have h2E : 2 * E = 2 * Real.exp (-2 * Real.pi * (n : ℝ) * s) /
      (1 - Real.exp (-2 * Real.pi * (n : ℝ) * s)) := by simp [E, mul_div_assoc]
  rw [← h2E]; linarith

/-! ### 3. $k$-Dimensional Lattice-to-Shifted-Integral Bound -/

/-- Continuity on a set of a finite sum of functions. -/
lemma continuousOn_sum {ι α E : Type*} [TopologicalSpace α] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] {s : Finset ι} {f : ι → α → E} {t : Set α}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma setIntegral_closedBox_fin_succ {k : ℕ} {a b : Fin (k + 1) → ℝ}
    (hab : ∀ j, a j ≤ b j) {F : (Fin (k + 1) → ℝ) → ℂ}
    (hF : ContinuousOn F (closedBox a b)) :
    (∫ x in closedBox a b, F x =
      ∫ x0 : ℝ in a 0..b 0,
        ∫ x' in closedBox (a ∘ Fin.succ) (b ∘ Fin.succ), F (Fin.cons x0 x')) ∧
    IntervalIntegrable (fun x0 : ℝ ↦
      ∫ x' in closedBox (a ∘ Fin.succ) (b ∘ Fin.succ), F (Fin.cons x0 x'))
      volume (a 0) (b 0) := by
  let μ : ∀ j : Fin (k + 1), Measure ℝ := fun j ↦ volume.restrict (Set.Icc (a j) (b j))
  have hμ : (volume : Measure (Fin (k + 1) → ℝ)).restrict (closedBox a b) = Measure.pi μ := by
    rw [volume_pi, closedBox, Measure.restrict_pi_pi]
  have hμ' : (volume : Measure (Fin k → ℝ)).restrict (closedBox (a ∘ Fin.succ) (b ∘ Fin.succ)) =
      Measure.pi (fun j : Fin k ↦ μ j.succ) := by
    rw [volume_pi, closedBox, Measure.restrict_pi_pi]; rfl
  have hmp := (MeasureTheory.measurePreserving_piFinSuccAbove μ 0).symm
  have hInt : Integrable F (Measure.pi μ) := by
    rw [← hμ]; exact hF.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hInt_prod : Integrable (fun p : ℝ × (Fin k → ℝ) ↦ F (Fin.cons p.1 p.2))
      ((μ 0).prod (Measure.pi fun j : Fin k ↦ μ j.succ)) := by
    have h1 := (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hInt
    simpa [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero,
      Function.comp_def] using h1
  have hFub : ∫ x in closedBox a b, F x =
      ∫ x0 : ℝ in Set.Icc (a 0) (b 0),
        ∫ x' in closedBox (a ∘ Fin.succ) (b ∘ Fin.succ), F (Fin.cons x0 x') := by
    rw [hμ, ← hmp.integral_comp']
    have h2 := MeasureTheory.integral_prod _ hInt_prod
    simpa [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero,
      hμ', μ] using h2
  have hInt0 : IntegrableOn (fun x0 : ℝ ↦
      ∫ x' in closedBox (a ∘ Fin.succ) (b ∘ Fin.succ), F (Fin.cons x0 x'))
      (Set.Icc (a 0) (b 0)) volume := by
    rw [IntegrableOn]; simp_rw [hμ']; exact hInt_prod.integral_prod_left
  refine ⟨?_, (intervalIntegrable_iff_integrableOn_Ioc_of_le (hab 0)).mpr
    (hInt0.mono_set Set.Ioc_subset_Icc_self)⟩
  rw [hFub, MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (hab 0)]

/-- **$k$-dimensional Abel–Plana lattice-sum-to-shifted-integral bound**: compares the lattice sum
over `∏ j, Ico (m₁ j) (m₂ j)` with `n^k` times the contour-shifted box integral over
`closedBox (fun j ↦ halfInt (m₁ j) n) (fun j ↦ halfInt (m₂ j) n)` shifted by `i η` with
`|η j| ≤ s`. -/
theorem abelPlana_shift_bound_pi :
    ∀ {k n : ℕ} (_ : 0 < n) {m₁ m₂ : Fin k → ℤ} (_ : ∀ j, m₁ j ≤ m₂ j)
      {s L M_bdry M_tube : ℝ} (_ : 0 < s) (_ : 1 ≤ L) (_ : 0 ≤ M_bdry) (_ : 0 ≤ M_tube)
      (_ : ∀ j, halfInt (m₂ j) n - halfInt (m₁ j) n ≤ L)
      {η : Fin k → ℝ} (_ : ∀ j, |η j| ≤ s) {H : (Fin k → ℂ) → ℂ}
      (_ : DifferentiableOn ℂ H
        (Set.univ.pi fun j ↦ Set.Icc (halfInt (m₁ j) n) (halfInt (m₂ j) n) ×ℂ Set.Icc (-s) s))
      (_ : ∀ w ∈ Set.univ.pi
          (fun j ↦ Set.Icc (halfInt (m₁ j) n) (halfInt (m₂ j) n) ×ℂ Set.Icc (-s) s),
        (∃ j, (w j).re = halfInt (m₁ j) n ∨ (w j).re = halfInt (m₂ j) n) → ‖H w‖ ≤ M_bdry)
      (_ : ∀ w ∈ Set.univ.pi
          (fun j ↦ Set.Icc (halfInt (m₁ j) n) (halfInt (m₂ j) n) ×ℂ Set.Icc (-s) s),
        ‖H w‖ ≤ M_tube),
      ‖(∑ m ∈ Fintype.piFinset (fun j ↦ Finset.Ico (m₁ j) (m₂ j)),
            H (fun j ↦ (((m j : ℝ) / (n : ℝ) : ℝ) : ℂ))) -
          (n : ℂ) ^ k *
            ∫ x in closedBox (fun j ↦ halfInt (m₁ j) n) (fun j ↦ halfInt (m₂ j) n),
              H (fun j ↦ (x j : ℂ) + (η j : ℂ) * I)‖ ≤
        (k : ℝ) * (n : ℝ) ^ k * L ^ k *
          (6 * s * M_bdry +
            (2 * Real.exp (-2 * Real.pi * (n : ℝ) * s) /
              (1 - Real.exp (-2 * Real.pi * (n : ℝ) * s))) * M_tube) := by
  intro k
  induction k with
  | zero =>
    intro n _ m₁ m₂ _ s L M_bdry M_tube _ _ _ _ _ η _ H _ _ _
    have hvol : (volume (Set.univ : Set (Fin 0 → ℝ))) = 1 :=
      Measure.pi_empty_univ (fun _ : Fin 0 ↦ (volume : Measure ℝ))
    have hcb : closedBox (fun j : Fin 0 ↦ halfInt (m₁ j) n) (fun j ↦ halfInt (m₂ j) n) =
        Set.univ := by ext x; simp [closedBox]
    have hpi : Fintype.piFinset (fun j : Fin 0 ↦ Finset.Ico (m₁ j) (m₂ j)) = {Fin.elim0} := by
      ext m; simp only [Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun _ ↦ Subsingleton.elim m Fin.elim0, fun _ j ↦ j.elim0⟩
    have hfun : ∀ u : Fin 0 → ℂ, u = Fin.elim0 := fun u ↦ Subsingleton.elim u Fin.elim0
    rw [hcb, hpi, Finset.sum_singleton, Measure.restrict_univ,
      show (fun x : Fin 0 → ℝ ↦ H (fun j ↦ (x j : ℂ) + (η j : ℂ) * I)) = fun _ ↦ H Fin.elim0 from
        funext fun _ ↦ congrArg H (hfun _),
      MeasureTheory.integral_const, measureReal_def, hvol, ENNReal.toReal_one, one_smul,
      pow_zero, one_mul, hfun (fun j ↦ _), sub_self, norm_zero]
    simp
  | succ k ih =>
    intro n hn m₁ m₂ hm s L M_bdry M_tube hs hL hMb hMt hLen η hη H hH_diff hH_bdry hH_tube
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    set a : Fin (k + 1) → ℝ := fun j ↦ halfInt (m₁ j) n
    set b : Fin (k + 1) → ℝ := fun j ↦ halfInt (m₂ j) n
    set T : Set (Fin (k + 1) → ℂ) := Set.univ.pi fun j ↦ Set.Icc (a j) (b j) ×ℂ Set.Icc (-s) s
    set L' : Finset (Fin k → ℤ) := Fintype.piFinset fun j ↦ Finset.Ico (m₁ j.succ) (m₂ j.succ)
    set E2 : ℝ := 2 * Real.exp (-2 * Real.pi * (n : ℝ) * s) /
      (1 - Real.exp (-2 * Real.pi * (n : ℝ) * s))
    let g0 : (Fin k → ℤ) → ℝ → ℂ := fun m' x0 ↦
      H (Fin.cons ((x0 : ℂ) + (η 0 : ℂ) * I) fun j ↦ (((m' j : ℝ) / (n : ℝ) : ℝ) : ℂ))
    have hE2_nn : 0 ≤ E2 := by
      have hq : Real.exp (-2 * Real.pi * (n : ℝ) * s) < 1 :=
        Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, mul_pos hn_pos hs])
      exact div_nonneg (by positivity) (by linarith)
    have hsum_split : ∑ m ∈ Fintype.piFinset (fun j ↦ Finset.Ico (m₁ j) (m₂ j)),
          H (fun j ↦ (((m j : ℝ) / (n : ℝ) : ℝ) : ℂ)) =
        ∑ m' ∈ L', ∑ j0 ∈ Finset.Ico (m₁ 0) (m₂ 0),
          H (Fin.cons (((j0 : ℝ) / (n : ℝ) : ℝ) : ℂ)
            (fun j ↦ (((m' j : ℝ) / (n : ℝ) : ℝ) : ℂ))) := by
      rw [← Finset.sum_product (s := L') (t := Finset.Ico (m₁ 0) (m₂ 0))
        (f := fun p : (Fin k → ℤ) × ℤ ↦
          H (Fin.cons (((p.2 : ℝ) / (n : ℝ) : ℝ) : ℂ)
            (fun j ↦ (((p.1 j : ℝ) / (n : ℝ) : ℝ) : ℂ))))]
      refine Finset.sum_nbij' (fun m ↦ (m ∘ Fin.succ, m 0)) (fun p ↦ Fin.cons p.2 p.1)
        (fun m hm ↦ by
          simp only [Fintype.mem_piFinset, Finset.mem_product, L'] at hm ⊢
          exact ⟨fun j ↦ hm j.succ, hm 0⟩)
        (fun p hp ↦ by
          simp only [Finset.mem_product, Fintype.mem_piFinset, L'] at hp ⊢
          exact Fin.cases hp.2 hp.1)
        (fun m _ ↦ Fin.cons_self_tail m)
        (fun p _ ↦ Prod.ext (funext fun j ↦ by simp) (by simp))
        (fun m _ ↦ congrArg H (funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j))
    have hF_cont : ContinuousOn
        (fun x : Fin (k + 1) → ℝ ↦ H (fun j ↦ (x j : ℂ) + (η j : ℂ) * I)) (closedBox a b) :=
      hH_diff.continuousOn.comp (continuous_pi fun j ↦
        (Complex.continuous_ofReal.comp (continuous_apply j)).add continuous_const).continuousOn
        fun x hx j _ ↦ ⟨by simpa using hx j trivial, by
          have := abs_le.mp (hη j); simpa using this⟩
    obtain ⟨hFub, hInt_outer⟩ :=
      setIntegral_closedBox_fin_succ (fun j ↦ halfInt_mono (hm j) n) hF_cont
    have houter_eq : (fun x0 : ℝ ↦ ∫ x' in closedBox (a ∘ Fin.succ) (b ∘ Fin.succ),
          H (fun j ↦ ((Fin.cons (α := fun _ ↦ ℝ) x0 x' j) : ℂ) + (η j : ℂ) * I)) =
        fun x0 : ℝ ↦ ∫ x' in closedBox (a ∘ Fin.succ) (b ∘ Fin.succ),
          H (Fin.cons ((x0 : ℂ) + (η 0 : ℂ) * I) (fun j ↦ (x' j : ℂ) + (η j.succ : ℂ) * I)) :=
      funext fun x0 ↦ MeasureTheory.setIntegral_congr_fun
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun x' _ ↦
          congrArg H (funext fun j ↦ Fin.cases (by simp) (fun _ ↦ by simp) j)
    have hInt_outer' : IntervalIntegrable (fun x0 : ℝ ↦
        ∫ x' in closedBox (a ∘ Fin.succ) (b ∘ Fin.succ),
          H (Fin.cons ((x0 : ℂ) + (η 0 : ℂ) * I) (fun j ↦ (x' j : ℂ) + (η j.succ : ℂ) * I)))
        volume (a 0) (b 0) := by rwa [← houter_eq]
    have hm'_mem : ∀ m' ∈ L', ∀ j : Fin k,
        ((((m' j : ℝ) / (n : ℝ) : ℝ) : ℂ)) ∈ Set.Icc (a j.succ) (b j.succ) ×ℂ Set.Icc (-s) s := by
      intro m' hm' j
      simp only [L', Fintype.mem_piFinset, Finset.mem_Ico] at hm'
      have h1 : (m₁ j.succ : ℝ) ≤ m' j := Int.cast_le.mpr (hm' j).1
      have h2 : (m' j : ℝ) + 1 ≤ m₂ j.succ := by exact_mod_cast (hm' j).2
      exact ⟨⟨div_le_div_of_nonneg_right (by linarith) hn_pos.le,
        div_le_div_of_nonneg_right (by linarith) hn_pos.le⟩, by simp [hs.le]⟩
    have hL'_card : (L'.card : ℝ) ≤ (n : ℝ) ^ k * L ^ k := by
      rw [Fintype.card_piFinset, Nat.cast_prod]
      have hprod : ∏ j : Fin k, ((Finset.Ico (m₁ j.succ) (m₂ j.succ)).card : ℝ) ≤
          ∏ _j : Fin k, ((n : ℝ) * L) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun j _ ↦ ?_
        rw [Int.card_Ico]
        have hcast : (((m₂ j.succ - m₁ j.succ).toNat : ℕ) : ℝ) = (m₂ j.succ : ℝ) - m₁ j.succ := by
          exact_mod_cast Int.toNat_of_nonneg (Int.sub_nonneg.mpr (hm j.succ))
        rw [hcast]
        have hlen : ((m₂ j.succ : ℝ) - m₁ j.succ) / (n : ℝ) ≤ L := by
          have := hLen j.succ
          simp only [halfInt, ← sub_div, sub_sub_sub_cancel_right] at this
          exact this
        exact ((div_le_iff₀ hn_pos).mp hlen).trans_eq (mul_comm _ _)
      exact hprod.trans_eq (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow])
    have hg0_cont : ∀ m' ∈ L', ContinuousOn (g0 m') (Set.Icc (a 0) (b 0)) := fun m' hm' ↦
      hH_diff.continuousOn.comp (continuous_pi fun j ↦
        Fin.cases (Complex.continuous_ofReal.add continuous_const)
          (fun _ ↦ continuous_const) j).continuousOn fun x hx j _ ↦
        Fin.cases ⟨by simpa using hx, by have := abs_le.mp (hη 0); simpa using this⟩
          (fun i ↦ hm'_mem m' hm' i) j
    have hT1 : ‖(∑ m' ∈ L', ∑ j0 ∈ Finset.Ico (m₁ 0) (m₂ 0),
            H (Fin.cons (((j0 : ℝ) / (n : ℝ) : ℝ) : ℂ)
              (fun j ↦ (((m' j : ℝ) / (n : ℝ) : ℝ) : ℂ)))) -
          ∑ m' ∈ L', (n : ℂ) * ∫ x0 : ℝ in a 0..b 0, g0 m' x0‖ ≤
        (n : ℝ) ^ (k + 1) * L ^ (k + 1) * (6 * s * M_bdry + E2 * M_tube) := by
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ m' ∈ L',
          ‖(∑ j0 ∈ Finset.Ico (m₁ 0) (m₂ 0), H (Fin.cons (((j0 : ℝ) / (n : ℝ) : ℝ) : ℂ)
              (fun j ↦ (((m' j : ℝ) / (n : ℝ) : ℝ) : ℂ)))) -
            (n : ℂ) * ∫ x0 : ℝ in a 0..b 0, g0 m' x0‖ ≤
            (n : ℝ) * L * (6 * s * M_bdry + E2 * M_tube) := by
        intro m' hm'
        let h1 : ℂ → ℂ := fun u ↦ H (Fin.cons u fun j ↦ (((m' j : ℝ) / (n : ℝ) : ℝ) : ℂ))
        have hmem : ∀ u ∈ Set.Icc (a 0) (b 0) ×ℂ Set.Icc (-s) s,
            Fin.cons u (fun j ↦ (((m' j : ℝ) / (n : ℝ) : ℝ) : ℂ)) ∈ T := fun u hu j _ ↦
          Fin.cases hu (fun i ↦ hm'_mem m' hm' i) j
        have h1_diff : DifferentiableOn ℂ h1 (Set.Icc (a 0) (b 0) ×ℂ Set.Icc (-s) s) :=
          hH_diff.comp (differentiable_pi.mpr fun j ↦
            Fin.cases differentiable_id (fun _ ↦ differentiable_const _) j).differentiableOn hmem
        have hbd := abelPlana_shift_bound_1D hn (hm 0) hs (hη 0) hMb hMt h1_diff
          (fun y hy ↦ ⟨hH_bdry _ (hmem _ ⟨by
              have hre : ((halfInt (m₁ 0) n : ℂ) + (y : ℂ) * I).re = a 0 := by simp [a, halfInt]
              exact ⟨hre.symm.le, hre.le.trans (halfInt_mono (hm 0) n)⟩, by simpa using hy⟩)
              ⟨0, Or.inl (by simp only [Fin.cons_zero, Complex.add_re, Complex.ofReal_re,
                Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, halfInt]; ring)⟩,
            hH_bdry _ (hmem _ ⟨by
              have hre : ((halfInt (m₂ 0) n : ℂ) + (y : ℂ) * I).re = b 0 := by simp [b, halfInt]
              exact ⟨(halfInt_mono (hm 0) n).trans hre.symm.le, hre.le⟩, by simpa using hy⟩)
              ⟨0, Or.inr (by simp only [Fin.cons_zero, Complex.add_re, Complex.ofReal_re,
                Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, halfInt]; ring)⟩⟩)
          (fun x hx ↦ ⟨hH_tube _ (hmem _ ⟨by simpa using hx, by simp [hs.le]⟩),
            hH_tube _ (hmem _ ⟨by simpa using hx, by simp [hs.le]⟩)⟩)
        have h1L : 6 * (n : ℝ) * s * M_bdry ≤ (n : ℝ) * L * (6 * s * M_bdry) := by
          have : 0 ≤ 6 * (n : ℝ) * s * M_bdry := by positivity
          nlinarith
        have h2L : (n : ℝ) * (b 0 - a 0) * E2 * M_tube ≤ (n : ℝ) * L * (E2 * M_tube) := by
          have : 0 ≤ (n : ℝ) * E2 * M_tube := by positivity
          nlinarith [hLen 0]
        exact hbd.trans (by linarith)
      calc ∑ m' ∈ L', _ ≤ ∑ _m' ∈ L', ((n : ℝ) * L * (6 * s * M_bdry + E2 * M_tube)) :=
            Finset.sum_le_sum hterm
        _ = (L'.card : ℝ) * ((n : ℝ) * L * (6 * s * M_bdry + E2 * M_tube)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((n : ℝ) ^ k * L ^ k) * ((n : ℝ) * L * (6 * s * M_bdry + E2 * M_tube)) :=
            mul_le_mul_of_nonneg_right hL'_card (by positivity)
        _ = _ := by ring
    have hM_mid : ∑ m' ∈ L', (n : ℂ) * ∫ x0 : ℝ in a 0..b 0, g0 m' x0 =
        (n : ℂ) * ∫ x0 : ℝ in a 0..b 0, ∑ m' ∈ L', g0 m' x0 := by
      rw [← Finset.mul_sum]; congr 1
      have hgen : ∀ S : Finset (Fin k → ℤ),
          (∀ m' ∈ S, ContinuousOn (g0 m') (Set.Icc (a 0) (b 0))) →
          ∑ m' ∈ S, ∫ x0 : ℝ in a 0..b 0, g0 m' x0 =
            ∫ x0 : ℝ in a 0..b 0, ∑ m' ∈ S, g0 m' x0 := fun S ↦
        Finset.induction_on S (fun _ ↦ by simp) fun m' S hm' ih hcont ↦ by
          simp_rw [Finset.sum_insert hm']
          rw [ih fun u hu ↦ hcont u (Finset.mem_insert_of_mem hu),
            ← intervalIntegral.integral_add
              ((hcont m' (Finset.mem_insert_self m' S)).intervalIntegrable_of_Icc
                (halfInt_mono (hm 0) n))
              ((continuousOn_sum fun u hu ↦ hcont u (Finset.mem_insert_of_mem hu))
                |>.intervalIntegrable_of_Icc (halfInt_mono (hm 0) n))]
      exact hgen L' hg0_cont
    have hT2 : ‖(n : ℂ) * (∫ x0 : ℝ in a 0..b 0, ∑ m' ∈ L', g0 m' x0) -
          (n : ℂ) ^ (k + 1) * ∫ x0 : ℝ in a 0..b 0,
            ∫ x' in closedBox (a ∘ Fin.succ) (b ∘ Fin.succ),
              H (Fin.cons ((x0 : ℂ) + (η 0 : ℂ) * I)
                (fun j ↦ (x' j : ℂ) + (η j.succ : ℂ) * I))‖ ≤
        (k : ℝ) * (n : ℝ) ^ (k + 1) * L ^ (k + 1) * (6 * s * M_bdry + E2 * M_tube) := by
      have hint_sum : IntervalIntegrable (fun x0 : ℝ ↦ ∑ m' ∈ L', g0 m' x0) volume (a 0) (b 0) :=
        (continuousOn_sum hg0_cont).intervalIntegrable_of_Icc (halfInt_mono (hm 0) n)
      have hrew : (n : ℂ) * (∫ x0 : ℝ in a 0..b 0, ∑ m' ∈ L', g0 m' x0) -
          (n : ℂ) ^ (k + 1) * ∫ x0 : ℝ in a 0..b 0,
            ∫ x' in closedBox (a ∘ Fin.succ) (b ∘ Fin.succ),
              H (Fin.cons ((x0 : ℂ) + (η 0 : ℂ) * I)
                (fun j ↦ (x' j : ℂ) + (η j.succ : ℂ) * I)) =
          (n : ℂ) * ∫ x0 : ℝ in a 0..b 0, ((∑ m' ∈ L', g0 m' x0) -
            (n : ℂ) ^ k * ∫ x' in closedBox (a ∘ Fin.succ) (b ∘ Fin.succ),
              H (Fin.cons ((x0 : ℂ) + (η 0 : ℂ) * I)
                (fun j ↦ (x' j : ℂ) + (η j.succ : ℂ) * I))) := by
        rw [pow_succ', mul_assoc, ← mul_sub, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_sub hint_sum (hInt_outer'.const_mul _)]
      rw [hrew, norm_mul, Complex.norm_natCast]
      have hbd_int := intervalIntegral.norm_integral_le_of_norm_le_const
        (C := (k : ℝ) * (n : ℝ) ^ k * L ^ k * (6 * s * M_bdry + E2 * M_tube))
        (a := a 0) (b := b 0) fun x0 hx0 ↦ by
          rw [Set.uIoc_of_le (halfInt_mono (hm 0) n)] at hx0
          have hx0_mem : ((x0 : ℂ) + (η 0 : ℂ) * I) ∈ Set.Icc (a 0) (b 0) ×ℂ Set.Icc (-s) s :=
            ⟨by simpa using ⟨hx0.1.le, hx0.2⟩, by have := abs_le.mp (hη 0); simpa using this⟩
          refine ih hn (fun j ↦ hm j.succ) hs hL hMb hMt (fun j ↦ hLen j.succ)
            (fun j ↦ hη j.succ) (H := fun w ↦ H (Fin.cons ((x0 : ℂ) + (η 0 : ℂ) * I) w))
            (hH_diff.comp (differentiable_pi.mpr fun j ↦
              Fin.cases (differentiable_const _)
                (fun i ↦ differentiable_apply i) j).differentiableOn
              fun w hw j _ ↦ Fin.cases hx0_mem (fun i ↦ hw i trivial) j)
            (fun w hw ⟨i, hi⟩ ↦ hH_bdry _ (fun j _ ↦ Fin.cases hx0_mem (fun j' ↦ hw j' trivial) j)
              ⟨i.succ, by simpa using hi⟩)
            (fun w hw ↦ hH_tube _ fun j _ ↦ Fin.cases hx0_mem (fun j' ↦ hw j' trivial) j)
      rw [abs_of_nonneg (sub_nonneg.mpr (halfInt_mono (hm 0) n))] at hbd_int
      calc (n : ℝ) * ‖_‖ ≤ (n : ℝ) * (((k : ℝ) * (n : ℝ) ^ k * L ^ k *
              (6 * s * M_bdry + E2 * M_tube)) * (b 0 - a 0)) :=
            mul_le_mul_of_nonneg_left hbd_int hn_pos.le
        _ ≤ (n : ℝ) * (((k : ℝ) * (n : ℝ) ^ k * L ^ k * (6 * s * M_bdry + E2 * M_tube)) * L) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hLen 0) (by positivity)) hn_pos.le
        _ = _ := by ring
    have hFub' : ∫ x in closedBox a b, H (fun j ↦ (x j : ℂ) + (η j : ℂ) * I) =
        ∫ x0 : ℝ in a 0..b 0, ∫ x' in closedBox (a ∘ Fin.succ) (b ∘ Fin.succ),
          H (Fin.cons ((x0 : ℂ) + (η 0 : ℂ) * I)
            (fun j ↦ (x' j : ℂ) + (η j.succ : ℂ) * I)) := by
      rw [hFub, houter_eq]
    rw [hsum_split, hFub']
    rw [hM_mid] at hT1
    have htri := norm_add_le
      ((∑ m' ∈ L', ∑ j0 ∈ Finset.Ico (m₁ 0) (m₂ 0),
          H (Fin.cons (((j0 : ℝ) / (n : ℝ) : ℝ) : ℂ)
            (fun j ↦ (((m' j : ℝ) / (n : ℝ) : ℝ) : ℂ)))) -
        (n : ℂ) * ∫ x0 : ℝ in a 0..b 0, ∑ m' ∈ L', g0 m' x0)
      ((n : ℂ) * (∫ x0 : ℝ in a 0..b 0, ∑ m' ∈ L', g0 m' x0) -
        (n : ℂ) ^ (k + 1) * ∫ x0 : ℝ in a 0..b 0,
          ∫ x' in closedBox (a ∘ Fin.succ) (b ∘ Fin.succ),
            H (Fin.cons ((x0 : ℂ) + (η 0 : ℂ) * I)
              (fun j ↦ (x' j : ℂ) + (η j.succ : ℂ) * I)))
    rw [sub_add_sub_cancel] at htri
    calc ‖_‖ ≤ _ + _ := htri
      _ ≤ (n : ℝ) ^ (k + 1) * L ^ (k + 1) * (6 * s * M_bdry + E2 * M_tube) +
            (k : ℝ) * (n : ℝ) ^ (k + 1) * L ^ (k + 1) * (6 * s * M_bdry + E2 * M_tube) :=
          add_le_add hT1 hT2
      _ = ((k + 1 : ℕ) : ℝ) * (n : ℝ) ^ (k + 1) * L ^ (k + 1) *
            (6 * s * M_bdry + E2 * M_tube) := by push_cast; ring

end Papers.arxiv_2610_40510
