module

/-
Source paper: Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold",
arXiv:2610.40510v2 (2026), Appendix D.2 (Fourier saddle-point core of Lemma D.3).
-/

public import Papers.arxiv_2610_40510.MomentBoundsRate

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Fourier Saddle-Point Asymptotics for Fixed-Density Weights

This core module supplies the characteristic-function uniqueness, uniform cubic Taylor expansion,
and uniform Fourier saddle-point asymptotics underlying **Lemma D.3** (`lem:local-moments`) of
Zejia Chen, Chunyang Wang, and Xinyuan Zhang, *Zero-freeness for Random Regular Graphs up to the
Replica Symmetry Breaking Threshold* (arXiv:2610.40510v2).

## Main declarations

* `saddleCharFn`, `boxVertexCounts`: the tilted edge-marginal characteristic function `χ_{Q^*}(ϑ)`
  and the finite set of integer vertex-count vectors falling in a density box `openBox a b`.
* `norm_saddleCharFn_le_one`, `norm_saddleCharFn_eq_one_iff`: spectral proof that
  `‖χ_{P₀}(ϑ)‖ ≤ 1` with equality on `[-π, π]^k` iff `ϑ = 0` under `LocalSpectrumCond`.
* `fourier_saddle_uniform_limit`: uniform convergence of the rescaled Fourier integral
  `(S / (2π))^{k/2} ∫_{[-π, π]^k} χ_{Q(z)}(ϑ)^{S/2} exp(-i S x(z)ᵀ ϑ) dϑ` to the complex
  Gaussian integral `(2π)^{-k/2} ∫_{ℝ^k} exp(-½ uᵀ V'(z) u) du`.
* `differentiableOn_cube_integral`: holomorphy of parametric integrals over `[-π, π]^k`.
-/

public section

noncomputable section

open Complex Filter Matrix MeasureTheory Metric Set Topology
open scoped BigOperators Finset Matrix

namespace Papers.arxiv_2610_40510

/-! ### 1. Characteristic Function Uniqueness and Elementary Complex Bounds -/

section CharFnAndBounds

/-- Tilted edge-marginal characteristic function
`χ_Q(θ) = ∑_{a,b} Q_{ab} exp(i (θ̃_a + θ̃_b))` with `θ̃_last = 0` (Appendix D.2). -/
@[expose] noncomputable def saddleCharFn {k : ℕ}
    (Q : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (θ : Fin k → ℝ) : ℂ :=
  ∑ a : Fin (k + 1), ∑ b : Fin (k + 1),
    Q a b * Complex.exp (Complex.I * ((zeroExtend θ a + zeroExtend θ b : ℝ) : ℂ))

/-- The finite set of integer vertex-count vectors `v : Fin (k + 1) → ℕ` summing to `n` whose
reduced empirical density `(v_0 / n, …, v_{k-1} / n)` lies in `openBox a b`. -/
@[expose] noncomputable def boxVertexCounts {k : ℕ} (a b : Fin k → ℝ) (n : ℕ) :
    Finset (Fin (k + 1) → ℕ) := by
  classical
  exact (Fintype.piFinset fun _ : Fin (k + 1) ↦ Finset.range (n + 1)).filter
    fun v ↦ (∑ i : Fin (k + 1), v i = n) ∧
      (fun i : Fin k ↦ (v i.castSucc : ℝ) / (n : ℝ)) ∈ openBox a b

private lemma zeroExtend_zero_eq {k : ℕ} (a : Fin (k + 1)) :
    zeroExtend (0 : Fin k → ℝ) a = 0 :=
  Fin.lastCases (by simp [zeroExtend]) (fun i ↦ by simp [zeroExtend]) a

private lemma continuous_zeroExtend {k : ℕ} (a : Fin (k + 1)) :
    Continuous (fun θ : Fin k → ℝ ↦ zeroExtend θ a) :=
  Fin.lastCases (by simpa [zeroExtend] using continuous_const)
    (fun i ↦ by simpa [zeroExtend] using continuous_apply i) a

private lemma continuous_saddleCharFn {k : ℕ} (Q : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) :
    Continuous (fun θ : Fin k → ℝ ↦ saddleCharFn Q θ) :=
  continuousOn_univ.mp <| continuousOn_sum fun a _ ↦ continuousOn_sum fun b _ ↦
    continuousOn_const.mul (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
      (Complex.continuous_ofReal.comp_continuousOn
        ((continuous_zeroExtend a).add (continuous_zeroExtend b)).continuousOn)))

/-- Triangle-inequality upper bound `‖χ_{P₀}(θ)‖ ≤ 1` for a real nonnegative probability matrix. -/
theorem norm_saddleCharFn_le_one {k : ℕ} {P₀ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    (hP_nn : ∀ a b, 0 ≤ P₀ a b) (hP_sum : ∑ a, ∑ b, P₀ a b = 1) (θ : Fin k → ℝ) :
    ‖saddleCharFn (P₀.map ((↑) : ℝ → ℂ)) θ‖ ≤ 1 := by
  calc ‖saddleCharFn (P₀.map ((↑) : ℝ → ℂ)) θ‖
      ≤ ∑ a, ∑ b, ‖(P₀ a b : ℂ) *
          Complex.exp (Complex.I * ((zeroExtend θ a + zeroExtend θ b : ℝ) : ℂ))‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
    _ = ∑ a, ∑ b, P₀ a b := Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hP_nn a b), mul_comm Complex.I,
          Complex.norm_exp_ofReal_mul_I, mul_one]
    _ = 1 := hP_sum

/-- Spectral characterization of equality `‖χ_{P₀}(θ)‖ = 1` on `[-π, π]^k`: under
`LocalSpectrumCond d π₀ P₀` (`2 ≤ d`) and `0 ≤ P₀`, `‖χ_{P₀}(θ)‖ = 1 ↔ θ = 0`. -/
theorem norm_saddleCharFn_eq_one_iff {k d : ℕ} (hd : 2 ≤ d)
    {π₀ : Fin (k + 1) → ℝ} {P₀ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    (hP_nn : ∀ a b, 0 ≤ P₀ a b) (hspec : LocalSpectrumCond d π₀ P₀)
    {θ : Fin k → ℝ} (hθ : ∀ i, θ i ∈ Set.Icc (-Real.pi) Real.pi) :
    ‖saddleCharFn (P₀.map ((↑) : ℝ → ℂ)) θ‖ = 1 ↔ θ = 0 := by
  have hP_sum : ∑ a, ∑ b, P₀ a b = 1 := by simp_rw [hspec.2.2.2.1]; exact hspec.2.1
  constructor
  · intro hnorm
    set χ : ℂ := saddleCharFn (P₀.map ((↑) : ℝ → ℂ)) θ
    set phi : ℝ := χ.arg
    have hχ_eq : χ = Complex.exp ((phi : ℂ) * Complex.I) := by
      simpa [hnorm, phi] using (Complex.norm_mul_exp_arg_mul_I χ).symm
    let θt : Fin (k + 1) → ℝ := zeroExtend θ
    let v : Fin (k + 1) → ℂ := fun a ↦ Complex.exp (((θt a - phi / 2 : ℝ) : ℂ) * Complex.I)
    let u : Fin (k + 1) → ℝ := fun a ↦ (v a).re
    let w : Fin (k + 1) → ℝ := fun a ↦ (v a).im
    have huv : ∀ a, u a ^ 2 + w a ^ 2 = 1 := fun a ↦ by
      have h1 : Complex.normSq (v a) = 1 := by
        rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
      simpa [u, w, Complex.normSq_apply, sq] using h1
    have hsum_v : ∑ a, ∑ b, (P₀ a b : ℂ) * (v a * v b) = 1 := by
      have hmul : Complex.exp (-((phi : ℂ) * Complex.I)) * χ = 1 := by
        rw [hχ_eq, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
      rw [← hmul]; simp only [χ, saddleCharFn, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Matrix.map_apply, mul_left_comm (Complex.exp _)]
      congr 1; simp only [v, θt, ← Complex.exp_add]; congr 1; push_cast; ring
    have hre_v : ∑ a, ∑ b, P₀ a b * (u a * u b - w a * w b) = 1 := by
      have h1 := congrArg Complex.re hsum_v
      rw [Complex.one_re, Complex.re_sum] at h1
      simpa [Complex.re_sum, Complex.re_ofReal_mul, Complex.mul_re, u, w] using h1
    have hquad_zero :
        (1 / 2 : ℝ) * (∑ a, ∑ b, P₀ a b * (u a - u b) ^ 2) +
          (1 / 2 : ℝ) * (∑ a, ∑ b, P₀ a b * (w a + w b) ^ 2) = 0 := by
      have hid : (1 / 2 : ℝ) * (∑ a, ∑ b, P₀ a b * (u a - u b) ^ 2) +
            (1 / 2 : ℝ) * (∑ a, ∑ b, P₀ a b * (w a + w b) ^ 2) =
          ∑ a, ∑ b, P₀ a b * (1 - (u a * u b - w a * w b)) := by
        rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        linear_combination (P₀ a b / 2) * (huv a + huv b)
      rw [hid, Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
        show P₀ a b * (1 - (u a * u b - w a * w b)) = P₀ a b - P₀ a b * (u a * u b - w a * w b) by
          ring]
      simp_rw [Finset.sum_sub_distrib]; rw [hP_sum, hre_v, sub_self]
    have hnn_u : 0 ≤ ∑ a, ∑ b, P₀ a b * (u a - u b) ^ 2 :=
      Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ mul_nonneg (hP_nn a b) (sq_nonneg _)
    have hnn_w : 0 ≤ ∑ a, ∑ b, P₀ a b * (w a + w b) ^ 2 :=
      Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ mul_nonneg (hP_nn a b) (sq_nonneg _)
    have hu_zero : ∑ a, ∑ b, P₀ a b * (u a - u b) ^ 2 = 0 := by linarith
    have hw_zero : ∑ a, ∑ b, P₀ a b * (w a + w b) ^ 2 = 0 := by linarith
    have hw_quad : dotProduct w ((Matrix.diagonal π₀ + P₀).mulVec w) = 0 := by
      have hcol : ∀ b, ∑ a, P₀ a b = π₀ b := fun b ↦ by
        simpa [← hspec.2.2.1.apply b] using hspec.2.2.2.1 b
      have hs1 : ∑ a, ∑ b, P₀ a b * w a ^ 2 = ∑ a, π₀ a * w a ^ 2 :=
        Finset.sum_congr rfl fun a _ ↦ by rw [← Finset.sum_mul, hspec.2.2.2.1 a]
      have hs2 : ∑ a, ∑ b, P₀ a b * w b ^ 2 = ∑ b, π₀ b * w b ^ 2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ ↦ by rw [← Finset.sum_mul, hcol b]
      have hexp : ∑ a, ∑ b, P₀ a b * (w a + w b) ^ 2 =
          (∑ a, ∑ b, P₀ a b * w a ^ 2) + 2 * (∑ a, ∑ b, P₀ a b * w a * w b) +
            ∑ a, ∑ b, P₀ a b * w b ^ 2 := by
        simp_rw [show ∀ a b, P₀ a b * (w a + w b) ^ 2 =
          P₀ a b * w a ^ 2 + 2 * (P₀ a b * w a * w b) + P₀ a b * w b ^ 2 by intros; ring,
          Finset.sum_add_distrib, ← Finset.mul_sum]
      have hrew : dotProduct w ((Matrix.diagonal π₀ + P₀).mulVec w) =
          (1 / 2 : ℝ) * ∑ a, ∑ b, P₀ a b * (w a + w b) ^ 2 := by
        rw [hexp, hs1, hs2, Matrix.add_mulVec, dotProduct_add]
        have hdiag : dotProduct w ((Matrix.diagonal π₀).mulVec w) = ∑ a, π₀ a * w a ^ 2 := by
          simp only [dotProduct, Matrix.mulVec_diagonal]
          exact Finset.sum_congr rfl fun a _ ↦ by ring
        have hPmul : dotProduct w (P₀.mulVec w) = ∑ a, ∑ b, P₀ a b * w a * w b := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
        rw [hdiag, hPmul]; ring
      rw [hrew, hw_zero, mul_zero]
    have hw_eq0 : w = 0 := by
      by_contra hne
      have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp (diag_add_P_posDef hd hspec)).2 hne
      rw [star_trivial] at hpos; linarith
    have hu_eq : ∀ a b, P₀ a b * u b = P₀ a b * u a := fun a b ↦ by
      have ha : ∑ b', P₀ a b' * (u a - u b') ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun a' _ ↦
          Finset.sum_nonneg fun b' _ ↦ mul_nonneg (hP_nn a' b') (sq_nonneg _)).mp hu_zero a
            (Finset.mem_univ a)
      have hab : P₀ a b * (u a - u b) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun b' _ ↦
          mul_nonneg (hP_nn a b') (sq_nonneg _)).mp ha b (Finset.mem_univ b)
      rcases mul_eq_zero.mp hab with h0 | hsq
      · simp [h0]
      · rw [sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)]
    let c : ℝ := ∑ a, π₀ a * u a
    let u' : Fin (k + 1) → ℝ := fun a ↦ u a - c
    have hu'_eq0 : u' = 0 := by
      by_contra hne
      have horth : ∑ a, π₀ a * u' a = 0 := by
        simp only [u', mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hspec.2.1, one_mul, c,
          sub_self]
      have heig : ∀ a, ∑ b, (P₀ a b / π₀ a) * u' b = 1 * u' a := fun a ↦ by
        simp only [one_mul, u', mul_sub, Finset.sum_sub_distrib, div_mul_eq_mul_div,
          ← Finset.sum_div, hu_eq a, ← Finset.sum_mul, hspec.2.2.2.1 a]
        rw [mul_div_cancel_left₀ _ (hspec.1 a).ne', mul_div_cancel_left₀ _ (hspec.1 a).ne']
      have hlt := (hspec.2.2.2.2 1 u' hne horth heig).2
      have : (2 : ℝ) ≤ d := Nat.cast_le.mpr hd; linarith
    have hu_const : ∀ a, u a = c := fun a ↦ sub_eq_zero.mp (congrFun hu'_eq0 a)
    have hv_const : ∀ a, v a = (c : ℂ) := fun a ↦
      Complex.ext (hu_const a) (by simpa [w] using congrFun hw_eq0 a)
    have hc_ne : (c : ℂ) ≠ 0 := by
      have hc2 : c ^ 2 = 1 := by
        have h0 := huv (Fin.last k); rw [hu_const, show w (Fin.last k) = 0 from
          congrFun hw_eq0 (Fin.last k)] at h0; linarith
      exact Complex.ofReal_ne_zero.mpr (by intro h0; rw [h0] at hc2; norm_num at hc2)
    funext i
    have hexp1 : Complex.exp ((θ i : ℂ) * Complex.I) = 1 := by
      have hdiv : v i.castSucc / v (Fin.last k) = 1 := by
        rw [hv_const, hv_const, div_self hc_ne]
      rw [← hdiv]
      simp only [v, θt, zeroExtend, Fin.snoc_castSucc, Fin.snoc_last, ← Complex.exp_sub]
      congr 1; push_cast; ring
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp1
    have hθ_eq : θ i = (m : ℝ) * (2 * Real.pi) := by
      have him := congrArg Complex.im hm
      simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_im,
        Complex.I_re, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat,
        Complex.im_ofNat] at him
      linarith
    have hm0 : m = 0 := by
      have hpi : 0 < Real.pi := Real.pi_pos
      have h1 : (-1 : ℤ) ≤ 2 * m := by
        have : (-1 : ℝ) ≤ 2 * (m : ℝ) := by nlinarith [(hθ i).1, hθ_eq]
        exact_mod_cast this
      have h2 : (2 : ℤ) * m ≤ 1 := by
        have : (2 : ℝ) * (m : ℝ) ≤ 1 := by nlinarith [(hθ i).2, hθ_eq]
        exact_mod_cast this
      omega
    simp [hθ_eq, hm0]
  · rintro rfl
    have h1 : saddleCharFn (P₀.map ((↑) : ℝ → ℂ)) 0 = 1 := by
      simp only [saddleCharFn, zeroExtend_zero_eq, add_zero, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero, mul_one, Matrix.map_apply, ← Complex.ofReal_sum, hP_sum,
        Complex.ofReal_one]
    rw [h1, norm_one]

/-- Elementary cubic Taylor bound for `exp(i t)` on `ℝ`:
`‖exp(i t) - (1 + i t - t^2 / 2)‖ ≤ |t|^3 / 6`. -/
private lemma norm_exp_I_sub_quad_le (t : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ)) - (1 + Complex.I * (t : ℂ) - (t : ℂ) ^ 2 / 2)‖ ≤
      |t| ^ 3 / 6 := by
  have hbound : ∀ r : ℝ, 0 ≤ r →
      ‖Complex.exp (Complex.I * (r : ℂ)) - (1 + Complex.I * (r : ℂ) - (r : ℂ) ^ 2 / 2)‖ ≤
        r ^ 3 / 6 := by
    intro r hr
    let g1 : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * (x : ℂ)) - 1
    let g2 : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * (x : ℂ)) - 1 - Complex.I * (x : ℂ)
    let g3 : ℝ → ℂ := fun x ↦
      Complex.exp (Complex.I * (x : ℂ)) - (1 + Complex.I * (x : ℂ) - (x : ℂ) ^ 2 / 2)
    have hof : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := fun x ↦
      (hasDerivAt_id' (x : ℂ)).comp_ofReal
    have hd_exp : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ Complex.exp (Complex.I * (y : ℂ)))
        (Complex.I * Complex.exp (Complex.I * (x : ℂ))) x := fun x ↦ by
      simpa [mul_comm] using ((hof x).const_mul Complex.I).cexp
    have hg1 : ∀ x ≥ 0, ‖g1 x‖ ≤ x := fun x hx ↦
      image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := g1) (a := 0) (b := x)
        (B := fun y ↦ y) (B' := fun _ ↦ 1)
        (fun y _ ↦ ((hd_exp y).sub_const 1).continuousAt.continuousWithinAt)
        (fun y _ ↦ ((hd_exp y).sub_const 1).hasDerivWithinAt) (by simp [g1])
        continuous_id.continuousOn (fun y _ ↦ (hasDerivAt_id' y).hasDerivWithinAt)
        (fun y _ ↦ by
          rw [norm_mul, Complex.norm_I, one_mul, mul_comm Complex.I,
            Complex.norm_exp_ofReal_mul_I])
        (right_mem_Icc.mpr hx)
    have hg2 : ∀ x ≥ 0, ‖g2 x‖ ≤ x ^ 2 / 2 := fun x hx ↦ by
      have hd2 : ∀ y : ℝ, HasDerivAt g2 (Complex.I * g1 y) y := fun y ↦
        (((hd_exp y).sub_const 1).sub ((hof y).const_mul Complex.I)).congr_deriv
          (by simp [g1]; ring)
      exact image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := g2) (a := 0) (b := x)
        (B := fun y ↦ y ^ 2 / 2) (B' := fun y ↦ y)
        (fun y _ ↦ (hd2 y).continuousAt.continuousWithinAt)
        (fun y _ ↦ (hd2 y).hasDerivWithinAt) (by simp [g2])
        (by fun_prop) (fun y _ ↦
          (((hasDerivAt_pow 2 y).div_const 2).congr_deriv (by ring)).hasDerivWithinAt)
        (fun y hy ↦ by rw [norm_mul, Complex.norm_I, one_mul]; exact hg1 y hy.1)
        (right_mem_Icc.mpr hx)
    have hd3 : ∀ y : ℝ, HasDerivAt g3 (Complex.I * g2 y) y := fun y ↦ by
      have hsq : HasDerivAt (fun z : ℝ ↦ (z : ℂ) ^ 2 / 2) (y : ℂ) y :=
        (((hof y).pow 2).div_const 2).congr_deriv (by simp)
      have hlin : HasDerivAt (fun z : ℝ ↦ (1 : ℂ) + Complex.I * (z : ℂ) - (z : ℂ) ^ 2 / 2)
          (Complex.I - (y : ℂ)) y :=
        (((hof y).const_mul Complex.I).const_add (1 : ℂ) |>.sub hsq).congr_deriv (by ring)
      exact ((hd_exp y).sub hlin).congr_deriv (by
        simp only [g2]; ring_nf; rw [Complex.I_sq]; ring)
    exact image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := g3) (a := 0) (b := r)
      (B := fun y ↦ y ^ 3 / 6) (B' := fun y ↦ y ^ 2 / 2)
      (fun y _ ↦ (hd3 y).continuousAt.continuousWithinAt)
      (fun y _ ↦ (hd3 y).hasDerivWithinAt) (by simp [g3])
      (by fun_prop) (fun y _ ↦
        (((hasDerivAt_pow 3 y).div_const 6).congr_deriv (by ring)).hasDerivWithinAt)
      (fun y hy ↦ by rw [norm_mul, Complex.norm_I, one_mul]; exact hg2 y hy.1)
      (right_mem_Icc.mpr hr)
  rcases le_total 0 t with ht | ht
  · simpa [abs_of_nonneg ht] using hbound t ht
  · have hconj : Complex.exp (Complex.I * (t : ℂ)) - (1 + Complex.I * (t : ℂ) - (t : ℂ) ^ 2 / 2) =
        starRingEnd ℂ (Complex.exp (Complex.I * ((-t : ℝ) : ℂ)) -
          (1 + Complex.I * ((-t : ℝ) : ℂ) - ((-t : ℝ) : ℂ) ^ 2 / 2)) := by
      simp only [map_sub, map_add, map_one, map_mul, map_div₀, map_pow, Complex.conj_I,
        Complex.conj_ofReal, Complex.conj_ofNat, ← Complex.exp_conj]
      push_cast; ring_nf
    rw [hconj, Complex.norm_conj, abs_of_nonpos ht]
    exact hbound (-t) (neg_nonneg.mpr ht)

/-- Elementary cubic Taylor bound for `log (1 + w)` on `‖w‖ ≤ 1 / 2`:
`‖log (1 + w) - (w - w^2 / 2)‖ ≤ ‖w‖^3`. -/
private lemma norm_log_one_add_sub_quad_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖Complex.log (1 + w) - (w - w ^ 2 / 2)‖ ≤ ‖w‖ ^ 3 := by
  let g : ℝ → ℂ := fun t ↦
    Complex.log (1 + (t : ℂ) * w) - ((t : ℂ) * w - ((t : ℂ) * w) ^ 2 / 2)
  have hre : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < (1 + (t : ℂ) * w).re := fun t ht ↦ by
    have hle : ‖(t : ℂ) * w‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      nlinarith [norm_nonneg w, ht.2]
    have h1 := Complex.abs_re_le_norm ((t : ℂ) * w)
    simp only [Complex.add_re, Complex.one_re]; linarith [(abs_le.mp (h1.trans hle)).1]
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt g (w * ((t : ℂ) * w) ^ 2 / (1 + (t : ℂ) * w)) t := fun t ht ↦ by
    have htw : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * w) w t := by
      simpa using ((hasDerivAt_id' (t : ℂ)).comp_ofReal).mul_const w
    have h1w : HasDerivAt (fun s : ℝ ↦ 1 + (s : ℂ) * w) w t := by simpa using htw.const_add 1
    have hlog := (Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (.inl (hre t ht)))).comp
      t h1w
    have hsq : HasDerivAt (fun s : ℝ ↦ ((s : ℂ) * w) ^ 2 / 2) (((t : ℂ) * w) * w) t :=
      ((htw.pow 2).div_const 2).congr_deriv (by ring)
    have hne : 1 + (t : ℂ) * w ≠ 0 := by
      intro h0; have := hre t ht; rw [h0, Complex.zero_re] at this; exact lt_irrefl 0 this
    exact (hlog.sub (htw.sub hsq)).congr_deriv (by field_simp [hne]; ring)
  have hbd := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := g) (a := 0) (b := 1)
    (B := fun t ↦ (2 / 3 : ℝ) * t ^ 3 * ‖w‖ ^ 3) (B' := fun t ↦ 2 * t ^ 2 * ‖w‖ ^ 3)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt) (by simp [g])
    (by fun_prop) (fun t _ ↦
      ((((hasDerivAt_pow 3 t).const_mul (2 / 3 : ℝ)).mul_const
        (‖w‖ ^ 3)).congr_deriv (by ring)).hasDerivWithinAt)
    (fun t ht ↦ by
      have hden : (1 / 2 : ℝ) ≤ ‖1 + (t : ℂ) * w‖ := by
        have h1 : ‖(t : ℂ) * w‖ ≤ 1 / 2 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
          nlinarith [norm_nonneg w, ht.2.le]
        have h2 := norm_sub_norm_le (1 : ℂ) (-((t : ℂ) * w))
        simp only [norm_one, sub_neg_eq_add, norm_neg] at h2; linarith
      rw [norm_div, norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1,
        mul_pow, div_le_iff₀ (by linarith)]
      have hmul : ‖w‖ * (t ^ 2 * ‖w‖ ^ 2) = t ^ 2 * ‖w‖ ^ 3 := by ring
      rw [hmul]
      have hge := mul_le_mul_of_nonneg_left hden
        (show 0 ≤ 2 * t ^ 2 * ‖w‖ ^ 3 by positivity)
      linarith)
    (right_mem_Icc.mpr zero_le_one)
  have hg1 : g 1 = Complex.log (1 + w) - (w - w ^ 2 / 2) := by simp [g]
  rw [hg1] at hbd; nlinarith [pow_nonneg (norm_nonneg w) 3]

/-- Elementary Lipschitz-style bound for complex exponential:
`‖exp A - exp B‖ ≤ exp (max A.re B.re) * ‖A - B‖`. -/
private lemma norm_exp_sub_exp_le (A B : ℂ) :
    ‖Complex.exp A - Complex.exp B‖ ≤ Real.exp (max A.re B.re) * ‖A - B‖ := by
  let g : ℝ → ℂ := fun t ↦ Complex.exp (B + (t : ℂ) * (A - B))
  have hd : ∀ t : ℝ, HasDerivAt g (Complex.exp (B + (t : ℂ) * (A - B)) * (A - B)) t := fun t ↦ by
    simpa [mul_comm] using
      ((((hasDerivAt_id' (t : ℂ)).comp_ofReal).mul_const (A - B)).const_add B).cexp
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g)
    (C := Real.exp (max A.re B.re) * ‖A - B‖)
    (fun t _ ↦ (hd t).hasDerivWithinAt)
    (fun t ht ↦ by
      rw [norm_mul, Complex.norm_exp]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
      have hre : (B + (t : ℂ) * (A - B)).re = (1 - t) * B.re + t * A.re := by
        simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.sub_re]; ring
      rw [hre]; nlinarith [ht.1, ht.2, le_max_left A.re B.re, le_max_right A.re B.re])
    (convex_Icc (0 : ℝ) 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simpa [g] using hmv

/-- Scaling a set integral on `Fin k → ℝ` by `c > 0`. -/
private lemma setIntegral_comp_smul_pi {k : ℕ} {c : ℝ} (hc : 0 < c) (s : Set (Fin k → ℝ))
    (hs : MeasurableSet s) (F : (Fin k → ℝ) → ℂ)
    (hF : AEStronglyMeasurable (s.indicator F) volume) :
    ∫ θ in s, F θ =
      ((c ^ k : ℝ) : ℂ) * ∫ u in (fun u : Fin k → ℝ ↦ c • u) ⁻¹' s, F (c • u) := by
  have hmap : Measure.map (fun u : Fin k → ℝ ↦ c • u) volume =
      ENNReal.ofReal ((c ^ k)⁻¹) • volume := by
    ext t ht
    rw [Measure.map_apply (continuous_const_smul c).measurable ht, smul_apply, smul_eq_mul,
      Measure.addHaar_preimage_smul volume hc.ne' t, Module.finrank_fin_fun,
      abs_of_pos (inv_pos.mpr (pow_pos hc k))]
  have hpre_meas : MeasurableSet ((fun u : Fin k → ℝ ↦ c • u) ⁻¹' s) :=
    (continuous_const_smul c).measurable hs
  rw [← integral_indicator hs, ← integral_indicator hpre_meas]
  have hind : ∀ u : Fin k → ℝ, s.indicator F (c • u) =
      ((fun u : Fin k → ℝ ↦ c • u) ⁻¹' s).indicator (fun u ↦ F (c • u)) u := fun u ↦ by
    by_cases hu : c • u ∈ s <;> simp [Set.indicator, hu]
  have h3 := integral_map (continuous_const_smul c).measurable.aemeasurable (f := s.indicator F)
    (by rw [hmap]; exact hF.smul_measure _)
  rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hc.le k)),
    Complex.real_smul] at h3
  simp_rw [hind] at h3
  calc ∫ θ, s.indicator F θ
      = ((c ^ k : ℝ) : ℂ) * (((c ^ k)⁻¹ : ℝ) : ℂ) * ∫ θ, s.indicator F θ := by
          rw [← Complex.ofReal_mul, mul_inv_cancel₀ (pow_pos hc k).ne', Complex.ofReal_one,
            one_mul]
    _ = ((c ^ k : ℝ) : ℂ) * ∫ u, _ := by rw [mul_assoc, h3]

/-- Auxiliary cubic-times-Gaussian domination bound: `r^3 * exp(-a r^2) ≤ 2 / a^2 + 1`. -/
private lemma cube_mul_exp_neg_sq_le {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) :
    r ^ 3 * Real.exp (-(a * r ^ 2)) ≤ 2 / a ^ 2 + 1 := by
  have hsum := Real.sum_le_exp_of_nonneg (x := a * r ^ 2) (by positivity) 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two,
    Nat.cast_ofNat] at hsum
  have hquad : (a * r ^ 2) ^ 2 / 2 ≤ Real.exp (a * r ^ 2) := by
    nlinarith [mul_nonneg ha.le (sq_nonneg r)]
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  have hr3 : r ^ 3 ≤ r ^ 4 + 1 := by nlinarith [sq_nonneg (r - 1), sq_nonneg r]
  have h1 : 1 ≤ Real.exp (a * r ^ 2) := Real.one_le_exp (by positivity)
  have h2 : r ^ 4 ≤ (2 / a ^ 2) * Real.exp (a * r ^ 2) := by
    have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
    rw [show (a * r ^ 2) ^ 2 / 2 = a ^ 2 * r ^ 4 / 2 by ring] at hquad
    have hmul := mul_le_mul_of_nonneg_left hquad (div_nonneg zero_le_two ha2.le)
    have hsimp : (2 / a ^ 2) * (a ^ 2 * r ^ 4 / 2) = r ^ 4 := by field_simp [ha2.ne']
    linarith
  nlinarith

end CharFnAndBounds

/-! ### 2. Uniform Cubic Taylor Expansion and Fourier Saddle-Point Limit -/

section FourierLimit

/-- Uniform cubic Taylor expansion of `½ log χ_Q(θ) - i xᵀ θ = -½ θᵀ V' θ + O(‖θ‖³)`. -/
private lemma saddleCharFn_taylor_bound {k : ℕ} {M : ℝ} (hM : 1 ≤ M)
    {x : Fin k → ℂ} {Q : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}
    (hQ_symm : Q.IsSymm) (hQ_row : ∀ a, ∑ b, Q a b = simplexLift x a)
    (hx_bd : ∀ i, ‖x i‖ ≤ M) (hQ_bd : ∀ a b, ‖Q a b‖ ≤ M) :
    let V' : Matrix (Fin k) (Fin k) ℂ := leadingMinor (saddleVMat (simplexLift x) Q)
    let K₁ : ℝ := ((k : ℝ) + 1) ^ 2 * M
    let ε₀ : ℝ := (12 * (K₁ + (k : ℝ) * M + 1) ^ 2)⁻¹
    ∀ θ : Fin k → ℝ, ‖θ‖ ≤ ε₀ →
      ‖saddleCharFn Q θ - 1‖ ≤ 1 / 2 ∧
      ‖(1 / 2 : ℂ) * Complex.log (saddleCharFn Q θ) -
          Complex.I * (∑ i : Fin k, x i * (θ i : ℂ)) +
          (1 / 2 : ℂ) * complexQuadForm V' θ‖ ≤
        (18 * (K₁ + (k : ℝ) * M + 1) ^ 3) * ‖θ‖ ^ 3 := by
  intro V' K₁ ε₀ θ hθ
  have hM_nn : 0 ≤ M := by linarith
  have hK₁_nn : 0 ≤ K₁ := by positivity
  have hkM_nn : 0 ≤ (k : ℝ) * M := by positivity
  have hB_pos : (1 : ℝ) ≤ K₁ + (k : ℝ) * M + 1 := by linarith
  have hθ_le1 : ‖θ‖ ≤ 1 := hθ.trans (inv_le_one_of_one_le₀ (by nlinarith))
  have hθ_nn : 0 ≤ ‖θ‖ := norm_nonneg θ
  have hθt_le : ∀ a : Fin (k + 1), |zeroExtend θ a| ≤ ‖θ‖ :=
    Fin.lastCases (by simp [zeroExtend, hθ_nn]) (fun i ↦ by
      simpa [zeroExtend, Real.norm_eq_abs] using norm_le_pi_norm θ i)
  have hQ_sum : ∑ a, ∑ b, Q a b = 1 := by simp_rw [hQ_row]; exact sum_simplexLift x
  let L : ℂ := 2 * Complex.I * ∑ i : Fin k, x i * (θ i : ℂ)
  let Q2 : ℂ := ∑ i : Fin k, ∑ j : Fin k,
    ((Matrix.diagonal (simplexLift x) + Q) i.castSucc j.castSucc) * (θ i : ℂ) * (θ j : ℂ)
  let R1 : ℂ := ∑ a : Fin (k + 1), ∑ b : Fin (k + 1),
    Q a b * (Complex.exp (Complex.I * ((zeroExtend θ a + zeroExtend θ b : ℝ) : ℂ)) -
      (1 + Complex.I * ((zeroExtend θ a + zeroExtend θ b : ℝ) : ℂ) -
        ((zeroExtend θ a + zeroExtend θ b : ℝ) : ℂ) ^ 2 / 2))
  have hQ2_rew : Q2 = (∑ i : Fin k, simplexLift x i.castSucc * (θ i : ℂ) ^ 2) +
      ∑ i : Fin k, ∑ j : Fin k, Q i.castSucc j.castSucc * (θ i : ℂ) * (θ j : ℂ) := by
    simp only [Q2, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by
        simp [Matrix.diagonal_apply_ne _ (Fin.castSucc_injective _ |>.ne hj.symm)])
      (fun h ↦ absurd (Finset.mem_univ i) h)]
    simp [sq]; ring
  have hχ_split : saddleCharFn Q θ - 1 = L - Q2 + R1 := by
    have hlin : ∑ a, ∑ b, Q a b *
        (Complex.I * ((zeroExtend θ a + zeroExtend θ b : ℝ) : ℂ)) = L := by
      have h1 : ∑ a, ∑ b, Q a b * ((zeroExtend θ a : ℝ) : ℂ) = ∑ i : Fin k, x i * (θ i : ℂ) := by
        simp_rw [← Finset.sum_mul, hQ_row]
        rw [Fin.sum_univ_castSucc]; simp [zeroExtend, simplexLift]
      have h2 : ∑ a, ∑ b, Q a b * ((zeroExtend θ b : ℝ) : ℂ) = ∑ i : Fin k, x i * (θ i : ℂ) := by
        rw [Finset.sum_comm]
        simp_rw [show ∀ b a, Q a b = Q b a from fun b a ↦ hQ_symm.apply b a, ← Finset.sum_mul,
          hQ_row]
        rw [Fin.sum_univ_castSucc]; simp [zeroExtend, simplexLift]
      calc ∑ a, ∑ b, Q a b * (Complex.I * ((zeroExtend θ a + zeroExtend θ b : ℝ) : ℂ))
          = Complex.I * ((∑ a, ∑ b, Q a b * ((zeroExtend θ a : ℝ) : ℂ)) +
              ∑ a, ∑ b, Q a b * ((zeroExtend θ b : ℝ) : ℂ)) := by
            rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun b _ ↦ by push_cast; ring
        _ = L := by rw [h1, h2]; simp only [L]; ring
    have hquad : ∑ a, ∑ b, Q a b * (((zeroExtend θ a + zeroExtend θ b : ℝ) : ℂ) ^ 2 / 2) = Q2 := by
      have hsq_a : ∑ a, ∑ b, Q a b * ((zeroExtend θ a : ℝ) : ℂ) ^ 2 =
          ∑ i : Fin k, simplexLift x i.castSucc * (θ i : ℂ) ^ 2 := by
        simp_rw [← Finset.sum_mul, hQ_row]
        rw [Fin.sum_univ_castSucc]; simp [zeroExtend]
      have hsq_b : ∑ a, ∑ b, Q a b * ((zeroExtend θ b : ℝ) : ℂ) ^ 2 =
          ∑ i : Fin k, simplexLift x i.castSucc * (θ i : ℂ) ^ 2 := by
        rw [Finset.sum_comm]
        simp_rw [show ∀ b a, Q a b = Q b a from fun b a ↦ hQ_symm.apply b a, ← Finset.sum_mul,
          hQ_row]
        rw [Fin.sum_univ_castSucc]; simp [zeroExtend]
      have hcross : ∑ a, ∑ b, Q a b * ((zeroExtend θ a : ℝ) : ℂ) * ((zeroExtend θ b : ℝ) : ℂ) =
          ∑ i : Fin k, ∑ j : Fin k, Q i.castSucc j.castSucc * (θ i : ℂ) * (θ j : ℂ) := by
        rw [Fin.sum_univ_castSucc]; simp only [zeroExtend, Fin.snoc_last, Complex.ofReal_zero,
          mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Fin.sum_univ_castSucc]; simp
      calc ∑ a, ∑ b, Q a b * (((zeroExtend θ a + zeroExtend θ b : ℝ) : ℂ) ^ 2 / 2)
          = (1 / 2 : ℂ) * (∑ a, ∑ b, Q a b * ((zeroExtend θ a : ℝ) : ℂ) ^ 2) +
            (∑ a, ∑ b, Q a b * ((zeroExtend θ a : ℝ) : ℂ) * ((zeroExtend θ b : ℝ) : ℂ)) +
            (1 / 2 : ℂ) * (∑ a, ∑ b, Q a b * ((zeroExtend θ b : ℝ) : ℂ) ^ 2) := by
            simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by push_cast; ring
        _ = Q2 := by rw [hsq_a, hsq_b, hcross, hQ2_rew]; ring
    have hsum_split : saddleCharFn Q θ =
        (∑ a, ∑ b, Q a b) +
          (∑ a, ∑ b, Q a b * (Complex.I * ((zeroExtend θ a + zeroExtend θ b : ℝ) : ℂ))) -
          (∑ a, ∑ b, Q a b * (((zeroExtend θ a + zeroExtend θ b : ℝ) : ℂ) ^ 2 / 2)) + R1 := by
      calc saddleCharFn Q θ
          = ∑ a, ∑ b, (Q a b +
              Q a b * (Complex.I * ((zeroExtend θ a + zeroExtend θ b : ℝ) : ℂ)) -
              Q a b * (((zeroExtend θ a + zeroExtend θ b : ℝ) : ℂ) ^ 2 / 2) +
              Q a b * (Complex.exp (Complex.I * ((zeroExtend θ a + zeroExtend θ b : ℝ) : ℂ)) -
                (1 + Complex.I * ((zeroExtend θ a + zeroExtend θ b : ℝ) : ℂ) -
                  ((zeroExtend θ a + zeroExtend θ b : ℝ) : ℂ) ^ 2 / 2))) :=
            Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
        _ = _ := by
            simp only [R1]
            simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hsum_split, hQ_sum, hlin, hquad]; ring
  have hR1_le : ‖R1‖ ≤ (4 / 3 : ℝ) * K₁ * ‖θ‖ ^ 3 := by
    calc ‖R1‖
        ≤ ∑ a : Fin (k + 1), ∑ b : Fin (k + 1),
            ‖Q a b‖ * (|zeroExtend θ a + zeroExtend θ b| ^ 3 / 6) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ ↦ by
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_left (norm_exp_I_sub_quad_le _) (norm_nonneg _)))
      _ ≤ ∑ _a : Fin (k + 1), ∑ _b : Fin (k + 1), M * ((2 * ‖θ‖) ^ 3 / 6) :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ by
            have hab : |zeroExtend θ a + zeroExtend θ b| ≤ 2 * ‖θ‖ :=
              (abs_add_le _ _).trans (by linarith [hθt_le a, hθt_le b])
            exact mul_le_mul (hQ_bd a b)
              (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hab 3) (by positivity))
              (by positivity) hM_nn
      _ = (4 / 3 : ℝ) * K₁ * ‖θ‖ ^ 3 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, K₁]
          push_cast; ring
  have hL_le : ‖L‖ ≤ (2 * (k : ℝ) * M) * ‖θ‖ := by
    have hs : ‖∑ i : Fin k, x i * (θ i : ℂ)‖ ≤ (k : ℝ) * M * ‖θ‖ := by
      calc ‖∑ i : Fin k, x i * (θ i : ℂ)‖
          ≤ ∑ i : Fin k, ‖x i‖ * ‖(θ i : ℂ)‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (norm_mul _ _).le)
        _ ≤ ∑ _i : Fin k, M * ‖θ‖ := Finset.sum_le_sum fun i _ ↦
            mul_le_mul (hx_bd i) (by rw [Complex.norm_real]; exact norm_le_pi_norm θ i)
              (norm_nonneg _) hM_nn
        _ = (k : ℝ) * M * ‖θ‖ := by simp [mul_assoc]
    simp only [L, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]; linarith
  have hQ2_le : ‖Q2‖ ≤ (K₁ + (k : ℝ) * M) * ‖θ‖ ^ 2 := by
    have hdiag : ‖∑ i : Fin k, simplexLift x i.castSucc * (θ i : ℂ) ^ 2‖ ≤
        (k : ℝ) * M * ‖θ‖ ^ 2 := by
      calc ‖∑ i : Fin k, simplexLift x i.castSucc * (θ i : ℂ) ^ 2‖
          ≤ ∑ i : Fin k, ‖x i‖ * ‖(θ i : ℂ)‖ ^ 2 :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
              simp [simplexLift, norm_pow])
        _ ≤ ∑ _i : Fin k, M * ‖θ‖ ^ 2 := Finset.sum_le_sum fun i _ ↦
            mul_le_mul (hx_bd i) (pow_le_pow_left₀ (norm_nonneg _)
              (by rw [Complex.norm_real]; exact norm_le_pi_norm θ i) 2) (by positivity) hM_nn
        _ = (k : ℝ) * M * ‖θ‖ ^ 2 := by simp [mul_assoc]
    have hoff : ‖∑ i : Fin k, ∑ j : Fin k, Q i.castSucc j.castSucc * (θ i : ℂ) * (θ j : ℂ)‖ ≤
        K₁ * ‖θ‖ ^ 2 := by
      calc ‖∑ i : Fin k, ∑ j : Fin k, Q i.castSucc j.castSucc * (θ i : ℂ) * (θ j : ℂ)‖
          ≤ ∑ i : Fin k, ∑ j : Fin k, ‖Q i.castSucc j.castSucc‖ * ‖(θ i : ℂ)‖ * ‖(θ j : ℂ)‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by rw [norm_mul, norm_mul]))
        _ ≤ ∑ _i : Fin k, ∑ _j : Fin k, M * ‖θ‖ * ‖θ‖ :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
              mul_le_mul (mul_le_mul (hQ_bd _ _)
                (by rw [Complex.norm_real]; exact norm_le_pi_norm θ i) (norm_nonneg _) hM_nn)
                (by rw [Complex.norm_real]; exact norm_le_pi_norm θ j) (norm_nonneg _)
                (mul_nonneg hM_nn hθ_nn)
        _ ≤ K₁ * ‖θ‖ ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, K₁]
            nlinarith [sq_nonneg ‖θ‖, hM_nn]
    rw [hQ2_rew]; exact (norm_add_le _ _).trans (by linarith)
  set w : ℂ := saddleCharFn Q θ - 1
  set B : ℝ := K₁ + (k : ℝ) * M + 1
  have hθ2_le : ‖θ‖ ^ 2 ≤ ‖θ‖ := by nlinarith
  have hθ3_le2 : ‖θ‖ ^ 3 ≤ ‖θ‖ ^ 2 := by nlinarith [sq_nonneg ‖θ‖]
  have hw_le3 : ‖w‖ ≤ 3 * B * ‖θ‖ := by
    have h1 : ‖w‖ ≤ ‖L‖ + ‖Q2‖ + ‖R1‖ := by
      rw [show w = L - Q2 + R1 from hχ_split]
      exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    have hR1' : ‖R1‖ ≤ (4 / 3 : ℝ) * K₁ * ‖θ‖ := hR1_le.trans
      (mul_le_mul_of_nonneg_left (hθ3_le2.trans hθ2_le) (by positivity))
    have hQ2' : ‖Q2‖ ≤ (K₁ + (k : ℝ) * M) * ‖θ‖ := hQ2_le.trans
      (mul_le_mul_of_nonneg_left hθ2_le (by linarith))
    nlinarith [h1, hL_le, hQ2', hR1']
  have hw_half : ‖w‖ ≤ 1 / 2 := by
    have hmul : 3 * B * ε₀ ≤ 1 / 2 := by
      simp only [ε₀, B]; rw [mul_inv_le_iff₀ (by positivity)]; nlinarith
    exact hw_le3.trans ((mul_le_mul_of_nonneg_left hθ (by positivity)).trans hmul)
  refine ⟨hw_half, ?_⟩
  have hlog := norm_log_one_add_sub_quad_le hw_half
  rw [show 1 + w = saddleCharFn Q θ by simp [w]] at hlog
  have hV'_eq : complexQuadForm V' θ = Q2 + (1 / 2 : ℂ) * L ^ 2 := by
    have hLsq : (1 / 2 : ℂ) * L ^ 2 =
        ∑ i : Fin k, ∑ j : Fin k, (-2 : ℂ) * (x i * x j) * (θ i : ℂ) * (θ j : ℂ) := by
      have h1 : (1 / 2 : ℂ) * L ^ 2 = -2 * (∑ i : Fin k, x i * (θ i : ℂ)) ^ 2 := by
        simp only [L]; ring_nf; simp [Complex.I_sq]
      rw [h1, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hLsq]; simp only [complexQuadForm, V', leadingMinor, saddleVMat, ofRealVec, dotProduct,
      Matrix.mulVec, Finset.mul_sum, Q2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.vecMulVec_apply, simplexLift, Fin.snoc_castSucc]; ring
  have hident : (1 / 2 : ℂ) * Complex.log (saddleCharFn Q θ) -
      Complex.I * (∑ i : Fin k, x i * (θ i : ℂ)) + (1 / 2 : ℂ) * complexQuadForm V' θ =
      (1 / 2 : ℂ) * (Complex.log (saddleCharFn Q θ) - (w - w ^ 2 / 2)) +
      (1 / 2 : ℂ) * R1 - (1 / 4 : ℂ) * (w ^ 2 - L ^ 2) := by
    rw [hV'_eq, show w = L - Q2 + R1 from hχ_split]; simp only [L]; ring
  have hw2_sub : w ^ 2 - L ^ 2 = (R1 - Q2) * (w + L) := by
    rw [show w = L - Q2 + R1 from hχ_split]; ring
  have hRQ_le : ‖R1 - Q2‖ ≤ (7 / 3 : ℝ) * B * ‖θ‖ ^ 2 := by
    have hR1' : ‖R1‖ ≤ (4 / 3 : ℝ) * K₁ * ‖θ‖ ^ 2 := hR1_le.trans
      (mul_le_mul_of_nonneg_left hθ3_le2 (by positivity))
    have h2 : ‖R1 - Q2‖ ≤ (4 / 3 : ℝ) * K₁ * ‖θ‖ ^ 2 + (K₁ + (k : ℝ) * M) * ‖θ‖ ^ 2 :=
      (norm_sub_le R1 Q2).trans (add_le_add hR1' hQ2_le)
    have hcoef : (4 / 3 : ℝ) * K₁ + (K₁ + (k : ℝ) * M) ≤ (7 / 3 : ℝ) * B := by
      simp only [B]; linarith
    exact h2.trans ((by ring : _ = ((4 / 3 : ℝ) * K₁ + (K₁ + (k : ℝ) * M)) * ‖θ‖ ^ 2).trans_le
      (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)))
  have hwL_le5 : ‖w + L‖ ≤ 5 * B * ‖θ‖ := by
    have h1 := (norm_add_le w L).trans (add_le_add hw_le3 hL_le)
    have hcoef : 3 * B + 2 * (k : ℝ) * M ≤ 5 * B := by simp only [B]; linarith
    exact h1.trans ((by ring : _ = (3 * B + 2 * (k : ℝ) * M) * ‖θ‖).trans_le
      (mul_le_mul_of_nonneg_right hcoef hθ_nn))
  rw [hident]
  calc ‖(1 / 2 : ℂ) * (Complex.log (saddleCharFn Q θ) - (w - w ^ 2 / 2)) +
        (1 / 2 : ℂ) * R1 - (1 / 4 : ℂ) * (w ^ 2 - L ^ 2)‖
      ≤ ‖(1 / 2 : ℂ) * (Complex.log (saddleCharFn Q θ) - (w - w ^ 2 / 2))‖ +
          ‖(1 / 2 : ℂ) * R1‖ + ‖(1 / 4 : ℂ) * (w ^ 2 - L ^ 2)‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ = (1 / 2 : ℝ) * ‖Complex.log (saddleCharFn Q θ) - (w - w ^ 2 / 2)‖ +
          (1 / 2 : ℝ) * ‖R1‖ + (1 / 4 : ℝ) * ‖w ^ 2 - L ^ 2‖ := by
        simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
    _ ≤ (1 / 2 : ℝ) * (3 * B * ‖θ‖) ^ 3 + (1 / 2 : ℝ) * ((4 / 3 : ℝ) * K₁ * ‖θ‖ ^ 3) +
          (1 / 4 : ℝ) * (((7 / 3 : ℝ) * B * ‖θ‖ ^ 2) * (5 * B * ‖θ‖)) := by
        have h1 : ‖Complex.log (saddleCharFn Q θ) - (w - w ^ 2 / 2)‖ ≤ (3 * B * ‖θ‖) ^ 3 :=
          hlog.trans (pow_le_pow_left₀ (norm_nonneg _) hw_le3 3)
        have h2 : ‖w ^ 2 - L ^ 2‖ ≤ ((7 / 3 : ℝ) * B * ‖θ‖ ^ 2) * (5 * B * ‖θ‖) := by
          rw [hw2_sub, norm_mul]
          exact mul_le_mul hRQ_le hwL_le5 (norm_nonneg _) (by positivity)
        linarith
    _ ≤ (18 * B ^ 3) * ‖θ‖ ^ 3 := by
        have hB12 : B ≤ B ^ 2 := by nlinarith [hB_pos]
        have hB2_le : B ^ 2 ≤ B ^ 3 := by nlinarith [hB_pos, sq_nonneg B]
        have hK_le : K₁ ≤ B ^ 3 := (by simp only [B]; linarith : K₁ ≤ B).trans (hB12.trans hB2_le)
        have hcoef : (27 / 2 : ℝ) * B ^ 3 + (2 / 3 : ℝ) * K₁ + (35 / 12 : ℝ) * B ^ 2 ≤
            18 * B ^ 3 := by linarith
        calc (1 / 2 : ℝ) * (3 * B * ‖θ‖) ^ 3 + (1 / 2 : ℝ) * ((4 / 3 : ℝ) * K₁ * ‖θ‖ ^ 3) +
              (1 / 4 : ℝ) * (((7 / 3 : ℝ) * B * ‖θ‖ ^ 2) * (5 * B * ‖θ‖))
            = ((27 / 2 : ℝ) * B ^ 3 + (2 / 3 : ℝ) * K₁ + (35 / 12 : ℝ) * B ^ 2) * ‖θ‖ ^ 3 := by
              ring
          _ ≤ (18 * B ^ 3) * ‖θ‖ ^ 3 :=
              mul_le_mul_of_nonneg_right hcoef (pow_nonneg hθ_nn 3)

/-- Inner-ball rescaled Fourier error bound at a single parameter point `(x, Q)` and `m ≥ 1`. -/
private lemma fourier_inner_error_le {k m : ℕ} (hm : 1 ≤ m) {M c_V ε : ℝ}
    (hM : 1 ≤ M) (hc_V : 0 < c_V) (hε_pos : 0 < ε)
    {x : Fin k → ℂ} {Q : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}
    (hQ_symm : Q.IsSymm) (hQ_row : ∀ a, ∑ b, Q a b = simplexLift x a)
    (hx_bd : ∀ i, ‖x i‖ ≤ M) (hQ_bd : ∀ a b, ‖Q a b‖ ≤ M)
    (hV'_lb : ∀ u : Fin k → ℝ,
      (c_V / 2) * ∑ i : Fin k, u i ^ 2 ≤
        (complexQuadForm (leadingMinor (saddleVMat (simplexLift x) Q)) u).re)
    (hV'_posDef : ((leadingMinor (saddleVMat (simplexLift x) Q)).map Complex.re).PosDef)
    (hε_le_ε₀ : ε ≤ (12 * (((k : ℝ) + 1) ^ 2 * M + (k : ℝ) * M + 1) ^ 2)⁻¹)
    (hε_le_cV : ε ≤ c_V / (8 * (18 * (((k : ℝ) + 1) ^ 2 * M + (k : ℝ) * M + 1) ^ 3))) :
    let V' := leadingMinor (saddleVMat (simplexLift x) Q)
    let C₃ : ℝ := 18 * (((k : ℝ) + 1) ^ 2 * M + (k : ℝ) * M + 1) ^ 3
    let M_cb : ℝ := 2 / (c_V / 16) ^ 2 + 1
    let I₁ : ℝ := ∫ u : Fin k → ℝ, Real.exp (-(c_V / 16) * ∑ i : Fin k, u i ^ 2)
    let I₂ : ℝ := ∫ u : Fin k → ℝ, Real.exp (-(c_V / 8) * ∑ i : Fin k, u i ^ 2)
    ‖((((2 * (m : ℝ)) / (2 * Real.pi)) ^ ((k : ℝ) / 2) : ℝ) : ℂ) *
        (∫ θ in Metric.ball (0 : Fin k → ℝ) ε, (saddleCharFn Q θ) ^ m *
          Complex.exp (-Complex.I * ((2 * m : ℕ) : ℂ) * ∑ i : Fin k, x i * (θ i : ℂ))) -
      (((2 * Real.pi) ^ ((k : ℝ) / 2) : ℝ) : ℂ)⁻¹ *
        ∫ u : Fin k → ℝ, Complex.exp (-(1 / 2 : ℂ) * complexQuadForm V' u)‖ ≤
      ((2 * Real.pi) ^ ((k : ℝ) / 2))⁻¹ *
        (C₃ * M_cb * I₁ / Real.sqrt (2 * (m : ℝ)) +
          Real.exp (-(c_V / 8) * ε ^ 2 * (2 * (m : ℝ))) * I₂) := by
  intro V' C₃ M_cb I₁ I₂
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hS_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  have hsqrtS_pos : 0 < Real.sqrt (2 * (m : ℝ)) := Real.sqrt_pos.mpr hS_pos
  have hpi_pos : 0 < (2 * Real.pi) ^ ((k : ℝ) / 2) := by positivity
  have hC₃_pos : 0 < C₃ := by positivity
  let F : (Fin k → ℝ) → ℂ := fun θ ↦ (saddleCharFn Q θ) ^ m *
    Complex.exp (-Complex.I * ((2 * m : ℕ) : ℂ) * ∑ i : Fin k, x i * (θ i : ℂ))
  let G : (Fin k → ℝ) → ℂ := fun u ↦ Complex.exp (-(1 / 2 : ℂ) * complexQuadForm V' u)
  have hF_cont : Continuous F := ((continuous_saddleCharFn Q).pow m).mul (by fun_prop)
  set s_inv : ℝ := (Real.sqrt (2 * (m : ℝ)))⁻¹
  have hs_inv_pos : 0 < s_inv := inv_pos.mpr hsqrtS_pos
  have hpre_ball : (fun u : Fin k → ℝ ↦ s_inv • u) ⁻¹' Metric.ball 0 ε =
      Metric.ball 0 (ε * Real.sqrt (2 * (m : ℝ))) := by
    ext u; simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, norm_smul,
      Real.norm_of_nonneg hs_inv_pos.le, s_inv, inv_mul_lt_iff₀ hsqrtS_pos, mul_comm ε]
  have hscale : ((((2 * (m : ℝ)) / (2 * Real.pi)) ^ ((k : ℝ) / 2) : ℝ) : ℂ) *
      ∫ θ in Metric.ball (0 : Fin k → ℝ) ε, F θ =
      (((2 * Real.pi) ^ ((k : ℝ) / 2) : ℝ) : ℂ)⁻¹ *
        ∫ u in Metric.ball (0 : Fin k → ℝ) (ε * Real.sqrt (2 * (m : ℝ))), F (s_inv • u) := by
    rw [setIntegral_comp_smul_pi hs_inv_pos _ Metric.isOpen_ball.measurableSet F
      (hF_cont.aestronglyMeasurable.indicator Metric.isOpen_ball.measurableSet), hpre_ball,
      ← mul_assoc]
    congr 1; rw [← Complex.ofReal_inv, ← Complex.ofReal_mul]; congr 1
    have hsk : s_inv ^ k = ((2 * (m : ℝ)) ^ ((k : ℝ) / 2))⁻¹ := by
      rw [show s_inv ^ k = ((Real.sqrt (2 * (m : ℝ))) ^ k)⁻¹ by rw [inv_pow],
        Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hS_pos.le]
      congr 2; ring
    rw [hsk, Real.div_rpow hS_pos.le (by positivity), div_eq_mul_inv, mul_right_comm,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hS_pos _).ne', one_mul]
  have hG_integrable : Integrable G volume := integrable_cexp_neg_half_quadForm hV'_posDef
  have hball_R : MeasurableSet (Metric.ball (0 : Fin k → ℝ) (ε * Real.sqrt (2 * (m : ℝ)))) :=
    Metric.isOpen_ball.measurableSet
  have hFs_int : IntegrableOn (fun u ↦ F (s_inv • u))
      (Metric.ball (0 : Fin k → ℝ) (ε * Real.sqrt (2 * (m : ℝ)))) volume :=
    ((hF_cont.comp (continuous_const_smul s_inv)).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : Fin k → ℝ) (ε * Real.sqrt (2 * (m : ℝ))))).mono_set
      Metric.ball_subset_closedBall
  have hdiff_split : (∫ u in Metric.ball (0 : Fin k → ℝ) (ε * Real.sqrt (2 * (m : ℝ))),
        F (s_inv • u)) - ∫ u : Fin k → ℝ, G u =
      (∫ u in Metric.ball (0 : Fin k → ℝ) (ε * Real.sqrt (2 * (m : ℝ))), (F (s_inv • u) - G u)) -
        ∫ u in (Metric.ball (0 : Fin k → ℝ) (ε * Real.sqrt (2 * (m : ℝ))))ᶜ, G u := by
    rw [integral_sub hFs_int hG_integrable.integrableOn, ← integral_add_compl hball_R hG_integrable]
    ring
  have hnorm_sq : ∀ u : Fin k → ℝ, ‖u‖ ^ 2 ≤ ∑ i : Fin k, u i ^ 2 := fun u ↦ by
    have hle : ‖u‖ ≤ Real.sqrt (∑ i : Fin k, u i ^ 2) :=
      (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ by
        rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
    exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq
      (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hinner_err : ‖∫ u in Metric.ball (0 : Fin k → ℝ) (ε * Real.sqrt (2 * (m : ℝ))),
      (F (s_inv • u) - G u)‖ ≤ C₃ * M_cb * I₁ / Real.sqrt (2 * (m : ℝ)) := by
    have hpt : ∀ u ∈ Metric.ball (0 : Fin k → ℝ) (ε * Real.sqrt (2 * (m : ℝ))),
        ‖F (s_inv • u) - G u‖ ≤ (C₃ * M_cb / Real.sqrt (2 * (m : ℝ))) *
          Real.exp (-(c_V / 16) * ∑ i : Fin k, u i ^ 2) := fun u hu ↦ by
      set θ : Fin k → ℝ := s_inv • u
      have hθn : ‖θ‖ = ‖u‖ / Real.sqrt (2 * (m : ℝ)) := by
        rw [show θ = s_inv • u from rfl, norm_smul, Real.norm_of_nonneg hs_inv_pos.le,
          div_eq_inv_mul]
      have hθ_lt : ‖θ‖ < ε := by
        rw [hθn, div_lt_iff₀ hsqrtS_pos]
        simpa [Metric.mem_ball, dist_zero_right] using hu
      have htay := saddleCharFn_taylor_bound hM hQ_symm hQ_row hx_bd hQ_bd θ
        (hθ_lt.le.trans hε_le_ε₀)
      have hχ_ne : saddleCharFn Q θ ≠ 0 := by
        intro h0; have := htay.1; rw [h0, zero_sub, norm_neg, norm_one] at this; norm_num at this
      let A : ℂ := ((2 * m : ℕ) : ℂ) * ((1 / 2 : ℂ) * Complex.log (saddleCharFn Q θ) -
        Complex.I * ∑ i : Fin k, x i * (θ i : ℂ))
      let B_u : ℂ := -(1 / 2 : ℂ) * complexQuadForm V' u
      have hFA : F θ = Complex.exp A := by
        have h1 : Complex.exp (((2 * m : ℕ) : ℂ) * ((1 / 2 : ℂ) * Complex.log (saddleCharFn Q θ))) =
            (saddleCharFn Q θ) ^ m := by
          rw [show ((2 * m : ℕ) : ℂ) * ((1 / 2 : ℂ) * Complex.log (saddleCharFn Q θ)) =
              (m : ℕ) * Complex.log (saddleCharFn Q θ) by push_cast; ring,
            Complex.exp_nat_mul, Complex.exp_log hχ_ne]
        dsimp only [F, A]
        rw [mul_sub, Complex.exp_sub, h1, div_eq_mul_inv, ← Complex.exp_neg]
        congr 2; ring
      have hquad_scale : ((2 * m : ℕ) : ℂ) * ((1 / 2 : ℂ) * complexQuadForm V' θ) = -B_u := by
        have hq : complexQuadForm V' θ = ((s_inv ^ 2 : ℝ) : ℂ) * complexQuadForm V' u := by
          simp only [complexQuadForm, θ, ofRealVec, Pi.smul_apply, smul_eq_mul, dotProduct,
            Matrix.mulVec, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          push_cast; ring
        have hs2 : ((2 * m : ℕ) : ℂ) * ((s_inv ^ 2 : ℝ) : ℂ) = 1 := by
          have : (2 * (m : ℝ)) * s_inv ^ 2 = 1 := by
            simp only [s_inv, inv_pow, Real.sq_sqrt hS_pos.le]; exact mul_inv_cancel₀ hS_pos.ne'
          exact_mod_cast this
        rw [hq]; simp only [B_u]; linear_combination (1 / 2 : ℂ) * complexQuadForm V' u * hs2
      have hAB_le : ‖A - B_u‖ ≤ C₃ * ‖u‖ ^ 3 / Real.sqrt (2 * (m : ℝ)) := by
        have hsub : A - B_u = ((2 * m : ℕ) : ℂ) * ((1 / 2 : ℂ) * Complex.log (saddleCharFn Q θ) -
            Complex.I * ∑ i : Fin k, x i * (θ i : ℂ) + (1 / 2 : ℂ) * complexQuadForm V' θ) := by
          rw [mul_add, hquad_scale]; ring
        rw [hsub, norm_mul, Complex.norm_natCast, Nat.cast_mul, Nat.cast_ofNat]
        calc (2 * (m : ℝ)) * ‖_‖
            ≤ (2 * (m : ℝ)) * (C₃ * ‖θ‖ ^ 3) := mul_le_mul_of_nonneg_left htay.2 hS_pos.le
          _ = C₃ * ‖u‖ ^ 3 / Real.sqrt (2 * (m : ℝ)) := by
              rw [hθn, div_pow, show Real.sqrt (2 * (m : ℝ)) ^ 3 =
                (2 * (m : ℝ)) * Real.sqrt (2 * (m : ℝ)) by
                rw [pow_succ, Real.sq_sqrt hS_pos.le]]
              field_simp [hS_pos.ne', hsqrtS_pos.ne']
      have hBre : B_u.re ≤ -(c_V / 4) * ∑ i : Fin k, u i ^ 2 := by
        have h1 : B_u.re = -(1 / 2 : ℝ) * (complexQuadForm V' u).re := by simp [B_u, Complex.mul_re]
        rw [h1]; linarith [hV'_lb u]
      have hAre : A.re ≤ -(c_V / 8) * ∑ i : Fin k, u i ^ 2 := by
        have h1 : A.re - B_u.re ≤ ‖A - B_u‖ := Complex.re_le_norm (A - B_u)
        have h2 : ‖A - B_u‖ ≤ (c_V / 8) * ∑ i : Fin k, u i ^ 2 := by
          have hu_lt : ‖u‖ / Real.sqrt (2 * (m : ℝ)) ≤ c_V / (8 * C₃) :=
            hθn ▸ hθ_lt.le.trans hε_le_cV
          calc ‖A - B_u‖ ≤ C₃ * ‖u‖ ^ 3 / Real.sqrt (2 * (m : ℝ)) := hAB_le
            _ = (C₃ * (‖u‖ / Real.sqrt (2 * (m : ℝ)))) * ‖u‖ ^ 2 := by ring
            _ ≤ (C₃ * (c_V / (8 * C₃))) * ∑ i : Fin k, u i ^ 2 :=
                mul_le_mul (mul_le_mul_of_nonneg_left hu_lt hC₃_pos.le) (hnorm_sq u)
                  (sq_nonneg _) (by positivity)
            _ = (c_V / 8) * ∑ i : Fin k, u i ^ 2 := by field_simp [hC₃_pos.ne']
        linarith
      have hmax : max A.re B_u.re ≤ -(c_V / 8) * ∑ i : Fin k, u i ^ 2 :=
        max_le hAre (by
          have hnn : 0 ≤ ∑ i : Fin k, u i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          nlinarith)
      rw [hFA]
      calc ‖Complex.exp A - G u‖
          ≤ Real.exp (max A.re B_u.re) * ‖A - B_u‖ := norm_exp_sub_exp_le A B_u
        _ ≤ Real.exp (-(c_V / 8) * ∑ i : Fin k, u i ^ 2) *
              (C₃ * ‖u‖ ^ 3 / Real.sqrt (2 * (m : ℝ))) :=
            mul_le_mul (Real.exp_le_exp.mpr hmax) hAB_le (norm_nonneg _) (Real.exp_pos _).le
        _ = (C₃ / Real.sqrt (2 * (m : ℝ))) *
              (‖u‖ ^ 3 * Real.exp (-(c_V / 16) * ∑ i : Fin k, u i ^ 2)) *
              Real.exp (-(c_V / 16) * ∑ i : Fin k, u i ^ 2) := by
            have hsum_exp : Real.exp (-(c_V / 16) * ∑ i : Fin k, u i ^ 2) *
                Real.exp (-(c_V / 16) * ∑ i : Fin k, u i ^ 2) =
                Real.exp (-(c_V / 8) * ∑ i : Fin k, u i ^ 2) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [← hsum_exp]; ring
        _ ≤ (C₃ / Real.sqrt (2 * (m : ℝ))) * M_cb *
              Real.exp (-(c_V / 16) * ∑ i : Fin k, u i ^ 2) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
              (Real.exp_pos _).le
            calc ‖u‖ ^ 3 * Real.exp (-(c_V / 16) * ∑ i : Fin k, u i ^ 2)
                ≤ ‖u‖ ^ 3 * Real.exp (-((c_V / 16) * ‖u‖ ^ 2)) :=
                  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hnorm_sq u]))
                    (pow_nonneg (norm_nonneg _) 3)
              _ ≤ M_cb := cube_mul_exp_neg_sq_le (by positivity) (norm_nonneg _)
        _ = (C₃ * M_cb / Real.sqrt (2 * (m : ℝ))) *
              Real.exp (-(c_V / 16) * ∑ i : Fin k, u i ^ 2) := by ring
    calc ‖∫ u in Metric.ball (0 : Fin k → ℝ) (ε * Real.sqrt (2 * (m : ℝ))), (F (s_inv • u) - G u)‖
        ≤ ∫ u in Metric.ball (0 : Fin k → ℝ) (ε * Real.sqrt (2 * (m : ℝ))), ‖F (s_inv • u) - G u‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ u in Metric.ball (0 : Fin k → ℝ) (ε * Real.sqrt (2 * (m : ℝ))),
            (C₃ * M_cb / Real.sqrt (2 * (m : ℝ))) *
              Real.exp (-(c_V / 16) * ∑ i : Fin k, u i ^ 2) :=
          setIntegral_mono_on (hFs_int.sub hG_integrable.integrableOn).norm
            ((integrable_exp_neg_mul_sum_sq (c := c_V / 16)
              (by positivity)).const_mul _).integrableOn
            hball_R hpt
      _ ≤ ∫ u : Fin k → ℝ, (C₃ * M_cb / Real.sqrt (2 * (m : ℝ))) *
            Real.exp (-(c_V / 16) * ∑ i : Fin k, u i ^ 2) :=
          setIntegral_le_integral
            ((integrable_exp_neg_mul_sum_sq (c := c_V / 16) (by positivity)).const_mul _)
            (Filter.Eventually.of_forall fun _ ↦ by positivity)
      _ = C₃ * M_cb * I₁ / Real.sqrt (2 * (m : ℝ)) := by
          rw [integral_const_mul]; simp only [I₁]; ring
  have htailG_err : ‖∫ u in (Metric.ball (0 : Fin k → ℝ) (ε * Real.sqrt (2 * (m : ℝ))))ᶜ, G u‖ ≤
      Real.exp (-(c_V / 8) * ε ^ 2 * (2 * (m : ℝ))) * I₂ := by
    have hpt : ∀ u ∈ (Metric.ball (0 : Fin k → ℝ) (ε * Real.sqrt (2 * (m : ℝ))))ᶜ,
        ‖G u‖ ≤ Real.exp (-(c_V / 8) * ε ^ 2 * (2 * (m : ℝ))) *
          Real.exp (-(c_V / 8) * ∑ i : Fin k, u i ^ 2) := fun u hu ↦ by
      have hge : ε * Real.sqrt (2 * (m : ℝ)) ≤ ‖u‖ := by
        simpa [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right] using hu
      have hsq_ge : ε ^ 2 * (2 * (m : ℝ)) ≤ ∑ i : Fin k, u i ^ 2 := by
        calc ε ^ 2 * (2 * (m : ℝ)) = (ε * Real.sqrt (2 * (m : ℝ))) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt hS_pos.le]
          _ ≤ ‖u‖ ^ 2 := pow_le_pow_left₀ (by positivity) hge 2
          _ ≤ ∑ i : Fin k, u i ^ 2 := hnorm_sq u
      rw [show ‖G u‖ = Real.exp (-(1 / 2 : ℝ) * (complexQuadForm V' u).re) by
          simp [G, Complex.norm_exp, Complex.mul_re], ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [hV'_lb u])
    calc ‖∫ u in (Metric.ball (0 : Fin k → ℝ) (ε * Real.sqrt (2 * (m : ℝ))))ᶜ, G u‖
        ≤ ∫ u in (Metric.ball (0 : Fin k → ℝ) (ε * Real.sqrt (2 * (m : ℝ))))ᶜ, ‖G u‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ u in (Metric.ball (0 : Fin k → ℝ) (ε * Real.sqrt (2 * (m : ℝ))))ᶜ,
            Real.exp (-(c_V / 8) * ε ^ 2 * (2 * (m : ℝ))) *
              Real.exp (-(c_V / 8) * ∑ i : Fin k, u i ^ 2) :=
          setIntegral_mono_on hG_integrable.norm.integrableOn
            ((integrable_exp_neg_mul_sum_sq (c := c_V / 8)
              (by positivity)).const_mul _).integrableOn
            hball_R.compl hpt
      _ ≤ ∫ u : Fin k → ℝ, Real.exp (-(c_V / 8) * ε ^ 2 * (2 * (m : ℝ))) *
            Real.exp (-(c_V / 8) * ∑ i : Fin k, u i ^ 2) :=
          setIntegral_le_integral
            ((integrable_exp_neg_mul_sum_sq (c := c_V / 8) (by positivity)).const_mul _)
            (Filter.Eventually.of_forall fun _ ↦ by positivity)
      _ = Real.exp (-(c_V / 8) * ε ^ 2 * (2 * (m : ℝ))) * I₂ := integral_const_mul _ _
  change ‖((((2 * (m : ℝ)) / (2 * Real.pi)) ^ ((k : ℝ) / 2) : ℝ) : ℂ) *
      (∫ θ in Metric.ball (0 : Fin k → ℝ) ε, F θ) -
    (((2 * Real.pi) ^ ((k : ℝ) / 2) : ℝ) : ℂ)⁻¹ * ∫ u : Fin k → ℝ, G u‖ ≤ _
  rw [hscale, ← mul_sub, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hpi_pos.le, hdiff_split]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hinner_err htailG_err))
    (by positivity)

/-- Outer-tail bound on `[-π, π]^k \ ball 0 ε` for the rescaled Fourier integral. -/
private lemma fourier_outer_error_le {k m : ℕ} {ε q_ε : ℝ} (hq_nn : 0 ≤ q_ε)
    {x : Fin k → ℂ} {Q : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}
    (htail : ∀ θ ∈ (Set.pi Set.univ fun _ : Fin k ↦ Set.Icc (-Real.pi) Real.pi) \ Metric.ball 0 ε,
      ‖saddleCharFn Q θ‖ * Real.exp (2 * ∑ i : Fin k, (x i).im * θ i) ≤ q_ε) :
    let cube : Set (Fin k → ℝ) := Set.pi Set.univ fun _ : Fin k ↦ Set.Icc (-Real.pi) Real.pi
    ‖((((2 * (m : ℝ)) / (2 * Real.pi)) ^ ((k : ℝ) / 2) : ℝ) : ℂ) *
      ∫ θ in cube \ Metric.ball 0 ε, (saddleCharFn Q θ) ^ m *
        Complex.exp (-Complex.I * ((2 * m : ℕ) : ℂ) * ∑ i : Fin k, x i * (θ i : ℂ))‖ ≤
      ((2 * (m : ℝ)) / (2 * Real.pi)) ^ ((k : ℝ) / 2) * ((2 * Real.pi) ^ k * q_ε ^ m) := by
  intro cube
  have hcube_cpt : IsCompact cube := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hvol_cube : volume.real cube = (2 * Real.pi) ^ k := by
    rw [measureReal_def, show (volume : Measure (Fin k → ℝ)) = Measure.pi fun _ : Fin k ↦ volume
      from rfl, Measure.pi_pi]
    simp only [Real.volume_Icc, sub_neg_eq_add, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi + Real.pi)]
    ring
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hpt : ∀ θ ∈ cube \ Metric.ball 0 ε,
      ‖(saddleCharFn Q θ) ^ m *
        Complex.exp (-Complex.I * ((2 * m : ℕ) : ℂ) * ∑ i : Fin k, x i * (θ i : ℂ))‖ ≤
        q_ε ^ m := fun θ hθ ↦ by
    have hre : (-Complex.I * ((2 * m : ℕ) : ℂ) * ∑ i : Fin k, x i * (θ i : ℂ)).re =
        (m : ℝ) * (2 * ∑ i : Fin k, (x i).im * θ i) := by
      rw [Finset.mul_sum, Complex.re_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Complex.mul_re, Complex.mul_im]; ring
    rw [norm_mul, norm_pow, Complex.norm_exp, hre, Real.exp_nat_mul, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) (htail θ hθ) m
  have hnorm := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (s := cube \ Metric.ball 0 ε) (C := q_ε ^ m)
    (measure_lt_top_of_subset Set.sdiff_subset hcube_cpt.measure_lt_top.ne) hpt
  rw [mul_comm ((2 * Real.pi) ^ k)]
  refine hnorm.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hq_nn m))
  rw [← hvol_cube]; exact measureReal_mono Set.sdiff_subset hcube_cpt.measure_lt_top.ne

/-- Continuity of the complex multivariate Gaussian integral `z ↦ ∫ exp(-½ uᵀ V'(z) u) du` on an
open set `W₁` where `Re (uᵀ V'(z) u) ≥ (c_V / 2) ∑ u_i^2`. -/
private lemma continuousOn_gaussian_quadForm {k : ℕ} {E : Type*} [TopologicalSpace E]
    [FirstCountableTopology E] {W₁ : Set E} (hW₁ : IsOpen W₁)
    {V' : E → Matrix (Fin k) (Fin k) ℂ} (hV'_cont : ∀ i j, ContinuousOn (fun z ↦ V' z i j) W₁)
    {c_V : ℝ} (hc_V : 0 < c_V)
    (hV'_lb : ∀ z ∈ W₁, ∀ u : Fin k → ℝ,
      (c_V / 2) * ∑ i : Fin k, u i ^ 2 ≤ (complexQuadForm (V' z) u).re) :
    ContinuousOn (fun z ↦ (((2 * Real.pi) ^ ((k : ℝ) / 2) : ℝ) : ℂ)⁻¹ *
      ∫ u : Fin k → ℝ, Complex.exp (-(1 / 2 : ℂ) * complexQuadForm (V' z) u)) W₁ := by
  refine continuousOn_const.mul (continuousOn_iff_continuous_domRestrict.mpr ?_)
  refine continuous_iff_continuousAt.mpr fun ⟨z, hz⟩ ↦ ?_
  refine continuousAt_of_dominated (bound := fun u : Fin k → ℝ ↦
      Real.exp (-(c_V / 4) * ∑ i : Fin k, u i ^ 2)) ?_ ?_
      (integrable_exp_neg_mul_sum_sq (c := c_V / 4) (by positivity)) ?_
  · refine Filter.Eventually.of_forall fun w ↦ Continuous.aestronglyMeasurable ?_
    have hq : Continuous (fun u : Fin k → ℝ ↦ complexQuadForm (V' w.1) u) := by
      unfold complexQuadForm ofRealVec dotProduct Matrix.mulVec; fun_prop
    exact Complex.continuous_exp.comp (continuous_const.mul hq)
  · refine Filter.Eventually.of_forall fun w ↦ Filter.Eventually.of_forall fun u ↦ ?_
    rw [Complex.norm_exp, show (-(1 / 2 : ℂ) * complexQuadForm (V' w.1) u).re =
      -(1 / 2 : ℝ) * (complexQuadForm (V' w.1) u).re by simp [Complex.mul_re]]
    exact Real.exp_le_exp.mpr (by linarith [hV'_lb w.1 w.2 u])
  · refine Filter.Eventually.of_forall fun u ↦ ?_
    have hq : ContinuousOn (fun y ↦ complexQuadForm (V' y) u) W₁ := by
      unfold complexQuadForm ofRealVec dotProduct Matrix.mulVec
      exact continuousOn_sum fun i _ ↦ continuousOn_const.mul
        (continuousOn_sum fun j _ ↦ (hV'_cont i j).mul continuousOn_const)
    have hcW : ContinuousAt (fun y ↦ Complex.exp (-(1 / 2 : ℂ) * complexQuadForm (V' y) u)) z :=
      (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul hq)).continuousAt
        (hW₁.mem_nhds hz)
    exact ContinuousAt.comp
      (g := fun y ↦ Complex.exp (-(1 / 2 : ℂ) * complexQuadForm (V' y) u))
      (f := Subtype.val) hcW continuous_subtype_val.continuousAt

/-- Convergence to `0` of the combined inner, Gaussian-tail, and outer-tail Fourier error terms. -/
private lemma tendsto_fourier_error_sum (k : ℕ) {c_V ε q_ε C₃ M_cb I₁ I₂ : ℝ}
    (hc_V : 0 < c_V) (hε : 0 < ε) (hq_pos : 0 < q_ε) (hq_lt1 : q_ε < 1) :
    Tendsto (fun m : ℕ ↦
      ((2 * Real.pi) ^ ((k : ℝ) / 2))⁻¹ * (C₃ * M_cb * I₁ / Real.sqrt (2 * (m : ℝ))) +
      ((2 * Real.pi) ^ ((k : ℝ) / 2))⁻¹ * (Real.exp (-(c_V / 8) * ε ^ 2 * (2 * (m : ℝ))) * I₂) +
      ((2 * (m : ℝ)) / (2 * Real.pi)) ^ ((k : ℝ) / 2) * ((2 * Real.pi) ^ k * q_ε ^ m))
      atTop (𝓝 0) := by
  have hE1 : Tendsto (fun m : ℕ ↦ ((2 * Real.pi) ^ ((k : ℝ) / 2))⁻¹ *
      (C₃ * M_cb * I₁ / Real.sqrt (2 * (m : ℝ)))) atTop (𝓝 0) := by
    have hsq : Tendsto (fun m : ℕ ↦ Real.sqrt (2 * (m : ℝ))) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_atTop).const_mul_atTop zero_lt_two)
    simpa [mul_zero] using (tendsto_const_nhds.div_atTop hsq).const_mul
      ((2 * Real.pi) ^ ((k : ℝ) / 2))⁻¹
  have hE2 : Tendsto (fun m : ℕ ↦ ((2 * Real.pi) ^ ((k : ℝ) / 2))⁻¹ *
      (Real.exp (-(c_V / 8) * ε ^ 2 * (2 * (m : ℝ))) * I₂)) atTop (𝓝 0) := by
    have hpos : 0 < (c_V / 8) * ε ^ 2 * 2 := by positivity
    have hneg : Tendsto (fun m : ℕ ↦ -((c_V / 8) * ε ^ 2 * 2 * (m : ℝ))) atTop atBot :=
      Filter.tendsto_neg_atTop_atBot.comp ((tendsto_natCast_atTop_atTop).const_mul_atTop hpos)
    have hexp : Tendsto (fun m : ℕ ↦ Real.exp (-(c_V / 8) * ε ^ 2 * (2 * (m : ℝ)))) atTop (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp hneg).congr fun m ↦ by dsimp [Function.comp_def]; congr 1; ring
    simpa [zero_mul, mul_zero] using (hexp.mul_const I₂).const_mul ((2 * Real.pi) ^ ((k : ℝ) / 2))⁻¹
  have hE3 : Tendsto (fun m : ℕ ↦ ((2 * (m : ℝ)) / (2 * Real.pi)) ^ ((k : ℝ) / 2) *
      ((2 * Real.pi) ^ k * q_ε ^ m)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun m : ℕ ↦ ((m : ℝ) ^ k) * q_ε ^ m) atTop (𝓝 0) :=
      tendsto_pow_const_mul_const_pow_of_abs_lt_one k
        (by rw [abs_of_pos hq_pos]; exact hq_lt1)
    have hdom : ∀ᶠ m : ℕ in atTop,
        0 ≤ ((2 * (m : ℝ)) / (2 * Real.pi)) ^ ((k : ℝ) / 2) * ((2 * Real.pi) ^ k * q_ε ^ m) ∧
        ((2 * (m : ℝ)) / (2 * Real.pi)) ^ ((k : ℝ) / 2) * ((2 * Real.pi) ^ k * q_ε ^ m) ≤
          (2 * Real.pi) ^ k * (((m : ℝ) ^ k) * q_ε ^ m) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
      have hfac : ((2 * (m : ℝ)) / (2 * Real.pi)) ^ ((k : ℝ) / 2) ≤ (m : ℝ) ^ k := by
        have h1 : (2 * (m : ℝ)) / (2 * Real.pi) ≤ (m : ℝ) := by
          rw [div_le_iff₀ (by positivity)]; nlinarith [Real.two_le_pi]
        calc ((2 * (m : ℝ)) / (2 * Real.pi)) ^ ((k : ℝ) / 2)
            ≤ (m : ℝ) ^ ((k : ℝ) / 2) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
          _ ≤ (m : ℝ) ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
          _ = (m : ℝ) ^ k := Real.rpow_natCast (m : ℝ) k
      exact ⟨by positivity, by
        have h1 := mul_le_mul_of_nonneg_right hfac (show 0 ≤ (2 * Real.pi) ^ k * q_ε ^ m by
          positivity)
        linarith⟩
    exact squeeze_zero' (hdom.mono fun _ h ↦ h.1) (hdom.mono fun _ h ↦ h.2)
      (by simpa [mul_zero] using hpow.const_mul ((2 * Real.pi) ^ k))
  simpa using (hE1.add hE2).add hE3

/-- Inner neighborhood setup for `fourier_saddle_uniform_limit`: constructs an open neighborhood
`W_a ⊆ W` of `z₀` and uniform constants `M ≥ 1`, `c_V > 0` controlling `x`, `Q`, and the coercivity
and positive definiteness of `Re V'(z)`. -/
private lemma exists_fourier_inner_nhds {k : ℕ} (hk : 1 ≤ k) {E : Type*} [TopologicalSpace E]
    {W : Set E} (hW : IsOpen W) {z₀ : E} (hz₀ : z₀ ∈ W)
    {x : E → Fin k → ℂ} {Q : E → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}
    (hx_cont : ContinuousOn x W) (hQ_cont : ∀ a b, ContinuousOn (fun z ↦ Q z a b) W)
    (hQ_symm : ∀ z ∈ W, (Q z).IsSymm)
    (hV₀_posDef : ((leadingMinor (saddleVMat (simplexLift (x z₀)) (Q z₀))).map Complex.re).PosDef) :
    ∃ (W_a : Set E) (M c_V : ℝ),
      IsOpen W_a ∧ z₀ ∈ W_a ∧ W_a ⊆ W ∧ 1 ≤ M ∧ 0 < c_V ∧
      (∀ i j, ContinuousOn (fun z ↦ leadingMinor (saddleVMat (simplexLift (x z)) (Q z)) i j) W_a) ∧
      (∀ z ∈ W_a, ∀ i, ‖x z i‖ ≤ M) ∧
      (∀ z ∈ W_a, ∀ a b, ‖Q z a b‖ ≤ M) ∧
      (∀ z ∈ W_a, ∀ u : Fin k → ℝ,
        (c_V / 2) * ∑ i : Fin k, u i ^ 2 ≤
          (complexQuadForm (leadingMinor (saddleVMat (simplexLift (x z)) (Q z))) u).re) ∧
      (∀ z ∈ W_a,
        ((leadingMinor (saddleVMat (simplexLift (x z)) (Q z))).map Complex.re).PosDef) := by
  let V' : E → Matrix (Fin k) (Fin k) ℂ :=
    fun z ↦ leadingMinor (saddleVMat (simplexLift (x z)) (Q z))
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  set A₀ : Matrix (Fin k) (Fin k) ℝ := (V' z₀).map Complex.re
  obtain ⟨c_V, hc_V, hA₀_lb⟩ := posDef_quadForm_lower_bound hV₀_posDef
  have hV'_cont : ∀ i j, ContinuousOn (fun z ↦ V' z i j) W := fun i j ↦ by
    have hxi : ContinuousOn (fun z ↦ x z i) W := (continuous_apply i).comp_continuousOn hx_cont
    have hxj : ContinuousOn (fun z ↦ x z j) W := (continuous_apply j).comp_continuousOn hx_cont
    have hEq : (fun z ↦ V' z i j) = fun z ↦
        (if i = j then x z i else 0) + Q z i.castSucc j.castSucc - 2 * x z i * x z j := by
      funext z; simp only [V', leadingMinor, saddleVMat, Matrix.submatrix_apply, Matrix.sub_apply,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
        Matrix.diagonal_apply, Fin.castSucc_inj, simplexLift, Fin.snoc_castSucc]; ring
    rw [hEq]
    by_cases hij : i = j
    · subst hij
      simpa only [↓reduceIte] using
        (hxi.fun_add (hQ_cont _ _)).fun_sub ((continuousOn_const.fun_mul hxi).fun_mul hxi)
    · simpa only [hij, ↓reduceIte, zero_add] using
        (hQ_cont _ _).fun_sub ((continuousOn_const.fun_mul hxi).fun_mul hxj)
  let M : ℝ := max 1 (max (1 + ∑ i : Fin k, ‖x z₀ i‖)
    (1 + ∑ a : Fin (k + 1), ∑ b : Fin (k + 1), ‖Q z₀ a b‖))
  have hM : 1 ≤ M := le_max_left _ _
  have hx₀_lt : ∀ i, ‖x z₀ i‖ < M := fun i ↦ by
    have h1 : ‖x z₀ i‖ ≤ ∑ j : Fin k, ‖x z₀ j‖ :=
      Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
    linarith [le_max_right 1 (max (1 + ∑ j : Fin k, ‖x z₀ j‖)
      (1 + ∑ a : Fin (k + 1), ∑ b : Fin (k + 1), ‖Q z₀ a b‖)),
      le_max_left (1 + ∑ j : Fin k, ‖x z₀ j‖)
        (1 + ∑ a : Fin (k + 1), ∑ b : Fin (k + 1), ‖Q z₀ a b‖)]
  have hQ₀_lt : ∀ a b, ‖Q z₀ a b‖ < M := fun a b ↦ by
    have h1 : ‖Q z₀ a b‖ ≤ ∑ a' : Fin (k + 1), ∑ b' : Fin (k + 1), ‖Q z₀ a' b'‖ :=
      (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ b)).trans
        (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
          (Finset.mem_univ a))
    linarith [le_max_right 1 (max (1 + ∑ j : Fin k, ‖x z₀ j‖)
      (1 + ∑ a' : Fin (k + 1), ∑ b' : Fin (k + 1), ‖Q z₀ a' b'‖)),
      le_max_right (1 + ∑ j : Fin k, ‖x z₀ j‖)
        (1 + ∑ a' : Fin (k + 1), ∑ b' : Fin (k + 1), ‖Q z₀ a' b'‖)]
  let δV : ℝ := c_V / (2 * (k : ℝ))
  have hδV : 0 < δV := by positivity
  have hW_a_nhds : {z | z ∈ W ∧ (∀ i, ‖x z i‖ < M) ∧ (∀ a b, ‖Q z a b‖ < M) ∧
      (∀ i j, |(V' z i j).re - A₀ i j| < δV)} ∈ 𝓝 z₀ := by
    have hmem : W ∈ 𝓝 z₀ := hW.mem_nhds hz₀
    have h1 : {z | ∀ i, ‖x z i‖ < M} ∈ 𝓝 z₀ := Filter.eventually_all.mpr fun i ↦
      ((((continuous_apply i).comp_continuousOn hx_cont).continuousAt hmem).norm).eventually
        (isOpen_Iio.mem_nhds (hx₀_lt i))
    have h2 : {z | ∀ a b, ‖Q z a b‖ < M} ∈ 𝓝 z₀ := Filter.eventually_all.mpr fun a ↦
      Filter.eventually_all.mpr fun b ↦
        (((hQ_cont a b).continuousAt hmem).norm).eventually (isOpen_Iio.mem_nhds (hQ₀_lt a b))
    have h3 : {z | ∀ i j, |(V' z i j).re - A₀ i j| < δV} ∈ 𝓝 z₀ :=
      Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦
        (((Complex.continuous_re.continuousAt.comp
          ((hV'_cont i j).continuousAt hmem)).sub continuousAt_const).abs).eventually
          (isOpen_Iio.mem_nhds (by simpa [A₀] using hδV))
    exact Filter.inter_mem hmem (Filter.inter_mem h1 (Filter.inter_mem h2 h3))
  obtain ⟨W_a, hWa_sub, hWa_open, hz₀_Wa⟩ := mem_nhds_iff.mp hW_a_nhds
  have hWa_W : W_a ⊆ W := fun z hz ↦ (hWa_sub hz).1
  have hV'_lb : ∀ z ∈ W_a, ∀ u : Fin k → ℝ,
      (c_V / 2) * ∑ i : Fin k, u i ^ 2 ≤ (complexQuadForm (V' z) u).re := fun z hz u ↦ by
    have hV_close := (hWa_sub hz).2.2.2
    have hdiff : |∑ i : Fin k, ∑ j : Fin k, u i * u j * ((V' z i j).re - A₀ i j)| ≤
        (c_V / 2) * ∑ i : Fin k, u i ^ 2 := by
      calc |∑ i, ∑ j, u i * u j * ((V' z i j).re - A₀ i j)|
          ≤ ∑ i, ∑ j, |u i| * |u j| * δV :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
                rw [abs_mul, abs_mul]
                exact mul_le_mul_of_nonneg_left (hV_close i j).le (by positivity)))
        _ = δV * (∑ i : Fin k, |u i|) ^ 2 := by
            simp_rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        _ ≤ δV * ((k : ℝ) * ∑ i : Fin k, u i ^ 2) := mul_le_mul_of_nonneg_left
            (by simpa [sq_abs] using
              sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin k ↦ |u i|)) hδV.le
        _ = (c_V / 2) * ∑ i : Fin k, u i ^ 2 := by simp only [δV]; field_simp [hk_pos.ne']
    have hrew : (complexQuadForm (V' z) u).re = dotProduct u (A₀.mulVec u) +
        ∑ i : Fin k, ∑ j : Fin k, u i * u j * ((V' z i j).re - A₀ i j) := by
      simp only [complexQuadForm, ofRealVec, dotProduct, Matrix.mulVec, Complex.re_sum,
        Finset.mul_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hrew]; linarith [hA₀_lb u, (abs_le.mp hdiff).1]
  have hV'_posDef : ∀ z ∈ W_a, ((V' z).map Complex.re).PosDef := fun z hz ↦ by
    have hsymm : ((V' z).map Complex.re).IsHermitian := by
      ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.map_apply, V', leadingMinor,
        saddleVMat, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.vecMulVec_apply, Matrix.diagonal_apply, Fin.castSucc_inj, eq_comm]
      by_cases hij : i = j
      · subst hij; rfl
      · simp only [hij, ↓reduceIte, zero_add]
        rw [(hQ_symm z (hWa_W hz)).apply i.castSucc j.castSucc, mul_comm (simplexLift (x z) _)]
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hsymm, fun {u} hu ↦ ?_⟩
    have hpos_sq : 0 < ∑ i : Fin k, u i ^ 2 := by
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu
      exact lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
        (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀))
    have hre_eq : star u ⬝ᵥ (((V' z).map Complex.re).mulVec u) =
        (complexQuadForm (V' z) u).re := by
      simp only [star_trivial, complexQuadForm, ofRealVec, dotProduct, Matrix.mulVec,
        Complex.re_sum, Finset.mul_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, zero_mul, sub_zero, Matrix.map_apply]
    rw [hre_eq]; linarith [hV'_lb z hz u, mul_pos (half_pos hc_V) hpos_sq]
  exact ⟨W_a, M, c_V, hWa_open, hz₀_Wa, hWa_W, hM, hc_V,
    fun i j ↦ (hV'_cont i j).mono hWa_W, fun z hz i ↦ ((hWa_sub hz).2.1 i).le,
    fun z hz a b ↦ ((hWa_sub hz).2.2.1 a b).le, hV'_lb, hV'_posDef⟩

/-- Joint continuity of the outer Fourier tail integrand
`(z, θ) ↦ ‖χ_{Q(z)}(θ)‖ exp(2 Im(x(z))ᵀ θ)`. -/
private lemma continuousOn_tailFn {k : ℕ} {E : Type*} [TopologicalSpace E] {W : Set E}
    {x : E → Fin k → ℂ} {Q : E → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}
    (hx_cont : ContinuousOn x W) (hQ_cont : ∀ a b, ContinuousOn (fun z ↦ Q z a b) W) :
    ContinuousOn
      (fun p : E × (Fin k → ℝ) ↦
        ‖saddleCharFn (Q p.1) p.2‖ * Real.exp (2 * ∑ i : Fin k, (x p.1 i).im * p.2 i))
      (W ×ˢ Set.univ) := by
  have hfst : Set.MapsTo (fun p : E × (Fin k → ℝ) ↦ p.1) (W ×ˢ Set.univ) W := fun _ hp ↦ hp.1
  have hphase : ∀ a b, Continuous (fun θ : Fin k → ℝ ↦
      Complex.exp (Complex.I * ((zeroExtend θ a + zeroExtend θ b : ℝ) : ℂ))) := fun a b ↦
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_zeroExtend a).fun_add (continuous_zeroExtend b))))
  have hχ : ContinuousOn (fun p : E × (Fin k → ℝ) ↦ saddleCharFn (Q p.1) p.2) (W ×ˢ Set.univ) :=
    continuousOn_sum fun a _ ↦ continuousOn_sum fun b _ ↦
      ((hQ_cont a b).comp continuousOn_fst hfst).mul
        ((hphase a b).comp_continuousOn continuousOn_snd)
  have hsum_im : ContinuousOn
      (fun p : E × (Fin k → ℝ) ↦ ∑ i : Fin k, (x p.1 i).im * p.2 i) (W ×ˢ Set.univ) :=
    continuousOn_sum fun i _ ↦ by
      have hxi : ContinuousOn (fun p : E × (Fin k → ℝ) ↦ x p.1 i) (W ×ˢ Set.univ) :=
        (continuous_apply i).comp_continuousOn (hx_cont.comp continuousOn_fst hfst)
      exact (Complex.continuous_im.comp_continuousOn hxi).mul
        ((continuous_apply i).comp_continuousOn continuousOn_snd)
  exact hχ.norm.mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hsum_im))

/-- Outer neighborhood setup for `fourier_saddle_uniform_limit` via the tube lemma: given `ε > 0`,
constructs an open neighborhood `W_out` of `z₀` and `q_ε ∈ (0, 1)` bounding the outer integrand on
`[-π, π]^k \ ball 0 ε`. -/
private lemma exists_fourier_outer_nhds {k : ℕ} {E : Type*} [TopologicalSpace E]
    {W : Set E} (hW : IsOpen W) {z₀ : E} (hz₀ : z₀ ∈ W)
    {x : E → Fin k → ℂ} {Q : E → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}
    (hx_cont : ContinuousOn x W) (hQ_cont : ∀ a b, ContinuousOn (fun z ↦ Q z a b) W)
    (hQ_row : ∀ z ∈ W, ∀ a, ∑ b, Q z a b = simplexLift (x z) a)
    (hx₀_real : ∀ i, (x z₀ i).im = 0)
    (hQ₀_real : ∀ a b, (Q z₀ a b).im = 0)
    (hQ₀_nn : ∀ a b, 0 ≤ (Q z₀ a b).re)
    (hchar_uniq : ∀ θ : Fin k → ℝ, (∀ i, θ i ∈ Set.Icc (-Real.pi) Real.pi) →
      ‖saddleCharFn (Q z₀) θ‖ = 1 → θ = 0)
    {ε : ℝ} (hε_pos : 0 < ε) :
    ∃ (W_out : Set E) (q_ε : ℝ),
      IsOpen W_out ∧ z₀ ∈ W_out ∧ 0 < q_ε ∧ q_ε < 1 ∧
      ∀ z ∈ W_out, ∀ θ ∈ (Set.pi Set.univ fun _ : Fin k ↦ Set.Icc (-Real.pi) Real.pi) \
          Metric.ball 0 ε,
        ‖saddleCharFn (Q z) θ‖ * Real.exp (2 * ∑ i : Fin k, (x z i).im * θ i) ≤ q_ε := by
  let cube : Set (Fin k → ℝ) := Set.pi Set.univ fun _ : Fin k ↦ Set.Icc (-Real.pi) Real.pi
  let K_out : Set (Fin k → ℝ) := cube \ Metric.ball 0 ε
  have hK_out_cpt : IsCompact K_out :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).diff Metric.isOpen_ball
  let tailFn : E × (Fin k → ℝ) → ℝ := fun p ↦
    ‖saddleCharFn (Q p.1) p.2‖ * Real.exp (2 * ∑ i : Fin k, (x p.1 i).im * p.2 i)
  have htail_cont : ContinuousOn tailFn (W ×ˢ Set.univ) := continuousOn_tailFn hx_cont hQ_cont
  have htail_lt1 : ∀ θ ∈ K_out, tailFn (z₀, θ) < 1 := fun θ hθ ↦ by
    have him : ∑ i : Fin k, (x z₀ i).im * θ i = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [hx₀_real i]
    simp only [tailFn, him, mul_zero, Real.exp_zero, mul_one]
    let P₀ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := Matrix.of fun a b ↦ (Q z₀ a b).re
    have hP₀_eq : Q z₀ = P₀.map ((↑) : ℝ → ℂ) := by
      ext a b; exact Complex.ext rfl (hQ₀_real a b)
    have hP₀_sum : ∑ a, ∑ b, P₀ a b = 1 := by
      have h1 : ∑ a, ∑ b, Q z₀ a b = 1 := by
        simp_rw [hQ_row z₀ hz₀]; exact sum_simplexLift (x z₀)
      simpa [P₀, Complex.re_sum] using congrArg Complex.re h1
    have hle : ‖saddleCharFn (Q z₀) θ‖ ≤ 1 := by
      rw [hP₀_eq]; exact norm_saddleCharFn_le_one (P₀ := P₀) (fun a b ↦ hQ₀_nn a b) hP₀_sum θ
    refine lt_of_le_of_ne hle fun heq ↦ hθ.2 ?_
    have hθ0 := hchar_uniq θ (fun i ↦ hθ.1 i (Set.mem_univ i)) heq
    simp [hθ0, hε_pos]
  obtain ⟨q_ε, hq_pos, hq_lt1, hq_out⟩ : ∃ q_ε : ℝ, 0 < q_ε ∧ q_ε < 1 ∧
      ∀ θ ∈ K_out, tailFn (z₀, θ) < q_ε := by
    by_cases hne : K_out.Nonempty
    · have hslice_cont : ContinuousOn (fun θ : Fin k → ℝ ↦ tailFn (z₀, θ)) K_out :=
        htail_cont.comp (continuousOn_const.prodMk continuousOn_id)
          (fun _ _ ↦ ⟨hz₀, Set.mem_univ _⟩)
      obtain ⟨θm, hθm, hmax⟩ := hK_out_cpt.exists_isMaxOn hne hslice_cont
      have hlt : tailFn (z₀, θm) < 1 := htail_lt1 θm hθm
      have hnn : 0 ≤ tailFn (z₀, θm) := mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
      refine ⟨(tailFn (z₀, θm) + 1) / 2, by linarith, by linarith, fun θ hθ ↦ ?_⟩
      have hle : tailFn (z₀, θ) ≤ tailFn (z₀, θm) := hmax hθ
      linarith
    · exact ⟨1 / 2, by norm_num, by norm_num, fun θ hθ ↦ absurd ⟨θ, hθ⟩ hne⟩
  have hopen_sub : IsOpen ((W ×ˢ Set.univ) ∩ tailFn ⁻¹' Set.Iio q_ε) :=
    htail_cont.isOpen_inter_preimage (hW.prod isOpen_univ) isOpen_Iio
  obtain ⟨W_out, V_out, hW_out_open, _, hz₀_Wout, hK_Vout, hprod_sub⟩ :=
    generalized_tube_lemma (s := ({z₀} : Set E)) (t := K_out) isCompact_singleton hK_out_cpt
      hopen_sub (fun ⟨z, θ⟩ ⟨hz, hθ⟩ ↦ by
        rcases Set.mem_singleton_iff.mp hz with rfl
        exact ⟨⟨hz₀, Set.mem_univ _⟩, hq_out θ hθ⟩)
  refine ⟨W_out, q_ε, hW_out_open, hz₀_Wout (Set.mem_singleton z₀), hq_pos, hq_lt1,
    fun z hz θ hθ ↦ ?_⟩
  have hlt : tailFn (z, θ) < q_ε := (hprod_sub ⟨hz, hK_Vout hθ⟩).2
  exact le_of_lt hlt

/-- Uniform Fourier saddle-point asymptotics on an open complex neighborhood `W₁ ⊆ W`:
`(S / (2π))^{k/2} ∫_{[-π, π]^k} χ_{Q(z)}(θ)^{S/2} exp(-i S x(z)ᵀ θ) dθ`
converges uniformly to `(2π)^{-k/2} ∫_{ℝ^k} exp(-½ uᵀ V'(z) u) du` as `S = 2 m → ∞`. -/
theorem fourier_saddle_uniform_limit {k : ℕ} (hk : 1 ≤ k) {E : Type*} [TopologicalSpace E]
    [FirstCountableTopology E] {W : Set E} (hW : IsOpen W) {z₀ : E} (hz₀ : z₀ ∈ W)
    {x : E → Fin k → ℂ} {Q : E → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}
    (hx_cont : ContinuousOn x W) (hQ_cont : ∀ a b, ContinuousOn (fun z ↦ Q z a b) W)
    (hQ_symm : ∀ z ∈ W, (Q z).IsSymm)
    (hQ_row : ∀ z ∈ W, ∀ a, ∑ b, Q z a b = simplexLift (x z) a)
    (hx₀_real : ∀ i, (x z₀ i).im = 0)
    (hQ₀_real : ∀ a b, (Q z₀ a b).im = 0)
    (hQ₀_nn : ∀ a b, 0 ≤ (Q z₀ a b).re)
    (hchar_uniq : ∀ θ : Fin k → ℝ, (∀ i, θ i ∈ Set.Icc (-Real.pi) Real.pi) →
      ‖saddleCharFn (Q z₀) θ‖ = 1 → θ = 0)
    (hV₀_posDef : ((leadingMinor (saddleVMat (simplexLift (x z₀)) (Q z₀))).map Complex.re).PosDef) :
    let V' : E → Matrix (Fin k) (Fin k) ℂ :=
      fun z ↦ leadingMinor (saddleVMat (simplexLift (x z)) (Q z))
    let cube : Set (Fin k → ℝ) := Set.pi Set.univ fun _ : Fin k ↦ Set.Icc (-Real.pi) Real.pi
    ∃ W₁ : Set E, IsOpen W₁ ∧ z₀ ∈ W₁ ∧ W₁ ⊆ W ∧
      (∀ z ∈ W₁, ((V' z).map Complex.re).PosDef) ∧
      ContinuousOn (fun z ↦ (((2 * Real.pi) ^ ((k : ℝ) / 2) : ℝ) : ℂ)⁻¹ *
        ∫ u : Fin k → ℝ, Complex.exp (-(1 / 2 : ℂ) * complexQuadForm (V' z) u)) W₁ ∧
      TendstoUniformlyOn
        (fun m : ℕ ↦ fun z ↦
          ((((2 * (m : ℝ)) / (2 * Real.pi)) ^ ((k : ℝ) / 2) : ℝ) : ℂ) *
            ∫ θ in cube, (saddleCharFn (Q z) θ) ^ m *
              Complex.exp (-Complex.I * ((2 * m : ℕ) : ℂ) * ∑ i : Fin k, x z i * (θ i : ℂ)))
        (fun z ↦ (((2 * Real.pi) ^ ((k : ℝ) / 2) : ℝ) : ℂ)⁻¹ *
          ∫ u : Fin k → ℝ, Complex.exp (-(1 / 2 : ℂ) * complexQuadForm (V' z) u))
        atTop W₁ := by
  intro V' cube
  obtain ⟨W_a, M, c_V, hWa_open, hz₀_Wa, hWa_W, hM, hc_V, hV'_cont, hx_bd, hQ_bd, hV'_lb,
    hV'_posDef⟩ := exists_fourier_inner_nhds hk hW hz₀ hx_cont hQ_cont hQ_symm hV₀_posDef
  let B : ℝ := ((k : ℝ) + 1) ^ 2 * M + (k : ℝ) * M + 1
  let ε₀ : ℝ := (12 * B ^ 2)⁻¹
  let C₃ : ℝ := 18 * B ^ 3
  set ε : ℝ := min (min ε₀ Real.pi) (c_V / (8 * C₃))
  have hε_pos : 0 < ε := lt_min (lt_min (by positivity) Real.pi_pos) (by positivity)
  have hε_le_ε₀ : ε ≤ ε₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hε_le_pi : ε ≤ Real.pi := (min_le_left _ _).trans (min_le_right _ _)
  have hε_le_cV : ε ≤ c_V / (8 * C₃) := min_le_right _ _
  obtain ⟨W_out, q_ε, hWout_open, hz₀_Wout, hq_pos, hq_lt1, htail⟩ :=
    exists_fourier_outer_nhds hW hz₀ hx_cont hQ_cont hQ_row hx₀_real hQ₀_real hQ₀_nn
      hchar_uniq hε_pos
  let W₁ : Set E := W_a ∩ W_out
  have hW₁_open : IsOpen W₁ := hWa_open.inter hWout_open
  have hW₁_W : W₁ ⊆ W := fun z hz ↦ hWa_W hz.1
  have hlim_cont := continuousOn_gaussian_quadForm hW₁_open
    (fun i j ↦ (hV'_cont i j).mono Set.inter_subset_left) hc_V (fun z hz ↦ hV'_lb z hz.1)
  refine ⟨W₁, hW₁_open, ⟨hz₀_Wa, hz₀_Wout⟩, hW₁_W, fun z hz ↦ hV'_posDef z hz.1, hlim_cont, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]; intro η hη
  let I₁ : ℝ := ∫ u : Fin k → ℝ, Real.exp (-(c_V / 16) * ∑ i : Fin k, u i ^ 2)
  let I₂ : ℝ := ∫ u : Fin k → ℝ, Real.exp (-(c_V / 8) * ∑ i : Fin k, u i ^ 2)
  let M_cb : ℝ := 2 / (c_V / 16) ^ 2 + 1
  have hI₁_nn : 0 ≤ I₁ := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have hI₂_nn : 0 ≤ I₂ := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have hcube_eq : cube = Metric.closedBall (0 : Fin k → ℝ) Real.pi := by
    ext θ; simp only [cube, Set.mem_univ_pi, Set.mem_Icc, Metric.mem_closedBall, dist_zero_right,
      pi_norm_le_iff_of_nonneg Real.pi_pos.le, Real.norm_eq_abs, abs_le]
  have hball_sub : Metric.ball (0 : Fin k → ℝ) ε ⊆ cube := by
    rw [hcube_eq]
    exact Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hε_le_pi)
  have hK_out_cpt : IsCompact (cube \ Metric.ball 0 ε) :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).diff Metric.isOpen_ball
  have hE_sum := tendsto_fourier_error_sum k (C₃ := C₃) (M_cb := M_cb) (I₁ := I₁) (I₂ := I₂)
    hc_V hε_pos hq_pos hq_lt1
  filter_upwards [Filter.eventually_ge_atTop 1,
    hE_sum.eventually (Metric.ball_mem_nhds 0 hη)] with m hm hsum_lt z hz
  rw [dist_comm, dist_eq_norm]
  let F : (Fin k → ℝ) → ℂ := fun θ ↦ (saddleCharFn (Q z) θ) ^ m *
    Complex.exp (-Complex.I * ((2 * m : ℕ) : ℂ) * ∑ i : Fin k, x z i * (θ i : ℂ))
  have hF_cont : Continuous F := ((continuous_saddleCharFn (Q z)).pow m).mul (by fun_prop)
  have hsplit : ∫ θ in cube, F θ = (∫ θ in Metric.ball (0 : Fin k → ℝ) ε, F θ) +
      ∫ θ in cube \ Metric.ball 0 ε, F θ := by
    conv_lhs => rw [← Set.union_sdiff_cancel hball_sub]
    exact setIntegral_union disjoint_sdiff_self_right
      ((isCompact_univ_pi fun _ ↦ isCompact_Icc).measurableSet.diff
        Metric.isOpen_ball.measurableSet)
      ((hF_cont.continuousOn.integrableOn_compact (μ := volume)
        (isCompact_closedBall (0 : Fin k → ℝ) ε)).mono_set Metric.ball_subset_closedBall)
      (hF_cont.continuousOn.integrableOn_compact (μ := volume) hK_out_cpt)
  have hout_le : ‖((((2 * (m : ℝ)) / (2 * Real.pi)) ^ ((k : ℝ) / 2) : ℝ) : ℂ) *
      ∫ θ in cube \ Metric.ball 0 ε, F θ‖ ≤
      ((2 * (m : ℝ)) / (2 * Real.pi)) ^ ((k : ℝ) / 2) * ((2 * Real.pi) ^ k * q_ε ^ m) :=
    fourier_outer_error_le hq_pos.le (htail z hz.2)
  have hinner := fourier_inner_error_le hm hM hc_V hε_pos (hQ_symm z (hW₁_W hz))
    (hQ_row z (hW₁_W hz)) (hx_bd z hz.1) (hQ_bd z hz.1) (hV'_lb z hz.1) (hV'_posDef z hz.1)
    hε_le_ε₀ hε_le_cV
  have hsum_le : ((2 * Real.pi) ^ ((k : ℝ) / 2))⁻¹ * (C₃ * M_cb * I₁ / Real.sqrt (2 * (m : ℝ))) +
      ((2 * Real.pi) ^ ((k : ℝ) / 2))⁻¹ * (Real.exp (-(c_V / 8) * ε ^ 2 * (2 * (m : ℝ))) * I₂) +
      ((2 * (m : ℝ)) / (2 * Real.pi)) ^ ((k : ℝ) / 2) * ((2 * Real.pi) ^ k * q_ε ^ m) < η := by
    rw [dist_zero_right, Real.norm_of_nonneg (by positivity)] at hsum_lt
    exact hsum_lt
  change ‖((((2 * (m : ℝ)) / (2 * Real.pi)) ^ ((k : ℝ) / 2) : ℝ) : ℂ) *
      (∫ θ in cube, F θ) - _‖ < η
  rw [hsplit, mul_add, add_sub_right_comm]
  exact ((norm_add_le _ _).trans (add_le_add hinner hout_le)).trans_lt (by linarith [hsum_le])

/-- Holomorphy of a parametric integral over the compact cube `[-π, π]^k` when the integrand is
holomorphic in `z` with locally bounded Fréchet derivative jointly continuous in `(z, θ)`. -/
theorem differentiableOn_cube_integral {k : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [ProperSpace E] {W : Set E} (hW : IsOpen W)
    {F : E → (Fin k → ℝ) → ℂ} {F' : E → (Fin k → ℝ) → (E →L[ℂ] ℂ)}
    (hF_cont : ContinuousOn (Function.uncurry F) (W ×ˢ Set.univ))
    (hF'_cont : ContinuousOn (Function.uncurry F') (W ×ˢ Set.univ))
    (hderiv : ∀ z ∈ W, ∀ θ : Fin k → ℝ, HasFDerivAt (fun w ↦ F w θ) (F' z θ) z) :
    let cube : Set (Fin k → ℝ) := Set.pi Set.univ fun _ : Fin k ↦ Set.Icc (-Real.pi) Real.pi
    DifferentiableOn ℂ (fun z ↦ ∫ θ in cube, F z θ) W := by
  intro cube z₀ hz₀
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hW z₀ hz₀
  have hcb_sub : Metric.closedBall z₀ (r / 2) ⊆ W :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hcube_cpt : IsCompact cube := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hprod_cpt : IsCompact (Metric.closedBall z₀ (r / 2) ×ˢ cube) :=
    (isCompact_closedBall z₀ (r / 2)).prod hcube_cpt
  obtain ⟨C, hC⟩ := hprod_cpt.exists_bound_of_continuousOn
    (hF'_cont.mono fun p hp ↦ ⟨hcb_sub hp.1, Set.mem_univ _⟩)
  have hμ_fin : IsFiniteMeasure (volume.restrict cube) :=
    ⟨by simpa using hcube_cpt.measure_lt_top⟩
  have hhas : HasFDerivAt (fun z ↦ ∫ θ in cube, F z θ) (∫ θ in cube, F' z₀ θ) z₀ :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le
      (s := Metric.ball z₀ (r / 2)) (bound := fun _ ↦ max C 0)
      (Metric.ball_mem_nhds z₀ (half_pos hr))
      (by
        filter_upwards [hW.mem_nhds hz₀] with z hz
        exact (hF_cont.comp (continuousOn_const.prodMk continuousOn_id)
          (fun _ _ ↦ ⟨hz, Set.mem_univ _⟩)).aestronglyMeasurable hcube_cpt.measurableSet)
      ((hF_cont.comp (continuousOn_const.prodMk continuousOn_id)
          (fun _ _ ↦ ⟨hz₀, Set.mem_univ _⟩)).integrableOn_compact hcube_cpt)
      ((hF'_cont.comp (continuousOn_const.prodMk continuousOn_id)
          (fun _ _ ↦ ⟨hz₀, Set.mem_univ _⟩)).aestronglyMeasurable hcube_cpt.measurableSet)
      ((ae_restrict_iff' hcube_cpt.measurableSet).mpr <| Filter.Eventually.of_forall fun θ hθ z hz ↦
        (hC (z, θ) ⟨Metric.ball_subset_closedBall hz, hθ⟩).trans (le_max_left C 0))
      (integrable_const _)
      (Filter.Eventually.of_forall fun θ z hz ↦
        hderiv z (hcb_sub (Metric.ball_subset_closedBall hz)) θ)
  exact hhas.differentiableAt.differentiableWithinAt

end FourierLimit

end Papers.arxiv_2610_40510
