module
/- Source paper attribution: Formalization of: Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold",
arXiv:2610.40510v2, https://arxiv.org/abs/2610.40510 (author-contributed under the Google CLA and
Apache-2.0). -/

public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2610_40510.SpinModels

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Core Variational Tools and Unified Kesten–Stigum Perturbation Bound

Core entropy and polynomial inequalities, finite-support discrete cavity message laws,
piecewise-linear discrete convexity, and the unified fourth-order Kesten–Stigum stability bound
(Eq. `eq:unified-fourth-order`, Section 4.3–4.4) for Chen–Wang–Zhang,
*Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold*
(arXiv:2610.40510v2).
-/

public section

namespace Papers.arxiv_2610_40510

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators ENNReal Finset ProbabilityTheory

/-! ### 1. Elementary entropy inequalities, discrete trial laws, and piecewise-linear convexity -/

section ElementaryTools

/-- For all `v ≥ 0`, `v log v - (v - 1) ≤ (v - 1)^2`. -/
theorem xlogx_sub_le_sq {v : ℝ} (hv : 0 ≤ v) :
    v * Real.log v - (v - 1) ≤ (v - 1) ^ 2 := by
  rcases hv.eq_or_lt with rfl | hpos
  · simp
  · have h := Real.log_le_sub_one_of_pos hpos
    nlinarith

/-- For all `e ∈ [0, 2]`, `(1 / 4) (e - 1)^2 ≤ e log e - (e - 1)`. -/
theorem xlogx_sub_ge_quarter_sq {e : ℝ} (he0 : 0 ≤ e) (he2 : e ≤ 2) :
    (1 / 4 : ℝ) * (e - 1) ^ 2 ≤ e * Real.log e - (e - 1) := by
  rcases he0.eq_or_lt with rfl | hpos
  · norm_num
  · let g : ℝ → ℝ := fun x => x * Real.log x - (x - 1) - (1 / 4) * (x - 1) ^ 2
    let g' : ℝ → ℝ := fun x => Real.log x - (1 / 2) * (x - 1)
    have hdg : ∀ x ∈ Set.Ioc (0 : ℝ) 2, HasDerivAt g (g' x) x := fun x hx => by
      have hx0 : x ≠ 0 := hx.1.ne'
      have h1 : HasDerivAt (fun t => t * Real.log t) (1 * Real.log x + x * x⁻¹) x :=
        (hasDerivAt_id x).mul (Real.hasDerivAt_log hx0)
      have h2 : HasDerivAt (fun t : ℝ => t - 1) 1 x := (hasDerivAt_id x).sub_const 1
      have h3 : HasDerivAt (fun t : ℝ => (1 / 4 : ℝ) * (t - 1) ^ 2)
          ((1 / 4 : ℝ) * (2 * (x - 1) ^ (2 - 1) * 1)) x :=
        (((hasDerivAt_id x).sub_const 1).pow 2).const_mul (1 / 4 : ℝ)
      convert (h1.sub h2).sub h3 using 1
      simp only [g']; field_simp [hx0]; ring
    have hdg' : ∀ x ∈ Set.Ioc (0 : ℝ) 2, HasDerivAt g' (x⁻¹ - 1 / 2) x := fun x hx => by
      have h1 := Real.hasDerivAt_log hx.1.ne'
      have h2 : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * (t - 1)) ((1 / 2 : ℝ) * 1) x :=
        ((hasDerivAt_id x).sub_const 1).const_mul (1 / 2 : ℝ)
      convert h1.sub h2 using 1; ring
    have hg'_mono : MonotoneOn g' (Set.Ioc (0 : ℝ) 2) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc 0 2)
        (fun x hx => (hdg' x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hdg' x (interior_subset hx)).hasDerivWithinAt)
        (fun x hx => by
          have hx' := interior_subset hx
          have : (1 / 2 : ℝ) ≤ x⁻¹ := by rw [one_div]; exact inv_anti₀ hx'.1 hx'.2
          linarith)
    have hg'1 : g' 1 = 0 := by simp [g']
    have hg1 : g 1 = 0 := by simp [g]
    suffices 0 ≤ g e by simp only [g] at this; linarith
    rcases le_total e 1 with hle | hge
    · have hanti : AntitoneOn g (Set.Ioc (0 : ℝ) 1) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc 0 1)
          (fun x hx => (hdg x ⟨hx.1, hx.2.trans (by norm_num)⟩).continuousAt.continuousWithinAt)
          (fun x hx => (hdg x ⟨(interior_subset hx).1,
            (interior_subset hx).2.trans (by norm_num)⟩).hasDerivWithinAt)
          (fun x hx => by
            have hx' := interior_subset hx
            rw [← hg'1]
            exact hg'_mono ⟨hx'.1, hx'.2.trans (by norm_num)⟩ ⟨by norm_num, by norm_num⟩ hx'.2)
      exact hg1 ▸ hanti ⟨hpos, hle⟩ ⟨by norm_num, le_rfl⟩ hle
    · have hmono : MonotoneOn g (Set.Icc (1 : ℝ) 2) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 1 2)
          (fun x hx => (hdg x ⟨by linarith [hx.1], hx.2⟩).continuousAt.continuousWithinAt)
          (fun x hx => (hdg x ⟨by linarith [(interior_subset hx).1],
            (interior_subset hx).2⟩).hasDerivWithinAt)
          (fun x hx => by
            have hx' := interior_subset hx
            rw [← hg'1]
            exact hg'_mono ⟨by norm_num, by norm_num⟩ ⟨by linarith [hx'.1], hx'.2⟩ hx'.1)
      exact hg1 ▸ hmono ⟨le_rfl, by norm_num⟩ ⟨hge, he2⟩ hge

/-- For all `y > -1`, `(1/2) y^2 - (1/6) y^3 ≤ (1 + y) log(1 + y) - y`. -/
theorem xlogx_sub_ge_quad_sub_cube {y : ℝ} (hy : -1 < y) :
    (1 / 2 : ℝ) * y ^ 2 - (1 / 6 : ℝ) * y ^ 3 ≤ (1 + y) * Real.log (1 + y) - y := by
  let g : ℝ → ℝ := fun t => (1 + t) * Real.log (1 + t) - t - (1 / 2) * t ^ 2 + (1 / 6) * t ^ 3
  let g' : ℝ → ℝ := fun t => Real.log (1 + t) - t + (1 / 2) * t ^ 2
  have hdg : ∀ t ∈ Set.Ioi (-1 : ℝ), HasDerivAt g (g' t) t := fun t ht => by
    have ht0 : 1 + t ≠ 0 := by linarith [Set.mem_Ioi.mp ht]
    have h1t : HasDerivAt (fun x : ℝ => 1 + x) 1 t := (hasDerivAt_id' t).const_add 1
    have h1 : HasDerivAt (fun x : ℝ => (1 + x) * Real.log (1 + x))
        (1 * Real.log (1 + t) + (1 + t) * (1 / (1 + t))) t := by
      simpa using h1t.fun_mul (h1t.log ht0)
    have h2 : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * x ^ 2)
        ((1 / 2 : ℝ) * (2 * t ^ (2 - 1) * 1)) t :=
      ((hasDerivAt_id' t).fun_pow 2).const_mul (1 / 2 : ℝ)
    have h3 : HasDerivAt (fun x : ℝ => (1 / 6 : ℝ) * x ^ 3)
        ((1 / 6 : ℝ) * (3 * t ^ (3 - 1) * 1)) t :=
      ((hasDerivAt_id' t).fun_pow 3).const_mul (1 / 6 : ℝ)
    convert ((h1.fun_sub (hasDerivAt_id' t)).fun_sub h2).fun_add h3 using 1
    simp only [g']; field_simp [ht0]; ring
  have hdg' : ∀ t ∈ Set.Ioi (-1 : ℝ), HasDerivAt g' (t ^ 2 / (1 + t)) t := fun t ht => by
    have ht0 : 1 + t ≠ 0 := by linarith [Set.mem_Ioi.mp ht]
    have h1t : HasDerivAt (fun x : ℝ => 1 + x) 1 t := (hasDerivAt_id' t).const_add 1
    have h2 : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * x ^ 2)
        ((1 / 2 : ℝ) * (2 * t ^ (2 - 1) * 1)) t :=
      ((hasDerivAt_id' t).fun_pow 2).const_mul (1 / 2 : ℝ)
    convert ((h1t.log ht0).fun_sub (hasDerivAt_id' t)).fun_add h2 using 1
    field_simp [ht0]; ring
  have hg'_mono : MonotoneOn g' (Set.Ioi (-1 : ℝ)) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi (-1))
      (fun t ht => (hdg' t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hdg' t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => div_nonneg (sq_nonneg t) (by linarith [Set.mem_Ioi.mp (interior_subset ht)]))
  have hg'0 : g' 0 = 0 := by simp [g']
  have hg0 : g 0 = 0 := by simp [g]
  suffices 0 ≤ g y by simp only [g] at this; linarith
  rcases le_total y 0 with hle | hge
  · have hanti : AntitoneOn g (Set.Ioc (-1 : ℝ) 0) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc (-1) 0)
        (fun t ht => (hdg t ht.1).continuousAt.continuousWithinAt)
        (fun t ht => (hdg t (interior_subset ht).1).hasDerivWithinAt)
        (fun t ht => by
          have ht' := interior_subset ht
          rw [← hg'0]; exact hg'_mono ht'.1 (by norm_num) ht'.2)
    exact hg0 ▸ hanti ⟨hy, hle⟩ ⟨by norm_num, le_rfl⟩ hle
  · have hsub : Set.Ici (0 : ℝ) ⊆ Set.Ioi (-1 : ℝ) := fun t ht =>
      Set.mem_Ioi.mpr (lt_of_lt_of_le (by norm_num) (Set.mem_Ici.mp ht))
    have hmono : MonotoneOn g (Set.Ici (0 : ℝ)) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (fun t ht => (hdg t (hsub ht)).continuousAt.continuousWithinAt)
        (fun t ht => (hdg t (hsub (interior_subset ht))).hasDerivWithinAt)
        (fun t ht => by
          have ht' := interior_subset ht
          rw [← hg'0]; exact hg'_mono (by norm_num) (hsub ht') ht')
    exact hg0 ▸ hmono le_rfl hge hge

/-- For `|x| ≤ 1/2`, `(1/2)[(1 + x) log(1 + x) + (1 - x) log(1 - x)] ≤ (1/2) x^2 + x^4`. -/
theorem sym_xlogx_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    (1 / 2 : ℝ) * ((1 + x) * Real.log (1 + x) + (1 - x) * Real.log (1 - x)) ≤
      (1 / 2 : ℝ) * x ^ 2 + x ^ 4 := by
  suffices ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 →
      (1 / 2 : ℝ) * ((1 + t) * Real.log (1 + t) + (1 - t) * Real.log (1 - t)) ≤
        (1 / 2 : ℝ) * t ^ 2 + t ^ 4 by
    rcases le_total 0 x with h0 | h0
    · exact this x h0 (by rwa [abs_of_nonneg h0] at hx)
    · have h := this (-x) (by linarith) (by rwa [abs_of_nonpos h0] at hx)
      have heq : (1 + -x) * Real.log (1 + -x) + (1 - -x) * Real.log (1 - -x) =
          (1 + x) * Real.log (1 + x) + (1 - x) * Real.log (1 - x) := by ring_nf
      rw [heq] at h; linarith [show (-x) ^ 2 = x ^ 2 by ring, show (-x) ^ 4 = x ^ 4 by ring]
  intro t ht0 ht2
  let g : ℝ → ℝ := fun u => (1 / 2) * u ^ 2 + u ^ 4 -
    (1 / 2) * ((1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u))
  let g' : ℝ → ℝ := fun u => u + 4 * u ^ 3 - (1 / 2) * (Real.log (1 + u) - Real.log (1 - u))
  have hdg : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt g (g' u) u := fun u hu => by
    have h1u : 1 + u ≠ 0 := by linarith [hu.1]
    have h2u : 1 - u ≠ 0 := by linarith [hu.2]
    have d1 : HasDerivAt (fun v : ℝ => 1 + v) 1 u := (hasDerivAt_id' u).const_add 1
    have d2 : HasDerivAt (fun v : ℝ => 1 - v) (-1) u := by
      simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)
    have hp1 := d1.fun_mul (d1.log h1u)
    have hp2 := d2.fun_mul (d2.log h2u)
    have hpoly : HasDerivAt (fun v : ℝ => (1 / 2 : ℝ) * v ^ 2 + v ^ 4)
        ((1 / 2 : ℝ) * (2 * u ^ (2 - 1) * 1) + 4 * u ^ (4 - 1) * 1) u :=
      (((hasDerivAt_id' u).fun_pow 2).const_mul (1 / 2 : ℝ)).fun_add ((hasDerivAt_id' u).fun_pow 4)
    convert hpoly.fun_sub ((hp1.fun_add hp2).const_mul (1 / 2 : ℝ)) using 1
    simp only [g']; field_simp [h1u, h2u]; ring
  have hdg' : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt g' (u ^ 2 * (11 - 12 * u ^ 2) / (1 - u ^ 2)) u := fun u hu => by
    have h1u : 1 + u ≠ 0 := by linarith [hu.1]
    have h2u : 1 - u ≠ 0 := by linarith [hu.2]
    have hsq : 1 - u ^ 2 ≠ 0 := by nlinarith [hu.1, hu.2]
    have d1 : HasDerivAt (fun v : ℝ => 1 + v) 1 u := (hasDerivAt_id' u).const_add 1
    have d2 : HasDerivAt (fun v : ℝ => 1 - v) (-1) u := by
      simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)
    have hpoly : HasDerivAt (fun v : ℝ => v + 4 * v ^ 3)
        (1 + 4 * (3 * u ^ (3 - 1) * 1)) u :=
      (hasDerivAt_id' u).fun_add (((hasDerivAt_id' u).fun_pow 3).const_mul (4 : ℝ))
    convert hpoly.fun_sub (((d1.log h1u).fun_sub (d2.log h2u)).const_mul (1 / 2 : ℝ)) using 1
    field_simp [h1u, h2u, hsq]; ring
  have hg'_mono : MonotoneOn g' (Set.Icc (0 : ℝ) (1 / 2)) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (1 / 2))
      (fun u hu => (hdg' u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hdg' u (interior_subset hu)).hasDerivWithinAt)
      (fun u hu => by
        have hu' := interior_subset hu
        exact div_nonneg (mul_nonneg (sq_nonneg u) (by nlinarith [hu'.1, hu'.2]))
          (by nlinarith [hu'.1, hu'.2]))
  have hg_mono : MonotoneOn g (Set.Icc (0 : ℝ) (1 / 2)) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (1 / 2))
      (fun u hu => (hdg u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hdg u (interior_subset hu)).hasDerivWithinAt)
      (fun u hu => by
        have hu' := interior_subset hu
        have hg'0 : g' 0 = 0 := by simp [g']
        rw [← hg'0]; exact hg'_mono ⟨le_rfl, by norm_num⟩ hu' hu'.1)
  have hg0 : g 0 = 0 := by simp [g]
  have hge : 0 ≤ g t := hg0 ▸ hg_mono ⟨le_rfl, by norm_num⟩ ⟨ht0, ht2⟩ ht0
  simp only [g] at hge; linarith

/-- Pointwise Gibbs inequality: for `z, w ≥ 0` with `w = 0 → z = 0`, `z - w ≤ z log z - z log w`. -/
theorem gibbs_ineq_pointwise {z w : ℝ} (hz : 0 ≤ z) (hw : 0 ≤ w) (hzw : w = 0 → z = 0) :
    z - w ≤ z * Real.log z - z * Real.log w := by
  rcases hz.eq_or_lt with rfl | hzpos
  · simp [hw]
  · have hwpos : 0 < w := lt_of_le_of_ne hw fun h => hzpos.ne' (hzw h.symm)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hwpos hzpos)
    rw [Real.log_div hwpos.ne' hzpos.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hzpos.le
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ hzpos.ne', mul_one] at hmul
    linarith

/-- Superadditivity of `x ↦ x log x` on `[0, ∞)`. -/
theorem add_mul_log_ge {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x * Real.log x + y * Real.log y ≤ (x + y) * Real.log (x + y) := by
  rcases hx.eq_or_lt with rfl | hxpos
  · simp
  · rcases hy.eq_or_lt with rfl | hypos
    · simp
    · have h1 := Real.log_le_log hxpos (by linarith : x ≤ x + y)
      have h2 := Real.log_le_log hypos (by linarith : y ≤ x + y)
      nlinarith

/-- Finite-sum superadditivity of `x ↦ x log x` on `[0, ∞)`. -/
theorem sum_mul_log_ge {ι : Type*} (s : Finset ι) {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i * Real.log (f i) ≤ (∑ i ∈ s, f i) * Real.log (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact (add_le_add le_rfl (ih hft)).trans
      (add_mul_log_ge hfa (Finset.sum_nonneg hft))

/-- Quadratic remainder bound for `(1 + x)^n - 1 - n x` when `n ≥ 2` and `|x| ≤ B`. -/
theorem abs_one_add_pow_sub_le {n : ℕ} (hn : 2 ≤ n) {x B : ℝ} (hx : |x| ≤ B) :
    |(1 + x) ^ n - 1 - (n : ℝ) * x| ≤
      ((n : ℝ) * ((n : ℝ) - 1) / 2) * x ^ 2 * (1 + B) ^ (n - 2) := by
  have hB : 0 ≤ B := (abs_nonneg x).trans hx
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [Nat.cast_ofNat, Nat.sub_self, pow_zero, mul_one]
    have hEq : (1 + x) ^ 2 - 1 - 2 * x = x ^ 2 := by ring
    rw [hEq, abs_of_nonneg (sq_nonneg x)]; ring_nf; exact le_rfl
  | succ k hk ih =>
    have h1x : |1 + x| ≤ 1 + B := by
      calc |1 + x| ≤ |1| + |x| := abs_add_le 1 x
        _ ≤ 1 + B := by rw [abs_one]; linarith
    have hid : (1 + x) ^ (k + 1) - 1 - ((k + 1 : ℕ) : ℝ) * x =
        (1 + x) * ((1 + x) ^ k - 1 - (k : ℝ) * x) + (k : ℝ) * x ^ 2 := by
      push_cast; ring
    have hpow : (1 : ℝ) ≤ (1 + B) ^ (k - 1) := one_le_pow₀ (by linarith)
    have hkm : k - 1 = (k - 2) + 1 := by omega
    have hterm1 : |1 + x| * |(1 + x) ^ k - 1 - (k : ℝ) * x| ≤
        (1 + B) * (((k : ℝ) * ((k : ℝ) - 1) / 2) * x ^ 2 * (1 + B) ^ (k - 2)) :=
      mul_le_mul h1x ih (abs_nonneg _) (by linarith)
    have hterm2 : (k : ℝ) * x ^ 2 ≤ (k : ℝ) * x ^ 2 * (1 + B) ^ (k - 1) :=
      le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg k) (sq_nonneg x)) hpow
    calc |(1 + x) ^ (k + 1) - 1 - ((k + 1 : ℕ) : ℝ) * x|
        ≤ |(1 + x) * ((1 + x) ^ k - 1 - (k : ℝ) * x)| + |(k : ℝ) * x ^ 2| := by
          rw [hid]; exact abs_add_le _ _
      _ = |1 + x| * |(1 + x) ^ k - 1 - (k : ℝ) * x| + (k : ℝ) * x ^ 2 := by
          rw [abs_mul, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k) (sq_nonneg x))]
      _ ≤ (1 + B) * (((k : ℝ) * ((k : ℝ) - 1) / 2) * x ^ 2 * (1 + B) ^ (k - 2)) +
            (k : ℝ) * x ^ 2 * (1 + B) ^ (k - 1) := add_le_add hterm1 hterm2
      _ = (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) / 2) * x ^ 2 * (1 + B) ^ (k + 1 - 2) := by
          have : k + 1 - 2 = k - 1 := by omega
          rw [this, hkm, pow_succ]; push_cast; ring

private lemma integrable_finset_sum_meas {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    (m : ι → Measure α) (f : α → ℝ) (hint : ∀ i ∈ s, Integrable f (m i)) :
    Integrable f (∑ i ∈ s, m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero_measure]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hint a (Finset.mem_insert_self a t)).add_measure
      (ih fun i hi => hint i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_meas {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    (m : ι → Measure α) (f : α → ℝ) (hint : ∀ i ∈ s, Integrable f (m i)) :
    ∫ y, f y ∂(∑ i ∈ s, m i) = ∑ i ∈ s, ∫ y, f y ∂m i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha_int : Integrable f (m a) := hint a (Finset.mem_insert_self a t)
    have ht_int : Integrable f (∑ i ∈ t, m i) :=
      integrable_finset_sum_meas t m f fun i hi => hint i (Finset.mem_insert_of_mem hi)
    rw [integral_add_measure ha_int ht_int,
      ih (fun i hi => hint i (Finset.mem_insert_of_mem hi))]

/-- Finite-support discrete probability measure `∑_i w_i δ_{x_i}`. -/
@[expose] noncomputable def finProbMeasure {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) (x : ι → α) :
    ProbabilityMeasure α :=
  ⟨∑ i : ι, ENNReal.ofReal (w i) • Measure.dirac (x i), by
    refine ⟨?_⟩
    rw [← Measure.sum_fintype, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i), hsum, ENNReal.ofReal_one]⟩

/-- Integral of any function against a finite-support probability measure. -/
theorem integral_finProbMeasure {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    [MeasurableSingletonClass α] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (x : ι → α) (f : α → ℝ) :
    ∫ y, f y ∂(finProbMeasure w hw hsum x : Measure α) = ∑ i : ι, w i * f (x i) := by
  change ∫ y, f y ∂(∑ i : ι, ENNReal.ofReal (w i) • Measure.dirac (x i)) = _
  rw [integral_finset_sum_meas Finset.univ _ f (fun i _ =>
    (integrable_dirac (a := x i) (f := f) (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hw i), smul_eq_mul, integral_dirac]

/-- Product of `k` copies of a finite-support probability measure. -/
theorem pi_finProbMeasure {ι α : Type*} [Fintype ι] [MeasurableSpace α] (k : ℕ)
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) (x : ι → α) :
    Measure.pi (fun _ : Fin k => (finProbMeasure w hw hsum x : Measure α)) =
      ∑ c : Fin k → ι, ENNReal.ofReal (∏ j : Fin k, w (c j)) •
        Measure.dirac (fun j : Fin k => x (c j)) := by
  classical
  refine Measure.pi_eq (μ := fun _ : Fin k => (finProbMeasure w hw hsum x : Measure α))
    fun s hs => ?_
  rw [← Measure.sum_fintype, Measure.sum_apply _ (.univ_pi hs), tsum_fintype]
  have hEach : ∀ j : Fin k, (finProbMeasure w hw hsum x : Measure α) (s j) =
      ∑ i : ι, ENNReal.ofReal (w i) * (s j).indicator 1 (x i) := fun j => by
    change (∑ i : ι, ENNReal.ofReal (w i) • Measure.dirac (x i)) (s j) = _
    rw [← Measure.sum_fintype, Measure.sum_apply _ (hs j), tsum_fintype]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (hs j)]
  simp_rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (.univ_pi hs), hEach]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.prod_mul_distrib, ENNReal.ofReal_prod_of_nonneg (fun j _ => hw (c j))]
  congr 1
  by_cases hc : (fun j : Fin k => x (c j)) ∈ Set.univ.pi s
  · rw [Set.indicator_of_mem hc, Pi.one_apply]
    exact (Finset.prod_eq_one fun j _ => by
      rw [Set.indicator_of_mem (hc j (Set.mem_univ j)), Pi.one_apply]).symm
  · rw [Set.indicator_of_notMem hc]
    obtain ⟨j, hj⟩ := by simpa [Set.mem_univ_pi] using hc
    exact (Finset.prod_eq_zero (Finset.mem_univ j) (by rw [Set.indicator_of_notMem hj])).symm

/-- Integral against the `k`-fold pi measure of a finite-support probability measure. -/
theorem integral_pi_finProbMeasure {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    [MeasurableSingletonClass α] (k : ℕ) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1) (x : ι → α) (f : (Fin k → α) → ℝ) :
    ∫ y, f y ∂Measure.pi (fun _ : Fin k => (finProbMeasure w hw hsum x : Measure α)) =
      ∑ c : Fin k → ι, (∏ j : Fin k, w (c j)) * f (fun j => x (c j)) := by
  rw [pi_finProbMeasure k hw hsum x, integral_finset_sum_meas Finset.univ _ f (fun c _ =>
    (integrable_dirac (a := fun j => x (c j)) (f := f) (by simp)).smul_measure
      ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (Finset.prod_nonneg fun j _ => hw (c j)),
    smul_eq_mul, integral_dirac]

/-- Two-fold product of a finite-support probability measure. -/
theorem prod_finProbMeasure {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) (x : ι → α) :
    (finProbMeasure w hw hsum x : Measure α).prod (finProbMeasure w hw hsum x : Measure α) =
      ∑ p : ι × ι, ENNReal.ofReal (w p.1 * w p.2) • Measure.dirac (x p.1, x p.2) := by
  have : ∀ i : ι, SFinite (ENNReal.ofReal (w i) • Measure.dirac (x i)) := fun i => by
    have : IsFiniteMeasure (ENNReal.ofReal (w i) • Measure.dirac (x i)) := ⟨by simp⟩
    infer_instance
  change (∑ i : ι, ENNReal.ofReal (w i) • Measure.dirac (x i)).prod
      (∑ j : ι, ENNReal.ofReal (w j) • Measure.dirac (x j)) = _
  rw [← Measure.sum_fintype, ← Measure.sum_fintype, Measure.prod_sum_left]
  simp_rw [Measure.prod_sum_right, Measure.sum_fintype, Measure.prod_smul_left,
    Measure.prod_smul_right, Measure.dirac_prod_dirac, smul_smul, ← ENNReal.ofReal_mul (hw _)]
  rw [Fintype.sum_prod_type]

/-- Integral against the product of a finite-support probability measure with itself. -/
theorem integral_prod_finProbMeasure {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    [MeasurableSingletonClass α] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (x : ι → α) (f : α × α → ℝ) :
    ∫ p, f p ∂((finProbMeasure w hw hsum x : Measure α).prod
        (finProbMeasure w hw hsum x : Measure α)) =
      ∑ i : ι, ∑ j : ι, w i * w j * f (x i, x j) := by
  rw [prod_finProbMeasure hw hsum x, integral_finset_sum_meas Finset.univ _ f (fun p _ =>
    (integrable_dirac (a := (x p.1, x p.2)) (f := f) (by simp)).smul_measure
      ENNReal.ofReal_ne_top)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (mul_nonneg (hw i) (hw j)), smul_eq_mul,
    integral_dirac]

/-- Coordinate evaluation on `Simplex Ω` is continuous. -/
theorem continuous_simplex_coord {Ω : Type*} [Fintype Ω] (a : Ω) :
    Continuous (fun μ : Simplex Ω => μ.1 a) :=
  (continuous_apply a).comp continuous_subtype_val

/-- Every coordinate of `μ : Simplex Ω` lies in `[0, 1]`. -/
theorem simplex_coord_le_one {Ω : Type*} [Fintype Ω] (μ : Simplex Ω) (a : Ω) : μ.1 a ≤ 1 := by
  have h := Finset.single_le_sum (fun b _ => μ.2.1 b) (Finset.mem_univ a)
  linarith [μ.2.2]

/-- If a probability measure `ν` on `Simplex Ω` is not `δ_{π₀}`, some coordinate has positive
squared deviation from `π₀`. -/
theorem exists_sq_integral_pos_of_ne_dirac {Ω : Type*} [Fintype Ω]
    {ν : ProbabilityMeasure (Simplex Ω)} {π₀ : Simplex Ω} (hne : ν ≠ diracMessageDist π₀) :
    ∃ a : Ω, 0 < ∫ μ : Simplex Ω, (μ.1 a - π₀.1 a) ^ 2 ∂(ν : Measure (Simplex Ω)) := by
  by_contra h
  push Not at h
  have hae : ∀ a : Ω, ∀ᵐ μ ∂(ν : Measure (Simplex Ω)), μ.1 a = π₀.1 a := fun a => by
    have hcont : Continuous (fun μ : Simplex Ω => (μ.1 a - π₀.1 a) ^ 2) :=
      ((continuous_simplex_coord a).sub continuous_const).pow 2
    have hbdd : ∀ μ : Simplex Ω, ‖(μ.1 a - π₀.1 a) ^ 2‖ ≤ 4 := fun μ => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 := μ.2.1 a; have h2 := simplex_coord_le_one μ a
      have h3 := π₀.2.1 a; have h4 := simplex_coord_le_one π₀ a
      nlinarith
    have hint : Integrable (fun μ : Simplex Ω => (μ.1 a - π₀.1 a) ^ 2) (ν : Measure (Simplex Ω)) :=
      Integrable.of_bound hcont.aestronglyMeasurable 4 (ae_of_all _ hbdd)
    have hzero : ∫ μ : Simplex Ω, (μ.1 a - π₀.1 a) ^ 2 ∂(ν : Measure (Simplex Ω)) = 0 :=
      le_antisymm (h a) (integral_nonneg fun _ => sq_nonneg _)
    have hsq0 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hint).mp hzero
    filter_upwards [hsq0] with μ hμ
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hμ)
  have hae_eq : ∀ᵐ μ ∂(ν : Measure (Simplex Ω)), μ = π₀ := by
    filter_upwards [ae_all_iff.mpr hae] with μ hμ
    exact Subtype.ext (funext hμ)
  apply hne
  ext s hs
  change (ν : Measure (Simplex Ω)) s = Measure.dirac π₀ s
  rw [Measure.dirac_apply' π₀ hs]
  have hcompl : (ν : Measure (Simplex Ω)) {μ | μ ≠ π₀} = 0 := by
    simpa [ae_iff] using hae_eq
  by_cases hmem : π₀ ∈ s
  · rw [Set.indicator_of_mem hmem, Pi.one_apply]
    have hsub : sᶜ ⊆ {μ : Simplex Ω | μ ≠ π₀} := fun μ hμ hEq => hμ (hEq ▸ hmem)
    have hsc : (ν : Measure (Simplex Ω)) sᶜ = 0 := measure_mono_null hsub hcompl
    have := measure_add_measure_compl hs (μ := (ν : Measure (Simplex Ω)))
    rw [hsc, add_zero, measure_univ] at this; exact this
  · rw [Set.indicator_of_notMem hmem]
    have hsub : s ⊆ {μ : Simplex Ω | μ ≠ π₀} := fun μ hμ hEq => hmem (hEq ▸ hμ)
    exact measure_mono_null hsub hcompl

/-- Piecewise-linear interpolation of a discrete-convex sequence on `ℕ` is convex on `[0, ∞)`. -/
theorem convexOn_piecewiseLinear_of_convex {a : ℕ → ℝ}
    (hconv : ∀ k : ℕ, 2 * a (k + 1) ≤ a k + a (k + 2)) :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun r =>
      let k := Nat.floor r
      (1 - r + (k : ℝ)) * a k + (r - (k : ℝ)) * a (k + 1)) := by
  let f : ℝ → ℝ := fun r =>
    let k := Nat.floor r
    (1 - r + (k : ℝ)) * a k + (r - (k : ℝ)) * a (k + 1)
  let L : ℕ → ℝ → ℝ := fun m r => a m + (a (m + 1) - a m) * (r - (m : ℝ))
  have hd_mono : Monotone (fun k => a (k + 1) - a k) := monotone_nat_of_le_succ fun k => by
    linarith [hconv k]
  have hL_nat : ∀ m k : ℕ, L m (k : ℝ) ≤ a k := fun m k => by
    simp only [L]
    rcases le_total m k with hmk | hkm
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hmk
      clear hmk
      induction j with
      | zero => simp
      | succ j ih =>
        have hstep : a (m + 1) - a m ≤ a (m + j + 1) - a (m + j) := hd_mono (by omega)
        rw [← add_assoc]; push_cast at ih ⊢; linarith
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkm
      clear hkm
      induction j with
      | zero => simp
      | succ j ih =>
        have hup : a (k + j + 1) - a (k + j) ≤ a (k + j + 2) - a (k + j + 1) := hd_mono (by omega)
        have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        rw [← add_assoc]; push_cast at ih ⊢; nlinarith
  have hL_le : ∀ m : ℕ, ∀ r : ℝ, 0 ≤ r → L m r ≤ f r := fun m r hr => by
    set k := Nat.floor r
    have hfk1 : 0 ≤ r - (k : ℝ) := sub_nonneg.mpr (Nat.floor_le hr)
    have hfk2 : 0 ≤ 1 - r + (k : ℝ) := by
      have : r < (k : ℝ) + 1 := Nat.lt_floor_add_one r; linarith
    have haff : L m r = (1 - r + (k : ℝ)) * L m (k : ℝ) +
        (r - (k : ℝ)) * L m ((k + 1 : ℕ) : ℝ) := by
      simp only [L]; push_cast; ring
    rw [haff]
    exact add_le_add (mul_le_mul_of_nonneg_left (hL_nat m k) hfk2)
      (mul_le_mul_of_nonneg_left (hL_nat m (k + 1)) hfk1)
  have hL_eq : ∀ r : ℝ, L (Nat.floor r) r = f r := fun r => by simp only [L, f]; ring
  refine ⟨convex_Ici 0, fun x hx y hy u v hu hv huv => ?_⟩
  have hxy : 0 ≤ u * x + v * y := add_nonneg (mul_nonneg hu hx) (mul_nonneg hv hy)
  set m := Nat.floor (u * x + v * y)
  have haff : L m (u * x + v * y) = u * L m x + v * L m y := by
    simp only [L]
    linear_combination -(a m - (a (m + 1) - a m) * (m : ℝ)) * huv
  simpa only [smul_eq_mul, f] using (show f (u * x + v * y) ≤ u * f x + v * f y from by
    rw [← hL_eq (u * x + v * y), haff]
    exact add_le_add (mul_le_mul_of_nonneg_left (hL_le m x hx) hu)
      (mul_le_mul_of_nonneg_left (hL_le m y hy) hv))

end ElementaryTools

/-! ### 2. Unified fourth-order Kesten–Stigum perturbation bound (Eq. `eq:unified-fourth-order`) -/

section UnifiedKS

private lemma choose_two_cast (k : ℕ) : (Nat.choose k 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, ih]; push_cast; ring

private lemma half_pow_sum_one (k : ℕ) : ∑ _c : Fin k → Bool, (1 / 2 : ℝ) ^ k = 1 := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow]
  exact mul_inv_cancel₀ (pow_ne_zero k two_ne_zero)

private lemma real_eigenpair_of_nonconstant {Ω : Type*} [Fintype Ω] (bk : BetheKernel Ω) {t : ℝ}
    (hPreal : ∀ a b : Ω, (bk.P (t : ℂ) a b).im = 0)
    (hπpos : ∀ a : Ω, 0 < (bk.π (t : ℂ) a).re) {κ : ℂ}
    (hκ : IsNonconstantEigenvalue bk (t : ℂ) κ) :
    κ.im = 0 ∧ ∃ w : Ω → ℝ, (∑ a : Ω, (bk.π (t : ℂ) a).re * w a = 0) ∧
      (∑ a : Ω, (bk.π (t : ℂ) a).re * w a ^ 2 = 1) ∧
      ∀ a : Ω, ∑ b : Ω, (bk.M (t : ℂ) a b).re * ((bk.π (t : ℂ) b).re * w b) = κ.re * w a := by
  rcases hκ with ⟨v, hv0, hvorth, hveig⟩
  have hR : ∀ z : ℂ, z.im = 0 → z = (z.re : ℂ) := fun z hz => Complex.ext rfl hz
  have hπim : ∀ a : Ω, (bk.π (t : ℂ) a).im = 0 := fun a => by simp [BetheKernel.π, hPreal]
  have hπne : ∀ a : Ω, bk.π (t : ℂ) a ≠ 0 := fun a h => (hπpos a).ne' (by simp [h])
  have hMreal : ∀ a b : Ω, (bk.M (t : ℂ) a b).im = 0 := fun a b => by
    rw [BetheKernel.M, hR _ (hPreal a b), hR _ (hπim a), hR _ (hπim b),
      ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_im]
  have hKreal : ∀ a b : Ω, (bk.K (t : ℂ) a b).im = 0 := fun a b => by
    rw [BetheKernel.K, hR _ (hPreal a b), hR _ (hπim a), ← Complex.ofReal_div, Complex.ofReal_im]
  have hκim : κ.im = 0 := by
    have hLHS : (∑ a : Ω, bk.π (t : ℂ) a * starRingEnd ℂ (v a) * (κ * v a)) =
        κ * ∑ a : Ω, bk.π (t : ℂ) a * (starRingEnd ℂ (v a) * v a) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
    have hRHS : (∑ a : Ω, bk.π (t : ℂ) a * starRingEnd ℂ (v a) * (κ * v a)) =
        ∑ a : Ω, ∑ b : Ω, bk.P (t : ℂ) a b * (starRingEnd ℂ (v a) * v b) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← hveig a, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by rw [BetheKernel.K]; field_simp [hπne a]
    have him0 : (∑ a : Ω, ∑ b : Ω, bk.P (t : ℂ) a b * (starRingEnd ℂ (v a) * v b)).im = 0 := by
      have hterm : ∀ a b : Ω, (bk.P (t : ℂ) a b * (starRingEnd ℂ (v a) * v b)).im =
          (bk.P (t : ℂ) a b).re * ((v a).re * (v b).im - (v a).im * (v b).re) := fun a b => by
        simp only [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im, hPreal]; ring
      simp_rw [Complex.im_sum, hterm]
      have hskew : (∑ a : Ω, ∑ b : Ω,
            (bk.P (t : ℂ) a b).re * ((v a).re * (v b).im - (v a).im * (v b).re)) =
          -(∑ a : Ω, ∑ b : Ω,
            (bk.P (t : ℂ) a b).re * ((v a).re * (v b).im - (v a).im * (v b).re)) := by
        conv_lhs => rw [Finset.sum_comm]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun b _ => by rw [bk.P_symm (t : ℂ) b a]; ring
      linarith
    have hnormim : (∑ a : Ω, bk.π (t : ℂ) a * (starRingEnd ℂ (v a) * v a)).im = 0 := by
      rw [Complex.im_sum]
      exact Finset.sum_eq_zero fun a _ => by
        simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, hπim]; ring
    have hnormpos : 0 < (∑ a : Ω, bk.π (t : ℂ) a * (starRingEnd ℂ (v a) * v a)).re := by
      have hterm : ∀ a : Ω, (bk.π (t : ℂ) a * (starRingEnd ℂ (v a) * v a)).re =
          (bk.π (t : ℂ) a).re * Complex.normSq (v a) := fun a => by
        simp [Complex.mul_re, hπim, Complex.normSq_apply]
      rw [Complex.re_sum]; simp_rw [hterm]
      obtain ⟨a₀, ha₀⟩ : ∃ a : Ω, v a ≠ 0 := by by_contra h; push Not at h; exact hv0 (funext h)
      exact Finset.sum_pos' (fun a _ => mul_nonneg (hπpos a).le (Complex.normSq_nonneg _))
        ⟨a₀, Finset.mem_univ a₀, mul_pos (hπpos a₀) (Complex.normSq_pos.mpr ha₀)⟩
    have hEq := congrArg Complex.im (hLHS.symm.trans hRHS)
    rw [him0, Complex.mul_im, hnormim, mul_zero, zero_add] at hEq
    exact (mul_eq_zero.mp hEq).resolve_right hnormpos.ne'
  have hu_ex : ∃ u : Ω → ℝ, u ≠ 0 ∧ (∑ a : Ω, (bk.π (t : ℂ) a).re * u a = 0) ∧
      ∀ a : Ω, ∑ b : Ω, (bk.K (t : ℂ) a b).re * u b = κ.re * u a := by
    by_cases hre : (fun a : Ω => (v a).re) ≠ 0
    · refine ⟨fun a => (v a).re, hre, ?_, fun a => ?_⟩
      · simpa [Complex.re_sum, Complex.mul_re, hπim] using congrArg Complex.re hvorth
      · simpa [Complex.re_sum, Complex.mul_re, hKreal, hκim] using congrArg Complex.re (hveig a)
    · push Not at hre
      have him : (fun a : Ω => (v a).im) ≠ 0 := fun h => hv0 (funext fun a =>
        Complex.ext (congrFun hre a) (congrFun h a))
      refine ⟨fun a => (v a).im, him, ?_, fun a => ?_⟩
      · simpa [Complex.im_sum, Complex.mul_im, hπim] using congrArg Complex.im hvorth
      · have h := congrArg Complex.im (hveig a)
        rw [Complex.im_sum] at h
        simpa [Complex.mul_im, hKreal, hκim] using h
  rcases hu_ex with ⟨u, hu0, huorth, hueig⟩
  obtain ⟨a₀, ha₀⟩ : ∃ a : Ω, u a ≠ 0 := by by_contra h; push Not at h; exact hu0 (funext h)
  have hSpos : 0 < ∑ a : Ω, (bk.π (t : ℂ) a).re * u a ^ 2 :=
    Finset.sum_pos' (fun a _ => mul_nonneg (hπpos a).le (sq_nonneg _))
      ⟨a₀, Finset.mem_univ a₀, mul_pos (hπpos a₀) (sq_pos_of_ne_zero ha₀)⟩
  set s := Real.sqrt (∑ a : Ω, (bk.π (t : ℂ) a).re * u a ^ 2)
  refine ⟨hκim, fun a => u a / s, ?_, ?_, fun a => ?_⟩
  · simp_rw [mul_div_assoc', ← Finset.sum_div, huorth, zero_div]
  · simp_rw [div_pow, mul_div_assoc', ← Finset.sum_div]
    rw [show s ^ 2 = ∑ a : Ω, (bk.π (t : ℂ) a).re * u a ^ 2 from Real.sq_sqrt hSpos.le,
      div_self hSpos.ne']
  · have hKeq : ∀ b : Ω, (bk.K (t : ℂ) a b).re = (bk.M (t : ℂ) a b).re * (bk.π (t : ℂ) b).re :=
      fun b => by
        have h := congrArg Complex.re (bk.K_eq_M_mul_π (z := (t : ℂ)) (a := a) (hπne b))
        rw [Complex.mul_re, hMreal a b, hπim b, mul_zero, sub_zero] at h; exact h
    calc ∑ b : Ω, (bk.M (t : ℂ) a b).re * ((bk.π (t : ℂ) b).re * (u b / s))
        = (∑ b : Ω, (bk.K (t : ℂ) a b).re * u b) / s := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun b _ => by rw [hKeq b]; ring
      _ = κ.re * (u a / s) := by rw [hueig a, mul_div_assoc]

private lemma prod_one_add_split {k : ℕ} (f : Fin k → ℝ) :
    (∏ j : Fin k, (1 + f j)) = 1 + (∑ j : Fin k, f j) +
      (∑ s ∈ (Finset.univ : Finset (Fin k)).powersetCard 2, ∏ j ∈ s, f j) +
      ∑ s ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun s => 3 ≤ #s), ∏ j ∈ s, f j := by
  classical
  rw [Finset.prod_one_add]
  let P := (Finset.univ : Finset (Fin k)).powerset
  have hpart : P = (P.filter (fun s => #s = 0)) ∪ (P.filter (fun s => #s = 1)) ∪
      (P.filter (fun s => #s = 2)) ∪ (P.filter (fun s => 3 ≤ #s)) := by
    ext s
    simp only [Finset.mem_union, Finset.mem_filter, P, Finset.mem_powerset, Finset.subset_univ,
      true_and]
    have hcard : #s = 0 ∨ #s = 1 ∨ #s = 2 ∨ 3 ≤ #s := by omega
    tauto
  have hd01 : Disjoint (P.filter (fun s => #s = 0)) (P.filter (fun s => #s = 1)) :=
    Finset.disjoint_filter.mpr fun _ _ h0 h1 => by omega
  have hd012 : Disjoint ((P.filter (fun s => #s = 0)) ∪ (P.filter (fun s => #s = 1)))
      (P.filter (fun s => #s = 2)) :=
    Finset.disjoint_left.mpr fun s hs h2 => by
      simp only [Finset.mem_union, Finset.mem_filter] at hs h2; omega
  have hd0123 : Disjoint (((P.filter (fun s => #s = 0)) ∪ (P.filter (fun s => #s = 1))) ∪
      (P.filter (fun s => #s = 2))) (P.filter (fun s => 3 ≤ #s)) :=
    Finset.disjoint_left.mpr fun s hs h3 => by
      simp only [Finset.mem_union, Finset.mem_filter] at hs h3; omega
  conv_lhs => rw [show (Finset.univ : Finset (Fin k)).powerset = P from rfl, hpart]
  rw [Finset.sum_union hd0123, Finset.sum_union hd012, Finset.sum_union hd01]
  have h0 : ∑ s ∈ P.filter (fun s => #s = 0), ∏ j ∈ s, f j = 1 := by
    rw [show P.filter (fun s => #s = 0) = {∅} by ext s; simp [P, Finset.card_eq_zero]]; simp
  have h1 : ∑ s ∈ P.filter (fun s => #s = 1), ∏ j ∈ s, f j = ∑ j : Fin k, f j := by
    rw [show P.filter (fun s => #s = 1) = (Finset.univ : Finset (Fin k)).image (fun j => {j}) by
      ext s; simp only [P, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
        Finset.mem_image, Finset.mem_univ, Finset.card_eq_one, eq_comm]]
    rw [Finset.sum_image (fun a _ b _ h => Finset.singleton_injective h)]; simp
  have h2 : P.filter (fun s => #s = 2) = (Finset.univ : Finset (Fin k)).powersetCard 2 := by
    ext s; simp [P, Finset.mem_powersetCard]
  rw [h0, h1, h2]

private lemma rademacher_pair_sum_sq (k : ℕ) :
    let sgn : Bool → ℝ := fun b => if b then 1 else -1
    let S2 : (Fin k → Bool) → ℝ := fun c =>
      ∑ s ∈ (Finset.univ : Finset (Fin k)).powersetCard 2, ∏ j ∈ s, sgn (c j)
    ∑ c : Fin k → Bool, (1 / 2 : ℝ) ^ k * S2 c ^ 2 = ((k : ℝ) * ((k : ℝ) - 1) / 2) := by
  classical
  intro sgn S2
  have hsq : ∀ c : Fin k → Bool, S2 c ^ 2 =
      ∑ s₁ ∈ (Finset.univ : Finset (Fin k)).powersetCard 2,
        ∑ s₂ ∈ (Finset.univ : Finset (Fin k)).powersetCard 2,
          (∏ j ∈ s₁, sgn (c j)) * (∏ j ∈ s₂, sgn (c j)) := fun c => by
    simp only [S2, sq, Finset.sum_mul_sum]
  simp_rw [hsq, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ s₁ ∈ (Finset.univ : Finset (Fin k)).powersetCard 2,
      ∑ c : Fin k → Bool, ∑ s₂ ∈ (Finset.univ : Finset (Fin k)).powersetCard 2,
        (1 / 2 : ℝ) ^ k * ((∏ j ∈ s₁, sgn (c j)) * (∏ j ∈ s₂, sgn (c j))) = 1 := fun s₁ hs₁ => by
    rw [Finset.sum_comm, Finset.sum_eq_single s₁]
    · have hprod : ∀ c : Fin k → Bool,
          (∏ j ∈ s₁, sgn (c j)) * (∏ j ∈ s₁, sgn (c j)) = 1 := fun c => by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun j _ => by cases c j <;> simp [sgn]
      simp_rw [hprod, mul_one]; exact half_pow_sum_one k
    · intro s₂ _ hne
      have hex : ∃ j₀ : Fin k, (j₀ ∈ s₁ ∧ j₀ ∉ s₂) ∨ (j₀ ∈ s₂ ∧ j₀ ∉ s₁) := by
        by_contra hall; push Not at hall
        exact hne (Finset.ext fun j => ⟨(hall j).2, (hall j).1⟩)
      rcases hex with ⟨j₀, hj₀⟩
      let flip : (Fin k → Bool) ≃ (Fin k → Bool) :=
        { toFun := fun c j => if j = j₀ then !(c j) else c j
          invFun := fun c j => if j = j₀ then !(c j) else c j
          left_inv := fun c => funext fun j => by by_cases h : j = j₀ <;> simp [h]
          right_inv := fun c => funext fun j => by by_cases h : j = j₀ <;> simp [h] }
      have hfl : ∀ (c : Fin k → Bool) (s : Finset (Fin k)),
          (∏ j ∈ s, sgn (flip c j)) =
            (if j₀ ∈ s then -1 else 1) * ∏ j ∈ s, sgn (c j) := fun c s => by
        by_cases hm : j₀ ∈ s
        · simp only [hm, ↓reduceIte]
          rw [← Finset.mul_prod_erase s _ hm, ← Finset.mul_prod_erase s _ hm]
          have heq : ∏ j ∈ s.erase j₀, sgn (flip c j) = ∏ j ∈ s.erase j₀, sgn (c j) :=
            Finset.prod_congr rfl fun j hj => by simp [flip, (Finset.mem_erase.mp hj).1]
          rw [heq]; cases hcj : c j₀ <;> simp [sgn, flip, hcj]
        · simp only [hm, ↓reduceIte, one_mul]
          exact Finset.prod_congr rfl fun j hj => by
            simp [flip, show j ≠ j₀ from fun h => hm (h ▸ hj)]
      have hneg : ∀ c : Fin k → Bool,
          (∏ j ∈ s₁, sgn (flip c j)) * (∏ j ∈ s₂, sgn (flip c j)) =
            -((∏ j ∈ s₁, sgn (c j)) * (∏ j ∈ s₂, sgn (c j))) := fun c => by
        rw [hfl c s₁, hfl c s₂]
        rcases hj₀ with ⟨h1, h2⟩ | ⟨h2, h1⟩ <;> simp [h1, h2]
      have hS := Equiv.sum_comp flip (fun c =>
        (1 / 2 : ℝ) ^ k * ((∏ j ∈ s₁, sgn (c j)) * (∏ j ∈ s₂, sgn (c j))))
      simp_rw [hneg, mul_neg, Finset.sum_neg_distrib] at hS
      linarith
    · intro h; exact absurd hs₁ h
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, choose_two_cast]

private lemma ks_perturb_int_bound {Ω : Type*} [Fintype Ω] (bk : BetheKernel Ω) {t κr W : ℝ}
    {w : Ω → ℝ} (hπpos : ∀ a : Ω, 0 < (bk.π (t : ℂ) a).re)
    (hπsum : ∑ a : Ω, (bk.π (t : ℂ) a).re = 1)
    (hMπ : ∀ a : Ω, ∑ b : Ω, (bk.M (t : ℂ) a b).re * (bk.π (t : ℂ) b).re = 1)
    (hworth : ∑ a : Ω, (bk.π (t : ℂ) a).re * w a = 0)
    (hwnorm : ∑ a : Ω, (bk.π (t : ℂ) a).re * w a ^ 2 = 1)
    (hweig : ∀ a : Ω, ∑ b : Ω, (bk.M (t : ℂ) a b).re * ((bk.π (t : ℂ) b).re * w b) = κr * w a)
    (hW0 : 0 ≤ W) (hw_le : ∀ a : Ω, |w a| ≤ W) (k : ℕ) :
    let B2 : ℝ := ((k : ℝ) * ((k : ℝ) - 1) / 2) * κr ^ 2
    let B3 : ℝ := (2 * (1 + |κr| * W)) ^ k
    let C : ℝ := B2 * B3 + (1 / 6) * (B2 + B3) ^ 3 + ((k : ℝ) / 2) * κr ^ 4
    ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ε ^ 2 * |κr| ≤ 1 / 2 → (B2 + B3) * ε ^ 2 ≤ 1 / 2 →
      ∀ (hμ : ∀ b : Bool, ∀ a : Ω,
        0 ≤ (bk.π (t : ℂ) a).re * (1 + ε * (if b then (1 : ℝ) else -1) * w a)),
      let pts : Bool → Simplex Ω := fun b =>
        ⟨fun a => (bk.π (t : ℂ) a).re * (1 + ε * (if b then (1 : ℝ) else -1) * w a), hμ b, by
          simp_rw [mul_add, mul_one, Finset.sum_add_distrib, hπsum,
            show ∀ a, (bk.π (t : ℂ) a).re * (ε * (if b then (1 : ℝ) else -1) * w a) =
              (ε * (if b then (1 : ℝ) else -1)) * ((bk.π (t : ℂ) a).re * w a) by intro a; ring,
            ← Finset.mul_sum, hworth, mul_zero, add_zero]⟩
      let ν := finProbMeasure (fun _ : Bool => (1 / 2 : ℝ)) (fun _ => by norm_num)
        (by norm_num [Fintype.sum_bool]) pts
      ((k : ℝ) / 4) * κr ^ 2 * (((k : ℝ) - 1) * κr ^ 2 - 1) * ε ^ 4 - C * ε ^ 5 ≤
        betheFunctionalInt bk k t ν := by
  classical
  intro B2 B3 C ε hε hε1 hεκ hεV hμ pts ν
  let sgn : Bool → ℝ := fun b => if b then 1 else -1
  let M : ℝ := |κr| * W
  have hM0 : 0 ≤ M := mul_nonneg (abs_nonneg _) hW0
  have hB2 : 0 ≤ B2 := by
    have : (0 : ℝ) ≤ (k : ℝ) * ((k : ℝ) - 1) := by
      rcases k with _ | k
      · simp
      · exact mul_nonneg (Nat.cast_nonneg _) (by push_cast; linarith)
    positivity
  have hB3 : 0 ≤ B3 := by positivity
  have hMpts : ∀ (b : Bool) (a : Ω),
      ∑ c : Ω, (bk.M (t : ℂ) a c).re * (pts b).1 c = 1 + ε * κr * sgn b * w a := fun b a => by
    have h1 : ∀ c : Ω, (bk.M (t : ℂ) a c).re * (pts b).1 c =
        (bk.M (t : ℂ) a c).re * (bk.π (t : ℂ) c).re +
          (ε * sgn b) * ((bk.M (t : ℂ) a c).re * ((bk.π (t : ℂ) c).re * w c)) := fun c => by
      simp only [pts, sgn]; ring
    simp_rw [h1, Finset.sum_add_distrib, hMπ a, ← Finset.mul_sum, hweig a]; ring
  have hEpts : ∀ b₁ b₂ : Bool,
      cavityEdgeFactor bk t (pts b₁) (pts b₂) = 1 + ε ^ 2 * κr * sgn b₁ * sgn b₂ := fun b₁ b₂ => by
    simp_rw [cavityEdgeFactor, mul_assoc, ← Finset.mul_sum, hMpts b₂]
    have h1 : ∀ a : Ω, (pts b₁).1 a * (1 + ε * κr * sgn b₂ * w a) =
        (bk.π (t : ℂ) a).re + (ε * sgn b₁ + ε * κr * sgn b₂) * ((bk.π (t : ℂ) a).re * w a) +
          (ε ^ 2 * κr * sgn b₁ * sgn b₂) * ((bk.π (t : ℂ) a).re * w a ^ 2) := fun a => by
      simp only [pts, sgn]; ring
    simp_rw [h1, Finset.sum_add_distrib, hπsum, ← Finset.mul_sum, hworth, hwnorm]; ring
  have hEint : ∫ p : Simplex Ω × Simplex Ω,
        cavityEdgeFactor bk t p.1 p.2 * Real.log (cavityEdgeFactor bk t p.1 p.2)
        ∂((ν : Measure (Simplex Ω)).prod (ν : Measure (Simplex Ω))) ≤
      (1 / 2 : ℝ) * κr ^ 2 * ε ^ 4 + κr ^ 4 * ε ^ 8 := by
    rw [integral_prod_finProbMeasure]; simp_rw [Fintype.sum_bool, hEpts]
    have hsym : (1 / 2 : ℝ) * (1 / 2) * ((1 + ε ^ 2 * κr * sgn true * sgn true) *
          Real.log (1 + ε ^ 2 * κr * sgn true * sgn true)) +
        (1 / 2) * (1 / 2) * ((1 + ε ^ 2 * κr * sgn true * sgn false) *
          Real.log (1 + ε ^ 2 * κr * sgn true * sgn false)) +
        ((1 / 2) * (1 / 2) * ((1 + ε ^ 2 * κr * sgn false * sgn true) *
          Real.log (1 + ε ^ 2 * κr * sgn false * sgn true)) +
        (1 / 2) * (1 / 2) * ((1 + ε ^ 2 * κr * sgn false * sgn false) *
          Real.log (1 + ε ^ 2 * κr * sgn false * sgn false))) =
        (1 / 2 : ℝ) * ((1 + ε ^ 2 * κr) * Real.log (1 + ε ^ 2 * κr) +
          (1 - ε ^ 2 * κr) * Real.log (1 - ε ^ 2 * κr)) := by
      simp only [sgn, ↓reduceIte, Bool.false_eq_true]; ring_nf
    rw [hsym]
    have habs : |ε ^ 2 * κr| ≤ 1 / 2 := by rw [abs_mul, abs_of_nonneg (sq_nonneg ε)]; exact hεκ
    calc (1 / 2 : ℝ) * ((1 + ε ^ 2 * κr) * Real.log (1 + ε ^ 2 * κr) +
            (1 - ε ^ 2 * κr) * Real.log (1 - ε ^ 2 * κr))
        ≤ (1 / 2 : ℝ) * (ε ^ 2 * κr) ^ 2 + (ε ^ 2 * κr) ^ 4 := sym_xlogx_le habs
      _ = (1 / 2 : ℝ) * κr ^ 2 * ε ^ 4 + κr ^ 4 * ε ^ 8 := by ring
  let S2 : (Fin k → Bool) → ℝ := fun c =>
    ∑ s ∈ (Finset.univ : Finset (Fin k)).powersetCard 2, ∏ j ∈ s, sgn (c j)
  let rem : (Fin k → Bool) → ℝ := fun c =>
    ∑ a : Ω, (bk.π (t : ℂ) a).re *
      ∑ s ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun s => 3 ≤ #s),
        ∏ j ∈ s, (ε * κr * sgn (c j) * w a)
  have hVsplit : ∀ c : Fin k → Bool,
      cavityVertexFactor bk k t (fun j => pts (c j)) - 1 = ε ^ 2 * κr ^ 2 * S2 c + rem c := by
    intro c; simp only [cavityVertexFactor, hMpts]
    simp_rw [prod_one_add_split, mul_add, Finset.sum_add_distrib, mul_one, hπsum]
    have h1zero : ∑ a : Ω, (bk.π (t : ℂ) a).re * (∑ j : Fin k, ε * κr * sgn (c j) * w a) = 0 := by
      have : ∀ a : Ω, (bk.π (t : ℂ) a).re * (∑ j : Fin k, ε * κr * sgn (c j) * w a) =
          (∑ j : Fin k, ε * κr * sgn (c j)) * ((bk.π (t : ℂ) a).re * w a) := fun a => by
        rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      simp_rw [this, ← Finset.mul_sum, hworth, mul_zero]
    have h2eq : ∑ a : Ω, (bk.π (t : ℂ) a).re *
          (∑ s ∈ (Finset.univ : Finset (Fin k)).powersetCard 2,
            ∏ j ∈ s, (ε * κr * sgn (c j) * w a)) = ε ^ 2 * κr ^ 2 * S2 c := by
      have hfac : ∀ a : Ω, ∀ s ∈ (Finset.univ : Finset (Fin k)).powersetCard 2,
          ∏ j ∈ s, (ε * κr * sgn (c j) * w a) = (ε ^ 2 * κr ^ 2 * w a ^ 2) * ∏ j ∈ s, sgn (c j) :=
        fun a s hs => by
          have hcard : #s = 2 := (Finset.mem_powersetCard.mp hs).2
          calc ∏ j ∈ s, (ε * κr * sgn (c j) * w a)
              = ∏ j ∈ s, ((ε * κr * w a) * sgn (c j)) := Finset.prod_congr rfl fun j _ => by ring
            _ = (∏ _j ∈ s, (ε * κr * w a)) * ∏ j ∈ s, sgn (c j) := Finset.prod_mul_distrib
            _ = (ε ^ 2 * κr ^ 2 * w a ^ 2) * ∏ j ∈ s, sgn (c j) := by
                rw [Finset.prod_const, hcard]; ring
      have hinner : ∀ a : Ω, (bk.π (t : ℂ) a).re *
            (∑ s ∈ (Finset.univ : Finset (Fin k)).powersetCard 2,
              ∏ j ∈ s, (ε * κr * sgn (c j) * w a)) =
          (ε ^ 2 * κr ^ 2 * S2 c) * ((bk.π (t : ℂ) a).re * w a ^ 2) := fun a => by
        rw [Finset.sum_congr rfl (hfac a), ← Finset.mul_sum]; simp only [S2]; ring
      simp_rw [hinner, ← Finset.mul_sum, hwnorm, mul_one]
    rw [h1zero, add_zero, h2eq]; simp only [rem]; ring
  have hS2_le : ∀ c : Fin k → Bool, |ε ^ 2 * κr ^ 2 * S2 c| ≤ B2 * ε ^ 2 := fun c => by
    have hS2b : |S2 c| ≤ (k : ℝ) * ((k : ℝ) - 1) / 2 := by
      calc |S2 c| ≤ ∑ s ∈ (Finset.univ : Finset (Fin k)).powersetCard 2,
            |∏ j ∈ s, sgn (c j)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ _s ∈ (Finset.univ : Finset (Fin k)).powersetCard 2, (1 : ℝ) :=
            Finset.sum_congr rfl fun s _ => by
              rw [Finset.abs_prod]
              exact Finset.prod_eq_one fun j _ => by cases c j <;> simp [sgn]
        _ = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
            rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_one, choose_two_cast]
    rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg ε) (sq_nonneg κr))]
    calc ε ^ 2 * κr ^ 2 * |S2 c| ≤ ε ^ 2 * κr ^ 2 * ((k : ℝ) * ((k : ℝ) - 1) / 2) :=
          mul_le_mul_of_nonneg_left hS2b (mul_nonneg (sq_nonneg ε) (sq_nonneg κr))
      _ = B2 * ε ^ 2 := by simp only [B2]; ring
  have hrem_le : ∀ c : Fin k → Bool, |rem c| ≤ B3 * ε ^ 3 := fun c => by
    have hterm : ∀ a : Ω, ∀ s ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun s => 3 ≤ #s),
        |∏ j ∈ s, (ε * κr * sgn (c j) * w a)| ≤ (1 + M) ^ k * ε ^ 3 := fun a s hs => by
      have h3 : 3 ≤ #s := (Finset.mem_filter.mp hs).2
      have hle : #s ≤ k := by simpa using Finset.card_le_univ s
      have hprod_le : ∏ j ∈ s, |ε * κr * sgn (c j) * w a| ≤ ∏ _j ∈ s, (M * ε) := by
        gcongr with j _
        have hsgn : |sgn (c j)| = 1 := by cases c j <;> simp [sgn]
        rw [abs_mul, abs_mul, abs_mul, hsgn, mul_one, abs_of_pos hε]
        calc ε * |κr| * |w a| ≤ ε * |κr| * W :=
              mul_le_mul_of_nonneg_left (hw_le a) (mul_nonneg hε.le (abs_nonneg _))
          _ = M * ε := by simp only [M]; ring
      calc |∏ j ∈ s, (ε * κr * sgn (c j) * w a)|
          = ∏ j ∈ s, |ε * κr * sgn (c j) * w a| := Finset.abs_prod _ _
        _ ≤ ∏ _j ∈ s, (M * ε) := hprod_le
        _ = M ^ #s * ε ^ #s := by rw [Finset.prod_const, mul_pow]
        _ ≤ (1 + M) ^ k * ε ^ 3 := mul_le_mul
            ((pow_le_pow_left₀ hM0 (by linarith) #s).trans (pow_le_pow_right₀ (by linarith) hle))
            (pow_le_pow_of_le_one hε.le hε1 h3) (pow_nonneg hε.le _) (by positivity)
    have hpow_card : (#((Finset.univ : Finset (Fin k)).powerset.filter (fun s => 3 ≤ #s)) : ℝ) ≤
        2 ^ k := by
      have hsub : #((Finset.univ : Finset (Fin k)).powerset.filter (fun s => 3 ≤ #s)) ≤
          #(Finset.univ : Finset (Fin k)).powerset := Finset.card_filter_le _ _
      rw [Finset.card_powerset, Finset.card_univ, Fintype.card_fin] at hsub
      exact_mod_cast hsub
    calc |rem c| ≤ ∑ a : Ω, |(bk.π (t : ℂ) a).re *
            ∑ s ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun s => 3 ≤ #s),
              ∏ j ∈ s, (ε * κr * sgn (c j) * w a)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Ω, (bk.π (t : ℂ) a).re * (B3 * ε ^ 3) := Finset.sum_le_sum fun a _ => by
          rw [abs_mul, abs_of_pos (hπpos a)]
          refine mul_le_mul_of_nonneg_left ?_ (hπpos a).le
          calc |∑ s ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun s => 3 ≤ #s),
                  ∏ j ∈ s, (ε * κr * sgn (c j) * w a)|
              ≤ ∑ s ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun s => 3 ≤ #s),
                  |∏ j ∈ s, (ε * κr * sgn (c j) * w a)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _s ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun s => 3 ≤ #s),
                  ((1 + M) ^ k * ε ^ 3) := Finset.sum_le_sum fun s hs => hterm a s hs
            _ = (#((Finset.univ : Finset (Fin k)).powerset.filter (fun s => 3 ≤ #s)) : ℝ) *
                  ((1 + M) ^ k * ε ^ 3) := by simp [nsmul_eq_mul]
            _ ≤ 2 ^ k * ((1 + M) ^ k * ε ^ 3) :=
                mul_le_mul_of_nonneg_right hpow_card (by positivity)
            _ = B3 * ε ^ 3 := by simp only [B3, M, mul_pow]; ring
      _ = B3 * ε ^ 3 := by rw [← Finset.sum_mul, hπsum, one_mul]
  have hVmean : ∑ c : Fin k → Bool, (1 / 2 : ℝ) ^ k *
      (cavityVertexFactor bk k t (fun j => pts (c j)) - 1) = 0 := by
    have hsum1 : ∑ c : Fin k → Bool, (1 / 2 : ℝ) ^ k *
        cavityVertexFactor bk k t (fun j => pts (c j)) = 1 := by
      simp only [cavityVertexFactor, hMpts, Finset.mul_sum]; rw [Finset.sum_comm]
      have hinner : ∀ a : Ω, ∑ c : Fin k → Bool, (1 / 2 : ℝ) ^ k *
          ((bk.π (t : ℂ) a).re * ∏ j : Fin k, (1 + ε * κr * sgn (c j) * w a)) =
          (bk.π (t : ℂ) a).re := fun a => by
        have hrew : ∀ c : Fin k → Bool, (1 / 2 : ℝ) ^ k *
            ((bk.π (t : ℂ) a).re * ∏ j : Fin k, (1 + ε * κr * sgn (c j) * w a)) =
            (bk.π (t : ℂ) a).re * ∏ j : Fin k, ((1 / 2 : ℝ) * (1 + ε * κr * sgn (c j) * w a)) :=
          fun c => by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin]; ring
        simp_rw [hrew]; rw [← Finset.mul_sum,
          ← Fintype.prod_sum (fun (_ : Fin k) (b : Bool) =>
            (1 / 2 : ℝ) * (1 + ε * κr * sgn b * w a))]
        have hpair : ∑ b : Bool, (1 / 2 : ℝ) * (1 + ε * κr * sgn b * w a) = 1 := by
          simp only [Fintype.sum_bool, sgn, ↓reduceIte, Bool.false_eq_true]; ring
        rw [hpair, Finset.prod_const_one, mul_one]
      rw [Finset.sum_congr rfl fun a _ => hinner a, hπsum]
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hsum1, half_pow_sum_one k, sub_self]
  have hVint : ((k : ℝ) * ((k : ℝ) - 1) / 4) * κr ^ 4 * ε ^ 4 -
      (B2 * B3 + (1 / 6) * (B2 + B3) ^ 3) * ε ^ 5 ≤
      ∫ μ : Fin k → Simplex Ω,
        cavityVertexFactor bk k t μ * Real.log (cavityVertexFactor bk k t μ)
        ∂Measure.pi (fun _ : Fin k => (ν : Measure (Simplex Ω))) := by
    rw [integral_pi_finProbMeasure]
    simp_rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hsub_eq : ∑ c : Fin k → Bool, (1 / 2 : ℝ) ^ k *
          (cavityVertexFactor bk k t (fun j => pts (c j)) *
            Real.log (cavityVertexFactor bk k t (fun j => pts (c j)))) =
        ∑ c : Fin k → Bool, (1 / 2 : ℝ) ^ k *
          ((1 + (cavityVertexFactor bk k t (fun j => pts (c j)) - 1)) *
            Real.log (1 + (cavityVertexFactor bk k t (fun j => pts (c j)) - 1)) -
            (cavityVertexFactor bk k t (fun j => pts (c j)) - 1)) := by
      rw [← sub_zero (∑ c : Fin k → Bool, (1 / 2 : ℝ) ^ k *
        (cavityVertexFactor bk k t (fun j => pts (c j)) *
          Real.log (cavityVertexFactor bk k t (fun j => pts (c j))))),
        ← hVmean, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [show (1 : ℝ) + (cavityVertexFactor bk k t (fun j => pts (c j)) - 1) =
        cavityVertexFactor bk k t (fun j => pts (c j)) by ring]; ring
    rw [hsub_eq]
    have hpt : ∀ c : Fin k → Bool,
        (1 / 2 : ℝ) * (ε ^ 4 * κr ^ 4 * S2 c ^ 2) -
          (B2 * B3 + (1 / 6) * (B2 + B3) ^ 3) * ε ^ 5 ≤
        (1 + (cavityVertexFactor bk k t (fun j => pts (c j)) - 1)) *
          Real.log (1 + (cavityVertexFactor bk k t (fun j => pts (c j)) - 1)) -
          (cavityVertexFactor bk k t (fun j => pts (c j)) - 1) := fun c => by
      set y := cavityVertexFactor bk k t (fun j => pts (c j)) - 1
      have hy_abs : |y| ≤ (B2 + B3) * ε ^ 2 := by
        rw [show y = ε ^ 2 * κr ^ 2 * S2 c + rem c from hVsplit c]
        calc |ε ^ 2 * κr ^ 2 * S2 c + rem c|
            ≤ |ε ^ 2 * κr ^ 2 * S2 c| + |rem c| := abs_add_le _ _
          _ ≤ B2 * ε ^ 2 + B3 * ε ^ 3 := add_le_add (hS2_le c) (hrem_le c)
          _ ≤ B2 * ε ^ 2 + B3 * ε ^ 2 := add_le_add le_rfl
              (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hε.le hε1 (by omega)) hB3)
          _ = (B2 + B3) * ε ^ 2 := by ring
      have hy_gt : -1 < y := by linarith [(abs_le.mp (hy_abs.trans hεV)).1]
      have hquad := xlogx_sub_ge_quad_sub_cube hy_gt
      have hsq_lb : ε ^ 4 * κr ^ 4 * S2 c ^ 2 - 2 * B2 * B3 * ε ^ 5 ≤ y ^ 2 := by
        have hy_eq : y = ε ^ 2 * κr ^ 2 * S2 c + rem c := hVsplit c
        have hcross : |2 * (ε ^ 2 * κr ^ 2 * S2 c) * rem c| ≤ 2 * B2 * B3 * ε ^ 5 := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          calc 2 * |ε ^ 2 * κr ^ 2 * S2 c| * |rem c|
              ≤ 2 * (B2 * ε ^ 2) * (B3 * ε ^ 3) := by gcongr <;> [exact hS2_le c; exact hrem_le c]
            _ = 2 * B2 * B3 * ε ^ 5 := by ring
        have hrem2 : 0 ≤ rem c ^ 2 := sq_nonneg _
        have hneg := (abs_le.mp hcross).1
        rw [hy_eq]; nlinarith
      have hcube_ub : y ^ 3 ≤ (B2 + B3) ^ 3 * ε ^ 5 := by
        have h1 : y ^ 3 ≤ |y| ^ 3 := (le_abs_self _).trans_eq (abs_pow y 3)
        have h2 : |y| ^ 3 ≤ ((B2 + B3) * ε ^ 2) ^ 3 := pow_le_pow_left₀ (abs_nonneg y) hy_abs 3
        have h3 : ε ^ 6 ≤ ε ^ 5 := pow_le_pow_of_le_one hε.le hε1 (by omega)
        calc y ^ 3 ≤ (B2 + B3) ^ 3 * ε ^ 6 := by
              calc y ^ 3 ≤ ((B2 + B3) * ε ^ 2) ^ 3 := h1.trans h2
                _ = (B2 + B3) ^ 3 * ε ^ 6 := by ring
          _ ≤ (B2 + B3) ^ 3 * ε ^ 5 :=
              mul_le_mul_of_nonneg_left h3 (pow_nonneg (add_nonneg hB2 hB3) 3)
      linarith
    have hA : ∑ c : Fin k → Bool, (1 / 2 : ℝ) ^ k * ((1 / 2 : ℝ) * (ε ^ 4 * κr ^ 4 * S2 c ^ 2)) =
        ((k : ℝ) * ((k : ℝ) - 1) / 4) * κr ^ 4 * ε ^ 4 := by
      have hrew : ∀ c : Fin k → Bool, (1 / 2 : ℝ) ^ k *
          ((1 / 2 : ℝ) * (ε ^ 4 * κr ^ 4 * S2 c ^ 2)) =
          ((1 / 2 : ℝ) * ε ^ 4 * κr ^ 4) * ((1 / 2 : ℝ) ^ k * S2 c ^ 2) := fun c => by ring
      simp_rw [hrew]; rw [← Finset.mul_sum, rademacher_pair_sum_sq k]; ring
    have hB : ∑ _c : Fin k → Bool, (1 / 2 : ℝ) ^ k *
        ((B2 * B3 + (1 / 6) * (B2 + B3) ^ 3) * ε ^ 5) =
        (B2 * B3 + (1 / 6) * (B2 + B3) ^ 3) * ε ^ 5 := by
      rw [← Finset.sum_mul, half_pow_sum_one k, one_mul]
    calc ((k : ℝ) * ((k : ℝ) - 1) / 4) * κr ^ 4 * ε ^ 4 -
          (B2 * B3 + (1 / 6) * (B2 + B3) ^ 3) * ε ^ 5
        = ∑ c : Fin k → Bool, (1 / 2 : ℝ) ^ k *
            ((1 / 2 : ℝ) * (ε ^ 4 * κr ^ 4 * S2 c ^ 2) -
              (B2 * B3 + (1 / 6) * (B2 + B3) ^ 3) * ε ^ 5) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]; rw [hA, hB]; ring
      _ ≤ _ := Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hpt c) (by positivity)
  have hε8 : ε ^ 8 ≤ ε ^ 5 := pow_le_pow_of_le_one hε.le hε1 (by omega)
  have hE2 : ((k : ℝ) / 2) * ∫ p : Simplex Ω × Simplex Ω,
        cavityEdgeFactor bk t p.1 p.2 * Real.log (cavityEdgeFactor bk t p.1 p.2)
        ∂((ν : Measure (Simplex Ω)).prod (ν : Measure (Simplex Ω))) ≤
      ((k : ℝ) / 4) * κr ^ 2 * ε ^ 4 + ((k : ℝ) / 2) * κr ^ 4 * ε ^ 5 := by
    calc ((k : ℝ) / 2) * _
        ≤ ((k : ℝ) / 2) * ((1 / 2 : ℝ) * κr ^ 2 * ε ^ 4 + κr ^ 4 * ε ^ 8) :=
          mul_le_mul_of_nonneg_left hEint (by positivity)
      _ ≤ ((k : ℝ) / 2) * ((1 / 2 : ℝ) * κr ^ 2 * ε ^ 4 + κr ^ 4 * ε ^ 5) := by gcongr
      _ = ((k : ℝ) / 4) * κr ^ 2 * ε ^ 4 + ((k : ℝ) / 2) * κr ^ 4 * ε ^ 5 := by ring
  unfold betheFunctionalInt; simp only [C]; linarith

/-- **Unified Kesten–Stigum stability from variational RS (Eq. `eq:unified-fourth-order`)**:
if `P(t)` is real with `π(t) > 0`, `∑ π(t) = 1`, `r > 0`, and `IsVariationalRS bk r t`, then
every nonconstant eigenvalue `κ` of `K_t` satisfies `(r - 1) ‖κ‖^2 ≤ 1`. -/
theorem ks_le_one_of_isVariationalRS {Ω : Type*} [Fintype Ω] (bk : BetheKernel Ω) {r t : ℝ}
    (hr : 0 < r) (hPreal : ∀ a b : Ω, (bk.P (t : ℂ) a b).im = 0)
    (hπpos : ∀ a : Ω, 0 < (bk.π (t : ℂ) a).re)
    (hπsum : ∑ a : Ω, (bk.π (t : ℂ) a).re = 1)
    (hRS : IsVariationalRS bk r t) {κ : ℂ} (hκ : IsNonconstantEigenvalue bk (t : ℂ) κ) :
    (r - 1) * ‖κ‖ ^ 2 ≤ 1 := by
  classical
  obtain ⟨hκim, w, hworth, hwnorm, hweig⟩ := real_eigenpair_of_nonconstant bk hPreal hπpos hκ
  have hnorm_eq : ‖κ‖ ^ 2 = κ.re ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply, hκim]; ring
  rw [hnorm_eq]
  by_cases hκ0 : κ.re = 0
  · rw [hκ0]; norm_num
  have hκsq_pos : 0 < κ.re ^ 2 := sq_pos_of_ne_zero hκ0
  have hR : ∀ z : ℂ, z.im = 0 → z = (z.re : ℂ) := fun z hz => Complex.ext rfl hz
  have hπim : ∀ a : Ω, (bk.π (t : ℂ) a).im = 0 := fun a => by simp [BetheKernel.π, hPreal]
  have hπne : ∀ a : Ω, bk.π (t : ℂ) a ≠ 0 := fun a h => (hπpos a).ne' (by simp [h])
  have hMreal : ∀ a b : Ω, (bk.M (t : ℂ) a b).im = 0 := fun a b => by
    rw [BetheKernel.M, hR _ (hPreal a b), hR _ (hπim a), hR _ (hπim b),
      ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_im]
  have hMπ : ∀ a : Ω, ∑ b : Ω, (bk.M (t : ℂ) a b).re * (bk.π (t : ℂ) b).re = 1 := fun a => by
    have hC := congrArg Complex.re (bk.sum_M_mul_π (z := (t : ℂ)) (a := a) hπne)
    rw [Complex.re_sum, Complex.one_re] at hC
    exact (Finset.sum_congr rfl fun b _ => by simp [Complex.mul_re, hMreal, hπim]).trans hC
  let W : ℝ := 1 + ∑ a : Ω, |w a|
  have hWge1 : 1 ≤ W := le_add_of_nonneg_right (Finset.sum_nonneg fun a _ => abs_nonneg (w a))
  have hW0 : 0 ≤ W := by linarith
  have hw_le : ∀ a : Ω, |w a| ≤ W := fun a =>
    (Finset.single_le_sum (fun b _ => abs_nonneg (w b)) (Finset.mem_univ a)).trans (by linarith)
  suffices hgoal : (r / 4) * κ.re ^ 2 * ((r - 1) * κ.re ^ 2 - 1) ≤ 0 by
    have hpos : 0 < (r / 4) * κ.re ^ 2 := mul_pos (by linarith) hκsq_pos
    nlinarith
  by_contra hpos_lead
  push Not at hpos_lead
  let k0 : ℕ := Nat.floor r
  let B20 : ℝ := ((k0 : ℝ) * ((k0 : ℝ) - 1) / 2) * κ.re ^ 2
  let B30 : ℝ := (2 * (1 + |κ.re| * W)) ^ k0
  let B21 : ℝ := (((k0 + 1 : ℕ) : ℝ) * (((k0 + 1 : ℕ) : ℝ) - 1) / 2) * κ.re ^ 2
  let B31 : ℝ := (2 * (1 + |κ.re| * W)) ^ (k0 + 1)
  let C0 : ℝ := B20 * B30 + (1 / 6) * (B20 + B30) ^ 3 + ((k0 : ℝ) / 2) * κ.re ^ 4
  let C1 : ℝ := B21 * B31 + (1 / 6) * (B21 + B31) ^ 3 + (((k0 + 1 : ℕ) : ℝ) / 2) * κ.re ^ 4
  have hB20 : 0 ≤ B20 := by
    have : (0 : ℝ) ≤ (k0 : ℝ) * ((k0 : ℝ) - 1) := by
      rcases k0 with _ | k0; · simp
      · exact mul_nonneg (Nat.cast_nonneg _) (by push_cast; linarith)
    positivity
  have hB21 : 0 ≤ B21 := by
    have : (0 : ℝ) ≤ ((k0 + 1 : ℕ) : ℝ) * (((k0 + 1 : ℕ) : ℝ) - 1) := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k0]
    positivity
  have hB30 : 0 ≤ B30 := by positivity
  have hB31 : 0 ≤ B31 := by positivity
  have hC0 : 0 ≤ C0 := by positivity
  have hC1 : 0 ≤ C1 := by positivity
  let D : ℝ := B20 + B30 + B21 + B31
  let Ctot : ℝ := C0 + C1
  let lead : ℝ := (r / 4) * κ.re ^ 2 * ((r - 1) * κ.re ^ 2 - 1)
  have hlead_pos : 0 < lead := hpos_lead
  have hD0 : 0 ≤ D := by positivity
  have hCtot0 : 0 ≤ Ctot := by positivity
  obtain ⟨δ, hδpos, hδW, hδ1, hδκ, hδ0, hδ1', hδC⟩ :
      ∃ δ : ℝ, 0 < δ ∧ δ * W ≤ 1 ∧ δ ≤ 1 ∧ δ ^ 2 * |κ.re| ≤ 1 / 2 ∧
        (B20 + B30) * δ ^ 2 ≤ 1 / 2 ∧ (B21 + B31) * δ ^ 2 ≤ 1 / 2 ∧ Ctot * δ ≤ lead / 2 := by
    let δ₀ : ℝ := min (min (1 / (2 * W)) (1 / (2 * (1 + |κ.re|))))
      (min (1 / (2 * (1 + D))) (lead / (2 * (1 + Ctot))))
    have hpos : 0 < δ₀ := lt_min (lt_min (div_pos one_pos (by linarith))
      (div_pos one_pos (by linarith [abs_nonneg κ.re])))
      (lt_min (div_pos one_pos (by linarith)) (div_pos hpos_lead (by linarith)))
    have hW' : δ₀ * W ≤ 1 := by
      have h1 : δ₀ ≤ 1 / (2 * W) := (min_le_left _ _).trans (min_le_left _ _)
      have h2 : (1 / (2 * W)) * W = 1 / 2 := by field_simp [show W ≠ 0 by linarith]
      have h3 := mul_le_mul_of_nonneg_right h1 hW0
      linarith
    have h1' : δ₀ ≤ 1 := by nlinarith [hW', hWge1]
    have hsq : δ₀ ^ 2 ≤ δ₀ := by nlinarith
    have hκ' : δ₀ ^ 2 * |κ.re| ≤ 1 / 2 := by
      have h1 : δ₀ ≤ 1 / (2 * (1 + |κ.re|)) := (min_le_left _ _).trans (min_le_right _ _)
      have h2 : (1 / (2 * (1 + |κ.re|))) * |κ.re| ≤ 1 / 2 := by
        rw [one_div_mul_eq_div, div_le_div_iff₀ (by linarith [abs_nonneg κ.re]) two_pos]; linarith
      exact (mul_le_mul_of_nonneg_right hsq (abs_nonneg κ.re)).trans
        ((mul_le_mul_of_nonneg_right h1 (abs_nonneg κ.re)).trans h2)
    have hD' : D * δ₀ ^ 2 ≤ 1 / 2 := by
      have h1 : δ₀ ≤ 1 / (2 * (1 + D)) := (min_le_right _ _).trans (min_le_left _ _)
      have h2 : D * (1 / (2 * (1 + D))) ≤ 1 / 2 := by
        rw [mul_one_div, div_le_div_iff₀ (by linarith) two_pos]; linarith
      exact (mul_le_mul_of_nonneg_left hsq hD0).trans ((mul_le_mul_of_nonneg_left h1 hD0).trans h2)
    have hC' : Ctot * δ₀ ≤ lead / 2 := by
      have h1 : δ₀ ≤ lead / (2 * (1 + Ctot)) := (min_le_right _ _).trans (min_le_right _ _)
      calc Ctot * δ₀ ≤ Ctot * (lead / (2 * (1 + Ctot))) := mul_le_mul_of_nonneg_left h1 hCtot0
        _ ≤ lead / 2 := by rw [mul_div_assoc', div_le_div_iff₀ (by linarith) two_pos]; nlinarith
    refine ⟨δ₀, hpos, hW', h1', hκ', ?_, ?_, hC'⟩
    · exact (mul_le_mul_of_nonneg_right (show B20 + B30 ≤ D by dsimp [D]; linarith)
        (sq_nonneg δ₀)).trans hD'
    · exact (mul_le_mul_of_nonneg_right (show B21 + B31 ≤ D by dsimp [D]; linarith)
        (sq_nonneg δ₀)).trans hD'
  have hμ : ∀ b : Bool, ∀ a : Ω,
      0 ≤ (bk.π (t : ℂ) a).re * (1 + δ * (if b then (1 : ℝ) else -1) * w a) := fun b a => by
    refine mul_nonneg (hπpos a).le ?_
    have habs : |δ * (if b then (1 : ℝ) else -1) * w a| ≤ 1 := by
      have hs : |(if b then (1 : ℝ) else -1)| = 1 := by cases b <;> norm_num
      rw [abs_mul, abs_mul, hs, mul_one, abs_of_pos hδpos]
      exact (mul_le_mul_of_nonneg_left (hw_le a) hδpos.le).trans hδW
    linarith [(abs_le.mp habs).1]
  let pts : Bool → Simplex Ω := fun b =>
    ⟨fun a => (bk.π (t : ℂ) a).re * (1 + δ * (if b then (1 : ℝ) else -1) * w a), hμ b, by
      simp_rw [mul_add, mul_one, Finset.sum_add_distrib, hπsum,
        show ∀ a, (bk.π (t : ℂ) a).re * (δ * (if b then (1 : ℝ) else -1) * w a) =
          (δ * (if b then (1 : ℝ) else -1)) * ((bk.π (t : ℂ) a).re * w a) by intro a; ring,
        ← Finset.mul_sum, hworth, mul_zero, add_zero]⟩
  let ν := finProbMeasure (fun _ : Bool => (1 / 2 : ℝ)) (fun _ => by norm_num)
    (by norm_num [Fintype.sum_bool]) pts
  have hν_mem : ν ∈ CavityMessageDist (fun a => (bk.π (t : ℂ) a).re) := fun a => by
    rw [integral_finProbMeasure]; simp only [Fintype.sum_bool, pts, ↓reduceIte, Bool.false_eq_true]
    ring
  have hb0 := ks_perturb_int_bound bk hπpos hπsum hMπ hworth hwnorm hweig hW0 hw_le k0
    hδpos hδ1 hδκ hδ0 hμ
  have hb1 := ks_perturb_int_bound bk hπpos hπsum hMπ hworth hwnorm hweig hW0 hw_le (k0 + 1)
    hδpos hδ1 hδκ hδ1' hμ
  have hfr0 : 0 ≤ r - (k0 : ℝ) := sub_nonneg.mpr (Nat.floor_le hr.le)
  have hfr1 : 0 ≤ 1 - r + (k0 : ℝ) := by linarith [Nat.lt_floor_add_one r]
  have hcomb : (1 - r + (k0 : ℝ)) * (((k0 : ℝ) / 4) * κ.re ^ 2 *
        (((k0 : ℝ) - 1) * κ.re ^ 2 - 1) * δ ^ 4 - C0 * δ ^ 5) +
      (r - (k0 : ℝ)) * ((((k0 + 1 : ℕ) : ℝ) / 4) * κ.re ^ 2 *
        ((((k0 + 1 : ℕ) : ℝ) - 1) * κ.re ^ 2 - 1) * δ ^ 4 - C1 * δ ^ 5) ≤ 0 :=
    (add_le_add (mul_le_mul_of_nonneg_left hb0 hfr1) (mul_le_mul_of_nonneg_left hb1 hfr0)).trans
      (by simpa only [betheFunctional, k0] using hRS ν hν_mem)
  have hquad_conv : r * (r - 1) ≤ (1 - r + (k0 : ℝ)) * ((k0 : ℝ) * ((k0 : ℝ) - 1)) +
      (r - (k0 : ℝ)) * (((k0 + 1 : ℕ) : ℝ) * (((k0 + 1 : ℕ) : ℝ) - 1)) := by
    have hdiff : (1 - r + (k0 : ℝ)) * ((k0 : ℝ) * ((k0 : ℝ) - 1)) +
        (r - (k0 : ℝ)) * (((k0 + 1 : ℕ) : ℝ) * (((k0 + 1 : ℕ) : ℝ) - 1)) - r * (r - 1) =
        (r - (k0 : ℝ)) * (1 - r + (k0 : ℝ)) := by push_cast; ring
    have hmul : 0 ≤ (r - (k0 : ℝ)) * (1 - r + (k0 : ℝ)) := mul_nonneg hfr0 hfr1
    linarith
  have hlin_r : (1 - r + (k0 : ℝ)) * (k0 : ℝ) + (r - (k0 : ℝ)) * ((k0 + 1 : ℕ) : ℝ) = r := by
    push_cast; ring
  have hC_le : (1 - r + (k0 : ℝ)) * C0 + (r - (k0 : ℝ)) * C1 ≤ Ctot := by
    have h1 : (1 - r + (k0 : ℝ)) * C0 ≤ C0 := mul_le_of_le_one_left hC0 (by linarith)
    have h2 : (r - (k0 : ℝ)) * C1 ≤ C1 := mul_le_of_le_one_left hC1 (by linarith)
    change _ ≤ C0 + C1; linarith
  have h1 : lead * δ ^ 4 ≤
      (1 - r + (k0 : ℝ)) * (((k0 : ℝ) / 4) * κ.re ^ 2 * (((k0 : ℝ) - 1) * κ.re ^ 2 - 1) * δ ^ 4) +
      (r - (k0 : ℝ)) * ((((k0 + 1 : ℕ) : ℝ) / 4) * κ.re ^ 2 *
        ((((k0 + 1 : ℕ) : ℝ) - 1) * κ.re ^ 2 - 1) * δ ^ 4) := by
    have hlhs : lead * δ ^ 4 = ((1 / 4) * κ.re ^ 4 * δ ^ 4) * (r * (r - 1)) -
        ((1 / 4) * κ.re ^ 2 * δ ^ 4) * r := by dsimp [lead]; ring
    have hrhs : (1 - r + (k0 : ℝ)) * (((k0 : ℝ) / 4) * κ.re ^ 2 *
          (((k0 : ℝ) - 1) * κ.re ^ 2 - 1) * δ ^ 4) +
        (r - (k0 : ℝ)) * ((((k0 + 1 : ℕ) : ℝ) / 4) * κ.re ^ 2 *
          ((((k0 + 1 : ℕ) : ℝ) - 1) * κ.re ^ 2 - 1) * δ ^ 4) =
        ((1 / 4) * κ.re ^ 4 * δ ^ 4) *
          ((1 - r + (k0 : ℝ)) * ((k0 : ℝ) * ((k0 : ℝ) - 1)) +
            (r - (k0 : ℝ)) * (((k0 + 1 : ℕ) : ℝ) * (((k0 + 1 : ℕ) : ℝ) - 1))) -
        ((1 / 4) * κ.re ^ 2 * δ ^ 4) *
          ((1 - r + (k0 : ℝ)) * (k0 : ℝ) + (r - (k0 : ℝ)) * ((k0 + 1 : ℕ) : ℝ)) := by ring
    rw [hlhs, hrhs, hlin_r]
    have hmul := mul_le_mul_of_nonneg_left hquad_conv
      (by positivity : 0 ≤ (1 / 4) * κ.re ^ 4 * δ ^ 4)
    linarith
  have h2 : ((1 - r + (k0 : ℝ)) * C0 + (r - (k0 : ℝ)) * C1) * δ ^ 5 ≤ Ctot * δ ^ 5 :=
    mul_le_mul_of_nonneg_right hC_le (pow_nonneg hδpos.le 5)
  have hlead_le : lead * δ ^ 4 - Ctot * δ ^ 5 ≤ 0 := by linarith
  have hpos_final : 0 < lead * δ ^ 4 - Ctot * δ ^ 5 := by
    have h4 : 0 < δ ^ 4 := pow_pos hδpos 4
    have hhalf : 0 < lead - Ctot * δ := by linarith
    have hrew : lead * δ ^ 4 - Ctot * δ ^ 5 = (lead - Ctot * δ) * δ ^ 4 := by ring
    rw [hrew]; exact mul_pos hhalf h4
  linarith

/-- Integer-degree specialization of `ks_le_one_of_isVariationalRS`. -/
theorem ks_le_one_of_isVariationalRS_nat {Ω : Type*} [Fintype Ω] (bk : BetheKernel Ω) {d : ℕ}
    (hd : 1 ≤ d) {t : ℝ} (hPreal : ∀ a b : Ω, (bk.P (t : ℂ) a b).im = 0)
    (hπpos : ∀ a : Ω, 0 < (bk.π (t : ℂ) a).re)
    (hπsum : ∑ a : Ω, (bk.π (t : ℂ) a).re = 1)
    (hRS : IsVariationalRS bk (d : ℝ) t) {κ : ℂ} (hκ : IsNonconstantEigenvalue bk (t : ℂ) κ) :
    ((d : ℝ) - 1) * ‖κ‖ ^ 2 ≤ 1 :=
  ks_le_one_of_isVariationalRS bk (Nat.cast_pos.mpr (by omega)) hPreal hπpos hπsum hRS hκ

end UnifiedKS

end Papers.arxiv_2610_40510
