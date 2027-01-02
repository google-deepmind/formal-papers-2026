/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.StieltjesLimitTransfer
public import Papers.arxiv_2612_50207.ExteriorTraceAnalytic
import Mathlib.Tactic

/-! # Continuation of the effective-block traces below one -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Set Filter Metric Matrix Topology
open scoped ContDiff

/-- At every exterior level the two branch traces solve the Dyson equations. Their scalar
parameter is the exterior inverse, so the trace formula has a nonzero denominator. -/
theorem exteriorTracePair_dyson_spec {g k x y t : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (ht : (candidateEdgeValues g k (x, y)).1 < t) :
    let z := exteriorTracePair g k x y t
    0 < z.1 ∧ 0 < z.2 ∧ BulkDysonEquations g k x y t z.1 z.2 ∧
      dysonParameter t z.1 z.2 = exteriorScalarInverse g k (x,y) t ∧
      dysonDenom t z.1 z.2 ≠ 0 := by
  intro z
  let w := exteriorScalarInverse g k (x,y) t
  obtain ⟨hw, htw⟩ := exteriorScalarInverse_spec hg hk hx hy ht
  have h := (scalar_dyson_solution hg hk hx hy hw.1).2
  let T := scalarSpectral g k x y w
  change 0 < scalarXi g x w / T ∧ 0 < scalarXi k y w / T ∧
    BulkDysonEquations g k x y T (scalarXi g x w / T) (scalarXi k y w / T) ∧
    dysonParameter T (scalarXi g x w / T) (scalarXi k y w / T) = w at h
  rw [show T = t from htw] at h
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,?_⟩
  intro hzero
  have hp := h.2.2.2
  change z.1 * z.2 / dysonDenom t z.1 z.2 = w at hp
  rw [hzero, div_zero] at hp
  exact hw.1.ne hp

/-- Each entry of the trace matrix is real analytic on the exterior branch. The denominator
cannot vanish there because the scalar Dyson parameter is strictly positive. -/
theorem exteriorDysonTrace_entry_analyticAt {g k x y t : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (ht : (candidateEdgeValues g k (x, y)).1 < t) (i j : Fin 2) :
    AnalyticAt ℝ (fun s ↦ dysonTraceMatrix s (exteriorTracePair g k x y s).1
      (exteriorTracePair g k x y s).2 i j) t := by
  let z := exteriorTracePair g k x y
  let D (s : ℝ) := dysonDenom s (z s).1 (z s).2
  have hn : D t ≠ 0 := (exteriorTracePair_dyson_spec hg hk hx hy ht).2.2.2.2
  have hz : ContDiffAt ℝ ω z t := (exteriorTracePair_analyticAt hg hk hx hy ht).contDiffAt
  have hu : ContDiffAt ℝ ω (fun s ↦ (z s).1) t := hz.fst
  have hv : ContDiffAt ℝ ω (fun s ↦ (z s).2) t := hz.snd
  have hd : ContDiffAt ℝ ω D t := by unfold D dysonDenom; fun_prop
  let F (s : ℝ) := !![(s+(s^2-1)*(z s).2)/D s, -1/D s;
                       -1/D s, (s+(s^2-1)*(z s).1)/D s]
  have hF : ContDiffAt ℝ ω (fun s ↦ F s i j) t := by
    fin_cases i <;> fin_cases j
    · change ContDiffAt ℝ ω (fun s ↦ (s+(s^2-1)*(z s).2)/D s) t
      fun_prop (disch := exact hn)
    · exact contDiffAt_const.div hd hn
    · exact contDiffAt_const.div hd hn
    · change ContDiffAt ℝ ω (fun s ↦ (s+(s^2-1)*(z s).1)/D s) t
      fun_prop (disch := exact hn)
  apply hF.analyticAt.congr
  filter_upwards [hd.continuousAt.eventually_ne hn] with s hs
  exact congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A i j) (dysonTraceMatrix_entries hs).symm

private theorem dysonCoefficient_entry_analytic (i j : Fin 2) (s : ℝ) :
    AnalyticAt ℝ (fun t ↦ dysonCoefficient t i j) s := by
  fin_cases i <;> fin_cases j <;> first | exact analyticAt_id | exact analyticAt_const

/-- The effective trace is an affine term minus four signed spectral sums with polynomial
coefficients. Uniform bounds on the four total variations make finitely many tests above
one sufficient to control the trace at any fixed exterior level above the confined roots. -/
theorem finite_effective_trace_tests {b e t M ε : ℝ} {f : ℝ → ℝ} (i j : Fin 2)
    (hb : b < 1) (htb : b < t) (hte : e < t) (hf : AnalyticOnNhd ℝ f (Ioi e))
    (hε : 0 < ε) :
    ∃ U : Finset ({s : ℝ // 1 < s} × {η : ℝ // 0 < η}),
      ∀ {J : Type} [Fintype J] (d : J → ℝ) (w : Fin 2 → Fin 2 → J → ℝ) (c : ℝ),
        (∀ l, d l ∈ Icc (-1) b) → |c| ≤ 1 → (∀ a b, (∑ l, |w a b l|) ≤ M) →
        (∀ z ∈ U, dist (c * dysonCoefficient z.1.val i j -
          ∑ a, ∑ b, dysonCoefficient z.1.val i a * dysonCoefficient z.1.val j b *
            (∑ l, w a b l / (z.1.val - d l))) (f z.1.val) < z.2.val) →
        dist (c * dysonCoefficient t i j -
          ∑ a, ∑ b, dysonCoefficient t i a * dysonCoefficient t j b *
            (∑ l, w a b l / (t - d l))) (f t) < ε := by
  classical
  let P := Fin 2 → Fin 2 → C(Icc (-1 : ℝ) b, ℝ)
  let E := ℝ × P
  let K (s : ℝ) : E := (dysonCoefficient s i j, fun a b' ↦
    (dysonCoefficient s i a * dysonCoefficient s j b') • stieltjesKernel b s)
  have hK : AnalyticOnNhd ℝ K (Ioi b) := by
    intro s hs
    apply ContDiffAt.analyticAt
    apply (dysonCoefficient_entry_analytic i j s).contDiffAt.prodMk
    apply contDiffAt_pi'
    intro a
    apply contDiffAt_pi'
    intro b'
    exact ((dysonCoefficient_entry_analytic i a s).contDiffAt.mul
      (dysonCoefficient_entry_analytic j b' s).contDiffAt).smul
      (analyticAt_stieltjesKernel hs).contDiffAt
  obtain ⟨U,hU⟩ := finite_tests_of_analytic_kernel (M := 1 + 4*M) hK hf htb hte hε
  refine ⟨U, ?_⟩
  intro J _ d w c hd hc hw htests
  let r (l : J) : Icc (-1 : ℝ) b := ⟨d l, hd l⟩
  let eval (a b' : Fin 2) (l : J) : StrongDual ℝ E :=
    (ContinuousMap.evalCLM ℝ (r l)).comp ((ContinuousLinearMap.proj b').comp
      ((ContinuousLinearMap.proj a).comp (ContinuousLinearMap.snd ℝ ℝ P)))
  let L : StrongDual ℝ E := c • ContinuousLinearMap.fst ℝ ℝ P -
    ∑ a, ∑ b', ∑ l, w a b' l • eval a b' l
  have hLg (v : E) : L v = c * v.1 - ∑ a, ∑ b', ∑ l, w a b' l * v.2 a b' (r l) := by
    simp [L, eval]
    rfl
  have hM : ‖L‖ ≤ 1 + 4*M := by
    have hmass := (Finset.sum_nonneg (fun l _ ↦ abs_nonneg (w 0 0 l))).trans (hw 0 0)
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    rw [hLg]
    apply (norm_sub_le ..).trans
    have hterm (a b' : Fin 2) :
        ‖∑ l, w a b' l * v.2 a b' (r l)‖ ≤ M * ‖v‖ := by
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ l, |w a b' l| * ‖v‖ := Finset.sum_le_sum fun l _ ↦ by
          rw [norm_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (((v.2 a b').norm_coe_le_norm _).trans
            ((norm_le_pi_norm (v.2 a) b').trans ((norm_le_pi_norm v.2 a).trans (norm_snd_le v))))
            (abs_nonneg _)
        _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hw a b') (norm_nonneg _)
    have hsum :
        ‖∑ a, ∑ b', ∑ l, w a b' l * v.2 a b' (r l)‖ ≤ ∑ _a : Fin 2, ∑ _b : Fin 2, M * ‖v‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun b' _ ↦ hterm a b'))
    have hfst : ‖c * v.1‖ ≤ 1 * ‖v‖ := by
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul hc (norm_fst_le v) (norm_nonneg _) zero_le_one
    apply (add_le_add hfst hsum).trans
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    linarith
  have hL (s : ℝ) (hs : b < s) : L (K s) = c * dysonCoefficient s i j -
      ∑ a, ∑ b', dysonCoefficient s i a * dysonCoefficient s j b' * (∑ l, w a b' l / (s-d l)) := by
    rw [hLg]
    simp only [K, _root_.smul_apply, smul_eq_mul, stieltjesKernel_apply hs, r,
      Finset.mul_sum, div_eq_mul_inv]
    congr 1
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b' _
    apply Finset.sum_congr rfl; intro l _
    ring
  rw [← hL t htb]
  apply hU L hM
  intro z hz
  rw [hL _ (hb.trans z.1.property)]
  exact htests z hz

end Papers.arxiv_2612_50207.SphericalDesign
