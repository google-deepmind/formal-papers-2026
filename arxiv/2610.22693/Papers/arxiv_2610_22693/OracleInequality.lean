/-
Copyright (c) 2026 Thomas Nagler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Nagler
-/
module

public import Papers.arxiv_2610_22693.Entropy
public import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# An oracle inequality for empirical risk minimization (arXiv:2610.22693v1, Section 3.2)

The regression model of Section 3.2 has observations `Y_i = f₀(X_i) + ξ_i`, `i = 1, …, n`,
with i.i.d. design points `X_i ∼ P` on `[0,1]^D`, independent of i.i.d. noise variables
`ξ_i ∼ ν`. The sample `ω = ((X_i)_i, (ξ_i)_i)` lives on `Sample D n` with law
`sampleLaw P ν n = Pⁿ ⊗ νⁿ`.

The proof of Theorem 3.4 in the paper applies the oracle inequality of
Ou and Bölcskei [Theorem 4.1]. This file states and proves a self-contained oracle inequality
of the same kind (`oracleInequality`), for a uniformly bounded class with a finite sup-norm
cover and sub-Gaussian noise: an approximate empirical risk minimizer `f̂` over `𝓖` satisfies
`E ‖f̂ - f₀‖²_{L₂(P)} ≲ a² + (1 + σ²)(1 + log M)/n + (1 + σ) δ + Δ`, where `a` is the
uniform approximation error of `f₀` by `𝓖`, `M` bounds the `δ`-covering number of `𝓖`, `σ²`
is the variance proxy of the noise, and `Δ` is the optimization error.

The estimator `f̂` is any map from samples to `𝓖`; no measurability is assumed. The
expectation is therefore bounded through a measurable majorant `U` of the squared
`L₂(P)` error (an upper-integral bound), which gives the usual expectation bound whenever the
error is measurable.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2610_22693

/-- The sample space for `n` observations of the regression model: design points
`(X_i)_{i < n}` in `ℝ^D` and noise variables `(ξ_i)_{i < n}` in `ℝ`. -/
abbrev Sample (D n : ℕ) : Type :=
  (Fin n → Fin D → ℝ) × (Fin n → ℝ)

/-- The law `Pⁿ ⊗ νⁿ` of the sample: i.i.d. design points `X_i ∼ P`, independent of i.i.d.
noise variables `ξ_i ∼ ν`. -/
@[expose] def sampleLaw {D : ℕ} (P : Measure (Fin D → ℝ)) (ν : Measure ℝ) (n : ℕ) :
    Measure (Sample D n) :=
  (Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ ν)

/-- The empirical squared risk `(1/n) ∑_i (Y_i - g(X_i))²` of `g` on the sample `ω`, with
responses `Y_i = f₀(X_i) + ξ_i`. -/
@[expose] def empRisk {D n : ℕ} (f₀ g : (Fin D → ℝ) → ℝ) (ω : Sample D n) : ℝ :=
  (∑ i, (f₀ (ω.1 i) + ω.2 i - g (ω.1 i)) ^ 2) / n

/-- The squared `L₂(P)` distance `‖f - g‖²_{L₂(P)} = ∫ (f - g)² dP`, in `ℝ≥0∞`. -/
@[expose] def l2DistSq {D : ℕ} (P : Measure (Fin D → ℝ)) (f g : (Fin D → ℝ) → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal ((f x - g x) ^ 2) ∂P

/-! ### Auxiliary lemmas -/

private lemma lintegral_pi_prod {α : Type*} [MeasurableSpace α] {m : Measure α}
    [IsProbabilityMeasure m] {n : ℕ} (F : Fin n → α → ℝ≥0∞) (hF : ∀ i, Measurable (F i)) :
    ∫⁻ x, ∏ i, F i (x i) ∂(Measure.pi fun _ : Fin n ↦ m) = ∏ i, ∫⁻ y, F i y ∂m := by
  refine (lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
    (fun i (x : Fin n → α) ↦ F i (x i))
    (iIndepFun_pi (μ := fun _ ↦ m) (X := F) (fun i ↦ (hF i).aemeasurable))
    (fun i ↦ (hF i).comp (measurable_pi_apply i))).trans ?_
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact (measurePreserving_eval (fun _ ↦ m) i).lintegral_comp (hF i)

private lemma lintegral_exp_mul_le {ν : Measure ℝ} {s : ℝ≥0} (h : HasSubgaussianMGF id s ν)
    (t : ℝ) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (t * y)) ∂ν ≤ ENNReal.ofReal (Real.exp (s * t ^ 2 / 2)) := by
  refine (ofReal_integral_eq_lintegral_ofReal (h.integrable_exp_mul t)
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).symm.trans_le ?_
  exact ENNReal.ofReal_le_ofReal (h.mgf_le t)

private lemma lintegral_pi_noise_le {ν : Measure ℝ} [IsProbabilityMeasure ν] {s : ℝ≥0}
    (h : HasSubgaussianMGF id s ν) {n : ℕ} (c : Fin n → ℝ) :
    ∫⁻ e, ENNReal.ofReal (Real.exp (∑ i, (e i * c i - s * c i ^ 2 / 2)))
      ∂(Measure.pi fun _ : Fin n ↦ ν) ≤ 1 := by
  have key : ∀ e : Fin n → ℝ, ENNReal.ofReal (Real.exp (∑ i, (e i * c i - s * c i ^ 2 / 2))) =
      ∏ i, ENNReal.ofReal (Real.exp (e i * c i - s * c i ^ 2 / 2)) := by
    intro e
    rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ (Real.exp_pos _).le)]
  simp_rw [key]
  rw [lintegral_pi_prod (fun i y ↦ ENNReal.ofReal (Real.exp (y * c i - s * c i ^ 2 / 2)))
    (fun i ↦ by fun_prop)]
  refine Finset.prod_le_one fun i _ ↦ ?_
  calc ∫⁻ y, ENNReal.ofReal (Real.exp (y * c i - s * c i ^ 2 / 2)) ∂ν
      = ∫⁻ y, ENNReal.ofReal (Real.exp (-(s * c i ^ 2 / 2))) *
          ENNReal.ofReal (Real.exp (c i * y)) ∂ν := by
        congr with y
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        ring_nf
    _ = ENNReal.ofReal (Real.exp (-(s * c i ^ 2 / 2))) *
          ∫⁻ y, ENNReal.ofReal (Real.exp (c i * y)) ∂ν :=
        lintegral_const_mul _ (by fun_prop)
    _ ≤ ENNReal.ofReal (Real.exp (-(s * c i ^ 2 / 2))) *
          ENNReal.ofReal (Real.exp (s * c i ^ 2 / 2)) := by
        gcongr
        exact lintegral_exp_mul_le h _
    _ = 1 := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        simp

private lemma lintegral_noise_le {D n : ℕ} (P : Measure (Fin D → ℝ)) [IsProbabilityMeasure P]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {s : ℝ≥0} (h : HasSubgaussianMGF id s ν)
    (c : (Fin n → Fin D → ℝ) → Fin n → ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ i, (ω.2 i * c ω.1 i - s * c ω.1 i ^ 2 / 2)))
      ∂sampleLaw P ν n ≤ 1 := by
  refine (lintegral_prod_le _).trans ?_
  calc _ ≤ ∫⁻ _X, (1 : ℝ≥0∞) ∂(Measure.pi fun _ : Fin n ↦ P) :=
        lintegral_mono fun X ↦ lintegral_pi_noise_le h (c X)
    _ = 1 := by simp

private lemma exp_neg_le_one_sub {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    Real.exp (-t) ≤ 1 - t / 2 := by
  have h := Real.abs_exp_sub_one_sub_id_le (x := -t) (by rw [abs_le]; constructor <;> linarith)
  have := (abs_le.1 h).2
  nlinarith

private lemma lintegral_chernoff_le {D : ℕ} (P : Measure (Fin D → ℝ)) [IsProbabilityMeasure P]
    {g : (Fin D → ℝ) → ℝ} (hg : Measurable g) (hb : ∀ᵐ x ∂P, 0 ≤ g x ∧ g x ≤ 4) :
    ∫⁻ x, ENNReal.ofReal (Real.exp ((∫ y, g y ∂P) / 16 - g x / 8)) ∂P ≤ 1 := by
  have hint : Integrable g P := Integrable.mono' (integrable_const 4) hg.aestronglyMeasurable
    (hb.mono fun x hx ↦ by rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hx.1, hx.2])
  set Q := ∫ y, g y ∂P
  have hint2 : Integrable (fun x ↦ Real.exp (Q / 16) * (1 - g x / 16)) P :=
    ((integrable_const 1).sub (hint.div_const 16)).const_mul _
  calc _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (Q / 16) * (1 - g x / 16)) ∂P := by
        refine lintegral_mono_ae (hb.mono fun x hx ↦ ENNReal.ofReal_le_ofReal ?_)
        rw [sub_eq_add_neg, Real.exp_add]
        gcongr
        have := exp_neg_le_one_sub (t := g x / 8) (by linarith [hx.1]) (by linarith [hx.2])
        linarith
    _ = ENNReal.ofReal (∫ x, Real.exp (Q / 16) * (1 - g x / 16) ∂P) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint2]
        filter_upwards [hb] with x hx
        have := Real.exp_pos (Q / 16)
        have : 0 ≤ 1 - g x / 16 := by linarith [hx.2]
        positivity
    _ = ENNReal.ofReal (Real.exp (Q / 16) * (1 - Q / 16)) := by
        rw [integral_const_mul, integral_sub (integrable_const 1) (hint.div_const 16),
          integral_const, integral_div]
        simp [Q]
    _ ≤ 1 := by
        rw [ENNReal.ofReal_le_one]
        have h1 := Real.add_one_le_exp (-(Q / 16))
        calc Real.exp (Q / 16) * (1 - Q / 16) ≤ Real.exp (Q / 16) * Real.exp (-(Q / 16)) :=
              mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add]; simp

private lemma lintegral_sample_chernoff_le {D n : ℕ} (P : Measure (Fin D → ℝ))
    [IsProbabilityMeasure P] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {g : (Fin D → ℝ) → ℝ} (hg : Measurable g) (hb : ∀ᵐ x ∂P, 0 ≤ g x ∧ g x ≤ 4) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ i, ((∫ y, g y ∂P) / 16 - g (ω.1 i) / 8)))
      ∂sampleLaw P ν n ≤ 1 := by
  refine (lintegral_prod_le _).trans ?_
  simp only [lintegral_const, measure_univ, mul_one]
  have key : ∀ X : Fin n → Fin D → ℝ,
      ENNReal.ofReal (Real.exp (∑ i, ((∫ y, g y ∂P) / 16 - g (X i) / 8))) =
      ∏ i, ENNReal.ofReal (Real.exp ((∫ y, g y ∂P) / 16 - g (X i) / 8)) := by
    intro X
    rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ (Real.exp_pos _).le)]
  simp_rw [key]
  rw [lintegral_pi_prod (fun _ x ↦ ENNReal.ofReal (Real.exp ((∫ y, g y ∂P) / 16 - g x / 8)))
    (fun _ ↦ by fun_prop)]
  exact Finset.prod_le_one fun i _ ↦ lintegral_chernoff_le P hg hb

private lemma mul_abs_le_exp_add_exp (t y : ℝ) :
    t * |y| ≤ Real.exp (t * y) + Real.exp (-t * y) := by
  have h1 := Real.add_one_le_exp (t * y)
  have h2 := Real.add_one_le_exp (-t * y)
  have := Real.exp_pos (t * y)
  have := Real.exp_pos (-t * y)
  rcases abs_cases y with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith

private lemma lintegral_abs_le {ν : Measure ℝ} {s : ℝ≥0} (h : HasSubgaussianMGF id s ν) :
    ∫⁻ y, ENNReal.ofReal |y| ∂ν ≤ ENNReal.ofReal (6 * (1 + Real.sqrt s)) := by
  set r := 1 + Real.sqrt s with hr_def
  have hr : 0 < r := by positivity
  have hs : (s : ℝ) ≤ r ^ 2 := by
    have := Real.sq_sqrt (NNReal.coe_nonneg s)
    nlinarith [Real.sqrt_nonneg s]
  have hexp : ∀ t : ℝ, t ^ 2 = 1 / r ^ 2 →
      ENNReal.ofReal (Real.exp (s * t ^ 2 / 2)) ≤ ENNReal.ofReal 3 := by
    intro t ht
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : (s : ℝ) * (1 / r ^ 2) ≤ 1 := by
      rw [mul_one_div]
      exact (div_le_one (by positivity)).2 hs
    have : (s : ℝ) * t ^ 2 / 2 ≤ 1 := by
      rw [ht]
      linarith
    calc Real.exp (s * t ^ 2 / 2) ≤ Real.exp 1 := Real.exp_le_exp.2 this
      _ ≤ 3 := by linarith [Real.exp_one_lt_three]
  calc ∫⁻ y, ENNReal.ofReal |y| ∂ν
      ≤ ∫⁻ y, ENNReal.ofReal r * (ENNReal.ofReal (Real.exp (1 / r * y)) +
          ENNReal.ofReal (Real.exp (-(1 / r) * y))) ∂ν := by
        refine lintegral_mono fun y ↦ ?_
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hr.le]
        refine ENNReal.ofReal_le_ofReal ?_
        have := mul_abs_le_exp_add_exp (1 / r) y
        calc |y| = r * (1 / r * |y|) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left this hr.le
    _ = ENNReal.ofReal r * (∫⁻ y, ENNReal.ofReal (Real.exp (1 / r * y)) ∂ν +
          ∫⁻ y, ENNReal.ofReal (Real.exp (-(1 / r) * y)) ∂ν) := by
        rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop)]
    _ ≤ ENNReal.ofReal r * (ENNReal.ofReal 3 + ENNReal.ofReal 3) := by
        gcongr
        · exact (lintegral_exp_mul_le h _).trans (hexp (1 / r) (by rw [div_pow, one_pow]))
        · exact (lintegral_exp_mul_le h _).trans
            (hexp (-(1 / r)) (by rw [neg_sq, div_pow, one_pow]))
    _ = ENNReal.ofReal (6 * r) := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_mul hr.le]
        ring_nf

private lemma lintegral_sample_abs_le {D n : ℕ} (P : Measure (Fin D → ℝ))
    [IsProbabilityMeasure P] {ν : Measure ℝ} [IsProbabilityMeasure ν] {s : ℝ≥0}
    (h : HasSubgaussianMGF id s ν) :
    ∫⁻ ω, ENNReal.ofReal (∑ i, |ω.2 i|) ∂sampleLaw P ν n ≤
      n * ENNReal.ofReal (6 * (1 + Real.sqrt s)) := by
  refine (lintegral_prod_le _).trans ?_
  have key : ∫⁻ e, ENNReal.ofReal (∑ i, |e i|) ∂(Measure.pi fun _ : Fin n ↦ ν) ≤
      n * ENNReal.ofReal (6 * (1 + Real.sqrt s)) := by
    have : ∀ e : Fin n → ℝ, ENNReal.ofReal (∑ i, |e i|) = ∑ i, ENNReal.ofReal |e i| :=
      fun e ↦ ENNReal.ofReal_sum_of_nonneg fun i _ ↦ abs_nonneg _
    simp_rw [this]
    rw [lintegral_finsetSum _ (fun i _ ↦ by fun_prop)]
    calc ∑ i : Fin n, ∫⁻ e, ENNReal.ofReal |e i| ∂(Measure.pi fun _ : Fin n ↦ ν)
        ≤ ∑ _i : Fin n, ENNReal.ofReal (6 * (1 + Real.sqrt s)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [(measurePreserving_eval (fun _ : Fin n ↦ ν) i).lintegral_comp
            (f := fun y ↦ ENNReal.ofReal |y|) (by fun_prop)]
          exact lintegral_abs_le h
      _ = _ := by simp
  calc _ ≤ ∫⁻ _X, (n : ℝ≥0∞) * ENNReal.ofReal (6 * (1 + Real.sqrt s))
        ∂(Measure.pi fun _ : Fin n ↦ P) := lintegral_mono fun X ↦ key
    _ = _ := by simp

private lemma cubeDist_comm {D : ℕ} (f g : (Fin D → ℝ) → ℝ) : cubeDist f g = cubeDist g f := by
  unfold cubeDist
  exact iSup_congr fun x ↦ iSup_congr fun _ ↦ by rw [abs_sub_comm]

private lemma abs_le_of_cubeDist_le {D : ℕ} {f g : (Fin D → ℝ) → ℝ} {r : ℝ}
    (h : cubeDist f g ≤ ENNReal.ofReal r) {x : Fin D → ℝ} (hx : x ∈ unitCube D) :
    |f x - g x| ≤ max r 0 := by
  have h1 : ENNReal.ofReal |f x - g x| ≤ ENNReal.ofReal r :=
    (le_iSup₂ (f := fun x (_ : x ∈ unitCube D) ↦ ENNReal.ofReal |f x - g x|) x hx).trans h
  rcases ENNReal.ofReal_le_ofReal_iff'.1 h1 with h1 | h1
  · exact h1.trans (le_max_left _ _)
  · exact h1.trans (le_max_right _ _)

private lemma exists_internal_cover {D : ℕ} {G : Set ((Fin D → ℝ) → ℝ)} {δ : ℝ} (hδ : 0 ≤ δ)
    {M : ℕ} (hM : coveringNumber δ G ≤ M) {g₀ : (Fin D → ℝ) → ℝ} (hg₀ : g₀ ∈ G) :
    ∃ F : Finset ((Fin D → ℝ) → ℝ), (∀ f ∈ F, f ∈ G) ∧ F.card ≤ M ∧
      ∀ g ∈ G, ∃ f ∈ F, cubeDist g f ≤ ENNReal.ofReal (2 * δ) := by
  classical
  obtain ⟨C, hC, hCM⟩ : ∃ C : Finset ((Fin D → ℝ) → ℝ),
      (∀ f ∈ G, ∃ g ∈ C, cubeDist f g ≤ ENNReal.ofReal δ) ∧ C.card ≤ M := by
    by_contra hne
    simp only [not_exists, not_and, not_le] at hne
    have h1 : ((M + 1 : ℕ) : ℝ≥0∞) ≤ coveringNumber δ G :=
      le_iInf₂ fun C hC ↦ by exact_mod_cast hne C hC
    have h2 := h1.trans hM
    norm_cast at h2
    omega
  let pick : ((Fin D → ℝ) → ℝ) → ((Fin D → ℝ) → ℝ) := fun c ↦
    if h : ∃ g ∈ G, cubeDist g c ≤ ENNReal.ofReal δ then h.choose else g₀
  have hpickG : ∀ c, pick c ∈ G := fun c ↦ by
    simp only [pick]
    split_ifs with h
    · exact h.choose_spec.1
    · exact hg₀
  refine ⟨C.image pick, fun f hf ↦ ?_, Finset.card_image_le.trans hCM, fun g hg ↦ ?_⟩
  · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hf
    exact hpickG c
  · obtain ⟨c, hc, hgc⟩ := hC g hg
    have h : ∃ g ∈ G, cubeDist g c ≤ ENNReal.ofReal δ := ⟨g, hg, hgc⟩
    have hp : cubeDist (pick c) c ≤ ENNReal.ofReal δ := by
      simp only [pick, h, ↓reduceDIte]
      exact h.choose_spec.2
    refine ⟨pick c, Finset.mem_image_of_mem _ hc, ?_⟩
    calc cubeDist g (pick c) ≤ cubeDist g c + cubeDist c (pick c) := cubeDist_triangle _ _ _
      _ ≤ ENNReal.ofReal δ + ENNReal.ofReal δ :=
          add_le_add hgc (by rw [cubeDist_comm]; exact hp)
      _ = ENNReal.ofReal (2 * δ) := by rw [← ENNReal.ofReal_add hδ hδ]; ring_nf

/-- If `P` is concentrated on `[0,1]^D`, then almost surely all design points of a sample
drawn from `sampleLaw P ν n` lie in `[0,1]^D`. -/
theorem ae_sample_mem_cube {D n : ℕ} (P : Measure (Fin D → ℝ)) [IsProbabilityMeasure P]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hP : P (unitCube D)ᶜ = 0) :
    ∀ᵐ ω ∂sampleLaw P ν n, ∀ i, ω.1 i ∈ unitCube D := by
  have h1 : ∀ᵐ x ∂P, x ∈ unitCube D := mem_ae_iff.2 hP
  have h2 : ∀ᵐ X ∂(Measure.pi fun _ : Fin n ↦ P), ∀ i, X i ∈ unitCube D :=
    ae_all_iff.2 fun i ↦ (measurePreserving_eval (fun _ ↦ P) i).quasiMeasurePreserving.ae h1
  exact (measurePreserving_fst (μ := Measure.pi fun _ : Fin n ↦ P)
    (ν := Measure.pi fun _ : Fin n ↦ ν)).quasiMeasurePreserving.ae h2

private lemma le_log_add_div_of_exp_le {x E : ℝ} {m : ℕ} (hm : 1 ≤ m) (h : Real.exp x ≤ E) :
    x ≤ Real.log m + E / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 := Real.add_one_le_exp (x - Real.log m)
  rw [Real.exp_sub, Real.exp_log hm'] at h1
  have h2 : Real.exp x / m ≤ E / m := div_le_div_of_nonneg_right h hm'.le
  linarith

private lemma basic_ineq {n : ℕ} (e u v w : Fin n → ℝ) {δ a Δ l s : ℝ} (hl : 0 < l)
    (hls : l * s ≤ 1 / 12) (hv : ∀ i, |v i| ≤ 2 * δ) (hw : ∀ i, w i ^ 2 ≤ a ^ 2)
    (herm : ∑ i, (e i - u i) ^ 2 ≤ ∑ i, (e i + w i) ^ 2 + n * Δ) :
    3 / 4 * ∑ i, u i ^ 2 ≤ 5 / 4 * (n * a ^ 2) + n * Δ + 4 * δ * ∑ i, |e i| +
      2 / l * ∑ i, (e i * (l * (v i + u i + w i)) - s * (l * (v i + u i + w i)) ^ 2 / 2) +
      n * δ ^ 2 := by
  set z : Fin n → ℝ := fun i ↦
    e i * (l * (v i + u i + w i)) - s * (l * (v i + u i + w i)) ^ 2 / 2 with hz
  have key : ∀ i, 3 / 4 * u i ^ 2 ≤ (e i - u i) ^ 2 - (e i + w i) ^ 2 + 5 / 4 * a ^ 2 +
      4 * δ * |e i| + 2 / l * z i + δ ^ 2 := by
    intro i
    have h1 : 2 / l * (e i * (l * (v i + u i + w i)) - s * (l * (v i + u i + w i)) ^ 2 / 2) =
        2 * e i * (v i + u i + w i) - l * s * (v i + u i + w i) ^ 2 := by
      field_simp
    have h2 : l * s * (v i + u i + w i) ^ 2 ≤ 1 / 12 * (v i + u i + w i) ^ 2 :=
      mul_le_mul_of_nonneg_right hls (sq_nonneg _)
    have h3 : (v i + u i + w i) ^ 2 ≤ 3 * (v i ^ 2 + u i ^ 2 + w i ^ 2) := by
      nlinarith [sq_nonneg (v i - u i), sq_nonneg (u i - w i), sq_nonneg (v i - w i)]
    have h4 : -(e i * v i) ≤ |e i| * (2 * δ) := by
      calc -(e i * v i) ≤ |e i * v i| := neg_le_abs _
        _ = |e i| * |v i| := abs_mul _ _
        _ ≤ |e i| * (2 * δ) := mul_le_mul_of_nonneg_left (hv i) (abs_nonneg _)
    have h5 : v i ^ 2 ≤ 4 * δ ^ 2 := by
      have := hv i
      nlinarith [abs_nonneg (v i), sq_abs (v i)]
    have h6 := hw i
    simp only [hz]
    rw [h1]
    nlinarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ key i
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  linarith

private lemma combined_ineq {n : ℕ} (hn : 0 < n) (e u v w : Fin n → ℝ)
    {δ a Δ s Q LZ LT : ℝ} (hδ : 0 ≤ δ) (hΔ : 0 ≤ Δ) (hs : 0 ≤ s)
    (hv : ∀ i, |v i| ≤ 2 * δ) (hw : ∀ i, w i ^ 2 ≤ a ^ 2)
    (herm : ∑ i, (e i - u i) ^ 2 ≤ ∑ i, (e i + w i) ^ 2 + n * Δ)
    (hZ : ∑ i, (e i * (1 / (12 * (s + 1)) * (v i + u i + w i)) -
      s * (1 / (12 * (s + 1)) * (v i + u i + w i)) ^ 2 / 2) ≤ LZ)
    (hT : ∑ i, (Q / 16 - (v i + u i) ^ 2 / 8) ≤ LT) :
    n * (2 * Q + 8 * δ ^ 2) ≤ 32 * LT + 56 * n * δ ^ 2 + 16 * n * a ^ 2 + 16 * n * Δ +
      48 * δ * ∑ i, |e i| + 256 * (s + 1) * LZ := by
  have hl : 0 < 1 / (12 * (s + 1)) := by positivity
  have hls : 1 / (12 * (s + 1)) * s ≤ 1 / 12 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hb := basic_ineq e u v w hl hls hv hw herm
  have hinv : 2 / (1 / (12 * (s + 1))) = 24 * (s + 1) := by field_simp; ring
  rw [hinv] at hb
  have hZ' := mul_le_mul_of_nonneg_left hZ (by positivity : (0 : ℝ) ≤ 24 * (s + 1))
  have hg : ∀ i, (v i + u i) ^ 2 ≤ 8 * δ ^ 2 + 2 * u i ^ 2 := by
    intro i
    have := hv i
    nlinarith [abs_nonneg (v i), sq_abs (v i), sq_nonneg (v i - u i)]
  have hgs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hg i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hgs
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hT
  rw [← Finset.sum_div] at hT
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hS : 0 ≤ δ * ∑ i, |e i| := mul_nonneg hδ (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)
  nlinarith [sq_nonneg a, sq_nonneg δ]

private lemma final_arith {δ a Δ s q n lm lM : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hs : 0 ≤ s)
    (hq : 0 ≤ q) (hn : 0 < n) (hlm : 0 ≤ lm) (hlmM : lm ≤ lM) (hΔ : 0 ≤ Δ) :
    56 * δ ^ 2 + 16 * a ^ 2 + 16 * Δ + (256 * (s + 1) + 32) * lm / n + 288 * δ * (1 + q) +
      256 * (s + 1) / n + 32 / n ≤
      400 * (a ^ 2 + (1 + s) * (1 + lM) / n + (1 + q) * δ + Δ) := by
  have h1 : (256 * (s + 1) + 32) * lm / n ≤ 288 * (1 + s) * lM / n := by
    refine div_le_div_of_nonneg_right ?_ hn.le
    have : 256 * (s + 1) + 32 ≤ 288 * (1 + s) := by linarith
    calc (256 * (s + 1) + 32) * lm ≤ 288 * (1 + s) * lm := mul_le_mul_of_nonneg_right this hlm
      _ ≤ 288 * (1 + s) * lM := mul_le_mul_of_nonneg_left hlmM (by positivity)
  have h2 : 256 * (s + 1) / n + 32 / n ≤ 288 * (1 + s) / n := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hn.le
  have h3 : (1 + s) * (1 + lM) / n = (1 + s) / n + (1 + s) * lM / n := by ring
  have h4 : δ ^ 2 ≤ (1 + q) * δ := by
    have h := mul_le_mul_of_nonneg_left hδ1 hδ.le
    nlinarith [mul_nonneg hq hδ.le]
  have h5 : 0 ≤ (1 + s) * lM / n := by
    have : 0 ≤ lM := hlm.trans hlmM
    positivity
  have h6 : 288 * (1 + s) * lM / n = 288 * ((1 + s) * lM / n) := by ring
  have h7 : 288 * (1 + s) / n = 288 * ((1 + s) / n) := by ring
  have h8 : 0 ≤ (1 + s) / n := by positivity
  have h9 : 0 ≤ (1 + q) * δ := by positivity
  rw [h3]
  nlinarith [sq_nonneg a]

private lemma ofReal_add4_le (x y z w : ℝ) :
    ENNReal.ofReal (x + y + z + w) ≤
      ENNReal.ofReal x + ENNReal.ofReal y + ENNReal.ofReal z + ENNReal.ofReal w := by
  calc ENNReal.ofReal (x + y + z + w) ≤ ENNReal.ofReal (x + y + z) + ENNReal.ofReal w :=
        ENNReal.ofReal_add_le
    _ ≤ ENNReal.ofReal (x + y) + ENNReal.ofReal z + ENNReal.ofReal w := by
        gcongr
        exact ENNReal.ofReal_add_le
    _ ≤ _ := by
        gcongr
        exact ENNReal.ofReal_add_le

private lemma lintegral_add4_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (c : ℝ≥0∞) {A B C : Ω → ℝ≥0∞} (hA : Measurable A)
    (hB : Measurable B) (hC : Measurable C) {a b d : ℝ≥0∞} (ha : ∫⁻ ω, A ω ∂μ ≤ a)
    (hb : ∫⁻ ω, B ω ∂μ ≤ b) (hd : ∫⁻ ω, C ω ∂μ ≤ d) :
    ∫⁻ ω, c + A ω + B ω + C ω ∂μ ≤ c + a + b + d := by
  rw [lintegral_add_right _ hC, lintegral_add_right _ hB, lintegral_add_right _ hA,
    lintegral_const, measure_univ, mul_one]
  gcongr

private lemma lintegral_ofReal_mul_sum_exp_le {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (F : Finset ι) {k : ℝ} (hk : 0 ≤ k) (Z : ι → Ω → ℝ) (hZ : ∀ f ∈ F, Measurable (Z f))
    (h1 : ∀ f ∈ F, ∫⁻ ω, ENNReal.ofReal (Real.exp (Z f ω)) ∂μ ≤ 1) :
    ∫⁻ ω, ENNReal.ofReal (k * ∑ f ∈ F, Real.exp (Z f ω)) ∂μ ≤ ENNReal.ofReal (k * F.card) := by
  have heq : ∀ ω, ENNReal.ofReal (k * ∑ f ∈ F, Real.exp (Z f ω)) =
      ENNReal.ofReal k * ∑ f ∈ F, ENNReal.ofReal (Real.exp (Z f ω)) := fun ω ↦ by
    rw [ENNReal.ofReal_mul hk, ENNReal.ofReal_sum_of_nonneg fun f _ ↦ (Real.exp_pos _).le]
  rw [lintegral_congr heq, lintegral_const_mul _ (Finset.measurable_sum F fun f hf ↦
    (hZ f hf).exp.ennreal_ofReal), lintegral_finsetSum _ fun f hf ↦ (hZ f hf).exp.ennreal_ofReal,
    ENNReal.ofReal_mul hk, ENNReal.ofReal_natCast]
  gcongr
  calc ∑ f ∈ F, ∫⁻ ω, ENNReal.ofReal (Real.exp (Z f ω)) ∂μ ≤ ∑ _f ∈ F, (1 : ℝ≥0∞) :=
        Finset.sum_le_sum h1
    _ = F.card := by simp

/-- `(f(x) - g(x))² ≤ a²` on the cube if `‖g - f‖_∞ ≤ a` there. -/
private lemma sq_sub_le_of_cubeDist {D : ℕ} {f g : (Fin D → ℝ) → ℝ} {a : ℝ}
    (h : cubeDist g f ≤ ENNReal.ofReal a) {x : Fin D → ℝ} (hx : x ∈ unitCube D) :
    (f x - g x) ^ 2 ≤ a ^ 2 := by
  have hA : max a 0 ^ 2 ≤ a ^ 2 := by
    rcases le_total a 0 with h | h
    · rw [max_eq_right h]
      nlinarith [sq_nonneg a]
    · rw [max_eq_left h]
  have h1 := abs_le_of_cubeDist_le h hx
  have h2 : (0 : ℝ) ≤ max a 0 := le_max_right _ _
  nlinarith [abs_nonneg (g x - f x), sq_abs (g x - f x)]

/-- `‖g - f₀‖²_{L₂(P)} ≤ 2 ‖J - f₀‖²_{L₂(P)} + 8 δ²` if `‖g - J‖_∞ ≤ 2 δ` on the cube. -/
private lemma l2DistSq_le_of_cubeDist {D : ℕ} {P : Measure (Fin D → ℝ)} [IsProbabilityMeasure P]
    (hcubeP : ∀ᵐ x ∂P, x ∈ unitCube D) {f₀ J g : (Fin D → ℝ) → ℝ} (hJm : Measurable J)
    (hf₀m : Measurable f₀) (hJb : ∀ x ∈ unitCube D, |J x| ≤ 1)
    (hf₀b : ∀ x ∈ unitCube D, |f₀ x| ≤ 1) {δ : ℝ} (hδ : 0 < δ)
    (hJ : cubeDist g J ≤ ENNReal.ofReal (2 * δ)) :
    l2DistSq P g f₀ ≤ ENNReal.ofReal (2 * ∫ x, (J x - f₀ x) ^ 2 ∂P + 8 * δ ^ 2) := by
  have hJint : Integrable (fun x ↦ (J x - f₀ x) ^ 2) P := by
    refine Integrable.mono' (integrable_const 4) (by fun_prop) (hcubeP.mono fun x hx ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 := abs_le.1 (hJb x hx)
    have h2 := abs_le.1 (hf₀b x hx)
    nlinarith
  have hQ : ∫ x, (2 * (J x - f₀ x) ^ 2 + 8 * δ ^ 2) ∂P =
      2 * ∫ x, (J x - f₀ x) ^ 2 ∂P + 8 * δ ^ 2 := by
    rw [integral_add (hJint.const_mul 2) (integrable_const _), integral_const_mul,
      integral_const]
    simp
  have hint2 : Integrable (fun x ↦ 2 * (J x - f₀ x) ^ 2 + 8 * δ ^ 2) P :=
    (hJint.const_mul 2).add (integrable_const _)
  rw [← hQ, ofReal_integral_eq_lintegral_ofReal hint2
    (ae_of_all _ fun x ↦ (by positivity : (0 : ℝ) ≤ 2 * (J x - f₀ x) ^ 2 + 8 * δ ^ 2))]
  refine lintegral_mono_ae (hcubeP.mono fun x hx ↦ ENNReal.ofReal_le_ofReal ?_)
  have h1 := abs_le_of_cubeDist_le hJ hx
  rw [max_eq_left (by linarith)] at h1
  have h2 : (g x - J x) ^ 2 ≤ 4 * δ ^ 2 := by
    nlinarith [abs_nonneg (g x - J x), sq_abs (g x - J x)]
  nlinarith [sq_nonneg ((J x - f₀ x) - (g x - J x))]

/-- The empirical-risk inequality `R̂(g) ≤ R̂(g₀) + Δ` in terms of the noise. -/
private lemma sum_sq_le_of_empRisk {D n : ℕ} (hn : 1 ≤ n) {f₀ g g₀ : (Fin D → ℝ) → ℝ} {Δ : ℝ}
    {ω : Sample D n} (h : empRisk f₀ g ω ≤ empRisk f₀ g₀ ω + Δ) :
    ∑ i, (ω.2 i - (g (ω.1 i) - f₀ (ω.1 i))) ^ 2 ≤
      ∑ i, (ω.2 i + (f₀ (ω.1 i) - g₀ (ω.1 i))) ^ 2 + n * Δ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [empRisk] at h
  have e1 : ∑ i, (ω.2 i - (g (ω.1 i) - f₀ (ω.1 i))) ^ 2 =
      ∑ i, (f₀ (ω.1 i) + ω.2 i - g (ω.1 i)) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  have e2 : ∑ i, (ω.2 i + (f₀ (ω.1 i) - g₀ (ω.1 i))) ^ 2 =
      ∑ i, (f₀ (ω.1 i) + ω.2 i - g₀ (ω.1 i)) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  rw [e1, e2]
  rw [div_le_iff₀ hn', add_mul, div_mul_cancel₀ _ hn'.ne'] at h
  linarith

/-- The exponent `Z_f` of the noise process in the proof of Theorem 5.1. -/
private def noiseZ {D n : ℕ} (σ2 : ℝ≥0) (g₀ f : (Fin D → ℝ) → ℝ) (ω : Sample D n) : ℝ :=
  ∑ i, (ω.2 i * (1 / (12 * ((σ2 : ℝ) + 1)) * (f (ω.1 i) - g₀ (ω.1 i))) -
    σ2 * (1 / (12 * ((σ2 : ℝ) + 1)) * (f (ω.1 i) - g₀ (ω.1 i))) ^ 2 / 2)

/-- The exponent `T_f` of the empirical-process term in the proof of Theorem 5.1. -/
private def riskT {D n : ℕ} (P : Measure (Fin D → ℝ)) (f₀ f : (Fin D → ℝ) → ℝ)
    (ω : Sample D n) : ℝ :=
  ∑ i, ((∫ x, (f x - f₀ x) ^ 2 ∂P) / 16 - (f (ω.1 i) - f₀ (ω.1 i)) ^ 2 / 8)

/-- The random majorant of `‖f̂ - f₀‖²_{L₂(P)}` in the proof of Theorem 5.1. -/
private def oracleU {D n : ℕ} (P : Measure (Fin D → ℝ)) (σ2 : ℝ≥0) (f₀ g₀ : (Fin D → ℝ) → ℝ)
    (F : Finset ((Fin D → ℝ) → ℝ)) (δ a Δ : ℝ) (ω : Sample D n) : ℝ≥0∞ :=
  ENNReal.ofReal (56 * δ ^ 2 + 16 * a ^ 2 + 16 * Δ +
      (256 * ((σ2 : ℝ) + 1) + 32) * Real.log F.card / n) +
    ENNReal.ofReal (48 * δ / n * ∑ i, |ω.2 i|) +
    ENNReal.ofReal (256 * ((σ2 : ℝ) + 1) / n / F.card * ∑ f ∈ F, Real.exp (noiseZ σ2 g₀ f ω)) +
    ENNReal.ofReal (32 / n / F.card * ∑ f ∈ F, Real.exp (riskT P f₀ f ω))

private lemma measurable_noiseZ {D n : ℕ} (σ2 : ℝ≥0) {g₀ f : (Fin D → ℝ) → ℝ}
    (hg₀ : Measurable g₀) (hf : Measurable f) :
    Measurable (noiseZ σ2 g₀ f : Sample D n → ℝ) := by
  unfold noiseZ
  fun_prop

private lemma measurable_riskT {D n : ℕ} (P : Measure (Fin D → ℝ)) {f₀ f : (Fin D → ℝ) → ℝ}
    (hf₀ : Measurable f₀) (hf : Measurable f) :
    Measurable (riskT P f₀ f : Sample D n → ℝ) := by
  unfold riskT
  fun_prop

private lemma measurable_oracleU {D n : ℕ} (P : Measure (Fin D → ℝ)) (σ2 : ℝ≥0)
    {f₀ g₀ : (Fin D → ℝ) → ℝ} {F : Finset ((Fin D → ℝ) → ℝ)} (hFm : ∀ f ∈ F, Measurable f)
    (hf₀m : Measurable f₀) (hg₀m : Measurable g₀) (δ a Δ : ℝ) :
    Measurable (oracleU (n := n) P σ2 f₀ g₀ F δ a Δ) := by
  have hA : Measurable fun ω : Sample D n ↦ ENNReal.ofReal (48 * δ / n * ∑ i, |ω.2 i|) :=
    (measurable_const.mul (by fun_prop)).ennreal_ofReal
  have hB : Measurable fun ω : Sample D n ↦ ENNReal.ofReal
      (256 * ((σ2 : ℝ) + 1) / n / F.card * ∑ f ∈ F, Real.exp (noiseZ σ2 g₀ f ω)) :=
    (measurable_const.mul (Finset.measurable_sum F fun f hf ↦
      (measurable_noiseZ σ2 hg₀m (hFm f hf)).exp)).ennreal_ofReal
  have hC : Measurable fun ω : Sample D n ↦ ENNReal.ofReal
      (32 / n / F.card * ∑ f ∈ F, Real.exp (riskT P f₀ f ω)) :=
    (measurable_const.mul (Finset.measurable_sum F fun f hf ↦
      (measurable_riskT P hf₀m (hFm f hf)).exp)).ennreal_ofReal
  exact ((measurable_const.add hA).add hB).add hC

/-- Pointwise bound in the proof of Theorem 5.1: on the event where the design points lie in
the cube and `g` is a `Δ`-approximate empirical risk minimizer, `‖g - f₀‖²_{L₂(P)}` is at most
the random majorant. -/
private lemma le_oracleU {D n : ℕ} (hn : 1 ≤ n) {P : Measure (Fin D → ℝ)}
    [IsProbabilityMeasure P] (hcubeP : ∀ᵐ x ∂P, x ∈ unitCube D) (σ2 : ℝ≥0)
    {f₀ g₀ g J : (Fin D → ℝ) → ℝ} {F : Finset ((Fin D → ℝ) → ℝ)} (hm1 : 1 ≤ F.card)
    (hJF : J ∈ F) (hJm : Measurable J) (hJb : ∀ x ∈ unitCube D, |J x| ≤ 1)
    (hf₀m : Measurable f₀) (hf₀b : ∀ x ∈ unitCube D, |f₀ x| ≤ 1) {δ a Δ : ℝ} (hδ : 0 < δ)
    (hΔ : 0 ≤ Δ) (hJ : cubeDist g J ≤ ENNReal.ofReal (2 * δ))
    (hg₀a : cubeDist g₀ f₀ ≤ ENNReal.ofReal a) {ω : Sample D n}
    (hcube : ∀ i, ω.1 i ∈ unitCube D) (hω : empRisk f₀ g ω ≤ empRisk f₀ g₀ ω + Δ) :
    l2DistSq P g f₀ ≤ oracleU P σ2 f₀ g₀ F δ a Δ ω := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm' : (0 : ℝ) < F.card := by exact_mod_cast hm1
  have hs : (0 : ℝ) ≤ σ2 := NNReal.coe_nonneg _
  have hl2 := l2DistSq_le_of_cubeDist hcubeP hJm hf₀m hJb hf₀b hδ hJ
  have hv : ∀ i, |J (ω.1 i) - g (ω.1 i)| ≤ 2 * δ := fun i ↦ by
    have h1 := abs_le_of_cubeDist_le hJ (hcube i)
    rw [max_eq_left (by linarith), abs_sub_comm] at h1
    exact h1
  have hZJ : noiseZ σ2 g₀ J ω ≤
      Real.log F.card + (∑ f ∈ F, Real.exp (noiseZ σ2 g₀ f ω)) / F.card :=
    le_log_add_div_of_exp_le hm1 (Finset.single_le_sum
      (f := fun f ↦ Real.exp (noiseZ σ2 g₀ f ω)) (fun f _ ↦ (Real.exp_pos _).le) hJF)
  have hTJ : riskT P f₀ J ω ≤ Real.log F.card + (∑ f ∈ F, Real.exp (riskT P f₀ f ω)) / F.card :=
    le_log_add_div_of_exp_le hm1 (Finset.single_le_sum
      (f := fun f ↦ Real.exp (riskT P f₀ f ω)) (fun f _ ↦ (Real.exp_pos _).le) hJF)
  have key := combined_ineq hn (Q := ∫ x, (J x - f₀ x) ^ 2 ∂P) (fun i ↦ ω.2 i)
    (fun i ↦ g (ω.1 i) - f₀ (ω.1 i)) (fun i ↦ J (ω.1 i) - g (ω.1 i))
    (fun i ↦ f₀ (ω.1 i) - g₀ (ω.1 i)) hδ.le hΔ hs hv
    (fun i ↦ sq_sub_le_of_cubeDist hg₀a (hcube i)) (sum_sq_le_of_empRisk hn hω)
    ((Finset.sum_congr rfl fun i _ ↦ by ring).trans_le hZJ)
    ((Finset.sum_congr rfl fun i _ ↦ by ring).trans_le hTJ)
  unfold oracleU
  set c₀ : ℝ := 56 * δ ^ 2 + 16 * a ^ 2 + 16 * Δ +
    (256 * ((σ2 : ℝ) + 1) + 32) * Real.log F.card / n with hc₀
  set k₁ : ℝ := 48 * δ / n with hk₁
  set k₂ : ℝ := 256 * ((σ2 : ℝ) + 1) / n / F.card with hk₂
  set k₃ : ℝ := 32 / n / F.card with hk₃
  have hR : 2 * (∫ x, (J x - f₀ x) ^ 2 ∂P) + 8 * δ ^ 2 ≤ c₀ + k₁ * ∑ i, |ω.2 i| +
      k₂ * ∑ f ∈ F, Real.exp (noiseZ σ2 g₀ f ω) + k₃ * ∑ f ∈ F, Real.exp (riskT P f₀ f ω) := by
    have eq : c₀ + k₁ * ∑ i, |ω.2 i| + k₂ * ∑ f ∈ F, Real.exp (noiseZ σ2 g₀ f ω) +
        k₃ * ∑ f ∈ F, Real.exp (riskT P f₀ f ω) =
        (32 * (Real.log F.card + (∑ f ∈ F, Real.exp (riskT P f₀ f ω)) / F.card) +
          56 * n * δ ^ 2 + 16 * n * a ^ 2 + 16 * n * Δ + 48 * δ * ∑ i, |ω.2 i| +
          256 * ((σ2 : ℝ) + 1) *
            (Real.log F.card + (∑ f ∈ F, Real.exp (noiseZ σ2 g₀ f ω)) / F.card)) / n := by
      rw [hc₀, hk₁, hk₂, hk₃]
      field_simp
      ring
    rw [eq, le_div_iff₀ hn']
    linarith
  exact hl2.trans ((ENNReal.ofReal_le_ofReal hR).trans (ofReal_add4_le _ _ _ _))

/-- Expectation of the noise term of the random majorant. -/
private lemma lintegral_noise_abs_le {D n : ℕ} (hn : 1 ≤ n) (P : Measure (Fin D → ℝ))
    [IsProbabilityMeasure P] {ν : Measure ℝ} [IsProbabilityMeasure ν] {σ2 : ℝ≥0}
    (hν : HasSubgaussianMGF id σ2 ν) {δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ ω, ENNReal.ofReal (48 * δ / n * ∑ i, |ω.2 i|) ∂sampleLaw P ν n ≤
      ENNReal.ofReal (288 * δ * (1 + Real.sqrt σ2)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set k₁ : ℝ := 48 * δ / n with hk₁
  have hk₁0 : 0 ≤ k₁ := by positivity
  have hSm : Measurable fun ω : Sample D n ↦ ∑ i, |ω.2 i| := by fun_prop
  have heq : ∀ ω : Sample D n, ENNReal.ofReal (k₁ * ∑ i, |ω.2 i|) =
      ENNReal.ofReal k₁ * ENNReal.ofReal (∑ i, |ω.2 i|) := fun ω ↦ ENNReal.ofReal_mul hk₁0
  rw [lintegral_congr heq, lintegral_const_mul _ hSm.ennreal_ofReal]
  calc _ ≤ ENNReal.ofReal k₁ * (n * ENNReal.ofReal (6 * (1 + Real.sqrt σ2))) := by
        gcongr
        exact lintegral_sample_abs_le P hν
    _ = ENNReal.ofReal (k₁ * (n * (6 * (1 + Real.sqrt σ2)))) := by
        rw [ENNReal.ofReal_mul hk₁0, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
    _ = _ := by
        congr 1
        rw [hk₁]
        field_simp
        ring

/-- Expectation of the empirical-process term of the random majorant. -/
private lemma lintegral_riskT_le {D n : ℕ} (hn : 1 ≤ n) (P : Measure (Fin D → ℝ))
    [IsProbabilityMeasure P] (hcubeP : ∀ᵐ x ∂P, x ∈ unitCube D) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] {f₀ : (Fin D → ℝ) → ℝ} {F : Finset ((Fin D → ℝ) → ℝ)}
    (hm1 : 1 ≤ F.card) (hFm : ∀ f ∈ F, Measurable f)
    (hFb : ∀ f ∈ F, ∀ x ∈ unitCube D, |f x| ≤ 1) (hf₀m : Measurable f₀)
    (hf₀b : ∀ x ∈ unitCube D, |f₀ x| ≤ 1) :
    ∫⁻ ω, ENNReal.ofReal (32 / n / F.card * ∑ f ∈ F, Real.exp (riskT P f₀ f ω))
      ∂sampleLaw P ν n ≤ ENNReal.ofReal (32 / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm' : (0 : ℝ) < F.card := by exact_mod_cast hm1
  refine (lintegral_ofReal_mul_sum_exp_le F (by positivity) _
    (fun f hf ↦ measurable_riskT P hf₀m (hFm f hf)) fun f hf ↦ ?_).trans (le_of_eq ?_)
  · have hfm := hFm f hf
    refine lintegral_sample_chernoff_le P ν (g := fun x ↦ (f x - f₀ x) ^ 2) (by fun_prop)
      (hcubeP.mono fun x hx ↦ ⟨sq_nonneg _, ?_⟩)
    have h1 := abs_le.1 (hFb f hf x hx)
    have h2 := abs_le.1 (hf₀b x hx)
    nlinarith
  · congr 1
    field_simp

/-- Expectation bound for the random majorant in the proof of Theorem 5.1. -/
private lemma lintegral_oracleU_le {D n : ℕ} (hn : 1 ≤ n) (P : Measure (Fin D → ℝ))
    [IsProbabilityMeasure P] (hcubeP : ∀ᵐ x ∂P, x ∈ unitCube D) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] {σ2 : ℝ≥0} (hν : HasSubgaussianMGF id σ2 ν)
    {f₀ g₀ : (Fin D → ℝ) → ℝ} {F : Finset ((Fin D → ℝ) → ℝ)} (hm1 : 1 ≤ F.card) {M : ℕ}
    (hFM : F.card ≤ M) (hFm : ∀ f ∈ F, Measurable f)
    (hFb : ∀ f ∈ F, ∀ x ∈ unitCube D, |f x| ≤ 1) (hf₀m : Measurable f₀)
    (hf₀b : ∀ x ∈ unitCube D, |f₀ x| ≤ 1) (hg₀m : Measurable g₀) {δ a Δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hΔ : 0 ≤ Δ) :
    ∫⁻ ω, oracleU P σ2 f₀ g₀ F δ a Δ ω ∂sampleLaw P ν n ≤
      ENNReal.ofReal (400 * (a ^ 2 + (1 + σ2) * (1 + Real.log M) / n +
        (1 + Real.sqrt σ2) * δ + Δ)) := by
  have : IsProbabilityMeasure (sampleLaw P ν n) := by
    unfold sampleLaw
    infer_instance
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm' : (0 : ℝ) < F.card := by exact_mod_cast hm1
  have hs : (0 : ℝ) ≤ σ2 := NNReal.coe_nonneg _
  have hZm := fun f hf ↦ measurable_noiseZ (n := n) σ2 hg₀m (hFm f hf)
  have hTm := fun f hf ↦ measurable_riskT (n := n) P hf₀m (hFm f hf)
  unfold oracleU
  set c₀ : ℝ := 56 * δ ^ 2 + 16 * a ^ 2 + 16 * Δ +
    (256 * ((σ2 : ℝ) + 1) + 32) * Real.log F.card / n with hc₀
  set k₂ : ℝ := 256 * ((σ2 : ℝ) + 1) / n / F.card with hk₂
  have hk₂0 : 0 ≤ k₂ := by positivity
  refine (lintegral_add4_le (ENNReal.ofReal c₀)
    ((measurable_const.mul
      (show Measurable fun ω : Sample D n ↦ ∑ i, |ω.2 i| by fun_prop)).ennreal_ofReal)
    ((measurable_const.mul (Finset.measurable_sum F fun f hf ↦ (hZm f hf).exp)).ennreal_ofReal)
    ((measurable_const.mul (Finset.measurable_sum F fun f hf ↦ (hTm f hf).exp)).ennreal_ofReal)
    (lintegral_noise_abs_le hn P hν hδ)
    (b := ENNReal.ofReal (256 * ((σ2 : ℝ) + 1) / n)) (d := ENNReal.ofReal (32 / n))
    ?_ ?_).trans ?_
  · refine (lintegral_ofReal_mul_sum_exp_le F hk₂0 _ hZm fun f _ ↦ ?_).trans (le_of_eq ?_)
    · exact lintegral_noise_le P hν (fun X i ↦ 1 / (12 * ((σ2 : ℝ) + 1)) * (f (X i) - g₀ (X i)))
    · congr 1
      rw [hk₂]
      field_simp
  · exact lintegral_riskT_le hn P hcubeP ν hm1 hFm hFb hf₀m hf₀b
  · have hlogm : 0 ≤ Real.log F.card := Real.log_nonneg (by exact_mod_cast hm1)
    have hmM : (F.card : ℝ) ≤ M := by exact_mod_cast hFM
    have hlogM : Real.log F.card ≤ Real.log M := Real.log_le_log hm' hmM
    have hc₀0 : 0 ≤ c₀ := by positivity
    rw [← ENNReal.ofReal_add hc₀0 (by positivity), ← ENNReal.ofReal_add (by positivity)
      (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hc₀]
    exact final_arith hδ hδ1 hs (Real.sqrt_nonneg _) hn' hlogm hlogM hΔ


/-- Oracle inequality for approximate empirical risk minimizers over a class `𝓖` of
measurable functions bounded by `1` on `[0,1]^D`, with sub-Gaussian noise (variance proxy
`σ²`) and a design distribution `P` concentrated on `[0,1]^D`. If `f̂` takes values in `𝓖` and
is a `Δ`-approximate empirical risk minimizer almost surely, `g₀ ∈ 𝓖` is within uniform distance
`a` of `f₀`, and `𝓖` has a `δ`-cover of size at most `M`, then
`E ‖f̂ - f₀‖²_{L₂(P)} ≤ K (a² + (1 + σ²)(1 + log M)/n + (1 + σ) δ + Δ)` for an absolute
constant `K`, in the upper-integral sense described in the module docstring. -/
theorem oracleInequality :
    ∃ K : ℝ, 0 < K ∧ ∀ (D n : ℕ), 1 ≤ n →
      ∀ (P : Measure (Fin D → ℝ)) [IsProbabilityMeasure P], P (unitCube D)ᶜ = 0 →
      ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (σ2 : ℝ≥0), HasSubgaussianMGF id σ2 ν →
      ∀ (G : Set ((Fin D → ℝ) → ℝ)), (∀ g ∈ G, Measurable g) →
        (∀ g ∈ G, ∀ x ∈ unitCube D, |g x| ≤ 1) →
      ∀ (f₀ : (Fin D → ℝ) → ℝ), Measurable f₀ → (∀ x ∈ unitCube D, |f₀ x| ≤ 1) →
      ∀ (δ : ℝ), 0 < δ → δ ≤ 1 → ∀ (M : ℕ), coveringNumber δ G ≤ M →
      ∀ (a : ℝ), ∀ g₀ ∈ G, cubeDist g₀ f₀ ≤ ENNReal.ofReal a →
      ∀ (Δ : ℝ), 0 ≤ Δ →
      ∀ (fhat : Sample D n → (Fin D → ℝ) → ℝ), (∀ ω, fhat ω ∈ G) →
        (∀ᵐ ω ∂sampleLaw P ν n, ∀ g ∈ G, empRisk f₀ (fhat ω) ω ≤ empRisk f₀ g ω + Δ) →
        ∃ U : Sample D n → ℝ≥0∞, Measurable U ∧
          (∀ᵐ ω ∂sampleLaw P ν n, l2DistSq P (fhat ω) f₀ ≤ U ω) ∧
          ∫⁻ ω, U ω ∂sampleLaw P ν n ≤
            ENNReal.ofReal (K * (a ^ 2 + (1 + σ2) * (1 + Real.log M) / n +
              (1 + Real.sqrt σ2) * δ + Δ)) := by
  refine ⟨400, by norm_num, ?_⟩
  intro D n hn P _ hP ν _ σ2 hν G hGm hGb f₀ hf₀m hf₀b δ hδ hδ1 M hM a g₀ hg₀ hg₀a Δ hΔ fhat
    hfhat herm
  classical
  obtain ⟨F, hFG, hFM, hFcov⟩ := exists_internal_cover hδ.le hM hg₀
  have hm1 : 1 ≤ F.card := by
    obtain ⟨f, hf, -⟩ := hFcov g₀ hg₀
    exact Finset.card_pos.2 ⟨f, hf⟩
  have hcubeP : ∀ᵐ x ∂P, x ∈ unitCube D := mem_ae_iff.2 hP
  have hFm : ∀ f ∈ F, Measurable f := fun f hf ↦ hGm f (hFG f hf)
  refine ⟨oracleU P σ2 f₀ g₀ F δ a Δ, measurable_oracleU P σ2 hFm hf₀m (hGm g₀ hg₀) δ a Δ, ?_,
    lintegral_oracleU_le hn P hcubeP hν hm1 hFM hFm (fun f hf ↦ hGb f (hFG f hf)) hf₀m hf₀b
      (hGm g₀ hg₀) hδ hδ1 hΔ⟩
  filter_upwards [ae_sample_mem_cube (n := n) P ν hP, herm] with ω hcube hω
  obtain ⟨J, hJF, hJ⟩ := hFcov (fhat ω) (hfhat ω)
  exact le_oracleU hn hcubeP σ2 hm1 hJF (hFm J hJF) (hGb J (hFG J hJF)) hf₀m hf₀b hδ hΔ hJ
    hg₀a hcube (hω g₀ hg₀)

end Papers.arxiv_2610_22693
