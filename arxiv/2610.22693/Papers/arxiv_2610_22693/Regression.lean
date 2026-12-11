/-
Copyright (c) 2026 Thomas Nagler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Nagler
-/
module

public import Papers.arxiv_2610_22693.OracleInequality
public import Papers.arxiv_2610_22693.NetworkEntropy
public import Papers.arxiv_2610_22693.Main
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2610_22693.Rate

/-!
# Optimal regression (arXiv:2610.22693v1, Theorem 3.4)

In the regression model `Y_i = f₀(X_i) + ξ_i` with i.i.d. design `X_i ∼ P` on `[0,1]^D` and
independent i.i.d. Gaussian noise `ξ_i ∼ 𝒩(0, γ²)`, approximate empirical risk minimizers over
the clipped network class `𝓖_n = {clip_{[-1,1]} ∘ f : f ∈ 𝓕^{N_n, L_n}}` attain the minimax rate
`r_n² = n^{-2s/(2s+D)}` uniformly over the Hölder ball and over all design distributions.

Here `𝓕^{N,L} = 𝓕_{D,1}(AN, AL, 1)` is the network class of Theorem 3.1, and `N = N_n`,
`L = L_n` satisfy the balance condition `r_n^{-D/s} ≤ N² L² log N ≲ r_n^{-D/s}`, where
`r_n^{-D/s} = n^{D/(2s+D)}`; the implied constant in `≲` is the parameter `K`.

## Differences from the paper's proof

* The class `𝓖_n` is covered at radius `r_n²/2` instead of `C² r_n²`. This radius is below `1`
  for every `n`, so the separate case `C r_n ≥ 1/2` is not needed.
* The cited oracle inequality (Ou–Bölcskei, Theorem 4.1) is replaced by `oracleInequality`.
* `f₀` is replaced by `f₀ ∘ cubeProj` (projection onto the cube), which is measurable and agrees
  with `f₀` on the cube, hence `P`-almost everywhere and at every design point almost surely.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2610_22693

/-- The clipped network class `{clip_{[-1,1]} ∘ f : f ∈ 𝓕_{D,1}(N, L, 1)}`. -/
@[expose] def clippedNetFns (D N L : ℕ) : Set ((Fin D → ℝ) → ℝ) :=
  {g | ∃ f ∈ netFns D N L 1, g = fun x ↦ clip (-1) 1 (f x)}

/-- The regression rate `r_n = n^{-s/(2s+D)}`. -/
@[expose] def regRate (s : ℝ) (D n : ℕ) : ℝ :=
  (n : ℝ) ^ (-s / (2 * s + D))

/-! ### Clipping -/

private lemma abs_clip_le (t : ℝ) : |clip (-1) 1 t| ≤ 1 :=
  abs_le.2 (clip_mem t)

private lemma abs_clip_sub_clip_le (t u : ℝ) : |clip (-1) 1 t - clip (-1) 1 u| ≤ |t - u| := by
  unfold clip
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero]
  exact max_le (abs_max_sub_max_le_abs t u (-1)) (abs_nonneg _)

private lemma clip_of_abs_le {t : ℝ} (ht : |t| ≤ 1) : clip (-1) 1 t = t := by
  rw [abs_le] at ht
  unfold clip
  rw [max_eq_left ht.1, min_eq_left ht.2]

/-! ### The clipped network class -/

private lemma continuous_of_mem_netFns {D N L : ℕ} {B : ℝ} {f : (Fin D → ℝ) → ℝ}
    (hf : f ∈ netFns D N L B) : Continuous f := by
  obtain ⟨φ, ⟨p, h₀, h₁, θ, v, -, -, -, rfl⟩, hf⟩ := hf
  have hfe : f = fun x ↦
      ReluNetwork.castVec h₁ (ReluNetwork.eval θ (ReluNetwork.castVec h₀.symm x)) 0 + v 0 :=
    funext hf
  rw [hfe]
  unfold ReluNetwork.castVec
  fun_prop

private lemma continuous_clip : Continuous (clip (-1) 1) := by
  unfold clip
  fun_prop

private lemma measurable_of_mem_clipped {D N L : ℕ} {g : (Fin D → ℝ) → ℝ}
    (hg : g ∈ clippedNetFns D N L) : Measurable g := by
  obtain ⟨f, hf, rfl⟩ := hg
  exact (continuous_clip.comp (continuous_of_mem_netFns hf)).measurable

private lemma abs_le_one_of_mem_clipped {D N L : ℕ} {g : (Fin D → ℝ) → ℝ}
    (hg : g ∈ clippedNetFns D N L) (x : Fin D → ℝ) : |g x| ≤ 1 := by
  obtain ⟨f, -, rfl⟩ := hg
  exact abs_clip_le _

private lemma cubeDist_clip_le {D : ℕ} (f g : (Fin D → ℝ) → ℝ) :
    cubeDist (fun x ↦ clip (-1) 1 (f x)) (fun x ↦ clip (-1) 1 (g x)) ≤ cubeDist f g :=
  iSup₂_mono fun _ _ ↦ ENNReal.ofReal_le_ofReal (abs_clip_sub_clip_le _ _)

private lemma coveringNumber_clipped_le (δ : ℝ) (D N L : ℕ) :
    coveringNumber δ (clippedNetFns D N L) ≤ coveringNumber δ (netFns D N L 1) := by
  classical
  unfold coveringNumber
  refine le_iInf₂ fun C hC ↦ ?_
  refine (iInf₂_le (C.image fun c x ↦ clip (-1) 1 (c x)) ?_).trans ?_
  · rintro g ⟨f, hf, rfl⟩
    obtain ⟨c, hc, hfc⟩ := hC f hf
    exact ⟨_, Finset.mem_image_of_mem _ hc, (cubeDist_clip_le f c).trans hfc⟩
  · exact_mod_cast Finset.card_image_le

private lemma exists_nat_cover {D : ℕ} {δ b : ℝ} {F : Set ((Fin D → ℝ) → ℝ)}
    (h : metricEntropy δ F ≤ (b : EReal)) (hb : 0 ≤ b) :
    ∃ M : ℕ, coveringNumber δ F ≤ M ∧ Real.log M ≤ b + 1 := by
  have hcov : coveringNumber δ F ≤ ENNReal.ofReal (Real.exp b) := by
    rw [← ENNReal.log_le_log_iff, ENNReal.log_ofReal_of_pos (Real.exp_pos b), Real.log_exp]
    exact h
  have he1 : 1 ≤ Real.exp b := Real.one_le_exp hb
  refine ⟨⌈Real.exp b⌉₊, hcov.trans ?_, ?_⟩
  · rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (Nat.le_ceil _)
  · have hM : (0 : ℝ) < ⌈Real.exp b⌉₊ := by
      exact_mod_cast Nat.ceil_pos.2 (by linarith)
    have hlt : (⌈Real.exp b⌉₊ : ℝ) < Real.exp b + 1 := Nat.ceil_lt_add_one (by linarith)
    have hl2 := Real.log_two_lt_d9
    calc Real.log ⌈Real.exp b⌉₊ ≤ Real.log (2 * Real.exp b) :=
          Real.log_le_log hM (by linarith)
      _ = Real.log 2 + b := by
          rw [Real.log_mul (by norm_num) (Real.exp_pos b).ne', Real.log_exp]
      _ ≤ b + 1 := by linarith

/-! ### Gaussian noise -/

private lemma hasSubgaussianMGF_gaussianReal' (γ : ℝ≥0) :
    HasSubgaussianMGF id (γ ^ 2) (gaussianReal 0 (γ ^ 2)) where
  integrable_exp_mul t := integrable_exp_mul_gaussianReal t
  mgf_le t := by rw [mgf_id_gaussianReal]; simp

/-! ### Extending `f₀` off the cube -/

/-- Coordinatewise projection onto `[0,1]^D`. -/
private def cubeProj {D : ℕ} (x : Fin D → ℝ) : Fin D → ℝ :=
  fun j ↦ clip 0 1 (x j)

private lemma cubeProj_mem {D : ℕ} (x : Fin D → ℝ) : cubeProj x ∈ unitCube D := by
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · dsimp only [cubeProj, clip, Pi.zero_apply]
    exact le_min (le_max_right _ _) zero_le_one
  · dsimp only [cubeProj, clip, Pi.one_apply]
    exact min_le_right _ _

private lemma cubeProj_of_mem {D : ℕ} {x : Fin D → ℝ} (hx : x ∈ unitCube D) :
    cubeProj x = x := by
  funext j
  have h0 : (0 : ℝ) ≤ x j := hx.1 j
  have h1 : x j ≤ 1 := hx.2 j
  dsimp only [cubeProj, clip]
  rw [max_eq_left h0, min_eq_left h1]

private lemma continuous_cubeProj {D : ℕ} : Continuous (cubeProj (D := D)) := by
  unfold cubeProj clip
  fun_prop

/-- Functions in the Hölder ball `𝓗₁^s([0,1]^D)` are bounded by `1` on the unit cube. -/
theorem abs_le_one_of_holder {s : ℝ} {D : ℕ} {f : (Fin D → ℝ) → ℝ}
    (hf : f ∈ holderClass s 1 (0 : Fin D → ℝ) 1) {x : Fin D → ℝ} (hx : x ∈ unitCube D) :
    |f x| ≤ 1 := by
  have := abs_partial_le_of_mem_holderClass hf 0 (by simp [multiIndexOrder]) x hx
  rwa [multiIndexPartial_zero] at this

/-! ### Almost-sure facts about the sample -/

private lemma empRisk_congr {D n : ℕ} {f₀ f₁ g : (Fin D → ℝ) → ℝ} {ω : Sample D n}
    (h : ∀ i, f₀ (ω.1 i) = f₁ (ω.1 i)) : empRisk f₀ g ω = empRisk f₁ g ω := by
  unfold empRisk
  simp only [h]

private lemma l2DistSq_congr {D : ℕ} {P : Measure (Fin D → ℝ)} (hP : P (unitCube D)ᶜ = 0)
    {f₀ f₁ : (Fin D → ℝ) → ℝ} (h : ∀ x ∈ unitCube D, f₀ x = f₁ x) (g : (Fin D → ℝ) → ℝ) :
    l2DistSq P g f₀ = l2DistSq P g f₁ := by
  unfold l2DistSq
  refine lintegral_congr_ae ?_
  have hae : ∀ᵐ x ∂P, x ∈ unitCube D := by
    rw [ae_iff]
    exact hP
  filter_upwards [hae] with x hx
  rw [h x hx]

/-! ### Arithmetic of the rate -/

/-- The regression rate `r_n = n^{-s/(2s+D)}` is positive for `n ≥ 1`. -/
theorem regRate_pos {s : ℝ} {D n : ℕ} (hn : 1 ≤ n) : 0 < regRate s D n :=
  Real.rpow_pos_of_pos (by exact_mod_cast hn) _

private lemma regRate_le_one {s : ℝ} (hs : 0 < s) {D n : ℕ} (hn : 1 ≤ n) :
    regRate s D n ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn)
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))

private lemma one_le_balance {s : ℝ} (hs : 0 < s) {D n : ℕ} (hn : 1 ≤ n) :
    1 ≤ (n : ℝ) ^ ((D : ℝ) / (2 * s + D)) :=
  Real.one_le_rpow (by exact_mod_cast hn) (by positivity)

private lemma mul_regRate_sq {s : ℝ} (hs : 0 < s) {D n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * regRate s D n ^ 2 = (n : ℝ) ^ ((D : ℝ) / (2 * s + D)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hd : 0 < 2 * s + D := by positivity
  rw [regRate, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
  calc (n : ℝ) * (n : ℝ) ^ (-s / (2 * s + D) * ((2 : ℕ) : ℝ))
      = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-s / (2 * s + D) * ((2 : ℕ) : ℝ)) := by
        rw [Real.rpow_one]
    _ = _ := by
        rw [← Real.rpow_add hn0]
        congr 1
        field_simp
        push_cast
        ring

private lemma log_regRate_sq {s : ℝ} (hs : 0 < s) {D n : ℕ} (hD : 1 ≤ D) (hn : 1 ≤ n) :
    Real.log (regRate s D n ^ 2) =
      -(2 * s / D) * Real.log ((n : ℝ) ^ ((D : ℝ) / (2 * s + D))) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have hd : 0 < 2 * s + D := by positivity
  rw [regRate, Real.log_pow, Real.log_rpow hn0, Real.log_rpow hn0]
  field_simp
  push_cast
  ring

private lemma approxRate_le_regRate {s : ℝ} (hs : 0 < s) {D n N L : ℕ} (hD : 1 ≤ D)
    (hn : 1 ≤ n)
    (hlow : (n : ℝ) ^ ((D : ℝ) / (2 * s + D)) ≤ (N : ℝ) ^ 2 * (L : ℝ) ^ 2 * Real.log N) :
    approxRate s D N L ≤ regRate s D n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have hd : 0 < 2 * s + D := by positivity
  have hq : 0 < (n : ℝ) ^ ((D : ℝ) / (2 * s + D)) := Real.rpow_pos_of_pos hn0 _
  refine (Real.rpow_le_rpow_of_nonpos hq hlow
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hD0.le)).trans (le_of_eq ?_)
  rw [regRate, ← Real.rpow_mul hn0.le]
  congr 1
  field_simp

private lemma log_balance_le {N L : ℕ} (hN : 2 ≤ N) (hL : 1 ≤ L) :
    Real.log ((N : ℝ) ^ 2 * (L : ℝ) ^ 2 * Real.log N) ≤ 7 * L * Real.log N := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlogN : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hN'
  have hlN0 : 0 < Real.log N := by linarith
  rw [Real.log_mul (by positivity) hlN0.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow]
  have h1 : Real.log L ≤ L := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have h2 : Real.log (Real.log N) ≤ Real.log N :=
    (Real.log_le_sub_one_of_pos hlN0).trans (by linarith)
  have h3 : 0 ≤ ((L : ℝ) - 1) * Real.log N := mul_nonneg (by linarith) hlN0.le
  have h4 : 0 ≤ (L : ℝ) * (Real.log N - 1 / 2) := mul_nonneg (by linarith) (by linarith)
  push_cast
  nlinarith

private lemma entropy_bound_le {A N L : ℕ} {c s D x : ℝ} (hA : 1 ≤ A) (hN : 2 ≤ N)
    (hL : 1 ≤ L) (hc : 0 ≤ c) (hs : 0 ≤ s) (hD : 0 < D)
    (hx : x ≤ Real.log 2 + 2 * s / D * Real.log ((N : ℝ) ^ 2 * (L : ℝ) ^ 2 * Real.log N)) :
    c * (((A * N : ℕ) : ℝ) ^ 2 * ((A * L : ℕ) : ℝ) ^ 2 * Real.log (((A * N : ℕ) : ℝ) * 1) +
        ((A * N : ℕ) : ℝ) ^ 2 * ((A * L : ℕ) : ℝ) * x) ≤
      c * ((A : ℝ) ^ 4 * (2 * A + 1) + (A : ℝ) ^ 3 * (2 + 14 * s / D)) *
        ((N : ℝ) ^ 2 * (L : ℝ) ^ 2 * Real.log N) := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hA' : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlog2' : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hlogN : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hN'
  have hlN0 : 0 < Real.log N := by linarith
  have hlogAN : Real.log (((A * N : ℕ) : ℝ) * 1) ≤ (2 * A + 1) * Real.log N := by
    push_cast
    rw [mul_one, Real.log_mul (by positivity) (by positivity)]
    have hlA : Real.log A ≤ A := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    nlinarith
  have hx' : x ≤ (2 + 14 * s / D) * L * Real.log N := by
    have hb := log_balance_le hN hL
    have hsD : 0 ≤ 2 * s / D := by positivity
    have h5 : 2 * s / D * Real.log ((N : ℝ) ^ 2 * (L : ℝ) ^ 2 * Real.log N) ≤
        2 * s / D * (7 * L * Real.log N) := mul_le_mul_of_nonneg_left hb hsD
    have h6 : (1 : ℝ) ≤ 2 * L * Real.log N := by nlinarith
    have h7 : 2 * s / D * (7 * L * Real.log N) = 14 * s / D * L * Real.log N := by ring
    nlinarith
  have hpos1 : (0 : ℝ) ≤ ((A * N : ℕ) : ℝ) ^ 2 * ((A * L : ℕ) : ℝ) ^ 2 := by positivity
  have hpos2 : (0 : ℝ) ≤ ((A * N : ℕ) : ℝ) ^ 2 * ((A * L : ℕ) : ℝ) := by positivity
  calc c * (((A * N : ℕ) : ℝ) ^ 2 * ((A * L : ℕ) : ℝ) ^ 2 * Real.log (((A * N : ℕ) : ℝ) * 1) +
        ((A * N : ℕ) : ℝ) ^ 2 * ((A * L : ℕ) : ℝ) * x)
      ≤ c * (((A * N : ℕ) : ℝ) ^ 2 * ((A * L : ℕ) : ℝ) ^ 2 * ((2 * A + 1) * Real.log N) +
        ((A * N : ℕ) : ℝ) ^ 2 * ((A * L : ℕ) : ℝ) * ((2 + 14 * s / D) * L * Real.log N)) := by
        gcongr
    _ = _ := by push_cast; ring

private lemma cubeExt_props {s : ℝ} {D : ℕ} {f₀ : (Fin D → ℝ) → ℝ}
    (hf₀ : f₀ ∈ holderClass s 1 (0 : Fin D → ℝ) 1) :
    (∀ x ∈ unitCube D, f₀ x = f₀ (cubeProj x)) ∧ Measurable (fun x ↦ f₀ (cubeProj x)) ∧
      ∀ x ∈ unitCube D, |f₀ (cubeProj x)| ≤ 1 :=
  ⟨fun x hx ↦ by rw [cubeProj_of_mem hx],
    ((contDiffOn_of_mem_holderClass hf₀).continuousOn.comp_continuous continuous_cubeProj
      cubeProj_mem).measurable, fun x _ ↦ abs_le_one_of_holder hf₀ (cubeProj_mem x)⟩

/-- A clipped network within `b` of `f₀` on the cube, from `approxError < b`. -/
private lemma exists_clipped_approx {s : ℝ} {D A N L : ℕ} {f₀ f₁ : (Fin D → ℝ) → ℝ}
    (hf₀ : f₀ ∈ holderClass s 1 (0 : Fin D → ℝ) 1) (hf₁eq : ∀ x ∈ unitCube D, f₀ x = f₁ x)
    {b : ℝ} (hlt : approxError (holderClass s 1 (0 : Fin D → ℝ) 1)
      (netFns D (A * N) (A * L) 1) < ENNReal.ofReal b) :
    ∃ g₀ ∈ clippedNetFns D (A * N) (A * L), cubeDist g₀ f₁ ≤ ENNReal.ofReal b := by
  obtain ⟨g, hg, hgd⟩ : ∃ g ∈ netFns D (A * N) (A * L) 1, cubeDist f₀ g < ENNReal.ofReal b := by
    have h := (le_iSup₂ (f := fun f (_ : f ∈ holderClass s 1 (0 : Fin D → ℝ) 1) ↦
      ⨅ g ∈ netFns D (A * N) (A * L) 1, cubeDist f g) f₀ hf₀).trans_lt hlt
    obtain ⟨g, hg'⟩ := iInf_lt_iff.1 h
    obtain ⟨hg, hgd⟩ := iInf_lt_iff.1 hg'
    exact ⟨g, hg, hgd⟩
  refine ⟨fun x ↦ clip (-1) 1 (g x), ⟨g, hg, rfl⟩, ?_⟩
  refine iSup₂_le fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
  rw [← hf₁eq x hx, ← clip_of_abs_le (abs_le_one_of_holder hf₀ hx)]
  refine (abs_clip_sub_clip_le _ _).trans ?_
  have h1 : ENNReal.ofReal |f₀ x - g x| < ENNReal.ofReal b :=
    (le_iSup₂ (f := fun x (_ : x ∈ unitCube D) ↦ ENNReal.ofReal |f₀ x - g x|) x hx).trans_lt
      hgd
  rw [abs_sub_comm]
  exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg _)).1 h1).le


/-- A finite cover of the clipped networks at scale `δ = r_n² / 2` with
`log M ≤ κ N² L² log N + 1`. -/
private lemma exists_cover_clipped {s : ℝ} (hs : 0 < s) {D A N L n : ℕ} (hD : 1 ≤ D)
    (hA1 : 1 ≤ A) (hN : 2 ≤ N) (hL : 1 ≤ L) (hn : 1 ≤ n) {c : ℝ} (hc : 0 < c)
    (hent : ∀ (N L : ℕ) (B ε : ℝ), 2 ≤ N → 1 ≤ L → 1 ≤ B → 0 < ε → ε < 1 →
      metricEntropy ε (netFns D N L B) ≤ ((c * ((N : ℝ) ^ 2 * (L : ℝ) ^ 2 * Real.log (N * B) +
        (N : ℝ) ^ 2 * L * Real.log (1 / ε)) : ℝ) : EReal))
    (hlow : (n : ℝ) ^ ((D : ℝ) / (2 * s + D)) ≤ (N : ℝ) ^ 2 * (L : ℝ) ^ 2 * Real.log N) :
    ∃ M : ℕ, coveringNumber (regRate s D n ^ 2 / 2) (clippedNetFns D (A * N) (A * L)) ≤ M ∧
      Real.log M ≤ c * ((A : ℝ) ^ 4 * (2 * A + 1) + (A : ℝ) ^ 3 * (2 + 14 * s / D)) *
        ((N : ℝ) ^ 2 * (L : ℝ) ^ 2 * Real.log N) + 1 := by
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  set κ : ℝ := c * ((A : ℝ) ^ 4 * (2 * A + 1) + (A : ℝ) ^ 3 * (2 + 14 * s / D)) with hκ
  set q : ℝ := (n : ℝ) ^ ((D : ℝ) / (2 * s + D)) with hq
  set R : ℝ := (N : ℝ) ^ 2 * (L : ℝ) ^ 2 * Real.log N with hR
  set r : ℝ := regRate s D n with hr
  have hq1 : 1 ≤ q := one_le_balance hs hn
  have hr0 : 0 < r := regRate_pos hn
  have hr1 : r ≤ 1 := regRate_le_one hs hn
  set δ : ℝ := r ^ 2 / 2 with hδ
  have hr2 : r ^ 2 ≤ 1 := pow_le_one₀ hr0.le hr1
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := by linarith
  have hlogδ : Real.log (1 / δ) ≤ Real.log 2 + 2 * s / D * Real.log R := by
    have h1 : Real.log (1 / δ) = Real.log 2 - Real.log (r ^ 2) := by
      rw [hδ, one_div_div, Real.log_div (by norm_num) (by positivity)]
    rw [h1, hr, log_regRate_sq hs hD hn]
    have h2 : Real.log q ≤ Real.log R := Real.log_le_log (by linarith) hlow
    have h3 : 0 ≤ 2 * s / D := by positivity
    have h4 := mul_le_mul_of_nonneg_left h2 h3
    linarith
  have hentG : metricEntropy δ (clippedNetFns D (A * N) (A * L)) ≤ ((κ * R : ℝ) : EReal) := by
    refine (ENNReal.log_le_log (coveringNumber_clipped_le δ D (A * N) (A * L))).trans ?_
    refine (hent (A * N) (A * L) 1 δ (by nlinarith) (by nlinarith) le_rfl hδ0 hδ1).trans ?_
    exact EReal.coe_le_coe_iff.mpr (entropy_bound_le hA1 hN hL hc.le hs.le hD0 hlogδ)
  have hR0 : 0 ≤ R := by linarith
  exact exists_nat_cover hentG (mul_nonneg (by positivity) hR0)

private lemma approxError_lt_of_rate {s : ℝ} {D A N L : ℕ} {C₁ r : ℝ}
    (happ : approxError (holderClass s 1 (0 : Fin D → ℝ) 1) (netFns D (A * N) (A * L) 1) ≤
      ENNReal.ofReal (C₁ * approxRate s D N L)) (hε0 : 0 ≤ approxRate s D N L)
    (hrate : approxRate s D N L ≤ r) (hr0 : 0 < r) :
    approxError (holderClass s 1 (0 : Fin D → ℝ) 1) (netFns D (A * N) (A * L) 1) <
      ENNReal.ofReal ((|C₁| + 1) * r) := by
  refine happ.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_)
  calc C₁ * approxRate s D N L ≤ |C₁| * r :=
        (mul_le_mul_of_nonneg_right (le_abs_self C₁) hε0).trans
          (mul_le_mul_of_nonneg_left hrate (abs_nonneg C₁))
    _ < (|C₁| + 1) * r := by nlinarith

/-- The approximate-ERM property transfers to the extension `f₁` of `f₀`, which agrees with
`f₀` on the cube. -/
private lemma herm_cubeExt {D n : ℕ} {P : Measure (Fin D → ℝ)} [IsProbabilityMeasure P]
    (hP : P (unitCube D)ᶜ = 0) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {f₀ f₁ : (Fin D → ℝ) → ℝ} (hf₁eq : ∀ x ∈ unitCube D, f₀ x = f₁ x)
    {G : Set ((Fin D → ℝ) → ℝ)} {fhat : Sample D n → (Fin D → ℝ) → ℝ} {Δ : ℝ}
    (herm : ∀ᵐ ω ∂sampleLaw P ν n, ∀ g ∈ G, empRisk f₀ (fhat ω) ω ≤ empRisk f₀ g ω + Δ) :
    ∀ᵐ ω ∂sampleLaw P ν n, ∀ g ∈ G, empRisk f₁ (fhat ω) ω ≤ empRisk f₁ g ω + Δ := by
  filter_upwards [herm, ae_sample_mem_cube (n := n) P ν hP] with ω h hω g hg
  have hω' : ∀ i, f₀ (ω.1 i) = f₁ (ω.1 i) := fun i ↦ hf₁eq _ (hω i)
  rw [← empRisk_congr hω', ← empRisk_congr hω']
  exact h g hg

/-- The final arithmetic in the proof of Theorem 3.4. -/
private lemma regression_final_arith {Ko C₂ g κ K r q R n : ℝ} {M : ℕ} (hKo : 0 < Ko)
    (hκ0 : 0 ≤ κ) (hg : 0 ≤ g) (hn0 : 0 < n) (hq1 : 1 ≤ q) (hnr : n * r ^ 2 = q)
    (hlow : q ≤ R) (hup : R ≤ K * q) (hlogM : Real.log M ≤ κ * R + 1) :
    Ko * ((C₂ * r) ^ 2 + (1 + g ^ 2) * (1 + Real.log M) / n + (1 + g) * (r ^ 2 / 2) + r ^ 2) ≤
      Ko * (C₂ ^ 2 + (1 + g ^ 2) * (2 + κ * |K|) + (1 + g) + 1) * r ^ 2 := by
  have hK1 : 1 ≤ K := by
    have h1 : q ≤ K * q := hlow.trans hup
    by_contra h2
    have h3 : K * q < 1 * q := mul_lt_mul_of_pos_right (not_le.1 h2) (by linarith)
    linarith
  rw [abs_of_pos (by linarith : (0 : ℝ) < K)]
  have hlogM' : 1 + Real.log M ≤ (2 + κ * K) * (n * r ^ 2) := by
    have h1 : κ * R ≤ κ * (K * q) := mul_le_mul_of_nonneg_left hup hκ0
    rw [hnr]
    have h2 : (2 + κ * K) * q = 2 * q + κ * (K * q) := by ring
    linarith
  have hfrac : (1 + Real.log M) / n ≤ (2 + κ * K) * r ^ 2 := by
    rw [div_le_iff₀ hn0]
    linarith
  have hterm : (1 + g ^ 2) * (1 + Real.log M) / n ≤
      (1 + g ^ 2) * ((2 + κ * K) * r ^ 2) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hfrac (by positivity)
  have hδr : (1 + g) * (r ^ 2 / 2) ≤ (1 + g) * r ^ 2 :=
    mul_le_mul_of_nonneg_left (by linarith [sq_nonneg r]) (by positivity)
  calc Ko * ((C₂ * r) ^ 2 + (1 + g ^ 2) * (1 + Real.log M) / n + (1 + g) * (r ^ 2 / 2) + r ^ 2)
      ≤ Ko * ((C₂ ^ 2 + (1 + g ^ 2) * (2 + κ * K) + (1 + g) + 1) * r ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ hKo.le
        have h1 : (C₂ ^ 2 + (1 + g ^ 2) * (2 + κ * K) + (1 + g) + 1) * r ^ 2 =
            (C₂ * r) ^ 2 + (1 + g ^ 2) * ((2 + κ * K) * r ^ 2) + (1 + g) * r ^ 2 + r ^ 2 := by
          ring
        linarith
    _ = _ := by ring

private lemma regression_final_arith' {Ko C₂ κ K r q R n : ℝ} {γ : ℝ≥0} {M : ℕ} (hKo : 0 < Ko)
    (hκ0 : 0 ≤ κ) (hn0 : 0 < n) (hq1 : 1 ≤ q) (hnr : n * r ^ 2 = q) (hlow : q ≤ R)
    (hup : R ≤ K * q) (hlogM : Real.log M ≤ κ * R + 1) :
    Ko * ((C₂ * r) ^ 2 + (1 + ((γ ^ 2 : ℝ≥0) : ℝ)) * (1 + Real.log M) / n +
        (1 + Real.sqrt ((γ ^ 2 : ℝ≥0) : ℝ)) * (r ^ 2 / 2) + r ^ 2) ≤
      Ko * (C₂ ^ 2 + (1 + (γ : ℝ) ^ 2) * (2 + κ * |K|) + (1 + γ) + 1) * r ^ 2 := by
  have hγ : ((γ ^ 2 : ℝ≥0) : ℝ) = (γ : ℝ) ^ 2 := by push_cast; ring
  rw [hγ, Real.sqrt_sq γ.coe_nonneg]
  exact regression_final_arith hKo hκ0 γ.coe_nonneg hn0 hq1 hnr hlow hup hlogM

/-- Theorem 3.4 (optimal regression) for the network class `𝓕^{N,L} = 𝓕_{D,1}(AN, AL, 1)` of any
constants `A ≥ 1` and `C₁` satisfying the approximation bound of Theorem 3.1,
`sup_{f ∈ 𝓗₁^s([0,1]^D)} inf_{φ ∈ 𝓕^{N,L}} ‖f - φ‖_∞ ≤ C₁ ε_{N,L}` for all `N ≥ 2`, `L ≥ 1`.
For every noise level `γ` and every balance constant `K` there is `C` such that the conclusion
of `regression` holds for `𝓖_n = clip ∘ 𝓕^{N,L}`. -/
theorem regression_of_approxError (s : ℝ) (hs : 0 < s) (D : ℕ) (hD : 1 ≤ D) (A : ℕ)
    (hA : 0 < A) (C₁ : ℝ)
    (happrox : ∀ N L : ℕ, 2 ≤ N → 1 ≤ L →
      approxError (holderClass s 1 (0 : Fin D → ℝ) 1) (netFns D (A * N) (A * L) 1) ≤
        ENNReal.ofReal (C₁ * approxRate s D N L))
    (γ : ℝ≥0) (K : ℝ) :
    ∃ C : ℝ, ∀ (n N L : ℕ), 1 ≤ n → 2 ≤ N → 1 ≤ L →
      (n : ℝ) ^ ((D : ℝ) / (2 * s + D)) ≤ (N : ℝ) ^ 2 * (L : ℝ) ^ 2 * Real.log N →
      (N : ℝ) ^ 2 * (L : ℝ) ^ 2 * Real.log N ≤ K * (n : ℝ) ^ ((D : ℝ) / (2 * s + D)) →
      ∀ (P : Measure (Fin D → ℝ)) [IsProbabilityMeasure P], P (unitCube D)ᶜ = 0 →
      ∀ f₀ ∈ holderClass s 1 (0 : Fin D → ℝ) 1,
      ∀ (fhat : Sample D n → (Fin D → ℝ) → ℝ), (∀ ω, fhat ω ∈ clippedNetFns D (A * N) (A * L)) →
        (∀ᵐ ω ∂sampleLaw P (gaussianReal 0 (γ ^ 2)) n,
          ∀ g ∈ clippedNetFns D (A * N) (A * L),
            empRisk f₀ (fhat ω) ω ≤ empRisk f₀ g ω + regRate s D n ^ 2) →
        ∃ U : Sample D n → ℝ≥0∞, Measurable U ∧
          (∀ᵐ ω ∂sampleLaw P (gaussianReal 0 (γ ^ 2)) n, l2DistSq P (fhat ω) f₀ ≤ U ω) ∧
          ∫⁻ ω, U ω ∂sampleLaw P (gaussianReal 0 (γ ^ 2)) n ≤
            ENNReal.ofReal (C * regRate s D n ^ 2) := by
  obtain ⟨Ko, hKo, horacle⟩ := oracleInequality
  obtain ⟨c, hc, hent⟩ := netFns_metricEntropy_le D hD
  set C₂ : ℝ := |C₁| + 1 with hC₂
  set κ : ℝ := c * ((A : ℝ) ^ 4 * (2 * A + 1) + (A : ℝ) ^ 3 * (2 + 14 * s / D)) with hκ
  refine ⟨Ko * (C₂ ^ 2 + (1 + (γ : ℝ) ^ 2) * (2 + κ * |K|) + (1 + γ) + 1), ?_⟩
  intro n N L hn hN hL hlow hup P _ hP f₀ hf₀ fhat hfhat herm
  set r : ℝ := regRate s D n with hr
  have hr0 : 0 < r := regRate_pos hn
  have hr1 : r ≤ 1 := regRate_le_one hs hn
  -- the extension of `f₀` off the cube
  set f₁ : (Fin D → ℝ) → ℝ := fun x ↦ f₀ (cubeProj x) with hf₁
  obtain ⟨hf₁eq, hf₁meas, hf₁bd⟩ := cubeExt_props hf₀
  -- the approximant, the cover, and the oracle inequality
  obtain ⟨g₀, hg₀G, hg₀d⟩ := exists_clipped_approx (f₁ := f₁) hf₀ hf₁eq
    (approxError_lt_of_rate (happrox N L hN hL) (approxRate_pos s D hN hL).le
      (approxRate_le_regRate hs hD hn hlow) hr0)
  obtain ⟨M, hM, hlogM⟩ := exists_cover_clipped hs hD hA hN hL hn hc hent hlow
  obtain ⟨U, hUm, hUae, hUint⟩ := horacle D n hn P hP (gaussianReal 0 (γ ^ 2)) (γ ^ 2)
    (hasSubgaussianMGF_gaussianReal' γ) (clippedNetFns D (A * N) (A * L))
    (fun g hg ↦ measurable_of_mem_clipped hg)
    (fun g hg x _ ↦ abs_le_one_of_mem_clipped hg x) f₁ hf₁meas hf₁bd (r ^ 2 / 2) (by positivity)
    (by nlinarith) M hM (C₂ * r) g₀ hg₀G hg₀d (r ^ 2) (sq_nonneg r) fhat hfhat
    (herm_cubeExt hP hf₁eq herm)
  refine ⟨U, hUm, ?_, hUint.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · filter_upwards [hUae] with ω h
    rwa [l2DistSq_congr hP hf₁eq]
  exact regression_final_arith' hKo (by positivity) (by exact_mod_cast hn)
    (one_le_balance hs hn) (mul_regRate_sq hs hn) hlow hup hlogM

/-- Theorem 3.4 (optimal regression). There is `A`, depending only on `s` and `D`, such that
for every noise level `γ` and every balance constant `K` there is `C` with the following
property. Let `n ≥ 1`, and let `N ≥ 2`, `L ≥ 1` satisfy the balance condition
`n^{D/(2s+D)} ≤ N² L² log N ≤ K n^{D/(2s+D)}`. For every design distribution `P` on `[0,1]^D`,
every `f₀ ∈ 𝓗^s_1([0,1]^D)`, and every `f̂` with values in `𝓖_n = clip ∘ 𝓕_{D,1}(AN, AL, 1)`
that is an `r_n²`-approximate empirical risk minimizer over `𝓖_n` almost surely,
`E ‖f̂ - f₀‖²_{L₂(P)} ≤ C r_n²`.

No measurability of `f̂` is assumed: the expectation is bounded through a measurable majorant
`U` of `‖f̂ - f₀‖²_{L₂(P)}`, which gives the usual expectation bound whenever `f̂` is
measurable.

The proof takes `A` from Theorem 3.1; `regression_of_approxError` states the result for any
constants `A`, `C₁` satisfying the approximation bound of Theorem 3.1. -/
theorem regression (s : ℝ) (hs : 0 < s) (D : ℕ) (hD : 1 ≤ D) :
    ∃ A : ℕ, 0 < A ∧ ∀ (γ : ℝ≥0) (K : ℝ), ∃ C : ℝ, ∀ (n N L : ℕ), 1 ≤ n → 2 ≤ N → 1 ≤ L →
      (n : ℝ) ^ ((D : ℝ) / (2 * s + D)) ≤ (N : ℝ) ^ 2 * (L : ℝ) ^ 2 * Real.log N →
      (N : ℝ) ^ 2 * (L : ℝ) ^ 2 * Real.log N ≤ K * (n : ℝ) ^ ((D : ℝ) / (2 * s + D)) →
      ∀ (P : Measure (Fin D → ℝ)) [IsProbabilityMeasure P], P (unitCube D)ᶜ = 0 →
      ∀ f₀ ∈ holderClass s 1 (0 : Fin D → ℝ) 1,
      ∀ (fhat : Sample D n → (Fin D → ℝ) → ℝ), (∀ ω, fhat ω ∈ clippedNetFns D (A * N) (A * L)) →
        (∀ᵐ ω ∂sampleLaw P (gaussianReal 0 (γ ^ 2)) n,
          ∀ g ∈ clippedNetFns D (A * N) (A * L),
            empRisk f₀ (fhat ω) ω ≤ empRisk f₀ g ω + regRate s D n ^ 2) →
        ∃ U : Sample D n → ℝ≥0∞, Measurable U ∧
          (∀ᵐ ω ∂sampleLaw P (gaussianReal 0 (γ ^ 2)) n, l2DistSq P (fhat ω) f₀ ≤ U ω) ∧
          ∫⁻ ω, U ω ∂sampleLaw P (gaussianReal 0 (γ ^ 2)) n ≤
            ENNReal.ofReal (C * regRate s D n ^ 2) := by
  obtain ⟨A, C₁, hA, -, happrox⟩ := approximation s hs D hD
  exact ⟨A, hA, regression_of_approxError s hs D hD A hA C₁
    (fun N L hN hL ↦ approxError_netFns_le (happrox N L hN hL))⟩

end Papers.arxiv_2610_22693
