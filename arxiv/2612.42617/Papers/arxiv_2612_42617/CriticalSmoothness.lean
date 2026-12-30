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

public import Papers.arxiv_2612_42617.SpectralBiasRotation
public import Papers.arxiv_2612_42617.InstanceSource
public import Papers.arxiv_2612_42617.NoiselessMeasurement
public import Papers.arxiv_2612_42617.PolynomialInstanceSumCount
public import Papers.arxiv_2612_42617.ExponentialInstanceSumCount
public import Papers.arxiv_2612_42617.GaussianDecayInstanceCount
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Critical smoothness of a signal with a two-sided source profile (Lemma B.1)

Coordinates refer to one orthonormal eigenbasis in which the two-sided
condition holds. The source ball itself allows any such diagonalization.
-/

@[expose] public section

open Filter Matrix
open scoped Topology

namespace Papers.arxiv_2612_42617

variable {p : ℕ}

/-- Squared norm of the unique source witness for a positive spectrum. -/
noncomputable def sourceRadiusSq (d : Fin p → ℝ) (θ : Feature p) (s : ℝ) : ℝ :=
  ∑ i, (θ i)^2 / (d i)^(s - 1)

theorem sourceRadiusSq_diagonalSource (d : Fin p → ℝ) (hd : ∀ i, 0 < d i)
    (w : Feature p) (s : ℝ) :
    sourceRadiusSq d (diagonalSource d s w) s = ‖w‖^2 := by
  rw [sourceRadiusSq, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : (d i ^ ((s-1)/2)) ^ 2 = d i ^ (s-1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hd i).le]
    norm_num
  simp only [diagonalSource, WithLp.ofLp_toLp, mul_pow, he]
  exact mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos (hd i) _).ne'

/-- A change of eigenbasis only mixes coordinates with the same eigenvalue. -/
private theorem reweight_same_covariance (d e : Fin p → ℝ) (U V : Covariance p)
    (hU : U * Uᵀ = 1) (hV : V * Vᵀ = 1)
    (h : U * diagonal d * Uᵀ = V * diagonal e * Vᵀ) (f : ℝ → ℝ) :
    U * diagonal (f ∘ d) * Uᵀ = V * diagonal (f ∘ e) * Vᵀ := by
  have hu : Uᵀ*U = 1 := mul_eq_one_comm.mp hU
  have hv : Vᵀ*V = 1 := mul_eq_one_comm.mp hV
  have hx : diagonal d * (Uᵀ * V) = (Uᵀ * V) * diagonal e := by
    calc
      _ = Uᵀ * (U * diagonal d * Uᵀ) * V := by
        simp only [← Matrix.mul_assoc, hu, Matrix.one_mul]
      _ = _ := by rw [h]; simp only [Matrix.mul_assoc, hv, Matrix.mul_one]
  have hy : diagonal (f ∘ d) * (Uᵀ * V) = (Uᵀ * V) * diagonal (f ∘ e) := by
    ext i j
    have he := congrArg (fun M : Covariance p => M i j) hx
    simp only [diagonal_mul, mul_diagonal, Function.comp_apply] at he ⊢
    by_cases hz : (Uᵀ * V) i j = 0
    · simp [hz]
    · rw [mul_comm ((Uᵀ * V) i j)] at he
      rw [mul_right_cancel₀ hz he, mul_comm]
  calc
    _ = U * (diagonal (f ∘ d) * (Uᵀ * V)) * Vᵀ := by
      simp only [Matrix.mul_assoc, hV, Matrix.mul_one]
    _ = _ := by rw [hy]; simp only [← Matrix.mul_assoc, hU, Matrix.one_mul]

private theorem sourceRadiusSq_as_quadratic (d : Fin p → ℝ) (θ : Feature p)
    (U : Covariance p) (hU : U * Uᵀ = 1) (s : ℝ) :
    sourceRadiusSq d θ s =
      quadraticLoss (U * diagonal ((fun x : ℝ => (x^(s-1))⁻¹) ∘ d) * Uᵀ) (rotateFeature U θ) := by
  rw [quadraticLoss_orthogonal U hU]
  simp only [sourceRadiusSq, quadraticLoss, dotProduct, mulVec_diagonal, Function.comp_apply]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The weighted sum characterizes a coefficient supported on the positive spectrum.
The source witness may use another eigenbasis or ordering. -/
theorem inOrientedSourceBall_iff_sourceRadiusSq_of_supported {S : Set (Fin p → ℝ)}
    {d : Fin p → ℝ} (hdS : d ∈ S) (hd : ∀ i, 0 ≤ d i) (θ : Feature p)
    (hsupp : ∀ i, d i = 0 → θ i = 0)
    (U : Covariance p) (hU : U * Uᵀ = 1) (s : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    InOrientedSourceBall S s R (U * diagonal d * Uᵀ) (rotateFeature U θ) ↔
      sourceRadiusSq d θ s ≤ R^2 := by
  constructor
  · rintro ⟨e, _, he, V, w, hV, hw, hD, hθ⟩
    rw [sourceRadiusSq_as_quadratic d θ U hU, reweight_same_covariance d e U V hU hV hD,
      hθ, ← sourceRadiusSq_as_quadratic e _ V hV]
    refine le_trans ?_ (pow_le_pow_left₀ (norm_nonneg w) hw 2)
    rw [sourceRadiusSq, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_le_sum fun i _ => ?_
    have heq : (e i ^ ((s-1)/2)) ^ 2 = e i ^ (s-1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (he i)]
      norm_num
    simp only [diagonalSource, WithLp.ofLp_toLp, mul_pow, heq]
    by_cases hz : e i ^ (s-1) = 0
    · simpa [hz] using sq_nonneg (w i)
    · exact (mul_div_cancel_left₀ _ hz).le
  · intro h
    let w : Feature p := WithLp.toLp 2 (fun i => θ i / d i ^ ((s-1)/2))
    have hw : diagonalSource d s w = θ := by
      ext i
      by_cases hz : d i = 0
      · simp [diagonalSource, w, hsupp i hz]
      exact mul_div_cancel₀ _ (Real.rpow_pos_of_pos (lt_of_le_of_ne (hd i) (Ne.symm hz)) _).ne'
    refine ⟨d, hdS, hd, U, w, hU, ?_, rfl, by rw [hw]⟩
    apply le_of_sq_le_sq _ hR
    refine le_trans (le_of_eq ?_) h
    rw [sourceRadiusSq, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (θ i / d i ^ ((s-1)/2))^2 = _
    rw [div_pow, ← Real.rpow_natCast (d i ^ _), ← Real.rpow_mul (hd i)]
    norm_num

/-- On a positive spectrum every coefficient is supported. -/
theorem inOrientedSourceBall_iff_sourceRadiusSq {S : Set (Fin p → ℝ)}
    {d : Fin p → ℝ} (hdS : d ∈ S) (hd : ∀ i, 0 < d i) (θ : Feature p)
    (U : Covariance p) (hU : U * Uᵀ = 1) (s : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    InOrientedSourceBall S s R (U * diagonal d * Uᵀ) (rotateFeature U θ) ↔
      sourceRadiusSq d θ s ≤ R^2 :=
  inOrientedSourceBall_iff_sourceRadiusSq_of_supported hdS (fun i => (hd i).le)
    θ (fun i hz => ((hd i).ne' hz).elim) U hU s hR

/-- The three decay families of Lemma B.1, with constants uniform in n. -/
def HasCriticalSmoothnessSpectrum {dim : ℕ → ℕ} (d : (n : ℕ) → Fin (dim n) → ℝ) : Prop :=
  (∃ a L U : ℝ, 1 < a ∧ 0 < L ∧ L ≤ U ∧ ∀ n, HasPolynomialSpectrum (d n) a L U) ∨
  (∃ η L U : ℝ, 0 < η ∧ 0 < L ∧ L ≤ U ∧ ∀ n, HasExponentialSpectrum (d n) η L U) ∨
  (∃ η L U : ℝ, 0 < η ∧ 0 < L ∧ L ≤ U ∧ ∀ n, HasGaussianDecaySpectrum (d n) η L U)

/-- A power envelope and inclusive ranks comparable to the one-based indices.
These are the only spectral estimates used in the radius comparison. -/
structure SourceSpectrumBounds (d : Fin p → ℝ) (a M l u : ℝ) : Prop where
  pos : ∀ i, 0 < d i
  decay : ∀ i, d i ≤ M * ((i.val+1:ℕ):ℝ)^(-a)
  rank : ∀ i, l * ((i.val+1:ℕ):ℝ) ≤ eigenvalueCountAt d (d i) ∧
    (eigenvalueCountAt d (d i):ℝ) ≤ u * ((i.val+1:ℕ):ℝ)

private theorem exponential_inv_envelope {η U x : ℝ} (hη : 0 < η) (hU : 0 < U)
    (hx : 0 < x) : U * Real.exp (-η * x) ≤ U/η * x^(-(1:ℝ)) := by
  have h : η*x ≤ Real.exp (η*x) := by linarith [Real.add_one_le_exp (η*x)]
  rw [neg_mul, Real.exp_neg, Real.rpow_neg_one, div_mul_eq_mul_div,
    div_eq_mul_inv, mul_assoc]
  rw [mul_comm x⁻¹, ← mul_inv]
  have hinv := one_div_le_one_div_of_le (mul_pos hη hx) h
  simp only [one_div] at hinv
  exact mul_le_mul_of_nonneg_left hinv hU.le

theorem HasCriticalSmoothnessSpectrum.bounds {dim : ℕ → ℕ}
    {d : (n : ℕ) → Fin (dim n) → ℝ} (h : HasCriticalSmoothnessSpectrum d) :
    ∃ a M l u : ℝ, 0 < a ∧ 0 < M ∧ 0 < l ∧ 0 < u ∧
      ∀ n, SourceSpectrumBounds (d n) a M l u := by
  rcases h with ⟨a,L,U,ha,hL,hLU,h⟩ | ⟨η,L,U,hη,hL,hLU,h⟩ | ⟨η,L,U,hη,hL,hLU,h⟩
  · have ha' := zero_lt_one.trans ha
    obtain ⟨l,u,hl,hu,hr⟩ := polynomial_count_at_eigenvalue_bounds ha' hL hLU
    refine ⟨a,U,l,u,ha',hL.trans_le hLU,hl,hu,fun n =>
      ⟨?_, fun i => (h n i).2, hr _ (h n)⟩⟩
    exact fun i => (mul_pos hL (Real.rpow_pos_of_pos (by positivity) _)).trans_le (h n i).1
  · obtain ⟨l,u,hl,hu,hr⟩ := exponential_count_at_eigenvalue_bounds hη hL hLU
    have hU := hL.trans_le hLU
    refine ⟨1,U/η,l,u,zero_lt_one,div_pos hU hη,hl,hu,fun n => ⟨?_, ?_, hr _ (h n)⟩⟩
    · exact fun i => (mul_pos hL (Real.exp_pos _)).trans_le (h n i).1
    · exact fun i => (h n i).2.trans (exponential_inv_envelope hη hU (by positivity))
  · obtain ⟨l,u,hl,hu,hr⟩ := gaussianDecay_count_at_eigenvalue_bounds hη hL hLU
    have hU := hL.trans_le hLU
    refine ⟨1,U/η,l,u,zero_lt_one,div_pos hU hη,hl,hu,fun n => ⟨?_, ?_, hr _ (h n)⟩⟩
    · exact fun i => (mul_pos hL (Real.exp_pos _)).trans_le (h n i).1
    · intro i
      let j : ℝ := ((i.val+1:ℕ):ℝ)
      have hj : 1 ≤ j := by dsimp [j]; exact_mod_cast Nat.succ_pos i.val
      refine (h n i).2.trans (le_trans ?_ (exponential_inv_envelope hη hU
        (zero_lt_one.trans_le hj)))
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left (show j ≤ j^2 by nlinarith) (by linarith))) hU.le

/-- Cancelling the source scale gives a coordinate bound valid on either
side of the critical exponent, including equality. -/
private theorem sourceRadius_term {d : Fin p → ℝ} {θ : Feature p} {ν ℓ H : ℝ}
    (s : ℝ) (i : Fin p) (hd : 0 < d i)
    (hlo : ℓ * d i ^ ν / eigenvalueCountAt d (d i) ≤ d i * (θ i) ^ 2)
    (hhi : d i * (θ i) ^ 2 ≤ H * d i ^ ν / eigenvalueCountAt d (d i)) :
    ℓ * d i ^ (ν-s) / eigenvalueCountAt d (d i) ≤ (θ i)^2 / d i ^ (s-1) ∧
    (θ i)^2 / d i ^ (s-1) ≤ H * d i ^ (ν-s) / eigenvalueCountAt d (d i) := by
  have hpow : d i ^ s = d i * d i ^ (s-1) := by
    rw [mul_comm, ← Real.rpow_add_one hd.ne', sub_add_cancel]
  have ht : (θ i)^2 / d i ^ (s-1) = d i * (θ i)^2 / d i ^ s := by
    rw [hpow, mul_div_mul_left _ _ hd.ne']
  have he (K : ℝ) : K * d i ^ (ν-s) / eigenvalueCountAt d (d i) =
      K * d i ^ ν / eigenvalueCountAt d (d i) / d i ^ s := by
    rw [Real.rpow_sub hd]
    ring
  rw [ht, he, he]
  exact ⟨div_le_div_of_nonneg_right hlo (Real.rpow_nonneg hd.le _),
    div_le_div_of_nonneg_right hhi (Real.rpow_nonneg hd.le _)⟩

/-- Below the critical exponent, the upper energy bound alone gives a uniform
bound on the squared radius, with no norm assumption on the signal. -/
theorem sourceRadiusSq_bounded {a M l u ν s H : ℝ} (ha : 0 < a) (hM : 0 < M)
    (hl : 0 < l) (hH : 0 ≤ H) (hs : s < ν) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℕ} (d : Fin p → ℝ) (θ : Feature p),
      SourceSpectrumBounds d a M l u →
      (∀ i, d i * (θ i)^2 ≤ H * d i ^ ν / eigenvalueCountAt d (d i)) →
      sourceRadiusSq d θ s ≤ C := by
  let e := -a*(ν-s)-1
  let w (j : ℕ) := ((j+1:ℕ):ℝ)^e
  let K := H*M^(ν-s)/l
  have he : e < -1 := by dsimp [e]; nlinarith [mul_pos ha (sub_pos.mpr hs)]
  have hw : Summable w := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr he)
  have hw0 (j : ℕ) : 0 ≤ w j := by dsimp [w]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨K * ∑' j, w j, mul_nonneg hK (tsum_nonneg hw0), ?_⟩
  intro p d θ hd hθ
  have hterm (i : Fin p) : (θ i)^2 / d i ^ (s-1) ≤ K * w i.val := by
    let j : ℝ := ((i.val+1:ℕ):ℝ)
    have hj : 0 < j := by dsimp [j]; positivity
    have hz : 0 * d i ^ ν / eigenvalueCountAt d (d i) ≤ d i * (θ i)^2 := by
      simpa using mul_nonneg (hd.pos i).le (sq_nonneg (θ i))
    calc
      _ ≤ H * d i ^ (ν-s) / eigenvalueCountAt d (d i) :=
        (sourceRadius_term (θ := θ) s i (hd.pos i) hz (hθ i)).2
      _ ≤ H * (M * j^(-a))^(ν-s) / (l*j) := by
        apply div_le_div₀ (by positivity) _ (mul_pos hl hj) (hd.rank i).1
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (hd.pos i).le (hd.decay i) (sub_nonneg.mpr hs.le)) hH
      _ = K * w i.val := by
        change _ = (H*M^(ν-s)/l)*j^(-a*(ν-s)-1)
        rw [Real.mul_rpow hM.le (Real.rpow_nonneg hj.le _), ← Real.rpow_mul hj.le,
          Real.rpow_sub_one hj.ne']
        ring
  calc
    _ ≤ ∑ i, K * w i.val := Finset.sum_le_sum fun i _ => hterm i
    _ = K * ∑ j ∈ Finset.range p, w j := by rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range w]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hw.sum_le_tsum _ fun j _ => hw0 j) hK

/-- At and above the critical exponent the squared radius grows at least
logarithmically in the dimension, uniformly in the spectrum. -/
theorem sourceRadiusSq_log_lower {d : Fin p → ℝ} {θ : Feature p} {a M l u ν s ℓ H B : ℝ}
    (ha : 0 < a) (hM : 0 < M) (hu : 0 < u) (hs : ν ≤ s)
    (hd : SourceSpectrumBounds d a M l u) (hθ : TwoSidedInstanceSource d θ ν ℓ H B) :
    (ℓ * M^(ν-s) / u) * Real.log ((p+1:ℕ):ℝ) ≤ sourceRadiusSq d θ s := by
  let w (j : ℕ) := ((j+1:ℕ):ℝ)⁻¹
  let K := ℓ * M^(ν-s) / u
  have hℓ := hθ.positiveLower
  have hh : Real.log ((p+1:ℕ):ℝ) ≤ ∑ j ∈ Finset.range p, w j := by
    simpa only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, w] using
      log_add_one_le_harmonic p
  calc
    _ ≤ K * ∑ j ∈ Finset.range p, w j := mul_le_mul_of_nonneg_left hh (by unfold K; positivity)
    _ = ∑ i : Fin p, K * w i.val := by rw [← Fin.sum_univ_eq_sum_range w, Finset.mul_sum]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i _ => ?_
      let j : ℝ := ((i.val+1:ℕ):ℝ)
      have hj : 1 ≤ j := by dsimp [j]; exact_mod_cast Nat.succ_pos i.val
      have hdi : d i ≤ M := (hd.decay i).trans (mul_le_of_le_one_right hM.le
        (Real.rpow_le_one_of_one_le_of_nonpos hj (neg_nonpos.mpr ha.le)))
      have hF : 0 < (eigenvalueCountAt d (d i):ℝ) := Nat.cast_pos.mpr <| Finset.card_pos.mpr
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
      obtain ⟨hlo,hhi⟩ := hθ.energy i (hd.pos i)
      calc
        K * w i.val = ℓ * M^(ν-s) / (u*j) := by dsimp [K,w,j]; ring
        _ ≤ ℓ * d i ^ (ν-s) / eigenvalueCountAt d (d i) := by
          have hi := hd.pos i
          apply div_le_div₀ (by positivity) _ hF (hd.rank i).2
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (hd.pos i) hdi (sub_nonpos.mpr hs)) hℓ.le
        _ ≤ _ := (sourceRadius_term (θ := θ) s i (hd.pos i) hlo hhi).1

/-- Lemma B.1. Below the critical exponent one radius works for every sample
size. At and above it, every fixed ball eventually excludes the signal.
Only the lower aspect bound is needed, and only for eventual exclusion. -/
theorem criticalSmoothness {dim : ℕ → ℕ} {d : (n : ℕ) → Fin (dim n) → ℝ}
    {θ : (n : ℕ) → Feature (dim n)} {ν ℓ H B φlo : ℝ}
    (hφ : 0 < φlo) (hp : ∀ᶠ n : ℕ in atTop, φlo ≤ (dim n : ℝ) / n)
    (hf : HasCriticalSmoothnessSpectrum d)
    (ht : ∀ n, TwoSidedInstanceSource (d n) (θ n) ν ℓ H B) :
    (∀ s : ℝ, 1 ≤ s → s < ν → ∃ R : ℝ, 0 < R ∧ ∀ n, ∀ U : Covariance (dim n),
       U * Uᵀ = 1 → InOrientedSourceBall {d n} s R
         (U * diagonal (d n) * Uᵀ) (rotateFeature U (θ n))) ∧
    (∀ s : ℝ, ν ≤ s → ∀ R : ℝ, 0 < R → ∀ᶠ n in atTop, ∀ U : Covariance (dim n),
       U * Uᵀ = 1 → ¬ InOrientedSourceBall {d n} s R
         (U * diagonal (d n) * Uᵀ) (rotateFeature U (θ n))) := by
  obtain ⟨a,M,l,u,ha,hM,hl,hu,hb⟩ := hf.bounds
  have hℓ := (ht 0).positiveLower
  have hH := hℓ.le.trans (ht 0).ordered
  constructor
  · intro s _ hs
    obtain ⟨C,hC,hbound⟩ := sourceRadiusSq_bounded (u := u) ha hM hl hH hs
    refine ⟨Real.sqrt C + 1, by positivity, ?_⟩
    intro n U hU
    apply (inOrientedSourceBall_iff_sourceRadiusSq (S := {d n}) (d := d n)
      (by simp) (hb n).pos (θ n) U hU s (by positivity : 0 ≤ Real.sqrt C + 1)).mpr
    apply (hbound _ _ (hb n) (fun i => ((ht n).energy i ((hb n).pos i)).2)).trans
    nlinarith [Real.sq_sqrt hC, Real.sqrt_nonneg C]
  · intro s hs R hR
    have hdim : Tendsto (fun n : ℕ => ((dim n + 1 : ℕ) : ℝ)) atTop atTop := by
      apply tendsto_atTop_mono' atTop _ ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hφ)
      filter_upwards [hp, eventually_gt_atTop (0:ℕ)] with n h hn
      have he := (le_div_iff₀ (by exact_mod_cast hn : 0 < (n : ℝ))).mp h
      exact he.trans (by simp)
    have hlog := (Real.tendsto_log_atTop.comp hdim).const_mul_atTop
      (show 0 < ℓ * M^(ν-s) / u by positivity)
    filter_upwards [hlog.eventually (eventually_gt_atTop (R^2))] with n hn
    intro U hU hmem
    have he := (inOrientedSourceBall_iff_sourceRadiusSq (S := {d n}) (d := d n)
      (by simp) (hb n).pos (θ n) U hU s hR.le).mp hmem
    exact (not_lt_of_ge ((sourceRadiusSq_log_lower ha hM hu hs (hb n) (ht n)).trans he)) hn

/-- Squared norm of the projection onto the covariance range. Null coordinates
of the signal are unrestricted, including for a singular finite rank model. -/
theorem projectedSignal_norm_sq {d : Fin p → ℝ} (hd : ∀ i, 0 ≤ d i) (θ : Feature p)
    (U : Covariance p) (hU : U * Uᵀ = 1) :
    ‖noiselessCoefficient (U * diagonal d * Uᵀ) (rotateFeature U θ)‖^2 =
      ∑ i ∈ Finset.univ.filter (fun i => 0 < d i), (θ i)^2 := by
  let D := U * diagonal d * Uᵀ
  let b : Feature p := WithLp.toLp 2 (fun i => if 0 < d i then θ i else 0)
  have hD : D.PosSemidef := by
    simpa only [D, conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_diagonal_iff.mpr hd).mul_mul_conjTranspose_same U
  have hrot (v : Feature p) : D *ᵥ (rotateFeature U v).ofLp =
      U *ᵥ (diagonal d *ᵥ v.ofLp) := by
    simp only [D, rotateFeature, WithLp.ofLp_toLp, mulVec_mulVec, Matrix.mul_assoc,
      mul_eq_one_comm.mp hU, Matrix.mul_one]
  have hp : noiselessCoefficient D (rotateFeature U θ) = rotateFeature U b := by
    apply Submodule.eq_starProjection_of_mem_orthogonal
    · let w : Feature p := WithLp.toLp 2 (fun i => θ i / d i)
      refine ⟨rotateFeature U w, ?_⟩
      apply WithLp.ofLp_injective
      change D *ᵥ (rotateFeature U w).ofLp = U *ᵥ b.ofLp
      rw [hrot]
      congr 1
      funext i
      simp only [mulVec_diagonal, w, b]
      rcases (hd i).eq_or_lt with hi | hi
      · simp [← hi]
      · simp [hi, mul_div_cancel₀ _ hi.ne']
    · rw [(Matrix.isSymmetric_toEuclideanLin_iff.mpr hD.isHermitian).orthogonal_range]
      apply LinearMap.mem_ker.mpr
      apply WithLp.ofLp_injective
      change D *ᵥ (rotateFeature U θ - rotateFeature U b).ofLp = 0
      rw [WithLp.ofLp_sub, mulVec_sub, hrot, hrot, sub_eq_zero]
      congr 1
      funext i
      rcases (hd i).eq_or_lt with hi | hi
      · simp [mulVec_diagonal, ← hi]
      · simp [mulVec_diagonal, b, hi]
  have hone (v : Feature p) : quadraticLoss 1 v = ‖v‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [quadraticLoss, dotProduct, sq]
  have hnorm := quadraticLoss_orthogonal U hU 1 b
  rw [Matrix.mul_one, hU, hone, hone] at hnorm
  rw [hp, hnorm, EuclideanSpace.real_norm_sq_eq, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : 0 < d i <;> simp [b, hi]

/-- On a positive eigenvalue, the library's energy bounds are equivalent
to the coordinate bounds in the paper's two-sided source condition. -/
theorem sourceEnergy_iff_coordinates {d : Fin p → ℝ} (θ : Feature p) (ν ℓ H : ℝ)
    (i : Fin p) (hi : 0 < d i) :
    (ℓ * d i ^ ν / eigenvalueCountAt d (d i) ≤ d i * (θ i)^2 ∧
      d i * (θ i)^2 ≤ H * d i ^ ν / eigenvalueCountAt d (d i)) ↔
    (ℓ * d i ^ (ν-1) / eigenvalueCountAt d (d i) ≤ (θ i)^2 ∧
      (θ i)^2 ≤ H * d i ^ (ν-1) / eigenvalueCountAt d (d i)) := by
  have he (C : ℝ) : C * d i ^ ν / eigenvalueCountAt d (d i) =
      d i * (C * d i ^ (ν-1) / eigenvalueCountAt d (d i)) := by
    have hpow : d i ^ ν = d i ^ (ν-1) * d i := by rw [← Real.rpow_add_one hi.ne', sub_add_cancel]
    rw [hpow]
    ring
  rw [he ℓ, he H, mul_le_mul_iff_right₀ hi, mul_le_mul_iff_right₀ hi]

/-- The observation following Lemma B.1. The upper energy condition alone
bounds the projection uniformly over sample sizes and signals. For bounded
rank even a spectral gap is unnecessary. -/
theorem projectedSignal_norm_bounded {dim : ℕ → ℕ} {d : (n : ℕ) → Fin (dim n) → ℝ}
    {ν H : ℝ} (hν : 1 < ν) (hH : 0 ≤ H)
    (hf : HasCriticalSmoothnessSpectrum d ∨
      ∃ (M : ℝ) (K : ℕ), 0 < M ∧ ∀ n, (∀ i, 0 ≤ d n i ∧ d n i ≤ M) ∧
        (Finset.univ.filter fun i => 0 < d n i).card ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ∀ θ : Feature (dim n),
      (∀ i, 0 < d n i → (θ i)^2 ≤ H * d n i ^ (ν-1) / eigenvalueCountAt (d n) (d n i)) →
      ∀ U : Covariance (dim n), U * Uᵀ = 1 →
        ‖noiselessCoefficient (U * diagonal (d n) * Uᵀ) (rotateFeature U θ)‖ ≤ C := by
  rcases hf with h | ⟨M,K,hM,h⟩
  · obtain ⟨a,M,l,u,ha,hM,hl,_,hb⟩ := h.bounds
    obtain ⟨C,hC,hbound⟩ := sourceRadiusSq_bounded (u := u) ha hM hl hH hν
    refine ⟨Real.sqrt C, Real.sqrt_nonneg C, ?_⟩
    intro n θ hθ U hU
    apply (Real.le_sqrt (norm_nonneg _) hC).mpr
    rw [projectedSignal_norm_sq (fun i => ((hb n).pos i).le) θ U hU]
    have hp := (hb n).pos
    have he (i : Fin (dim n)) := ((sourceEnergy_iff_coordinates (d := d n) θ ν 0 H i
      (hp i)).mpr ⟨by simpa using sq_nonneg (θ i), hθ i (hp i)⟩).2
    simpa [sourceRadiusSq, hp] using hbound (d n) θ (hb n) he
  · let A := H * M^(ν-1)
    have hA : 0 ≤ A := by dsimp [A]; positivity
    refine ⟨Real.sqrt (K * A), Real.sqrt_nonneg _, ?_⟩
    intro n θ hθ U hU
    obtain ⟨hd,hK⟩ := h n
    apply (Real.le_sqrt (norm_nonneg _) (by positivity : 0 ≤ (K:ℝ) * A)).mpr
    rw [projectedSignal_norm_sq (fun i => (hd i).1) θ U hU]
    let T := Finset.univ.filter fun i => 0 < d n i
    calc
      _ ≤ ∑ _i ∈ T, A := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hpos := (Finset.mem_filter.mp hi).2
        have hF : 1 ≤ (eigenvalueCountAt (d n) (d n i):ℝ) := by
          exact_mod_cast (show 1 ≤ eigenvalueCountAt (d n) (d n i) from
            Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩)
        calc
          (θ i)^2 ≤ H * d n i ^ (ν-1) / eigenvalueCountAt (d n) (d n i) := hθ i hpos
          _ ≤ H * d n i ^ (ν-1) := div_le_self (by positivity) hF
          _ ≤ A := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hpos.le (hd i).2 (sub_nonneg.mpr hν.le)) hH
      _ = T.card * A := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hK) hA

end Papers.arxiv_2612_42617
