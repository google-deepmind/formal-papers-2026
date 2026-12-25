module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Explicit Density Bounds for a Single-Source Sandpile on the Infinite
Percolation Cluster", Hexagon 2612.02621v1 (2026),
https://hexagonmath.org/2612.02621v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/sandpile-density/tree/13010f88ea0f0efa326730246503d5b718a3c29c
-/

public import Papers.sandpile_density.PortClusterQuotient
public import Papers.sandpile_density.PortClusterPeierls

/-!
# Asymptotic expansion of cluster density and mean half-degree
-/

namespace Papers.sandpile_density

@[expose] public section

namespace Sandpile.ClusterExpansion

open Filter Topology Finset MeasureTheory Asymptotics

section EndToEnd

/-- Asymptotic expansion of `θ(p) = ℙ_p(|C₀| = ∞)` as `p ↑ 1`:
`θ(p) = 1 - q^(2d) - 2 d p q^(4d - 2) + O_d(q^(6d - 4))`. -/
theorem theta_expansion {d : ℕ} (hd : 2 ≤ d) :
    (fun p : ℝ => theta d p - thetaApprox d p) =O[𝓝[<] (1 : ℝ)]
      (fun p : ℝ => (1 - p) ^ (6 * d - 4)) := by
  obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.mp (largeFiniteEvent_isBigO hd)
  have hp : Tendsto (fun p : ℝ => p) (𝓝[<] (1 : ℝ)) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hp_pos : ∀ᶠ p in 𝓝[<] (1 : ℝ), (0 : ℝ) < p :=
    (tendsto_const_nhds (x := (0 : ℝ))).eventually_lt hp (by norm_num)
  refine Asymptotics.isBigO_iff.mpr ⟨c, ?_⟩
  filter_upwards [hp_pos, self_mem_nhdsWithin, hc] with p hp0 hp1 hcp
  have heq := thetaOf_eq (d := d) (by omega) (bernoulliPercolation_law hp0.le hp1.le) hp0.le hp1.le
  change ‖thetaOf d (bernoulliPercolation d p) - thetaApprox d p‖ ≤ _
  rw [heq, show thetaApprox d p - (bernoulliPercolation d p (LargeFiniteEvent d)).toReal -
    thetaApprox d p = -(bernoulliPercolation d p (LargeFiniteEvent d)).toReal by ring, norm_neg]
  exact hcp

/-- Supercriticality near `p = 1`: `θ(p) > 1/2 > 0` eventually as `p ↑ 1`. -/
theorem theta_eventually_pos {d : ℕ} (hd : 2 ≤ d) :
    ∀ᶠ p in 𝓝[<] (1 : ℝ), 0 < theta d p := by
  filter_upwards [theta_eventually_gt_half hd (theta_expansion hd)] with p hp
  linarith

/-- Asymptotic expansion of `θ(p) * m(p)` as `p ↑ 1`:
`θ(p) m(p) = d p - d p q^(4d - 2) + O_d(q^(6d - 4))`. -/
theorem theta_mul_m_expansion {d : ℕ} (hd : 2 ≤ d) :
    (fun p : ℝ => theta d p * meanHalfDeg d p - thetaMApprox d p) =O[𝓝[<] (1 : ℝ)]
      (fun p : ℝ => (1 - p) ^ (6 * d - 4)) := by
  obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.mp (largeFiniteEvent_isBigO hd)
  let C := max c 0
  have hp : Tendsto (fun p : ℝ => p) (𝓝[<] (1 : ℝ)) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hp_pos : ∀ᶠ p in 𝓝[<] (1 : ℝ), (0 : ℝ) < p :=
    (tendsto_const_nhds (x := (0 : ℝ))).eventually_lt hp (by norm_num)
  refine Asymptotics.isBigO_iff.mpr ⟨(d : ℝ) * C, ?_⟩
  filter_upwards [hp_pos, self_mem_nhdsWithin, theta_eventually_pos hd, hc] with p hp0 hp1 hθp hcp
  have hmul : theta d p * meanHalfDeg d p = thetaMulMOf d (bernoulliPercolation d p) := by
    unfold meanHalfDeg
    exact mul_div_cancel₀ _ hθp.ne'
  obtain ⟨heq, hnn, hle⟩ :=
    thetaMulMOf_eq (d := d) (by omega) (bernoulliPercolation_law hp0.le hp1.le) hp0.le hp1.le
  have hq0 : 0 ≤ (1 - p) ^ (6 * d - 4) := pow_nonneg (sub_pos.mpr hp1).le _
  rw [hmul, heq,
    show thetaMApprox d p - (1 / 2 : ℝ) * ∫ ω in LargeFiniteEvent d, degZeroR ω ∂
      bernoulliPercolation d p - thetaMApprox d p =
      -((1 / 2 : ℝ) * ∫ ω in LargeFiniteEvent d, degZeroR ω ∂bernoulliPercolation d p) by ring,
    Real.norm_eq_abs, abs_neg, abs_of_nonneg hnn, Real.norm_eq_abs, abs_of_nonneg hq0]
  rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
    Real.norm_eq_abs, abs_of_nonneg hq0] at hcp
  have hcp' : (bernoulliPercolation d p (LargeFiniteEvent d)).toReal ≤ C * (1 - p) ^ (6 * d - 4) :=
    hcp.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hq0)
  have hmul' := mul_le_mul_of_nonneg_left hcp' (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  linarith

/-- The conditional half-degree in Bernoulli bond percolation on `ℤ^d` (`d ≥ 2`):
`m(p) = d p + d p q^(2d) + d p^2 (2 d - 1 - q) q^(4d - 2) + O_d(q^(6d - 4))` as `p ↑ 1`. -/
theorem mean_half_degree_expansion {d : ℕ} (hd : 2 ≤ d) :
    (fun p : ℝ => meanHalfDeg d p -
      ((d : ℝ) * p + (d : ℝ) * p * (1 - p) ^ (2 * d) +
        (d : ℝ) * p ^ 2 * (2 * (d : ℝ) - 1 - (1 - p)) * (1 - p) ^ (4 * d - 2))) =O[𝓝[<] (1 : ℝ)]
      (fun p : ℝ => (1 - p) ^ (6 * d - 4)) :=
  m_expansion_of_theta_and_theta_m hd (theta_expansion hd) (theta_mul_m_expansion hd)

/-- Equivalent form explicitly displaying the `d p (1 - p)^(4d)` term. -/
theorem mean_half_degree_expansion_with_q4d {d : ℕ} (hd : 2 ≤ d) :
    (fun p : ℝ => meanHalfDeg d p -
      ((d : ℝ) * p + (d : ℝ) * p * (1 - p) ^ (2 * d) +
        (d : ℝ) * p * (2 * (d : ℝ) * p - 1) * (1 - p) ^ (4 * d - 2) +
        (d : ℝ) * p * (1 - p) ^ (4 * d))) =O[𝓝[<] (1 : ℝ)]
      (fun p : ℝ => (1 - p) ^ (6 * d - 4)) :=
  m_expansion_with_q4d_of_theta_and_theta_m hd (theta_expansion hd) (theta_mul_m_expansion hd)

/-!
### Exit probabilities and degree bounds
-/

/-- The exit lemma gives
`θ * g_N ≤ ℙ(E) ≤ ∑_{r ∈ Q} ℙ(F_r)` where `g_N = (1 - (1 - 1/N) q^(2d))⁻¹`. -/
theorem exit_union_bound {Ω α : Type*} [MeasurableSpace Ω] [DecidableEq α]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Q : Finset α) (hQ : 0 < Q.card)
    (F : α → Set Ω) (hFm : ∀ r ∈ Q, MeasurableSet (F r))
    (C : α → Set Ω) (hCm : ∀ x ∈ Q, MeasurableSet (C x))
    (Iso : α → Set Ω)
    {θ q : ℝ} {d : ℕ} (hθ : 0 ≤ θ) (hq0 : 0 ≤ q) (hq1 : q < 1) (hd : 1 ≤ d)
    (hC_sub : ∀ x ∈ Q, C x ⊆ ⋃ r ∈ Q, F r)
    (hC_ge : ∀ x ∈ Q, ENNReal.ofReal θ ≤ μ (C x))
    (hIso_disj : ∀ x ∈ Q, Disjoint (Iso x ∩ ⋃ r ∈ Q.erase x, F r) (C x))
    (hIso_indep : ∀ x ∈ Q,
      μ (Iso x ∩ ⋃ r ∈ Q.erase x, F r) =
        ENNReal.ofReal (q ^ (2 * d)) * μ (⋃ r ∈ Q.erase x, F r)) :
    θ * (1 - (1 - 1 / (Q.card : ℝ)) * q ^ (2 * d))⁻¹ ≤ (μ (⋃ r ∈ Q, F r)).toReal ∧
    (μ (⋃ r ∈ Q, F r)).toReal ≤ ∑ r ∈ Q, (μ (F r)).toReal := by
  let E : Set Ω := ⋃ r ∈ Q, F r
  let Eminus (x : α) : Set Ω := ⋃ r ∈ Q.erase x, F r
  have hEm : MeasurableSet E :=
    MeasurableSet.biUnion Q.countable_toSet (fun r hr => hFm r hr)
  have hEm_minus : ∀ x ∈ Q, MeasurableSet (Eminus x) := fun x _ =>
    MeasurableSet.biUnion (Q.erase x).countable_toSet
      (fun r hr => hFm r (Finset.mem_of_mem_erase hr))
  -- Step 1: For each `x ∈ Q`, `q^(2d) ℙ(E_{-x}) + θ ≤ ℙ(E)`.
  have hstep : ∀ x ∈ Q, q ^ (2 * d) * (μ (Eminus x)).toReal + θ ≤ (μ E).toReal := by
    intro x hx
    have hsub : (Iso x ∩ Eminus x) ∪ C x ⊆ E := by
      refine Set.union_subset ?_ (hC_sub x hx)
      intro ω hω
      rcases Set.mem_iUnion.mp hω.2 with ⟨r, hr⟩
      rcases Set.mem_iUnion.mp hr with ⟨hr', hFr⟩
      exact Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion.mpr ⟨Finset.mem_of_mem_erase hr', hFr⟩⟩
    have hle : ENNReal.ofReal (q ^ (2 * d)) * μ (Eminus x) + ENNReal.ofReal θ ≤ μ E := by
      calc
        ENNReal.ofReal (q ^ (2 * d)) * μ (Eminus x) + ENNReal.ofReal θ
          ≤ μ (Iso x ∩ Eminus x) + μ (C x) :=
            add_le_add (le_of_eq (hIso_indep x hx).symm) (hC_ge x hx)
        _ = μ ((Iso x ∩ Eminus x) ∪ C x) :=
            (measure_union (hIso_disj x hx) (hCm x hx)).symm
        _ ≤ μ E := measure_mono hsub
    have hr := ENNReal.toReal_mono (measure_ne_top μ E) hle
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _))
        ENNReal.ofReal_ne_top,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hq0 _),
      ENNReal.toReal_ofReal hθ] at hr
    exact hr
  -- Step 2: Double counting `((N - 1) : ℝ) * ℙ(E) ≤ ∑_{x ∈ Q} ℙ(E_{-x})`.
  have hpt : ∀ ω : Ω,
      ((Q.card : ℝ) - 1) * E.indicator (fun _ => (1 : ℝ)) ω ≤
        ∑ x ∈ Q, (Eminus x).indicator (fun _ => (1 : ℝ)) ω := by
    intro ω
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω, mul_one]
      rcases Set.mem_iUnion.mp hω with ⟨r₀, hr₀⟩
      rcases Set.mem_iUnion.mp hr₀ with ⟨hr₀Q, hFr₀⟩
      have hsub : Q.erase r₀ ⊆ Q := Finset.erase_subset r₀ Q
      calc
        (Q.card : ℝ) - 1 = ((Q.erase r₀).card : ℝ) := by
          rw [Finset.card_erase_of_mem hr₀Q, Nat.cast_sub (by omega : 1 ≤ Q.card), Nat.cast_one]
        _ = ∑ _x ∈ Q.erase r₀, (1 : ℝ) := by simp
        _ ≤ ∑ x ∈ Q.erase r₀, (Eminus x).indicator (fun _ => (1 : ℝ)) ω := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hmem : ω ∈ Eminus x :=
            Set.mem_iUnion.mpr ⟨r₀, Set.mem_iUnion.mpr
              ⟨Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hx).symm, hr₀Q⟩, hFr₀⟩⟩
          rw [Set.indicator_of_mem hmem]
        _ ≤ ∑ x ∈ Q, (Eminus x).indicator (fun _ => (1 : ℝ)) ω :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ =>
            Set.indicator_nonneg (fun _ _ => zero_le_one) _
    · rw [Set.indicator_of_notMem hω, mul_zero]
      exact Finset.sum_nonneg fun x _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hintE : Integrable (fun ω => ((Q.card : ℝ) - 1) * E.indicator (fun _ => (1 : ℝ)) ω) μ :=
    ((integrable_const (1 : ℝ)).indicator hEm).const_mul _
  have hintS : Integrable (fun ω => ∑ x ∈ Q, (Eminus x).indicator (fun _ => (1 : ℝ)) ω) μ :=
    integrable_finsetSum Q fun x hx => (integrable_const (1 : ℝ)).indicator (hEm_minus x hx)
  have hdouble : ((Q.card : ℝ) - 1) * (μ E).toReal ≤ ∑ x ∈ Q, (μ (Eminus x)).toReal := by
    have hm := integral_mono hintE hintS hpt
    rw [integral_const_mul, integral_indicator hEm, setIntegral_const, smul_eq_mul, mul_one,
      integral_finsetSum Q
        (fun x hx => (integrable_const (1 : ℝ)).indicator (hEm_minus x hx))] at hm
    have hcongr : ∀ x ∈ Q,
        (∫ ω, (Eminus x).indicator (fun _ => (1 : ℝ)) ω ∂μ) = (μ (Eminus x)).toReal := by
      intro x hx
      rw [integral_indicator (hEm_minus x hx), setIntegral_const, smul_eq_mul, mul_one]
      rfl
    rw [Finset.sum_congr rfl hcongr] at hm
    exact hm
  -- Step 3: Solve for `(μ E).toReal`.
  have hNpos : (0 : ℝ) < Q.card := Nat.cast_pos.mpr hQ
  have hN1 : (1 : ℝ) ≤ Q.card := by exact_mod_cast hQ
  have hqpow_lt : q ^ (2 * d) < 1 := pow_lt_one₀ hq0 hq1 (by omega)
  have hden_pos : 0 < 1 - (1 - 1 / (Q.card : ℝ)) * q ^ (2 * d) := by
    have h1 : 0 ≤ 1 - 1 / (Q.card : ℝ) := by
      rw [sub_nonneg, div_le_one hNpos]; exact hN1
    have h2 : 1 - 1 / (Q.card : ℝ) < 1 := by
      have : 0 < 1 / (Q.card : ℝ) := div_pos one_pos hNpos
      linarith
    have h3 : (1 - 1 / (Q.card : ℝ)) * q ^ (2 * d) < 1 := by
      calc
        (1 - 1 / (Q.card : ℝ)) * q ^ (2 * d)
          ≤ (1 - 1 / (Q.card : ℝ)) * 1 := mul_le_mul_of_nonneg_left hqpow_lt.le h1
        _ < 1 := by linarith
    linarith
  have hsum_step : q ^ (2 * d) * ((Q.card : ℝ) - 1) * (μ E).toReal + (Q.card : ℝ) * θ ≤
      (Q.card : ℝ) * (μ E).toReal := by
    have h1 : ∑ x ∈ Q, (q ^ (2 * d) * (μ (Eminus x)).toReal + θ) ≤
        ∑ _x ∈ Q, (μ E).toReal := Finset.sum_le_sum hstep
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left hdouble (pow_nonneg hq0 (2 * d))
    linarith
  have hfirst : θ * (1 - (1 - 1 / (Q.card : ℝ)) * q ^ (2 * d))⁻¹ ≤ (μ E).toReal := by
    rw [mul_inv_le_iff₀ hden_pos]
    have hscale : (Q.card : ℝ) * θ ≤
        (Q.card : ℝ) * ((μ E).toReal * (1 - (1 - 1 / (Q.card : ℝ)) * q ^ (2 * d))) := by
      have halg : (Q.card : ℝ) * ((μ E).toReal * (1 - (1 - 1 / (Q.card : ℝ)) * q ^ (2 * d))) =
          (Q.card : ℝ) * (μ E).toReal - q ^ (2 * d) * ((Q.card : ℝ) - 1) * (μ E).toReal := by
        field_simp [hNpos.ne']
      rw [halg]
      linarith
    exact le_of_mul_le_mul_left hscale hNpos
  have hsecond : (μ E).toReal ≤ ∑ r ∈ Q, (μ (F r)).toReal := by
    have h1 := ENNReal.toReal_mono
      (ENNReal.sum_lt_top.mpr (fun r _ => measure_lt_top μ (F r))).ne
      (measure_biUnion_finset_le Q F)
    rwa [ENNReal.toReal_sum (fun r _ => measure_ne_top μ (F r))] at h1
  exact ⟨hfirst, hsecond⟩

/-- For `0 < q < 1`, the secant slope `(q^(-k) - 1) / k` increases with `k ≥ 1`, hence
`k (1 - q) q^k / (1 - q^k)` decreases with `k ≥ 1`. -/
theorem first_step_correction_antitone {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk : k₁ ≤ k₂) :
    (k₂ : ℝ) * (1 - q) * q ^ k₂ / (1 - q ^ k₂) ≤
      (k₁ : ℝ) * (1 - q) * q ^ k₁ / (1 - q ^ k₁) := by
  have hr_gt : 1 < q⁻¹ := one_lt_inv₀ hq0 |>.mpr hq1
  have hr_ge : 1 ≤ q⁻¹ := hr_gt.le
  -- First prove `k₂ * ((q⁻¹)^k₁ - 1) ≤ k₁ * ((q⁻¹)^k₂ - 1)` by induction on `k₂ ≥ k₁`.
  have hsec : ∀ {a b : ℕ}, 1 ≤ a → a ≤ b →
      (b : ℝ) * ((q⁻¹) ^ a - 1) ≤ (a : ℝ) * ((q⁻¹) ^ b - 1) := by
    intro a b ha hab
    have hstep : ∀ k : ℕ, 1 ≤ k →
        ((k + 1 : ℕ) : ℝ) * ((q⁻¹) ^ k - 1) ≤ (k : ℝ) * ((q⁻¹) ^ (k + 1) - 1) := by
      intro k _
      have hg1 : (q⁻¹) ^ k - 1 = (q⁻¹ - 1) * ∑ j ∈ Finset.range k, (q⁻¹) ^ j := by
        have := mul_geom_sum (q⁻¹) k
        linarith
      have hg2 : (q⁻¹) ^ (k + 1) - 1 = (q⁻¹ - 1) * ∑ j ∈ Finset.range (k + 1), (q⁻¹) ^ j := by
        have := mul_geom_sum (q⁻¹) (k + 1)
        linarith
      rw [hg1, hg2, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
      have hsum_le : ∑ j ∈ Finset.range k, (q⁻¹) ^ j ≤ (k : ℝ) * (q⁻¹) ^ k := by
        calc
          ∑ j ∈ Finset.range k, (q⁻¹) ^ j
            ≤ ∑ _j ∈ Finset.range k, (q⁻¹) ^ k :=
              Finset.sum_le_sum fun j hj =>
                pow_le_pow_right₀ hr_ge (Nat.le_of_lt (Finset.mem_range.mp hj))
          _ = (k : ℝ) * (q⁻¹) ^ k := by simp
      nlinarith [sub_pos.mpr hr_gt]
    obtain ⟨m, rfl⟩ : ∃ m, b = a + m := ⟨b - a, by omega⟩
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 := ih (by omega)
      have h2 := hstep (a + m) (by omega)
      have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
      have ham_pos : (0 : ℝ) < ((a + m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hprod : ((a + m : ℕ) : ℝ) * (((a + m + 1 : ℕ) : ℝ) * ((q⁻¹) ^ a - 1)) ≤
          ((a + m : ℕ) : ℝ) * ((a : ℝ) * ((q⁻¹) ^ (a + m + 1) - 1)) := by
        calc
          ((a + m : ℕ) : ℝ) * (((a + m + 1 : ℕ) : ℝ) * ((q⁻¹) ^ a - 1))
            = ((a + m + 1 : ℕ) : ℝ) * (((a + m : ℕ) : ℝ) * ((q⁻¹) ^ a - 1)) := by ring
          _ ≤ ((a + m + 1 : ℕ) : ℝ) * ((a : ℝ) * ((q⁻¹) ^ (a + m) - 1)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (a : ℝ) * (((a + m + 1 : ℕ) : ℝ) * ((q⁻¹) ^ (a + m) - 1)) := by ring
          _ ≤ (a : ℝ) * (((a + m : ℕ) : ℝ) * ((q⁻¹) ^ (a + m + 1) - 1)) :=
            mul_le_mul_of_nonneg_left h2 ha_pos.le
          _ = ((a + m : ℕ) : ℝ) * ((a : ℝ) * ((q⁻¹) ^ (a + m + 1) - 1)) := by ring
      simpa only [Nat.add_assoc] using le_of_mul_le_mul_left hprod ham_pos
  have hsec' := hsec hk₁ hk
  have hd1 : 0 < 1 - q ^ k₁ := sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega))
  have hd2 : 0 < 1 - q ^ k₂ := sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega))
  have hq1_pos : 0 < q ^ k₁ := pow_pos hq0 k₁
  have hq2_pos : 0 < q ^ k₂ := pow_pos hq0 k₂
  have hconv : (k₂ : ℝ) * q ^ k₂ * (1 - q ^ k₁) ≤ (k₁ : ℝ) * q ^ k₁ * (1 - q ^ k₂) := by
    have hmul := mul_le_mul_of_nonneg_right hsec' (mul_pos hq1_pos hq2_pos).le
    have hL : (k₂ : ℝ) * ((q⁻¹) ^ k₁ - 1) * (q ^ k₁ * q ^ k₂) =
        (k₂ : ℝ) * q ^ k₂ * (1 - q ^ k₁) := by
      rw [inv_pow]
      field_simp [hq1_pos.ne']
    have hR : (k₁ : ℝ) * ((q⁻¹) ^ k₂ - 1) * (q ^ k₁ * q ^ k₂) =
        (k₁ : ℝ) * q ^ k₁ * (1 - q ^ k₂) := by
      rw [inv_pow]
      field_simp [hq2_pos.ne']
    linarith
  rw [div_le_div_iff₀ hd2 hd1]
  have hp0 : 0 < 1 - q := sub_pos.mpr hq1
  nlinarith

/-- From `2 m - 2 d p = q u` and `u ≤ s_p (u + 2 d (1 - u))`, deduce the explicit upper bound
`m ≤ d p + d q s_p / (1 + (2 d - 1) s_p) ≤ d p + q / 2`. -/
theorem degree_upper_of_harris {d : ℕ} (hd : 1 ≤ d) {p q m u s : ℝ}
    (hq : 0 ≤ q) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hident : 2 * m - 2 * (d : ℝ) * p = q * u)
    (hharris : u ≤ s * (u + 2 * (d : ℝ) * (1 - u))) :
    m ≤ (d : ℝ) * p + (d : ℝ) * q * s / (1 + (2 * (d : ℝ) - 1) * s) ∧
    (d : ℝ) * p + (d : ℝ) * q * s / (1 + (2 * (d : ℝ) - 1) * s) ≤ (d : ℝ) * p + q / 2 := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hden : 0 < 1 + (2 * (d : ℝ) - 1) * s := by nlinarith
  have hu : u ≤ 2 * (d : ℝ) * s / (1 + (2 * (d : ℝ) - 1) * s) := by
    rw [le_div_iff₀ hden]
    nlinarith
  have hu1 : 2 * (d : ℝ) * s / (1 + (2 * (d : ℝ) - 1) * s) ≤ 1 := by
    rw [div_le_one hden]
    nlinarith
  constructor
  · have hqmul := mul_le_mul_of_nonneg_left hu hq
    have hdiv : q * (2 * (d : ℝ) * s / (1 + (2 * (d : ℝ) - 1) * s)) =
        2 * ((d : ℝ) * q * s / (1 + (2 * (d : ℝ) - 1) * s)) := by ring
    linarith
  · have hqmul := mul_le_mul_of_nonneg_left hu1 hq
    have hdiv : q * (2 * (d : ℝ) * s / (1 + (2 * (d : ℝ) - 1) * s)) =
        2 * ((d : ℝ) * q * s / (1 + (2 * (d : ℝ) - 1) * s)) := by ring
    linarith

end EndToEnd

end Sandpile.ClusterExpansion

end

end Papers.sandpile_density
