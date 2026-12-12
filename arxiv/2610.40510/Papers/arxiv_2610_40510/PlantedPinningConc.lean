module
/- Source paper attribution: Formalization of: Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold",
arXiv:2610.40510v2, https://arxiv.org/abs/2610.40510 (author-contributed under the Google CLA and
Apache-2.0). -/

public import Papers.arxiv_2610_40510.PlantedPinningLip

/-!
# Concentration of Edit-Lipschitz Observables on a Planted Profile (Appendix E.1, Lemma E.1)

Formalizes **Lemma E.1 (`lem:profile-concentration`, Eq. 45)** of Chen–Wang–Zhang,
*Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold*
(arXiv:2610.40510v2), combining conditional concentration on a fixed profile
(`PlantedPinningCond`, Eq. 46) with the profile-mean Lipschitz bound (`PlantedPinningLip`, Eq. 47).
-/

public section

namespace Papers.arxiv_2610_40510

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators ENNReal Finset ProbabilityTheory

section LemmaE1

/-- Elementary finite-space tail-to-expectation integration for exponential tails: if
`ℙ(Y > u) ≤ M exp(-α₀ u)` for all `u > 0`, then `𝔼[Y] ≤ (log (max M 1) + 3) / α₀`. -/
private lemma weighted_sum_le_of_exp_tail {α : Type*} [Fintype α]
    {w Y : α → ℝ} (hw : ∀ x, 0 ≤ w x) (hsum : ∑ x, w x = 1) (hY : ∀ x, 0 ≤ Y x)
    {M α₀ : ℝ} (_hM : 0 < M) (hα₀ : 0 < α₀)
    (htail : ∀ u : ℝ, 0 < u → ∑ x ∈ Finset.univ.filter (fun x => u < Y x), w x ≤
      M * Real.exp (-α₀ * u)) :
    ∑ x, w x * Y x ≤ (Real.log (max M 1) + 3) / α₀ := by
  let u₀ := Real.log (max M 1) / α₀
  let Δ := 1 / α₀
  have hM1 : 1 ≤ max M 1 := le_max_right M 1
  have hu₀ : 0 ≤ u₀ := div_nonneg (Real.log_nonneg hM1) hα₀.le
  have hΔ : 0 < Δ := by positivity
  let N := Nat.ceil ((∑ x : α, Y x) / Δ) + 1
  have hbound : ∀ x : α, Y x ≤ u₀ + (N : ℝ) * Δ := fun x => by
    have hx : Y x ≤ ∑ y : α, Y y :=
      Finset.single_le_sum (fun y _ => hY y) (Finset.mem_univ x)
    have hceil : (∑ y : α, Y y) / Δ ≤ (Nat.ceil ((∑ y : α, Y y) / Δ) : ℝ) := Nat.le_ceil _
    have hN : (Nat.ceil ((∑ y : α, Y y) / Δ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_succ _
    have h1 : ∑ y : α, Y y ≤ (N : ℝ) * Δ := by
      have := (div_le_iff₀ hΔ).mp (hceil.trans hN); linarith
    linarith
  have hlayer : ∀ (m : ℕ) (y : ℝ), y ≤ u₀ + (m : ℝ) * Δ →
      y ≤ u₀ + Δ + ∑ k ∈ Finset.range m, if u₀ + (k : ℝ) * Δ < y then Δ else 0 := by
    intro m; induction m with
    | zero =>
      intro y hy
      simp only [Nat.cast_zero, zero_mul, add_zero] at hy
      simp only [Finset.range_zero, Finset.sum_empty, add_zero]
      linarith
    | succ m ih =>
      intro y hy
      rw [Finset.sum_range_succ]
      by_cases htop : u₀ + (m : ℝ) * Δ < y
      · have hall : ∀ k ∈ Finset.range m, u₀ + (k : ℝ) * Δ < y := fun k hk => by
          have hk' : (k : ℝ) < (m : ℝ) := Nat.cast_lt.mpr (Finset.mem_range.mp hk)
          nlinarith
        have hsum_all : (∑ k ∈ Finset.range m, if u₀ + (k : ℝ) * Δ < y then Δ else 0) =
            (m : ℝ) * Δ := by
          rw [Finset.sum_congr rfl (g := fun _ => Δ) fun k hk => by simp [hall k hk],
            Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [hsum_all]
        simp only [htop, ↓reduceIte]
        push_cast at hy; linarith
      · have hy' : y ≤ u₀ + (m : ℝ) * Δ := not_lt.mp htop
        simp only [htop, ↓reduceIte, add_zero]; exact ih y hy'
  have hsum_layer : ∑ x, w x * Y x ≤
      u₀ + Δ + ∑ k ∈ Finset.range N,
        Δ * ∑ x ∈ Finset.univ.filter (fun x => u₀ + (k : ℝ) * Δ < Y x), w x := by
    calc ∑ x, w x * Y x
        ≤ ∑ x, w x * (u₀ + Δ + ∑ k ∈ Finset.range N, if u₀ + (k : ℝ) * Δ < Y x then Δ else 0) :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hlayer N (Y x) (hbound x)) (hw x)
      _ = (∑ x, w x) * (u₀ + Δ) +
            ∑ k ∈ Finset.range N, ∑ x, if u₀ + (k : ℝ) * Δ < Y x then Δ * w x else 0 := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          congr 1; refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => ?_
          split_ifs <;> ring
      _ = u₀ + Δ + ∑ k ∈ Finset.range N,
            Δ * ∑ x ∈ Finset.univ.filter (fun x => u₀ + (k : ℝ) * Δ < Y x), w x := by
          rw [hsum, one_mul]; congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum, Finset.sum_filter]
  have hexp_half : Real.exp (-1) ≤ (1 / 2 : ℝ) := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by positivity) h1
  have hterm : ∀ k : ℕ, ∑ x ∈ Finset.univ.filter (fun x => u₀ + (k : ℝ) * Δ < Y x), w x ≤
      (1 / 2 : ℝ) ^ k := fun k => by
    cases k with
    | zero =>
      simp only [pow_zero]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
        hw _).trans_eq hsum
    | succ j =>
      have hu_pos : 0 < u₀ + ((j + 1 : ℕ) : ℝ) * Δ := by positivity
      refine (htail _ hu_pos).trans ?_
      have hexp_eq : Real.exp (-α₀ * (u₀ + ((j + 1 : ℕ) : ℝ) * Δ)) =
          (max M 1)⁻¹ * (Real.exp (-1)) ^ (j + 1) := by
        have harg : -α₀ * (u₀ + ((j + 1 : ℕ) : ℝ) * Δ) =
            -Real.log (max M 1) + ((j + 1 : ℕ) : ℝ) * (-1) := by
          simp only [u₀, Δ]; field_simp [hα₀.ne']; ring
        rw [harg, Real.exp_add, Real.exp_neg, Real.exp_log (by linarith), Real.exp_nat_mul]
      rw [hexp_eq, ← mul_assoc]
      have hMle : M * (max M 1)⁻¹ ≤ 1 := by
        rw [mul_inv_le_iff₀ (by linarith)]; simp
      have hpow : (Real.exp (-1)) ^ (j + 1) ≤ (1 / 2 : ℝ) ^ (j + 1) :=
        pow_le_pow_left₀ (Real.exp_pos _).le hexp_half _
      calc M * (max M 1)⁻¹ * (Real.exp (-1)) ^ (j + 1)
          ≤ 1 * (1 / 2 : ℝ) ^ (j + 1) := mul_le_mul hMle hpow (by positivity) zero_le_one
        _ = (1 / 2 : ℝ) ^ (j + 1) := one_mul _
  have hgeom : ∀ m : ℕ, ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k ≤ 2 := fun m => by
    have hid : ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k = 2 - 2 * (1 / 2 : ℝ) ^ m := by
      induction m with
      | zero => norm_num
      | succ k ihk => rw [Finset.sum_range_succ, ihk, pow_succ]; ring
    rw [hid]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) m]
  have htot : ∑ k ∈ Finset.range N,
      Δ * ∑ x ∈ Finset.univ.filter (fun x => u₀ + (k : ℝ) * Δ < Y x), w x ≤ 2 * Δ := by
    rw [← Finset.mul_sum]
    calc Δ * ∑ k ∈ Finset.range N,
          ∑ x ∈ Finset.univ.filter (fun x => u₀ + (k : ℝ) * Δ < Y x), w x
        ≤ Δ * ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hterm k) hΔ.le
      _ ≤ Δ * 2 := mul_le_mul_of_nonneg_left (hgeom N) hΔ.le
      _ = 2 * Δ := by ring
  have hfinal : u₀ + Δ + 2 * Δ = (Real.log (max M 1) + 3) / α₀ := by
    simp only [u₀, Δ]; field_simp [hα₀.ne']; ring
  linarith

private lemma sum_measureReal_singletons_eq_one {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ] :
    ∑ x : α, μ.real {x} = 1 := by
  have h := measureReal_setOf_eq_sum μ (fun _ : α => True)
  rw [show {x : α | True} = Set.univ by ext; simp, probReal_univ, Finset.filter_true] at h
  exact h.symm

/-- Moment bounds `𝔼[D²] ≤ B₀ log(n+1) / n` and `(𝔼[D])² ≤ 𝔼[D²]` from a sub-Gaussian profile
tail around `pStar`. -/
private lemma profile_l1_moments {d n : ℕ} (hn : n ≠ 0) {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure (RegPairing d n × (Fin n → Ω))) [IsProbabilityMeasure μ]
    (pStar : PairingProfile Ω) {C c A : ℝ} (hC : 0 < C) (hc : 0 < c) (hA : 0 ≤ A)
    (htail : ∀ r : ℝ, 0 < r →
      μ.real {y | r < profileL1Dist (profileOf y.1 y.2) pStar} ≤
        C * ((n : ℝ) + 1) ^ A * Real.exp (-c * (n : ℝ) * r ^ 2)) :
    let D (y : RegPairing d n × (Fin n → Ω)) : ℝ := profileL1Dist (profileOf y.1 y.2) pStar
    let B₀ : ℝ := ((Real.log (max C 1) + 3) / Real.log 2 + A) / c
    (∑ y, μ.real {y} * (D y) ^ 2 ≤ B₀ * Real.log ((n : ℝ) + 1) / (n : ℝ)) ∧
    ((∑ y, μ.real {y} * D y) ^ 2 ≤ ∑ y, μ.real {y} * (D y) ^ 2) := by
  intro D B₀
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn : Real.log 2 ≤ Real.log ((n : ℝ) + 1) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hsum_μ : ∑ y : RegPairing d n × (Fin n → Ω), μ.real {y} = 1 :=
    sum_measureReal_singletons_eq_one μ
  have hD_nn : ∀ y, 0 ≤ D y := fun y => profileL1Dist_nonneg _ _
  refine ⟨?_, ?_⟩
  · have htail2 : ∀ u : ℝ, 0 < u →
        ∑ y ∈ Finset.univ.filter (fun y => u < (D y) ^ 2), μ.real {y} ≤
          (C * ((n : ℝ) + 1) ^ A) * Real.exp (-(c * (n : ℝ)) * u) := fun u hu => by
      have hset : Finset.univ.filter (fun y => u < (D y) ^ 2) =
          Finset.univ.filter (fun y => Real.sqrt u < D y) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => by nlinarith [Real.sq_sqrt hu.le, hD_nn y],
          fun h => by nlinarith [Real.sq_sqrt hu.le, Real.sqrt_nonneg u]⟩
      rw [hset, ← measureReal_setOf_eq_sum]
      simpa only [Real.sq_sqrt hu.le, neg_mul, mul_assoc] using
        htail (Real.sqrt u) (Real.sqrt_pos.mpr hu)
    have hraw := weighted_sum_le_of_exp_tail (fun _ => measureReal_nonneg) hsum_μ
      (fun y => sq_nonneg (D y)) (by positivity) (by positivity) htail2
    have hlog_bound : Real.log (max (C * ((n : ℝ) + 1) ^ A) 1) + 3 ≤
        ((Real.log (max C 1) + 3) / Real.log 2 + A) * Real.log ((n : ℝ) + 1) := by
      have h1 : max (C * ((n : ℝ) + 1) ^ A) 1 ≤ max C 1 * ((n : ℝ) + 1) ^ A :=
        max_le (mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity))
          (by have hA1 : 1 ≤ ((n : ℝ) + 1) ^ A := Real.one_le_rpow (by linarith) hA
              nlinarith [le_max_right C 1])
      have h2 : Real.log (max (C * ((n : ℝ) + 1) ^ A) 1) ≤
          Real.log (max C 1) + A * Real.log ((n : ℝ) + 1) := by
        calc Real.log (max (C * ((n : ℝ) + 1) ^ A) 1)
            ≤ Real.log (max C 1 * ((n : ℝ) + 1) ^ A) :=
              Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) h1
          _ = Real.log (max C 1) + Real.log (((n : ℝ) + 1) ^ A) :=
              Real.log_mul (lt_of_lt_of_le zero_lt_one (le_max_right _ _)).ne' (by positivity)
          _ = Real.log (max C 1) + A * Real.log ((n : ℝ) + 1) := by
              rw [Real.log_rpow (by positivity)]
      have hnn : 0 ≤ Real.log (max C 1) + 3 := by linarith [Real.log_nonneg (le_max_right C 1)]
      have h1div : 1 ≤ Real.log ((n : ℝ) + 1) / Real.log 2 := (one_le_div hlog2).mpr hlogn
      have h3 : Real.log (max C 1) + 3 ≤
          (Real.log (max C 1) + 3) / Real.log 2 * Real.log ((n : ℝ) + 1) := by
        calc Real.log (max C 1) + 3
            = (Real.log (max C 1) + 3) * 1 := (mul_one _).symm
          _ ≤ (Real.log (max C 1) + 3) * (Real.log ((n : ℝ) + 1) / Real.log 2) :=
              mul_le_mul_of_nonneg_left h1div hnn
          _ = (Real.log (max C 1) + 3) / Real.log 2 * Real.log ((n : ℝ) + 1) := by ring
      linarith
    refine hraw.trans ?_
    have heq : B₀ * Real.log ((n : ℝ) + 1) / (n : ℝ) =
        (((Real.log (max C 1) + 3) / Real.log 2 + A) * Real.log ((n : ℝ) + 1)) / (c * (n : ℝ)) := by
      simp only [B₀]; field_simp [hc.ne', hn_pos.ne']
    rw [heq]; exact div_le_div_of_nonneg_right hlog_bound (by positivity)
  · have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun y : RegPairing d n × (Fin n → Ω) => Real.sqrt (μ.real {y}))
      (fun y => Real.sqrt (μ.real {y}) * D y)
    have hL : (∑ y, Real.sqrt (μ.real {y}) * (Real.sqrt (μ.real {y}) * D y)) =
        ∑ y, μ.real {y} * D y := Finset.sum_congr rfl fun y _ => by
      rw [← mul_assoc, Real.mul_self_sqrt measureReal_nonneg]
    have hR1 : (∑ y, (Real.sqrt (μ.real {y})) ^ 2) = 1 := by
      simpa only [Real.sq_sqrt measureReal_nonneg] using hsum_μ
    have hR2 : (∑ y, (Real.sqrt (μ.real {y}) * D y) ^ 2) = ∑ y, μ.real {y} * (D y) ^ 2 :=
      Finset.sum_congr rfl fun y _ => by rw [mul_pow, Real.sq_sqrt measureReal_nonneg]
    rw [hL, hR1, hR2, one_mul] at hcs; exact hcs

/-- Conditional second moment on a fixed profile fiber via Eq. (46)
(`cond_profile_concentration`). -/
private lemma cond_profile_second_moment {d n : ℕ} (hn : n ≠ 0) {Ω : Type*} [Fintype Ω]
    [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (p : IntProfile Ω) (hp : (profileFiber d n p).Nonempty)
    (ν : Fin n → Measure Bool) [∀ v, IsProbabilityMeasure (ν v)]
    {H : RegPairing d n × (Fin n → Ω) × (Fin n → Bool) → ℝ} {L : ℝ} (hL : 0 < L)
    (hLip : IsEditLipschitz {x | (x.1, x.2.1) ∈ profileFiber d n p ∧
      ∀ v, 0 < (ν v).real {x.2.2 v}} L H) :
    (#(profileFiber d n p) : ℝ)⁻¹ * ∑ y ∈ profileFiber d n p, ∑ ξ : Fin n → Bool,
        (∏ v, (ν v).real {ξ v}) * (H (y.1, y.2, ξ) - profileCondMean p ν H) ^ 2 ≤
      8 * (2 * (d : ℝ) + 2) ^ 2 * (n : ℝ) * L ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have : IsProbabilityMeasure
      (uniformOn (profileFiber d n p : Set (RegPairing d n × (Fin n → Ω)))) :=
    isProbabilityMeasure_uniformOn (profileFiber d n p).finite_toSet hp
  let U := (uniformOn (profileFiber d n p : Set (RegPairing d n × (Fin n → Ω)))).prod (Measure.pi ν)
  let C₁ : ℝ := 2 * (d : ℝ) + 2
  have hwU_sum : ∑ x : (RegPairing d n × (Fin n → Ω)) × (Fin n → Bool), U.real {x} = 1 :=
    sum_measureReal_singletons_eq_one U
  have htail_u : ∀ u : ℝ, 0 < u →
      ∑ x ∈ Finset.univ.filter (fun x : (RegPairing d n × (Fin n → Ω)) × (Fin n → Bool) =>
          u < (H (x.1.1, x.1.2, x.2) - profileCondMean p ν H) ^ 2), U.real {x} ≤
        2 * Real.exp (-(1 / (2 * (C₁ ^ 2 * (n : ℝ) * L ^ 2))) * u) := fun u hu => by
    have hsub : {x : (RegPairing d n × (Fin n → Ω)) × (Fin n → Bool) |
          u < (H (x.1.1, x.1.2, x.2) - profileCondMean p ν H) ^ 2} ⊆
        {x | Real.sqrt u ≤ |H (x.1.1, x.1.2, x.2) - profileCondMean p ν H|} := fun x hx => by
      change Real.sqrt u ≤ |H (x.1.1, x.1.2, x.2) - profileCondMean p ν H|
      have hx' : u < (H (x.1.1, x.1.2, x.2) - profileCondMean p ν H) ^ 2 := hx
      nlinarith [Real.sq_sqrt hu.le, sq_abs (H (x.1.1, x.1.2, x.2) - profileCondMean p ν H),
        abs_nonneg (H (x.1.1, x.1.2, x.2) - profileCondMean p ν H)]
    rw [← measureReal_setOf_eq_sum]
    refine (measureReal_mono hsub).trans ?_
    have h46 := cond_profile_concentration hn p hp ν hL hLip (Real.sqrt_nonneg u)
    simpa only [U, Real.sq_sqrt hu.le, C₁, neg_div, neg_mul, one_div, inv_mul_eq_div] using h46
  have hint_u := weighted_sum_le_of_exp_tail (fun _ => measureReal_nonneg) hwU_sum
    (fun _ => sq_nonneg _) (by positivity) (by positivity) htail_u
  have hlog_le : Real.log (max (2 : ℝ) 1) + 3 ≤ 4 := by
    have h1 : max (2 : ℝ) 1 = 2 := max_eq_left (by norm_num)
    have h2 : Real.log 2 ≤ 1 := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
    rw [h1]; linarith
  have hLHS_eq : ∑ x : (RegPairing d n × (Fin n → Ω)) × (Fin n → Bool),
        U.real {x} * (H (x.1.1, x.1.2, x.2) - profileCondMean p ν H) ^ 2 =
      (#(profileFiber d n p) : ℝ)⁻¹ * ∑ y ∈ profileFiber d n p, ∑ ξ : Fin n → Bool,
        (∏ v, (ν v).real {ξ v}) * (H (y.1, y.2, ξ) - profileCondMean p ν H) ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    have hR : ∑ y ∈ profileFiber d n p, (#(profileFiber d n p) : ℝ)⁻¹ *
          ∑ ξ : Fin n → Bool, (∏ v, (ν v).real {ξ v}) *
            (H (y.1, y.2, ξ) - profileCondMean p ν H) ^ 2 =
        ∑ y : RegPairing d n × (Fin n → Ω), if y ∈ profileFiber d n p then
          (#(profileFiber d n p) : ℝ)⁻¹ * ∑ ξ : Fin n → Bool,
            (∏ v, (ν v).real {ξ v}) * (H (y.1, y.2, ξ) - profileCondMean p ν H) ^ 2 else 0 := by
      rw [← Finset.sum_filter]; congr 1; ext y; simp
    rw [hR]; refine Finset.sum_congr rfl fun y _ => ?_
    simp only [U, prod_pi_real_singleton, uniformOn_finset_real_singleton]
    by_cases hy : y ∈ profileFiber d n p
    · simp only [hy, ↓reduceIte, Finset.mul_sum]; refine Finset.sum_congr rfl fun ξ _ => by ring
    · simp [hy]
  rw [← hLHS_eq]
  refine hint_u.trans ?_
  calc (Real.log (max (2 : ℝ) 1) + 3) / (1 / (2 * (C₁ ^ 2 * (n : ℝ) * L ^ 2)))
      = (Real.log (max (2 : ℝ) 1) + 3) * (2 * (C₁ ^ 2 * (n : ℝ) * L ^ 2)) := by
        rw [one_div, div_inv_eq_mul]
    _ ≤ 4 * (2 * (C₁ ^ 2 * (n : ℝ) * L ^ 2)) := mul_le_mul_of_nonneg_right hlog_le (by positivity)
    _ = 8 * (2 * (d : ℝ) + 2) ^ 2 * (n : ℝ) * L ^ 2 := by simp only [C₁]; ring

/-- Fiberwise decomposition of any law `μ` that is supported on partial pairings and uniform on
each integer profile fiber. -/
private lemma profile_fiber_decomp {d n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure (RegPairing d n × (Fin n → Ω))) [IsProbabilityMeasure μ]
    (hsupp_pp : ∀ y, 0 < μ.real {y} → IsPartialPairing y.1)
    (hunif : ∀ y₁ y₂, IsPartialPairing y₁.1 → IsPartialPairing y₂.1 →
      intProfileOf y₁.1 y₁.2 = intProfileOf y₂.1 y₂.2 → μ.real {y₁} = μ.real {y₂}) :
    let profs : Finset (IntProfile Ω) :=
      (Finset.univ.filter fun y : RegPairing d n × (Fin n → Ω) => 0 < μ.real {y}).image
        fun y => intProfileOf y.1 y.2
    let wP (p : IntProfile Ω) : ℝ := ∑ y ∈ profileFiber d n p, μ.real {y}
    (∀ y, 0 < μ.real {y} →
      intProfileOf y.1 y.2 ∈ profs ∧ y ∈ profileFiber d n (intProfileOf y.1 y.2)) ∧
    (∀ p ∈ profs, (profileFiber d n p).Nonempty ∧
      (∀ y ∈ profileFiber d n p, 0 < μ.real {y}) ∧
      (∀ y ∈ profileFiber d n p, μ.real {y} = wP p * (#(profileFiber d n p) : ℝ)⁻¹)) ∧
    (∀ p ∈ profs, 0 ≤ wP p) ∧
    (∑ p ∈ profs, wP p = 1) ∧
    (∀ F : (RegPairing d n × (Fin n → Ω)) → ℝ,
      ∑ y : RegPairing d n × (Fin n → Ω), μ.real {y} * F y =
        ∑ p ∈ profs, wP p * ((#(profileFiber d n p) : ℝ)⁻¹ * ∑ y ∈ profileFiber d n p, F y)) := by
  intro profs wP
  have hprof_mem : ∀ y, 0 < μ.real {y} →
      intProfileOf y.1 y.2 ∈ profs ∧ y ∈ profileFiber d n (intProfileOf y.1 y.2) := fun y hy =>
    ⟨Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩,
      mem_profileFiber.mpr ⟨hsupp_pp y hy, rfl⟩⟩
  have hprof_supp : ∀ p ∈ profs, (profileFiber d n p).Nonempty ∧
      (∀ y ∈ profileFiber d n p, 0 < μ.real {y}) ∧
      (∀ y ∈ profileFiber d n p, μ.real {y} = wP p * (#(profileFiber d n p) : ℝ)⁻¹) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨y₀, hy₀, rfl⟩
    have hy₀_pos : 0 < μ.real {y₀} := (Finset.mem_filter.mp hy₀).2
    have hy₀_mem : y₀ ∈ profileFiber d n (intProfileOf y₀.1 y₀.2) := (hprof_mem y₀ hy₀_pos).2
    have hconst : ∀ y ∈ profileFiber d n (intProfileOf y₀.1 y₀.2), μ.real {y} = μ.real {y₀} :=
      fun y hy => hunif y y₀ (mem_profileFiber.mp hy).1 (hsupp_pp y₀ hy₀_pos)
        (mem_profileFiber.mp hy).2
    have hwP_eq : wP (intProfileOf y₀.1 y₀.2) =
        (#(profileFiber d n (intProfileOf y₀.1 y₀.2)) : ℝ) * μ.real {y₀} := by
      simp only [wP, Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hcard_ne : (#(profileFiber d n (intProfileOf y₀.1 y₀.2)) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨y₀, hy₀_mem⟩).ne'
    refine ⟨⟨y₀, hy₀_mem⟩, fun y hy => by rwa [hconst y hy], fun y hy => ?_⟩
    rw [hconst y hy, hwP_eq, mul_comm, ← mul_assoc, inv_mul_cancel₀ hcard_ne, one_mul]
  have hwP_nn : ∀ p ∈ profs, 0 ≤ wP p := fun _ _ => Finset.sum_nonneg fun _ _ => measureReal_nonneg
  have hsum_by_prof : ∀ F : (RegPairing d n × (Fin n → Ω)) → ℝ,
      ∑ y : RegPairing d n × (Fin n → Ω), μ.real {y} * F y =
        ∑ p ∈ profs, wP p * ((#(profileFiber d n p) : ℝ)⁻¹ * ∑ y ∈ profileFiber d n p, F y) := by
    intro F
    have h1 : ∑ y : RegPairing d n × (Fin n → Ω), μ.real {y} * F y =
        ∑ y ∈ Finset.univ.filter (fun y => 0 < μ.real {y}), μ.real {y} * F y := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : 0 < μ.real {y}
      · simp [hy]
      · have h0 : μ.real {y} = 0 := le_antisymm (not_lt.mp hy) measureReal_nonneg
        simp [h0]
    rw [h1, ← Finset.sum_fiberwise_of_maps_to (t := profs) (g := fun y => intProfileOf y.1 y.2)
      (fun y hy => Finset.mem_image_of_mem _ hy)]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨_, hpos, heq⟩ := hprof_supp p hp
    have hfilt : (Finset.univ.filter fun y => 0 < μ.real {y}).filter
        (fun y => intProfileOf y.1 y.2 = p) = profileFiber d n p := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_profileFiber]
      exact ⟨fun ⟨hy, hp'⟩ => ⟨hsupp_pp y hy, hp'⟩, fun h => ⟨hpos y (mem_profileFiber.mpr h), h.2⟩⟩
    rw [hfilt, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [heq y hy]; ring
  have hwP_sum : ∑ p ∈ profs, wP p = 1 := by
    have h := hsum_by_prof (fun _ => 1)
    simp only [mul_one, Finset.sum_const, nsmul_eq_mul, sum_measureReal_singletons_eq_one μ] at h
    calc ∑ p ∈ profs, wP p
        = ∑ p ∈ profs, wP p * ((#(profileFiber d n p) : ℝ)⁻¹ * (#(profileFiber d n p) : ℝ)) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          have hne : (#(profileFiber d n p) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (hprof_supp p hp).1).ne'
          rw [inv_mul_cancel₀ hne, mul_one]
      _ = 1 := h.symm
  exact ⟨hprof_mem, hprof_supp, hwP_nn, hwP_sum, hsum_by_prof⟩

/-- Profile-conditional mean deviation `|m_n(p) - 𝔼[H]| ≤ (2d+2) L n (‖p - p*‖₁ + 𝔼[D])`. -/
private lemma cond_mean_dev_bound {d n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure (RegPairing d n × (Fin n → Ω))) [IsProbabilityMeasure μ]
    (ν : Fin n → Measure Bool) [∀ v, IsProbabilityMeasure (ν v)]
    (pStar : PairingProfile Ω)
    (hsupp_pp : ∀ y, 0 < μ.real {y} → IsPartialPairing y.1)
    (hunif : ∀ y₁ y₂, IsPartialPairing y₁.1 → IsPartialPairing y₂.1 →
      intProfileOf y₁.1 y₁.2 = intProfileOf y₂.1 y₂.2 → μ.real {y₁} = μ.real {y₂})
    {H : RegPairing d n × (Fin n → Ω) × (Fin n → Bool) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hLip : IsEditLipschitz {x | 0 < μ.real {(x.1, x.2.1)} ∧
      ∀ v, 0 < (ν v).real {x.2.2 v}} L H)
    {p : IntProfile Ω}
    (hp : p ∈ (Finset.univ.filter fun y : RegPairing d n × (Fin n → Ω) => 0 < μ.real {y}).image
      fun y => intProfileOf y.1 y.2) :
    |profileCondMean p ν H - ∫ z, H (z.1.1, z.1.2, z.2) ∂(μ.prod (Measure.pi ν))| ≤
      (2 * (d : ℝ) + 2) * L * (n : ℝ) *
        (profileL1Dist (profileOfInt n p) pStar +
          ∑ y : RegPairing d n × (Fin n → Ω), μ.real {y} *
            profileL1Dist (profileOf y.1 y.2) pStar) := by
  obtain ⟨_, hprof_supp, hwP_nn, hwP_sum, hsum_by_prof⟩ := profile_fiber_decomp μ hsupp_pp hunif
  let profs : Finset (IntProfile Ω) :=
    (Finset.univ.filter fun y : RegPairing d n × (Fin n → Ω) => 0 < μ.real {y}).image
      fun y => intProfileOf y.1 y.2
  let wP (q : IntProfile Ω) : ℝ := ∑ y ∈ profileFiber d n q, μ.real {y}
  let D (y : RegPairing d n × (Fin n → Ω)) : ℝ := profileL1Dist (profileOf y.1 y.2) pStar
  let C₁ : ℝ := 2 * (d : ℝ) + 2
  have hmH_eq : ∫ z, H (z.1.1, z.1.2, z.2) ∂(μ.prod (Measure.pi ν)) =
      ∑ q ∈ profs, wP q * profileCondMean q ν H := by
    rw [integral_prod_pi_eq_sum μ ν]; exact hsum_by_prof _
  have hdiff : profileCondMean p ν H - ∫ z, H (z.1.1, z.1.2, z.2) ∂(μ.prod (Measure.pi ν)) =
      ∑ q ∈ profs, wP q * (profileCondMean p ν H - profileCondMean q ν H) := by
    rw [hmH_eq, Finset.sum_congr rfl fun q _ => mul_sub _ _ _, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hwP_sum, one_mul]
  rw [hdiff]
  calc |∑ q ∈ profs, wP q * (profileCondMean p ν H - profileCondMean q ν H)|
      ≤ ∑ q ∈ profs, |wP q * (profileCondMean p ν H - profileCondMean q ν H)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ q ∈ profs, wP q * (C₁ * L * (n : ℝ) *
          profileL1Dist (profileOfInt n p) (profileOfInt n q)) := by
        refine Finset.sum_le_sum fun q hq => ?_
        rw [abs_mul, abs_of_nonneg (hwP_nn q hq)]
        refine mul_le_mul_of_nonneg_left ?_ (hwP_nn q hq)
        exact profile_condMean_lip (hprof_supp p hp).1 (hprof_supp q hq).1 ν hL
          (fun x hx x' hx' => hLip x
            ⟨hx.1.elim (fun h => (hprof_supp p hp).2.1 _ h) (fun h => (hprof_supp q hq).2.1 _ h),
              hx.2⟩
            x' ⟨hx'.1.elim (fun h => (hprof_supp p hp).2.1 _ h)
              (fun h => (hprof_supp q hq).2.1 _ h), hx'.2⟩)
    _ ≤ ∑ q ∈ profs, wP q * (C₁ * L * (n : ℝ) *
          (profileL1Dist (profileOfInt n p) pStar + profileL1Dist (profileOfInt n q) pStar)) := by
        refine Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left ?_ (by positivity)) (hwP_nn q hq)
        have htri := profileL1Dist_triangle (profileOfInt n p) pStar (profileOfInt n q)
        rwa [profileL1Dist_symm pStar (profileOfInt n q)] at htri
    _ = C₁ * L * (n : ℝ) *
          (profileL1Dist (profileOfInt n p) pStar +
            ∑ q ∈ profs, wP q * profileL1Dist (profileOfInt n q) pStar) := by
        have hsum1 : ∑ q ∈ profs, wP q * (C₁ * L * (n : ℝ) *
              (profileL1Dist (profileOfInt n p) pStar + profileL1Dist (profileOfInt n q) pStar)) =
            (∑ q ∈ profs, wP q) * (C₁ * L * (n : ℝ) * profileL1Dist (profileOfInt n p) pStar) +
            C₁ * L * (n : ℝ) * ∑ q ∈ profs, wP q * profileL1Dist (profileOfInt n q) pStar := by
          rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun q _ => by ring
        rw [hsum1, hwP_sum, one_mul]; ring
    _ = C₁ * L * (n : ℝ) *
          (profileL1Dist (profileOfInt n p) pStar + ∑ y, μ.real {y} * D y) := by
        congr 2; rw [hsum_by_prof D]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hconstD : ∀ y ∈ profileFiber d n q, D y = profileL1Dist (profileOfInt n q) pStar :=
          fun y hy => by simp only [D, profileOf, (mem_profileFiber.mp hy).2]
        have hne : (#(profileFiber d n q) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (hprof_supp q hq).1).ne'
        rw [Finset.sum_congr rfl hconstD, Finset.sum_const, nsmul_eq_mul,
          ← mul_assoc ((#(profileFiber d n q) : ℝ)⁻¹), inv_mul_cancel₀ hne, one_mul]

/-- Variance part of Lemma E.1 for `n ≠ 0`. -/
private lemma lemma_E1_variance {d n : ℕ} (hn : n ≠ 0) {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure (RegPairing d n × (Fin n → Ω))) [IsProbabilityMeasure μ]
    (ν : Fin n → Measure Bool) [∀ v, IsProbabilityMeasure (ν v)]
    (pStar : PairingProfile Ω) {C c A : ℝ} (hC : 0 < C) (hc : 0 < c) (hA : 0 ≤ A)
    (hsupp_pp : ∀ y, 0 < μ.real {y} → IsPartialPairing y.1)
    (hunif : ∀ y₁ y₂, IsPartialPairing y₁.1 → IsPartialPairing y₂.1 →
      intProfileOf y₁.1 y₁.2 = intProfileOf y₂.1 y₂.2 → μ.real {y₁} = μ.real {y₂})
    (htail : ∀ r : ℝ, 0 < r →
      μ.real {y | r < profileL1Dist (profileOf y.1 y.2) pStar} ≤
        C * ((n : ℝ) + 1) ^ A * Real.exp (-c * (n : ℝ) * r ^ 2))
    {H : RegPairing d n × (Fin n → Ω) × (Fin n → Bool) → ℝ} {L : ℝ} (hL : 0 < L)
    (hLip : IsEditLipschitz {x | 0 < μ.real {(x.1, x.2.1)} ∧
      ∀ v, 0 < (ν v).real {x.2.2 v}} L H) :
    let C₁ : ℝ := 2 * (d : ℝ) + 2
    let B₀ : ℝ := ((Real.log (max C 1) + 3) / Real.log 2 + A) / c
    ∫ x, (H (x.1.1, x.1.2, x.2) -
        ∫ z, H (z.1.1, z.1.2, z.2) ∂(μ.prod (Measure.pi ν))) ^ 2 ∂(μ.prod (Measure.pi ν)) ≤
      (16 * C₁ ^ 2 / Real.log 2 + 8 * C₁ ^ 2 * B₀) * L ^ 2 * (n : ℝ) * Real.log ((n : ℝ) + 1) := by
  intro C₁ B₀
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn : Real.log 2 ≤ Real.log ((n : ℝ) + 1) := Real.log_le_log (by norm_num) (by linarith)
  let mH : ℝ := ∫ z, H (z.1.1, z.1.2, z.2) ∂(μ.prod (Measure.pi ν))
  let wξ (ξ : Fin n → Bool) : ℝ := ∏ v, (ν v).real {ξ v}
  have hwξ_nn : ∀ ξ, 0 ≤ wξ ξ := fun ξ => Finset.prod_nonneg fun _ _ => measureReal_nonneg
  let D (y : RegPairing d n × (Fin n → Ω)) : ℝ := profileL1Dist (profileOf y.1 y.2) pStar
  obtain ⟨hED2, hED_sq⟩ := profile_l1_moments hn μ pStar hC hc hA htail
  obtain ⟨_, hprof_supp, hwP_nn, hwP_sum, hsum_by_prof⟩ := profile_fiber_decomp μ hsupp_pp hunif
  let profs : Finset (IntProfile Ω) :=
    (Finset.univ.filter fun y : RegPairing d n × (Fin n → Ω) => 0 < μ.real {y}).image
      fun y => intProfileOf y.1 y.2
  let wP (p : IntProfile Ω) : ℝ := ∑ y ∈ profileFiber d n p, μ.real {y}
  rw [integral_prod_pi_eq_sum μ ν, hsum_by_prof]
  have hvar_split : ∑ p ∈ profs, wP p * ((#(profileFiber d n p) : ℝ)⁻¹ *
        ∑ y ∈ profileFiber d n p, ∑ ξ : Fin n → Bool, wξ ξ * (H (y.1, y.2, ξ) - mH) ^ 2) ≤
      2 * (∑ p ∈ profs, wP p * ((#(profileFiber d n p) : ℝ)⁻¹ *
        ∑ y ∈ profileFiber d n p, ∑ ξ : Fin n → Bool,
          wξ ξ * (H (y.1, y.2, ξ) - profileCondMean p ν H) ^ 2)) +
      2 * (∑ p ∈ profs, wP p * (profileCondMean p ν H - mH) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    have h1 : ∀ y ∈ profileFiber d n p, ∑ ξ : Fin n → Bool, wξ ξ * (H (y.1, y.2, ξ) - mH) ^ 2 ≤
        2 * (∑ ξ : Fin n → Bool, wξ ξ * (H (y.1, y.2, ξ) - profileCondMean p ν H) ^ 2) +
        2 * (profileCondMean p ν H - mH) ^ 2 := fun y _ => by
      calc ∑ ξ : Fin n → Bool, wξ ξ * (H (y.1, y.2, ξ) - mH) ^ 2
          ≤ ∑ ξ : Fin n → Bool, wξ ξ * (2 * (H (y.1, y.2, ξ) - profileCondMean p ν H) ^ 2 +
              2 * (profileCondMean p ν H - mH) ^ 2) :=
            Finset.sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_left
              (by nlinarith [sq_nonneg ((H (y.1, y.2, ξ) - profileCondMean p ν H) -
                (profileCondMean p ν H - mH))]) (hwξ_nn ξ)
        _ = 2 * (∑ ξ : Fin n → Bool, wξ ξ * (H (y.1, y.2, ξ) - profileCondMean p ν H) ^ 2) +
            2 * (profileCondMean p ν H - mH) ^ 2 := by
            have hsum_add : ∑ ξ : Fin n → Bool, wξ ξ *
                  (2 * (H (y.1, y.2, ξ) - profileCondMean p ν H) ^ 2 +
                    2 * (profileCondMean p ν H - mH) ^ 2) =
                2 * (∑ ξ : Fin n → Bool, wξ ξ * (H (y.1, y.2, ξ) - profileCondMean p ν H) ^ 2) +
                (∑ ξ : Fin n → Bool, wξ ξ) * (2 * (profileCondMean p ν H - mH) ^ 2) := by
              rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun ξ _ => by ring
            rw [hsum_add, show (∑ ξ : Fin n → Bool, wξ ξ) = 1 from sum_pi_bool_prob ν, one_mul]
    have hne : (#(profileFiber d n p) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (hprof_supp p hp).1).ne'
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h2
    have h3 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (#(profileFiber d n p) : ℝ)⁻¹))
      (hwP_nn p hp)
    have h4 : wP p * ((#(profileFiber d n p) : ℝ)⁻¹ *
          (2 * ∑ y ∈ profileFiber d n p, ∑ ξ, wξ ξ * (H (y.1, y.2, ξ) - profileCondMean p ν H) ^ 2 +
            #(profileFiber d n p) * (2 * (profileCondMean p ν H - mH) ^ 2))) =
        2 * (wP p * ((#(profileFiber d n p) : ℝ)⁻¹ *
          ∑ y ∈ profileFiber d n p, ∑ ξ, wξ ξ * (H (y.1, y.2, ξ) - profileCondMean p ν H) ^ 2)) +
        2 * (wP p * (profileCondMean p ν H - mH) ^ 2) := by
      field_simp [hne]
    exact h3.trans_eq h4
  have hterm1 : ∑ p ∈ profs, wP p * ((#(profileFiber d n p) : ℝ)⁻¹ *
        ∑ y ∈ profileFiber d n p, ∑ ξ : Fin n → Bool,
          wξ ξ * (H (y.1, y.2, ξ) - profileCondMean p ν H) ^ 2) ≤
      8 * C₁ ^ 2 * (n : ℝ) * L ^ 2 := by
    calc _ ≤ ∑ p ∈ profs, wP p * (8 * C₁ ^ 2 * (n : ℝ) * L ^ 2) :=
          Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
            (cond_profile_second_moment hn p (hprof_supp p hp).1 ν hL
              (fun x hx x' hx' => hLip x ⟨(hprof_supp p hp).2.1 _ hx.1, hx.2⟩
                x' ⟨(hprof_supp p hp).2.1 _ hx'.1, hx'.2⟩))
            (hwP_nn p hp)
      _ = 8 * C₁ ^ 2 * (n : ℝ) * L ^ 2 := by rw [← Finset.sum_mul, hwP_sum, one_mul]
  have hterm2 : ∑ p ∈ profs, wP p * (profileCondMean p ν H - mH) ^ 2 ≤
      4 * C₁ ^ 2 * B₀ * L ^ 2 * (n : ℝ) * Real.log ((n : ℝ) + 1) := by
    have hD2_prof : ∑ p ∈ profs, wP p * (profileL1Dist (profileOfInt n p) pStar) ^ 2 =
        ∑ y, μ.real {y} * (D y) ^ 2 := by
      rw [hsum_by_prof (fun y => (D y) ^ 2)]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hconstD : ∀ y ∈ profileFiber d n p, (D y) ^ 2 =
          (profileL1Dist (profileOfInt n p) pStar) ^ 2 := fun y hy => by
        simp only [D, profileOf, (mem_profileFiber.mp hy).2]
      have hne : (#(profileFiber d n p) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (hprof_supp p hp).1).ne'
      rw [Finset.sum_congr rfl hconstD, Finset.sum_const, nsmul_eq_mul,
        ← mul_assoc ((#(profileFiber d n p) : ℝ)⁻¹), inv_mul_cancel₀ hne, one_mul]
    calc ∑ p ∈ profs, wP p * (profileCondMean p ν H - mH) ^ 2
        ≤ ∑ p ∈ profs, wP p * (2 * (C₁ * L * (n : ℝ)) ^ 2 *
            ((profileL1Dist (profileOfInt n p) pStar) ^ 2 + (∑ y, μ.real {y} * D y) ^ 2)) := by
          refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (hwP_nn p hp)
          have hdev := cond_mean_dev_bound μ ν pStar hsupp_pp hunif hL.le hLip hp
          have hsq : (profileCondMean p ν H - mH) ^ 2 ≤
              (C₁ * L * (n : ℝ) * (profileL1Dist (profileOfInt n p) pStar +
                ∑ y, μ.real {y} * D y)) ^ 2 := by
            rw [← sq_abs (profileCondMean p ν H - mH)]
            exact pow_le_pow_left₀ (abs_nonneg _) hdev 2
          nlinarith [sq_nonneg (profileL1Dist (profileOfInt n p) pStar - ∑ y, μ.real {y} * D y),
            sq_nonneg (C₁ * L * (n : ℝ))]
      _ = 2 * (C₁ * L * (n : ℝ)) ^ 2 *
            ((∑ y, μ.real {y} * (D y) ^ 2) + (∑ y, μ.real {y} * D y) ^ 2) := by
          rw [← hD2_prof]
          have hsum_add : ∑ p ∈ profs, wP p * (2 * (C₁ * L * (n : ℝ)) ^ 2 *
                ((profileL1Dist (profileOfInt n p) pStar) ^ 2 + (∑ y, μ.real {y} * D y) ^ 2)) =
              2 * (C₁ * L * (n : ℝ)) ^ 2 *
                (∑ p ∈ profs, wP p * (profileL1Dist (profileOfInt n p) pStar) ^ 2) +
              (∑ p ∈ profs, wP p) * (2 * (C₁ * L * (n : ℝ)) ^ 2 * (∑ y, μ.real {y} * D y) ^ 2) := by
            rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun p _ => by ring
          rw [hsum_add, hwP_sum, one_mul]; ring
      _ ≤ 4 * (C₁ * L * (n : ℝ)) ^ 2 * (B₀ * Real.log ((n : ℝ) + 1) / (n : ℝ)) := by
          nlinarith [sq_nonneg (C₁ * L * (n : ℝ))]
      _ = 4 * C₁ ^ 2 * B₀ * L ^ 2 * (n : ℝ) * Real.log ((n : ℝ) + 1) := by
          field_simp [hn_pos.ne']
  have hlog1 : 1 ≤ Real.log ((n : ℝ) + 1) / Real.log 2 := (one_le_div hlog2).mpr hlogn
  have hterm1' : 16 * C₁ ^ 2 * (n : ℝ) * L ^ 2 ≤
      (16 * C₁ ^ 2 / Real.log 2) * L ^ 2 * (n : ℝ) * Real.log ((n : ℝ) + 1) := by
    have hnn : 0 ≤ 16 * C₁ ^ 2 * (n : ℝ) * L ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hlog1 hnn
    have hr : 16 * C₁ ^ 2 * (n : ℝ) * L ^ 2 * (Real.log ((n : ℝ) + 1) / Real.log 2) =
        16 * C₁ ^ 2 / Real.log 2 * L ^ 2 * (n : ℝ) * Real.log ((n : ℝ) + 1) := by ring
    linarith
  have hV_eq : (16 * C₁ ^ 2 / Real.log 2 + 8 * C₁ ^ 2 * B₀) * L ^ 2 * (n : ℝ) *
        Real.log ((n : ℝ) + 1) =
      (16 * C₁ ^ 2 / Real.log 2) * L ^ 2 * (n : ℝ) * Real.log ((n : ℝ) + 1) +
      2 * (4 * C₁ ^ 2 * B₀ * L ^ 2 * (n : ℝ) * Real.log ((n : ℝ) + 1)) := by ring
  linarith

/-- Exponential tail part of Lemma E.1 for `n ≠ 0`. -/
private lemma lemma_E1_tail {d n : ℕ} (hn : n ≠ 0) {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure (RegPairing d n × (Fin n → Ω))) [IsProbabilityMeasure μ]
    (ν : Fin n → Measure Bool) [∀ v, IsProbabilityMeasure (ν v)]
    (pStar : PairingProfile Ω) {C c A : ℝ} (hC : 0 < C) (hc : 0 < c) (hA : 0 ≤ A)
    (hsupp_pp : ∀ y, 0 < μ.real {y} → IsPartialPairing y.1)
    (hunif : ∀ y₁ y₂, IsPartialPairing y₁.1 → IsPartialPairing y₂.1 →
      intProfileOf y₁.1 y₁.2 = intProfileOf y₂.1 y₂.2 → μ.real {y₁} = μ.real {y₂})
    (htail : ∀ r : ℝ, 0 < r →
      μ.real {y | r < profileL1Dist (profileOf y.1 y.2) pStar} ≤
        C * ((n : ℝ) + 1) ^ A * Real.exp (-c * (n : ℝ) * r ^ 2))
    {H : RegPairing d n × (Fin n → Ω) × (Fin n → Bool) → ℝ} {L : ℝ} (hL : 0 < L)
    (hLip : IsEditLipschitz {x | 0 < μ.real {(x.1, x.2.1)} ∧
      ∀ v, 0 < (ν v).real {x.2.2 v}} L H)
    {a : ℝ} (ha : 0 < a)
    (hqK : max 1 (max (16 * (2 * (d : ℝ) + 2) ^ 2 *
        (((Real.log (max C 1) + 3) / Real.log 2 + A) / c))
        (32 * A * (2 * (d : ℝ) + 2) ^ 2 / c)) * Real.log ((n : ℝ) + 1) ≤
      (n : ℝ) * a ^ 2 / L ^ 2) :
    (μ.prod (Measure.pi ν)).real
        {x | a * (n : ℝ) < |H (x.1.1, x.1.2, x.2) -
          ∫ z, H (z.1.1, z.1.2, z.2) ∂(μ.prod (Measure.pi ν))|} ≤
      (2 + C) * Real.exp (-min (1 / (8 * (2 * (d : ℝ) + 2) ^ 2))
        (c / (32 * (2 * (d : ℝ) + 2) ^ 2)) * ((n : ℝ) * a ^ 2 / L ^ 2)) := by
  let C₁ : ℝ := 2 * (d : ℝ) + 2
  have hC₁ : 0 < C₁ := by positivity
  let B₀ : ℝ := ((Real.log (max C 1) + 3) / Real.log 2 + A) / c
  let c' : ℝ := min (1 / (8 * C₁ ^ 2)) (c / (32 * C₁ ^ 2))
  let q : ℝ := (n : ℝ) * a ^ 2 / L ^ 2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn_pos : 0 < Real.log ((n : ℝ) + 1) :=
    lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) (by linarith))
  let P := μ.prod (Measure.pi ν)
  let mH : ℝ := ∫ z, H (z.1.1, z.1.2, z.2) ∂P
  let wξ (ξ : Fin n → Bool) : ℝ := ∏ v, (ν v).real {ξ v}
  have hwξ_nn : ∀ ξ, 0 ≤ wξ ξ := fun ξ => Finset.prod_nonneg fun _ _ => measureReal_nonneg
  let D (y : RegPairing d n × (Fin n → Ω)) : ℝ := profileL1Dist (profileOf y.1 y.2) pStar
  have hD_nn : ∀ y, 0 ≤ D y := fun y => profileL1Dist_nonneg _ _
  obtain ⟨hED2, hED_sq⟩ := profile_l1_moments hn μ pStar hC hc hA htail
  obtain ⟨hprof_mem, hprof_supp, hwP_nn, hwP_sum, hsum_by_prof⟩ :=
    profile_fiber_decomp μ hsupp_pp hunif
  let profs : Finset (IntProfile Ω) :=
    (Finset.univ.filter fun y : RegPairing d n × (Fin n → Ω) => 0 < μ.real {y}).image
      fun y => intProfileOf y.1 y.2
  let wP (p : IntProfile Ω) : ℝ := ∑ y ∈ profileFiber d n p, μ.real {y}
  have hED_le : ∑ y, μ.real {y} * D y ≤ a / (4 * C₁ * L) := by
    have hK1 : 16 * C₁ ^ 2 * B₀ * Real.log ((n : ℝ) + 1) ≤ q :=
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hlogn_pos.le).trans
        hqK
    have hsq : (∑ y, μ.real {y} * D y) ^ 2 ≤ (a / (4 * C₁ * L)) ^ 2 := by
      refine (hED_sq.trans hED2).trans ?_
      rw [div_pow, div_le_div_iff₀ hn_pos (by positivity)]
      have hK1' : 16 * C₁ ^ 2 * B₀ * Real.log ((n : ℝ) + 1) * L ^ 2 ≤ (n : ℝ) * a ^ 2 :=
        (le_div_iff₀ (sq_pos_of_pos hL)).mp hK1
      nlinarith
    nlinarith [sq_nonneg ((∑ y, μ.real {y} * D y) - a / (4 * C₁ * L)),
      Finset.sum_nonneg (s := Finset.univ) (f := fun y => μ.real {y} * D y) fun y _ =>
        mul_nonneg measureReal_nonneg (hD_nn y),
      div_nonneg ha.le (by positivity : (0 : ℝ) ≤ 4 * C₁ * L)]
  have htail_split : P.real {x | a * (n : ℝ) < |H (x.1.1, x.1.2, x.2) - mH|} ≤
      μ.real {y | a / (4 * C₁ * L) < D y} +
      ∑ p ∈ profs, wP p * ((uniformOn (profileFiber d n p :
          Set (RegPairing d n × (Fin n → Ω)))).prod (Measure.pi ν)).real
        {x | a * (n : ℝ) / 2 ≤ |H (x.1.1, x.1.2, x.2) - profileCondMean p ν H|} := by
    rw [measureReal_setOf_eq_sum P, Finset.sum_filter, Fintype.sum_prod_type]
    have hP_sum : ∑ y : RegPairing d n × (Fin n → Ω), ∑ ξ : Fin n → Bool,
          (if a * (n : ℝ) < |H (y.1, y.2, ξ) - mH| then P.real {(y, ξ)} else 0) =
        ∑ y : RegPairing d n × (Fin n → Ω), μ.real {y} *
          ∑ ξ : Fin n → Bool, if a * (n : ℝ) < |H (y.1, y.2, ξ) - mH| then wξ ξ else 0 :=
      Finset.sum_congr rfl fun y _ => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ξ _ => ?_
        simp only [P, prod_pi_real_singleton, wξ, mul_ite, mul_zero]
    rw [hP_sum]
    have hpt : ∀ y : RegPairing d n × (Fin n → Ω),
        μ.real {y} * (∑ ξ : Fin n → Bool,
            if a * (n : ℝ) < |H (y.1, y.2, ξ) - mH| then wξ ξ else 0) ≤
        (if a / (4 * C₁ * L) < D y then μ.real {y} else 0) +
        μ.real {y} * (∑ ξ : Fin n → Bool,
            if a * (n : ℝ) / 2 ≤ |H (y.1, y.2, ξ) - profileCondMean (intProfileOf y.1 y.2) ν H|
            then wξ ξ else 0) := fun y => by
      by_cases hy0 : 0 < μ.real {y}
      · by_cases hDy : a / (4 * C₁ * L) < D y
        · simp only [hDy, ↓reduceIte]
          have h1 : ∑ ξ : Fin n → Bool,
              (if a * (n : ℝ) < |H (y.1, y.2, ξ) - mH| then wξ ξ else 0) ≤ 1 :=
            (Finset.sum_le_sum fun ξ _ => by
              split_ifs <;> [exact le_rfl; exact hwξ_nn ξ]).trans_eq (sum_pi_bool_prob ν)
          have h2 : 0 ≤ μ.real {y} * ∑ ξ : Fin n → Bool,
              if a * (n : ℝ) / 2 ≤ |H (y.1, y.2, ξ) - profileCondMean (intProfileOf y.1 y.2) ν H|
              then wξ ξ else 0 := mul_nonneg measureReal_nonneg (Finset.sum_nonneg fun ξ _ => by
                split_ifs <;> [exact hwξ_nn ξ; exact le_rfl])
          nlinarith
        · simp only [hDy, ↓reduceIte, zero_add]
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ _ => ?_) measureReal_nonneg
          by_cases hH : a * (n : ℝ) < |H (y.1, y.2, ξ) - mH|
          · have hp_mem : intProfileOf y.1 y.2 ∈ profs := (hprof_mem y hy0).1
            have hdev := cond_mean_dev_bound μ ν pStar hsupp_pp hunif hL.le hLip hp_mem
            have hDy' : profileL1Dist (profileOfInt n (intProfileOf y.1 y.2)) pStar ≤
                a / (4 * C₁ * L) := not_lt.mp hDy
            have hm_le : |profileCondMean (intProfileOf y.1 y.2) ν H - mH| ≤ a * (n : ℝ) / 2 := by
              have h1 : profileL1Dist (profileOfInt n (intProfileOf y.1 y.2)) pStar +
                  ∑ z, μ.real {z} * D z ≤ a / (2 * C₁ * L) := by
                have : a / (4 * C₁ * L) + a / (4 * C₁ * L) = a / (2 * C₁ * L) := by ring
                linarith
              calc |profileCondMean (intProfileOf y.1 y.2) ν H - mH|
                  ≤ C₁ * L * (n : ℝ) * (a / (2 * C₁ * L)) :=
                    hdev.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
                _ = a * (n : ℝ) / 2 := by field_simp [hC₁.ne', hL.ne']
            have hcond : a * (n : ℝ) / 2 ≤
                |H (y.1, y.2, ξ) - profileCondMean (intProfileOf y.1 y.2) ν H| := by
              have htri := abs_sub_le (H (y.1, y.2, ξ))
                (profileCondMean (intProfileOf y.1 y.2) ν H) mH
              linarith
            simp [hH, hcond]
          · simp only [hH, ↓reduceIte]; split_ifs <;> [exact hwξ_nn ξ; exact le_rfl]
      · have h0 : μ.real {y} = 0 := le_antisymm (not_lt.mp hy0) measureReal_nonneg
        simp [h0]
    refine (Finset.sum_le_sum fun y _ => hpt y).trans ?_
    rw [Finset.sum_add_distrib]
    refine add_le_add ?_ ?_
    · rw [measureReal_setOf_eq_sum μ, Finset.sum_filter]
    · rw [hsum_by_prof]
      refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (hwP_nn p hp)
      have : IsProbabilityMeasure
          (uniformOn (profileFiber d n p : Set (RegPairing d n × (Fin n → Ω)))) :=
        isProbabilityMeasure_uniformOn (profileFiber d n p).finite_toSet (hprof_supp p hp).1
      rw [measureReal_setOf_eq_sum, Finset.sum_filter, Fintype.sum_prod_type]
      have hR : ∑ y : RegPairing d n × (Fin n → Ω), ∑ ξ : Fin n → Bool,
            (if a * (n : ℝ) / 2 ≤ |H (y.1, y.2, ξ) - profileCondMean p ν H| then
              ((uniformOn (profileFiber d n p : Set (RegPairing d n × (Fin n → Ω)))).prod
                (Measure.pi ν)).real {(y, ξ)} else 0) =
          (#(profileFiber d n p) : ℝ)⁻¹ * ∑ y ∈ profileFiber d n p, ∑ ξ : Fin n → Bool,
            if a * (n : ℝ) / 2 ≤ |H (y.1, y.2, ξ) - profileCondMean p ν H| then wξ ξ else 0 := by
        rw [Finset.mul_sum]
        have hF : ∑ y ∈ profileFiber d n p, (#(profileFiber d n p) : ℝ)⁻¹ *
              ∑ ξ : Fin n → Bool,
                (if a * (n : ℝ) / 2 ≤ |H (y.1, y.2, ξ) - profileCondMean p ν H| then wξ ξ else 0) =
            ∑ y : RegPairing d n × (Fin n → Ω), if y ∈ profileFiber d n p then
              (#(profileFiber d n p) : ℝ)⁻¹ * ∑ ξ : Fin n → Bool,
                (if a * (n : ℝ) / 2 ≤ |H (y.1, y.2, ξ) - profileCondMean p ν H| then wξ ξ else 0)
              else 0 := by rw [← Finset.sum_filter]; congr 1; ext y; simp
        rw [hF]; refine Finset.sum_congr rfl fun y _ => ?_
        simp only [prod_pi_real_singleton, uniformOn_finset_real_singleton, wξ]
        by_cases hy : y ∈ profileFiber d n p
        · simp [hy, Finset.mul_sum, mul_ite]
        · simp [hy]
      rw [hR]; refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y hy => ?_) (by positivity)
      rw [(mem_profileFiber.mp hy).2]
  have hterm_prof : μ.real {y | a / (4 * C₁ * L) < D y} ≤ C * Real.exp (-c' * q) := by
    have h1 := htail (a / (4 * C₁ * L)) (by positivity)
    have hK2 : 32 * A * C₁ ^ 2 / c * Real.log ((n : ℝ) + 1) ≤ q :=
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hlogn_pos.le).trans
        hqK
    have hAlog : A * Real.log ((n : ℝ) + 1) ≤ c * q / (32 * C₁ ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have hK2' : 32 * A * C₁ ^ 2 * Real.log ((n : ℝ) + 1) / c ≤ q := by
        simpa [div_mul_eq_mul_div] using hK2
      have := (div_le_iff₀ hc).mp hK2'
      linarith
    have hpow : ((n : ℝ) + 1) ^ A = Real.exp (A * Real.log ((n : ℝ) + 1)) := by
      rw [Real.rpow_def_of_pos (by positivity)]; ring_nf
    have harg : -c * (n : ℝ) * (a / (4 * C₁ * L)) ^ 2 = -(c * q / (16 * C₁ ^ 2)) := by
      simp only [q]; field_simp [hC₁.ne', hL.ne']; ring
    refine h1.trans ?_
    rw [hpow, harg, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le
    have hc' : c' ≤ c / (32 * C₁ ^ 2) := min_le_right _ _
    have hqnn : 0 ≤ q := by positivity
    have hcq : c' * q ≤ c * q / (32 * C₁ ^ 2) :=
      (mul_le_mul_of_nonneg_right hc' hqnn).trans_eq (by ring)
    have hhalf : c * q / (16 * C₁ ^ 2) = 2 * (c * q / (32 * C₁ ^ 2)) := by ring
    linarith
  have hterm_cond : ∑ p ∈ profs, wP p * ((uniformOn (profileFiber d n p :
          Set (RegPairing d n × (Fin n → Ω)))).prod (Measure.pi ν)).real
        {x | a * (n : ℝ) / 2 ≤ |H (x.1.1, x.1.2, x.2) - profileCondMean p ν H|} ≤
      2 * Real.exp (-c' * q) := by
    calc _ ≤ ∑ p ∈ profs, wP p * (2 * Real.exp (-c' * q)) := by
          refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (hwP_nn p hp)
          have h46 := cond_profile_concentration hn p (hprof_supp p hp).1 ν hL
            (fun x hx x' hx' => hLip x ⟨(hprof_supp p hp).2.1 _ hx.1, hx.2⟩
              x' ⟨(hprof_supp p hp).2.1 _ hx'.1, hx'.2⟩)
            (by positivity : (0 : ℝ) ≤ a * (n : ℝ) / 2)
          refine h46.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
          have harg : -(a * (n : ℝ) / 2) ^ 2 / (2 * (C₁ ^ 2 * (n : ℝ) * L ^ 2)) =
              -(q / (8 * C₁ ^ 2)) := by
            simp only [q]; field_simp [hn_pos.ne', hC₁.ne', hL.ne']; ring
          have hc' : c' ≤ 1 / (8 * C₁ ^ 2) := min_le_left _ _
          have hqnn : 0 ≤ q := by positivity
          have hcq : c' * q ≤ q / (8 * C₁ ^ 2) :=
            (mul_le_mul_of_nonneg_right hc' hqnn).trans_eq (by ring)
          change -(a * (n : ℝ) / 2) ^ 2 / (2 * (C₁ ^ 2 * (n : ℝ) * L ^ 2)) ≤ -c' * q
          rw [harg]; linarith
      _ = 2 * Real.exp (-c' * q) := by rw [← Finset.sum_mul, hwP_sum, one_mul]
  change P.real {x | a * (n : ℝ) < |H (x.1.1, x.1.2, x.2) - mH|} ≤ (2 + C) * Real.exp (-c' * q)
  linarith

/-- **Lemma E.1 (`lem:profile-concentration`, Appendix E.1, Eq. 45)**: for any probability law `μ`
on partial pairings and spin assignments that is uniform on every profile fiber and satisfies a
sub-Gaussian profile tail around `pStar`, and any independent product mark law `ν`, every
`L`-edit-Lipschitz observable `H` on supported realizations satisfies both an
`O(L² n log(n + 1))` variance bound and an exponential tail bound for `n a² / L² ≥ K log(n + 1)`. -/
theorem lemma_E1_profile_concentration {d : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {C c A : ℝ} (hC : 0 < C) (hc : 0 < c) (hA : 0 ≤ A) :
    ∃ C' c' K V : ℝ, 0 < C' ∧ 0 < c' ∧ 0 < K ∧ 0 < V ∧
      ∀ {n : ℕ} (μ : Measure (RegPairing d n × (Fin n → Ω))) [IsProbabilityMeasure μ]
        (ν : Fin n → Measure Bool) [∀ v, IsProbabilityMeasure (ν v)]
        (pStar : PairingProfile Ω),
        (∀ y, 0 < μ.real {y} → IsPartialPairing y.1) →
        (∀ y₁ y₂, IsPartialPairing y₁.1 → IsPartialPairing y₂.1 →
          intProfileOf y₁.1 y₁.2 = intProfileOf y₂.1 y₂.2 → μ.real {y₁} = μ.real {y₂}) →
        (∀ r : ℝ, 0 < r →
          μ.real {y | r < profileL1Dist (profileOf y.1 y.2) pStar} ≤
            C * ((n : ℝ) + 1) ^ A * Real.exp (-c * (n : ℝ) * r ^ 2)) →
        ∀ {H : RegPairing d n × (Fin n → Ω) × (Fin n → Bool) → ℝ} {L : ℝ},
          0 < L →
          IsEditLipschitz {x | 0 < μ.real {(x.1, x.2.1)} ∧
            ∀ v, 0 < (ν v).real {x.2.2 v}} L H →
          (∫ x, (H (x.1.1, x.1.2, x.2) -
              ∫ z, H (z.1.1, z.1.2, z.2) ∂(μ.prod (Measure.pi ν))) ^ 2
              ∂(μ.prod (Measure.pi ν)) ≤
            V * L ^ 2 * (n : ℝ) * Real.log ((n : ℝ) + 1)) ∧
          (∀ a : ℝ, 0 < a →
            K * Real.log ((n : ℝ) + 1) ≤ (n : ℝ) * a ^ 2 / L ^ 2 →
            (μ.prod (Measure.pi ν)).real
                {x | a * (n : ℝ) < |H (x.1.1, x.1.2, x.2) -
                  ∫ z, H (z.1.1, z.1.2, z.2) ∂(μ.prod (Measure.pi ν))|} ≤
              C' * Real.exp (-c' * ((n : ℝ) * a ^ 2 / L ^ 2))) := by
  let C₁ : ℝ := 2 * (d : ℝ) + 2
  have hC₁ : 0 < C₁ := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let B₀ : ℝ := ((Real.log (max C 1) + 3) / Real.log 2 + A) / c
  have hB₀ : 0 < B₀ := by
    have : 0 ≤ Real.log (max C 1) := Real.log_nonneg (le_max_right C 1)
    positivity
  refine ⟨2 + C, min (1 / (8 * C₁ ^ 2)) (c / (32 * C₁ ^ 2)),
    max 1 (max (16 * C₁ ^ 2 * B₀) (32 * A * C₁ ^ 2 / c)),
    16 * C₁ ^ 2 / Real.log 2 + 8 * C₁ ^ 2 * B₀,
    by positivity, lt_min (by positivity) (by positivity),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), by positivity, ?_⟩
  intro n μ hμ ν hν pStar hsupp_pp hunif htail H L hL hLip
  by_cases hn : n = 0
  · subst hn
    have hsub : Subsingleton ((RegPairing d 0 × (Fin 0 → Ω)) × (Fin 0 → Bool)) :=
      ⟨fun x y => Prod.ext (Prod.ext (Equiv.ext fun u => Fin.elim0 u.1)
        (funext fun v => Fin.elim0 v)) (funext fun v => Fin.elim0 v)⟩
    let P := μ.prod (Measure.pi ν)
    let mH : ℝ := ∫ z, H (z.1.1, z.1.2, z.2) ∂P
    have hconst : ∀ x : (RegPairing d 0 × (Fin 0 → Ω)) × (Fin 0 → Bool),
        H (x.1.1, x.1.2, x.2) = mH := fun x => by
      have hEq : (fun z : (RegPairing d 0 × (Fin 0 → Ω)) × (Fin 0 → Bool) =>
          H (z.1.1, z.1.2, z.2)) = fun _ => H (x.1.1, x.1.2, x.2) :=
        funext fun z => by rw [Subsingleton.elim z x]
      simp [mH, hEq]
    refine ⟨?_, fun a _ _ => ?_⟩
    · have : (fun x : (RegPairing d 0 × (Fin 0 → Ω)) × (Fin 0 → Bool) =>
          (H (x.1.1, x.1.2, x.2) - mH) ^ 2) = fun _ => 0 := funext fun x => by simp [hconst x]
      simp [P, mH, this]
    · have hempty : {x : (RegPairing d 0 × (Fin 0 → Ω)) × (Fin 0 → Bool) |
          a * (0 : ℕ) < |H (x.1.1, x.1.2, x.2) - mH|} = ∅ := by
        ext x; simp [hconst x]
      change P.real {x | a * (0 : ℕ) < |H (x.1.1, x.1.2, x.2) - mH|} ≤ _
      rw [hempty, measureReal_empty]; positivity
  · exact ⟨lemma_E1_variance hn μ ν pStar hC hc hA hsupp_pp hunif htail hL hLip,
      fun a ha hqK => lemma_E1_tail hn μ ν pStar hC hc hA hsupp_pp hunif htail hL hLip ha hqK⟩

end LemmaE1

end Papers.arxiv_2610_40510
