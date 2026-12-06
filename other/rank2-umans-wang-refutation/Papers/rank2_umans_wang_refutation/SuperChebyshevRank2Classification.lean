module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Papers.rank2_umans_wang_refutation.PrimeBandRosser
public import Papers.rank2_umans_wang_refutation.Rank2LatticeGeometry
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

import Papers.rank2_umans_wang_refutation.TriplePrimeRank2Potential
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Four-Way Pair Classification, Shrunken-Box Incidence, and Asymptotic Prime-Band Helpers

This internal module supplies the finite combinatorial and asymptotic prime-band machinery used
by `SuperChebyshevRank2Refutation`:

* `Papers.rank2_umans_wang_refutation.four_way_pair_classification`: pure finite classification
  of heavy prime pairs `M ⊆ P₁ × P₂` into `M_2`, `M_{1d}`, `M_{1b}`, and `M_{1a}`.
* `Papers.rank2_umans_wang_refutation.dyadic_direction_bucket` and `heavy_pairs_extract`:
  dyadic bucketing over shrunken primitive-direction boxes and heavy-pair averaging.
* `Papers.rank2_umans_wang_refutation.shrunken_box_sum_deg_le` and `shrunken_box_codeg_le`:
  shrunken-box degree-sum and pairwise codegree upper bounds.
* `Papers.rank2_umans_wang_refutation.eventually_polylog_rpow_lt`,
  `eventually_band_divisors_const_le`, `eventually_filtered_band_card_bounds`,
  `eventually_bands_disjoint`, `eventually_log_divisor_cap_le`: Rosser (1941) asymptotic helpers.
-/

public section

namespace Papers.rank2_umans_wang_refutation

open scoped BigOperators

/-! ### Kernel Projection and Primitive Direction Box Helpers -/

/-- Kernel-shift boundary-strip bound: if `a₁ * dx + a₂ * dy = 0` with `0 < dx` and `0 < dy`,
then `f(x, y) = c + a₁ * x + a₂ * y` takes at most `dx * L₂ + L₁ * dy` distinct values on
`[0, L₁) × [0, L₂)`. -/
theorem card_image_le_of_kernel_vec {L₁ L₂ dx dy : ℕ} {c a₁ a₂ : ℤ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hker : a₁ * (dx : ℤ) + a₂ * (dy : ℤ) = 0) :
    ((Finset.range L₁ ×ˢ Finset.range L₂).image
      fun u ↦ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)).card ≤ dx * L₂ + L₁ * dy := by
  let B := Finset.range L₁ ×ˢ Finset.range L₂
  let f : ℕ × ℕ → ℤ := fun u ↦ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)
  let proj : ℕ × ℕ → ℕ × ℕ := fun u ↦
    let k := min (u.1 / dx) (u.2 / dy); (u.1 - k * dx, u.2 - k * dy)
  let Strip : Finset (ℕ × ℕ) :=
    (Finset.range dx ×ˢ Finset.range L₂) ∪ (Finset.range L₁ ×ˢ Finset.range dy)
  have hsub : B.image f ⊆ Strip.image f := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
    rcases Finset.mem_product.mp hu with ⟨hu1, hu2⟩
    have h1 : u.1 < L₁ := Finset.mem_range.mp hu1
    have h2 : u.2 < L₂ := Finset.mem_range.mp hu2
    set k := min (u.1 / dx) (u.2 / dy)
    have hk1 : k * dx ≤ u.1 :=
      (Nat.mul_le_mul_right dx (min_le_left _ _)).trans (Nat.div_mul_le_self u.1 dx)
    have hk2 : k * dy ≤ u.2 :=
      (Nat.mul_le_mul_right dy (min_le_right _ _)).trans (Nat.div_mul_le_self u.2 dy)
    have hmem : proj u ∈ Strip := by
      simp only [Strip, proj, Finset.mem_union, Finset.mem_product, Finset.mem_range]
      by_cases hle : u.1 / dx ≤ u.2 / dy
      · left
        have hdm := Nat.div_add_mod u.1 dx; have hml := Nat.mod_lt u.1 hdx
        rw [mul_comm] at hdm; rw [min_eq_left hle]; exact ⟨by omega, by omega⟩
      · right
        have hdm := Nat.div_add_mod u.2 dy; have hml := Nat.mod_lt u.2 hdy
        rw [mul_comm] at hdm; rw [min_eq_right (by omega)]; exact ⟨by omega, by omega⟩
    refine Finset.mem_image.mpr ⟨proj u, hmem, ?_⟩
    dsimp only [f, proj]
    rw [Nat.cast_sub hk1, Nat.cast_mul, Nat.cast_sub hk2, Nat.cast_mul]
    have hdiff : (c + a₁ * ((u.1 : ℤ) - (k : ℤ) * (dx : ℤ)) +
        a₂ * ((u.2 : ℤ) - (k : ℤ) * (dy : ℤ))) -
        (c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)) =
        -(k : ℤ) * (a₁ * (dx : ℤ) + a₂ * (dy : ℤ)) := by ring
    rw [hker, mul_zero] at hdiff; linarith
  calc (B.image f).card ≤ (Strip.image f).card := Finset.card_le_card hsub
    _ ≤ Strip.card := Finset.card_image_le
    _ ≤ (Finset.range dx ×ˢ Finset.range L₂).card + (Finset.range L₁ ×ˢ Finset.range dy).card :=
        Finset.card_union_le _ _
    _ = dx * L₂ + L₁ * dy := by simp only [Finset.card_product, Finset.card_range]

/-- Finite set of non-axis canonical primitive direction vectors `(dx, dy)` with
`1 ≤ dx ≤ A` and `1 ≤ |dy| ≤ B`. -/
@[expose] def nonAxisPrimDirs (A B : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (1 : ℤ) (A : ℤ) ×ˢ
    (Finset.Icc (-(B : ℤ)) (-1) ∪ Finset.Icc (1 : ℤ) (B : ℤ))).filter
    fun v ↦ Int.gcd v.1 v.2 = 1 ∧ (0 < v.1 ∨ (v.1 = 0 ∧ 0 < v.2))

/-- Finite set of all canonical primitive direction vectors `(dx, dy)` with
`|dx| ≤ A` and `|dy| ≤ B`, including `(1, 0)` and `(0, 1)`. -/
@[expose] def primDirsInBox (A B : ℕ) : Finset (ℤ × ℤ) :=
  ({((0 : ℤ), (1 : ℤ)), ((1 : ℤ), (0 : ℤ))} ∪
    (Finset.Icc (1 : ℤ) (A : ℤ) ×ˢ
      (Finset.Icc (-(B : ℤ)) (-1) ∪ Finset.Icc (1 : ℤ) (B : ℤ)))).filter
    fun v ↦ Int.gcd v.1 v.2 = 1 ∧ (0 < v.1 ∨ (v.1 = 0 ∧ 0 < v.2))

/-- Membership characterization for `primDirsInBox`. -/
theorem mem_primDirsInBox_of_bounds {A B : ℕ} {d : ℤ × ℤ}
    (hprim : IsPrimDir d) (h1 : d.1.natAbs ≤ A) (h2 : d.2.natAbs ≤ B) :
    d ∈ primDirsInBox A B := by
  refine Finset.mem_filter.mpr ⟨?_, hprim⟩
  by_cases hx0 : d.1 = 0
  · have : 0 < d.2 := by rcases hprim.2 with h | ⟨_, h⟩ <;> omega
    have : d.2.natAbs = 1 := by have := hprim.1; rw [hx0] at this; simpa [Int.gcd] using this
    rw [show d = (0, 1) from Prod.ext hx0 (by omega)]; simp
  · by_cases hy0 : d.2 = 0
    · have : 0 < d.1 := by rcases hprim.2 with h | ⟨h, _⟩ <;> omega
      have : d.1.natAbs = 1 := by have := hprim.1; rw [hy0] at this; simpa [Int.gcd] using this
      rw [show d = (1, 0) from Prod.ext (by omega) hy0]; simp
    · apply Finset.mem_union_right
      have hx_pos : 0 < d.1 := by rcases hprim.2 with h | ⟨h, _⟩ <;> omega
      refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      by_cases hy_pos : 0 < d.2
      · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)

/-- Cardinality upper bound `(nonAxisPrimDirs A B).card ≤ 2 * A * B`. -/
theorem card_nonAxisPrimDirs_le (A B : ℕ) : (nonAxisPrimDirs A B).card ≤ 2 * A * B := by
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finset.card_product]
  have h1 : (Finset.Icc (1 : ℤ) (A : ℤ)).card = A := by simp [Int.card_Icc]
  have h2 : (Finset.Icc (-(B : ℤ)) (-1) ∪ Finset.Icc (1 : ℤ) (B : ℤ)).card ≤ 2 * B := by
    refine (Finset.card_union_le _ _).trans ?_
    have ha : (Finset.Icc (-(B : ℤ)) (-1)).card = B := by rw [Int.card_Icc]; omega
    have hb : (Finset.Icc (1 : ℤ) (B : ℤ)).card = B := by simp [Int.card_Icc]
    omega
  rw [h1]; nlinarith

/-- Cardinality upper bound `(primDirsInBox A B).card ≤ 2 + 2 * A * B`. -/
theorem card_primDirsInBox_le (A B : ℕ) : (primDirsInBox A B).card ≤ 2 + 2 * A * B := by
  have hsub : primDirsInBox A B ⊆
      {((0 : ℤ), (1 : ℤ)), ((1 : ℤ), (0 : ℤ))} ∪ nonAxisPrimDirs A B := fun d hd ↦ by
    rcases Finset.mem_filter.mp hd with ⟨hu, hp⟩
    rcases Finset.mem_union.mp hu with h1 | h2
    · exact Finset.mem_union_left _ h1
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h2, hp⟩)
  have hax : ({((0 : ℤ), (1 : ℤ)), ((1 : ℤ), (0 : ℤ))} : Finset (ℤ × ℤ)).card ≤ 2 := by decide
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add hax (card_nonAxisPrimDirs_le A B)))

/-! ### Asymptotic Polylog and Prime-Band Helpers -/

/-- Eventual polylogarithmic domination `(log n) ^ k * n ^ γ₁ < c * n ^ γ₂` for `γ₁ < γ₂`. -/
theorem eventually_polylog_rpow_lt (k : ℕ) {c γ₁ γ₂ : ℝ} (hc : 0 < c) (hγ : γ₁ < γ₂) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ γ₁ < c * (n : ℝ) ^ γ₂ := by
  cases k with
  | zero =>
    filter_upwards [eventually_rpow_lt_const_mul_rpow hc hγ] with n h
    simpa only [pow_zero, one_mul] using h
  | succ m =>
    set δ := (γ₂ - γ₁) / (2 * ((m + 1 : ℕ) : ℝ))
    have hδ : 0 < δ := by positivity
    have hlog := (isLittleO_log_rpow_atTop hδ).bound (by norm_num : (0 : ℝ) < 1)
    filter_upwards [Filter.eventually_ge_atTop (4 : ℕ), tendsto_natCast_atTop_atTop.eventually hlog,
      eventually_rpow_lt_const_mul_rpow (γ₁ := γ₁ + (γ₂ - γ₁) / 2) (γ₂ := γ₂) hc (by linarith)]
      with n hn hln hpow
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    rw [Real.norm_of_nonneg hlog_pos.le, Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _),
      one_mul] at hln
    have hpk : (Real.log (n : ℝ)) ^ (m + 1) ≤ (n : ℝ) ^ ((γ₂ - γ₁) / 2) := by
      have h1 := pow_le_pow_left₀ hlog_pos.le hln (m + 1)
      rw [← Real.rpow_natCast ((n : ℝ) ^ δ), ← Real.rpow_mul hn_pos.le] at h1
      have hexp : δ * ((m + 1 : ℕ) : ℝ) = (γ₂ - γ₁) / 2 := by dsimp only [δ]; field_simp
      rwa [hexp] at h1
    have hmul := mul_le_mul_of_nonneg_right hpk (Real.rpow_nonneg hn_pos.le γ₁)
    rw [← Real.rpow_add hn_pos, add_comm ((γ₂ - γ₁) / 2) γ₁] at hmul
    exact hmul.trans_lt hpow

/-- Constant divisor cap in `scaledPrimeBand (1 / 2) (n ^ θ)`: if `γ_m < (s + 1) * θ`, then
eventually every `m ∈ (0, C_m * n ^ γ_m]` has at most `s` prime divisors in the band. -/
theorem eventually_band_divisors_const_le {θ C_m γ_m : ℝ} {s : ℕ}
    (hC : 0 < C_m) (hγ : γ_m < ((s + 1 : ℕ) : ℝ) * θ) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ m : ℕ, 0 < m → (m : ℝ) ≤ C_m * (n : ℝ) ^ γ_m →
      ((scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ)).filter fun p ↦ p ∣ m).card ≤ s := by
  have hc : (0 : ℝ) < (1 / 2 : ℝ) ^ (s + 1) / C_m := by positivity
  filter_upwards [Filter.eventually_ge_atTop (4 : ℕ),
    eventually_rpow_lt_const_mul_rpow hc hγ] with n hn hpow m hm_pos hm_le
  by_contra hgt
  set D := (scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ)).filter fun p ↦ p ∣ m
  have hge : s + 1 ≤ D.card := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hprod_dvd : (∏ p ∈ D, p) ∣ m := Finset.prod_primes_dvd m
    (fun _ hp ↦ (mem_scaledPrimeBand_prime (Finset.mem_filter.mp hp).1).prime)
    (fun _ hp ↦ (Finset.mem_filter.mp hp).2)
  have hprod_ge : ((1 / 2 : ℝ) * (n : ℝ) ^ θ) ^ (s + 1) ≤ ((∏ p ∈ D, p : ℕ) : ℝ) := by
    have h1 : ((1 / 2 : ℝ) * (n : ℝ) ^ θ) ^ D.card ≤ ((∏ p ∈ D, p : ℕ) : ℝ) := by
      rw [Nat.cast_prod, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p hp ↦
        (mem_scaledPrimeBand_gt (Finset.mem_filter.mp hp).1).le
    have hbase : 1 ≤ (1 / 2 : ℝ) * (n : ℝ) ^ θ := by
      by_contra hlt
      obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < D.card)
      have h2 : (2 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (mem_scaledPrimeBand_prime (Finset.mem_filter.mp hp).1).two_le
      have := mem_scaledPrimeBand_le (by positivity) (Finset.mem_filter.mp hp).1
      linarith
    exact (pow_le_pow_right₀ hbase hge).trans h1
  have hprod_le : ((∏ p ∈ D, p : ℕ) : ℝ) ≤ C_m * (n : ℝ) ^ γ_m :=
    (Nat.cast_le.mpr (Nat.le_of_dvd hm_pos hprod_dvd)).trans hm_le
  have hpow' : C_m * (n : ℝ) ^ γ_m < ((1 / 2 : ℝ) * (n : ℝ) ^ θ) ^ (s + 1) := by
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ θ), ← Real.rpow_mul hn_pos.le, mul_comm θ]
    have hmul := mul_lt_mul_of_pos_left hpow hC
    rwa [show C_m * ((1 / 2 : ℝ) ^ (s + 1) / C_m * (n : ℝ) ^ (((s + 1 : ℕ) : ℝ) * θ)) =
      (1 / 2 : ℝ) ^ (s + 1) * (n : ℝ) ^ (((s + 1 : ℕ) : ℝ) * θ) by field_simp] at hmul
  linarith

/-- Eventual Rosser lower bound and upper bound on `scaledPrimeBand (1 / 2) (n ^ θ)` after
removing primes dividing two nonzero bounded coefficients `a₁, a₂`. -/
theorem eventually_filtered_band_card_bounds {α θ : ℝ}
    (hα₀ : 0 < α) (hαθ : α < θ) (hθ1 : θ ≤ 1) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (∀ m : ℕ, 0 < m → (m : ℝ) ≤ Real.exp ((n : ℝ) ^ α) →
        ((scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ)).filter fun p ↦ p ∣ m).card ≤
          ⌊(2 / θ) * (n : ℝ) ^ α / Real.log (n : ℝ)⌋₊) ∧
      (∀ a₁ a₂ : ℤ, 0 < a₁.natAbs → (a₁.natAbs : ℝ) ≤ Real.exp ((n : ℝ) ^ α) →
        0 < a₂.natAbs → (a₂.natAbs : ℝ) ≤ Real.exp ((n : ℝ) ^ α) →
        let P := (scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ)).filter
          fun (p : ℕ) ↦ ¬ (p : ℤ) ∣ a₁ ∧ ¬ (p : ℤ) ∣ a₂
        (1 / 8) * (n : ℝ) ^ θ / Real.log (n : ℝ) ≤ (P.card : ℝ) ∧
          (P.card : ℝ) ≤ (n : ℝ) ^ θ) := by
  have hθ_pos : 0 < θ := lt_trans hα₀ hαθ
  have hband := ((tendsto_rpow_atTop hθ_pos).comp tendsto_natCast_atTop_atTop).eventually
    (eventually_card_scaledPrimeBand_ge (lam := 1 / 2) (c := 1 / 4) (by norm_num) (by norm_num)
      (by norm_num))
  have hdiv := eventually_card_scaledPrimeBand_divisors_le (lam := 1 / 2) (θ := θ) (α := α)
    (C := 2 / θ) (by norm_num) hθ_pos (by rw [div_lt_div_iff_of_pos_right hθ_pos]; norm_num)
  have hgap := eventually_rpow_lt_const_mul_rpow (γ₁ := α) (γ₂ := θ) (c := θ / 32)
    (by positivity) hαθ
  filter_upwards [Filter.eventually_ge_atTop (4 : ℕ), hband, hdiv, hgap] with n hn hraw hdvd hlt
  refine ⟨hdvd, fun a₁ a₂ ha₁0 ha₁H ha₂0 ha₂H ↦ ?_⟩
  dsimp only
  set Raw := scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ)
  set P := Raw.filter fun (p : ℕ) ↦ ¬ (p : ℤ) ∣ a₁ ∧ ¬ (p : ℤ) ∣ a₂
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hP_le : (P.card : ℝ) ≤ (n : ℝ) ^ θ := by
    have h1 : P.card ≤ ⌊(n : ℝ) ^ θ⌋₊ :=
      (Finset.card_filter_le _ _).trans ((Finset.card_filter_le _ _).trans
        (by rw [Nat.card_Ioc]; exact Nat.sub_le _ _))
    exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by positivity))
  refine ⟨?_, hP_le⟩
  have hraw_ge : (1 / 4) * (n : ℝ) ^ θ / Real.log (n : ℝ) ≤ (Raw.card : ℝ) := by
    dsimp only [Function.comp_apply] at hraw
    rw [Real.log_rpow hn_pos] at hraw
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)).trans hraw
  have hsub : Raw \ P ⊆
      (Raw.filter fun p ↦ p ∣ a₁.natAbs) ∪ (Raw.filter fun p ↦ p ∣ a₂.natAbs) := by
    intro p hp
    rcases Finset.mem_sdiff.mp hp with ⟨hpR, hnot⟩
    by_cases h1 : (p : ℤ) ∣ a₁
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpR, Int.ofNat_dvd_left.mp h1⟩)
    · have h2 : (p : ℤ) ∣ a₂ := by
        by_contra h2; exact hnot (Finset.mem_filter.mpr ⟨hpR, h1, h2⟩)
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpR, Int.ofNat_dvd_left.mp h2⟩)
  have hdiff_le : (Raw \ P).card ≤ 2 * ⌊(2 / θ) * (n : ℝ) ^ α / Real.log (n : ℝ)⌋₊ := by
    calc (Raw \ P).card
        ≤ ((Raw.filter fun p ↦ p ∣ a₁.natAbs) ∪ (Raw.filter fun p ↦ p ∣ a₂.natAbs)).card :=
            Finset.card_le_card hsub
      _ ≤ (Raw.filter fun p ↦ p ∣ a₁.natAbs).card + (Raw.filter fun p ↦ p ∣ a₂.natAbs).card :=
            Finset.card_union_le _ _
      _ ≤ ⌊(2 / θ) * (n : ℝ) ^ α / Real.log (n : ℝ)⌋₊ +
            ⌊(2 / θ) * (n : ℝ) ^ α / Real.log (n : ℝ)⌋₊ :=
            Nat.add_le_add (hdvd _ ha₁0 ha₁H) (hdvd _ ha₂0 ha₂H)
      _ = 2 * ⌊(2 / θ) * (n : ℝ) ^ α / Real.log (n : ℝ)⌋₊ := by ring
  have hdiff_real : ((Raw \ P).card : ℝ) ≤ (1 / 8) * (n : ℝ) ^ θ / Real.log (n : ℝ) := by
    have h1 : ((Raw \ P).card : ℝ) ≤ 2 * ((2 / θ) * (n : ℝ) ^ α / Real.log (n : ℝ)) :=
      (Nat.cast_le.mpr hdiff_le).trans
        (by rw [Nat.cast_mul, Nat.cast_ofNat]
            exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num))
    have h2 : 2 * ((2 / θ) * (n : ℝ) ^ α / Real.log (n : ℝ)) ≤
        (1 / 8) * (n : ℝ) ^ θ / Real.log (n : ℝ) := by
      rw [show 2 * ((2 / θ) * (n : ℝ) ^ α / Real.log (n : ℝ)) =
        (4 / θ * (n : ℝ) ^ α) / Real.log (n : ℝ) by ring]
      refine div_le_div_of_nonneg_right ?_ hlog_pos.le
      have hmul := mul_lt_mul_of_pos_left hlt (show (0 : ℝ) < 4 / θ by positivity)
      rw [show 4 / θ * (θ / 32 * (n : ℝ) ^ θ) = (1 / 8) * (n : ℝ) ^ θ by field_simp; norm_num]
        at hmul
      exact hmul.le
    exact h1.trans h2
  have hsubP : P ⊆ Raw := Finset.filter_subset _ Raw
  have hsum_card : ((Raw \ P).card : ℝ) + (P.card : ℝ) = (Raw.card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hsubP
  have hhalf : (1 / 4) * (n : ℝ) ^ θ / Real.log (n : ℝ) -
      (1 / 8) * (n : ℝ) ^ θ / Real.log (n : ℝ) = (1 / 8) * (n : ℝ) ^ θ / Real.log (n : ℝ) := by
    ring
  linarith

/-- Eventual disjointness of two separated prime bands `θ₁ < θ₂`. -/
theorem eventually_bands_disjoint {θ₁ θ₂ : ℝ} (h12 : θ₁ < θ₂) :
    ∀ᶠ n : ℕ in Filter.atTop,
      Disjoint (scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₁))
        (scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₂)) := by
  filter_upwards [Filter.eventually_ge_atTop (4 : ℕ),
    eventually_rpow_lt_const_mul_rpow (c := 1 / 2) (by norm_num) h12] with n hn hlt
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  have h1 := mem_scaledPrimeBand_le (by positivity) hp₁
  have h2 := mem_scaledPrimeBand_gt hp₂
  linarith

/-- Eventual logarithmic bound `Nat.log 2 D + 1 ≤ (1 / log 2 + 1) * log n` for a divisor cap. -/
theorem eventually_log_divisor_cap_le {α θ : ℝ} (hα : α < 1) (hθ : 0 < θ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ((Nat.log 2 ⌊(2 / θ) * (n : ℝ) ^ α / Real.log (n : ℝ)⌋₊ + 1 : ℕ) : ℝ) ≤
        (1 / Real.log 2 + 1) * Real.log (n : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_ge1 := tendsto_natCast_atTop_atTop.eventually
    (Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ))
  filter_upwards [Filter.eventually_ge_atTop (4 : ℕ), hlog_ge1,
    eventually_rpow_lt_const_mul_rpow (γ₁ := α) (γ₂ := 1) (c := θ / 2) (by positivity) hα]
    with n hn hlog1 hlt
  have hD_le_n : ⌊(2 / θ) * (n : ℝ) ^ α / Real.log (n : ℝ)⌋₊ ≤ n := by
    refine Nat.floor_le_of_le ?_
    have h1 : (2 / θ) * (n : ℝ) ^ α / Real.log (n : ℝ) ≤ (2 / θ) * (n : ℝ) ^ α :=
      div_le_self (by positivity) hlog1
    have h2 : (2 / θ) * (n : ℝ) ^ α ≤ (n : ℝ) := by
      have := mul_lt_mul_of_pos_left hlt (show (0 : ℝ) < 2 / θ by positivity)
      rw [show 2 / θ * (θ / 2 * (n : ℝ) ^ (1 : ℝ)) = (n : ℝ) by rw [Real.rpow_one]; field_simp]
        at this
      exact this.le
    exact h1.trans h2
  have hpow2 : ((2 ^ Nat.log 2 ⌊(2 / θ) * (n : ℝ) ^ α / Real.log (n : ℝ)⌋₊ : ℕ) : ℝ) ≤ (n : ℝ) := by
    by_cases hz : ⌊(2 / θ) * (n : ℝ) ^ α / Real.log (n : ℝ)⌋₊ = 0
    · rw [hz, Nat.log_zero_right, pow_zero, Nat.cast_one]; exact_mod_cast (by omega : 1 ≤ n)
    · exact_mod_cast (Nat.pow_log_le_self 2 hz).trans hD_le_n
  have hlog_bd : (Nat.log 2 ⌊(2 / θ) * (n : ℝ) ^ α / Real.log (n : ℝ)⌋₊ : ℝ) ≤
      (1 / Real.log 2) * Real.log (n : ℝ) := by
    have h := Real.log_le_log (by positivity) hpow2
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h
    rw [one_div, inv_mul_eq_div]
    exact (le_div_iff₀ hlog2).mpr h
  push_cast; nlinarith

/-! ### Finite Four-Way Pair Classification (`M_2`, `M_{1d}`, `M_{1b}`, `M_{1a}`) -/

/-- Pure finite four-way pair classification for a rank-2 affine linear form on `[0, L₁) × [0, L₂)`:
any set `M ⊆ P₁ × P₂` of heavy prime pairs (each having at least `V ≥ 2` solutions in `B`)
triggers one of four explicit finite inequalities (`M_2`, `M_{1d}`, `M_{1b}`-both, or the
`M_{1b}` + `M_{1a}` covering sum over `nonAxisPrimDirs (L₁ / (V - 1)) (L₂ / (V - 1))`). -/
theorem four_way_pair_classification
    {L₁ L₂ H D₁ D₂ p₁_min p₂_min V : ℕ} {c a₁ a₂ : ℤ} {P₁ P₂ : Finset ℕ}
    {M : Finset (ℕ × ℕ)}
    (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂) (hV : 2 ≤ V)
    (hp₁_min : 1 ≤ p₁_min) (hp₂_min : 1 ≤ p₂_min)
    (ha₁_pos : 0 < a₁) (ha₂_neg : a₂ < 0)
    (hdisj : Disjoint P₁ P₂)
    (hP₁_prime : ∀ p ∈ P₁, Nat.Prime p) (hP₂_prime : ∀ p ∈ P₂, Nat.Prime p)
    (hP₁_ge : ∀ p ∈ P₁, p₁_min ≤ p) (hP₂_ge : ∀ p ∈ P₂, p₂_min ≤ p)
    (hP₁_ndvd : ∀ p ∈ P₁, ¬ (p : ℤ) ∣ a₁) (hP₂_ndvd : ∀ p ∈ P₂, ¬ (p : ℤ) ∣ a₁)
    (hB_val : ∀ u ∈ Finset.range L₁ ×ˢ Finset.range L₂,
      0 < c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ) ∧ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ) ≤ H)
    (hcap₁ : ∀ m : ℕ, 0 < m → m ≤ H → (P₁.filter fun p ↦ p ∣ m).card ≤ D₁)
    (hcap₂ : ∀ m : ℕ, 0 < m → m ≤ H → (P₂.filter fun p ↦ p ∣ m).card ≤ D₂)
    (hM_sub : M ⊆ P₁ ×ˢ P₂)
    (hM_sol : ∀ pq ∈ M,
      V ≤ ((Finset.range L₁ ×ˢ Finset.range L₂).filter
        fun u ↦ (pq.1 : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ) ∧
          (pq.2 : ℤ) ∣ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)).card) :
    let B := Finset.range L₁ ×ˢ Finset.range L₂
    let f : ℕ × ℕ → ℤ := fun u ↦ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)
    let V₁ := V - 1
    let D' := (nonAxisPrimDirs (L₁ / V₁) (L₂ / V₁)).filter fun d ↦
      0 < (a₁ * d.1 + a₂ * d.2).natAbs ∧ (a₁ * d.1 + a₂ * d.2).natAbs ≤ H
    V * (p₁_min * p₂_min) ≤ 25 * (L₁ * L₂) ∨
      (B.image f).card * V₁ ≤ 2 * (L₁ * L₂) ∨
      V₁ * (p₁_min * p₂_min) < max L₁ L₂ ∨
      M.card ≤
        (2 + 2 * (L₁ / (V₁ * p₁_min)) * (L₂ / (V₁ * p₁_min))) * (P₁.card * D₂) +
        (2 + 2 * (L₁ / (V₁ * p₂_min)) * (L₂ / (V₁ * p₂_min))) * (D₁ * P₂.card) +
        2 * (D₁ * D₂) +
        ∑ d ∈ D',
          (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card *
          (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card := by
  classical
  dsimp only
  set B := Finset.range L₁ ×ˢ Finset.range L₂
  let f : ℕ × ℕ → ℤ := fun u ↦ c + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ)
  set V₁ := V - 1; have hV₁ : 1 ≤ V₁ := by omega
  let S : ℕ × ℕ → Finset (ℕ × ℕ) := fun pq ↦ B.filter fun u ↦ (pq.1 : ℤ) ∣ f u ∧ (pq.2 : ℤ) ∣ f u
  have hS_eq_prod : ∀ pq ∈ M, S pq = B.filter fun u ↦ ((pq.1 * pq.2 : ℕ) : ℤ) ∣ f u := by
    intro pq hpq
    rcases Finset.mem_product.mp (hM_sub hpq) with ⟨hp1, hp2⟩
    have hne : pq.1 ≠ pq.2 := fun heq ↦ Finset.disjoint_left.mp hdisj hp1 (heq ▸ hp2)
    have hcop : IsCoprime (pq.1 : ℤ) (pq.2 : ℤ) :=
      (Nat.coprime_primes (hP₁_prime _ hp1) (hP₂_prime _ hp2)).mpr hne |>.isCoprime
    ext u; simp only [S, Finset.mem_filter, Nat.cast_mul]
    exact and_congr_right fun _ ↦
      ⟨fun ⟨h1, h2⟩ ↦ hcop.mul_dvd h1 h2,
       fun h ↦ ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩⟩
  by_cases hM2 : ∃ pq ∈ M, IsNonCollinear (S pq)
  · left
    obtain ⟨pq, hpq, hnc⟩ := hM2
    rcases Finset.mem_product.mp (hM_sub hpq) with ⟨hp1, hp2⟩
    have hc1 : IsCoprime (pq.1 : ℤ) a₁ :=
      (Nat.prime_iff_prime_int.mp (hP₁_prime _ hp1)).irreducible.coprime_iff_not_dvd.mpr
        (hP₁_ndvd _ hp1)
    have hc2 : IsCoprime (pq.2 : ℤ) a₁ :=
      (Nat.prime_iff_prime_int.mp (hP₂_prime _ hp2)).irreducible.coprime_iff_not_dvd.mpr
        (hP₂_ndvd _ hp2)
    have hcop : IsCoprime ((pq.1 * pq.2 : ℕ) : ℤ) a₁ := by
      rw [Nat.cast_mul]; exact hc1.mul_left hc2
    have hpack := noncollinear_card_mul_coprime_le hL₁ hL₂
      (Nat.mul_pos (hP₁_prime _ hp1).pos (hP₂_prime _ hp2).pos) hcop (hS_eq_prod pq hpq ▸ hnc)
    rw [← hS_eq_prod pq hpq] at hpack
    exact (Nat.mul_le_mul (hM_sol pq hpq)
      (Nat.mul_le_mul (hP₁_ge _ hp1) (hP₂_ge _ hp2))).trans hpack
  have hex_line : ∀ pq ∈ M, ∃ d : ℤ × ℤ, IsPrimDir d ∧
      V₁ * d.1.natAbs < L₁ ∧ V₁ * d.2.natAbs < L₂ ∧ (a₁ * d.1 + a₂ * d.2).natAbs ≤ H ∧
      (¬ (pq.1 : ℤ) ∣ a₁ * d.1 + a₂ * d.2 →
        V₁ * pq.1 * d.1.natAbs < L₁ ∧ V₁ * pq.1 * d.2.natAbs < L₂) ∧
      (¬ (pq.2 : ℤ) ∣ a₁ * d.1 + a₂ * d.2 →
        V₁ * pq.2 * d.1.natAbs < L₁ ∧ V₁ * pq.2 * d.2.natAbs < L₂) ∧
      (¬ (pq.1 : ℤ) ∣ a₁ * d.1 + a₂ * d.2 → ¬ (pq.2 : ℤ) ∣ a₁ * d.1 + a₂ * d.2 →
        V₁ * (pq.1 * pq.2) < max L₁ L₂) := by
    intro pq hpq
    rcases Finset.mem_product.mp (hM_sub hpq) with ⟨hp1, hp2⟩
    have hcard : 2 ≤ (S pq).card := hV.trans (hM_sol pq hpq)
    obtain ⟨ℓ, hprim, hon⟩ := exists_collinear_line hcard fun h ↦ hM2 ⟨pq, hpq, h⟩
    have hSpq_sub : S pq ⊆ B.filter (onLine ℓ) := fun u hu ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, hon u hu⟩
    have hPts_ge2 : 2 ≤ (B.filter (onLine ℓ)).card := hcard.trans (Finset.card_le_card hSpq_sub)
    obtain ⟨u_min, hu_min, k_max, hPts_le, hbd1, hbd2, _, hparam, hstep⟩ :=
      line_box_geometry hL₁ hL₂ hprim (show 1 ≤ (B.filter (onLine ℓ)).card by omega)
    change (B.filter (onLine ℓ)).card ≤ k_max + 1 at hPts_le
    have hV1_le : V₁ ≤ k_max := by
      have := (hM_sol pq hpq).trans (Finset.card_le_card hSpq_sub); omega
    obtain ⟨u_step, hu_step_B, hst1, hst2⟩ := hstep (by omega)
    set b' := a₁ * ℓ.1.1 + a₂ * ℓ.1.2
    have hb'_leH : b'.natAbs ≤ H := by
      have h1 := hB_val u_step hu_step_B; have h2 := hB_val u_min (Finset.mem_filter.mp hu_min).1
      have : b' = f u_step - f u_min := by dsimp only [b', f]; rw [hst1, hst2]; ring
      dsimp only [f] at this; omega
    let kOf : ℕ × ℕ → ℕ := fun u ↦
      if hu : u ∈ B.filter (onLine ℓ) then Classical.choose (hparam u hu) else 0
    have hkOf : ∀ u ∈ B.filter (onLine ℓ), kOf u ≤ k_max ∧
        (u.1 : ℤ) = u_min.1 + (kOf u : ℤ) * ℓ.1.1 ∧
        (u.2 : ℤ) = u_min.2 + (kOf u : ℤ) * ℓ.1.2 := fun u hu ↦ by
      dsimp only [kOf]; split_ifs; exact Classical.choose_spec (hparam u hu)
    have hk_step : ∀ m : ℕ, 1 ≤ m →
        (∀ u₁ ∈ S pq, ∀ u₂ ∈ S pq, (m : ℤ) ∣ ((kOf u₁ : ℤ) - kOf u₂)) →
        V₁ * m ≤ k_max := fun m hm hmod_all ↦ by
      let qMap : ℕ × ℕ → ℕ := fun u ↦ kOf u / m
      have hsub : (S pq).image qMap ⊆ Finset.range (k_max / m + 1) := fun _ hy ↦ by
        rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
        exact Finset.mem_range.mpr
          (Nat.lt_succ_of_le (Nat.div_le_div_right (hkOf u (hSpq_sub hu)).1))
      have hinj : Set.InjOn qMap ((S pq : Finset _) : Set _) := fun u₁ hu₁ u₂ hu₂ heq ↦ by
        have h1 := hkOf u₁ (hSpq_sub hu₁); have h2 := hkOf u₂ (hSpq_sub hu₂)
        have hmod : kOf u₁ % m = kOf u₂ % m := by
          exact_mod_cast Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
            (Int.emod_eq_zero_of_dvd (hmod_all u₁ hu₁ u₂ hu₂))
        have hk_eq : kOf u₁ = kOf u₂ := by
          have d1 := Nat.div_add_mod (kOf u₁) m; have d2 := Nat.div_add_mod (kOf u₂) m
          have hdiv : kOf u₁ / m = kOf u₂ / m := heq; rw [hdiv, hmod] at d1; omega
        rw [hk_eq] at h1; exact Prod.ext (by omega) (by omega)
      have hle : V ≤ k_max / m + 1 := (hM_sol pq hpq).trans
        ((Finset.card_image_of_injOn hinj).symm.trans_le
          ((Finset.card_le_card hsub).trans_eq (Finset.card_range _)))
      exact (Nat.le_div_iff_mul_le (by omega)).mp (Nat.sub_le_of_le_add hle)
    have hdiff_eq : ∀ u₁ ∈ S pq, ∀ u₂ ∈ S pq, ((kOf u₁ : ℤ) - kOf u₂) * b' = f u₁ - f u₂ := by
      intro u₁ hu₁ u₂ hu₂
      have h1 := hkOf u₁ (hSpq_sub hu₁); have h2 := hkOf u₂ (hSpq_sub hu₂)
      dsimp only [f, b']; rw [h1.2.1, h1.2.2, h2.2.1, h2.2.2]; ring
    have hdiv1 : ¬ (pq.1 : ℤ) ∣ b' → ∀ u₁ ∈ S pq, ∀ u₂ ∈ S pq, (pq.1 : ℤ) ∣ (kOf u₁ : ℤ) - kOf u₂ :=
      fun hnd u₁ hu₁ u₂ hu₂ ↦
        ((Nat.prime_iff_prime_int.mp (hP₁_prime _ hp1)).dvd_or_dvd
          (hdiff_eq u₁ hu₁ u₂ hu₂ ▸ dvd_sub (Finset.mem_filter.mp hu₁).2.1
            (Finset.mem_filter.mp hu₂).2.1)).resolve_right hnd
    have hdiv2 : ¬ (pq.2 : ℤ) ∣ b' → ∀ u₁ ∈ S pq, ∀ u₂ ∈ S pq, (pq.2 : ℤ) ∣ (kOf u₁ : ℤ) - kOf u₂ :=
      fun hnd u₁ hu₁ u₂ hu₂ ↦
        ((Nat.prime_iff_prime_int.mp (hP₂_prime _ hp2)).dvd_or_dvd
          (hdiff_eq u₁ hu₁ u₂ hu₂ ▸ dvd_sub (Finset.mem_filter.mp hu₁).2.2
            (Finset.mem_filter.mp hu₂).2.2)).resolve_right hnd
    refine ⟨ℓ.1, hprim,
      lt_of_le_of_lt (Nat.mul_le_mul_right _ hV1_le) hbd1,
      lt_of_le_of_lt (Nat.mul_le_mul_right _ hV1_le) hbd2, hb'_leH, ?_, ?_, ?_⟩
    · intro hnd1
      have hle := hk_step pq.1 (hP₁_prime _ hp1).pos (hdiv1 hnd1)
      exact ⟨lt_of_le_of_lt (Nat.mul_le_mul_right _ hle) hbd1,
        lt_of_le_of_lt (Nat.mul_le_mul_right _ hle) hbd2⟩
    · intro hnd2
      have hle := hk_step pq.2 (hP₂_prime _ hp2).pos (hdiv2 hnd2)
      exact ⟨lt_of_le_of_lt (Nat.mul_le_mul_right _ hle) hbd1,
        lt_of_le_of_lt (Nat.mul_le_mul_right _ hle) hbd2⟩
    · intro hnd1 hnd2
      have hne : pq.1 ≠ pq.2 := fun heq ↦ Finset.disjoint_left.mp hdisj hp1 (heq ▸ hp2)
      have hcop : IsCoprime (pq.1 : ℤ) (pq.2 : ℤ) :=
        (Nat.coprime_primes (hP₁_prime _ hp1) (hP₂_prime _ hp2)).mpr hne |>.isCoprime
      have hle := hk_step (pq.1 * pq.2) (Nat.mul_pos (hP₁_prime _ hp1).pos (hP₂_prime _ hp2).pos)
        fun u₁ hu₁ u₂ hu₂ ↦ by
          rw [Nat.cast_mul]
          exact hcop.mul_dvd (hdiv1 hnd1 u₁ hu₁ u₂ hu₂) (hdiv2 hnd2 u₁ hu₁ u₂ hu₂)
      have hk_lt : k_max < max L₁ L₂ := by
        rcases hprim.2 with h1 | ⟨_, h2⟩
        · exact lt_of_lt_of_le (by nlinarith [show 1 ≤ ℓ.1.1.natAbs by omega]) (le_max_left _ _)
        · exact lt_of_lt_of_le (by nlinarith [show 1 ≤ ℓ.1.2.natAbs by omega]) (le_max_right _ _)
      exact lt_of_le_of_lt hle hk_lt
  by_cases hM1d : ∃ d : ℤ × ℤ, IsPrimDir d ∧ V₁ * d.1.natAbs < L₁ ∧ V₁ * d.2.natAbs < L₂ ∧
      a₁ * d.1 + a₂ * d.2 = 0
  · right; left
    obtain ⟨d, hprim, hb1, hb2, hker⟩ := hM1d
    have hdx_pos : 0 < d.1 := by
      rcases hprim.2 with h1 | ⟨h1, h2⟩
      · exact h1
      · rw [h1, mul_zero, zero_add] at hker; nlinarith
    have hdy_pos : 0 < d.2 := by nlinarith
    have hker_nat : a₁ * (d.1.natAbs : ℤ) + a₂ * (d.2.natAbs : ℤ) = 0 := by
      rw [Int.natAbs_of_nonneg hdx_pos.le, Int.natAbs_of_nonneg hdy_pos.le]; exact hker
    have himg := card_image_le_of_kernel_vec (c := c) (L₁ := L₁) (L₂ := L₂)
      (Int.natAbs_pos.mpr hdx_pos.ne') (Int.natAbs_pos.mpr hdy_pos.ne') hker_nat
    calc (B.image f).card * V₁
        ≤ (d.1.natAbs * L₂ + L₁ * d.2.natAbs) * V₁ := Nat.mul_le_mul_right V₁ himg
      _ = (V₁ * d.1.natAbs) * L₂ + L₁ * (V₁ * d.2.natAbs) := by ring
      _ ≤ L₁ * L₂ + L₁ * L₂ := Nat.add_le_add (Nat.mul_le_mul_right L₂ hb1.le)
            (Nat.mul_le_mul_left L₁ hb2.le)
      _ = 2 * (L₁ * L₂) := by ring
  push Not at hM1d
  by_cases hM1b0 : V₁ * (p₁_min * p₂_min) < max L₁ L₂
  · right; right; left; exact hM1b0
  right; right; right
  set S₁ := V₁ * p₁_min; set S₂ := V₁ * p₂_min
  set Dir₁ := (primDirsInBox (L₁ / S₁) (L₂ / S₁)).filter fun d ↦
    0 < (a₁ * d.1 + a₂ * d.2).natAbs ∧ (a₁ * d.1 + a₂ * d.2).natAbs ≤ H
  set Dir₂ := (primDirsInBox (L₁ / S₂) (L₂ / S₂)).filter fun d ↦
    0 < (a₁ * d.1 + a₂ * d.2).natAbs ∧ (a₁ * d.1 + a₂ * d.2).natAbs ≤ H
  set D_ax := ({((0 : ℤ), (1 : ℤ)), ((1 : ℤ), (0 : ℤ))} : Finset (ℤ × ℤ)).filter fun d ↦
    0 < (a₁ * d.1 + a₂ * d.2).natAbs ∧ (a₁ * d.1 + a₂ * d.2).natAbs ≤ H
  set D' := (nonAxisPrimDirs (L₁ / V₁) (L₂ / V₁)).filter fun d ↦
    0 < (a₁ * d.1 + a₂ * d.2).natAbs ∧ (a₁ * d.1 + a₂ * d.2).natAbs ≤ H
  let B₁ := Dir₁.biUnion fun d ↦ P₁ ×ˢ (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2)
  let B₂ := Dir₂.biUnion fun d ↦ (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2) ×ˢ P₂
  let Bax := D_ax.biUnion fun d ↦
    (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2) ×ˢ
      (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2)
  let Bna := D'.biUnion fun d ↦
    (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2) ×ˢ
      (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2)
  have hM_cov : M ⊆ B₁ ∪ B₂ ∪ Bax ∪ Bna := by
    intro pq hpq
    rcases Finset.mem_product.mp (hM_sub hpq) with ⟨hp1, hp2⟩
    obtain ⟨d, hprim, hb1, hb2, hble, hnd1, hnd2, hnd12⟩ := hex_line pq hpq
    have hb_pos : 0 < (a₁ * d.1 + a₂ * d.2).natAbs := Int.natAbs_pos.mpr (hM1d d hprim hb1 hb2)
    by_cases h1 : (pq.1 : ℤ) ∣ a₁ * d.1 + a₂ * d.2
    · by_cases h2 : (pq.2 : ℤ) ∣ a₁ * d.1 + a₂ * d.2
      · by_cases hax : d.1 = 0 ∨ d.2 = 0
        · apply Finset.mem_union_left; apply Finset.mem_union_right
          have hd_ax : d ∈ ({((0 : ℤ), (1 : ℤ)), ((1 : ℤ), (0 : ℤ))} : Finset (ℤ × ℤ)) := by
            rcases hax with hx0 | hy0
            · have : 0 < d.2 := by rcases hprim.2 with h | ⟨_, h⟩ <;> omega
              have : d.2.natAbs = 1 := by
                have := hprim.1; rw [hx0] at this; simpa [Int.gcd] using this
              rw [show d = (0, 1) from Prod.ext hx0 (by omega)]; simp
            · have : 0 < d.1 := by rcases hprim.2 with h | ⟨h, _⟩ <;> omega
              have : d.1.natAbs = 1 := by
                have := hprim.1; rw [hy0] at this; simpa [Int.gcd] using this
              rw [show d = (1, 0) from Prod.ext (by omega) hy0]; simp
          exact Finset.mem_biUnion.mpr ⟨d, Finset.mem_filter.mpr ⟨hd_ax, hb_pos, hble⟩,
            Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨hp1, h1⟩, Finset.mem_filter.mpr ⟨hp2, h2⟩⟩⟩
        · push Not at hax
          apply Finset.mem_union_right
          have hd1_le : d.1.natAbs ≤ L₁ / V₁ :=
            (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hb1.le)
          have hd2_le : d.2.natAbs ≤ L₂ / V₁ :=
            (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hb2.le)
          have hx_pos : 0 < d.1 := by rcases hprim.2 with h | ⟨h, _⟩ <;> omega
          have hd_na : d ∈ nonAxisPrimDirs (L₁ / V₁) (L₂ / V₁) := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, hprim⟩
            by_cases hy_pos : 0 < d.2
            · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          exact Finset.mem_biUnion.mpr ⟨d, Finset.mem_filter.mpr ⟨hd_na, hb_pos, hble⟩,
            Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨hp1, h1⟩, Finset.mem_filter.mpr ⟨hp2, h2⟩⟩⟩
      · apply Finset.mem_union_left; apply Finset.mem_union_left; apply Finset.mem_union_right
        obtain ⟨h21, h22⟩ := hnd2 h2
        have hS2_pos : 0 < S₂ := Nat.mul_pos hV₁ hp₂_min
        have h21' : S₂ * d.1.natAbs < L₁ :=
          lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left V₁ (hP₂_ge _ hp2))) h21
        have h22' : S₂ * d.2.natAbs < L₂ :=
          lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left V₁ (hP₂_ge _ hp2))) h22
        have hd_in : d ∈ Dir₂ := Finset.mem_filter.mpr
          ⟨mem_primDirsInBox_of_bounds hprim
            ((Nat.le_div_iff_mul_le hS2_pos).mpr (by rw [mul_comm]; exact h21'.le))
            ((Nat.le_div_iff_mul_le hS2_pos).mpr (by rw [mul_comm]; exact h22'.le)),
           hb_pos, hble⟩
        exact Finset.mem_biUnion.mpr ⟨d, hd_in,
          Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hp1, h1⟩, hp2⟩⟩
    · by_cases h2 : (pq.2 : ℤ) ∣ a₁ * d.1 + a₂ * d.2
      · apply Finset.mem_union_left; apply Finset.mem_union_left; apply Finset.mem_union_left
        obtain ⟨h11, h12⟩ := hnd1 h1
        have hS1_pos : 0 < S₁ := Nat.mul_pos hV₁ hp₁_min
        have h11' : S₁ * d.1.natAbs < L₁ :=
          lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left V₁ (hP₁_ge _ hp1))) h11
        have h12' : S₁ * d.2.natAbs < L₂ :=
          lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left V₁ (hP₁_ge _ hp1))) h12
        have hd_in : d ∈ Dir₁ := Finset.mem_filter.mpr
          ⟨mem_primDirsInBox_of_bounds hprim
            ((Nat.le_div_iff_mul_le hS1_pos).mpr (by rw [mul_comm]; exact h11'.le))
            ((Nat.le_div_iff_mul_le hS1_pos).mpr (by rw [mul_comm]; exact h12'.le)),
           hb_pos, hble⟩
        exact Finset.mem_biUnion.mpr ⟨d, hd_in,
          Finset.mem_product.mpr ⟨hp1, Finset.mem_filter.mpr ⟨hp2, h2⟩⟩⟩
      · exfalso
        exact hM1b0 (lt_of_le_of_lt
          (Nat.mul_le_mul_left V₁ (Nat.mul_le_mul (hP₁_ge _ hp1) (hP₂_ge _ hp2))) (hnd12 h1 h2))
  have hcap1_d : ∀ d : ℤ × ℤ, 0 < (a₁ * d.1 + a₂ * d.2).natAbs →
      (a₁ * d.1 + a₂ * d.2).natAbs ≤ H →
      (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card ≤ D₁ := fun d hpos hle ↦ by
    have heq : (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2) =
        P₁.filter fun p ↦ p ∣ (a₁ * d.1 + a₂ * d.2).natAbs := by
      ext p; simp only [Finset.mem_filter, Int.ofNat_dvd_left]
    rw [heq]; exact hcap₁ _ hpos hle
  have hcap2_d : ∀ d : ℤ × ℤ, 0 < (a₁ * d.1 + a₂ * d.2).natAbs →
      (a₁ * d.1 + a₂ * d.2).natAbs ≤ H →
      (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card ≤ D₂ := fun d hpos hle ↦ by
    have heq : (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2) =
        P₂.filter fun p ↦ p ∣ (a₁ * d.1 + a₂ * d.2).natAbs := by
      ext p; simp only [Finset.mem_filter, Int.ofNat_dvd_left]
    rw [heq]; exact hcap₂ _ hpos hle
  have hB1 : B₁.card ≤ (2 + 2 * (L₁ / S₁) * (L₂ / S₁)) * (P₁.card * D₂) := by
    calc B₁.card
        ≤ ∑ d ∈ Dir₁, (P₁ ×ˢ (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2)).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _d ∈ Dir₁, (P₁.card * D₂) := Finset.sum_le_sum fun d hd ↦ by
            rw [Finset.card_product]
            exact Nat.mul_le_mul_left _ (hcap2_d d (Finset.mem_filter.mp hd).2.1
              (Finset.mem_filter.mp hd).2.2)
      _ = Dir₁.card * (P₁.card * D₂) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (2 + 2 * (L₁ / S₁) * (L₂ / S₁)) * (P₁.card * D₂) :=
            Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans (card_primDirsInBox_le _ _))
  have hB2 : B₂.card ≤ (2 + 2 * (L₁ / S₂) * (L₂ / S₂)) * (D₁ * P₂.card) := by
    calc B₂.card
        ≤ ∑ d ∈ Dir₂, ((P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2) ×ˢ P₂).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _d ∈ Dir₂, (D₁ * P₂.card) := Finset.sum_le_sum fun d hd ↦ by
            rw [Finset.card_product]
            exact Nat.mul_le_mul_right _ (hcap1_d d (Finset.mem_filter.mp hd).2.1
              (Finset.mem_filter.mp hd).2.2)
      _ = Dir₂.card * (D₁ * P₂.card) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (2 + 2 * (L₁ / S₂) * (L₂ / S₂)) * (D₁ * P₂.card) :=
            Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans (card_primDirsInBox_le _ _))
  have hBax : Bax.card ≤ 2 * (D₁ * D₂) := by
    have hDax : D_ax.card ≤ 2 := (Finset.card_filter_le _ _).trans (by decide)
    calc Bax.card ≤ ∑ d ∈ D_ax,
            ((P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2) ×ˢ
              (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2)).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _d ∈ D_ax, (D₁ * D₂) := Finset.sum_le_sum fun d hd ↦ by
            rw [Finset.card_product]
            exact Nat.mul_le_mul (hcap1_d d (Finset.mem_filter.mp hd).2.1
              (Finset.mem_filter.mp hd).2.2) (hcap2_d d (Finset.mem_filter.mp hd).2.1
              (Finset.mem_filter.mp hd).2.2)
      _ = D_ax.card * (D₁ * D₂) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 * (D₁ * D₂) := Nat.mul_le_mul_right _ hDax
  have hBna : Bna.card ≤ ∑ d ∈ D',
      (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card *
      (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card :=
    Finset.card_biUnion_le.trans_eq (Finset.sum_congr rfl fun _ _ ↦ Finset.card_product _ _)
  have hunion : M.card ≤ B₁.card + B₂.card + Bax.card + Bna.card :=
    (Finset.card_le_card hM_cov).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _))
  omega

/-! ### Dyadic Direction Bucketing, Heavy-Pair Averaging, and Shrunken-Box Incidence -/

/-- Dyadic bucketing on a finite direction set `D'` with product weights `g₁ d * g₂ d`. -/
theorem dyadic_direction_bucket
    {D' : Finset (ℤ × ℤ)} {g₁ g₂ : ℤ × ℤ → ℕ} {D₁ D₂ : ℕ}
    (h1 : ∀ d ∈ D', g₁ d ≤ D₁) (h2 : ∀ d ∈ D', g₂ d ≤ D₂)
    (hpos : 0 < ∑ d ∈ D', g₁ d * g₂ d) :
    ∃ Dstar : Finset (ℤ × ℤ), ∃ W₁ W₂ : ℕ,
      Dstar ⊆ D' ∧ 1 ≤ Dstar.card ∧ 1 ≤ W₁ ∧ W₁ ≤ D₁ ∧ 1 ≤ W₂ ∧ W₂ ≤ D₂ ∧
      (∀ d ∈ Dstar, W₁ ≤ g₁ d ∧ W₂ ≤ g₂ d) ∧
      ∑ d ∈ D', g₁ d * g₂ d ≤
        4 * (Nat.log 2 D₁ + 1) * (Nat.log 2 D₂ + 1) * (Dstar.card * W₁ * W₂) := by
  classical
  set K₁ := Nat.log 2 D₁ + 1; set K₂ := Nat.log 2 D₂ + 1
  set Buckets := Finset.range K₁ ×ˢ Finset.range K₂
  let sub : ℕ × ℕ → Finset (ℤ × ℤ) := fun k ↦
    D'.filter fun d ↦ 2 ^ k.1 ≤ g₁ d ∧ g₁ d < 2 ^ (k.1 + 1) ∧
      2 ^ k.2 ≤ g₂ d ∧ g₂ d < 2 ^ (k.2 + 1)
  have hNE : Buckets.Nonempty := ⟨(0, 0),
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩⟩
  obtain ⟨k, _, hk_max⟩ := Finset.exists_max_image Buckets
    (fun j ↦ ∑ d ∈ sub j, g₁ d * g₂ d) hNE
  set Dstar := sub k; set W₁ := 2 ^ k.1; set W₂ := 2 ^ k.2
  have hdisj : (Buckets : Set (ℕ × ℕ)).PairwiseDisjoint sub := fun a _ b _ hne ↦ by
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro d ha hb
    rcases (Finset.mem_filter.mp ha).2 with ⟨ha1, ha2, ha3, ha4⟩
    rcases (Finset.mem_filter.mp hb).2 with ⟨hb1, hb2, hb3, hb4⟩
    have hlog1 : a.1 = b.1 := by
      have h1a : Nat.log 2 (g₁ d) = a.1 :=
        le_antisymm (Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr ha2))
          ((Nat.le_log_iff_pow_le (by decide) (by omega)).mpr ha1)
      have h1b : Nat.log 2 (g₁ d) = b.1 :=
        le_antisymm (Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr hb2))
          ((Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hb1)
      omega
    have hlog2 : a.2 = b.2 := by
      have h2a : Nat.log 2 (g₂ d) = a.2 :=
        le_antisymm (Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr ha4))
          ((Nat.le_log_iff_pow_le (by decide) (by omega)).mpr ha3)
      have h2b : Nat.log 2 (g₂ d) = b.2 :=
        le_antisymm (Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr hb4))
          ((Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hb3)
      omega
    exact hne (Prod.ext hlog1 hlog2)
  have hsum_le : ∑ d ∈ D', g₁ d * g₂ d ≤ K₁ * K₂ * ∑ d ∈ Dstar, g₁ d * g₂ d := by
    set D_pos := D'.filter fun d ↦ 0 < g₁ d ∧ 0 < g₂ d
    have hEq : ∑ d ∈ D', g₁ d * g₂ d = ∑ d ∈ D_pos, g₁ d * g₂ d := by
      rw [← Finset.sum_filter_add_sum_filter_not D' (fun d ↦ 0 < g₁ d ∧ 0 < g₂ d)]
      have hz : ∑ d ∈ D'.filter (fun d ↦ ¬ (0 < g₁ d ∧ 0 < g₂ d)), g₁ d * g₂ d = 0 :=
        Finset.sum_eq_zero fun d hd ↦ by
          have hnot := (Finset.mem_filter.mp hd).2
          have hor : g₁ d = 0 ∨ g₂ d = 0 := by omega
          rcases hor with h | h <;> simp [h]
      rw [hz, add_zero]
    have hcov : D_pos ⊆ Buckets.biUnion sub := fun d hd ↦ by
      rcases Finset.mem_filter.mp hd with ⟨hdD, hg1, hg2⟩
      exact Finset.mem_biUnion.mpr ⟨(Nat.log 2 (g₁ d), Nat.log 2 (g₂ d)),
        Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) (h1 d hdD))),
           Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) (h2 d hdD)))⟩,
        Finset.mem_filter.mpr ⟨hdD,
          Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by decide : 1 < 2) (g₁ d),
          Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by decide : 1 < 2) (g₂ d)⟩⟩
    calc ∑ d ∈ D', g₁ d * g₂ d = ∑ d ∈ D_pos, g₁ d * g₂ d := hEq
      _ ≤ ∑ d ∈ Buckets.biUnion sub, g₁ d * g₂ d := Finset.sum_le_sum_of_subset hcov
      _ = ∑ j ∈ Buckets, ∑ d ∈ sub j, g₁ d * g₂ d := Finset.sum_biUnion hdisj
      _ ≤ ∑ _j ∈ Buckets, ∑ d ∈ Dstar, g₁ d * g₂ d := Finset.sum_le_sum hk_max
      _ = K₁ * K₂ * ∑ d ∈ Dstar, g₁ d * g₂ d := by
            rw [Finset.sum_const, Finset.card_product, Finset.card_range, Finset.card_range,
              smul_eq_mul]
  have hDstar_pos : 0 < Dstar.card := by
    by_contra h0
    have hE : Dstar = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hE, Finset.sum_empty, mul_zero] at hsum_le; omega
  obtain ⟨d₀, hd₀⟩ := Finset.card_pos.mp hDstar_pos
  have hW₁_le : W₁ ≤ D₁ := (Finset.mem_filter.mp hd₀).2.1.trans (h1 d₀ (Finset.mem_filter.mp hd₀).1)
  have hW₂_le : W₂ ≤ D₂ :=
    (Finset.mem_filter.mp hd₀).2.2.2.1.trans (h2 d₀ (Finset.mem_filter.mp hd₀).1)
  have hbuck : ∑ d ∈ Dstar, g₁ d * g₂ d ≤ 4 * (Dstar.card * W₁ * W₂) := by
    calc ∑ d ∈ Dstar, g₁ d * g₂ d
        ≤ ∑ _d ∈ Dstar, (2 * W₁) * (2 * W₂) := Finset.sum_le_sum fun d hd ↦ by
            have := (Finset.mem_filter.mp hd).2
            rw [pow_succ'] at this
            exact Nat.mul_le_mul (by omega) (by rw [pow_succ'] at this; omega)
      _ = Dstar.card * ((2 * W₁) * (2 * W₂)) := by rw [Finset.sum_const, smul_eq_mul]
      _ = 4 * (Dstar.card * W₁ * W₂) := by ring
  refine ⟨Dstar, W₁, W₂, Finset.filter_subset _ D', hDstar_pos,
    Nat.one_le_pow _ 2 (by decide), hW₁_le, Nat.one_le_pow _ 2 (by decide), hW₂_le,
    fun d hd ↦ ⟨(Finset.mem_filter.mp hd).2.1, (Finset.mem_filter.mp hd).2.2.2.1⟩, ?_⟩
  calc ∑ d ∈ D', g₁ d * g₂ d ≤ K₁ * K₂ * ∑ d ∈ Dstar, g₁ d * g₂ d := hsum_le
    _ ≤ K₁ * K₂ * (4 * (Dstar.card * W₁ * W₂)) := Nat.mul_le_mul_left _ hbuck
    _ = 4 * K₁ * K₂ * (Dstar.card * W₁ * W₂) := by ring

/-- Heavy-pair averaging from the halted potential-drop subgraph `(U, G, T, Δ)`. -/
theorem heavy_pairs_extract
    {P₁ P₂ P₃ : Finset ℕ} {U : Finset (ℕ × ℕ)} {G : Finset ((ℕ × ℕ) × ℕ)}
    {T : Finset (ℕ × ℕ × ℕ)} {f : ℕ × ℕ → ℤ} {Δ : ℕ}
    (hTsub : T ⊆ P₁ ×ˢ (P₂ ×ˢ P₃))
    (hdeg : ∀ u ∈ U, (P₃.filter fun p₃ ↦ (u, p₃) ∈ G).card < 2 * Δ)
    (hwit : ∀ x ∈ T, ∃ u ∈ U, (x.1 : ℤ) ∣ f u ∧ (x.2.1 : ℤ) ∣ f u ∧ (u, x.2.2) ∈ G) :
    let m : ℕ × ℕ → ℕ := fun pq ↦ (P₃.filter fun p₃ ↦ (pq.1, (pq.2, p₃)) ∈ T).card
    let M := (P₁ ×ˢ P₂).filter fun pq ↦ T.card ≤ 2 * (P₁.card * P₂.card) * m pq
    T.card ≤ 2 * P₃.card * M.card ∧
      ∀ pq ∈ M, T.card ≤ 4 * (P₁.card * P₂.card) * Δ *
        (U.filter fun u ↦ (pq.1 : ℤ) ∣ f u ∧ (pq.2 : ℤ) ∣ f u).card := by
  classical
  dsimp only
  let m : ℕ × ℕ → ℕ := fun pq ↦ (P₃.filter fun p₃ ↦ (pq.1, (pq.2, p₃)) ∈ T).card
  set M := (P₁ ×ˢ P₂).filter fun pq ↦ T.card ≤ 2 * (P₁.card * P₂.card) * m pq
  have hT_eq : T.card = ∑ pq ∈ P₁ ×ˢ P₂, m pq := by
    have hsub : T = ((P₁ ×ˢ P₂).biUnion fun pq ↦
        (P₃.filter fun p₃ ↦ (pq.1, (pq.2, p₃)) ∈ T).image fun p₃ ↦ (pq.1, (pq.2, p₃))) := by
      ext ⟨p₁, p₂, p₃⟩
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
      constructor
      · intro h
        have hP := hTsub h
        rcases Finset.mem_product.mp hP with ⟨h1, h23⟩
        rcases Finset.mem_product.mp h23 with ⟨h2, h3⟩
        exact ⟨(p₁, p₂), ⟨h1, h2⟩, p₃, ⟨h3, h⟩, rfl⟩
      · rintro ⟨⟨a, b⟩, _, c, ⟨_, hc⟩, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, h23⟩
        rcases Prod.mk.inj h23 with ⟨rfl, rfl⟩; exact hc
    rw [hsub, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun pq _ ↦
        Finset.card_image_of_injective _ fun x y h ↦ congrArg (Prod.snd ∘ Prod.snd) h
    · intro pq₁ _ pq₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases Finset.mem_image.mp hx₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hx₂ with ⟨_, _, h⟩
      exact hne (Prod.ext (congrArg Prod.fst h).symm (congrArg (Prod.fst ∘ Prod.snd) h).symm)
  have hlow : 2 * (P₁.card * P₂.card) * ∑ pq ∈ (P₁ ×ˢ P₂) \ M, m pq ≤
      (P₁.card * P₂.card) * T.card := by
    rw [Finset.mul_sum]
    calc ∑ pq ∈ (P₁ ×ˢ P₂) \ M, 2 * (P₁.card * P₂.card) * m pq
        ≤ ∑ _pq ∈ (P₁ ×ˢ P₂) \ M, T.card := Finset.sum_le_sum fun pq hpq ↦ by
            have hnot : ¬ T.card ≤ 2 * (P₁.card * P₂.card) * m pq := fun h ↦
              (Finset.mem_sdiff.mp hpq).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hpq).1, h⟩)
            omega
      _ = ((P₁ ×ˢ P₂) \ M).card * T.card := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (P₁.card * P₂.card) * T.card := by
            rw [← Finset.card_product P₁ P₂]
            exact Nat.mul_le_mul_right _
              (Finset.card_le_card (Finset.sdiff_subset : (P₁ ×ˢ P₂) \ M ⊆ P₁ ×ˢ P₂))
  have hsplit : ∑ pq ∈ M, m pq + ∑ pq ∈ (P₁ ×ˢ P₂) \ M, m pq = T.card := by
    rw [hT_eq, add_comm]; exact Finset.sum_sdiff (Finset.filter_subset _ _)
  have hM_sum : T.card ≤ 2 * ∑ pq ∈ M, m pq := by
    by_cases hP0 : P₁.card * P₂.card = 0
    · have hE : P₁ ×ˢ P₂ = ∅ := Finset.card_eq_zero.mp (by rw [Finset.card_product]; exact hP0)
      have : T.card = 0 := by rw [hT_eq, hE, Finset.sum_empty]
      omega
    · have hlow' : 2 * ∑ pq ∈ (P₁ ×ˢ P₂) \ M, m pq ≤ T.card :=
        Nat.le_of_mul_le_mul_left (by linarith :
          (P₁.card * P₂.card) * (2 * ∑ pq ∈ (P₁ ×ˢ P₂) \ M, m pq) ≤ (P₁.card * P₂.card) * T.card)
          (by omega)
      omega
  have hM_card : T.card ≤ 2 * P₃.card * M.card := by
    have hle : ∑ pq ∈ M, m pq ≤ M.card * P₃.card := by
      calc ∑ pq ∈ M, m pq
          ≤ ∑ _pq ∈ M, P₃.card := Finset.sum_le_sum fun _ _ ↦ Finset.card_filter_le _ _
        _ = M.card * P₃.card := by rw [Finset.sum_const, smul_eq_mul]
    nlinarith
  refine ⟨hM_card, fun pq hpq ↦ ?_⟩
  set Spq := U.filter fun u ↦ (pq.1 : ℤ) ∣ f u ∧ (pq.2 : ℤ) ∣ f u
  have hm_le : m pq ≤ 2 * Δ * Spq.card := by
    have hsub : P₃.filter (fun p₃ ↦ (pq.1, (pq.2, p₃)) ∈ T) ⊆
        Spq.biUnion fun u ↦ P₃.filter fun p₃ ↦ (u, p₃) ∈ G := fun p₃ hp₃ ↦ by
      rcases Finset.mem_filter.mp hp₃ with ⟨hp3P, hxT⟩
      obtain ⟨u, huU, h1, h2, huG⟩ := hwit (pq.1, (pq.2, p₃)) hxT
      exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨huU, h1, h2⟩,
        Finset.mem_filter.mpr ⟨hp3P, huG⟩⟩
    calc m pq
        ≤ (Spq.biUnion fun u ↦ P₃.filter fun p₃ ↦ (u, p₃) ∈ G).card := Finset.card_le_card hsub
      _ ≤ ∑ u ∈ Spq, (P₃.filter fun p₃ ↦ (u, p₃) ∈ G).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ Spq, (2 * Δ) := Finset.sum_le_sum fun u hu ↦
            (hdeg u (Finset.mem_filter.mp hu).1).le
      _ = 2 * Δ * Spq.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hM_mem := (Finset.mem_filter.mp hpq).2
  calc T.card ≤ 2 * (P₁.card * P₂.card) * m pq := hM_mem
    _ ≤ 2 * (P₁.card * P₂.card) * (2 * Δ * Spq.card) := Nat.mul_le_mul_left _ hm_le
    _ = 4 * (P₁.card * P₂.card) * Δ * Spq.card := by ring

/-- Shrunken-box degree-sum upper bound `|D*| * W ≤ n ^ θ + 400 * n ^ X` via
`shrunken_box_primDir_card_le`. -/
theorem shrunken_box_sum_deg_le
    {n A B_y W : ℕ} {θ X : ℝ} {a₁ a₂ : ℤ} {P : Finset ℕ} {Dstar : Finset (ℤ × ℤ)}
    (hn : 1 ≤ n) (hA : 1 ≤ A) (hB : 1 ≤ B_y)
    (hP_sub : P ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ))
    (hP_ndvd : ∀ p ∈ P, ¬ (p : ℤ) ∣ a₁)
    (hP_le : (P.card : ℝ) ≤ (n : ℝ) ^ θ)
    (hAB_le : ((A * B_y : ℕ) : ℝ) ≤ (n : ℝ) ^ X)
    (hDstar : ∀ d ∈ Dstar, IsPrimDir d ∧ 1 ≤ d.1 ∧ d.1 ≤ (A : ℤ) ∧
      1 ≤ d.2.natAbs ∧ d.2.natAbs ≤ B_y)
    (hdeg : ∀ d ∈ Dstar, W ≤ (P.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card) :
    ((Dstar.card * W : ℕ) : ℝ) ≤ (n : ℝ) ^ θ + 400 * (n : ℝ) ^ X := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsum_nat : Dstar.card * W ≤
      ∑ p ∈ P, (Dstar.filter fun d ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card := by
    calc Dstar.card * W = ∑ _d ∈ Dstar, W := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ d ∈ Dstar, (P.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card :=
            Finset.sum_le_sum hdeg
      _ = ∑ p ∈ P, (Dstar.filter fun d ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card := by
            simp only [Finset.card_filter]; exact Finset.sum_comm
  have hterm : ∀ p ∈ P,
      ((Dstar.filter fun d ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card : ℝ) ≤
        1 + 400 * ((A * B_y : ℕ) : ℝ) / (n : ℝ) ^ θ := fun p hp ↦ by
    have hpr := mem_scaledPrimeBand_prime (hP_sub hp)
    have hgt := mem_scaledPrimeBand_gt (hP_sub hp)
    have hnat := shrunken_box_primDir_card_le (a₂ := a₂) hA hB hpr (hP_ndvd p hp) hDstar
    have hcast : ((Dstar.filter fun d ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card : ℝ) ≤
        1 + ((200 * A * B_y / p : ℕ) : ℝ) := by exact_mod_cast hnat
    have hdiv : ((200 * A * B_y / p : ℕ) : ℝ) ≤ 400 * ((A * B_y : ℕ) : ℝ) / (n : ℝ) ^ θ := by
      have h1 : ((200 * A * B_y / p : ℕ) : ℝ) ≤ 200 * ((A * B_y : ℕ) : ℝ) / (p : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast hpr.pos)]
        have h2 : ((200 * A * B_y / p : ℕ) : ℝ) * (p : ℝ) ≤ ((200 * A * B_y : ℕ) : ℝ) := by
          exact_mod_cast Nat.div_mul_le_self (200 * A * B_y) p
        push_cast at h2 ⊢; linarith
      have h2 : 200 * ((A * B_y : ℕ) : ℝ) / (p : ℝ) ≤
          200 * ((A * B_y : ℕ) : ℝ) / ((1 / 2) * (n : ℝ) ^ θ) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hgt.le
      have h3 : 200 * ((A * B_y : ℕ) : ℝ) / ((1 / 2) * (n : ℝ) ^ θ) =
          400 * ((A * B_y : ℕ) : ℝ) / (n : ℝ) ^ θ := by ring
      linarith
    linarith
  have hreal : ((Dstar.card * W : ℕ) : ℝ) ≤
      (P.card : ℝ) * (1 + 400 * ((A * B_y : ℕ) : ℝ) / (n : ℝ) ^ θ) := by
    have h1 : ((Dstar.card * W : ℕ) : ℝ) ≤
        ∑ p ∈ P, ((Dstar.filter fun d ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card : ℝ) := by
      exact_mod_cast hsum_nat
    exact h1.trans ((Finset.sum_le_sum hterm).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))
  have h2 : (P.card : ℝ) * (400 * ((A * B_y : ℕ) : ℝ) / (n : ℝ) ^ θ) ≤ 400 * (n : ℝ) ^ X := by
    rw [show (P.card : ℝ) * (400 * ((A * B_y : ℕ) : ℝ) / (n : ℝ) ^ θ) =
      ((P.card : ℝ) / (n : ℝ) ^ θ) * (400 * ((A * B_y : ℕ) : ℝ)) by ring]
    have hq : (P.card : ℝ) / (n : ℝ) ^ θ ≤ 1 := (div_le_one (by positivity)).mpr hP_le
    have hmul := mul_le_mul hq (mul_le_mul_of_nonneg_left hAB_le (by norm_num : (0 : ℝ) ≤ 400))
      (by positivity) (by norm_num)
    rwa [one_mul] at hmul
  linarith [show (P.card : ℝ) * (1 + 400 * ((A * B_y : ℕ) : ℝ) / (n : ℝ) ^ θ) =
    (P.card : ℝ) + (P.card : ℝ) * (400 * ((A * B_y : ℕ) : ℝ) / (n : ℝ) ^ θ) by ring]

/-- Pairwise codegree bound on a shrunken box `D*` of primitive vectors via the determinant
identity `a₁ * (d₁.1 * d₂.2 - d₁.2 * d₂.1) = b(d₁) * d₂.2 - b(d₂) * d₁.2`. -/
theorem shrunken_box_codeg_le
    {n A B_y s : ℕ} {θ X : ℝ} {a₁ a₂ : ℤ} {P : Finset ℕ} {Dstar : Finset (ℤ × ℤ)}
    (hP_sub : P ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ))
    (hP_ndvd : ∀ p ∈ P, ¬ (p : ℤ) ∣ a₁)
    (hAB_le : ((A * B_y : ℕ) : ℝ) ≤ (n : ℝ) ^ X)
    (hDstar : ∀ d ∈ Dstar, IsPrimDir d ∧ 1 ≤ d.1 ∧ d.1 ≤ (A : ℤ) ∧
      1 ≤ d.2.natAbs ∧ d.2.natAbs ≤ B_y)
    (hdiv_s : ∀ m : ℕ, 0 < m → (m : ℝ) ≤ 2 * (n : ℝ) ^ X →
      ((scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ)).filter fun p ↦ p ∣ m).card ≤ s) :
    ∀ d₁ ∈ Dstar, ∀ d₂ ∈ Dstar, d₁ ≠ d₂ →
      (P.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d₁.1 + a₂ * d₁.2 ∧
        (p : ℤ) ∣ a₁ * d₂.1 + a₂ * d₂.2).card ≤ s := by
  intro d₁ hd₁ d₂ hd₂ hne
  have hs1 := hDstar d₁ hd₁; have hs2 := hDstar d₂ hd₂
  set det : ℤ := d₁.1 * d₂.2 - d₁.2 * d₂.1
  have hdet_ne : det ≠ 0 := primDir_det_ne_zero hs1.1 hs2.1 hne
  have hdet_le : det.natAbs ≤ 2 * (A * B_y) := by
    have ha : (d₁.1 * d₂.2).natAbs ≤ A * B_y := by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul (by omega) hs2.2.2.2.2
    have hb : (d₁.2 * d₂.1).natAbs ≤ A * B_y := by
      rw [Int.natAbs_mul, mul_comm A B_y]; exact Nat.mul_le_mul hs1.2.2.2.2 (by omega)
    have htri := Int.natAbs_sub_le (d₁.1 * d₂.2) (d₁.2 * d₂.1)
    dsimp only [det]; omega
  have hdet_real : (det.natAbs : ℝ) ≤ 2 * (n : ℝ) ^ X :=
    (Nat.cast_le.mpr hdet_le).trans (by rw [Nat.cast_mul, Nat.cast_ofNat]; linarith)
  refine (Finset.card_le_card (t := (scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ)).filter
      fun p ↦ p ∣ det.natAbs) fun p hp ↦ ?_).trans
    (hdiv_s det.natAbs (Int.natAbs_pos.mpr hdet_ne) hdet_real)
  rcases Finset.mem_filter.mp hp with ⟨hpP, h1, h2⟩
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp (mem_scaledPrimeBand_prime (hP_sub hpP))
  have hmul : (p : ℤ) ∣ a₁ * det := by
    rw [show a₁ * det = (a₁ * d₁.1 + a₂ * d₁.2) * d₂.2 - (a₁ * d₂.1 + a₂ * d₂.2) * d₁.2 by
      dsimp only [det]; ring]
    exact dvd_sub (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)
  exact Finset.mem_filter.mpr
    ⟨hP_sub hpP, Int.ofNat_dvd_left.mp ((hpZ.dvd_or_dvd hmul).resolve_left (hP_ndvd p hpP))⟩

/-- Real quotient bound for the shrunken box parameters `(L₁ / (V₁ * p)) * (L₂ / (V₁ * p))`. -/
theorem shrunken_quot_bound {n L₁ L₂ V₁ p_min : ℕ} {β θ₃ η θ : ℝ}
    (hn : 1 ≤ n) (hV₁ : 1 ≤ V₁) (hp : 1 ≤ p_min)
    (hL_le : ((L₁ * L₂ : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 * β))
    (hV1_gt : (n : ℝ) ^ (θ₃ / 3 - η) < (V₁ : ℝ))
    (hp_gt : (1 / 2 : ℝ) * (n : ℝ) ^ θ < (p_min : ℝ)) :
    (((L₁ / (V₁ * p_min)) * (L₂ / (V₁ * p_min)) : ℕ) : ℝ) ≤
      4 * (n : ℝ) ^ (2 * β - 2 * θ₃ / 3 + 2 * η - 2 * θ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set q := V₁ * p_min
  have hq : 1 ≤ q := Nat.mul_pos hV₁ hp
  have hdiv_prod : (((L₁ / q) * (L₂ / q) : ℕ) : ℝ) ≤ ((L₁ * L₂ : ℕ) : ℝ) / (q : ℝ) ^ 2 := by
    have h1 : ((L₁ / q : ℕ) : ℝ) * (q : ℝ) ≤ (L₁ : ℝ) := by exact_mod_cast Nat.div_mul_le_self L₁ q
    have h2 : ((L₂ / q : ℕ) : ℝ) * (q : ℝ) ≤ (L₂ : ℝ) := by exact_mod_cast Nat.div_mul_le_self L₂ q
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (q : ℝ) ^ 2)]
    push_cast; nlinarith [mul_le_mul h1 h2 (by positivity) (by positivity)]
  have hden : (1 / 4 : ℝ) * (n : ℝ) ^ (2 * θ₃ / 3 - 2 * η + 2 * θ) < (q : ℝ) ^ 2 := by
    have hm := mul_lt_mul'' hV1_gt hp_gt (by positivity) (by positivity)
    have hsq := pow_lt_pow_left₀ hm (by positivity) (by decide : 2 ≠ 0)
    have hq_cast : (q : ℝ) = (V₁ : ℝ) * (p_min : ℝ) := by exact_mod_cast rfl
    rw [hq_cast]
    rw [mul_pow, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le,
      ← Real.rpow_natCast ((n : ℝ) ^ θ), ← Real.rpow_mul hn_pos.le,
      show (n : ℝ) ^ ((θ₃ / 3 - η) * (2 : ℕ)) * ((1 / 2) ^ 2 * (n : ℝ) ^ (θ * (2 : ℕ))) =
        (1 / 4) * ((n : ℝ) ^ ((θ₃ / 3 - η) * (2 : ℕ)) * (n : ℝ) ^ (θ * (2 : ℕ))) by ring,
      ← Real.rpow_add hn_pos] at hsq
    convert hsq using 3; push_cast; ring
  refine hdiv_prod.trans ((div_le_div_of_nonneg_right hL_le (by positivity)).trans ?_)
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hden.le).trans_eq ?_
  rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg hn_pos.le,
    show (n : ℝ) ^ (2 * β) * ((1 / 4 : ℝ)⁻¹ * (n : ℝ) ^ (-(2 * θ₃ / 3 - 2 * η + 2 * θ))) =
      4 * ((n : ℝ) ^ (2 * β) * (n : ℝ) ^ (-(2 * θ₃ / 3 - 2 * η + 2 * θ))) by ring,
    ← Real.rpow_add hn_pos]
  congr 2; ring

/-- Potential-drop + heavy-pair extraction: produces a heavy subset `M ⊆ P₁ ×ˢ P₂` where every
pair `(p₁, p₂) ∈ M` has at least `⌊n ^ (θ₃ / 3 - η)⌋₊ + 2` common solutions in `B`. -/
theorem extract_heavy_pairs_from_potential_drop
    {n L₁ L₂ D₃ s₃ C_line T_max : ℕ} {θ₁ θ₂ θ₃ η C_cap γ_cap C_log : ℝ}
    {P₁ P₂ P₃ : Finset ℕ} {f : ℕ × ℕ → ℤ}
    (hn : 4 ≤ n) (hCcap : 0 ≤ C_cap)
    (hP₁_ge : (1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ) ≤ (P₁.card : ℝ))
    (hP₂_ge : (1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ) ≤ (P₂.card : ℝ))
    (hP₃_ge : (1 / 8) * (n : ℝ) ^ θ₃ / Real.log (n : ℝ) ≤ (P₃.card : ℝ))
    (hP₃_le : (P₃.card : ℝ) ≤ (n : ℝ) ^ θ₃)
    (hl3 : ((Nat.log 2 D₃ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ))
    (hCline_le : (C_line : ℝ) ≤ C_cap * Real.log (n : ℝ) * (n : ℝ) ^ γ_cap + 1)
    (hcap₃ : ∀ u ∈ Finset.range L₁ ×ˢ Finset.range L₂,
      (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u).card ≤ D₃)
    (htriple : ∀ u ∈ Finset.range L₁ ×ˢ Finset.range L₂,
      ∀ v ∈ Finset.range L₁ ×ˢ Finset.range L₂,
      ∀ w ∈ Finset.range L₁ ×ˢ Finset.range L₂, det2 u v w ≠ 0 →
      (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f u ∧ (p : ℤ) ∣ f v ∧ (p : ℤ) ∣ f w).card ≤ s₃)
    (hline : ∀ ℓ : (ℤ × ℤ) × ℤ, IsPrimDir ℓ.1 →
      ((P₁ ×ˢ P₂).filter fun pq ↦
        ∃ u ∈ (Finset.range L₁ ×ˢ Finset.range L₂).filter (onLine ℓ),
          (pq.1 : ℤ) ∣ f u ∧ (pq.2 : ℤ) ∣ f u).card ≤ C_line)
    (hcov₀ : ∀ t ∈ P₁ ×ˢ (P₂ ×ˢ P₃),
      ∃ u ∈ Finset.range L₁ ×ˢ Finset.range L₂,
        (t.1 : ℤ) ∣ f u ∧ (t.2.1 : ℤ) ∣ f u ∧ (t.2.2 : ℤ) ∣ f u)
    (hhalt_cond : (((Finset.range L₁ ×ˢ Finset.range L₂).card * D₃ : ℕ) : ℝ) *
      ((n : ℝ) ^ (-(η / 2))) ^ T_max < 1)
    (hsv : 2 * (C_cap * Real.log (n : ℝ) * (n : ℝ) ^ γ_cap + 1) * (T_max : ℝ) *
        (C_log * Real.log (n : ℝ)) ^ T_max <
      ((1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ)) * ((1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ)))
    (hve : ((n : ℝ) ^ (θ₃ / 3 - η) + 2) *
        (8 * ((s₃ : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ (2 * θ₃ / 3 + η / 2)) *
          (C_log * Real.log (n : ℝ)) ^ (T_max + 1)) <
      (1 / 8) * (n : ℝ) ^ θ₃ / Real.log (n : ℝ)) :
    ∃ M : Finset (ℕ × ℕ), M ⊆ P₁ ×ˢ P₂ ∧
      P₁.card * P₂.card ≤ 4 * (Nat.log 2 D₃ + 1) ^ (T_max + 1) * M.card ∧
      ∀ pq ∈ M, ⌊(n : ℝ) ^ (θ₃ / 3 - η)⌋₊ + 2 ≤
        ((Finset.range L₁ ×ˢ Finset.range L₂).filter fun u ↦
          (pq.1 : ℤ) ∣ f u ∧ (pq.2 : ℤ) ∣ f u).card := by
  set B := Finset.range L₁ ×ˢ Finset.range L₂
  set η₀ := η / 2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hP₁_pos : 0 < P₁.card := by
    exact_mod_cast (lt_of_lt_of_le (by positivity) hP₁_ge : (0 : ℝ) < (P₁.card : ℝ))
  have hP₂_pos : 0 < P₂.card := by
    exact_mod_cast (lt_of_lt_of_le (by positivity) hP₂_ge : (0 : ℝ) < (P₂.card : ℝ))
  have hP₃_pos : 0 < P₃.card := by
    exact_mod_cast (lt_of_lt_of_le (by positivity) hP₃_ge : (0 : ℝ) < (P₃.card : ℝ))
  have hsurv_half : 2 * (P₃.card * C_line * T_max * (Nat.log 2 D₃ + 1) ^ T_max) <
      P₁.card * P₂.card * P₃.card := by
    have hreal : 2 * ((C_line : ℝ) * (T_max : ℝ) * ((Nat.log 2 D₃ + 1 : ℕ) : ℝ) ^ T_max) <
        (P₁.card : ℝ) * (P₂.card : ℝ) := by
      have hp := pow_le_pow_left₀ (by positivity) hl3 T_max
      have hm1 : (C_line : ℝ) * (T_max : ℝ) ≤
          (C_cap * Real.log (n : ℝ) * (n : ℝ) ^ γ_cap + 1) * (T_max : ℝ) :=
        mul_le_mul_of_nonneg_right hCline_le (by positivity)
      have hm2 := mul_le_mul hm1 hp (by positivity) (by positivity)
      have h2 := mul_le_mul hP₁_ge hP₂_ge (by positivity) (by positivity)
      linarith
    have hmul := mul_lt_mul_of_pos_right hreal (by exact_mod_cast hP₃_pos : (0 : ℝ) < (P₃.card : ℝ))
    have hcast : ((2 * (P₃.card * C_line * T_max * (Nat.log 2 D₃ + 1) ^ T_max) : ℕ) : ℝ) <
        ((P₁.card * P₂.card * P₃.card : ℕ) : ℝ) := by
      push_cast at hmul ⊢; linarith
    exact_mod_cast hcast
  obtain ⟨U', G', T', Δ, hU'B, _, hT'sub, _, hdeg', hwit', hΔ_cube, hT'_lb⟩ :=
    potential_drop_iteration (B := B) (P₁ := P₁) (P₂ := P₂) (P₃ := P₃) (f := f)
      (D₃ := D₃) (s₃ := s₃) (C_line := C_line) (T_max := T_max) (lam := (n : ℝ) ^ (-η₀))
      (Real.rpow_pos_of_pos hn_pos _) hcap₃ htriple hline hcov₀ hhalt_cond (by omega)
  have hT'_ge : P₁.card * P₂.card * P₃.card ≤ 2 * ((Nat.log 2 D₃ + 1) ^ (T_max + 1) * T'.card) := by
    omega
  obtain ⟨hM_card, hM_sol'⟩ := heavy_pairs_extract hT'sub hdeg' hwit'
  set m_cnt : ℕ × ℕ → ℕ := fun pq ↦ (P₃.filter fun p₃ ↦ (pq.1, (pq.2, p₃)) ∈ T').card
  set M := (P₁ ×ˢ P₂).filter fun pq ↦ T'.card ≤ 2 * (P₁.card * P₂.card) * m_cnt pq
  have hM_ge : P₁.card * P₂.card ≤ 4 * (Nat.log 2 D₃ + 1) ^ (T_max + 1) * M.card := by
    refine Nat.le_of_mul_le_mul_right ?_ hP₃_pos
    calc P₁.card * P₂.card * P₃.card
        ≤ 2 * ((Nat.log 2 D₃ + 1) ^ (T_max + 1) * T'.card) := hT'_ge
      _ ≤ 2 * ((Nat.log 2 D₃ + 1) ^ (T_max + 1) * (2 * P₃.card * M.card)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hM_card)
      _ = (4 * (Nat.log 2 D₃ + 1) ^ (T_max + 1) * M.card) * P₃.card := by ring
  have hΔ_real : (Δ : ℝ) ≤ (s₃ : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ (2 * θ₃ / 3 + η₀) := by
    have hcube : (Δ : ℝ) ^ 3 ≤ ((s₃ : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ (2 * θ₃ / 3 + η₀)) ^ 3 := by
      have hneg : ((n : ℝ) ^ (-η₀)) ^ (-3 : ℝ) = (n : ℝ) ^ (3 * η₀) := by
        rw [← Real.rpow_mul hn_pos.le]; congr 1; ring
      have hP3_sq : (P₃.card : ℝ) ^ 2 ≤ (n : ℝ) ^ (2 * θ₃) := by
        calc (P₃.card : ℝ) ^ 2 ≤ ((n : ℝ) ^ θ₃) ^ 2 := pow_le_pow_left₀ (by positivity) hP₃_le 2
          _ = (n : ℝ) ^ (2 * θ₃) := by
              rw [← Real.rpow_natCast ((n : ℝ) ^ θ₃), ← Real.rpow_mul hn_pos.le]; congr 1; ring
      have hrhs : ((s₃ : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ (2 * θ₃ / 3 + η₀)) ^ 3 =
          (s₃ : ℝ) * (n : ℝ) ^ (3 * η₀) * (n : ℝ) ^ (2 * θ₃) := by
        rw [mul_pow, ← Real.rpow_natCast ((s₃ : ℝ) ^ _), ← Real.rpow_mul (by positivity),
          ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le,
          show ((1 : ℝ) / 3) * (3 : ℕ) = 1 by norm_num, Real.rpow_one, mul_assoc,
          ← Real.rpow_add hn_pos]
        congr 2; push_cast; ring
      rw [hrhs]
      calc (Δ : ℝ) ^ 3 ≤ (s₃ : ℝ) * ((n : ℝ) ^ (-η₀)) ^ (-3 : ℝ) * (P₃.card : ℝ) ^ 2 := hΔ_cube
        _ = (s₃ : ℝ) * (n : ℝ) ^ (3 * η₀) * (P₃.card : ℝ) ^ 2 := by rw [hneg]
        _ ≤ (s₃ : ℝ) * (n : ℝ) ^ (3 * η₀) * (n : ℝ) ^ (2 * θ₃) :=
            mul_le_mul_of_nonneg_left hP3_sq (by positivity)
    by_contra hlt
    linarith [pow_lt_pow_left₀ (not_le.mp hlt) (by positivity) (by decide : 3 ≠ 0)]
  set V : ℕ := ⌊(n : ℝ) ^ (θ₃ / 3 - η)⌋₊ + 2
  refine ⟨M, Finset.filter_subset _ _, hM_ge, fun pq hpq ↦ ?_⟩
  have h1 := hM_sol' pq hpq
  set Spq := B.filter fun u ↦ (pq.1 : ℤ) ∣ f u ∧ (pq.2 : ℤ) ∣ f u
  have hsub : (U'.filter fun u ↦ (pq.1 : ℤ) ∣ f u ∧ (pq.2 : ℤ) ∣ f u).card ≤ Spq.card :=
    Finset.card_le_card (Finset.filter_subset_filter _ hU'B)
  have hP3_le_S : P₃.card ≤ 8 * Δ * (Nat.log 2 D₃ + 1) ^ (T_max + 1) * Spq.card := by
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.mul_pos hP₁_pos hP₂_pos)
    calc P₁.card * P₂.card * P₃.card
        ≤ 2 * ((Nat.log 2 D₃ + 1) ^ (T_max + 1) * T'.card) := hT'_ge
      _ ≤ 2 * ((Nat.log 2 D₃ + 1) ^ (T_max + 1) *
            (4 * (P₁.card * P₂.card) * Δ * Spq.card)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
            (h1.trans (Nat.mul_le_mul_left _ hsub)))
      _ = P₁.card * P₂.card * (8 * Δ * (Nat.log 2 D₃ + 1) ^ (T_max + 1) * Spq.card) := by ring
  have hV_le_real : (V : ℝ) ≤ (n : ℝ) ^ (θ₃ / 3 - η) + 2 := by
    dsimp only [V]; push_cast
    linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (θ₃ / 3 - η))]
  have hV_lt_S : (V : ℝ) * (8 * (Δ : ℝ) * ((Nat.log 2 D₃ + 1 : ℕ) : ℝ) ^ (T_max + 1)) <
      (P₃.card : ℝ) := by
    have hm1 := mul_le_mul hV_le_real
      (mul_le_mul (mul_le_mul_of_nonneg_left hΔ_real (by norm_num : (0 : ℝ) ≤ 8))
        (pow_le_pow_left₀ (by positivity) hl3 (T_max + 1)) (by positivity) (by positivity))
      (by positivity) (by positivity)
    exact (hm1.trans_lt hve).trans_le hP₃_ge
  have hP3_real : (P₃.card : ℝ) ≤
      (Spq.card : ℝ) * (8 * (Δ : ℝ) * ((Nat.log 2 D₃ + 1 : ℕ) : ℝ) ^ (T_max + 1)) := by
    have hcast : (P₃.card : ℝ) ≤
        ((8 * Δ * (Nat.log 2 D₃ + 1) ^ (T_max + 1) * Spq.card : ℕ) : ℝ) := Nat.cast_le.mpr hP3_le_S
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hcast
    linarith
  exact_mod_cast (lt_of_mul_lt_mul_right (hV_lt_S.trans_le hP3_real) (by positivity)).le

/-- Extracts a dyadically uniform shrunken primitive-direction box `D*` with lower-bounded
incidence weight `|D*| * W₁ * W₂ ≥ n ^ (θ₁ + θ₂ - δ)` from branch 4 (`M_{1a}`) of the
four-way pair classification. -/
theorem extract_shrunken_box_from_M1a
    {n L₁ L₂ H V D₁ D₂ D₃ p₁_min p₂_min T_max : ℕ}
    {α β θ₁ θ₂ θ₃ η δ C_log : ℝ} {a₁ a₂ : ℤ} {P₁ P₂ : Finset ℕ} {M : Finset (ℕ × ℕ)}
    (hn : 4 ≤ n) (hV : 2 ≤ V) (hp1m : 1 ≤ p₁_min) (hp2m : 1 ≤ p₂_min)
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hClog : 0 < C_log)
    (hL_le : ((L₁ * L₂ : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 * β))
    (hV1_gt : (n : ℝ) ^ (θ₃ / 3 - η) < ((V - 1 : ℕ) : ℝ))
    (hp₁_gt : (1 / 2 : ℝ) * (n : ℝ) ^ θ₁ < (p₁_min : ℝ))
    (hp₂_gt : (1 / 2 : ℝ) * (n : ℝ) ^ θ₂ < (p₂_min : ℝ))
    (hP₁_ge : (1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ) ≤ (P₁.card : ℝ))
    (hP₁_le : (P₁.card : ℝ) ≤ (n : ℝ) ^ θ₁)
    (hP₂_ge : (1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ) ≤ (P₂.card : ℝ))
    (hP₂_le : (P₂.card : ℝ) ≤ (n : ℝ) ^ θ₂)
    (hD₁_real : (D₁ : ℝ) ≤ (2 / θ₁) * (n : ℝ) ^ α)
    (hD₂_real : (D₂ : ℝ) ≤ (2 / θ₂) * (n : ℝ) ^ α)
    (hl1 : ((Nat.log 2 D₁ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ))
    (hl2 : ((Nat.log 2 D₂ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ))
    (hl3 : ((Nat.log 2 D₃ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ))
    (hM_ge : P₁.card * P₂.card ≤ 4 * (Nat.log 2 D₃ + 1) ^ (T_max + 1) * M.card)
    (hcap₁ : ∀ m : ℕ, 0 < m → m ≤ H → (P₁.filter fun p ↦ p ∣ m).card ≤ D₁)
    (hcap₂ : ∀ m : ℕ, 0 < m → m ≤ H → (P₂.filter fun p ↦ p ∣ m).card ≤ D₂)
    (hBr4 : M.card ≤
      (2 + 2 * (L₁ / ((V - 1) * p₁_min)) * (L₂ / ((V - 1) * p₁_min))) * (P₁.card * D₂) +
      (2 + 2 * (L₁ / ((V - 1) * p₂_min)) * (L₂ / ((V - 1) * p₂_min))) * (D₁ * P₂.card) +
      2 * (D₁ * D₂) +
      ∑ d ∈ (nonAxisPrimDirs (L₁ / (V - 1)) (L₂ / (V - 1))).filter
        (fun d ↦ 0 < (a₁ * d.1 + a₂ * d.2).natAbs ∧ (a₁ * d.1 + a₂ * d.2).natAbs ≤ H),
        (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card *
        (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card)
    (hkl4 : ((2 + 8 * (n : ℝ) ^ (2 * β - 2 * θ₃ / 3 + 2 * η - 2 * θ₁)) *
          ((n : ℝ) ^ θ₁ * ((2 / θ₂) * (n : ℝ) ^ α)) +
        (2 + 8 * (n : ℝ) ^ (2 * β - 2 * θ₃ / 3 + 2 * η - 2 * θ₂)) *
          (((2 / θ₁) * (n : ℝ) ^ α) * (n : ℝ) ^ θ₂) +
        2 * (((2 / θ₁) * (n : ℝ) ^ α) * ((2 / θ₂) * (n : ℝ) ^ α))) *
        (8 * (C_log * Real.log (n : ℝ)) ^ (T_max + 1)) <
      ((1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ)) * ((1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ)))
    (hkl5 : (n : ℝ) ^ (θ₁ + θ₂ - δ) * (32 * (C_log * Real.log (n : ℝ)) ^ (T_max + 3)) <
      ((1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ)) * ((1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ))) :
    ∃ (Dstar : Finset (ℤ × ℤ)) (W₁ W₂ : ℕ),
      1 ≤ L₁ / (V - 1) ∧ 1 ≤ L₂ / (V - 1) ∧
      (((L₁ / (V - 1)) * (L₂ / (V - 1)) : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 * β - 2 * θ₃ / 3 + 2 * η) ∧
      1 ≤ Dstar.card ∧ 1 ≤ W₁ ∧ W₁ ≤ D₁ ∧ 1 ≤ W₂ ∧ W₂ ≤ D₂ ∧
      (n : ℝ) ^ (θ₁ + θ₂ - δ) ≤ ((Dstar.card * W₁ * W₂ : ℕ) : ℝ) ∧
      (∀ d ∈ Dstar, IsPrimDir d ∧ 1 ≤ d.1 ∧ d.1 ≤ ((L₁ / (V - 1) : ℕ) : ℤ) ∧
        1 ≤ d.2.natAbs ∧ d.2.natAbs ≤ L₂ / (V - 1)) ∧
      (∀ d ∈ Dstar, W₁ ≤ (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card) ∧
      (∀ d ∈ Dstar, W₂ ≤ (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  set V₁ := V - 1; set A := L₁ / V₁; set B_y := L₂ / V₁
  set D' := (nonAxisPrimDirs A B_y).filter fun d ↦
    0 < (a₁ * d.1 + a₂ * d.2).natAbs ∧ (a₁ * d.1 + a₂ * d.2).natAbs ≤ H
  let g₁ : ℤ × ℤ → ℕ := fun d ↦ (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card
  let g₂ : ℤ × ℤ → ℕ := fun d ↦ (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card
  set Err := (2 + 2 * (L₁ / (V₁ * p₁_min)) * (L₂ / (V₁ * p₁_min))) * (P₁.card * D₂) +
    (2 + 2 * (L₁ / (V₁ * p₂_min)) * (L₂ / (V₁ * p₂_min))) * (D₁ * P₂.card) + 2 * (D₁ * D₂)
  have hS1 := shrunken_quot_bound (by omega) (by omega : 1 ≤ V₁) hp1m hL_le hV1_gt hp₁_gt
  have hS2 := shrunken_quot_bound (by omega) (by omega : 1 ≤ V₁) hp2m hL_le hV1_gt hp₂_gt
  have hErr_le : (Err : ℝ) ≤
      (2 + 8 * (n : ℝ) ^ (2 * β - 2 * θ₃ / 3 + 2 * η - 2 * θ₁)) *
        ((n : ℝ) ^ θ₁ * ((2 / θ₂) * (n : ℝ) ^ α)) +
      (2 + 8 * (n : ℝ) ^ (2 * β - 2 * θ₃ / 3 + 2 * η - 2 * θ₂)) *
        (((2 / θ₁) * (n : ℝ) ^ α) * (n : ℝ) ^ θ₂) +
      2 * (((2 / θ₁) * (n : ℝ) ^ α) * ((2 / θ₂) * (n : ℝ) ^ α)) := by
    dsimp only [Err]; push_cast
    have hm1 := mul_le_mul (show (2 : ℝ) + 2 * ((L₁ / (V₁ * p₁_min) : ℕ) : ℝ) *
        ((L₂ / (V₁ * p₁_min) : ℕ) : ℝ) ≤
        2 + 8 * (n : ℝ) ^ (2 * β - 2 * θ₃ / 3 + 2 * η - 2 * θ₁) by push_cast at hS1; linarith)
      (mul_le_mul hP₁_le hD₂_real (by positivity) (by positivity)) (by positivity) (by positivity)
    have hm2 := mul_le_mul (show (2 : ℝ) + 2 * ((L₁ / (V₁ * p₂_min) : ℕ) : ℝ) *
        ((L₂ / (V₁ * p₂_min) : ℕ) : ℝ) ≤
        2 + 8 * (n : ℝ) ^ (2 * β - 2 * θ₃ / 3 + 2 * η - 2 * θ₂) by push_cast at hS2; linarith)
      (mul_le_mul hD₁_real hP₂_le (by positivity) (by positivity)) (by positivity) (by positivity)
    have hm3 := mul_le_mul hD₁_real hD₂_real (by positivity) (by positivity)
    linarith
  have hErr_half : 2 * Err < M.card := by
    have hreal : (Err : ℝ) * (8 * ((Nat.log 2 D₃ + 1 : ℕ) : ℝ) ^ (T_max + 1)) <
        (P₁.card : ℝ) * (P₂.card : ℝ) := by
      have h1 := mul_le_mul hErr_le (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hl3 (T_max + 1)) (by norm_num : (0 : ℝ) ≤ 8))
        (by positivity) (by positivity)
      exact (h1.trans_lt hkl4).trans_le (mul_le_mul hP₁_ge hP₂_ge (by positivity) (by positivity))
    have hM_real : (P₁.card : ℝ) * (P₂.card : ℝ) ≤
        4 * ((Nat.log 2 D₃ + 1 : ℕ) : ℝ) ^ (T_max + 1) * (M.card : ℝ) := by exact_mod_cast hM_ge
    have hlt' : (2 * (Err : ℝ)) * (4 * ((Nat.log 2 D₃ + 1 : ℕ) : ℝ) ^ (T_max + 1)) <
        (M.card : ℝ) * (4 * ((Nat.log 2 D₃ + 1 : ℕ) : ℝ) ^ (T_max + 1)) := by linarith
    exact_mod_cast lt_of_mul_lt_mul_right hlt' (by positivity)
  have hsum_ge : P₁.card * P₂.card ≤
      8 * (Nat.log 2 D₃ + 1) ^ (T_max + 1) * ∑ d ∈ D', g₁ d * g₂ d := by
    change M.card ≤ Err + ∑ d ∈ D', g₁ d * g₂ d at hBr4
    have hM2 : M.card ≤ 2 * ∑ d ∈ D', g₁ d * g₂ d := by omega
    calc P₁.card * P₂.card
        ≤ 4 * (Nat.log 2 D₃ + 1) ^ (T_max + 1) * M.card := hM_ge
      _ ≤ 4 * (Nat.log 2 D₃ + 1) ^ (T_max + 1) * (2 * ∑ d ∈ D', g₁ d * g₂ d) :=
          Nat.mul_le_mul_left _ hM2
      _ = 8 * (Nat.log 2 D₃ + 1) ^ (T_max + 1) * ∑ d ∈ D', g₁ d * g₂ d := by ring
  have hsum_pos : 0 < ∑ d ∈ D', g₁ d * g₂ d := by
    have hP1_pos : 0 < P₁.card := by
      exact_mod_cast (lt_of_lt_of_le (by positivity) hP₁_ge : (0 : ℝ) < (P₁.card : ℝ))
    have hP2_pos : 0 < P₂.card := by
      exact_mod_cast (lt_of_lt_of_le (by positivity) hP₂_ge : (0 : ℝ) < (P₂.card : ℝ))
    have hP12_pos : 0 < P₁.card * P₂.card := Nat.mul_pos hP1_pos hP2_pos
    by_contra h0; have : ∑ d ∈ D', g₁ d * g₂ d = 0 := by omega
    rw [this, mul_zero] at hsum_ge; omega
  obtain ⟨Dstar, W₁, W₂, hDstar_sub, hDstar_pos, hW₁_pos, hW₁_le, hW₂_pos, hW₂_le, hDstar_deg,
      hDstar_sum⟩ := dyadic_direction_bucket (g₁ := g₁) (g₂ := g₂) (D₁ := D₁) (D₂ := D₂)
    (fun d hd ↦ by
      have heq : (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2) =
          P₁.filter fun p ↦ p ∣ (a₁ * d.1 + a₂ * d.2).natAbs := by
        ext p; simp only [Finset.mem_filter, Int.ofNat_dvd_left]
      dsimp only [g₁]; rw [heq]
      exact hcap₁ _ (Finset.mem_filter.mp hd).2.1 (Finset.mem_filter.mp hd).2.2)
    (fun d hd ↦ by
      have heq : (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2) =
          P₂.filter fun p ↦ p ∣ (a₁ * d.1 + a₂ * d.2).natAbs := by
        ext p; simp only [Finset.mem_filter, Int.ofNat_dvd_left]
      dsimp only [g₂]; rw [heq]
      exact hcap₂ _ (Finset.mem_filter.mp hd).2.1 (Finset.mem_filter.mp hd).2.2)
    hsum_pos
  have hDstar_spec : ∀ d ∈ Dstar, IsPrimDir d ∧ 1 ≤ d.1 ∧ d.1 ≤ (A : ℤ) ∧
      1 ≤ d.2.natAbs ∧ d.2.natAbs ≤ B_y := fun d hd ↦ by
    have hdna := (Finset.mem_filter.mp (hDstar_sub hd)).1
    rcases Finset.mem_filter.mp hdna with ⟨hmem, hpr⟩
    rcases Finset.mem_product.mp hmem with ⟨h1, h2⟩
    rcases Finset.mem_Icc.mp h1 with ⟨h1l, h1u⟩
    rcases Finset.mem_union.mp h2 with hneg | hpos
    · rcases Finset.mem_Icc.mp hneg with ⟨h2l, h2u⟩; exact ⟨hpr, h1l, h1u, by omega, by omega⟩
    · rcases Finset.mem_Icc.mp hpos with ⟨h2l, h2u⟩; exact ⟨hpr, h1l, h1u, by omega, by omega⟩
  obtain ⟨d₀, hd₀⟩ := Finset.card_pos.mp hDstar_pos
  have hd₀s := hDstar_spec d₀ hd₀
  have hA1 : 1 ≤ A := by omega
  have hB1 : 1 ≤ B_y := by omega
  have hAB_le : ((A * B_y : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 * β - 2 * θ₃ / 3 + 2 * η) := by
    have hV₁_pos : (0 : ℝ) < (V₁ : ℝ) := by exact_mod_cast (by omega : 0 < V₁)
    have hdiv_prod : (((L₁ / V₁) * (L₂ / V₁) : ℕ) : ℝ) ≤ ((L₁ * L₂ : ℕ) : ℝ) / (V₁ : ℝ) ^ 2 := by
      have h1 : ((L₁ / V₁ : ℕ) : ℝ) * (V₁ : ℝ) ≤ (L₁ : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self L₁ V₁
      have h2 : ((L₂ / V₁ : ℕ) : ℝ) * (V₁ : ℝ) ≤ (L₂ : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self L₂ V₁
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (V₁ : ℝ) ^ 2)]
      have hm := mul_le_mul h1 h2 (by positivity) (by positivity)
      rw [Nat.cast_mul, Nat.cast_mul]
      linarith [show ((L₁ / V₁ : ℕ) : ℝ) * ((L₂ / V₁ : ℕ) : ℝ) * (V₁ : ℝ) ^ 2 =
        ((L₁ / V₁ : ℕ) : ℝ) * (V₁ : ℝ) * (((L₂ / V₁ : ℕ) : ℝ) * (V₁ : ℝ)) by ring]
    have hV1_sq : (n : ℝ) ^ (2 * θ₃ / 3 - 2 * η) < (V₁ : ℝ) ^ 2 := by
      have hsq := pow_lt_pow_left₀ hV1_gt (by positivity) (by decide : 2 ≠ 0)
      rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le] at hsq
      convert hsq using 2; push_cast; ring
    refine hdiv_prod.trans ((div_le_div_of_nonneg_right hL_le (by positivity)).trans ?_)
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hV1_sq.le).trans_eq ?_
    rw [← Real.rpow_sub hn_pos]; congr 1; ring
  have hDWW_ge : (n : ℝ) ^ (θ₁ + θ₂ - δ) ≤ ((Dstar.card * W₁ * W₂ : ℕ) : ℝ) := by
    have hnat : P₁.card * P₂.card ≤ 32 * (Nat.log 2 D₃ + 1) ^ (T_max + 1) *
        (Nat.log 2 D₁ + 1) * (Nat.log 2 D₂ + 1) * (Dstar.card * W₁ * W₂) := by
      calc P₁.card * P₂.card
          ≤ 8 * (Nat.log 2 D₃ + 1) ^ (T_max + 1) * ∑ d ∈ D', g₁ d * g₂ d := hsum_ge
        _ ≤ 8 * (Nat.log 2 D₃ + 1) ^ (T_max + 1) *
              (4 * (Nat.log 2 D₁ + 1) * (Nat.log 2 D₂ + 1) * (Dstar.card * W₁ * W₂)) :=
            Nat.mul_le_mul_left _ hDstar_sum
        _ = 32 * (Nat.log 2 D₃ + 1) ^ (T_max + 1) *
              (Nat.log 2 D₁ + 1) * (Nat.log 2 D₂ + 1) * (Dstar.card * W₁ * W₂) := by ring
    have hreal : (P₁.card : ℝ) * (P₂.card : ℝ) ≤
        (32 * (C_log * Real.log (n : ℝ)) ^ (T_max + 3)) * ((Dstar.card * W₁ * W₂ : ℕ) : ℝ) := by
      have h1 : (P₁.card : ℝ) * (P₂.card : ℝ) ≤
          (32 * ((Nat.log 2 D₃ + 1 : ℕ) : ℝ) ^ (T_max + 1) *
            ((Nat.log 2 D₁ + 1 : ℕ) : ℝ) * ((Nat.log 2 D₂ + 1 : ℕ) : ℝ)) *
            ((Dstar.card * W₁ * W₂ : ℕ) : ℝ) := by exact_mod_cast hnat
      have h2 : 32 * ((Nat.log 2 D₃ + 1 : ℕ) : ℝ) ^ (T_max + 1) *
          ((Nat.log 2 D₁ + 1 : ℕ) : ℝ) * ((Nat.log 2 D₂ + 1 : ℕ) : ℝ) ≤
          32 * (C_log * Real.log (n : ℝ)) ^ (T_max + 3) := by
        have hp := pow_le_pow_left₀ (by positivity) hl3 (T_max + 1)
        have hm := mul_le_mul (mul_le_mul hp hl1 (by positivity) (by positivity)) hl2
          (by positivity) (by positivity)
        have hrew : (C_log * Real.log (n : ℝ)) ^ (T_max + 3) =
            (C_log * Real.log (n : ℝ)) ^ (T_max + 1) * (C_log * Real.log (n : ℝ)) *
              (C_log * Real.log (n : ℝ)) := by ring
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
    have hlb := hkl5.trans_le (mul_le_mul hP₁_ge hP₂_ge (by positivity) (by positivity))
    exact le_of_mul_le_mul_right (by linarith :
      (n : ℝ) ^ (θ₁ + θ₂ - δ) * (32 * (C_log * Real.log (n : ℝ)) ^ (T_max + 3)) ≤
        ((Dstar.card * W₁ * W₂ : ℕ) : ℝ) * (32 * (C_log * Real.log (n : ℝ)) ^ (T_max + 3)))
      (by positivity)
  exact ⟨Dstar, W₁, W₂, hA1, hB1, hAB_le, hDstar_pos, hW₁_pos, hW₁_le, hW₂_pos, hW₂_le,
    hDWW_ge, hDstar_spec, fun d hd ↦ (hDstar_deg d hd).1, fun d hd ↦ (hDstar_deg d hd).2⟩

end Papers.rank2_umans_wang_refutation

end
