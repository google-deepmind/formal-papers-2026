module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import PaperLib.Combinatorics.Additive.GeneralizedArithmeticProgression
public import Papers.rank2_umans_wang_refutation.PrimeBandRosser
public import Papers.rank2_umans_wang_refutation.Rank2LatticeGeometry
public import Papers.rank2_umans_wang_refutation.SuperChebyshevRank2Classification
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Log

import Papers.rank2_umans_wang_refutation.UnboundedRankSlicedPotential
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sliced Heavy-Pair and Shrunken-Box Extraction Helpers

This internal helper module bridges `UnboundedRankSlicedPotential` and
`UnboundedRankSuperChebyshev`, supplying:

* `Papers.rank2_umans_wang_refutation.sliced_heavy_pairs_extract`: polymorphic heavy-pair
  averaging from a halted sliced potential-drop subgraph.
* `Papers.rank2_umans_wang_refutation.sliced_shrunken_quot_bound`: exact fiber-canceling real
  quotient bound for `(L_a / (V₁ * p)) * (L_b / (V₁ * p))`.
* `Papers.rank2_umans_wang_refutation.extract_sliced_heavy_pairs`: extracts a dense set of heavy
  prime pairs `M ⊆ P₁ × P₂` with multiplicity `≥ ⌊n ^ (θ₃ / 3 - η)⌋₊ + 2 * Z.card` in `Z ×ˢ B₂`.
* `Papers.rank2_umans_wang_refutation.extract_sliced_shrunken_box_from_M1a`: extracts a dyadically
  uniform shrunken primitive-direction box `D*` of area `≤ n ^ (2 * β + τ - 2 * θ₃ / 3 + 2 * η)`
  from Branch 4 of `sliced_four_way_pair_classification`.
-/

public section

namespace Papers.rank2_umans_wang_refutation

open scoped BigOperators

/-- Polymorphic heavy-pair averaging from a halted potential-drop subgraph `(U, G, T, Δ)` on an
arbitrary finite ambient vertex type `α`. -/
theorem sliced_heavy_pairs_extract {α : Type*} [DecidableEq α]
    {P₁ P₂ P₃ : Finset ℕ} {U : Finset α} {G : Finset (α × ℕ)}
    {T : Finset (ℕ × ℕ × ℕ)} {f : α → ℤ} {Δ : ℕ}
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
        rcases Finset.mem_product.mp (hTsub h) with ⟨h1, h23⟩
        rcases Finset.mem_product.mp h23 with ⟨h2, h3⟩
        exact ⟨(p₁, p₂), ⟨h1, h2⟩, p₃, ⟨h3, h⟩, rfl⟩
      · rintro ⟨⟨a, b⟩, _, c, ⟨_, hc⟩, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, h23⟩
        rcases Prod.mk.inj h23 with ⟨rfl, rfl⟩; exact hc
    rw [hsub, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun _ _ ↦
        Finset.card_image_of_injective _ fun _ _ h ↦ congrArg (Prod.snd ∘ Prod.snd) h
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
    have hle : ∑ pq ∈ M, m pq ≤ M.card * P₃.card :=
      (Finset.sum_le_sum fun _ _ ↦ Finset.card_filter_le _ _).trans_eq
        (by rw [Finset.sum_const, smul_eq_mul])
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

/-- Exact fiber-canceling real quotient bound for `(L_a / (V₁ * p_min)) * (L_b / (V₁ * p_min))`
when `F_eff * (L_a * L_b) ≤ n ^ (2 * β)`, `F_eff ≤ n ^ τ`, and `n ^ (θ₃ / 3 - η) < V₁ * F_eff`. -/
theorem sliced_shrunken_quot_bound
    {n L_a L_b F_eff V₁ p_min : ℕ} {β τ θ₃ η θ : ℝ}
    (hn : 1 ≤ n) (hF : 1 ≤ F_eff) (hV₁ : 1 ≤ V₁) (hp : 1 ≤ p_min)
    (hF_le : (F_eff : ℝ) ≤ (n : ℝ) ^ τ)
    (hFL_le : ((F_eff * (L_a * L_b) : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 * β))
    (hVF_gt : (n : ℝ) ^ (θ₃ / 3 - η) < (V₁ : ℝ) * (F_eff : ℝ))
    (hp_gt : (1 / 2 : ℝ) * (n : ℝ) ^ θ < (p_min : ℝ)) :
    (((L_a / (V₁ * p_min)) * (L_b / (V₁ * p_min)) : ℕ) : ℝ) ≤
      4 * (n : ℝ) ^ (2 * β + τ - 2 * θ₃ / 3 + 2 * η - 2 * θ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hF_pos : (0 : ℝ) < (F_eff : ℝ) := by exact_mod_cast hF
  set q := V₁ * p_min
  have hq : 1 ≤ q := Nat.mul_pos hV₁ hp
  have hdiv_prod : (((L_a / q) * (L_b / q) : ℕ) : ℝ) ≤
      ((F_eff * (L_a * L_b) : ℕ) : ℝ) * (F_eff : ℝ) /
        ((V₁ : ℝ) * (F_eff : ℝ) * (p_min : ℝ)) ^ 2 := by
    have h1 : ((L_a / q : ℕ) : ℝ) * (q : ℝ) ≤ (L_a : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self L_a q
    have h2 : ((L_b / q : ℕ) : ℝ) * (q : ℝ) ≤ (L_b : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self L_b q
    have hprod : ((L_a / q : ℕ) : ℝ) * ((L_b / q : ℕ) : ℝ) * (q : ℝ) ^ 2 ≤
        (L_a : ℝ) * (L_b : ℝ) := by
      have hm := mul_le_mul h1 h2 (by positivity) (by positivity)
      linarith [show ((L_a / q : ℕ) : ℝ) * ((L_b / q : ℕ) : ℝ) * (q : ℝ) ^ 2 =
        ((L_a / q : ℕ) : ℝ) * (q : ℝ) * (((L_b / q : ℕ) : ℝ) * (q : ℝ)) by ring]
    rw [le_div_iff₀ (by positivity)]
    have hq_cast : (q : ℝ) = (V₁ : ℝ) * (p_min : ℝ) := by exact_mod_cast rfl
    have hmul := mul_le_mul_of_nonneg_right hprod (sq_nonneg (F_eff : ℝ))
    push_cast; rw [hq_cast] at hmul
    linarith [show ((L_a / (V₁ * p_min) : ℕ) : ℝ) * ((L_b / (V₁ * p_min) : ℕ) : ℝ) *
        ((V₁ : ℝ) * (F_eff : ℝ) * (p_min : ℝ)) ^ 2 =
        ((L_a / (V₁ * p_min) : ℕ) : ℝ) * ((L_b / (V₁ * p_min) : ℕ) : ℝ) *
        ((V₁ : ℝ) * (p_min : ℝ)) ^ 2 * (F_eff : ℝ) ^ 2 by ring,
      show (L_a : ℝ) * (L_b : ℝ) * (F_eff : ℝ) ^ 2 =
        (F_eff : ℝ) * ((L_a : ℝ) * (L_b : ℝ)) * (F_eff : ℝ) by ring]
  have hnum : ((F_eff * (L_a * L_b) : ℕ) : ℝ) * (F_eff : ℝ) ≤ (n : ℝ) ^ (2 * β + τ) :=
    (mul_le_mul hFL_le hF_le (by positivity) (by positivity)).trans_eq
      (Real.rpow_add hn_pos _ _).symm
  have hden : (1 / 4 : ℝ) * (n : ℝ) ^ (2 * θ₃ / 3 - 2 * η + 2 * θ) <
      ((V₁ : ℝ) * (F_eff : ℝ) * (p_min : ℝ)) ^ 2 := by
    have hm := mul_lt_mul'' hVF_gt hp_gt (by positivity) (by positivity)
    have hsq := pow_lt_pow_left₀ hm (by positivity) (by decide : 2 ≠ 0)
    rw [mul_pow, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le,
      ← Real.rpow_natCast ((n : ℝ) ^ θ), ← Real.rpow_mul hn_pos.le,
      show (n : ℝ) ^ ((θ₃ / 3 - η) * (2 : ℕ)) * ((1 / 2) ^ 2 * (n : ℝ) ^ (θ * (2 : ℕ))) =
        (1 / 4) * ((n : ℝ) ^ ((θ₃ / 3 - η) * (2 : ℕ)) * (n : ℝ) ^ (θ * (2 : ℕ))) by ring,
      ← Real.rpow_add hn_pos] at hsq
    convert hsq using 3; push_cast; ring
  refine hdiv_prod.trans ((div_le_div_of_nonneg_right hnum (by positivity)).trans ?_)
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hden.le).trans_eq ?_
  rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg hn_pos.le,
    show (n : ℝ) ^ (2 * β + τ) * ((1 / 4 : ℝ)⁻¹ * (n : ℝ) ^ (-(2 * θ₃ / 3 - 2 * η + 2 * θ))) =
      4 * ((n : ℝ) ^ (2 * β + τ) * (n : ℝ) ^ (-(2 * θ₃ / 3 - 2 * η + 2 * θ))) by ring,
    ← Real.rpow_add hn_pos]
  congr 2; ring

/-- Sliced potential-drop + heavy-pair extraction: produces `M ⊆ P₁ ×ˢ P₂` where every pair has at
least `⌊n ^ (θ₃ / 3 - η)⌋₊ + 2 * Z.card` common solutions in `Z ×ˢ ([0, L_a) × [0, L_b))`. -/
theorem extract_sliced_heavy_pairs
    {n L_a L_b D₃ s₃ C_line T_max : ℕ} {τ θ₁ θ₂ θ₃ η C_cap γ_cap C_log : ℝ}
    {Z : Finset ℤ} {P₁ P₂ P₃ : Finset ℕ} {f : ℤ × (ℕ × ℕ) → ℤ}
    (hn : 4 ≤ n) (hCcap : 0 ≤ C_cap) (hZ_le : (Z.card : ℝ) ≤ (n : ℝ) ^ τ)
    (hτ_V : τ ≤ θ₃ / 3 - η)
    (hP₁_ge : (1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ) ≤ (P₁.card : ℝ))
    (hP₂_ge : (1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ) ≤ (P₂.card : ℝ))
    (hP₃_ge : (1 / 8) * (n : ℝ) ^ θ₃ / Real.log (n : ℝ) ≤ (P₃.card : ℝ))
    (hP₃_le : (P₃.card : ℝ) ≤ (n : ℝ) ^ θ₃)
    (hl3 : ((Nat.log 2 D₃ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ))
    (hCline_le : (C_line : ℝ) ≤ C_cap * Real.log (n : ℝ) * (n : ℝ) ^ γ_cap + 1)
    (hcap₃ : ∀ z ∈ Z, ∀ u ∈ Finset.range L_a ×ˢ Finset.range L_b,
      (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f (z, u)).card ≤ D₃)
    (htriple : ∀ z ∈ Z, ∀ u ∈ Finset.range L_a ×ˢ Finset.range L_b,
      ∀ v ∈ Finset.range L_a ×ˢ Finset.range L_b,
      ∀ w ∈ Finset.range L_a ×ˢ Finset.range L_b, det2 u v w ≠ 0 →
      (P₃.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f (z, u) ∧ (p : ℤ) ∣ f (z, v) ∧
        (p : ℤ) ∣ f (z, w)).card ≤ s₃)
    (hline : ∀ z ∈ Z, ∀ ℓ : (ℤ × ℤ) × ℤ, IsPrimDir ℓ.1 →
      ((P₁ ×ˢ P₂).filter fun pq ↦
        ∃ u ∈ (Finset.range L_a ×ˢ Finset.range L_b).filter (onLine ℓ),
          (pq.1 : ℤ) ∣ f (z, u) ∧ (pq.2 : ℤ) ∣ f (z, u)).card ≤ C_line)
    (hcov₀ : ∀ t ∈ P₁ ×ˢ (P₂ ×ˢ P₃),
      ∃ zu ∈ Z ×ˢ (Finset.range L_a ×ˢ Finset.range L_b),
        (t.1 : ℤ) ∣ f zu ∧ (t.2.1 : ℤ) ∣ f zu ∧ (t.2.2 : ℤ) ∣ f zu)
    (hhalt_cond : (((Z ×ˢ (Finset.range L_a ×ˢ Finset.range L_b)).card * D₃ : ℕ) : ℝ) *
      ((n : ℝ) ^ (-(η / 2))) ^ T_max < 1)
    (hsv : 2 * ((n : ℝ) ^ τ * (C_cap * Real.log (n : ℝ) * (n : ℝ) ^ γ_cap + 1)) * (T_max : ℝ) *
        (C_log * Real.log (n : ℝ)) ^ T_max <
      ((1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ)) * ((1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ)))
    (hve : (3 * (n : ℝ) ^ (θ₃ / 3 - η)) *
        (8 * ((s₃ : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ (2 * θ₃ / 3 + η / 2)) *
          (C_log * Real.log (n : ℝ)) ^ (T_max + 1)) <
      (1 / 8) * (n : ℝ) ^ θ₃ / Real.log (n : ℝ)) :
    ∃ M : Finset (ℕ × ℕ), M ⊆ P₁ ×ˢ P₂ ∧
      P₁.card * P₂.card ≤ 4 * (Nat.log 2 D₃ + 1) ^ (T_max + 1) * M.card ∧
      ∀ pq ∈ M, ⌊(n : ℝ) ^ (θ₃ / 3 - η)⌋₊ + 2 * Z.card ≤
        ((Z ×ˢ (Finset.range L_a ×ˢ Finset.range L_b)).filter fun zu ↦
          (pq.1 : ℤ) ∣ f zu ∧ (pq.2 : ℤ) ∣ f zu).card := by
  set B₂ := Finset.range L_a ×ˢ Finset.range L_b
  set η₀ := η / 2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hP₁_pos : 0 < P₁.card := by
    exact_mod_cast (lt_of_lt_of_le (by positivity) hP₁_ge : (0 : ℝ) < (P₁.card : ℝ))
  have hP₂_pos : 0 < P₂.card := by
    exact_mod_cast (lt_of_lt_of_le (by positivity) hP₂_ge : (0 : ℝ) < (P₂.card : ℝ))
  have hP₃_pos : 0 < P₃.card := by
    exact_mod_cast (lt_of_lt_of_le (by positivity) hP₃_ge : (0 : ℝ) < (P₃.card : ℝ))
  have hsurv_half : 2 * (Z.card * P₃.card * C_line * T_max * (Nat.log 2 D₃ + 1) ^ T_max) <
      P₁.card * P₂.card * P₃.card := by
    have hreal : 2 * (((Z.card : ℝ) * (C_line : ℝ)) * (T_max : ℝ) *
        ((Nat.log 2 D₃ + 1 : ℕ) : ℝ) ^ T_max) < (P₁.card : ℝ) * (P₂.card : ℝ) := by
      have hp := pow_le_pow_left₀ (by positivity) hl3 T_max
      have hZC : (Z.card : ℝ) * (C_line : ℝ) ≤
          (n : ℝ) ^ τ * (C_cap * Real.log (n : ℝ) * (n : ℝ) ^ γ_cap + 1) :=
        mul_le_mul hZ_le hCline_le (by positivity) (by positivity)
      have hm1 : (Z.card : ℝ) * (C_line : ℝ) * (T_max : ℝ) ≤
          (n : ℝ) ^ τ * (C_cap * Real.log (n : ℝ) * (n : ℝ) ^ γ_cap + 1) * (T_max : ℝ) :=
        mul_le_mul_of_nonneg_right hZC (by positivity)
      have hm2 := mul_le_mul hm1 hp (by positivity) (by positivity)
      have h2 := mul_le_mul hP₁_ge hP₂_ge (by positivity) (by positivity)
      linarith
    have hmul := mul_lt_mul_of_pos_right hreal (by exact_mod_cast hP₃_pos : (0 : ℝ) < (P₃.card : ℝ))
    have hcast : ((2 * (Z.card * P₃.card * C_line * T_max * (Nat.log 2 D₃ + 1) ^ T_max) : ℕ) : ℝ) <
        ((P₁.card * P₂.card * P₃.card : ℕ) : ℝ) := by
      push_cast at hmul ⊢; linarith
    exact_mod_cast hcast
  obtain ⟨U', G', T', Δ, hU'B, _, hT'sub, _, hdeg', hwit', hΔ_cube, hT'_lb⟩ :=
    sliced_potential_drop_iteration (Z := Z) (B₂ := B₂) (P₁ := P₁) (P₂ := P₂) (P₃ := P₃) (f := f)
      (D₃ := D₃) (s₃ := s₃) (C_line := C_line) (T_max := T_max) (lam := (n : ℝ) ^ (-η₀))
      (Real.rpow_pos_of_pos hn_pos _) hcap₃ htriple hline hcov₀ hhalt_cond (by omega)
  have hT'_ge : P₁.card * P₂.card * P₃.card ≤ 2 * ((Nat.log 2 D₃ + 1) ^ (T_max + 1) * T'.card) := by
    omega
  obtain ⟨hM_card, hM_sol'⟩ := sliced_heavy_pairs_extract hT'sub hdeg' hwit'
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
  set V : ℕ := ⌊(n : ℝ) ^ (θ₃ / 3 - η)⌋₊ + 2 * Z.card
  refine ⟨M, Finset.filter_subset _ _, hM_ge, fun pq hpq ↦ ?_⟩
  have h1 := hM_sol' pq hpq
  set Spq := (Z ×ˢ B₂).filter fun zu ↦ (pq.1 : ℤ) ∣ f zu ∧ (pq.2 : ℤ) ∣ f zu
  have hsub : (U'.filter fun zu ↦ (pq.1 : ℤ) ∣ f zu ∧ (pq.2 : ℤ) ∣ f zu).card ≤ Spq.card :=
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
  have hV_le_real : (V : ℝ) ≤ 3 * (n : ℝ) ^ (θ₃ / 3 - η) := by
    have hZ_pow : (Z.card : ℝ) ≤ (n : ℝ) ^ (θ₃ / 3 - η) :=
      hZ_le.trans (Real.rpow_le_rpow_of_exponent_le h1n hτ_V)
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

/-- Extracts a dyadically uniform shrunken primitive-direction box `D*` of area
`≤ n ^ (2 * β + τ - 2 * θ₃ / 3 + 2 * η)` from Branch 4 of `sliced_four_way_pair_classification`. -/
theorem extract_sliced_shrunken_box_from_M1a
    {n L_a L_b F_eff H V₁ D₁ D₂ D₃ p₁_min p₂_min T_max : ℕ}
    {α β τ θ₁ θ₂ θ₃ η δ C_log : ℝ} {a₁ a₂ : ℤ} {P₁ P₂ : Finset ℕ} {M : Finset (ℕ × ℕ)}
    (hn : 4 ≤ n) (hF : 1 ≤ F_eff) (hV₁ : 1 ≤ V₁) (hp1m : 1 ≤ p₁_min) (hp2m : 1 ≤ p₂_min)
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hClog : 0 < C_log)
    (hF_le : (F_eff : ℝ) ≤ (n : ℝ) ^ τ)
    (hFL_le : ((F_eff * (L_a * L_b) : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 * β))
    (hVF_gt : (n : ℝ) ^ (θ₃ / 3 - η) < (V₁ : ℝ) * (F_eff : ℝ))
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
      (2 + 2 * (L_a / (V₁ * p₁_min)) * (L_b / (V₁ * p₁_min))) * (P₁.card * D₂) +
      (2 + 2 * (L_a / (V₁ * p₂_min)) * (L_b / (V₁ * p₂_min))) * (D₁ * P₂.card) +
      2 * (D₁ * D₂) +
      ∑ d ∈ (nonAxisPrimDirs (L_a / V₁) (L_b / V₁)).filter
        (fun d ↦ 0 < (a₁ * d.1 + a₂ * d.2).natAbs ∧ (a₁ * d.1 + a₂ * d.2).natAbs ≤ H),
        (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card *
        (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card)
    (hkl4 : ((2 + 8 * (n : ℝ) ^ (2 * β + τ - 2 * θ₃ / 3 + 2 * η - 2 * θ₁)) *
          ((n : ℝ) ^ θ₁ * ((2 / θ₂) * (n : ℝ) ^ α)) +
        (2 + 8 * (n : ℝ) ^ (2 * β + τ - 2 * θ₃ / 3 + 2 * η - 2 * θ₂)) *
          (((2 / θ₁) * (n : ℝ) ^ α) * (n : ℝ) ^ θ₂) +
        2 * (((2 / θ₁) * (n : ℝ) ^ α) * ((2 / θ₂) * (n : ℝ) ^ α))) *
        (8 * (C_log * Real.log (n : ℝ)) ^ (T_max + 1)) <
      ((1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ)) * ((1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ)))
    (hkl5 : (n : ℝ) ^ (θ₁ + θ₂ - δ) * (32 * (C_log * Real.log (n : ℝ)) ^ (T_max + 3)) <
      ((1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ)) * ((1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ))) :
    ∃ (Dstar : Finset (ℤ × ℤ)) (W₁ W₂ : ℕ),
      1 ≤ L_a / V₁ ∧ 1 ≤ L_b / V₁ ∧
      (((L_a / V₁) * (L_b / V₁) : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 * β + τ - 2 * θ₃ / 3 + 2 * η) ∧
      1 ≤ Dstar.card ∧ 1 ≤ W₁ ∧ W₁ ≤ D₁ ∧ 1 ≤ W₂ ∧ W₂ ≤ D₂ ∧
      (n : ℝ) ^ (θ₁ + θ₂ - δ) ≤ ((Dstar.card * W₁ * W₂ : ℕ) : ℝ) ∧
      (∀ d ∈ Dstar, IsPrimDir d ∧ 1 ≤ d.1 ∧ d.1 ≤ ((L_a / V₁ : ℕ) : ℤ) ∧
        1 ≤ d.2.natAbs ∧ d.2.natAbs ≤ L_b / V₁) ∧
      (∀ d ∈ Dstar, W₁ ≤ (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card) ∧
      (∀ d ∈ Dstar, W₂ ≤ (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  set A := L_a / V₁; set B_y := L_b / V₁
  set D' := (nonAxisPrimDirs A B_y).filter fun d ↦
    0 < (a₁ * d.1 + a₂ * d.2).natAbs ∧ (a₁ * d.1 + a₂ * d.2).natAbs ≤ H
  let g₁ : ℤ × ℤ → ℕ := fun d ↦ (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card
  let g₂ : ℤ × ℤ → ℕ := fun d ↦ (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card
  set Err := (2 + 2 * (L_a / (V₁ * p₁_min)) * (L_b / (V₁ * p₁_min))) * (P₁.card * D₂) +
    (2 + 2 * (L_a / (V₁ * p₂_min)) * (L_b / (V₁ * p₂_min))) * (D₁ * P₂.card) + 2 * (D₁ * D₂)
  have hS1 := sliced_shrunken_quot_bound (by omega) hF hV₁ hp1m hF_le hFL_le hVF_gt hp₁_gt
  have hS2 := sliced_shrunken_quot_bound (by omega) hF hV₁ hp2m hF_le hFL_le hVF_gt hp₂_gt
  have hErr_le : (Err : ℝ) ≤
      (2 + 8 * (n : ℝ) ^ (2 * β + τ - 2 * θ₃ / 3 + 2 * η - 2 * θ₁)) *
        ((n : ℝ) ^ θ₁ * ((2 / θ₂) * (n : ℝ) ^ α)) +
      (2 + 8 * (n : ℝ) ^ (2 * β + τ - 2 * θ₃ / 3 + 2 * η - 2 * θ₂)) *
        (((2 / θ₁) * (n : ℝ) ^ α) * (n : ℝ) ^ θ₂) +
      2 * (((2 / θ₁) * (n : ℝ) ^ α) * ((2 / θ₂) * (n : ℝ) ^ α)) := by
    dsimp only [Err]; push_cast
    have hm1 := mul_le_mul (show (2 : ℝ) + 2 * ((L_a / (V₁ * p₁_min) : ℕ) : ℝ) *
        ((L_b / (V₁ * p₁_min) : ℕ) : ℝ) ≤
        2 + 8 * (n : ℝ) ^ (2 * β + τ - 2 * θ₃ / 3 + 2 * η - 2 * θ₁) by push_cast at hS1; linarith)
      (mul_le_mul hP₁_le hD₂_real (by positivity) (by positivity)) (by positivity) (by positivity)
    have hm2 := mul_le_mul (show (2 : ℝ) + 2 * ((L_a / (V₁ * p₂_min) : ℕ) : ℝ) *
        ((L_b / (V₁ * p₂_min) : ℕ) : ℝ) ≤
        2 + 8 * (n : ℝ) ^ (2 * β + τ - 2 * θ₃ / 3 + 2 * η - 2 * θ₂) by push_cast at hS2; linarith)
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
  have hAB_le : ((A * B_y : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 * β + τ - 2 * θ₃ / 3 + 2 * η) := by
    have hF_pos : (0 : ℝ) < (F_eff : ℝ) := by exact_mod_cast hF
    have hdiv_prod : (((L_a / V₁) * (L_b / V₁) : ℕ) : ℝ) ≤
        ((F_eff * (L_a * L_b) : ℕ) : ℝ) * (F_eff : ℝ) / ((V₁ : ℝ) * (F_eff : ℝ)) ^ 2 := by
      have h1 : ((L_a / V₁ : ℕ) : ℝ) * (V₁ : ℝ) ≤ (L_a : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self L_a V₁
      have h2 : ((L_b / V₁ : ℕ) : ℝ) * (V₁ : ℝ) ≤ (L_b : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self L_b V₁
      have hm := mul_le_mul h1 h2 (by positivity) (by positivity)
      have hm2 := mul_le_mul_of_nonneg_right hm (sq_nonneg (F_eff : ℝ))
      rw [le_div_iff₀ (by positivity)]
      push_cast
      linarith [show ((L_a / V₁ : ℕ) : ℝ) * ((L_b / V₁ : ℕ) : ℝ) * ((V₁ : ℝ) * (F_eff : ℝ)) ^ 2 =
          ((L_a / V₁ : ℕ) : ℝ) * (V₁ : ℝ) * (((L_b / V₁ : ℕ) : ℝ) * (V₁ : ℝ)) * (F_eff : ℝ) ^ 2
            by ring,
        show (L_a : ℝ) * (L_b : ℝ) * (F_eff : ℝ) ^ 2 =
          (F_eff : ℝ) * ((L_a : ℝ) * (L_b : ℝ)) * (F_eff : ℝ) by ring]
    have hnum : ((F_eff * (L_a * L_b) : ℕ) : ℝ) * (F_eff : ℝ) ≤ (n : ℝ) ^ (2 * β + τ) :=
      (mul_le_mul hFL_le hF_le (by positivity) (by positivity)).trans_eq
        (Real.rpow_add hn_pos _ _).symm
    have hVF_sq : (n : ℝ) ^ (2 * θ₃ / 3 - 2 * η) < ((V₁ : ℝ) * (F_eff : ℝ)) ^ 2 := by
      have hsq := pow_lt_pow_left₀ hVF_gt (by positivity) (by decide : 2 ≠ 0)
      rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le] at hsq
      convert hsq using 2; push_cast; ring
    refine hdiv_prod.trans ((div_le_div_of_nonneg_right hnum (by positivity)).trans ?_)
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hVF_sq.le).trans_eq ?_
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

/-- Contradiction from Branch 2 (`M_{1d}`) of `sliced_four_way_pair_classification` via the full
prime band `(n / 2, n]`. -/
theorem sliced_M1d_contradiction
    {n L_a L_b V₁ H : ℕ} {α β τ θ₃ η : ℝ} {Z : Finset ℤ} {a₁ a₂ : ℤ}
    {S T : PaperLib.Nat.GeneralizedAP}
    (hn4 : 4 ≤ n) (hlog_ge1 : 1 ≤ Real.log (n : ℝ))
    (hZ_le_n : (Z.card : ℝ) ≤ (n : ℝ) ^ τ)
    (hFL_le : ((Z.card * (L_a * L_b) : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 * β))
    (hVF_gt : (n : ℝ) ^ (θ₃ / 3 - η) < (V₁ : ℝ) * (Z.card : ℝ))
    (hH_eq : H = ⌊Real.exp ((n : ℝ) ^ α)⌋₊)
    (hfb : (1 / 4 : ℝ) * (n : ℝ) / Real.log (n : ℝ) ≤
      ((scaledPrimeBand (1 / 2) (n : ℝ)).card : ℝ))
    (hfd : ∀ m : ℕ, 0 < m → (m : ℝ) ≤ Real.exp ((n : ℝ) ^ α) →
      ((scaledPrimeBand (1 / 2) ((n : ℝ) ^ (1 : ℝ))).filter fun p ↦ p ∣ m).card ≤
        ⌊2 * (n : ℝ) ^ α / Real.log (n : ℝ)⌋₊)
    (hB_val : ∀ z ∈ Z, ∀ u ∈ Finset.range L_a ×ˢ Finset.range L_b,
      0 < z + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ) ∧ z + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ) ≤ H)
    (hST_rep : ∀ s ∈ S.toFinset, ∀ t ∈ T.toFinset,
      ∃ z ∈ Z, ∃ u ∈ Finset.range L_a ×ˢ Finset.range L_b,
        (s : ℤ) - (t : ℤ) = z + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ))
    (hdiv : ∀ i : ℕ, 1 ≤ i → i ≤ n →
      ∃ s ∈ S.toFinset, ∃ t ∈ T.toFinset, (i : ℤ) ∣ (s : ℤ) - (t : ℤ))
    (hBr2 : ((Z ×ˢ (Finset.range L_a ×ˢ Finset.range L_b)).image
      fun zu ↦ zu.1 + a₁ * (zu.2.1 : ℤ) + a₂ * (zu.2.2 : ℤ)).card * V₁ ≤
        2 * (Z.card * (L_a * L_b)))
    (hkl2 : 4 * (n : ℝ) ^ (2 * β + τ + α) < (1 / 4) * (n : ℝ) ^ (1 + θ₃ / 3 - η)) : False := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  set B₂ := Finset.range L_a ×ˢ Finset.range L_b
  let f : ℤ × (ℕ × ℕ) → ℤ := fun zu ↦ zu.1 + a₁ * (zu.2.1 : ℤ) + a₂ * (zu.2.2 : ℤ)
  set Full := scaledPrimeBand (1 / 2) (n : ℝ)
  set D_full := ⌊2 * (n : ℝ) ^ α / Real.log (n : ℝ)⌋₊
  have hfull_cov : Full.card ≤ ((Z ×ˢ B₂).image f).card * D_full := by
    have hsub : Full ⊆ ((Z ×ˢ B₂).image f).biUnion fun m ↦
        Full.filter fun (p : ℕ) ↦ (p : ℤ) ∣ m := by
      intro p hp
      have hp_le : p ≤ n := by exact_mod_cast mem_scaledPrimeBand_le (by positivity) hp
      obtain ⟨s, hs, t, ht, hdvd⟩ := hdiv p (mem_scaledPrimeBand_prime hp).pos hp_le
      obtain ⟨z, hz, u, hu, heq⟩ := hST_rep s hs t ht
      exact Finset.mem_biUnion.mpr ⟨f (z, u),
        Finset.mem_image_of_mem f (Finset.mem_product.mpr ⟨hz, hu⟩),
        Finset.mem_filter.mpr ⟨hp, (show f (z, u) = (s : ℤ) - (t : ℤ) from heq.symm) ▸ hdvd⟩⟩
    calc Full.card ≤ ∑ m ∈ (Z ×ˢ B₂).image f, (Full.filter fun (p : ℕ) ↦ (p : ℤ) ∣ m).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ _m ∈ (Z ×ˢ B₂).image f, D_full := Finset.sum_le_sum fun m hm ↦ by
          rcases Finset.mem_image.mp hm with ⟨⟨z, u⟩, hzu, rfl⟩
          rcases Finset.mem_product.mp hzu with ⟨hz, hu⟩
          have hv := hB_val z hz u hu
          have heq : (Full.filter fun (p : ℕ) ↦ (p : ℤ) ∣ f (z, u)) =
              (scaledPrimeBand (1 / 2) ((n : ℝ) ^ (1 : ℝ))).filter fun p ↦
                p ∣ (f (z, u)).natAbs := by
            rw [Real.rpow_one]; ext p; simp only [Full, Finset.mem_filter, Int.ofNat_dvd_left]
          rw [heq]
          exact hfd (f (z, u)).natAbs (by dsimp only [f]; omega)
            ((Nat.cast_le.mpr (by dsimp only [f]; omega : (f (z, u)).natAbs ≤ H)).trans
              (hH_eq ▸ Nat.floor_le (Real.exp_nonneg _)))
      _ = ((Z ×ˢ B₂).image f).card * D_full := by rw [Finset.sum_const, smul_eq_mul]
  have hmul_nat : Full.card * (V₁ * Z.card) ≤ 2 * Z.card * (Z.card * (L_a * L_b)) * D_full := by
    calc Full.card * (V₁ * Z.card)
        ≤ (((Z ×ˢ B₂).image f).card * D_full) * (V₁ * Z.card) := Nat.mul_le_mul_right _ hfull_cov
      _ = (((Z ×ˢ B₂).image f).card * V₁) * (Z.card * D_full) := by ring
      _ ≤ (2 * (Z.card * (L_a * L_b))) * (Z.card * D_full) := Nat.mul_le_mul_right _ hBr2
      _ = 2 * Z.card * (Z.card * (L_a * L_b)) * D_full := by ring
  have hmul_real : (Full.card : ℝ) * ((V₁ : ℝ) * (Z.card : ℝ)) ≤
      2 * (Z.card : ℝ) * ((Z.card * (L_a * L_b) : ℕ) : ℝ) * (D_full : ℝ) := by
    exact_mod_cast hmul_nat
  have hLHS : (1 / 4) * (n : ℝ) ^ (1 + θ₃ / 3 - η) / Real.log (n : ℝ) <
      (Full.card : ℝ) * ((V₁ : ℝ) * (Z.card : ℝ)) := by
    have hm : (1 / 4) * (n : ℝ) / Real.log (n : ℝ) * (n : ℝ) ^ (θ₃ / 3 - η) <
        (Full.card : ℝ) * ((V₁ : ℝ) * (Z.card : ℝ)) :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_left hVF_gt (by positivity))
        (mul_le_mul_of_nonneg_right hfb (by positivity))
    rw [show (1 / 4) * (n : ℝ) / Real.log (n : ℝ) * (n : ℝ) ^ (θ₃ / 3 - η) =
      (1 / 4) * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (θ₃ / 3 - η)) / Real.log (n : ℝ) by
        rw [Real.rpow_one]; ring, ← Real.rpow_add hn_pos,
      show (1 : ℝ) + (θ₃ / 3 - η) = 1 + θ₃ / 3 - η by ring] at hm
    exact hm
  have hRHS : 2 * (Z.card : ℝ) * ((Z.card * (L_a * L_b) : ℕ) : ℝ) * (D_full : ℝ) ≤
      4 * (n : ℝ) ^ (2 * β + τ + α) / Real.log (n : ℝ) := by
    have hDf : (D_full : ℝ) ≤ 2 * (n : ℝ) ^ α / Real.log (n : ℝ) := Nat.floor_le (by positivity)
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hZ_le_n (by norm_num : (0 : ℝ) ≤ 2)) hFL_le
      (by positivity) (by positivity)
    have h2 := mul_le_mul h1 hDf (by positivity) (by positivity)
    rw [show 2 * (n : ℝ) ^ τ * (n : ℝ) ^ (2 * β) * (2 * (n : ℝ) ^ α / Real.log (n : ℝ)) =
      4 * ((n : ℝ) ^ (2 * β) * (n : ℝ) ^ τ * (n : ℝ) ^ α) / Real.log (n : ℝ) by ring,
      ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos] at h2
    exact h2
  have hlt_nodiv := (div_lt_div_iff_of_pos_right hlog_pos).mp
    (hLHS.trans_le (hmul_real.trans hRHS))
  linarith

/-- Eliminates Branches 1 to 3 of `sliced_four_way_pair_classification` and extracts the dyadically
uniform shrunken-box witness from Branch 4. -/
theorem sliced_classify_heavy_pairs_to_shrunken_box
    {n L_a L_b H D₁ D₂ D₃ p₁_min p₂_min T_max : ℕ}
    {α β τ θ₁ θ₂ θ₃ η δ C_log : ℝ}
    {S T : PaperLib.Nat.GeneralizedAP} {Z : Finset ℤ} {a₁ a₂ : ℤ} {P₁ P₂ : Finset ℕ}
    {M : Finset (ℕ × ℕ)}
    (hn4 : 4 ≤ n) (hlog_ge1 : 1 ≤ Real.log (n : ℝ))
    (hLa_pos : 1 ≤ L_a) (hLb_pos : 1 ≤ L_b) (hZ_pos : 1 ≤ Z.card)
    (hp₁_pos : 1 ≤ p₁_min) (hp₂_pos : 1 ≤ p₂_min)
    (ha₁_pos : 0 < a₁) (ha₂_neg : a₂ < 0)
    (hθ₁_pos : 0 < θ₁) (hθ₂_pos : 0 < θ₂) (hClog_pos : 0 < C_log)
    (hsum : θ₁ + θ₂ + θ₃ = 1) (hH_eq : H = ⌊Real.exp ((n : ℝ) ^ α)⌋₊)
    (hdj12 : Disjoint P₁ P₂)
    (hP₁_sub : P₁ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₁))
    (hP₂_sub : P₂ ⊆ scaledPrimeBand (1 / 2) ((n : ℝ) ^ θ₂))
    (hP₁_nd : ∀ p ∈ P₁, ¬ (p : ℤ) ∣ a₁) (hP₂_nd : ∀ p ∈ P₂, ¬ (p : ℤ) ∣ a₁)
    (hP₁_min : ∀ p ∈ P₁, p₁_min ≤ p) (hP₂_min : ∀ p ∈ P₂, p₂_min ≤ p)
    (hZ_le_n : (Z.card : ℝ) ≤ (n : ℝ) ^ τ)
    (hFL_le : ((Z.card * (L_a * L_b) : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 * β))
    (hmaxL_le : ((max L_a L_b : ℕ) : ℝ) ≤ (n : ℝ) ^ β)
    (hp₁_min_gt : (1 / 2 : ℝ) * (n : ℝ) ^ θ₁ < (p₁_min : ℝ))
    (hp₂_min_gt : (1 / 2 : ℝ) * (n : ℝ) ^ θ₂ < (p₂_min : ℝ))
    (hP₁_ge : (1 / 8 : ℝ) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ) ≤ (P₁.card : ℝ))
    (hP₁_le : (P₁.card : ℝ) ≤ (n : ℝ) ^ θ₁)
    (hP₂_ge : (1 / 8 : ℝ) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ) ≤ (P₂.card : ℝ))
    (hP₂_le : (P₂.card : ℝ) ≤ (n : ℝ) ^ θ₂)
    (hD₁_real : (D₁ : ℝ) ≤ (2 / θ₁) * (n : ℝ) ^ α)
    (hD₂_real : (D₂ : ℝ) ≤ (2 / θ₂) * (n : ℝ) ^ α)
    (hl1 : ((Nat.log 2 D₁ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ))
    (hl2 : ((Nat.log 2 D₂ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ))
    (hl3 : ((Nat.log 2 D₃ + 1 : ℕ) : ℝ) ≤ C_log * Real.log (n : ℝ))
    (hfb : (1 / 4 : ℝ) * (n : ℝ) / Real.log (n : ℝ) ≤
      ((scaledPrimeBand (1 / 2) (n : ℝ)).card : ℝ))
    (hfd : ∀ m : ℕ, 0 < m → (m : ℝ) ≤ Real.exp ((n : ℝ) ^ α) →
      ((scaledPrimeBand (1 / 2) ((n : ℝ) ^ (1 : ℝ))).filter fun p ↦ p ∣ m).card ≤
        ⌊2 * (n : ℝ) ^ α / Real.log (n : ℝ)⌋₊)
    (hB_val : ∀ z ∈ Z, ∀ u ∈ Finset.range L_a ×ˢ Finset.range L_b,
      0 < z + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ) ∧ z + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ) ≤ (H : ℤ))
    (hST_rep : ∀ s ∈ S.toFinset, ∀ w ∈ T.toFinset,
      ∃ z ∈ Z, ∃ u ∈ Finset.range L_a ×ˢ Finset.range L_b,
        (s : ℤ) - (w : ℤ) = z + a₁ * (u.1 : ℤ) + a₂ * (u.2 : ℤ))
    (hdiv_n : ∀ i : ℕ, 1 ≤ i → i ≤ n →
      ∃ s ∈ S.toFinset, ∃ w ∈ T.toFinset, (i : ℤ) ∣ ((s : ℤ) - (w : ℤ)))
    (hcap₁ : ∀ m : ℕ, 0 < m → m ≤ H → (P₁.filter fun p ↦ p ∣ m).card ≤ D₁)
    (hcap₂ : ∀ m : ℕ, 0 < m → m ≤ H → (P₂.filter fun p ↦ p ∣ m).card ≤ D₂)
    (hM_sub : M ⊆ P₁ ×ˢ P₂)
    (hM_ge : P₁.card * P₂.card ≤ 4 * (Nat.log 2 D₃ + 1) ^ (T_max + 1) * M.card)
    (hM_sol : ∀ pq ∈ M, ⌊(n : ℝ) ^ (θ₃ / 3 - η)⌋₊ + 2 * Z.card ≤
      ((Z ×ˢ (Finset.range L_a ×ˢ Finset.range L_b)).filter fun zu ↦
        (pq.1 : ℤ) ∣ zu.1 + a₁ * (zu.2.1 : ℤ) + a₂ * (zu.2.2 : ℤ) ∧
        (pq.2 : ℤ) ∣ zu.1 + a₁ * (zu.2.1 : ℤ) + a₂ * (zu.2.2 : ℤ)).card)
    (hkl1 : 25 * (n : ℝ) ^ (2 * β) < (1 / 4) * (n : ℝ) ^ (1 - 2 * θ₃ / 3 - η))
    (hkl2 : 4 * (n : ℝ) ^ (2 * β + τ + α) < (1 / 4) * (n : ℝ) ^ (1 + θ₃ / 3 - η))
    (hkl3 : (n : ℝ) ^ (β + τ) < (1 / 4) * (n : ℝ) ^ (1 - 2 * θ₃ / 3 - η))
    (hkl4 : ((2 + 8 * (n : ℝ) ^ (2 * β + τ - 2 * θ₃ / 3 + 2 * η - 2 * θ₁)) *
          ((n : ℝ) ^ θ₁ * ((2 / θ₂) * (n : ℝ) ^ α)) +
        (2 + 8 * (n : ℝ) ^ (2 * β + τ - 2 * θ₃ / 3 + 2 * η - 2 * θ₂)) *
          (((2 / θ₁) * (n : ℝ) ^ α) * (n : ℝ) ^ θ₂) +
        2 * (((2 / θ₁) * (n : ℝ) ^ α) * ((2 / θ₂) * (n : ℝ) ^ α))) *
        (8 * (C_log * Real.log (n : ℝ)) ^ (T_max + 1)) <
      ((1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ)) * ((1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ)))
    (hkl5 : (n : ℝ) ^ (θ₁ + θ₂ - δ) * (32 * (C_log * Real.log (n : ℝ)) ^ (T_max + 3)) <
      ((1 / 8) * (n : ℝ) ^ θ₁ / Real.log (n : ℝ)) * ((1 / 8) * (n : ℝ) ^ θ₂ / Real.log (n : ℝ))) :
    ∃ (Dstar : Finset (ℤ × ℤ)) (A B_y W₁ W₂ : ℕ),
      1 ≤ A ∧ 1 ≤ B_y ∧ ((A * B_y : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 * β + τ - 2 * θ₃ / 3 + 2 * η) ∧
      1 ≤ Dstar.card ∧ 1 ≤ W₁ ∧ W₁ ≤ D₁ ∧ 1 ≤ W₂ ∧ W₂ ≤ D₂ ∧
      (n : ℝ) ^ (θ₁ + θ₂ - δ) ≤ ((Dstar.card * W₁ * W₂ : ℕ) : ℝ) ∧
      (∀ d ∈ Dstar, IsPrimDir d ∧ 1 ≤ d.1 ∧ d.1 ≤ (A : ℤ) ∧
        1 ≤ d.2.natAbs ∧ d.2.natAbs ≤ B_y) ∧
      (∀ d ∈ Dstar, W₁ ≤ (P₁.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card) ∧
      (∀ d ∈ Dstar, W₂ ≤ (P₂.filter fun (p : ℕ) ↦ (p : ℤ) ∣ a₁ * d.1 + a₂ * d.2).card) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set V : ℕ := ⌊(n : ℝ) ^ (θ₃ / 3 - η)⌋₊ + 2 * Z.card
  set V_slice : ℕ := (V + Z.card - 1) / Z.card
  set V₁ : ℕ := V_slice - 1
  have hV_ge_2Z : 2 * Z.card ≤ V := Nat.le_add_left _ _
  have hV_le_mul : V ≤ V_slice * Z.card := by
    have hdm := Nat.div_add_mod (V + Z.card - 1) Z.card
    change Z.card * V_slice + (V + Z.card - 1) % Z.card = V + Z.card - 1 at hdm
    have hml := Nat.mod_lt (V + Z.card - 1) (by omega : 0 < Z.card)
    rw [mul_comm] at hdm; omega
  have hV_slice_ge2 : 2 ≤ V_slice := by
    by_contra hlt; have : V_slice ≤ 1 := by omega
    have := Nat.mul_le_mul_right Z.card this; omega
  have hV₁_ge1 : 1 ≤ V₁ := by omega
  have hVF_gt : (n : ℝ) ^ (θ₃ / 3 - η) < (V₁ : ℝ) * (Z.card : ℝ) := by
    have hnat : ⌊(n : ℝ) ^ (θ₃ / 3 - η)⌋₊ + 1 ≤ V₁ * Z.card := by
      have h1 : V₁ * Z.card + Z.card = V_slice * Z.card := by
        rw [show V_slice = V₁ + 1 by omega, add_mul, one_mul]
      omega
    exact (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hnat)
  have hV_gt : (n : ℝ) ^ (θ₃ / 3 - η) < (V : ℝ) := by
    have hnat : ⌊(n : ℝ) ^ (θ₃ / 3 - η)⌋₊ + 1 ≤ V := by omega
    exact (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hnat)
  have hp12_prod : (1 / 4 : ℝ) * (n : ℝ) ^ (1 - 2 * θ₃ / 3 - η) <
      (V₁ : ℝ) * (Z.card : ℝ) * ((p₁_min : ℝ) * (p₂_min : ℝ)) := by
    have h1 := mul_lt_mul'' hp₁_min_gt hp₂_min_gt (by positivity) (by positivity)
    have h2 := mul_lt_mul'' hVF_gt h1 (by positivity) (by positivity)
    rw [show (n : ℝ) ^ (θ₃ / 3 - η) * ((1 / 2) * (n : ℝ) ^ θ₁ * ((1 / 2) * (n : ℝ) ^ θ₂)) =
      (1 / 4) * ((n : ℝ) ^ (θ₃ / 3 - η) * (n : ℝ) ^ θ₁ * (n : ℝ) ^ θ₂) by ring,
      ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos] at h2
    convert h2 using 3; linarith
  have h4way := sliced_four_way_pair_classification (L_a := L_a) (L_b := L_b) (H := H)
    (D₁ := D₁) (D₂ := D₂) (p₁_min := p₁_min) (p₂_min := p₂_min) (V := V)
    (Z := Z) (a₁ := a₁) (a₂ := a₂) (P₁ := P₁) (P₂ := P₂) (M := M)
    hLa_pos hLb_pos hZ_pos hV_ge_2Z hp₁_pos hp₂_pos ha₁_pos ha₂_neg hdj12
    (fun p hp ↦ mem_scaledPrimeBand_prime (hP₁_sub hp))
    (fun p hp ↦ mem_scaledPrimeBand_prime (hP₂_sub hp))
    hP₁_min hP₂_min hP₁_nd hP₂_nd hB_val hcap₁ hcap₂ hM_sub hM_sol
  dsimp only at h4way
  rcases h4way with hBr1 | hBr2 | hBr3 | hBr4
  · exfalso
    have h1 : (V : ℝ) * ((p₁_min : ℝ) * (p₂_min : ℝ)) ≤
        25 * ((Z.card * (L_a * L_b) : ℕ) : ℝ) := by exact_mod_cast hBr1
    have h1' : (1 / 4 : ℝ) * (n : ℝ) ^ (1 - 2 * θ₃ / 3 - η) <
        (V : ℝ) * ((p₁_min : ℝ) * (p₂_min : ℝ)) := by
      have ha := mul_lt_mul'' hp₁_min_gt hp₂_min_gt (by positivity) (by positivity)
      have hb := mul_lt_mul'' hV_gt ha (by positivity) (by positivity)
      rw [show (n : ℝ) ^ (θ₃ / 3 - η) * ((1 / 2) * (n : ℝ) ^ θ₁ * ((1 / 2) * (n : ℝ) ^ θ₂)) =
        (1 / 4) * ((n : ℝ) ^ (θ₃ / 3 - η) * (n : ℝ) ^ θ₁ * (n : ℝ) ^ θ₂) by ring,
        ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos] at hb
      convert hb using 3; linarith
    exact not_lt.mpr (h1.trans (mul_le_mul_of_nonneg_left hFL_le (by norm_num))) (hkl1.trans h1')
  · exact (sliced_M1d_contradiction hn4 hlog_ge1 hZ_le_n hFL_le hVF_gt hH_eq hfb hfd hB_val hST_rep
      hdiv_n hBr2 hkl2).elim
  · exfalso
    have h1 : (V₁ : ℝ) * (Z.card : ℝ) * ((p₁_min : ℝ) * (p₂_min : ℝ)) <
        (Z.card : ℝ) * ((max L_a L_b : ℕ) : ℝ) := by
      have hnat : V₁ * (p₁_min * p₂_min) * Z.card < max L_a L_b * Z.card :=
        Nat.mul_lt_mul_of_pos_right hBr3 hZ_pos
      have hcast : ((V₁ * (p₁_min * p₂_min) * Z.card : ℕ) : ℝ) <
          ((max L_a L_b * Z.card : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul] at hcast
      linarith only [hcast,
        show (V₁ : ℝ) * (Z.card : ℝ) * ((p₁_min : ℝ) * (p₂_min : ℝ)) =
          (V₁ : ℝ) * ((p₁_min : ℝ) * (p₂_min : ℝ)) * (Z.card : ℝ) by ring,
        show (Z.card : ℝ) * ((max L_a L_b : ℕ) : ℝ) =
          ((max L_a L_b : ℕ) : ℝ) * (Z.card : ℝ) by ring]
    have h2 : (Z.card : ℝ) * ((max L_a L_b : ℕ) : ℝ) ≤ (n : ℝ) ^ (β + τ) :=
      (mul_le_mul hZ_le_n hmaxL_le (Nat.cast_nonneg _)
        (Real.rpow_nonneg hn_pos.le τ)).trans_eq (by rw [← Real.rpow_add hn_pos, add_comm])
    exact not_lt.mpr (h2.trans_lt hkl3).le (hp12_prod.trans h1)
  · obtain ⟨Dstar, W₁, W₂, hA1, hB1, hAB_le, hDstar_pos, hW₁_pos, hW₁_le, hW₂_pos, hW₂_le,
        hDWW_ge, hDstar_spec, hdeg₁, hdeg₂⟩ := extract_sliced_shrunken_box_from_M1a
      (L_a := L_a) (L_b := L_b) (F_eff := Z.card) (H := H) (V₁ := V₁)
      (D₁ := D₁) (D₂ := D₂) (D₃ := D₃) (p₁_min := p₁_min) (p₂_min := p₂_min)
      (T_max := T_max) (a₁ := a₁) (a₂ := a₂)
      hn4 hZ_pos hV₁_ge1 hp₁_pos hp₂_pos hθ₁_pos hθ₂_pos hClog_pos
      hZ_le_n hFL_le hVF_gt hp₁_min_gt hp₂_min_gt hP₁_ge hP₁_le hP₂_ge hP₂_le hD₁_real hD₂_real
      hl1 hl2 hl3 hM_ge hcap₁ hcap₂ hBr4 hkl4 hkl5
    exact ⟨Dstar, L_a / V₁, L_b / V₁, W₁, W₂, hA1, hB1, hAB_le, hDstar_pos, hW₁_pos, hW₁_le,
      hW₂_pos, hW₂_le, hDWW_ge, hDstar_spec, hdeg₁, hdeg₂⟩

end Papers.rank2_umans_wang_refutation

end
