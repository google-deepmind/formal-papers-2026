module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.RepairForcingMoment
public import Papers.arxiv_2611_05981.ConnectivityReduction
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted link counts in Lemma 7.11(iii)

An exponential moment estimate for one fixed set suffices for the simultaneous
bound. The threshold, the exponential tilt and the entropy cost all depend on
the cardinality. We therefore group the union by cardinality before summing.
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Finset Filter Augmentation Connectivity

variable {C : Type*} {n u k : ℕ}

private theorem choose_upper (hu : 0 < u) (hun : u ≤ n) :
    (n.choose u : ℝ) ≤ Real.exp ((1 + Real.log (n / (u : ℝ))) * u) := by
  have hn := hu.trans_le hun
  let x : ℝ := n / (u : ℝ)
  have hx : 0 < x := by unfold x; positivity
  have h : (1 + Real.log x) * u = n / x + u * Real.log x := by
    unfold x
    field_simp
  rw [h, Real.exp_add, Real.exp_nat_mul, Real.exp_log hx, ← div_le_iff₀ (pow_pos hx _)]
  calc
    _ = x⁻¹ ^ u * 1 ^ (n - u) * (n.choose u : ℝ) := by
      rw [one_pow, mul_one, inv_pow, div_eq_mul_inv, mul_comm]
    _ ≤ (x⁻¹ + 1) ^ n := by
      rw [add_pow]
      exact single_le_sum (f := fun i ↦ x⁻¹ ^ i * 1 ^ (n - i) * (n.choose i : ℝ))
        (fun i _ ↦ by positivity) (mem_range.mpr (Nat.lt_succ_of_le hun))
    _ ≤ Real.exp x⁻¹ ^ n := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
    _ = _ := by rw [← Real.exp_nat_mul, div_eq_mul_inv]

private theorem exists_draw (S : Multiset C) : ∃ j : ℕ, ∃ d : Fin j → C, bag d = S := by
  induction S using Multiset.induction_on with
  | empty => exact ⟨0, Fin.elim0, by simp [bag]⟩
  | cons a S ih =>
    obtain ⟨j, d, rfl⟩ := ih
    refine ⟨j + 1, Fin.cons a d, ?_⟩
    simp [bag, Fin.sum_univ_succ]

private theorem score_sum (g : C → ℝ) {j : ℕ} (d : Fin j → C) :
    ((bag d).map g).sum = ∑ i, g (d i) := by
  let f : Multiset C →+ ℝ :=
    ⟨⟨fun S ↦ (S.map g).sum, by simp⟩, fun S T ↦ by simp⟩
  change f (∑ i, {d i}) = _
  rw [map_sum]
  exact sum_congr rfl fun i _ ↦ by change (({d i} : Multiset C).map g).sum = _; simp

variable [Fintype C] {w : C → ℝ}

private theorem poisson_by_size (hw : ∀ c, 0 ≤ w c) (hw' : ∑ c, w c = 1) (m n : ℕ)
    (P : ℕ → Prop) (f : Finset (Fin n) → C → ℝ) (b : ℕ → ℝ) (q : ℝ)
    (hest : ∀ U : Finset (Fin n), P U.card →
      (n.choose U.card : ℝ) * Real.exp (m * (∑ c, w c * (Real.exp (f U c) - 1)) - b U.card) ≤ q)
    (hq : 0 ≤ q) (H : Multiset C → Prop) [DecidablePred H]
    (hh : ∀ j (d : Fin j → C), H (bag d) →
      ∃ U : Finset (Fin n), P U.card ∧ b U.card ≤ ∑ i, f U (d i)) :
    poissonMass w (fun S ↦ if H S then 1 else 0) m ≤ ((n : ℝ) + 1) * q := by
  classical
  let E (U : Finset (Fin n)) (S : Multiset C) := b U.card ≤ (S.map (f U)).sum
  let G (a : ℕ) (S : Multiset C) := ∃ U ∈ powersetCard a univ, E U S
  let A := (range (n + 1)).filter P
  have hg (S : Multiset C) (hs : H S) : ∃ a ∈ A, G a S := by
    obtain ⟨j, d, rfl⟩ := exists_draw S
    obtain ⟨U, hp, ht⟩ := hh j d hs
    have hu : U.card ≤ n := by simpa using card_le_univ U
    exact ⟨U.card, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hu), hp⟩,
      U, mem_powersetCard.mpr ⟨subset_univ _, rfl⟩, by simpa only [E, score_sum] using ht⟩
  refine (poisson_union hw hw' m A G H hg).trans ?_
  have hcard : A.card ≤ n + 1 := by simpa using card_filter_le (range (n + 1)) P
  refine le_trans (sum_le_card_nsmul _ _ q ?_) ?_
  swap
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hq
  intro a ha
  obtain ⟨ha, hp⟩ := mem_filter.mp ha
  have hpos : 0 < (n.choose a : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp ha)))
  refine (poisson_union hw hw' m (powersetCard a univ) E (G a) fun _ h ↦ h).trans ?_
  refine le_trans (sum_le_card_nsmul _ _ (q / (n.choose a : ℝ)) ?_) ?_
  swap
  · rw [nsmul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin, mul_div_cancel₀ _ hpos.ne']
  intro U hU
  have hu := (mem_powersetCard.mp hU).2
  refine (poisson_exponential hw hw' m (f U) (b U.card) (E U)
    (fun j d he ↦ by simpa only [E, score_sum] using he)).trans ?_
  rw [le_div_iff₀' hpos, ← hu]
  exact hest U (hu.symm ▸ hp)

/-- The exponential tilt separates the binomial entropy cost from the
extra penalty for the weighted internal links. -/
private theorem link_tilt_parts (hk : 2 ≤ k) (hl : 1 ≤ Real.log k) (hp : 0 < u)
    (hu : (u : ℝ) ≤ repairScale k * n) :
    Real.log (n / ((k : ℝ) ^ 4 * u)) = Real.log (n / (u : ℝ)) - 4 * Real.log k ∧
    96 * Real.log k ^ 7 ≤ Real.log (n / ((k : ℝ) ^ 4 * u)) := by
  have hρ := (repairScale_bounds hk).1
  have hp' : 0 < (u : ℝ) := by positivity
  have hn : 0 < (n : ℝ) := pos_of_mul_pos_right (hp'.trans_le hu) hρ.le
  have hk' : 0 < (k : ℝ) := by positivity
  have he : Real.log (n / ((k : ℝ) ^ 4 * u)) = Real.log (n / (u : ℝ)) - 4 * Real.log k := by
    rw [show (n : ℝ) / ((k : ℝ) ^ 4 * u) = (n / (u : ℝ)) / (k : ℝ) ^ 4 by field_simp,
      Real.log_div (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat]
  have hle : 1 / repairScale k ≤ n / (u : ℝ) := by
    rw [div_le_div_iff₀ hρ hp', one_mul, mul_comm]
    exact hu
  have ht := Real.log_le_log (by positivity) hle
  rw [repairScale, ite_eq_left hk, one_div, inv_inv, Real.log_pow, Nat.cast_mul,
    Nat.cast_ofNat] at ht
  refine ⟨he, ?_⟩
  have hceil := mul_le_mul_of_nonneg_right (Nat.le_ceil (Real.log k ^ 6)) (zero_le_one.trans hl)
  linarith only [ht, he, hceil, le_self_pow₀ hl (by decide : 7 ≠ 0)]

/-- Positivity of the exponential tilt in the small-set range. -/
theorem link_tilt_pos (hk : 2 ≤ k) (hl : 1 ≤ Real.log k) (hp : 0 < u)
    (hu : (u : ℝ) ≤ repairScale k * n) :
    0 < Real.log (n / ((k : ℝ) ^ 4 * u)) := by
  have hp' := zero_lt_one.trans_le hl
  exact lt_of_lt_of_le (by positivity) (link_tilt_parts hk hl hp hu).2

private theorem link_class_bound (hk : 2 ≤ k) (hl : 1 ≤ Real.log k) (hp : 0 < u)
    (hun : u ≤ n) (hmin : repairScale k ^ 4 * n ≤ u) (hu : (u : ℝ) ≤ repairScale k * n)
    {v : ℝ} (hv : v ≤ u) :
    (n.choose u : ℝ) * Real.exp (v -
      Real.log (n / ((k : ℝ) ^ 4 * u)) * (1 + 1 / (4 * Real.log k ^ 6)) * u) ≤
        Real.exp (-18 * repairScale k ^ 8 * n) := by
  have hρ := repairScale_bounds hk
  let t := Real.log (n / ((k : ℝ) ^ 4 * u))
  have hlog := zero_lt_one.trans_le hl
  obtain ⟨he, ht⟩ := link_tilt_parts hk hl hp hu
  have hpen : 24 * Real.log k ≤ t / (4 * Real.log k ^ 6) := by
    apply (le_div_iff₀ (by positivity)).mpr
    unfold t
    linarith only [ht]
  have htotal : 1 + Real.log (n / (u : ℝ)) + 1 -
      t * (1 + 1 / (4 * Real.log k ^ 6)) ≤ -18 := by
    rw [mul_add, mul_one, mul_one_div]
    unfold t at hpen ⊢
    linarith only [he, hpen, hl]
  have hu' := (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hρ.1.le hρ.2.2.le (by decide : 4 ≤ 8))
    (Nat.cast_nonneg _)).trans hmin
  refine (mul_le_mul_of_nonneg_right (choose_upper hp hun) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  unfold t at htotal
  linarith only [mul_le_mul_of_nonneg_right htotal (Nat.cast_nonneg u), hv, hu']

open scoped Topology in
private theorem link_prefactor {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ n : ℕ in atTop,
      ((n : ℝ) + 1) * Real.exp (-18 * ρ ^ 8 * n) ≤ Real.exp (-10 * ρ ^ 8 * n) := by
  have ht : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) * Real.exp (-(8 * ρ ^ 8) * n)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_one, mul_zero] using
      (((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (8 * ρ ^ 8) (by positivity)).comp
        tendsto_natCast_atTop_atTop).const_mul 2)
  filter_upwards [ht.eventually_le_const zero_lt_one, eventually_ge_atTop 1] with n h hn
  have hb : ((n : ℝ) + 1) * Real.exp (-(8 * ρ ^ 8) * n) ≤ 1 := by
    refine le_trans ?_ h
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn])
      (Real.exp_pos _).le
  refine le_trans ?_ (mul_le_of_le_one_left (Real.exp_pos _).le hb)
  rw [mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add,
    show -(8 * ρ ^ 8) * n + -10 * ρ ^ 8 * n = -18 * ρ ^ 8 * n by ring]

/-- Lemma 7.11(iii) given the one-clause exponential moment. The dimension
threshold depends on the width alone. The implication on indexed draws
lets the failure event retain the original occurrence labels. -/
theorem eventual_link_union :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ {C : Type*} [Fintype C] (w : C → ℝ),
      (∀ c, 0 ≤ w c) → (∑ c, w c = 1) → ∀ (m : ℕ) (score : Finset (Fin n) → C → ℝ),
      (∀ U : Finset (Fin n), repairScale k ^ 4 * n ≤ U.card →
        (U.card : ℝ) ≤ repairScale k * n →
          m * ((∑ c, w c * Real.exp (Real.log (n / ((k : ℝ) ^ 4 * U.card)) * score U c)) - 1)
            ≤ (U.card : ℝ)) →
      ∀ (H : Multiset C → Prop) [DecidablePred H],
        (∀ j (d : Fin j → C), H (bag d) → ∃ U : Finset (Fin n),
          repairScale k ^ 4 * n ≤ U.card ∧ (U.card : ℝ) ≤ repairScale k * n ∧
          (1 + 1 / (4 * Real.log k ^ 6)) * U.card ≤ ∑ i, score U (d i)) →
        poissonMass w (fun S ↦ if H S then 1 else 0) m ≤
          Real.exp (-10 * repairScale k ^ 8 * n) := by
  filter_upwards [eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
    with k hk hl
  change 1 ≤ Real.log k at hl
  have hρ := (repairScale_bounds hk).1
  filter_upwards [link_prefactor hρ, eventually_ge_atTop 1] with n hb hn
  intro C _ w hw hw' m score hest H _ hh
  let P (a : ℕ) := repairScale k ^ 4 * n ≤ a ∧ (a : ℝ) ≤ repairScale k * n
  let t (a : ℕ) := Real.log (n / ((k : ℝ) ^ 4 * a))
  have hpos {a : ℕ} (ha : P a) : 0 < a :=
    Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) ha.1)
  refine le_trans (poisson_by_size hw hw' m n P (fun U c ↦ t U.card * score U c)
    (fun a ↦ t a * (1 + 1 / (4 * Real.log k ^ 6)) * a) _ ?_ (Real.exp_pos _).le H ?_) hb
  · intro U hu
    have hun : U.card ≤ n := by simpa using card_le_univ U
    apply link_class_bound hk hl (hpos hu) hun hu.1 hu.2
    simp only [mul_sub, mul_one, sum_sub_distrib, hw']
    simpa only [mul_sub, mul_one] using hest U hu.1 hu.2
  · intro j d he
    obtain ⟨U, hmin, hmax, hscore⟩ := hh j d he
    have ht : 0 < t U.card := link_tilt_pos hk hl (hpos ⟨hmin, hmax⟩) hmax
    refine ⟨U, ⟨hmin, hmax⟩, ?_⟩
    rw [← mul_sum, mul_assoc]
    exact mul_le_mul_of_nonneg_left hscore ht.le

end

end Papers.arxiv_2611_05981.LocalRepair
