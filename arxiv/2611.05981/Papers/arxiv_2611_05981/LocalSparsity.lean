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


public import Papers.arxiv_2611_05981.HallRepair
public import Papers.arxiv_2611_05981.RandomFormula
import Papers.arxiv_2611_05981.LocalSparsityEstimate
import Papers.arxiv_2611_05981.Sampling
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Local sparsity in Lemma 7.6

Only scopes enter the generating function. The estimate therefore allows arbitrary
signs, even if they depend on the entire sequence of scopes. Occurrences are indexed,
including repetitions. We also specialize the bound to the paper's formula draw.
-/

namespace Papers.arxiv_2611_05981

public section

open Finset

variable {n k m : ℕ} {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} {F : Ω → Formula n m}

/-- Independent uniform scopes specified by their product expectations on a finite
sample space. The constant test gives normalization when `k ≤ n`. -/
structure IndependentUniformScopes (μ : Ω → ℝ) (F : Ω → Formula n m) (k : ℕ) : Prop where
  nonneg : ∀ ω, 0 ≤ μ ω
  width : ∀ ω j, (F ω j).vars.card = k
  independent : ∀ f : Fin m → Finset (Fin n) → ℝ,
    ∑ ω, μ ω * ∏ j, f j (F ω j).vars =
      ∏ j, (∑ s ∈ powersetCard k (univ : Finset (Fin n)), f j s) / (n.choose k : ℝ)

private theorem clause_average (f : Finset (Fin n) → ℝ) :
    (∑ c : RandomClause n k, f (drawClause c).vars) / Fintype.card (RandomClause n k) =
      (∑ s ∈ powersetCard k (univ : Finset (Fin n)), f s) / (n.choose k : ℝ) := by
  rw [Fintype.sum_sigma]
  simp only [drawClause, sum_const, card_univ, card_signs, nsmul_eq_mul,
    card_randomClause, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_sum]
  rw [sum_coe_sort _ f, mul_comm, mul_div_mul_right _ _ (by positivity)]

/-- Uniform independent signed draws satisfy the scope law. -/
theorem drawMass_independentUniformScopes (hkn : k ≤ n) :
    IndependentUniformScopes (drawMass (m := m) hkn) drawFormula k := by
  refine ⟨fun d => (drawMass_pos hkn d).le,
    fun d j => (mem_powersetCard.mp (d j).1.property).2, ?_⟩
  intro f
  let g (j : Fin m) (c : RandomClause n k) := f j (drawClause c).vars
  change ∑ d : FormulaDraw n k m, drawMass hkn d * ∏ j, g j (d j) = _
  simp only [drawMass, ← mul_sum]
  rw [← Fintype.prod_sum g, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    mul_comm, ← div_eq_mul_inv]
  simp_rw [← clause_average (k := k)]
  rw [prod_div_distrib, prod_const, card_fin]

namespace IndependentUniformScopes

private theorem scope_average (hkn : k ≤ n) (A : Finset (Fin n)) (t : ℝ) :
    (∑ s ∈ powersetCard k (univ : Finset (Fin n)), if s ⊆ A then t else 1) /
      (n.choose k : ℝ) = 1 + (t - 1) * ((A.card.choose k : ℝ) / n.choose k) := by
  have hfilter : (powersetCard k (univ : Finset (Fin n))).filter (· ⊆ A) =
      powersetCard k A := by
    ext I
    simp [and_comm]
  have hite (s : Finset (Fin n)) :
      (if s ⊆ A then t else 1) = 1 + (t - 1) * (if s ⊆ A then 1 else 0) := by
    split <;> simp
  simp only [hite, sum_add_distrib, ← mul_sum, sum_boole, sum_const, nsmul_eq_mul,
    mul_one, hfilter, card_powersetCard, card_fin]
  have hpos : (n.choose k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hkn)).ne'
  field_simp

/-- Generating function for the number of clauses with scope contained in `A`. -/
theorem retained_pgf (h : IndependentUniformScopes μ F k) (hkn : k ≤ n)
    (A : Finset (Fin n)) (t : ℝ) :
    ∑ ω, μ ω * t ^ (retained (F ω) A).card =
      (1 + (t - 1) * ((A.card.choose k : ℝ) / n.choose k)) ^ m := by
  let f (_ : Fin m) (s : Finset (Fin n)) := if s ⊆ A then t else 1
  have hprod (ω : Ω) : t ^ (retained (F ω) A).card = ∏ j, f j (F ω j).vars := by
    have he : retained (F ω) A = univ.filter (fun j => (F ω j).vars ⊆ A) := by
      ext j
      simp
    rw [← prod_const, he, prod_filter]
  simp only [hprod, h.independent f, f, scope_average hkn, prod_const, card_fin]

/-- Exponential Markov bound for one set, with a real-valued threshold. -/
theorem retained_tail_at {l : ℕ} (hl : 0 < l) (h : IndependentUniformScopes μ F k)
    (hk : 0 < k) (hkn : k ≤ n)
    (A : Finset (Fin n)) {t : ℝ} (ht : 1 ≤ t) :
    (∑ ω with 2 * A.card ≤ l * (retained (F ω) A).card, μ ω) ≤
      (1 + (t - 1) * ((A.card : ℝ) / n) ^ k) ^ m /
      Real.exp (Real.log t * (2 * A.card / l)) := by
  have ht' := zero_lt_one.trans_le ht
  rw [le_div_iff₀ (Real.exp_pos _), sum_mul, sum_filter]
  refine le_trans (b := ∑ ω, μ ω * t ^ (retained (F ω) A).card) ?_ ?_
  · refine sum_le_sum fun ω _ => ?_
    split
    · next hbad =>
      have hle : 2 * (A.card : ℝ) / l ≤ (retained (F ω) A).card := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr hl), mul_comm _ (l : ℝ)]
        exact_mod_cast hbad
      apply mul_le_mul_of_nonneg_left _ (h.nonneg ω)
      refine (Real.exp_monotone (mul_le_mul_of_nonneg_left hle (Real.log_nonneg ht))).trans ?_
      rw [mul_comm, Real.exp_nat_mul, Real.exp_log ht']
    · exact mul_nonneg (h.nonneg ω) (pow_nonneg ht'.le _)
  rw [h.retained_pgf hkn]
  have hd := sub_nonneg.mpr ht
  apply pow_le_pow_left₀ (by positivity)
  exact add_le_add_right
    (mul_le_mul_of_nonneg_left (scopeInAgreementSet (hk.trans_le hkn) hkn A) hd) _

private theorem layer_failure (h : IndependentUniformScopes μ F k) (hk : 16 ≤ k)
    (hm : m ≤ 2 ^ k * n) {a : ℕ} (hka : k ≤ a) (han : a ≤ n)
    (hsmall : (a : ℝ) ≤ ((k : ℝ) ^ (100 * ⌈Real.log k ^ 6⌉₊))⁻¹ * n) :
    (∑ A ∈ powersetCard a (univ : Finset (Fin n)),
      ∑ ω with 2 * A.card ≤ k * (retained (F ω) A).card, μ ω) ≤ 1 / (n : ℝ) ^ 6 := by
  obtain ⟨t, ht, hbound⟩ := LocalSparsity.layer_estimate hk hka han hm hsmall
  have hcard : (powersetCard a (univ : Finset (Fin n))).card = n.choose a := by
    rw [card_powersetCard, card_fin]
  refine le_trans ?_ hbound
  rw [← hcard, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun A hA => ?_
  simpa only [(mem_powersetCard.mp hA).2] using
    h.retained_tail_at (by omega) (by omega) (hka.trans han) A ht

open scoped Classical in
private theorem failure_union (l : ℕ) (h : IndependentUniformScopes μ F k) (ρ : ℝ) :
    (∑ ω with ¬LocalSparsity (F ω) l ρ, μ ω) ≤
      ∑ a ∈ (range (n + 1)).filter (fun a => k ≤ a ∧ (a : ℝ) ≤ ρ * n),
        ∑ A ∈ powersetCard a (univ : Finset (Fin n)),
          ∑ ω with 2 * A.card ≤ l * (retained (F ω) A).card, μ ω := by
  classical
  let sizes := (range (n + 1)).filter (fun a => k ≤ a ∧ (a : ℝ) ≤ ρ * n)
  let S (a : ℕ) := powersetCard a (univ : Finset (Fin n))
  let mass (ω : Ω) (A : Finset (Fin n)) :=
    if 2 * A.card ≤ l * (retained (F ω) A).card then μ ω else 0
  have hm (ω : Ω) (A : Finset (Fin n)) : 0 ≤ mass ω A := by
    unfold mass
    split
    · exact h.nonneg ω
    · exact le_rfl
  rw [sum_filter]
  refine le_trans (b := ∑ ω, ∑ a ∈ sizes, ∑ A ∈ S a, mass ω A) ?_ ?_
  · refine sum_le_sum fun ω _ => ?_
    have hsum (a : ℕ) (_ : a ∈ sizes) : 0 ≤ ∑ A ∈ S a, mass ω A :=
      sum_nonneg fun A _ => hm ω A
    split
    · next hbad =>
      unfold LocalSparsity at hbad
      push Not at hbad
      obtain ⟨A, hA, hsmall, hbad⟩ := hbad
      have hpos : 0 < (retained (F ω) A).card := by
        by_contra! hzero
        rw [Nat.eq_zero_of_le_zero hzero, mul_zero] at hbad
        have := card_pos.mpr hA
        omega
      obtain ⟨j, hj⟩ := card_pos.mp hpos
      have hkA : k ≤ A.card := (h.width ω j) ▸ card_le_card (mem_retained.mp hj)
      have hs : A.card ∈ sizes := mem_filter.mpr
        ⟨mem_range.mpr (Nat.lt_succ_of_le (by simpa using card_le_univ A)), hkA, hsmall⟩
      have hAS : A ∈ S A.card := mem_powersetCard.mpr ⟨subset_univ _, rfl⟩
      refine le_trans ?_ (single_le_sum hsum hs)
      have hle := single_le_sum (f := mass ω) (fun B _ => hm ω B) hAS
      simpa only [mass, hbad, ↓reduceIte] using hle
    · exact sum_nonneg hsum
  rw [sum_comm]
  refine sum_le_sum fun a _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun A _ => ?_
  rw [sum_filter]

open scoped Classical in
/-- Sum a uniform layer bound over all eligible subset sizes. -/
theorem of_layers (h : IndependentUniformScopes μ F k) (hn : 16 ≤ n) (l : ℕ) (ρ : ℝ)
    (hlayer : ∀ a : ℕ, k ≤ a → a ≤ n → (a : ℝ) ≤ ρ * n →
      (∑ A ∈ powersetCard a (univ : Finset (Fin n)),
        ∑ ω with 2 * A.card ≤ l * (retained (F ω) A).card, μ ω) ≤ 1 / (n : ℝ) ^ 6) :
    (∑ ω with ¬LocalSparsity (F ω) l ρ, μ ω) ≤ 1 / (2 * (n : ℝ) ^ 4) := by
  refine (h.failure_union l ρ).trans ?_
  let sizes := (range (n + 1)).filter (fun a => k ≤ a ∧ (a : ℝ) ≤ ρ * n)
  refine le_trans (b := ∑ _a ∈ sizes, 1 / (n : ℝ) ^ 6) ?_ ?_
  · refine sum_le_sum fun a ha => ?_
    obtain ⟨ha', hka, hsmall⟩ := mem_filter.mp ha
    exact hlayer a hka (Nat.le_of_lt_succ (mem_range.mp ha')) hsmall
  have hs : sizes.card ≤ n + 1 := (card_filter_le _ _).trans (card_range _).le
  have hn : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  rw [sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) (by positivity)).trans ?_
  rw [Nat.cast_add, Nat.cast_one]
  field_simp
  nlinarith

open scoped Classical in
/-- Local sparsity in Lemma 7.6, valid for independent uniform scopes and arbitrary
signs. At width at least sixteen the bound holds for every admissible `n`. -/
theorem localSparsity_failure (h : IndependentUniformScopes μ F k) (hk : 16 ≤ k)
    (hkn : k ≤ n) (hm : m ≤ 2 ^ k * n) :
    (∑ ω with ¬LocalSparsity (F ω) k ((k : ℝ) ^ (100 * ⌈Real.log k ^ 6⌉₊))⁻¹,
      μ ω) ≤ 1 / (2 * (n : ℝ) ^ 4) := by
  exact h.of_layers (hk.trans hkn) k _ fun _ ↦ h.layer_failure hk hm

end IndependentUniformScopes

open scoped Classical in
/-- The local sparsity failure probability for a uniform signed formula draw. -/
theorem localSparsity_failure (hk : 16 ≤ k) (hkn : k ≤ n) (hm : m ≤ 2 ^ k * n) :
    (∑ d : FormulaDraw n k m with
      ¬LocalSparsity (drawFormula d) k ((k : ℝ) ^ (100 * ⌈Real.log k ^ 6⌉₊))⁻¹,
      drawMass hkn d) ≤ 1 / (2 * (n : ℝ) ^ 4) :=
  (drawMass_independentUniformScopes hkn).localSparsity_failure hk hkn hm

end

end Papers.arxiv_2611_05981
