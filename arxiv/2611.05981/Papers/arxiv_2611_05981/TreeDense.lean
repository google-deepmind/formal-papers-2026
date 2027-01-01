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

public import Papers.arxiv_2611_05981.LocalSparsity
import Papers.arxiv_2611_05981.Sampling
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Positivity

/-!
# Roots in bounded dense sets

For the local tree estimate in Lemma 7.6, count roots that belong to sets with
at most `B` variables and at least one internal clause per `k - 1` variables.
For a fixed set of size `a`, evaluation of the generating function at
`n ^ (k - 1)` gives a probability of order `n ^ (-a)`. Summing over sets and
then over their roots gives a bound on the expected count independent of `n`.
-/

namespace Papers.arxiv_2611_05981

public section

open Finset

variable {n m k B : ℕ}

open scoped Classical in
/-- Roots witnessed by a small dense variable set, counting repeated clauses
separately by index. -/
@[expose] noncomputable def denseRoots (F : Formula n m) (k B : ℕ) : Finset (Fin n) :=
  univ.filter fun v ↦ ∃ A : Finset (Fin n), v ∈ A ∧ A.card ≤ B ∧
    A.card ≤ (k - 1) * (retained F A).card

@[simp] theorem mem_denseRoots {F : Formula n m} {v : Fin n} :
    v ∈ denseRoots F k B ↔ ∃ A : Finset (Fin n), v ∈ A ∧ A.card ≤ B ∧
      A.card ≤ (k - 1) * (retained F A).card := by simp [denseRoots]

private theorem denseRoots_card (F : Formula n m) (k B : ℕ) :
    ((denseRoots F k B).card : ℝ) ≤
      ∑ a ∈ range (B + 1), ∑ A ∈ powersetCard a (univ : Finset (Fin n))
        with A.card ≤ (k - 1) * (retained F A).card, (B : ℝ) := by
  let S (a : ℕ) := (powersetCard a (univ : Finset (Fin n))).filter
    (fun A => A.card ≤ (k - 1) * (retained F A).card)
  have hsub : denseRoots F k B ⊆ (range (B + 1)).biUnion (fun a => (S a).biUnion id) := by
    intro v hv
    obtain ⟨A, hvA, hsize, hd⟩ := mem_denseRoots.mp hv
    have hA : A ∈ S A.card := mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨subset_univ _, rfl⟩, hd⟩
    exact mem_biUnion.mpr ⟨A.card, mem_range.mpr (Nat.lt_succ_of_le hsize),
      mem_biUnion.mpr ⟨A, hA, hvA⟩⟩
  have hc : (denseRoots F k B).card ≤ ∑ a ∈ range (B + 1), ∑ _A ∈ S a, B := by
    refine (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun a ha => ?_))
    refine card_biUnion_le.trans (sum_le_sum fun A hA => ?_)
    exact (mem_powersetCard.mp (mem_filter.mp hA).1).2.le.trans
      (Nat.le_of_lt_succ (mem_range.mp ha))
  exact_mod_cast hc

namespace IndependentUniformScopes

variable {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} {F : Ω → Formula n m}

private theorem dense_moment (h : IndependentUniformScopes μ F k) (hk : 1 ≤ k)
    (hkn : k ≤ n) (hm : m ≤ 2 ^ k * n) {A : Finset (Fin n)} (hA : A.card ≤ B) :
    (∑ ω, μ ω * ((n : ℝ) ^ (k - 1)) ^ (retained (F ω) A).card) ≤
      Real.exp (2 ^ k * (B : ℝ) ^ k) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (hk.trans hkn)
  have ht : 1 ≤ (n : ℝ) ^ (k - 1) := one_le_pow₀ (by exact_mod_cast hk.trans hkn)
  have hd := sub_nonneg.mpr ht
  have hm' : (m : ℝ) ≤ 2 ^ k * n := by exact_mod_cast hm
  rw [h.retained_pgf hkn, add_comm]
  refine (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _).trans ?_
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  refine (mul_le_mul hm' (mul_le_mul (sub_le_self _ zero_le_one)
    (scopeInAgreementSet (hk.trans hkn) hkn A) (by positivity) (by positivity))
      (by positivity) (by positivity)).trans ?_
  rw [← mul_assoc, mul_assoc ((2 : ℝ) ^ k), ← pow_succ', Nat.sub_add_cancel hk,
    div_pow, mul_assoc, mul_div_cancel₀ _ (by positivity)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hA) _)
    (by positivity)

/-- A fixed set of size `a` can meet the density test only when the generating
function's monomial is at least `n ^ a`. -/
theorem dense_set_mass (h : IndependentUniformScopes μ F k) (hk : 1 ≤ k)
    (hkn : k ≤ n) (hm : m ≤ 2 ^ k * n) {A : Finset (Fin n)} (hA : A.card ≤ B) :
    (∑ ω with A.card ≤ (k - 1) * (retained (F ω) A).card, μ ω) ≤
      Real.exp (2 ^ k * (B : ℝ) ^ k) / (n : ℝ) ^ A.card := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hk.trans hkn
  have hn' := zero_lt_one.trans_le hn
  rw [le_div_iff₀ (by positivity), sum_mul, sum_filter]
  refine le_trans ?_ (h.dense_moment hk hkn hm hA)
  refine sum_le_sum fun ω _ => ?_
  rw [← pow_mul]
  split
  · next hd => exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn hd) (h.nonneg ω)
  · exact mul_nonneg (h.nonneg ω) (by positivity)

private theorem dense_layer (h : IndependentUniformScopes μ F k) (hk : 1 ≤ k)
    (hkn : k ≤ n) (hm : m ≤ 2 ^ k * n) {a : ℕ} (ha : a ≤ B) :
    (∑ A ∈ powersetCard a (univ : Finset (Fin n)),
      ∑ ω with A.card ≤ (k - 1) * (retained (F ω) A).card, μ ω) ≤
      Real.exp (2 ^ k * (B : ℝ) ^ k) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (hk.trans hkn)
  have hcard : (n.choose a : ℝ) ≤ (n : ℝ) ^ a := by exact_mod_cast Nat.choose_le_pow n a
  let c := Real.exp (2 ^ k * (B : ℝ) ^ k)
  have hc : 0 < c := Real.exp_pos _
  refine le_trans (b := ∑ _A ∈ powersetCard a (univ : Finset (Fin n)), c / (n : ℝ) ^ a)
    (sum_le_sum fun A hA => ?_) ?_
  · have he := (mem_powersetCard.mp hA).2
    exact (h.dense_set_mass hk hkn hm (he.le.trans ha)).trans_eq (by rw [he])
  · rw [sum_const, nsmul_eq_mul, card_powersetCard, card_fin]
    refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans ?_
    rw [mul_div_cancel₀ _ (by positivity)]

/-- For any independent uniform scopes, each layer contributes at most the same
constant, and each witnessing set accounts for at most `B` roots. -/
theorem denseRoots_mean_le (h : IndependentUniformScopes μ F k) (hk : 1 ≤ k)
    (hkn : k ≤ n) (hm : m ≤ 2 ^ k * n) (B : ℕ) :
    (∑ ω, μ ω * (denseRoots (F ω) k B).card) ≤
      ((B : ℝ) + 1) * Real.exp (2 ^ k * (B : ℝ) ^ k) * B := by
  let mass (ω : Ω) (A : Finset (Fin n)) :=
    if A.card ≤ (k - 1) * (retained (F ω) A).card then μ ω else 0
  have hpoint (ω : Ω) : μ ω * (denseRoots (F ω) k B).card ≤
      (∑ a ∈ range (B + 1), ∑ A ∈ powersetCard a (univ : Finset (Fin n)), mass ω A) * B := by
    refine (mul_le_mul_of_nonneg_left (denseRoots_card (F ω) k B) (h.nonneg ω)).trans ?_
    simp only [sum_filter, mul_sum, mul_ite, mul_zero, sum_mul, ite_mul, zero_mul, mass, le_refl]
  refine (sum_le_sum (fun ω _ => hpoint ω)).trans ?_
  rw [← sum_mul, sum_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine le_trans (b := ∑ _a ∈ range (B + 1), Real.exp (2 ^ k * (B : ℝ) ^ k)) ?_ ?_
  · refine sum_le_sum fun a ha => ?_
    rw [sum_comm]
    refine le_trans ?_ (h.dense_layer hk hkn hm (Nat.le_of_lt_succ (mem_range.mp ha)))
    refine sum_le_sum fun A _ => ?_
    rw [sum_filter]
  · rw [sum_const, nsmul_eq_mul, card_range, Nat.cast_add, Nat.cast_one]

end IndependentUniformScopes

/-- Uniform bound on the expected number of roots in small dense sets, at the
largest number of clauses needed for Lemma 7.6. -/
theorem denseRoots_mean {k : ℕ} (hk : 2 ≤ k) (B : ℕ) :
    ∃ C : ℝ, ∀ (n : ℕ) (hkn : k ≤ n),
      (∑ d : FormulaDraw n k (2 ^ k * n),
        drawMass hkn d * (denseRoots (drawFormula d) k B).card) ≤ C := by
  refine ⟨((B : ℝ) + 1) * Real.exp (2 ^ k * (B : ℝ) ^ k) * B, ?_⟩
  exact fun n hkn =>
    (drawMass_independentUniformScopes hkn).denseRoots_mean_le (by omega) hkn le_rfl B

end

end Papers.arxiv_2611_05981
