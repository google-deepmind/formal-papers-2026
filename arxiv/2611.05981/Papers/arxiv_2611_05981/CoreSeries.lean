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

public import Papers.arxiv_2611_05981.CoreSample

/-!
# A marked row with a test on every surviving clause
-/

namespace Papers.arxiv_2611_05981.CoreLaw

public section

noncomputable section

open Finset Real

open PoissonSupport SoftField Augmentation Neighborhood
open MeasureTheory
open scoped NNReal ENNReal

variable {n d k : ℕ} {U V T H : Finset (Fin n)} {v : Fin n}
  {r : Fin n → Row n}
  {a : ℝ≥0} {h : d + 1 ≤ n}

variable {B : Type} [Fintype B] {p : B → ℝ}

open scoped Classical in
/-- Weight of having j points, all in a class of total rate R,
when the total rate is M. -/
@[expose] def term (M R : ℝ) (P : ℕ → Prop) (j : ℕ) :=
  exp (-M) / j.factorial * R ^ j * if P j then (1 : ℝ) else 0

theorem term_nonneg (M : ℝ) {R : ℝ} (hr : 0 ≤ R) (P : ℕ → Prop) (j : ℕ) :
    0 ≤ term M R P j := by
  unfold term
  split <;> positivity

theorem terms_sum (M : ℝ) {R : ℝ} (hr : 0 ≤ R) (P : ℕ → Prop) :
    Summable (term M R P) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp R).summable.mul_left (exp (-M))
  refine Summable.of_nonneg_of_le (term_nonneg M hr P) (fun j ↦ ?_) h
  unfold term
  split
  · exact le_of_eq (by ring)
  · rw [mul_zero]
    positivity

omit [Fintype B] in
/-- Testing a list with multiplicities is equivalent to testing all its positions. -/
theorem bag_all (Q : B → Prop) {j : ℕ} (z : Fin j → B) :
    (∀ b ∈ bag z, Q b) ↔ ∀ i, Q (z i) := by
  simp [bag, Multiset.mem_sum]

open scoped Classical in
theorem term_eq (p : B → ℝ) (P : ℕ → Prop) (Q : B → Prop) [DecidablePred Q]
    (j : ℕ) :
    ∑ z : Fin j → B, weight p ⟨j, z⟩ *
        hit (fun s ↦ P s.card ∧ ∀ b ∈ s, Q b) (bag z) =
      term (∑ b, p b) (∑ b with Q b, p b) P j := by
  let q := fun b ↦ if Q b then p b else 0
  have hv (z : Fin j → B) : (bag z).card = j := by simp [bag, Multiset.card_sum]
  have he : (∑ b with Q b, p b) ^ j = ∑ z : Fin j → B, ∏ i, q (z i) := by
    rw [← Fintype.prod_sum (fun _ : Fin j ↦ q)]
    simp [q, sum_filter]
  rw [term, he, mul_sum, sum_mul]
  refine sum_congr rfl fun z _ ↦ ?_
  have hq : (∏ i, q (z i)) = (∏ i, p (z i)) *
      if ∀ i, Q (z i) then 1 else 0 := by
    have hg (b : B) : q b = p b * if Q b then 1 else 0 := by simp [q]
    simp only [hg, prod_mul_distrib, prod_boole, mem_univ, forall_const]
  simp only [weight, tsum_fintype, hit, hv, bag_all, hq]
  by_cases hp : P j <;> by_cases h : ∀ i, Q (z i) <;> simp [hp, h]

open scoped Classical in
theorem all_terms (hp : ∀ b, 0 ≤ p b) (P : ℕ → Prop) (Q : B → Prop) [DecidablePred Q] :
    avg (weight p) (fun z ↦ hit (fun s ↦ P s.card ∧ ∀ b ∈ s, Q b) (bag z.2)) =
      ∑' j, term (∑ b, p b) (∑ b with Q b, p b) P j := by
  have h := cloud_prob hp (hasSum_fintype _).summable
  have hs := (hit_probe (fun s : Multiset B ↦ P s.card ∧ ∀ b ∈ s, Q b)).weighted_sum
    h.pos h.total.summable (fun z ↦ bag z.2)
  unfold avg
  rw [hs.tsum_sigma]
  refine tsum_congr fun j ↦ ?_
  rw [tsum_fintype]
  exact term_eq p P Q j

end

end

end Papers.arxiv_2611_05981.CoreLaw
