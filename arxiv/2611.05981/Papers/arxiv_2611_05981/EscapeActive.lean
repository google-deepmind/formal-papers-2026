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

public import Papers.arxiv_2611_05981.PoissonComparison
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Padding the Poisson law of active clauses

The root-flow test in Lemma 7.9 only reads clauses having one or two true
literals. On a fixed scope those signs are determined by an ordered pair of
variables, allowing repetition. To realize their intensities with mean
`(k² + 1)n`, place the remaining probability on a single falsified clause.
-/

namespace Papers.arxiv_2611_05981.Escape

open Finset Augmentation

variable {n k m : ℕ}

/-- A clause with exactly one or two true literals at the reference assignment. -/
@[expose] public def active (z : Assignment n) (c : RandomClause n k) : Prop :=
  1 ≤ (sat (drawClause c) z).card ∧ (sat (drawClause c) z).card ≤ 2

public instance (z : Assignment n) (c : RandomClause n k) : Decidable (active z c) :=
  inferInstanceAs (Decidable
    (1 ≤ (sat (drawClause c) z).card ∧ (sat (drawClause c) z).card ≤ 2))

private theorem active_scope (z : Assignment n) (s : Scope n k) :
    (univ.filter fun a : ↥s.val → Bool ↦ active z (k := k) ⟨s, a⟩).card ≤ k ^ 2 := by
  let T (a : ↥s.val → Bool) := sat (drawClause (k := k) ⟨s, a⟩) z
  have ht (a : ↥s.val → Bool) : T a ⊆ s.val := fun _ h ↦ (mem_sat.mp h).1
  have hinj : Function.Injective T := by
    intro a b hab
    funext i
    have he : i.val ∈ T a ↔ i.val ∈ T b := by rw [hab]
    have he' : z i = a i ↔ z i = b i := by
      simpa [T, drawClause, i.property] using he
    cases hz : z i <;> cases ha : a i <;> cases hb : b i <;> simp [hz, ha, hb] at he' ⊢
  let pairs := (s.val ×ˢ s.val).image (fun p ↦ ({p.1, p.2} : Finset (Fin n)))
  calc
    _ ≤ pairs.card := by
      refine card_le_card_of_injOn T ?_ hinj.injOn
      intro a ha
      have h : 1 ≤ (T a).card ∧ (T a).card ≤ 2 := (mem_filter.mp ha).2
      rcases (show (T a).card = 1 ∨ (T a).card = 2 by omega) with h1 | h2
      · obtain ⟨i, hi⟩ := card_eq_one.mp h1
        have his : i ∈ s.val := ht a (by simp [hi])
        exact mem_image.mpr ⟨(i, i), mem_product.mpr ⟨his, his⟩, by simp [hi]⟩
      · obtain ⟨i, j, _, hij⟩ := card_eq_two.mp h2
        exact mem_image.mpr ⟨(i, j), mem_product.mpr
          ⟨ht a (by simp [hij]), ht a (by simp [hij])⟩, hij.symm⟩
    _ ≤ (s.val ×ˢ s.val).card := card_image_le
    _ = _ := by rw [card_product, (mem_powersetCard.mp s.property).2, sq]

/-- The number of active signed clauses, including all possible scopes. -/
public theorem active_count (k : ℕ) (z : Assignment n) :
    (∑ c : RandomClause n k, if active z c then (1 : ℝ) else 0) ≤
      (n.choose k : ℝ) * k ^ 2 := by
  rw [Fintype.sum_sigma]
  calc
    _ ≤ ∑ _s : Scope n k, (k : ℝ) ^ 2 := by
      refine sum_le_sum fun s _ ↦ ?_
      rw [sum_boole]
      exact_mod_cast active_scope z s
    _ = _ := by rw [sum_const, card_univ, card_scope, nsmul_eq_mul]

/-- The intensity of every active clause can be matched exactly by a
probability distribution sampled at the higher Poisson rate. -/
public theorem active_weights (hn : 0 < n) (hkn : k ≤ n) (hm : m ≤ 2 ^ k * n)
    (z : Assignment n) :
    ∃ v : RandomClause n k → ℝ, (∀ c, 0 ≤ v c) ∧ (∑ c, v c = 1) ∧
      ∀ c, active z c → (m : ℝ) * clauseWeight hkn c = ((k : ℝ) ^ 2 + 1) * n * v c := by
  let r := ((k : ℝ) ^ 2 + 1) * n
  have hr : 0 < r := by unfold r; positivity
  let w (c : RandomClause n k) := if active z c then m * clauseWeight hkn c / r else 0
  have hw (c : RandomClause n k) : 0 ≤ w c := by
    have hc := clauseWeight_pos hkn c
    unfold w
    split <;> positivity
  have hs : (∑ c, w c) ≤ 1 := by
    have he (c : RandomClause n k) : w c =
        (if active z c then (1 : ℝ) else 0) * (m / (Fintype.card (RandomClause n k) : ℝ)) / r := by
      have hc : clauseWeight hkn c = (Fintype.card (RandomClause n k) : ℝ)⁻¹ := by
        simpa [drawMass, Fintype.card_fun] using prod_clauseWeight hkn (fun _ : Fin 1 ↦ c)
      unfold w
      split <;> simp [hc, div_eq_mul_inv]
    have hcard : 0 < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
    simp only [he, ← sum_div, ← sum_mul]
    rw [div_le_one hr, ← mul_div_assoc, card_randomClause, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, div_le_iff₀ (by positivity)]
    calc
      _ ≤ ((n.choose k : ℝ) * ((k : ℝ) ^ 2 + 1)) * (2 ^ k * (n : ℝ)) := by
        refine mul_le_mul ((active_count k z).trans ?_) ?_ (by positivity) (by positivity)
        · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hcard.le
        · exact_mod_cast hm
      _ = _ := by unfold r; ring
  obtain ⟨s⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card (Scope n k) by
    rw [card_scope]; exact Nat.choose_pos hkn)
  let c₀ : RandomClause n k := ⟨s, forbiddenSigns s z⟩
  have hzero : ¬ active z c₀ := by
    intro h
    exact (sat_drawClause_iff s _ z).mp (card_pos.mp h.1) rfl
  refine ⟨fun c ↦ w c + if c = c₀ then 1 - ∑ a, w a else 0, ?_, ?_, ?_⟩
  · intro c
    exact add_nonneg (hw c) (ite_nonneg (sub_nonneg.mpr hs) le_rfl)
  · rw [sum_add_distrib, Fintype.sum_ite_eq', add_sub_cancel]
  · intro c hc
    have hne : c ≠ c₀ := fun h ↦ hzero (h ▸ hc)
    simp only [w, ite_eq_right hne, add_zero, ite_eq_left hc]
    exact (mul_div_cancel₀ _ hr.ne').symm

end Papers.arxiv_2611_05981.Escape
