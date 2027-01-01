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

public import Papers.arxiv_2611_05981.ObstructionPrefix
import Mathlib.Tactic.Positivity

/-!
# Summing over sets of variables and sets of marked clause indices
-/

namespace Papers.arxiv_2611_05981.Obstruction

public section

noncomputable section

open Finset Real

variable {n k m t : ℕ} {d : FormulaDraw n k m} {x : Assignment n}
  {K I J : Finset (Fin m)} {U : Finset (Fin n)} {v : Fin n}

theorem any_bound {A : Type} {b : ℝ} (h : k ≤ n) (s : Finset A)
    (Q : A → FormulaDraw n k m → Assignment n → Prop) (hb : ∀ a ∈ s, mass h (Q a) ≤ b) :
    mass h (fun d x ↦ ∃ a ∈ s, Q a d x) ≤ s.card * b := by
  refine le_trans (mass_union h s Q (fun _ _ he ↦ he)) ?_
  simpa only [nsmul_eq_mul] using sum_le_card_nsmul s _ b hb

/-- One term in the union bound, with r tree edges and q additional clauses. -/
@[expose] def countTerm (n k m r q : ℕ) :=
  (n.choose r : ℝ) * ((m.choose r : ℝ) * ((m.choose q : ℝ) *
    (2 ^ (r + 1) * (pairRate n k (r + 1) ^ r * singleRate n k (r + 1) ^ q))))

/-- All certificates using exactly r tree clauses and q extra clauses. -/
@[expose] def layer (v : Fin n) (r q : ℕ) (d : FormulaDraw n k m) (x : Assignment n) :=
  ∃ W ∈ powersetCard r (univ.erase v), ∃ I ∈ powersetCard r univ,
    ∃ J ∈ powersetCard q univ, Witness (insert v W) I J d x

theorem label_bound {r q : ℕ} (hk : 32 ≤ k) (hkn : k ≤ n)
    (ht : 1024 * log k ^ 6 ≤ (k : ℝ) / 32)
    (hs : (r : ℝ) + 1 ≤ n / (16 * (k : ℝ) ^ (2 * ⌈log k ^ 6⌉₊)))
    (hu : U.card = r + 1) :
    mass hkn (fun (d : FormulaDraw n k m) x ↦ ∃ I ∈ powersetCard r univ,
      ∃ J ∈ powersetCard q univ, Witness U I J d x) ≤
    (m.choose r : ℝ) * ((m.choose q : ℝ) *
      (2 ^ (r + 1) * (pairRate n k (r + 1) ^ r * singleRate n k (r + 1) ^ q))) := by
  have hc (a : ℕ) : (powersetCard a (univ : Finset (Fin m))).card = m.choose a :=
    by rw [card_powersetCard, card_fin]
  rw [← hc r, ← hc q]
  refine any_bound hkn _ (fun I d x ↦ ∃ J ∈ powersetCard q univ, Witness U I J d x) ?_
  intro I hi
  refine any_bound hkn _ (Witness U I) ?_
  intro J hj
  have hs' : (U.card : ℝ) ≤ n / (16 * (k : ℝ) ^ (2 * ⌈log k ^ 6⌉₊)) := by
    rw [hu, Nat.cast_add, Nat.cast_one]
    exact hs
  simpa only [hu, (mem_powersetCard.mp hi).2, (mem_powersetCard.mp hj).2] using
    witness_mass hk hkn ht hs' I J

theorem layer_bound {r q : ℕ} (hk : 32 ≤ k) (hkn : k ≤ n)
    (ht : 1024 * log k ^ 6 ≤ (k : ℝ) / 32)
    (hs : (r : ℝ) + 1 ≤ n / (16 * (k : ℝ) ^ (2 * ⌈log k ^ 6⌉₊))) (v : Fin n) :
    mass hkn (layer (k := k) (m := m) v r q) ≤ countTerm n k m r q := by
  let Q (W : Finset (Fin n)) (d : FormulaDraw n k m) (x : Assignment n) :=
    ∃ I ∈ powersetCard r univ, ∃ J ∈ powersetCard q univ, Witness (insert v W) I J d x
  have he (W) (hw : W ∈ powersetCard r (univ.erase v)) : (insert v W).card = r + 1 := by
    obtain ⟨h, e⟩ := mem_powersetCard.mp hw
    rw [card_insert_of_notMem (fun hv ↦ (mem_erase.mp (h hv)).1 rfl), e]
  refine le_trans (any_bound hkn _ Q (fun W hw ↦ label_bound hk hkn ht hs (he W hw))) ?_
  unfold countTerm
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) ?_
  · rw [card_powersetCard, card_erase_of_mem (mem_univ _), card_fin]
    exact Nat.choose_le_choose _ (Nat.sub_le _ _)
  · have h₁ := pair_nonneg n k (r + 1)
    have h₂ := single_nonneg n k (r + 1)
    positivity

theorem sum_bound (hk : 32 ≤ k) (hkn : k ≤ n)
    (ht : 1024 * log k ^ 6 ≤ (k : ℝ) / 32)
    (hs : (t : ℝ) + 1 ≤ n / (16 * (k : ℝ) ^ (2 * ⌈log k ^ 6⌉₊))) (v : Fin n) :
    mass hkn (fun (d : FormulaDraw n k m) x ↦ PoissonSupport.Avoids k (drawFormula d) x ∧
      bad k t v (drawFormula d) x) ≤ ∑ r ∈ range (t + 1), countTerm n k m r (t - r) := by
  refine le_trans (mass_union hkn (range (t + 1)) (fun r ↦ layer v r (t - r))
    (fun _ _ hp ↦ extract hp.1 hp.2)) (sum_le_sum fun r hr ↦ layer_bound hk hkn ht ?_ v)
  exact le_trans (add_le_add_left
    (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hr))) _) hs

end

end

end Papers.arxiv_2611_05981.Obstruction
