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

public import Papers.arxiv_2611_05981.RepairCounts
public import Papers.arxiv_2611_05981.EscapeStatic

/-!
# Indexed and multiset forcing counts

The forcing count in Lemma 7.11(ii) uses the retained subformula. Every
clause forcing a variable already belongs to the retained subformula, so
the count agrees with the number of marks on the original draw.
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Finset Augmentation ConnectEvents Spread

variable {n k m : ℕ}

/-- Number of marked occurrences with multiplicities in any indexed draw. -/
theorem countP_bag {C : Type*} (P : C → Prop) [DecidablePred P] (d : Fin m → C) :
    (bag d).countP P = (univ.filter fun i ↦ P (d i)).card := by
  have hsingle (c : C) : Multiset.countP P {c} = if P c then 1 else 0 := by
    change Multiset.countP P (c ::ₘ 0) = _
    rw [Multiset.countP_cons, Multiset.countP_zero, zero_add]
  change Multiset.countPAddMonoidHom P (∑ i, {d i}) = _
  rw [map_sum]
  change (∑ i, Multiset.countP P {d i}) = _
  simp only [hsingle, sum_boole, Nat.cast_id]

/-- A single clause forcing a variable in the specified set. -/
@[expose] def forcesIn (z : Assignment n) (B : Finset (Fin n)) (c : RandomClause n k) : Prop :=
  ∃ i ∈ B, Forces (drawClause c) z i

instance (z : Assignment n) (B : Finset (Fin n)) (c : RandomClause n k) :
    Decidable (forcesIn z B c) := inferInstanceAs (Decidable (∃ i ∈ B, Forces (drawClause c) z i))

/-- Marked multiset count for the forcing clauses whose forced variable lies in the set. -/
theorem card_forcedIn (z : Assignment n) (B : Finset (Fin n)) (S : Multiset (RandomClause n k)) :
    (forcedIn (drawFormula (indexed S)) (kept S z) z B).card = S.countP (forcesIn z B) := by
  have h := countP_bag (forcesIn z B) (indexed S)
  rw [bag_indexed] at h
  rw [h]
  apply congrArg Finset.card
  apply Finset.ext
  intro j
  unfold forcedIn forcing kept
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
  simp only [mem_univ, true_and, drawFormula, forcesIn, Forces]
  constructor
  · rintro ⟨⟨_, h1⟩, hs⟩
    obtain ⟨i, hi⟩ := card_eq_one.mp h1
    rw [hi] at hs
    exact ⟨i, singleton_subset_iff.mp hs, hi⟩
  · rintro ⟨i, hi, he⟩
    rw [he]
    exact ⟨⟨singleton_nonempty _, card_singleton _⟩, singleton_subset_iff.mpr hi⟩

end

end Papers.arxiv_2611_05981.LocalRepair
