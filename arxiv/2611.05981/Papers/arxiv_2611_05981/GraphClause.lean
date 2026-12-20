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

public import Papers.arxiv_2611_05981.GraphLift

/-!
# Exact disjoint decomposition of a uniform signed clause
-/

namespace Papers.arxiv_2611_05981.GraphLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary

variable {n d k : ℕ} {v : Fin (n + 1)}

theorem clause_ext {c e : RandomClause n k} (h : ∀ i, i ∈ c.1.val ↔ i ∈ e.1.val)
    (hw : ∀ i ∈ c.1.val, wrong c i = wrong e i) : c = e := by
  have he : c.1 = e.1 := Subtype.ext (Finset.ext h)
  rcases c with ⟨s, c⟩
  rcases e with ⟨t, e⟩
  change s = t at he
  subst t
  have heq : c = e := by
    funext i
    have hi := hw i.val i.property
    rw [wrong_at _ _ i.property, wrong_at _ _ i.property] at hi
    simpa only [Bool.not_not] using congrArg Bool.not hi
  subst e
  rfl

theorem lift_injective (v : Fin (n + 1)) :
    Function.Injective (lift (k := k) v) := by
  intro c e he
  have hh (i : Fin n) : i ∈ c.1.val ↔ i ∈ e.1.val := by
    rw [← lift_mem v, ← lift_mem v e, he]
  exact clause_ext hh fun i hi ↦ by rw [← lift_wrong v c i hi,
    ← lift_wrong v e i ((hh i).mp hi), he]

theorem join_injective (v : Fin (n + 1)) :
    Function.Injective (fun y : Bool × RandomClause n d ↦ join v y.1 y.2) := by
  rintro ⟨b, c⟩ ⟨f, e⟩ he
  change join v b c = join v f e at he
  have hb : b = f := by rw [← root_wrong v b c, ← root_wrong v f e, he]
  subst f
  have hh (i : Fin n) : i ∈ c.1.val ↔ i ∈ e.1.val := by
    rw [← join_mem v b, ← join_mem v b e, he]
  exact Prod.ext rfl (clause_ext hh fun i hi ↦ by rw [← join_wrong v b c i hi,
    ← join_wrong v b e i ((hh i).mp hi), he])

theorem separated (v : Fin (n + 1)) (c : RandomClause n (d + 1))
    (b : Bool) (e : RandomClause n d) : lift v c ≠ join v b e := by
  intro he
  have hh : v ∈ (lift v c).1.val := he.symm ▸ join_root v b e
  exact skip_out v c.1.val hh

/-- Split the sample space according to whether the clause contains the root. -/
@[expose] def splitClause (v : Fin (n + 1)) (d : ℕ) :
    RandomClause n (d + 1) ⊕ (Bool × RandomClause n d) ≃ RandomClause (n + 1) (d + 1) :=
  Equiv.ofBijective (Sum.elim (lift v) (fun y ↦ join v y.1 y.2)) (by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · rintro (c|c) (e|e) he
      · exact congrArg Sum.inl (lift_injective v he)
      · exact (separated v c e.1 e.2 he).elim
      · exact (separated v e c.1 c.2 he.symm).elim
      · exact congrArg Sum.inr (join_injective v he)
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, card_randomClause,
      card_randomClause, card_randomClause, Nat.choose_succ_succ, pow_succ]
    ring)

theorem incident_card (n d : ℕ) :
    (n + 1) * Fintype.card (Bool × RandomClause n d) =
      (d + 1) * Fintype.card (RandomClause (n + 1) (d + 1)) := by
  rw [Fintype.card_prod, Fintype.card_bool, card_randomClause, card_randomClause, pow_succ]
  linear_combination (2 ^ (d + 1)) * Nat.add_one_mul_choose_eq n d

end

end

end Papers.arxiv_2611_05981.GraphLaw
