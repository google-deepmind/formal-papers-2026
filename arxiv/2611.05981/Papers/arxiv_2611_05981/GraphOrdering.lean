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

public import Papers.arxiv_2611_05981.GraphUniform

/-!
# A uniform order on the partners in each incident clause
-/

namespace Papers.arxiv_2611_05981.GraphLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary

variable {n d : ℕ}

/-- A random order on the partners of a clause, with an independent root bit. -/
abbrev Ordered (n d : ℕ) := Equiv.Perm (Fin d) × Spoke n d

/-- Increasing enumeration of a scope. -/
@[expose] def enum (c : RandomClause n d) : Fin d ≃ ↥c.1.val :=
  (c.1.val.orderIsoOfFin (mem_powersetCard.mp c.1.property).2).toEquiv

/-- The labels in the specified order. -/
@[expose] def order (x : Ordered n d) (i : Fin d) : Fin n :=
  enum x.2.2 (x.1 i)

/-- Bits falsifying the root and child literals. -/
@[expose] def pattern (x : Ordered n d) : Signs d :=
  (x.2.1, fun i ↦ wrong x.2.2 (order x i))

theorem order_inj (x : Ordered n d) : Function.Injective (order x) :=
  fun _ _ h ↦ x.1.injective ((enum x.2.2).injective (Subtype.ext h))

theorem order_mem (x : Ordered n d) (i : Fin d) : order x i ∈ x.2.2.1.val :=
  (enum x.2.2 (x.1 i)).property

theorem order_range (x : Ordered n d) (i : Fin n) : i ∈ x.2.2.1.val ↔ ∃ j, order x j = i := by
  constructor
  · intro hi
    exact ⟨x.1.symm ((enum x.2.2).symm ⟨i, hi⟩), by simp [order]⟩
  rintro ⟨j, rfl⟩
  exact order_mem x j

theorem ordered_inj (n d : ℕ) :
    Function.Injective (fun x : Ordered n d ↦ (order x, pattern x)) := by
  intro x y he
  have ho : order x = order y := congrArg Prod.fst he
  have hb : pattern x = pattern y := congrArg Prod.snd he
  have hc : x.2.2 = y.2.2 := by
    refine clause_ext (fun i ↦ by rw [order_range x, order_range y, ho]) ?_
    intro i hi
    obtain ⟨j, rfl⟩ := (order_range x i).mp hi
    have hh := congrFun (congrArg Prod.snd hb) j
    change wrong x.2.2 (order x j) = wrong y.2.2 (order y j) at hh
    rw [← ho] at hh
    exact hh
  have hs : x.2 = y.2 := Prod.ext (congrArg (fun y : Signs d ↦ y.1) hb) hc
  rcases x with ⟨f, a⟩
  rcases y with ⟨g, b⟩
  change a = b at hs
  subst b
  have h : f = g := by
    apply Equiv.ext
    intro i
    exact (enum a.2).injective (Subtype.ext (congrFun ho i))
  subst g
  rfl

theorem card_order (n d : ℕ) :
    Fintype.card (Ordered n d) = n.descFactorial d * Fintype.card (Signs d) := by
  simp only [Ordered, Spoke, Signs, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin,
    Fintype.card_fun, Fintype.card_bool, card_randomClause,
    Nat.descFactorial_eq_factorial_mul_choose]
  ring

end

end

end Papers.arxiv_2611_05981.GraphLaw
