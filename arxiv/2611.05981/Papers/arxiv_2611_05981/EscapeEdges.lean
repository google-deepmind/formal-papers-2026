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

public import Papers.arxiv_2611_05981.EscapeKernel
public import Papers.arxiv_2611_05981.FindPath
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Directed boundary edges in Lemma 7.9

A satisfying path from a set to its complement has a first exit. If all the
flips lie in a prescribed ball, the tail of this edge agrees with the starting
assignment off the ball. Different directed exits give different ordered
pairs of assignments, each with Glauber transition probability `1 / (2 * n)`.
-/

namespace Papers.arxiv_2611_05981.Escape

public section

open Finset BooleanFunction ConnectEvents

variable {n k : ℕ}

/-- Legal directed flips leaving `A`, recorded by their source and flipped index. -/
@[expose] noncomputable def outgoing (S : Multiset (RandomClause n k)) (z : Assignment n)
    (A : Finset (Assignment n)) : Finset (Assignment n × Fin n) :=
  (A ×ˢ univ).filter fun e =>
    flipCoord e.2 e.1 ∉ A ∧ Satisfies (drawFormula (indexed S)) (kept S z) e.1 ∧
      Satisfies (drawFormula (indexed S)) (kept S z) (flipCoord e.2 e.1)

@[simp] theorem mem_outgoing {S : Multiset (RandomClause n k)} {z : Assignment n}
    {A : Finset (Assignment n)} {e : Assignment n × Fin n} :
    e ∈ outgoing S z A ↔ e.1 ∈ A ∧ flipCoord e.2 e.1 ∉ A ∧
      Satisfies (drawFormula (indexed S)) (kept S z) e.1 ∧
      Satisfies (drawFormula (indexed S)) (kept S z) (flipCoord e.2 e.1) := by
  simp [outgoing]

/-- Follow the path until its first directed flip crossing from `A` to its complement. -/
theorem outgoing_exists {S : Multiset (RandomClause n k)} {z : Assignment n}
    {A : Finset (Assignment n)} {x y : Assignment n} {V : Finset (Fin n)} {w : List (Fin n)}
    (hx : x ∈ A) (hy : y ∉ A)
    (hp : SatisfyingPath (drawFormula (indexed S)) (kept S z) x y w)
    (hw : ∀ i ∈ w, i ∈ V) :
    ∃ e ∈ outgoing S z A, e.2 ∈ V ∧ ∀ j, j ∉ V → x j = e.1 j := by
  induction hp with
  | nil _ => exact (hy hx).elim
  | @cons x y w i hs hp ih =>
    have hi := hw i List.mem_cons_self
    by_cases h : flipCoord i x ∈ A
    · obtain ⟨e, he, heV, hxe⟩ := ih h hy (fun j hj => hw j (List.mem_cons_of_mem i hj))
      refine ⟨e, he, heV, fun j hj => ?_⟩
      have hji : j ≠ i := fun hji => hj (hji ▸ hi)
      exact (flipCoord_of_ne x hji).symm.trans (hxe j hj)
    · exact ⟨(x, i), mem_outgoing.mpr ⟨hx, h, hs, hp.start⟩, hi, fun _ _ => rfl⟩

private theorem endpoints_injective :
    Function.Injective (fun e : Assignment n × Fin n => (e.1, flipCoord e.2 e.1)) := by
  rintro ⟨x, i⟩ ⟨y, j⟩ h
  obtain ⟨rfl, he⟩ := Prod.mk.inj h
  have hij : i = j := by
    by_contra hne
    have hi := congrFun he i
    rw [flipCoord_same, flipCoord_of_ne x hne] at hi
    cases hx : x i <;> simp [hx] at hi
  exact Prod.ext rfl hij

/-- Every legal directed edge contributes its full proposal probability to the
Glauber flow across the cut. -/
theorem outgoing_le (S : Multiset (RandomClause n k)) (z : Assignment n)
    (A : Finset (Assignment n)) :
    ((outgoing S z A).card : ℝ) * (1 / (2 * n)) ≤
      ∑ x ∈ A, ∑ y ∈ Aᶜ, transition S z x y := by
  let ends (e : Assignment n × Fin n) := (e.1, flipCoord e.2 e.1)
  have hinj : Function.Injective ends := endpoints_injective
  have hsub : (outgoing S z A).image ends ⊆ A ×ˢ Aᶜ := by
    intro p hp
    obtain ⟨e, he, rfl⟩ := mem_image.mp hp
    obtain ⟨hx, hy, _, _⟩ := mem_outgoing.mp he
    exact mem_product.mpr ⟨hx, mem_compl.mpr hy⟩
  calc
    _ = ∑ p ∈ (outgoing S z A).image ends, transition S z p.1 p.2 := by
      rw [sum_image hinj.injOn, ← nsmul_eq_mul, ← sum_const]
      refine sum_congr rfl fun e he => ?_
      obtain ⟨_, _, hx, hy⟩ := mem_outgoing.mp he
      exact (transition_flip e.2 hx hy).symm
    _ ≤ ∑ p ∈ A ×ˢ Aᶜ, transition S z p.1 p.2 :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => transition_nonneg _ _ _ _
    _ = _ := by rw [sum_product]

end

end Papers.arxiv_2611_05981.Escape
