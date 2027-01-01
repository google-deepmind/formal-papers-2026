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

public import Papers.arxiv_2611_05981.GraphPartners
public import Papers.arxiv_2611_05981.GraphRoot

/-!
# Exchangeable truth marks on scopes and signed stars
-/

namespace Papers.arxiv_2611_05981.BallLimit

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary GraphLaw Augmentation Filter
open scoped Topology

variable {n k d : ℕ}

/-- Number of marked literals in a row. -/
@[expose] def ones (s : Signs d) : ℕ :=
  (if s.1 then 1 else 0) + ∑ i, if s.2 i then 1 else 0

/-- Number of marked literals in a clause. Truth values are encoded as
falsifying bits at the all-false assignment. -/
@[expose] def count (c : RandomClause n k) :=
  ∑ i : ↥c.1.val, if wrong c i then 1 else 0

/-- A permutation invariant law on marks given by a density relative to fair bits. -/
structure Policy (d : ℕ) where
  /-- Relative mass per pattern having a given number of marked literals. -/
  mass : ℕ → ℝ
  pos : ∀ a, 0 ≤ mass a
  total : ∑ s : Signs d, mass (ones s) = 2 ^ (d + 1)

/-- Root and child marks of one incident clause. -/
@[expose] def marks (P : Policy d) : CoreLaw.Dist (Signs d) where
  wt s := (2 ^ (d + 1) : ℝ)⁻¹ * P.mass (ones s)
  pos _ := mul_nonneg (by positivity) (P.pos _)
  total := by rw [← mul_sum, P.total, inv_mul_cancel₀ (by positivity)]

theorem marks_wt (P : Policy d) (s : Signs d) :
    (marks P).wt s = (literals d).wt s * P.mass (ones s) := by
  simp [marks, literals, pair, iid, CoreLaw.draw, fair_wt, pow_succ, mul_comm]

/-- The marks of an ordered scope, including a distinguished first position. -/
@[expose] def encoding (u : Scope n (d + 1)) : (↥u.val → Bool) ≃ Signs d :=
  let e := (u.val.orderIsoOfFin (mem_powersetCard.mp u.property).2).toEquiv
  { toFun := fun a ↦ (!a (e 0), fun i ↦ !a (e i.succ))
    invFun := fun s i ↦ !(Fin.cons (α := fun _ ↦ Bool) s.1 s.2 (e.symm i))
    left_inv := by
      intro a
      funext i
      obtain ⟨j, rfl⟩ := e.surjective i
      cases j using Fin.cases <;> simp
    right_inv := by intro s; simp }

theorem count_encoding (u : Scope n (d + 1)) (a : ↥u.val → Bool) :
    count (Sigma.mk u a : RandomClause n (d + 1)) = ones (encoding u a) := by
  let e := (u.val.orderIsoOfFin (mem_powersetCard.mp u.property).2).toEquiv
  rw [count, ← e.sum_comp, Fin.sum_univ_succ]
  simp only [wrong_at _ _ (Subtype.property _), ones, encoding]
  rfl

theorem count_set (c : RandomClause n k) :
    count c = ∑ i ∈ c.1.val, if wrong c i then 1 else 0 :=
  Finset.sum_coe_sort c.1.val (fun i ↦ if wrong c i then 1 else 0)

theorem count_lift (v : Fin (n + 1)) (c : RandomClause n k) :
    count (GraphLaw.lift v c) = count c := by
  rw [count_set, count_set]
  change (∑ i ∈ c.1.val.map (skip v), if wrong (GraphLaw.lift v c) i then 1 else 0) = _
  rw [sum_map]
  exact sum_congr rfl fun i hi ↦ by rw [lift_wrong _ _ _ hi]

theorem count_join (v : Fin (n + 1)) (z : Ordered n d) :
    count (GraphLaw.join v z.2.1 z.2.2) = ones (pattern z) := by
  rw [count_set]
  change (∑ i ∈ insert v (z.2.2.1.val.map (skip v)),
    if wrong (GraphLaw.join v z.2.1 z.2.2) i then 1 else 0) = _
  rw [sum_insert (skip_out _ _), root_wrong, sum_map, ones]
  have hh : (∑ i ∈ z.2.2.1.val,
      if wrong (GraphLaw.join v z.2.1 z.2.2) (skip v i) then 1 else 0) =
      ∑ i ∈ z.2.2.1.val, if wrong z.2.2 i then 1 else 0 :=
    sum_congr rfl fun i hi ↦ by rw [join_wrong _ _ _ _ hi]
  rw [hh, ← count_set, count, ← (z.1.trans (enum z.2.2)).sum_comp]
  rfl

/-- A uniformly sampled scope carrying the prescribed exchangeable marks. -/
@[expose] def clause (P : Policy d) (h : d + 1 ≤ n) :
    CoreLaw.Dist (RandomClause n (d + 1)) where
  wt c := (clauseLaw h).wt c * P.mass (count c)
  pos c := mul_nonneg ((clauseLaw h).pos c) (P.pos _)
  total := by
    change (∑ c : RandomClause n (d + 1),
      (Fintype.card (RandomClause n (d + 1)) : ℝ)⁻¹ * P.mass (count c)) = 1
    rw [← mul_sum, Fintype.sum_sigma]
    have hi (u : Scope n (d + 1)) :
        (∑ a, P.mass (count (Sigma.mk u a : RandomClause n (d + 1)))) = 2 ^ (d + 1) := by
      simp only [count_encoding]
      exact ((encoding u).sum_comp (fun s ↦ P.mass (ones s))).trans P.total
    simp only [hi, sum_const, card_univ, card_scope, nsmul_eq_mul]
    rw [card_randomClause, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hc := Nat.choose_pos h
    exact inv_mul_cancel₀ (by positivity)

theorem E_clause (P : Policy d) (h : d + 1 ≤ n) (f : RandomClause n (d + 1) → ℝ) :
    E (clause P h) f = E (clauseLaw h) (fun c ↦ P.mass (count c) * f c) := by
  simp only [clause, E, mul_assoc]

end

end

end Papers.arxiv_2611_05981.BallLimit
