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

public import Papers.arxiv_2611_05981.GraphIncident

/-!
# The reference clause product on a multiset of signed clauses
-/

namespace Papers.arxiv_2611_05981.GraphLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary

variable {n k d m N : ℕ}

/-- One clause factor evaluated at the child probabilities. -/
@[expose] def multiplier (q : Fin n → ℝ) (v : Fin n) (b : Bool) (c : RandomClause n k) :=
  if wrong c v = b then 1 - ∏ i ∈ c.1.val.erase v, signed (q i) (wrong c i) else 1

theorem multiplier_lift (v : Fin (n + 1)) (c : RandomClause n k) (i : Fin n)
    (hi : i ∈ c.1.val) (q : Fin (n + 1) → ℝ) (b : Bool) :
    multiplier q (skip v i) b (lift v c) = multiplier (q ∘ skip v) i b c := by
  rw [multiplier, multiplier, lift_wrong v c i hi]
  have he : (lift v c).1.val.erase (skip v i) = (c.1.val.erase i).map (skip v) :=
    (Finset.map_erase _ _ _).symm
  rw [he, prod_map]
  split
  · exact congrArg (fun z : ℝ ↦ 1 - z) (prod_congr rfl fun j hj ↦ by
      rw [lift_wrong v c j (mem_erase.mp hj).2]; rfl)
  rfl

theorem multiplier_join (v : Fin (n + 1)) (x : Ordered n d)
    (q : Fin (n + 1) → ℝ) (b : Bool) :
    multiplier q v b (join v x.2.1 x.2.2) =
      factor b (fun i ↦ q (skip v (order x i))) (pattern x) := by
  have he : (join v x.2.1 x.2.2).1.val.erase v = x.2.2.1.val.map (skip v) :=
    erase_insert (skip_out v _)
  rw [multiplier, factor, root_wrong, he, prod_map]
  change (if x.2.1 = b then _ else _) = if x.2.1 = b then _ else _
  split
  · apply congrArg (fun z : ℝ ↦ 1 - z)
    symm
    refine prod_bij (fun i _ ↦ order x i) (fun i _ ↦ order_mem x i)
      (fun _ _ _ _ h ↦ order_inj x h) ?_ ?_
    · intro i hi
      obtain ⟨j, rfl⟩ := (order_range x i).mp hi
      exact ⟨j, mem_univ _, rfl⟩
    intro i _
    rw [join_wrong _ _ _ _ (order_mem x i)]
    rfl
  rfl

/-- Likelihood for the root value given reference marginals on the deleted instance. -/
@[expose] def likelihood (F : Instance n k) (q : Fin n → ℝ) (v : Fin n) (b : Bool) :=
  ((incident F v).map (multiplier q v b)).prod

theorem likelihood_promote (v : Fin (n + 1)) (F : Instance n k)
    (q : Fin (n + 1) → ℝ) (i : Fin n) (b : Bool) :
    likelihood (promote v F) q (skip v i) b = likelihood F (q ∘ skip v) i b := by
  rw [likelihood, incident_promote, promote, Multiset.map_map, likelihood]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun c hc ↦ ?_)
  exact multiplier_lift v c i (Multiset.mem_filter.mp hc).2 q b

theorem likelihood_restore (v : Fin (n + 1)) (y : FormulaDraw n (d + 1) m)
    (x : Fin N → Ordered n d) (q : Fin (n + 1) → ℝ) (b : Bool) :
    likelihood (restore v y (Prod.snd ∘ x)) q v b =
      weight b (matrix (q ∘ skip v) (partners x)) (pattern ∘ x) := by
  rw [likelihood, restore_incident, added, prod_bag, weight]
  refine prod_congr rfl fun j _ ↦ ?_
  change multiplier q v b (join v (x j).2.1 (x j).2.2) = _
  rw [multiplier_join]
  refine congrArg (fun p ↦ factor b p (pattern (x j))) ?_
  funext i
  rw [matrix, rows_apply, Function.comp_apply, partners_at]
  rfl

end

end

end Papers.arxiv_2611_05981.GraphLaw
