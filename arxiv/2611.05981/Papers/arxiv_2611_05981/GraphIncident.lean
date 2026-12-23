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

public import Papers.arxiv_2611_05981.GraphSolutions
public import Papers.arxiv_2611_05981.CavityAverage

/-!
# The incident and remaining clauses under restoration and relabeling
-/

namespace Papers.arxiv_2611_05981.GraphLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary

open Augmentation

variable {A B : Type} {n k m N d : ℕ}

theorem map_bag (y : Fin m → A) (g : A → B) : (bag y).map g = bag (g ∘ y) := by
  let φ : Multiset A →+ Multiset B :=
    ⟨⟨Multiset.map g, Multiset.map_zero _⟩, Multiset.map_add _⟩
  change φ (bag y) = _
  rw [bag, map_sum, bag]
  exact sum_congr rfl fun i _ ↦ Multiset.map_singleton _ _

theorem prod_bag (y : Fin m → A) (g : A → ℝ) :
    ((bag y).map g).prod = ∏ i, g (y i) := by
  induction m with
  | zero => simp [bag]
  | succ m ih =>
    have he : bag y = {y 0} + bag (y ∘ Fin.succ) := by
      rw [bag, Fin.sum_univ_succ]; rfl
    rw [he, Multiset.map_add, Multiset.prod_add, ih, Fin.prod_univ_succ]
    simp

/-- Add an isolated variable to a formula. -/
@[expose] def promote (v : Fin (n + 1)) (F : Instance n k) := F.map (lift v)

/-- The multiset of clauses through the root. -/
@[expose] def incident (F : Instance n k) (v : Fin n) := F.filter fun c ↦ v ∈ c.1.val

/-- Remove every occurrence through the root, keeping the ambient variable set. -/
@[expose] def rest (F : Instance n k) (v : Fin n) := F.filter fun c ↦ v ∉ c.1.val

theorem incident_promote (F : Instance n k) (v : Fin (n + 1)) (i : Fin n) :
    incident (promote v F) (skip v i) = promote v (incident F i) := by
  rw [incident, promote, Multiset.filter_map, promote, incident]
  exact congrArg (Multiset.map (lift v)) (Multiset.filter_congr fun c _ ↦ lift_mem v c i)

theorem rest_promote (F : Instance n k) (v : Fin (n + 1)) (i : Fin n) :
    rest (promote v F) (skip v i) = promote v (rest F i) := by
  rw [rest, promote, Multiset.filter_map, promote, rest]
  exact congrArg (Multiset.map (lift v))
    (Multiset.filter_congr fun c _ ↦ not_congr (lift_mem v c i))

/-- The added multiset for a given list of incident clauses. -/
@[expose] def added (v : Fin (n + 1)) (x : Fin N → Spoke n d) :=
  bag (fun j ↦ join v (x j).1 (x j).2)

theorem restore_eq (v : Fin (n + 1)) (y : FormulaDraw n (d + 1) m) (x : Fin N → Spoke n d) :
    restore v y x = promote v (bag y) + added v x := by
  rw [promote, map_bag]
  rfl

theorem in_added (v : Fin (n + 1)) (x : Fin N → Spoke n d) :
    ∀ c ∈ added v x, v ∈ c.1.val := by
  rw [added, bag_forall]
  exact fun _ ↦ join_root _ _ _

theorem out_promote (v : Fin (n + 1)) (F : Instance n k) :
    ∀ c ∈ promote v F, v ∉ c.1.val := by
  intro c hc
  obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hc
  exact skip_out v a.1.val

theorem restore_incident (v : Fin (n + 1)) (y : FormulaDraw n (d + 1) m)
    (x : Fin N → Spoke n d) : incident (restore v y x) v = added v x := by
  rw [restore_eq, incident, Multiset.filter_add, Multiset.filter_eq_self.mpr (in_added v x),
    Multiset.filter_eq_nil.mpr (out_promote v _), zero_add]

theorem restore_rest (v : Fin (n + 1)) (y : FormulaDraw n (d + 1) m)
    (x : Fin N → Spoke n d) : rest (restore v y x) v = promote v (bag y) := by
  rw [restore_eq, rest, Multiset.filter_add, Multiset.filter_eq_self.mpr (out_promote v _),
    Multiset.filter_eq_nil.mpr (fun c hc ↦ not_not.mpr (in_added v x c hc)), add_zero]

end

end

end Papers.arxiv_2611_05981.GraphLaw
