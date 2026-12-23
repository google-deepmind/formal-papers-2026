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

public import Papers.arxiv_2611_05981.BallImage
public import Papers.arxiv_2611_05981.OriginalRegularity

/-!
# Rooted marked balls of multisets and tree codes

The arbitrary enumeration of the formula and the order used in a tree code disappear
when we pass to rooted isomorphism classes.
-/

namespace Papers.arxiv_2611_05981.BallLimit

public section

noncomputable section

open Finset GraphLaw Augmentation TreeUpdate PoissonTree ConnectEvents Spread

variable {n m l d r : ℕ}

/-- The rooted marked ball of a multiset of clauses. -/
@[expose] def readBall (r : ℕ) (v : Fin n) (G : Instance n (d + 1)) (x : Assignment n) : Kind :=
  kind (formulaBall (drawFormula (indexed G)) x (fun j ↦ wrong (indexed G j)) r v)

private theorem formula_reindex {F : FormulaDraw n (d + 1) m} {G : FormulaDraw n (d + 1) l}
    (e : Fin m ↪ Fin l) (hs : Function.Surjective e) (he : ∀ i, F i = G (e i))
    (x : Assignment n) (r : ℕ) (v : Fin n) :
    kind (formulaBall (drawFormula F) x (fun i ↦ wrong (F i)) r v) =
      kind (formulaBall (drawFormula G) x (fun i ↦ wrong (G i)) r v) := by
  have hv (i : Fin m) : (drawFormula F i).vars = (drawFormula G (e i)).vars :=
    congrArg (fun c ↦ (drawClause c).vars) (he i)
  have hn : coVariables (drawFormula F) univ = coVariables (drawFormula G) univ := by
    funext a
    ext u
    simp only [coVariables, mem_biUnion, incidentClauses, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, hu⟩
      exact ⟨e i, hv i ▸ hi, hv i ▸ hu⟩
    rintro ⟨j, hj, hu⟩
    obtain ⟨i, rfl⟩ := hs j
    exact ⟨i, (hv i).symm ▸ hj, (hv i).symm ▸ hu⟩
  have hr (i : Fin m) :
      e i ∈ (factorBall (drawFormula G) univ r v).2 ↔
        i ∈ (factorBall (drawFormula F) univ r v).2 := by
    cases r with
    | zero => simp [factorBall]
    | succ r => simp only [factorBall, hn, mem_biUnion, incidentClauses, mem_filter, mem_univ,
        true_and, hv]
  refine kind_of_bijOn (S := (factorBall (drawFormula F) univ r v).1)
    (S' := (factorBall (drawFormula G) univ r v).1)
    (K := (factorBall (drawFormula F) univ r v).2)
    (K' := (factorBall (drawFormula G) univ r v).2)
    (i := fun i u ↦ u ∈ (drawFormula F i).vars) (i' := fun i u ↦ u ∈ (drawFormula G i).vars)
    (b := fun i ↦ wrong (F i)) (b' := fun i ↦ wrong (G i)) (x := x) (x' := x)
    (f := id) (g := e) (root_mem_ball _ r v) (root_mem_ball _ r v) ?_ ?_ rfl
    (fun _ _ ↦ rfl) (fun i _ u _ ↦ by simp only [id_eq, hv])
    (fun i _ u _ _ ↦ by rw [he]; rfl)
  · simp only [factorBall, hn]
    exact Set.bijOn_id _
  refine ⟨fun i hi ↦ (hr i).mpr hi, e.injective.injOn, ?_⟩
  intro j hj
  obtain ⟨i, rfl⟩ := hs j
  exact ⟨i, (hr i).mp hj, rfl⟩

/-- Every enumeration gives the same ball, even with repeated clauses. -/
theorem readBall_bag (r : ℕ) (v : Fin n) (F : FormulaDraw n (d + 1) m) (x : Assignment n) :
    readBall r v (bag F) x = kind (formulaBall (drawFormula F) x (fun j ↦ wrong (F j)) r v) := by
  obtain ⟨e, he⟩ := embedding_of_bag_le (bag_indexed (bag F)).le
  have hs := ((Fintype.bijective_iff_injective_and_card e).mpr
    ⟨e.injective, by simp [bag, Multiset.card_sum]⟩).2
  exact formula_reindex e hs he x r v

/-- The marked ball of a tree code. On malformed codes use a single vertex. -/
@[expose] def seeTree (r : ℕ) (t : Tree d) : Kind := by
  classical
  exact if h : ∃ s : (Node d → Bool) × Sample d (Signs d), code r s.1 s.2 = t then
    kind (treeBall h.choose.1 (flatten d) h.choose.2 r)
  else
    kind (treeBall (fun _ ↦ false) (flatten d) (fun _ ↦ (0, fun _ ↦ (false, fun _ ↦ false))) 0)

/-- Only the code is needed to identify the marked ball of a sample. -/
theorem seeTree_code (r : ℕ) (x : Node d → Bool) (ω : Sample d (Signs d)) :
    seeTree r (code r x ω) = kind (treeBall x (flatten d) ω r) := by
  have h : ∃ s : (Node d → Bool) × Sample d (Signs d), code r s.1 s.2 = code r x ω :=
    ⟨(x, ω), rfl⟩
  rw [seeTree, dite_eq_left h]
  exact code_kind h.choose_spec _

/-- At the root of an exploration chart both observations agree. -/
theorem Chart.read_eq {F : FormulaDraw n (d + 1) m} (c : Chart F univ r) (x : Assignment n) :
    readBall r (c.lab []) (bag F) x = seeTree r (code r (x ∘ c.lab) c.ω) := by
  rw [readBall_bag, seeTree_code, c.kind_eq_tree]

end

end

end Papers.arxiv_2611_05981.BallLimit
