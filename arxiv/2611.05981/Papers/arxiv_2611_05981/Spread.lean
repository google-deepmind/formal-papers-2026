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

public import Papers.arxiv_2611_05981.SpreadStep
public import Papers.arxiv_2611_05981.Stationarity

/-!
# Coupled walks inside the disagreement exploration

Deterministic part of Lemma 7.7(i). One exploration controls every shared sequence
of proposal bits on the prescribed coordinates and every pair of starts agreeing
outside the initial set. The two masks come from the same arbitrary subformula
of the ambient indexed formula.
-/

namespace Papers.arxiv_2611_05981.Spread

public section

open BooleanFunction Finset

variable {n m k : ℕ} {d : FormulaDraw n k m} {J : Finset (Fin m)}
  {I B : Finset (Fin n)} {v : Fin n} {r : ℝ} {z z' x y : Assignment n}

/-- The formula obtained by choosing the indices in `J`, then retaining only
the clauses satisfied by `z`. -/
@[expose] def submask (d : FormulaDraw n k m) (J : Finset (Fin m)) (z : Assignment n) :
    Mask n k m := fun j ↦ if j ∈ J then mask d z j else none

@[simp] theorem submask_univ (d : FormulaDraw n k m) (z : Assignment n) :
    submask d univ z = mask d z := by
  funext j
  simp [submask]

theorem solves_submask_iff :
    SolvesMask (submask d J z) x ↔ Satisfies (drawFormula d)
      (J.filter fun j ↦ (sat (drawFormula d j) z).Nonempty) x := by
  rw [solvesMask_iff]
  constructor
  · intro h j hj
    obtain ⟨hj, hz⟩ := mem_filter.mp hj
    apply h j (d j)
    rw [submask, ite_eq_left hj, mask]
    exact ite_eq_left hz
  · intro h j c hc
    unfold submask mask at hc
    split at hc
    next hj =>
      split at hc
      next hz =>
        obtain rfl := Option.some.inj hc
        exact h j (mem_filter.mpr ⟨hj, hz⟩)
      next => contradiction
    next => contradiction

theorem solves_submask_start (d : FormulaDraw n k m) (J : Finset (Fin m)) (z : Assignment n) :
    SolvesMask (submask d J z) z :=
  solves_submask_iff.mpr fun _ hj ↦ (mem_filter.mp hj).2

private theorem delta_subset_symm (h : delta x y ⊆ I) : delta y x ⊆ I :=
  fun _ hi ↦ h (mem_delta.mpr (mem_delta.mp hi).symm)

private theorem eq_outside (h : delta x y ⊆ I) (hv : v ∉ I) : x v = y v :=
  by_contra fun hn ↦ hv (h (mem_delta.mpr hn))

/-- A clause containing a coordinate outside the neighborhood sees no disagreements. -/
private theorem sat_eq_of_not_near {F : Formula n m} {j : Fin m}
    (hv : v ∉ near F I) (hj : v ∈ (F j).vars) (h : delta x y ⊆ I) :
    sat (F j) x = sat (F j) y := by
  refine filter_congr fun w hw ↦ ?_
  have hw' : w ∉ I := fun hi ↦ hv (mem_union_right _ (mem_biUnion.mpr
    ⟨j, mem_filter.mpr ⟨mem_univ _, w, hi, hw⟩, hj⟩))
  rw [eq_outside h hw']

/-- Outside the neighborhood, every clause forcing this variable in the second
chain is retained and forces it in the first chain too. -/
private theorem flip_transfer (hv : v ∉ near (drawFormula d) I)
    (hz : delta z z' ⊆ I) (hxy : delta x y ⊆ I)
    (hx : SolvesMask (submask d J z) x) (hy : SolvesMask (submask d J z') y)
    (hf : SolvesMask (submask d J z) (flipCoord v x)) :
    SolvesMask (submask d J z') (flipCoord v y) := by
  rw [solves_submask_iff] at hx hy hf ⊢
  rw [satisfies_flip_iff hx] at hf
  rw [satisfies_flip_iff hy]
  intro j hj hforce
  have hmem : v ∈ sat (drawFormula d j) y := hforce.symm ▸ mem_singleton_self v
  have hjv := (mem_sat.mp hmem).1
  obtain ⟨hj, hz'⟩ := mem_filter.mp hj
  apply hf j (mem_filter.mpr ⟨hj, (sat_eq_of_not_near hv hjv hz).symm ▸ hz'⟩)
  exact (sat_eq_of_not_near hv hjv hxy).trans hforce

private theorem step_off_coord (G : Mask n k m) (x : Assignment n)
    (u : Fin n × Bool) (hv : v ≠ u.1) : glauberStep G x u v = x v := by
  unfold glauberStep
  split
  · exact flipCoord_of_ne x hv
  · rfl

private theorem coupled_step (u : Fin n × Bool) (hi : (I.card : ℝ) < r)
    (hz : delta z z' ⊆ I) (hxy : delta x y ⊆ I)
    (hx : SolvesMask (submask d J z) x) (hy : SolvesMask (submask d J z') y) :
    delta (glauberStep (submask d J z) x u) (glauberStep (submask d J z') y u) ⊆
      step (drawFormula d) r I u.1 := by
  intro w hw
  by_cases he : w = u.1
  · subst w
    by_cases hn : u.1 ∈ near (drawFormula d) I
    · rw [step, ite_eq_left ⟨hi, hn⟩]
      exact mem_insert_self _ _
    have heq := eq_outside hxy (show u.1 ∉ I from fun hu ↦ hn (mem_union_left _ hu))
    have hiff := Iff.intro (flip_transfer hn hz hxy hx hy)
      (flip_transfer hn (delta_subset_symm hz) (delta_subset_symm hxy) hy hx)
    apply False.elim
    apply mem_delta.mp hw
    simp only [glauberStep, hiff]
    split <;> simp [heq]
  · apply subset_step _ _ _ _
    apply hxy
    rw [mem_delta, step_off_coord _ _ _ he, step_off_coord _ _ _ he] at hw
    exact mem_delta.mpr hw

private theorem walk_subset (us : List (Fin n × Bool))
    (hi : (((us.map Prod.fst).foldl (step (drawFormula d) r) I).card : ℝ) < r)
    (hz : delta z z' ⊆ I) (hxy : delta x y ⊆ I)
    (hx : SolvesMask (submask d J z) x) (hy : SolvesMask (submask d J z') y) :
    delta (glauberWalk (submask d J z) x us) (glauberWalk (submask d J z') y us) ⊆
      (us.map Prod.fst).foldl (step (drawFormula d) r) I := by
  induction us generalizing I x y with
  | nil => exact hxy
  | cons u us ih =>
    have hlt : (I.card : ℝ) < r := lt_of_le_of_lt
      (Nat.cast_le.mpr (card_le_card (subset_foldl _ _ _ _))) hi
    exact ih hi (hz.trans (subset_step _ _ _ _)) (coupled_step u hlt hz hxy hx hy)
      (glauberStep_solves hx u) (glauberStep_solves hy u)

/-- Lemma 7.7(i), deterministic containment. The hypothesis only depends on the
sequence of chosen variables and the clause scopes. -/
theorem coupled_subset {us : List (Fin n × Bool)}
    (hi : (((us.map Prod.fst).foldl (step (drawFormula d) r) B).card : ℝ) < r)
    (J : Finset (Fin m)) (hz : delta z z' ⊆ B) :
    delta (glauberWalk (submask d J z) z us) (glauberWalk (submask d J z') z' us) ⊆
      (us.map Prod.fst).foldl (step (drawFormula d) r) B :=
  walk_subset us hi hz hz (solves_submask_start _ _ _) (solves_submask_start _ _ _)

/-- Lemma 7.7(i), uniform distance conclusion before taking probabilities. -/
theorem coupled_distance {us : List (Fin n × Bool)}
    (hi : (((us.map Prod.fst).foldl (step (drawFormula d) r) B).card : ℝ) < r)
    (J : Finset (Fin m)) (hz : delta z z' ⊆ B) :
    (hammingDist (glauberWalk (submask d J z) z us)
      (glauberWalk (submask d J z') z' us) : ℝ) < r := by
  rw [← card_delta]
  exact lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card (coupled_subset hi J hz))) hi

end

end Papers.arxiv_2611_05981.Spread
