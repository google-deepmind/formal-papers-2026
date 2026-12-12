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

public import Papers.arxiv_2611_05981.ForcingTree
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Bounded-degree ball sensitivity

Definition 2.1 and Lemma 2.7. A variable step crosses two incidences of one clause.
The pair of variable and clause sets specifies the induced ball completely, including
all fixed marks, because the ambient indexed formula is held fixed while a clause
occurrence is activated or deactivated.
-/

namespace Papers.arxiv_2611_05981

public section

open Finset

variable {n m k r D : ℕ} {F : Formula n m} {I J : Finset (Fin m)} {u v : Fin n}

/-- Active clauses incident with a variable. -/
@[expose] def incidentClauses (F : Formula n m) (I : Finset (Fin m)) (v : Fin n) : Finset (Fin m) :=
  I.filter fun j ↦ v ∈ (F j).vars

/-- All variables reachable by one variable-to-clause-to-variable step. -/
@[expose] def coVariables (F : Formula n m) (I : Finset (Fin m)) (v : Fin n) : Finset (Fin n) :=
  (incidentClauses F I v).biUnion fun j ↦ (F j).vars

/-- Sharing a clause is symmetric in the two variables. -/
theorem coVariables_symm (h : u ∈ coVariables F I v) : v ∈ coVariables F I u := by
  obtain ⟨j, hj, hu⟩ := mem_biUnion.mp h
  obtain ⟨hi, hv⟩ := mem_filter.mp hj
  exact mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨hi, hu⟩, hv⟩

/-- Close a root under at most `r` steps in a variable neighborhood system. -/
@[expose] def variableBall (N : Fin n → Finset (Fin n)) : ℕ → Fin n → Finset (Fin n)
  | 0, v => {v}
  | r + 1, v => insert v ((N v).biUnion (variableBall N r))

/-- The root belongs to every ball about it. -/
theorem root_mem_ball (N : Fin n → Finset (Fin n)) (r : ℕ) (v : Fin n) :
    v ∈ variableBall N r v := by
  cases r <;> simp [variableBall]

private theorem ball_step {N : Fin n → Finset (Fin n)} (h : u ∈ N v) :
    variableBall N r u ⊆ variableBall N (r + 1) v := by
  rw [variableBall]
  exact fun _ hw ↦ mem_insert_of_mem (mem_biUnion.mpr ⟨u, h, hw⟩)

/-- One further step from a variable in the ball increases the radius by at most one. -/
theorem ball_extend {N : Fin n → Finset (Fin n)} {w : Fin n}
    (h : u ∈ variableBall N r v) (hw : w ∈ N u) : w ∈ variableBall N (r + 1) v := by
  induction r generalizing v with
  | zero =>
    rw [variableBall, mem_singleton] at h
    subst v
    exact ball_step hw (root_mem_ball _ _ _)
  | succ r ih =>
    rw [variableBall, mem_insert] at h
    rcases h with rfl | h
    · exact ball_step hw (root_mem_ball _ _ _)
    · obtain ⟨z, hz, hu⟩ := mem_biUnion.mp h
      exact ball_step hz (ih hu)

private theorem ball_mono (N : Fin n → Finset (Fin n)) (r : ℕ) (v : Fin n) :
    variableBall N r v ⊆ variableBall N (r + 1) v := by
  induction r generalizing v with
  | zero =>
    rw [variableBall]
    exact singleton_subset_iff.mpr (root_mem_ball _ _ _)
  | succ r ih =>
    intro w hw
    rw [variableBall, mem_insert] at hw
    rcases hw with rfl | hw
    · exact root_mem_ball _ _ _
    · obtain ⟨z, hz, hw⟩ := mem_biUnion.mp hw
      exact ball_step hz (ih z hw)

/-- The ball depends only on the neighborhoods of its own vertices. -/
theorem ball_congr {N N' : Fin n → Finset (Fin n)}
    (h : ∀ u ∈ variableBall N r v, N u = N' u) :
    variableBall N r v = variableBall N' r v := by
  induction r generalizing v with
  | zero => rfl
  | succ r ih =>
    rw [variableBall, variableBall]
    exact congrArg (insert v) (biUnion_congr (h v (root_mem_ball _ _ _))
      fun _ hu ↦ ih fun u h' ↦ h u (ball_step hu h'))

/-- The paper's geometric bound, summed through exponent `r + 1`. -/
@[expose] def ballBound (k D r : ℕ) : ℕ := ∑ i ∈ range (r + 2), (k * D) ^ i

/-- A uniform bound on the step size gives a geometric bound on the ball size. -/
theorem ball_card_le {N : Fin n → Finset (Fin n)}
    (hN : ∀ v, (N v).card ≤ k * D) (v : Fin n) (r : ℕ) :
    (variableBall N r v).card ≤ ballBound k D r := by
  induction r generalizing v with
  | zero =>
    rw [variableBall, card_singleton, ballBound, sum_range_succ']
    simp
  | succ r ih =>
    have hb : ballBound k D (r + 1) = k * D * ballBound k D r + 1 := by
      unfold ballBound
      rw [sum_range_succ', mul_sum]
      simp only [pow_succ', pow_zero]
    rw [variableBall, hb]
    exact (card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_biUnion_le_card_mul _ _ _ (fun u _ ↦ ih u)).trans
        (Nat.mul_le_mul_right _ (hN v))) _)

/-- The variable and clause vertices at factor-graph distance at most `2r`.
A clause belongs if it is incident to a variable of depth strictly below `r`. -/
@[expose] def factorBall (F : Formula n m) (I : Finset (Fin m)) (r : ℕ) (v : Fin n) :
    Finset (Fin n) × Finset (Fin m) :=
  (variableBall (coVariables F I) r v,
   match r with
   | 0 => ∅
   | l + 1 => (variableBall (coVariables F I) l v).biUnion (incidentClauses F I))

/-- The ball is connected by construction. Acyclicity ignores the isolated vertices
left outside the restricted factor graph. Degrees are taken in the whole subformula. -/
@[expose] def LocallyTreeStructured (F : Formula n m) (I : Finset (Fin m)) (r D : ℕ) (v : Fin n) :
    Prop :=
  let B := factorBall F I r v
  (restrictedFactorGraph F B.2 B.1).leviGraph.IsAcyclic ∧
    ∀ u ∈ B.1, (incidentClauses F I u).card ≤ D

open scoped Classical in
/-- The marked ball used in Lemma 2.7, empty at roots failing either condition. -/
@[expose] noncomputable def truncatedBall (F : Formula n m) (I : Finset (Fin m))
    (r D : ℕ) (v : Fin n) : Finset (Fin n) × Finset (Fin m) :=
  if LocallyTreeStructured F I r D v then factorBall F I r v else (∅, ∅)

/-- Stop expanding whenever the current variable has degree greater than `D`. -/
@[expose] def boundedStep (F : Formula n m) (I : Finset (Fin m)) (D : ℕ) (v : Fin n) :
    Finset (Fin n) :=
  if (incidentClauses F I v).card ≤ D then coVariables F I v else ∅

/-- The truncated exploration has at most `k * D` choices at every step. -/
theorem boundedStep_card (hk : ∀ j, (F j).vars.card ≤ k) (I : Finset (Fin m))
    (D : ℕ) (v : Fin n) : (boundedStep F I D v).card ≤ k * D := by
  unfold boundedStep
  split
  · rename_i hv
    rw [Nat.mul_comm]
    exact (card_biUnion_le_card_mul _ _ k fun j _ ↦ hk j).trans (Nat.mul_le_mul_right k hv)
  · simp

private theorem bounded_reverse
    (hdeg : ∀ w ∈ variableBall (coVariables F I) r v, (incidentClauses F I w).card ≤ D)
    (h : u ∈ variableBall (coVariables F I) r v) :
    v ∈ variableBall (boundedStep F I D) r u := by
  induction r generalizing v with
  | zero =>
    rw [variableBall, mem_singleton] at h
    subst v
    exact root_mem_ball _ _ _
  | succ r ih =>
    rw [variableBall, mem_insert] at h
    rcases h with rfl | h
    · exact root_mem_ball _ _ _
    obtain ⟨z, hz, hu⟩ := mem_biUnion.mp h
    have hs := ball_step (r := r) hz
    apply ball_extend (ih (fun w hw ↦ hdeg w (hs hw)) hu)
    rw [boundedStep, ite_eq_left (hdeg z (hs (root_mem_ball _ _ _)))]
    exact coVariables_symm hz

/-- The first cardinality estimate in Lemma 2.7. -/
theorem truncatedBall_card (hk : ∀ j, (F j).vars.card ≤ k)
    (I : Finset (Fin m)) (r D : ℕ) (v : Fin n) :
    (truncatedBall F I r D v).1.card ≤ ballBound k D r := by
  unfold truncatedBall
  split
  · rename_i h
    have heq : variableBall (coVariables F I) r v = variableBall (boundedStep F I D) r v :=
      ball_congr fun w hw ↦ (ite_eq_left (h.2 w hw)).symm
    change (variableBall (coVariables F I) r v).card ≤ _
    rw [heq]
    exact ball_card_le (boundedStep_card hk I D) v r
  · exact Nat.zero_le _

/-- Roots whose truncated balls contain the given variable. -/
@[expose] noncomputable def coveringRoots (F : Formula n m) (I : Finset (Fin m)) (r D : ℕ)
    (u : Fin n) : Finset (Fin n) :=
  univ.filter fun v ↦ u ∈ (truncatedBall F I r D v).1

/-- The second cardinality estimate in Lemma 2.7, counting paths in reverse. -/
theorem coveringRoots_card (hk : ∀ j, (F j).vars.card ≤ k)
    (I : Finset (Fin m)) (r D : ℕ) (u : Fin n) :
    (coveringRoots F I r D u).card ≤ ballBound k D r := by
  apply le_trans _ (ball_card_le (boundedStep_card hk I D) u r)
  apply card_le_card
  intro v hv
  have h := (mem_filter.mp hv).2
  unfold truncatedBall at h
  split at h
  · rename_i ht
    exact bounded_reverse ht.2 h
  · exact (notMem_empty u h).elim

private theorem factorBall_congr
    (h : ∀ u ∈ (factorBall F I r v).1, incidentClauses F I u = incidentClauses F J u) :
    factorBall F I r v = factorBall F J r v := by
  have hN (u : Fin n) (hu : u ∈ variableBall (coVariables F I) r v) :
      coVariables F I u = coVariables F J u := by
    rw [coVariables, coVariables, h u hu]
  apply Prod.ext (ball_congr hN)
  cases r with
  | zero => rfl
  | succ r =>
    have hsub := ball_mono (coVariables F I) r v
    exact biUnion_congr (ball_congr fun u hu ↦ hN u (hsub hu))
      fun u hu ↦ h u (hsub hu)

private theorem truncatedBall_congr
    (h : ∀ u ∈ (factorBall F I r v).1, incidentClauses F I u = incidentClauses F J u) :
    truncatedBall F I r D v = truncatedBall F J r D v := by
  classical
  have heq := factorBall_congr h
  have hiff : LocallyTreeStructured F I r D v ↔ LocallyTreeStructured F J r D v := by
    unfold LocallyTreeStructured
    rw [← heq]
    exact and_congr_right fun _ ↦ forall_congr' fun u ↦ forall_congr' fun hu ↦ by rw [h u hu]
  unfold truncatedBall
  exact if_congr hiff heq rfl

/-- If the local incidence lists agree throughout any nonempty truncated ball,
the entire marked ball is unchanged. It suffices to test both truncated balls. -/
private theorem truncatedBall_eq_of_agree
    (h : ∀ u ∈ (truncatedBall F I r D v).1, incidentClauses F I u = incidentClauses F J u)
    (h' : ∀ u ∈ (truncatedBall F J r D v).1, incidentClauses F I u = incidentClauses F J u) :
    truncatedBall F I r D v = truncatedBall F J r D v := by
  by_cases hi : LocallyTreeStructured F I r D v
  · unfold truncatedBall at h
    rw [ite_eq_left hi] at h
    exact truncatedBall_congr h
  by_cases hj : LocallyTreeStructured F J r D v
  · unfold truncatedBall at h'
    rw [ite_eq_left hj] at h'
    exact (truncatedBall_congr fun u hu ↦ (h' u hu).symm).symm
  simp [truncatedBall, hi, hj]

/-- The roots with a different marked ball in the two subformulas. -/
noncomputable def changedRoots (F : Formula n m) (I J : Finset (Fin m)) (r D : ℕ) :
    Finset (Fin n) :=
  univ.filter fun v ↦ truncatedBall F I r D v ≠ truncatedBall F J r D v

/-- Lemma 2.7 for either insertion or deletion. Clause occurrence indicators may
differ at index `c` only. The two cases use the same ambient formula and marks. -/
theorem ballSensitivity (hk : ∀ j, (F j).vars.card ≤ k)
    (c : Fin m) (he : ∀ j, j ≠ c → (j ∈ I ↔ j ∈ J)) (r D : ℕ) :
    (changedRoots F I J r D).card ≤ 2 * k * ballBound k D r := by
  let affected (u : Fin n) := coveringRoots F I r D u ∪ coveringRoots F J r D u
  have hc (u : Fin n) (_ : u ∈ (F c).vars) : (affected u).card ≤ 2 * ballBound k D r := by
    rw [two_mul]
    exact (card_union_le _ _).trans
      (Nat.add_le_add (coveringRoots_card hk I r D u) (coveringRoots_card hk J r D u))
  have hsub : changedRoots F I J r D ⊆ (F c).vars.biUnion affected := by
    intro v hv
    by_contra hno
    apply (mem_filter.mp hv).2
    have same (u : Fin n) (hu : v ∈ affected u) :
        incidentClauses F I u = incidentClauses F J u := by
      ext j
      rw [incidentClauses, incidentClauses, mem_filter, mem_filter]
      by_cases hj : j = c
      · subst j
        have hn : u ∉ (F c).vars := fun h ↦ hno (mem_biUnion.mpr ⟨u, h, hu⟩)
        simp [hn]
      · rw [he j hj]
    apply truncatedBall_eq_of_agree
    · exact fun u hu ↦ same u (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hu⟩))
    · exact fun u hu ↦ same u (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hu⟩))
  calc
    _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_biUnion_le_card_mul _ _ _ hc
    _ ≤ k * (2 * ballBound k D r) := Nat.mul_le_mul_right _ (hk c)
    _ = _ := by rw [Nat.mul_left_comm, Nat.mul_assoc]

/-- Bounded observables of marked balls. The observable can depend on the root.
Fixed marks may be read from the common ambient variable and clause indices. -/
theorem ballSensitivity_sum (hk : ∀ j, (F j).vars.card ≤ k)
    (c : Fin m) (he : ∀ j, j ≠ c → (j ∈ I ↔ j ∈ J)) (r D : ℕ)
    (f : Fin n → (Finset (Fin n) × Finset (Fin m)) → ℝ)
    (hf : ∀ v B, f v B ∈ Set.Icc (0 : ℝ) 1) :
    |(∑ v, f v (truncatedBall F I r D v)) - ∑ v, f v (truncatedBall F J r D v)| ≤
      ((2 * k * ballBound k D r : ℕ) : ℝ) := by
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ v, if v ∈ changedRoots F I J r D then (1 : ℝ) else 0 := by
      refine sum_le_sum fun v _ ↦ ?_
      split
      · have ha := hf v (truncatedBall F I r D v)
        have hb := hf v (truncatedBall F J r D v)
        exact abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩
      · rename_i hn
        have heq : truncatedBall F I r D v = truncatedBall F J r D v :=
          of_not_not fun h ↦ hn (mem_filter.mpr ⟨mem_univ _, h⟩)
        simp [heq]
    _ = ((changedRoots F I J r D).card : ℝ) := by rw [sum_boole]; simp
    _ ≤ _ := Nat.cast_le.mpr (ballSensitivity hk c he r D)

/-- A binary clause joins two isolated roots. Both truncated balls become the full
two-variable neighborhood. The indicator for seeing the clause changes at both roots. -/
theorem ballSensitivity_witness :
    ∃ (F : Formula 2 1) (f : Fin 2 → (Finset (Fin 2) × Finset (Fin 1)) → ℝ),
      (∀ j, (F j).vars.card = 2) ∧
      (∀ v, LocallyTreeStructured F univ 1 1 v) ∧
      (∀ v, (truncatedBall F univ 1 1 v).1.card = 2) ∧
      (∀ u, (coveringRoots F univ 1 1 u).card = 2) ∧
      (changedRoots F ∅ univ 1 1).card = 2 ∧
      (∀ v B, f v B ∈ Set.Icc (0 : ℝ) 1) ∧
      (∑ v, f v (truncatedBall F univ 1 1 v)) - ∑ v, f v (truncatedBall F ∅ 1 1 v) = 2 := by
  let F : Formula 2 1 := fun _ ↦ ⟨univ, fun _ ↦ true⟩
  let f : Fin 2 → (Finset (Fin 2) × Finset (Fin 1)) → ℝ :=
    fun _ B ↦ if 0 ∈ B.2 then 1 else 0
  have ht (I : Finset (Fin 1)) (v : Fin 2) : LocallyTreeStructured F I 1 1 v := by
    constructor
    · apply (SimpleGraph.isAcyclic_starGraph (Sum.inr (0 : Fin 1) : Fin 2 ⊕ Fin 1)).anti
      intro a b hab
      apply SimpleGraph.starGraph_adj.mpr
      refine ⟨hab.ne, ?_⟩
      cases a <;> cases b
      · simp at hab
      · exact Or.inr (congrArg Sum.inr (Subsingleton.elim _ _))
      · exact Or.inl (congrArg Sum.inr (Subsingleton.elim _ _))
      · simp at hab
    · intro u _
      simpa using card_le_univ (incidentClauses F I u)
  have hone (v : Fin 2) : truncatedBall F univ 1 1 v = (univ, univ) := by
    classical
    rw [truncatedBall, ite_eq_left (ht _ _)]
    ext <;> simp [factorBall, variableBall, coVariables, incidentClauses, F]
  have hzero (v : Fin 2) : truncatedBall F ∅ 1 1 v = ({v}, ∅) := by
    classical
    rw [truncatedBall, ite_eq_left (ht _ _)]
    ext <;> simp [factorBall, variableBall, coVariables, incidentClauses]
  refine ⟨F, f, fun j ↦ by simp [F], ht univ, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    rw [hone]
    exact card_fin _
  · intro u
    simp only [coveringRoots, hone]
    simp
  · simp only [changedRoots, hzero, hone]
    simp
  · intro v B
    unfold f
    split <;> norm_num
  · simp only [f, hzero, hone]
    norm_num


/-- Every variable of the ball is connected to its root within the induced graph.
The statement allows a larger restriction so that it can be applied recursively
after traversing a clause. -/
theorem factorBall_variable_walk {A : Finset (Fin n)}
    (ha : (factorBall F I r v).1 ⊆ A) (hj : (factorBall F I r v).2 ⊆ J)
    (hu : u ∈ (factorBall F I r v).1) :
    ∃ p : (restrictedFactorGraph F J A).leviGraph.Walk (.inl v) (.inl u),
      p.length ≤ 2 * r := by
  induction r generalizing v with
  | zero =>
    have he : u = v := mem_singleton.mp hu
    subst u
    exact ⟨.nil, Nat.zero_le _⟩
  | succ r ih =>
    change u ∈ variableBall (coVariables F I) (r + 1) v at hu
    rw [variableBall, mem_insert] at hu
    rcases hu with rfl | hu
    · exact ⟨.nil, Nat.zero_le _⟩
    obtain ⟨z, hz, hu⟩ := mem_biUnion.mp hu
    have hsub : (factorBall F I r z).1 ⊆ A := (ball_step hz).trans ha
    have hsub' : (factorBall F I r z).2 ⊆ J := by
      cases r with
      | zero => exact empty_subset _
      | succ l =>
        intro i hi
        obtain ⟨w, hw, hwi⟩ := mem_biUnion.mp hi
        exact hj (mem_biUnion.mpr ⟨w, ball_step hz hw, hwi⟩)
    obtain ⟨p, hp⟩ := ih hsub hsub' hu
    obtain ⟨j, hinc, hzj⟩ := mem_biUnion.mp hz
    have hjJ : j ∈ J := hj (mem_biUnion.mpr ⟨v, root_mem_ball _ _ _, hinc⟩)
    have hvA : v ∈ A := ha (root_mem_ball _ _ _)
    have hzA : z ∈ A := hsub (root_mem_ball _ _ _)
    have hvj := (mem_filter.mp hinc).2
    refine ⟨.cons (restrictedFactorGraph_adj.mpr ⟨hjJ, hvj, hvA⟩)
      (.cons (restrictedFactorGraph_adj.mpr ⟨hjJ, hzj, hzA⟩).symm p), ?_⟩
    rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons]
    omega

/-- Each included clause likewise has a walk to the root of length at most
`2r`, entirely inside the restriction. -/
theorem factorBall_clause_walk {A : Finset (Fin n)} {j : Fin m}
    (ha : (factorBall F I r v).1 ⊆ A) (hj : (factorBall F I r v).2 ⊆ J)
    (hc : j ∈ (factorBall F I r v).2) :
    ∃ p : (restrictedFactorGraph F J A).leviGraph.Walk (.inl v) (.inr j),
      p.length ≤ 2 * r := by
  cases r with
  | zero => exact (notMem_empty j hc).elim
  | succ r =>
    obtain ⟨u, hu, hinc⟩ := mem_biUnion.mp hc
    have hsub : (factorBall F I r v).1 ⊆ A := (ball_mono _ _ _).trans ha
    have hsub' : (factorBall F I r v).2 ⊆ J := by
      cases r with
      | zero => exact empty_subset _
      | succ l =>
        intro i hi
        obtain ⟨w, hw, hwi⟩ := mem_biUnion.mp hi
        exact hj (mem_biUnion.mpr ⟨w, ball_mono _ _ _ hw, hwi⟩)
    obtain ⟨p, hp⟩ := factorBall_variable_walk hsub hsub' hu
    refine ⟨p.concat (restrictedFactorGraph_adj.mpr
      ⟨hj hc, (mem_filter.mp hinc).2, hsub hu⟩), ?_⟩
    rw [SimpleGraph.Walk.length_concat]
    omega


/-- Conversely, no vertex reached within `2r` factor-graph steps is omitted.
Together with the two walk constructions this identifies the recursively computed
vertex sets with the entire metric ball of Definition 2.1. -/
theorem factorBall_complete {e : Fin n ⊕ Fin m}
    (p : (restrictedFactorGraph F I univ).leviGraph.Walk (.inl v) e)
    (hp : p.length ≤ 2 * r) :
    match e with
    | .inl u => u ∈ (factorBall F I r v).1
    | .inr j => j ∈ (factorBall F I r v).2 := by
  induction r generalizing v e with
  | zero =>
    cases p with
    | nil => exact mem_singleton_self _
    | cons _ _ => simp at hp
  | succ r ih =>
    cases p with
    | nil => exact root_mem_ball _ _ _
    | @cons _ a _ ha p =>
      cases a with
      | inl _ => simp at ha
      | inr j =>
        obtain ⟨hj, hv, _⟩ := restrictedFactorGraph_adj.mp ha
        have hi : j ∈ incidentClauses F I v := mem_filter.mpr ⟨hj, hv⟩
        cases p with
        | nil => exact mem_biUnion.mpr ⟨v, root_mem_ball _ _ _, hi⟩
        | @cons _ z _ hz p =>
          cases z with
          | inr _ => simp at hz
          | inl w =>
            have hw : w ∈ coVariables F I v :=
              mem_biUnion.mpr ⟨j, hi, (restrictedFactorGraph_adj.mp hz.symm).2.1⟩
            rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons] at hp
            have h := ih p (by omega)
            cases e with
            | inl _ => exact ball_step hw h
            | inr i =>
              cases r with
              | zero => exact (notMem_empty i h).elim
              | succ l =>
                obtain ⟨u, hu, hui⟩ := mem_biUnion.mp h
                exact mem_biUnion.mpr ⟨u, ball_step hw hu, hui⟩


/-- Only active clauses can be reached in the factor ball. -/
theorem factorBall_clauses_subset : (factorBall F I r v).2 ⊆ I := by
  cases r with
  | zero => exact empty_subset _
  | succ r =>
    intro j hj
    obtain ⟨_, _, h⟩ := mem_biUnion.mp hj
    exact (mem_filter.mp h).1

/-- Definition 2.1 for variables, stated directly in terms of factor-graph walks. -/
theorem mem_factorBall_variables :
    u ∈ (factorBall F I r v).1 ↔
      ∃ p : (restrictedFactorGraph F I univ).leviGraph.Walk (.inl v) (.inl u),
        p.length ≤ 2 * r := by
  constructor
  · exact factorBall_variable_walk (subset_univ _) factorBall_clauses_subset
  · rintro ⟨p, hp⟩
    exact factorBall_complete p hp

/-- Definition 2.1 for clause occurrences, retaining the original indices. -/
theorem mem_factorBall_clauses {j : Fin m} :
    j ∈ (factorBall F I r v).2 ↔
      ∃ p : (restrictedFactorGraph F I univ).leviGraph.Walk (.inl v) (.inr j),
        p.length ≤ 2 * r := by
  constructor
  · exact factorBall_clause_walk (subset_univ _) factorBall_clauses_subset
  · rintro ⟨p, hp⟩
    exact factorBall_complete p hp

end

end Papers.arxiv_2611_05981
