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

public import Papers.arxiv_2611_05981.BallWitness

/-!
# The image of a labelled tree in the formula

An exploration chart accounts for every clause at each interior vertex. Thus no walk of
at most the allowed depth can leave its image. Conversely each address is reached by
following the path from the root. The same correspondence on clause occurrences preserves
all incidence marks.
-/

namespace Papers.arxiv_2611_05981.BallLimit.Chart

public section

noncomputable section

open Finset GraphLaw Augmentation TreeUpdate PoissonTree

variable {n m d r : ℕ} {F : FormulaDraw n (d + 1) m} (c : Chart F univ r)

/-- Every address has its label within the indicated variable distance of the root. -/
theorem lab_mem {a : Node d} (ha : a ∈ ball c.ω r) {k : ℕ} (hk : a.length ≤ k) :
    c.lab a ∈ variableBall (coVariables (drawFormula F) univ) k (c.lab []) := by
  induction a generalizing k with
  | nil => exact root_mem_ball _ _ _
  | cons p a ih =>
    obtain ⟨j, i⟩ := p
    obtain ⟨hg, hr⟩ := mem_ball.mp ha
    obtain ⟨hp, hj⟩ := mem_generation.mp hg
    have hb : a ∈ ball c.ω r := mem_ball.mpr ⟨hp, (Nat.le_succ _).trans hr⟩
    let t : ↥(clauses c.ω r) := ⟨(a, j), mem_clauses.mpr ⟨hb, hr, hj⟩⟩
    cases k with
    | zero => exact absurd hk (Nat.not_succ_le_zero _)
    | succ k =>
      apply ball_extend (ih hb (Nat.le_of_succ_le_succ hk))
      refine mem_biUnion.mpr ⟨c.row t, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · exact (c.incidence t _).mpr ⟨0, rfl⟩
      · exact (c.incidence t _).mpr ⟨i.succ, rfl⟩

private theorem scope_depth (a : Node d) (j : ℕ) (i : Fin (d + 1)) :
    a.length ≤ (scope a j i).length ∧ (scope a j i).length ≤ a.length + 1 := by
  cases i using Fin.cases <;> simp [scope]

/-- A step from a vertex in the interior leads to an address at most one level deeper. -/
theorem neighbor {a : Node d} (ha : a ∈ ball c.ω r) (hr : a.length < r)
    {u : Fin n} (hu : u ∈ coVariables (drawFormula F) univ (c.lab a)) :
    ∃ b ∈ ball c.ω r, b.length ≤ a.length + 1 ∧ c.lab b = u := by
  obtain ⟨j, hj, hu⟩ := mem_biUnion.mp hu
  obtain ⟨t, rfl⟩ := c.closed a ha hr j (mem_univ _) (mem_filter.mp hj).2
  obtain ⟨i, hi⟩ := (c.incidence t _).mp (mem_filter.mp hj).2
  obtain ⟨l, hl⟩ := (c.incidence t _).mp hu
  have he := c.inj (scope_subset t.property i) ha hi
  refine ⟨_, scope_subset t.property l, ?_, hl⟩
  rw [← he]
  exact (scope_depth _ _ _).2.trans (Nat.succ_le_succ (scope_depth _ _ _).1)

private theorem follow {a : Node d} (ha : a ∈ ball c.ω r) {k : ℕ} (hk : a.length + k ≤ r)
    {u : Fin n} (hu : u ∈ variableBall (coVariables (drawFormula F) univ) k (c.lab a)) :
    ∃ b ∈ ball c.ω r, b.length ≤ a.length + k ∧ c.lab b = u := by
  induction k generalizing a with
  | zero =>
    rw [variableBall, mem_singleton] at hu
    exact ⟨a, ha, le_rfl, hu.symm⟩
  | succ k ih =>
    rw [variableBall, mem_insert] at hu
    rcases hu with h | hu
    · exact ⟨a, ha, Nat.le_add_right _ _, h.symm⟩
    obtain ⟨w, hw, hu⟩ := mem_biUnion.mp hu
    obtain ⟨b, hb, ht, rfl⟩ := c.neighbor ha (by omega) hw
    obtain ⟨t, hm, hl, he⟩ := ih hb (by omega) hu
    exact ⟨t, hm, by omega, he⟩

/-- Through the given radius, the image of the truncation is exactly the variable ball. -/
theorem mem_variables {k : ℕ} (hk : k ≤ r) (u : Fin n) :
    u ∈ variableBall (coVariables (drawFormula F) univ) k (c.lab []) ↔
      ∃ a ∈ ball c.ω r, a.length ≤ k ∧ c.lab a = u := by
  constructor
  · intro hu
    simpa using c.follow (nil_ball c.ω r) (k := k) (by simpa using hk) hu
  rintro ⟨a, ha, hl, rfl⟩
  exact c.lab_mem ha hl

/-- The clause vertices of the factor ball are exactly the named occurrences. -/
theorem rows (j : Fin m) :
    j ∈ (factorBall (drawFormula F) univ r (c.lab [])).2 ↔ ∃ t, c.row t = j := by
  cases r with
  | zero =>
    constructor
    · exact fun h ↦ (notMem_empty _ h).elim
    rintro ⟨⟨⟨a, l⟩, h⟩, _⟩
    exact (Nat.not_lt_zero a.length (mem_clauses.mp h).2.1).elim
  | succ r =>
    constructor
    · intro hj
      obtain ⟨u, hu, hj⟩ := mem_biUnion.mp hj
      obtain ⟨a, ha, hl, rfl⟩ := (c.mem_variables (Nat.le_succ r) u).mp hu
      exact c.closed a ha (Nat.succ_le_succ hl) j (mem_univ _) (mem_filter.mp hj).2
    rintro ⟨t, rfl⟩
    obtain ⟨ha, hl, _⟩ := mem_clauses.mp t.property
    exact mem_biUnion.mpr ⟨_, c.lab_mem ha (Nat.le_of_succ_le_succ hl),
      mem_filter.mpr ⟨mem_univ _, (c.incidence t _).mpr ⟨0, rfl⟩⟩⟩

private theorem var_bij :
    Set.BijOn c.lab (ball c.ω r) (factorBall (drawFormula F) univ r (c.lab [])).1 := by
  refine ⟨fun a ha ↦ c.lab_mem ha (mem_ball.mp ha).2, c.inj, ?_⟩
  intro u hu
  obtain ⟨a, ha, _, he⟩ := (c.mem_variables le_rfl u).mp hu
  exact ⟨a, ha, he⟩

private theorem row_bij : Function.Bijective (fun t : ↥(clauses c.ω r) ↦
    (⟨c.row t, (c.rows _).mpr ⟨t, rfl⟩⟩ :
      ↥(factorBall (drawFormula F) univ r (c.lab [])).2)) := by
  refine ⟨fun a b h ↦ c.distinct (congrArg Subtype.val h), ?_⟩
  intro j
  obtain ⟨t, he⟩ := (c.rows _).mp j.property
  exact ⟨t, Subtype.ext he⟩

/-- A chart identifies the whole rooted marked ball with its tree truncation. -/
theorem kind_eq_tree (x : Assignment n) :
    kind (formulaBall (drawFormula F) x (fun j ↦ wrong (F j)) r (c.lab [])) =
      kind (treeBall (x ∘ c.lab) (flatten d) c.ω r) := by
  symm
  refine kind_eq.mpr ⟨{
    var := c.var_bij.equiv c.lab
    row := Equiv.ofBijective _ c.row_bij
    root := Subtype.ext rfl
    spin := fun _ ↦ rfl
    inc := ?_
    mark := ?_ }⟩
  · intro t a
    change c.lab a.val ∈ (F (c.row t)).1.val ↔ ∃ i, scope t.val.1 t.val.2 i = a.val
    refine (c.incidence t (c.lab a.val)).trans ?_
    exact exists_congr fun i ↦ ⟨fun h ↦ c.inj (scope_subset t.property i) a.property h,
      congrArg c.lab⟩
  · rintro t a ⟨i, hi⟩
    rw [treeBall_mark _ _ _ _ t a i hi]
    change wrong (F (c.row t)) (c.lab a.val) = _
    rw [← hi]
    exact c.marks t i

end

end

end Papers.arxiv_2611_05981.BallLimit.Chart
