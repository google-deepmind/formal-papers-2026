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

public import Papers.arxiv_2611_05981.FlowScoreDistance
public import Papers.arxiv_2611_05981.FlowScorePositions

/-!
# Every indexing of the diagram realizes the ordered sample
-/

namespace Papers.arxiv_2611_05981.FlowScore

public section

noncomputable section

open Real Filter Finset TreeFlow SoftField Reveal

variable {d t n m r N : ℕ} {S : Finset (Shape d)} {D : Diagram S t}
  (u : D.V ≃ Fin n) (e : D.C ≃ Fin m) (x : Assignment n)

theorem branches_iff (j : D.C) (v : D.V) :
    e j ∈ branches (D.formula u e x) univ (u D.root) (D.level v) (u v) ↔ D.parent j = v := by
  rw [branches, mem_filter, incidentClauses, mem_filter, D.clause_at,
    and_iff_right (mem_univ _)]
  constructor
  · rintro ⟨hv, h⟩
    by_contra hn
    have hne : u (D.parent j) ≠ u v := fun h ↦ hn (u.injective h)
    exact disjoint_left.mp h (mem_erase.mpr ⟨hne, D.parent_mem u x j⟩)
      ((D.near_level u e x _ _).mpr (D.range_level u x hv).1)
  · rintro rfl
    refine ⟨D.parent_mem u x j, disjoint_left.mpr ?_⟩
    intro y hy hh
    obtain ⟨w, rfl⟩ := u.surjective y
    obtain ⟨hne, hw⟩ := mem_erase.mp hy
    obtain ⟨i, rfl⟩ := ((D.mem_clause u x j _).mp hw).resolve_left (mt (congrArg u) hne)
    have hi := (D.near_level u e x _ _).mp hh
    rw [D.step] at hi
    omega

theorem positions_branches {v : D.V} {f : Fin N → D.C} (hi : Function.Injective f)
    (hf : ∀ j, D.parent j = v ↔ ∃ i, f i = j) :
    ∃ b : Fin N ≃ ↥(branches (D.formula u e x) univ (u D.root) (D.level v) (u v)),
      ∀ i, (b i).val = e (f i) := by
  let b (i : Fin N) : ↥(branches (D.formula u e x) univ (u D.root) (D.level v) (u v)) :=
    ⟨e (f i), (branches_iff u e x _ _).mpr ((hf _).mpr ⟨i, rfl⟩)⟩
  refine ⟨Equiv.ofBijective b ⟨fun _ _ h ↦ hi (e.injective (congrArg Subtype.val h)), ?_⟩,
    fun _ ↦ rfl⟩
  rintro ⟨j, hj⟩
  obtain ⟨c, rfl⟩ := e.surjective j
  obtain ⟨i, rfl⟩ := (hf _).mp ((branches_iff u e x _ _).mp hj)
  exact ⟨i, rfl⟩

theorem Positions.realizes {v : D.V} {w : Tree S r} (h : Positions D r v w) :
    Realizes S (D.formula u e x) univ (u D.root) x r (D.level v) (u v) w := by
  induction r generalizing v with
  | zero => trivial
  | succ r ih =>
    rw [Positions] at h
    obtain ⟨f, hi, hf, hw⟩ := h
    obtain ⟨b, hb⟩ := positions_branches u e x hi hf
    rw [Realizes]
    refine ⟨b, fun i ↦ ?_⟩
    have he := (hf _).mpr ⟨i, rfl⟩
    rw [hb i, D.clause_at, ← he]
    refine ⟨D.labels u x (f i), (D.shape_clause u x _).trans (congrArg Subtype.val (hw i).1),
      fun l ↦ ?_⟩
    have hc := ih ((hw i).2 l)
    rw [D.step] at hc
    exact hc

end

end

end Papers.arxiv_2611_05981.FlowScore
