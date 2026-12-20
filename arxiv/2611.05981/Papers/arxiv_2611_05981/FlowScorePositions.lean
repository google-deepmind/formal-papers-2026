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

public import Papers.arxiv_2611_05981.FlowScoreDiagram

/-!
# Realizing the ordered sample by grafting its finite subtrees
-/

namespace Papers.arxiv_2611_05981.FlowScore

public section

noncomputable section

open Real Filter Finset TreeFlow SoftField Reveal

variable {d t r N : ℕ} {S : Finset (Shape d)}

/-- The indexed outgoing rows reproduce all rows of the indicated subtree. -/
@[expose] def Positions (D : Diagram S t) : (r : ℕ) → D.V → Tree S r → Prop
  | 0, _, _ => True
  | r + 1, v, w =>
    ∃ e : Fin w.1 → D.C, Function.Injective e ∧
      (∀ j, D.parent j = v ↔ ∃ i, e i = j) ∧
      ∀ i, D.pattern (e i) = (w.2 i).2 ∧
        ∀ l, Positions D r (D.child (e i) l) ((w.2 i).1 l)

variable {D : Fin N × Fin d → Diagram S t}

theorem Positions.graft (s : Fin N → ↥S) {a : Fin N × Fin d}
    {v : (D a).V} {w : Tree S r} (h : Positions (D a) r v w) :
    Positions (FlowScore.graft s D) r (.inr ⟨a, v⟩) w := by
  induction r generalizing v with
  | zero => trivial
  | succ r ih =>
    rw [Positions] at h
    obtain ⟨e, hi, he, hw⟩ := h
    refine ⟨fun i ↦ .inr ⟨a, e i⟩, ?_, ?_, fun i ↦ ⟨(hw i).1, fun l ↦ ih ((hw i).2 l)⟩⟩
    · intro i l hh
      exact hi (eq_of_heq (Sigma.mk.inj (Sum.inr.inj hh)).2)
    · rintro (j | ⟨b, j⟩)
      · simp [FlowScore.graft]
      · by_cases hab : a = b
        · subst b
          simp [FlowScore.graft, he]
        · simp [FlowScore.graft, hab, Ne.symm hab]

/-- Every ordered sample admits a diagram of exactly the prescribed height bound. -/
theorem positions (S : Finset (Shape d)) (t : ℕ) (w : Tree S t) :
    ∃ D : Diagram S t, Positions D t D.root w := by
  induction t with
  | zero => exact ⟨leaf S, trivial⟩
  | succ t ih =>
    change Cloud (ClauseSample S (Tree S t)) at w
    let s (i : Fin w.1) := (w.2 i).2
    have hh (a : Fin w.1 × Fin d) :
        ∃ D : Diagram S t, Positions D t D.root ((w.2 a.1).1 a.2) := ih _
    choose D hD using hh
    refine ⟨graft s D, ?_⟩
    refine ⟨fun j ↦ .inl j, Sum.inl_injective, ?_, fun i ↦ ⟨rfl, fun l ↦ ?_⟩⟩
    · rintro (j | ⟨a, j⟩) <;> simp [graft]
    · exact (hD (i, l)).graft s

end

end

end Papers.arxiv_2611_05981.FlowScore
