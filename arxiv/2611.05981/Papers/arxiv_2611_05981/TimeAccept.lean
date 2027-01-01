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

public import Papers.arxiv_2611_05981.TimeSearch

/-!
# Every bounded quantifier in the completed-tree validity test
-/

namespace Papers.arxiv_2611_05981.Time

public section

section

open Finset

open LocalRepair

variable {Γ : World} {n k m : Γ → ℕ} {F : ∀ i, Formula (n i) (m i)}
  {I : ∀ i, Finset (Fin (m i))} {x z : ∀ i, Assignment (n i)}
  {c : ∀ i, Clause (n i)} {v : ∀ i, Fin (n i)}
variable {t : ∀ i, TreeCode (n i) (m i)} {j : ∀ i, Fin (m i)} {b : Γ → ℕ}

theorem Fast.edges (hF : Fast Γ F) (hx : Fast Γ x) (ht : Fast Γ t) :
    Test Γ (fun i ↦ ∀ c ∈ (t i).clauses, (t i).parent c ∈ (t i).vars ∧
      (t i).child c ∈ (t i).vars ∧ Forces (F i c) (x i) ((t i).parent c) ∧
      (t i).child c ∈ (F i c).vars ∧
      ((t i).level ((t i).child c)).val = ((t i).level ((t i).parent c)).val + 1) := by
  refine ht.treeClauses.ball _ ?_
  intro Δ ρ c hc _
  have hp := (ht.parent.along ρ).lookup hc
  have hu := (ht.child.along ρ).lookup hc
  have hv := ht.treeVars.along ρ
  have hf := (hF.along ρ).lookup hc
  have hl := ht.level.along ρ
  exact (hp.mem hv).and ((hu.mem hv).and ((hf.forces (hx.along ρ) hp).and
    ((hu.mem hf.vars).and ((hl.lookup hu).index.eq (hl.lookup hp).index.succ))))

theorem Fast.incoming (ht : Fast Γ t) :
    Test Γ (fun i ↦ ∀ v ∈ (t i).vars, v ≠ (t i).root →
      ∃ c ∈ (t i).clauses, (t i).child c = v ∧
        ∀ d ∈ (t i).clauses, (t i).child d = v → d = c) := by
  refine ht.treeVars.ball _ ?_
  intro Δ ρ v hv _
  refine (hv.ne (ht.root.along ρ)).imp ((ht.treeClauses.along ρ).bex _ ?_)
  intro Θ σ c hc _
  have hg := ht.child.along (ρ.comp σ)
  refine ((hg.lookup hc).eq (hv.along σ)).and
    ((ht.treeClauses.along (ρ.comp σ)).ball _ ?_)
  intro Λ τ d hd _
  exact (((hg.along τ).lookup hd).eq (hv.along (σ.comp τ))).imp (hd.eq (hc.along τ))

theorem Fast.complete (hF : Fast Γ F) (hI : Fast Γ I) (hx : Fast Γ x) (ht : Fast Γ t) :
    Test Γ (fun i ↦ ∀ v ∈ (t i).vars, ∀ c ∈ I i, Forces (F i c) (x i) v →
      c ∈ (t i).clauses) := by
  refine ht.treeVars.ball _ ?_
  intro Δ ρ v hv _
  refine (hI.along ρ).ball _ ?_
  intro Θ σ c hc _
  have hf := (hF.along (ρ.comp σ)).lookup hc
  exact (hf.forces (hx.along (ρ.comp σ)) (hv.along σ)).imp
    (hc.mem (ht.treeClauses.along (ρ.comp σ)))

theorem Fast.normal (ht : Fast Γ t) :
    Test Γ (fun i ↦ (∀ c ∉ (t i).clauses,
        (t i).parent c = (t i).root ∧ (t i).child c = (t i).root) ∧
      ∀ v ∉ (t i).vars, ((t i).level v).val = 0) := by
  refine Test.and (ht.parent.dim.allFin _ ?_) (ht.level.dim.allFin _ ?_)
  · intro Δ ρ c hc
    have hr := ht.root.along ρ
    exact (hc.mem (ht.treeClauses.along ρ)).not.imp
      ((((ht.parent.along ρ).lookup hc).eq hr).and (((ht.child.along ρ).lookup hc).eq hr))
  · intro Δ ρ v hv
    exact (hv.mem (ht.treeVars.along ρ)).not.imp
      (((ht.level.along ρ).lookup hv).index.eq (Fast.nat Δ 0))

variable {s : ∀ i, State (F i) (I i) (x i)}

theorem Fast.accept (hF : Fast Γ F) (hI : Fast Γ I) (hx : Fast Γ x)
    (hU : Fast Γ (fun i ↦ (s i).U)) (hb : Fast Γ b) (hj : Fast Γ j) (ht : Fast Γ t) :
    Test Γ (fun i ↦ TreeCode.Accept (s i) (b i) (j i) (t i)) := by
  unfold TreeCode.Accept
  have hc := hF.lookup hj
  have hm := ht.root.mem ht.treeVars
  have hl := (ht.level.lookup ht.root).eq (Fast.zeroFin fun i ↦ (t i).root.pos)
  have hr := ht.root.mem hc.vars
  have hv := (hx.lookup ht.root).ne (hc.sign.lookup ht.root)
  refine hm.and (hl.and ((ht.treeClauses.subset hI).and ((hF.edges hx ht).and ?_)))
  refine ht.incoming.and ((hF.complete hI hx ht).and (hr.and (hv.and ?_)))
  exact (hj.mem ht.treeClauses).not.and ((ht.treeVars.card.le hb).and
    ((ht.treeVars.disjoint hU).and ht.normal))

end

end

end Papers.arxiv_2611_05981.Time
