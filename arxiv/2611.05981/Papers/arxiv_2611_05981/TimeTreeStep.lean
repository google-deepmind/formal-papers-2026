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

public import Papers.arxiv_2611_05981.TimeTree
public import Papers.arxiv_2611_05981.TimeBranch

/-!
# Extending a partial forcing tree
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

theorem Fast.seed (hn : Fast Γ n) (hm : Fast Γ m) (hv : Fast Γ v) :
    Fast Γ (fun i ↦ TreeCode.seed (m i) (v i)) := by
  apply Fast.tree
  · exact hv
  · exact hv.single
  · exact Fast.emptySet Γ (fun i ↦ Fin (m i))
  · exact hm.constant hv
  · exact hm.constant hv
  · exact hn.constant (Fast.zeroFin fun i ↦ (v i).pos)

theorem Fast.todo (hF : Fast Γ F) (hI : Fast Γ I) (hx : Fast Γ x) (ht : Fast Γ t) :
    Fast Γ (fun i ↦ TreeCode.todo (F i) (I i) (x i) (t i)) := by
  unfold TreeCode.todo
  have hu := ht.treeVars.prod (hI.diff ht.treeClauses)
  refine Fast.image (hs := ?_) _ ?_
  · refine hu.filterSet _ ?_
    intro Δ ρ a ha _
    exact ((hF.along ρ).lookup ha.snd).forces (hx.along ρ) ha.fst
  · exact fun _ _ ha _ ↦ ha.lex

theorem Fast.attach {p : ∀ i, Fin (n i)} (ht : Fast Γ t) (hp : Fast Γ p)
    (hj : Fast Γ j) (hv : Fast Γ v) :
    Fast Γ (fun i ↦ (t i).attach (p i) (j i) (v i)) := by
  apply Fast.tree
  · exact ht.root
  · exact hv.insert ht.treeVars
  · exact hj.insert ht.treeClauses
  · exact ht.parent.changeEntry hj hp
  · exact ht.child.changeEntry hj hv
  · refine ht.level.changeEntry hv ?_
    have hu := (ht.level.lookup hp).index.succ
    refine (hu.lt ht.level.dim).dite _ _ ?_ ?_
    · intro Δ ρ h
      exact (hu.along ρ).fin h
    · intro Δ ρ _
      exact Fast.zeroFin fun i ↦ (t (ρ i)).root.pos

/-- One simultaneous search step. Terminal trees stay in place. -/
@[expose] def extensions {n m : ℕ} (F : Formula n m) (I : Finset (Fin m))
    (x : Assignment n) (t : TreeCode n m) : Finset (TreeCode n m) :=
  if h : (TreeCode.todo F I x t).Nonempty then
    let a := ofLex ((TreeCode.todo F I x t).min' h)
    ((F a.2).vars \ t.vars).image (t.attach a.1 a.2)
  else {t}

theorem Fast.extensions (hF : Fast Γ F) (hI : Fast Γ I) (hx : Fast Γ x) (ht : Fast Γ t) :
    Fast Γ (fun i ↦ Time.extensions (F i) (I i) (x i) (t i)) := by
  unfold Time.extensions
  have hu := hF.todo hI hx ht
  refine hu.nonempty.dite _ _ ?_ (fun ρ _ ↦ ht.single.along ρ)
  intro Δ ρ h
  have ha := ((hu.along ρ).min' h).unlex
  have hc := ((hF.along ρ).lookup ha.snd).vars.diff (ht.treeVars.along ρ)
  exact hc.image _ fun σ _ hv _ ↦ ((ht.along ρ).along σ).attach
    (ha.fst.along σ) (ha.snd.along σ) hv

end

end

end Papers.arxiv_2611_05981.Time
