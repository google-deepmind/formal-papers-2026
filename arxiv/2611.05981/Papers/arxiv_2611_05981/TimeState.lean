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

public import Papers.arxiv_2611_05981.TimePiece
public import Papers.arxiv_2611_05981.TimeMatching
public import Papers.arxiv_2611_05981.RepairAlgorithm

/-!
# Storage and inspection of repair states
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
variable {s : ∀ i, State (F i) (I i) (x i)} {p : ∀ i, Piece (F i) (I i) (x i)}
variable {W : ∀ i, Finset (Fin (n i))}

/-- A state stores the affected set, forest, matched indices and matching rows.
The formula, clause mask and starting assignment stay in the enclosing frame. -/
instance {n m : ℕ} {F : Formula n m} {I : Finset (Fin m)} {x : Assignment n} :
    Store (State F I x) := ⟨fun s ↦ code (s.U, s.forest, s.J, s.M)⟩

theorem Small.state (hn : Small Γ n) (hm : Small Γ m)
    (h : Small Γ (fun i ↦ (s i).forest.card)) : Fits Γ s := by
  have ht : Fits Γ (fun i ↦ (s i).forest) :=
    Fits.set h fun ρ a _ ↦ (hn.along ρ).piece (hm.along ρ) a
  exact (hn.setFin (fun i ↦ (s i).U)).pair (ht.pair
    ((hm.setFin (fun i ↦ (s i).J)).pair (hn.rows hm (fun i ↦ (s i).M))))

theorem Fast.state (hU : Fast Γ (fun i ↦ (s i).U)) (hf : Fast Γ (fun i ↦ (s i).forest))
    (hJ : Fast Γ (fun i ↦ (s i).J)) (hM : Fast Γ (fun i ↦ (s i).M)) :
    Fast Γ s := hU.pair (hf.pair (hJ.pair hM))

theorem Fast.affected (hs : Fast Γ s) : Fast Γ (fun i ↦ (s i).U) := hs.raw.head

theorem Fast.forest (hs : Fast Γ s) : Fast Γ (fun i ↦ (s i).forest) := hs.raw.tail.head

theorem Fast.matched (hs : Fast Γ s) : Fast Γ (fun i ↦ (s i).J) := hs.raw.tail.tail.head

theorem Fast.matching (hs : Fast Γ s) : Fast Γ (fun i ↦ (s i).M) := hs.raw.tail.tail.tail

theorem Fast.initial (hF : Fast Γ F) (hW : Fast Γ W) :
    Fast Γ (fun i ↦ LocalRepair.initial (F i) (I i) (x i) (W i)) := by
  apply Fast.state
  · exact hW
  · exact Fast.emptySet _ _
  · exact Fast.emptySet _ _
  · exact hF.dim.constant (Fast.emptySet Γ (fun i ↦ Fin (n i)))

theorem Fast.trees (hs : Fast Γ s) : Fast Γ (fun i ↦ (s i).trees) := by
  unfold State.trees
  exact hs.forest.biUnion _ fun _ _ hp _ ↦ hp.encoded.treeVars

theorem Fast.assigned (hs : Fast Γ s) : Fast Γ (fun i ↦ (s i).assigned) := by
  unfold State.assigned
  exact hs.forest.biUnion _ fun _ _ hp _ ↦ hp.jobs

theorem Fast.first (hF : Fast Γ F) (hx : Fast Γ x) (hs : Fast Γ s) :
    Fast Γ (fun i ↦ LocalRepair.first (s i)) := by
  unfold LocalRepair.first
  refine Fast.least (hF.dim.univFin.filterSet _ ?_)
  intro Δ ρ j hj _
  have hc := ((hF.along ρ).lookup hj).satVars (hx.along ρ)
  exact (hc.subset (hs.affected.along ρ)).and
    ((hj.mem (hs.assigned.along ρ)).not.and (hj.mem (hs.matched.along ρ)).not)

theorem Fast.target (hF : Fast Γ F) (hx : Fast Γ x) (hs : Fast Γ s) :
    Fast Γ (fun i ↦ LocalRepair.target (s i)) := by
  unfold LocalRepair.target
  refine hx.dim.array _ ?_
  intro Δ ρ v hv
  have hm := (hs.matching.occupied hs.matched).along ρ
  have hu := (hx.along ρ).lookup hv
  refine (hv.mem hm).ite (Test.decide ?_)
    ((hv.mem (hs.trees.along ρ)).ite hu.notBit hu)
  refine (hs.matched.along ρ).bex _ ?_
  intro Θ σ j hj _
  have hp := (hs.matching.pairs.along (ρ.comp σ)).lookup hj
  have hc := (hF.along (ρ.comp σ)).lookup hj
  exact ((hv.along σ).mem hp).and (hc.sign.lookup (hv.along σ)).isTrue

end

end

end Papers.arxiv_2611_05981.Time
