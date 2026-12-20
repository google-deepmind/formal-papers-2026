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

public import Papers.arxiv_2611_05981.TimeState

/-!
# Tree attachment, rematching and a single repair step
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

theorem Fast.put (hs : Fast Γ s) (hp : Fast Γ p) :
    Fast Γ (fun i ↦ LocalRepair.put (s i) (p i)) := by
  unfold LocalRepair.put
  refine (hp.encoded.root.mem hs.trees).not.dite _ _ ?_ (fun ρ _ ↦ hs.along ρ)
  intro Δ ρ h
  apply Fast.state
  · exact (hs.affected.union hp.encoded.treeVars).along ρ
  · exact (hp.along ρ).consSet (hs.forest.along ρ) fun i hm ↦
      h i (mem_biUnion.mpr ⟨_, hm, (p (ρ i)).tree.root_mem⟩)
  · exact hs.matched.along ρ
  · exact hs.matching.along ρ

theorem Fast.rematch {N : ∀ i, PairMatching (F i) (Insert.insert (j i) (s i).J)}
    (hs : Fast Γ s) (hj : Fast Γ j) (hN : Fast Γ N) :
    Fast Γ (fun i ↦ LocalRepair.rematch (s i) (j i) (N i)) := by
  have hJ := hj.insert hs.matched
  have hv := hN.occupied hJ
  apply Fast.state
  · exact hs.affected.union hv
  · exact hs.forest.filterSet _ fun ρ _ hp _ ↦ hp.encoded.treeVars.disjoint (hv.along ρ)
  · exact hJ
  · exact hN

/-- A missing value is failure. A present value carries a completion bit and
a state. Only an unfinished state takes another step. -/
abbrev Cursor {n m : ℕ} (F : Formula n m) (I : Finset (Fin m)) (x : Assignment n) :=
  Option (Bool × State F I x)

/-- One inspection before proceeding to the next loop iteration. -/
@[expose] def inspect {n m : ℕ} {F : Formula n m} {I : Finset (Fin m)} {x : Assignment n}
    (b : ℕ) (s : State F I x) : Cursor F I x :=
  match step (search b) s with
  | .inl true => some (true, s)
  | .inl false => none
  | .inr u => some (false, u)

theorem Fast.inspect (hF : Fast Γ F) (hI : Fast Γ I) (hx : Fast Γ x)
    (hs : Fast Γ s) (hb : Fast Γ b) (hw : ∀ i j, (F i j).vars.card ≤ k i)
    (hk : Small Γ (fun i ↦ (k i + 1) ^ b i)) :
    Fast Γ (fun i ↦ Time.inspect (b i) (s i)) := by
  refine (hF.first hx hs).casesOption ?_ ?_
  · intro Δ ρ h
    exact ((Fast.bit Δ true).pair (hs.along ρ)).some.congr fun _ ↦ by
      simp only [Time.inspect, step, h]
  intro Δ ρ j hj he
  have hu := hs.along ρ
  have ht := (hF.along ρ).growTree (hI.along ρ) (hx.along ρ) (s := fun i ↦ s (ρ i))
    hu.affected (hb.along ρ) hj (fun i ↦ hw (ρ i)) (hk.along ρ)
  refine ht.casesOption ?_ ?_
  · intro Θ σ hn
    have hm := (hx.dim.along ρ).pairAugment (hF.along ρ) hu.matched hu.matching hj
    refine (hm.along σ).casesOption ?_ ?_
    · intro Λ τ h
      exact (Fast.none _ _).congr fun i ↦ by
        simp only [Time.inspect, step, he, search, hn, h]
    · intro Λ τ N hN h
      have hr := (hu.along (σ.comp τ)).rematch (hj.along (σ.comp τ)) hN
      exact ((Fast.bit Λ false).pair hr).some.congr fun i ↦ by
        simp only [Time.inspect, step, he, search, hn, h, Access.comp]
  · intro Θ σ p hp h
    exact ((Fast.bit Θ false).pair ((hu.along σ).put hp)).some.congr fun i ↦ by
      simp only [Time.inspect, step, he, search, h]

end

end

end Papers.arxiv_2611_05981.Time
