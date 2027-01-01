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

public import Papers.arxiv_2611_05981.TimeAccept

/-!
# Representing accepted trees and their jobs in the repair forest
-/

namespace Papers.arxiv_2611_05981.Time

public section

section

open Finset

open LocalRepair

section

variable {n m : ℕ} {F : Formula n m} {I : Finset (Fin m)} {x : Assignment n}

/-- Keep the job and the canonical data of the tree. The values of the tables
outside a tree are normalized exactly as in the acceptance test. -/
instance : Store (Piece F I x) := ⟨fun p ↦ code (p.job, TreeCode.encode p.tree)⟩

theorem encode_piece {s : State F I x} {b : ℕ} {j : Fin m} {t : TreeCode n m}
    (h : TreeCode.Accept s b j t) : TreeCode.encode (t.piece h).tree = t := by
  have hn := h.2.2.2.2.2.2.2.2.2.2.2
  have hp : (TreeCode.encode (t.piece h).tree).parent = t.parent := by
    funext c
    by_cases hc : c ∈ t.clauses
    · simp [TreeCode.encode, TreeCode.piece, hc]
    · simp [TreeCode.encode, TreeCode.piece, hc, (hn.1 c hc).1]
  have hc : (TreeCode.encode (t.piece h).tree).child = t.child := by
    funext c
    by_cases he : c ∈ t.clauses
    · simp [TreeCode.encode, TreeCode.piece, he]
    · simp [TreeCode.encode, TreeCode.piece, he, (hn.1 c he).2]
  have hl : (TreeCode.encode (t.piece h).tree).level = t.level := by
    funext v
    apply Fin.ext
    by_cases hv : v ∈ t.vars
    · simp [TreeCode.encode, TreeCode.piece, hv]
    · simp [TreeCode.encode, TreeCode.piece, hv, hn.2 v hv]
  apply TreeCode.key_injective
  unfold TreeCode.key
  rw [hp, hc, hl]
  rfl

end

variable {Γ : World} {n k m : Γ → ℕ} {F : ∀ i, Formula (n i) (m i)}
  {I : ∀ i, Finset (Fin (m i))} {x z : ∀ i, Assignment (n i)}
  {c : ∀ i, Clause (n i)} {v : ∀ i, Fin (n i)}
variable {t : ∀ i, TreeCode (n i) (m i)} {j : ∀ i, Fin (m i)} {b : Γ → ℕ}
  {s : ∀ i, State (F i) (I i) (x i)} {p : ∀ i, Piece (F i) (I i) (x i)}

theorem Small.piece (hn : Small Γ n) (hm : Small Γ m) (p : ∀ i, Piece (F i) (I i) (x i)) :
    Fits Γ p :=
  (hm.fin (fun i ↦ (p i).job)).pair (hn.tree hm (fun i ↦ TreeCode.encode (p i).tree))

theorem Fast.job (hp : Fast Γ p) : Fast Γ (fun i ↦ (p i).job) := hp.raw.head

theorem Fast.encoded (hp : Fast Γ p) : Fast Γ (fun i ↦ TreeCode.encode (p i).tree) := hp.raw.tail

theorem Fast.jobs (hp : Fast Γ p) : Fast Γ (fun i ↦ (p i).jobs) :=
  hp.job.insert hp.encoded.treeClauses

theorem Fast.piece (hj : Fast Γ j) (ht : Fast Γ t)
    (h : ∀ i, TreeCode.Accept (s i) (b i) (j i) (t i)) :
    Fast Γ (fun i ↦ (t i).piece (h i)) := by
  apply (hj.pair ht).byCode
  intro i
  change code (j i, t i) = code (j i, TreeCode.encode ((t i).piece (h i)).tree)
  rw [encode_piece]

theorem Fast.grown (hF : Fast Γ F) (hI : Fast Γ I) (hx : Fast Γ x)
    (hU : Fast Γ (fun i ↦ (s i).U)) (hb : Fast Γ b) (hj : Fast Γ j)
    (hw : ∀ i j, (F i j).vars.card ≤ k i) (hs : Small Γ (fun i ↦ (k i + 1) ^ b i)) :
    Fast Γ (fun i ↦ LocalRepair.grown (s i) (b i) (j i)) := by
  unfold LocalRepair.grown
  refine (hF.seeded hI hx hj hb hw hs).filterSet _ ?_
  intro Δ ρ a ha _
  exact (hF.along ρ).accept (hI.along ρ) (hx.along ρ) (s := fun i ↦ s (ρ i)) (hU.along ρ)
    (hb.along ρ) (hj.along ρ) ha

theorem Fast.growTree (hF : Fast Γ F) (hI : Fast Γ I) (hx : Fast Γ x)
    (hU : Fast Γ (fun i ↦ (s i).U)) (hb : Fast Γ b) (hj : Fast Γ j)
    (hw : ∀ i j, (F i j).vars.card ≤ k i) (hs : Small Γ (fun i ↦ (k i + 1) ^ b i)) :
    Fast Γ (fun i ↦ LocalRepair.growTree (s i) (b i) (j i)) := by
  have hc := hF.grown hI hx (s := s) hU hb hj hw hs
  unfold LocalRepair.growTree
  refine hc.nonempty.dite _ _ ?_ (fun _ _ ↦ Fast.none _ _)
  intro Δ ρ h
  exact ((hj.along ρ).piece ((hc.along ρ).min' h) _).some

end

end

end Papers.arxiv_2611_05981.Time
