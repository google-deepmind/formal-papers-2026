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

public import Papers.arxiv_2611_05981.TimeFrontier

/-!
# A uniform program for every level of the tree search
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
variable {s : ∀ i, Finset (TreeCode (n i) (m i))}

theorem Fast.advance (hF : Fast Γ F) (hI : Fast Γ I) (hx : Fast Γ x) (hs : Fast Γ s) :
    Fast Γ (fun i ↦ Time.advance (F i) (I i) (x i) (s i)) := by
  unfold Time.advance
  exact hs.biUnion _ fun ρ _ ht _ ↦
    (hF.along ρ).extensions (hI.along ρ) (hx.along ρ) ht

theorem Fast.frontier (hF : Fast Γ F) (hI : Fast Γ I) (hx : Fast Γ x) (ht : Fast Γ t)
    (hb : Fast Γ b) (hw : ∀ i j, (F i j).vars.card ≤ k i)
    (hs : Small Γ (fun i ↦ (k i + 1) ^ b i)) :
    Fast Γ (fun i ↦ (Time.advance (F i) (I i) (x i))^[b i] {t i}) := by
  refine hb.loop (fun i r ↦ (Time.advance (F i) (I i) (x i))^[r] {t i}) ht.single ?_ ?_
  · intro Δ ρ r hr
    apply Fits.set
    · exact (hs.along ρ).mono fun i ↦
        (frontier_card (hw (ρ i)) (t (ρ i)) (r i)).trans
          (Nat.pow_le_pow_right (Nat.succ_pos _) (hr i))
    · intro Θ σ a _
      exact (hx.dim.small.along (ρ.comp σ)).tree (hF.dim.small.along (ρ.comp σ)) a
  · intro Δ ρ _ _ _ hv
    exact ((hF.along ρ).advance (hI.along ρ) (hx.along ρ) hv).congr
      fun _ ↦ (Function.iterate_succ_apply' ..).symm

theorem Fast.grow (hF : Fast Γ F) (hI : Fast Γ I) (hx : Fast Γ x) (ht : Fast Γ t)
    (hb : Fast Γ b) (hw : ∀ i j, (F i j).vars.card ≤ k i)
    (hs : Small Γ (fun i ↦ (k i + 1) ^ b i)) :
    Fast Γ (fun i ↦ growFrom (F i) (I i) (x i) (b i) (t i)) := by
  have hv := hF.frontier hI hx ht hb hw hs
  have hf := hv.filterSet (fun i a ↦ ¬(TreeCode.todo (F i) (I i) (x i) a).Nonempty)
    fun ρ _ ha _ ↦
      ((hF.along ρ).todo (hI.along ρ) (hx.along ρ) ha).nonempty.not
  exact hf.congr fun _ ↦ frontier_eq _ _

theorem Fast.seeded (hF : Fast Γ F) (hI : Fast Γ I) (hx : Fast Γ x) (hj : Fast Γ j)
    (hb : Fast Γ b) (hw : ∀ i j, (F i j).vars.card ≤ k i)
    (hs : Small Γ (fun i ↦ (k i + 1) ^ b i)) :
    Fast Γ (fun i ↦ (F i (j i)).vars.biUnion fun a ↦
      growFrom (F i) (I i) (x i) (b i - 1) (TreeCode.seed (m i) a)) := by
  refine (hF.lookup hj).vars.biUnion _ ?_
  intro Δ ρ a ha _
  have ht := (hx.dim.along ρ).seed (hF.dim.along ρ) ha
  refine (hF.along ρ).grow (hI.along ρ) (hx.along ρ) ht (hb.pred.along ρ)
    (k := fun i ↦ k (ρ i)) (fun i ↦ hw (ρ i)) ?_
  exact (hs.along ρ).mono fun _ ↦ Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.sub_le _ _)

end

end

end Papers.arxiv_2611_05981.Time
