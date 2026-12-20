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

public import Papers.arxiv_2611_05981.TimeLoop
public import Papers.arxiv_2611_05981.TimeDraw
public import Papers.arxiv_2611_05981.RepairTransfer

/-!
# Sorting the input and the completed Algorithm 3
-/

namespace Papers.arxiv_2611_05981.Time

public section

section

open Finset

open LocalRepair

theorem orderList_eq {n m : ℕ} (F : Formula n m) (I : Finset (Fin m)) (x : Assignment n) :
    orderList F I x = (List.finRange m).insertionSort (fun a b ↦
      orderKey F I x a ≤ orderKey F I x b) := by
  have hi : Function.Injective (orderKey F I x) :=
    fun _ _ h ↦ congrArg (fun a ↦ (ofLex a).2) h
  let R := fun a b ↦ orderKey F I x a ≤ orderKey F I x b
  have : Std.Total R := ⟨fun _ _ ↦ le_total _ _⟩
  have : IsTrans _ R := ⟨fun _ _ _ hab hbc ↦ le_trans hab hbc⟩
  have : Std.Antisymm R := ⟨fun _ _ hab hba ↦ hi (le_antisymm hab hba)⟩
  exact List.mergeSort_eq_insertionSort R (List.finRange m)

variable {Γ : World} {n k m : Γ → ℕ} {F : ∀ i, Formula (n i) (m i)}
  {I : ∀ i, Finset (Fin (m i))} {x z : ∀ i, Assignment (n i)}
  {c : ∀ i, Clause (n i)} {v : ∀ i, Fin (n i)}
variable {j : ∀ i, Fin (m i)} {b : Γ → ℕ} {W : ∀ i, Finset (Fin (n i))}

theorem Fast.key (hF : Fast Γ F) (hI : Fast Γ I) (hx : Fast Γ x) (hj : Fast Γ j) :
    Fast Γ (fun i ↦ orderKey (F i) (I i) (x i) (j i)) := by
  have hc := hF.lookup hj
  have hv := hc.vars.sorted
  have hu := hv.map (fun i a ↦ decide (x i a = (F i (j i)).sign a)) fun ρ _ ha _ ↦
    (((hx.along ρ).lookup ha).eq ((hc.sign.along ρ).lookup ha)).decide
  exact ((hv.pair (hu.pair (hj.mem hI).decide).lex).lex.pair hj).lex

theorem Fast.orderList (hF : Fast Γ F) (hI : Fast Γ I) (hx : Fast Γ x) :
    Fast Γ (fun i ↦ LocalRepair.orderList (F i) (I i) (x i)) := by
  simp only [orderList_eq]
  refine hF.dim.finRange.sortBy _ ?_
  intro Δ ρ a b ha hb
  exact ((hF.along ρ).key (hI.along ρ) (hx.along ρ) ha).le
    ((hF.along ρ).key (hI.along ρ) (hx.along ρ) hb)

theorem Fast.perm (hF : Fast Γ F) (hI : Fast Γ I) (hx : Fast Γ x) :
    Fast Γ (fun i j ↦ reindex (F i) (I i) (x i) j) := by
  have hl := hF.orderList hI hx
  refine hF.dim.array _ ?_
  intro Δ ρ j hj
  exact (hl.along ρ).listGet
    (a := fun i ↦ (j i).cast (orderList_length ..).symm) hj

theorem Fast.repair (hF : Fast Γ F) (hI : Fast Γ I) (hx : Fast Γ x)
    (hW : Fast Γ W) (hb : Fast Γ b) (hw : ∀ i j, (F i j).vars.card ≤ k i)
    (hk : Small Γ (fun i ↦ (k i + 1) ^ b i)) :
    Fast Γ (fun i ↦ LocalRepair.repair (b i) (F i) (I i) (x i) (W i)) := by
  let e (i : Γ) := reindex (F i) (I i) (x i)
  have hp := hF.perm hI hx
  have hg := hF.dim.array (fun i ↦ F i ∘ e i) fun ρ _ hj ↦
    (hF.along ρ).lookup ((hp.along ρ).lookup hj)
  have hm : Fast Γ (fun i ↦ reorder (e i) (I i)) := by
    unfold reorder
    exact hF.dim.univFin.filterSet _ fun ρ _ hj _ ↦
      ((hp.along ρ).lookup hj).mem (hI.along ρ)
  exact hg.repairRun hm hx hW hb (fun i j ↦ hw i (e i j)) hk

variable {S : ∀ i, Multiset (RandomClause (n i) (k i))}

theorem Fast.rule (hs : Fast Γ S) (hz : Fast Γ z) (hx : Fast Γ x) (hW : Fast Γ W)
    (hb : Fast Γ b) (hk : Small Γ (fun i ↦ (k i + 1) ^ b i)) :
    Fast Γ (fun i ↦ ruleWith (b i) (S i) (z i) (x i) (W i)) := by
  let d (i : Γ) := (canonicalList (S i)).get
  have hd := hs.canonical.getFn
  have hm : Fast Γ (fun i ↦ maskAt (d i) (z i)) := by
    unfold maskAt
    exact hd.dim.univFin.filterSet _ fun ρ _ hj _ ↦
      (((hd.along ρ).lookup hj).clause.satVars (hz.along ρ)).nonempty
  exact hd.formula.repair hm hx hW hb
    (fun i j ↦ (mem_powersetCard.mp (d i j).1.property).2.le) hk

end

end

end Papers.arxiv_2611_05981.Time
