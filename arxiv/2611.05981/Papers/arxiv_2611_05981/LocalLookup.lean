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

public import Papers.arxiv_2611_05981.LocalRecords

/-!
# Size and access bounds for every record used by the algorithm
-/

namespace Papers.arxiv_2611_05981.LocalTime

public section

noncomputable section

open Finset Time Looseness

variable {Γ Δ : World} {n m q : Γ → ℕ} {F : ∀ i, Formula (n i) (m i)}
  {x : ∀ i, Assignment (n i)} {v u : ∀ i, Fin (n i)} {c : ∀ i, Fin (m i)}
  {d e : ∀ i, Plan (n i) (m i)} {U W : ∀ i, Finset (Fin (n i))}

theorem fits_key (hn : Time.Small Γ (fun i ↦ width (n i)))
    (v : ∀ i, Fin (n i)) : Fits Γ v :=
  (((Time.Small.const _ 4).mul hn).add (.const _ 1)).mono fun i ↦ size_code (v i)

theorem fits_keys (hn : Time.Small Γ (fun i ↦ width (n i)))
    (hs : Time.Small Γ (fun i ↦ (U i).card)) : Fits Γ U :=
  Fits.set hs fun ρ a _ ↦ fits_key (hn.along ρ) a

theorem Indexed.var (h : Indexed Γ F x) (hv : Fast Γ v) :
    Fast Γ (fun i ↦ (build (F i))[(v i).val]) := by
  apply h.get ((Fast.bit _ false).pair hv) _ (fun _ ↦ read_var ..)
  refine Fits.list ?_ fun ρ a _ ↦ fits_key (h.clauses.along ρ) a
  exact ((Time.Small.const Γ 4).mul h.vars).mono fun i ↦
    (row_length _ _).le.trans (h.degree i _)

theorem Indexed.clause (h : Indexed Γ F x) (hc : Fast Γ c) :
    Fast Γ (fun i ↦ (((F i) (c i)).vars, sat ((F i) (c i)) (x i))) := by
  apply h.get ((Fast.bit _ true).pair hc) _ (fun _ ↦ read_clause ..)
  obtain ⟨k, hk, hw⟩ := h.arity
  exact (fits_keys h.vars (hk.mono fun i ↦ hw i _)).pair
    (fits_keys h.vars (hk.mono fun i ↦ (card_filter_le _ _).trans (hw i _)))

theorem Indexed.forces (h : Indexed Γ F x) (hc : Fast Γ c) (hv : Fast Γ v) :
    Test Γ (fun i ↦ Forces ((F i) (c i)) (x i) (v i)) :=
  (h.clause hc).snd.eq hv.single

theorem children_eq {n : ℕ} (C : Clause n) (x : Assignment n) :
    (C.vars \ sat C x).sort = childrenOf C x := by
  unfold childrenOf
  congr 1
  ext u
  simp only [mem_sdiff, mem_sat, mem_filter]
  tauto

theorem Indexed.children (h : Indexed Γ F x) (hc : Fast Γ c) :
    Fast Γ (fun i ↦ childrenOf ((F i) (c i)) (x i)) := by
  have hh := h.clause hc
  exact (hh.fst.diff hh.snd).sorted.congr fun _ ↦ children_eq ..

theorem Indexed.total (h : Indexed Γ F x) (hu : Fast Γ U) :
    Fast Γ (fun i ↦ localTotal (F i) (build (F i)) (U i)) := by
  have hi := hu.biUnion (fun i p ↦ (build (F i))[p.val].toFinset)
    fun ρ p hp _ ↦ ((h.along ρ).var hp).asSet
  refine hi.sumSet (fun i a ↦ Excess.surplus (U i) ((F i) a).vars) ?_
  intro Δ ρ a ha _
  exact (((h.along ρ).clause ha).fst.inter (hu.along ρ)).card.minus (.nat _ 1)

theorem Indexed.check (h : Indexed Γ F x) (hu : Fast Γ U) (hw : Fast Γ W) :
    Fast Γ (fun i ↦ fitCheck (F i) (build (F i)) (U i) (W i)) := by
  have ht := hu.union hw
  exact ((hw.disjoint hu).and ((h.total ht).lt ht.card)).decide

end

end

end Papers.arxiv_2611_05981.LocalTime
