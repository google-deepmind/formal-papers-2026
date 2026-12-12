/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.RAM.SafeEdge.Phases
public import Papers.arxiv_2608_30945.RAM.Step.Dispatch

import Papers.arxiv_2608_30945.Bridge.Choices
import Papers.arxiv_2608_30945.GLW.SafeEdge
import Papers.arxiv_2608_30945.RAM.Bridge.Matching
import Papers.arxiv_2608_30945.RAM.Weighted.InstanceMath

/-!
# Safe-edge removal routine on the word RAM (Algorithm 4, lines 15–21)

This file chains the nine modular phases of `RAM/SafeEdge/Phases.lean` and the resource bounds of
`RAM/SafeEdge/OracleBounds.lean` to deliver `safeEdgeCallee F : RAM.Step.SafeEdgeCallee` and
`safeEdgeCalleeSpec F : RAM.Step.SafeEdgeCalleeSpec F (safeEdgeCallee F)` for the step dispatcher
in `RAM/Step/Dispatch.lean` (Proposition 5.9, third operation).

## References

* M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani, S. Mohammadkhani, *Breaking the Exponential
  Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem*, arXiv:2608.30945v1.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.SafeEdge

open Cslib.WordRAM
open Papers.arxiv_2608_30945.RAM
open Papers.arxiv_2608_30945.RAM.Lib
open Papers.arxiv_2608_30945.RAM.Weighted
open Papers.arxiv_2608_30945.RAM.SplitCost

/-- Extract `M`'s matching property, secondary edges `E`, split-assignment `α`, safe edge `e`,
updated state `S'`, and live-size bounds from `lemma_5_5_with`. -/
private theorem safeEdge_witnesses (F : FlowOracle) {I : WeightedInstance}
    {S : Algorithm.GLWState} {M : List (ℕ × ℕ)}
    (hpos : HasPositiveWeights I) (hinv : GLWInv I S) (hne : S.alive ≠ [])
    (hm_le : Algorithm.numEdges S.adj ≤ I.m)
    (hleaf : Algorithm.findLeaf S.adj S.terminals S.nonterminals = none)
    (hM_eq : flowMatchingOracle F S.adj S.nonterminals S.terminals = some M) :
    ∃ E α e,
      Algorithm.IsTerminalMatching S.adj S.nonterminals S.terminals M ∧
      M.length = S.terminals.length ∧
      S.terminals.length ≤ I.m ∧ S.alive.length ≤ 2 * I.m ∧
      Algorithm.secondaryEdges S.adj M = some E ∧ E.length = S.terminals.length ∧
      flowSplitAssignmentOracle F (flowEssentialOracle F) S (S.criticalityCost E) = some α ∧
      E.find? (FindSafeEdge.isSafeEdge S α) = some e ∧
      S.removeSafeEdgeWith (flowSplitAssignmentOracle F (flowEssentialOracle F)) M =
        some { S with adj := Algorithm.deleteArc S.adj e.1 e.2 } := by
  have hT_ne : S.terminals ≠ [] := terminals_nonempty_of_alive_nonempty hpos hinv hne
  have hM : Algorithm.IsTerminalMatching S.adj S.nonterminals S.terminals M := by
    have hnd_nt : S.nonterminals.Nodup := hinv.alive_nodup.filter _
    have hdisj : List.Disjoint S.nonterminals S.terminals := fun v hv ht =>
      (decide_eq_true_iff.mp (List.mem_filter.mp hv).right) ht
    have hnt_lt : ∀ v ∈ S.nonterminals, v < S.adj.length := fun v hv =>
      hinv.adj_len.symm ▸ hinv.alive_lt v (List.mem_filter.mp hv).left
    have ht_lt : ∀ t ∈ S.terminals, t < S.adj.length := fun t ht =>
      hinv.adj_len.symm ▸ hinv.alive_lt t (hinv.terminals_sub_alive t ht)
    exact (flowMatchingOracle_isMatchingOracle F).some_spec hinv.isNormalized hnd_nt
      hinv.terminals_nodup hdisj hnt_lt ht_lt hM_eq
  have hM_len : M.length = S.terminals.length := by
    rw [← List.length_map (f := Prod.snd), hM.map_snd]
  have ⟨hk_e, hal_e⟩ := glwInv_live_le_two_mul_edges_of_matching hpos hinv hM
  obtain ⟨S', hrem, _, _⟩ := lemma_5_5_with (flowMatchingOracle_isMatchingOracle F)
    (flowSplitAssignmentOracle_isSplitAssignmentOracle F
      (flowEssentialOracle_isEssentialListOracle F))
    hinv hT_ne hleaf hM_eq
  have hrem' := hrem
  unfold Algorithm.GLWState.removeSafeEdgeWith at hrem'
  simp only [bind, Option.bind_eq_some_iff] at hrem'
  obtain ⟨E, hE, α, hα, e, he, hS'_eq⟩ := hrem'
  have hE_len : E.length = S.terminals.length :=
    (secondaryEdges_eq_some_length hE).trans hM_len
  have he' : E.find? (FindSafeEdge.isSafeEdge S α) = some e := he
  have hS'_val : S' = { S with adj := Algorithm.deleteArc S.adj e.1 e.2 } :=
    (Option.some.inj hS'_eq).symm
  exact ⟨E, α, e, hM, hM_len, hk_e.trans hm_le, hal_e.trans (by omega), hE, hE_len, hα, he',
    hS'_val ▸ hrem⟩

/-- The word-RAM safe-edge removal callee packaged for `RAM.Step.Dispatch`. -/
@[expose] def safeEdgeCallee (F : FlowOracle) : RAM.Step.SafeEdgeCallee where
  regs := safeEdgeRegs F
  rSt := rSt F
  rFr := rFr F
  rMatchPtr := rMatchPtr F
  code := safeEdgeProgram F
  cTime := safeEdgeCTime F
  cEss := 1
  cFr := safeEdgeCFr
  dFr := safeEdgeDFr F

/-- Intermediate postcondition after Phases 1–3a (`phaseHeaderSec`, `phaseCrit`,
`phasePreEncode`). -/
private structure Phase3aPost (F : FlowOracle) (st ℓ capE fr : ℕ) (S : Algorithm.GLWState)
    (E : List (ℕ × ℕ)) (s₃ : Data (safeEdgeRegs F)) (f₂ f₃ : ℕ) : Prop where
  fr_eq : s₃.regs (rFr F) = f₃
  fr2_ge : fr + 2 * E.length ≤ f₂
  fr2_le : f₂ ≤ fr + 2 * E.length + critMemBound (essCalleeCode F) S E + essAllMem (essCallee F) S E
  fr3_ge : f₂ ≤ f₃
  fr3_le : f₃ ≤ fr + 2 * E.length + critMemBound (essCalleeCode F) S E +
    essAllMem (essCallee F) S E + PreEncodeRange.memBound E.length
  regs_rSt_eq : s₃.regs (rSt F) = st
  regs_rN_eq : s₃.regs (rN F) = S.adj.length
  regs_rK_eq : s₃.regs (rK F) = S.terminals.length
  regs_rEll_eq : s₃.regs (rEll F) = ℓ
  regs_rTermPtr_eq : s₃.regs (rTermPtr F) = termBase st S.adj.length
  regs_rCapPtr_eq : s₃.regs (rCapPtr F) = capPtrBase st S.adj.length
  regs_rWtPtr_eq : s₃.regs (rWtPtr F) = wtPtrBase st S.adj.length
  regs_rEBase_eq : s₃.regs (rEBase F) = fr
  regs_rNtLen_eq : s₃.regs (rNtLen F) = S.nonterminals.length
  regs_rCells_eq : s₃.regs (rCells F) = S.nonterminals.length * S.terminals.length
  ntBase_le : s₃.regs (rNtBase F) + S.nonterminals.length ≤ f₂
  essG_le : s₃.regs (rEssG F) + S.nonterminals.length * S.terminals.length ≤ f₂
  essDel_le : s₃.regs (rEssDel F) + E.length * (S.nonterminals.length * S.terminals.length) ≤ f₂
  crt_le : s₃.regs (rCrt F) + S.nonterminals.length * S.terminals.length ≤ f₂
  numPtr_le : s₃.regs (rNumPtr F) + (S.terminals.length + 1) ≤ f₃
  holdsNonterms : Block.HoldsList (s₃.regs (rNtBase F)) S.nonterminals s₃.mem
  holdsEssG : HoldsEssTable s₃.mem (s₃.regs (rEssG F)) S.nonterminals S.terminals
    (fun v t => Algorithm.isEssential S.adj S.terminals t v)
  holdsEssDel : HoldsEssDelTable s₃.mem (s₃.regs (rEssDel F)) E S.nonterminals S.terminals
    (fun e v t => Algorithm.isEssential (Algorithm.deleteArc S.adj e.1 e.2) S.terminals t v)
  holdsCrt : HoldsCrtTable s₃.mem (s₃.regs (rCrt F)) S.nonterminals S.terminals
    (S.criticalityCost E)
  holdsNums : ∀ val ≤ S.terminals.length,
    let a := s₃.mem (s₃.regs (rNumPtr F) + val)
    Lib.HoldsNum s₃.mem a ℓ val ∧ a + (encodeNum ℓ val).length ≤ f₃
  holdsPairs : HoldsPairs s₃.mem fr E
  holdsState : HoldsState s₃.mem st ℓ capE f₃ S

/-- Helper: executes Phases 1–3a (`phaseHeaderSec`, `phaseCrit`, `phasePreEncode`). -/
private theorem exec_safeEdge_phases123a (F : FlowOracle)
    {w st ℓ capE fr mPtr : ℕ} {S : Algorithm.GLWState} {M E : List (ℕ × ℕ)}
    {x : Data (safeEdgeRegs F)} (hw2 : 2 ≤ w) (hwf : StateWellFormed S) (hV : IsValidWState S)
    (hM_len : M.length = S.terminals.length) (hE : Algorithm.secondaryEdges S.adj M = some E)
    (hE_len : E.length = S.terminals.length) (hState : HoldsState x.mem st ℓ capE fr S)
    (hM_pairs : HoldsPairs x.mem mPtr M) (hM_le : mPtr + 2 * M.length ≤ fr)
    (hrSt : x.regs (rSt F) = st) (hrFr : x.regs (rFr F) = fr) (hrMPtr : x.regs (rMatchPtr F) = mPtr)
    (hfPow : Fits w (2 ^ ℓ))
    (hfit_tot : Fits w (fr + safeEdgeTotalMem F ℓ S E
      (EssTableToCSR.essFn S.terminals (fun u t => Algorithm.isEssential S.adj S.terminals t u)))) :
    ∃ s₃ f₂ f₃,
      ExecWithin w ((phaseHeaderSec F).seq ((phaseCrit F).seq (phasePreEncode F))) x s₃
        (39 + SecondaryEdges.timeBound S.adj M + critTimeBound (essCallee F) S E +
          PreEncodeRange.timeBound E.length) ∧
      Phase3aPost F st ℓ capE fr S E s₃ f₂ f₃ := by
  have hcrit_eq : critMemBound (essCallee F) S E =
      critMemBound (essCalleeCode F) S E + essAllMem (essCallee F) S E := by
    unfold critMemBound essAllMem essGraphMem essCalleeCode
    simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_zero, add_zero]
  obtain ⟨s₁, he₁, ⟨hs1_st, _, hs1_n, hs1_k, hs1_ell, hs1_tp, hs1_cp, hs1_wp, hs1_eb, _, hs1_fr,
      hs1_stH, hs1_E, _⟩⟩ :=
    exec_phaseHeaderSec F x hwf hState hM_pairs hM_le hM_len hE hrSt hrFr hrMPtr
      (hfit_tot.of_le (by unfold safeEdgeTotalMem; omega))
  obtain ⟨s₂, he₂, ⟨hs2_low, hs2_fr_ge, hs2_fr_le, hs2_ntL, hs2_cells, hs2_ntLe, hs2_egLe,
      hs2_edLe, hs2_crtLe, hs2_nt, hs2_eg, hs2_ed, hs2_crt, hs2_stH, hs2_E, _⟩⟩ :=
    exec_phaseCrit F s₁ hw2 hwf hV hs1_stH hs1_E (by omega) hE_len hs1_st hs1_eb hs1_k hs1_fr
      (hfit_tot.of_le (by unfold safeEdgeTotalMem; omega))
  set f₂ := s₂.regs (rFr F)
  obtain ⟨s₃, he₃, ⟨hs3_low, hs3_np, hs3_npLe, hs3_fr_le, hs3_num, hs3_frame, hs3_zero⟩⟩ :=
    exec_phasePreEncode F s₂ hState.one_le_limb_width hs2_stH.zero_above
      ((hs2_low (rK F) (regValLt (by decide)) (regNe (by decide))).trans hs1_k)
      ((hs2_low (rEll F) (regValLt (by decide)) (regNe (by decide))).trans hs1_ell) rfl hfPow
      (hfit_tot.of_le (by rw [← hE_len]; unfold safeEdgeTotalMem; omega))
  set f₃ := s₃.regs (rFr F)
  have hreg1 : ∀ r : Fin (safeEdgeRegs F), r.1 < 11 → r ≠ rFr F → s₃.regs r = s₁.regs r :=
    fun r hr hne => (hs3_low r (by omega) hne).trans (hs2_low r hr hne)
  have hf23 : f₂ ≤ f₃ := by omega
  have hntR := hs3_low (rNtBase F) (regValLt (by decide)) (regNe (by decide))
  have hegR := hs3_low (rEssG F) (regValLt (by decide)) (regNe (by decide))
  have hedR := hs3_low (rEssDel F) (regValLt (by decide)) (regNe (by decide))
  have hcrtR := hs3_low (rCrt F) (regValLt (by decide)) (regNe (by decide))
  exact ⟨s₃, f₂, f₃, (he₁.seq (he₂.seq he₃)).mono (by rw [← hE_len]; omega),
    ⟨rfl, hs2_fr_ge, by dsimp only [f₂]; omega, hf23,
     by dsimp only [f₃]; rw [← hE_len] at hs3_fr_le; omega,
     (hreg1 (rSt F) (regValLt (by decide)) (regNe (by decide))).trans hs1_st,
     (hreg1 (rN F) (regValLt (by decide)) (regNe (by decide))).trans hs1_n,
     (hreg1 (rK F) (regValLt (by decide)) (regNe (by decide))).trans hs1_k,
     (hreg1 (rEll F) (regValLt (by decide)) (regNe (by decide))).trans hs1_ell,
     (hreg1 (rTermPtr F) (regValLt (by decide)) (regNe (by decide))).trans hs1_tp,
     (hreg1 (rCapPtr F) (regValLt (by decide)) (regNe (by decide))).trans hs1_cp,
     (hreg1 (rWtPtr F) (regValLt (by decide)) (regNe (by decide))).trans hs1_wp,
     (hreg1 (rEBase F) (regValLt (by decide)) (regNe (by decide))).trans hs1_eb,
     (hs3_low (rNtLen F) (regValLt (by decide)) (regNe (by decide))).trans hs2_ntL,
     (hs3_low (rCells F) (regValLt (by decide)) (regNe (by decide))).trans hs2_cells,
     hntR ▸ hs2_ntLe, hegR ▸ hs2_egLe, hedR ▸ hs2_edLe, hcrtR ▸ hs2_crtLe, hs3_np.symm ▸ hs3_npLe,
     hntR ▸ hs2_nt.frame fun p _ hp => hs3_frame.eq_of_lt (by omega),
     hegR ▸ hs2_eg.frame fun p _ hp => hs3_frame.eq_of_lt (by omega),
     hedR ▸ hs2_ed.frame fun p _ hp => hs3_frame.eq_of_lt (by omega),
     hcrtR ▸ hs2_crt.frame fun p _ hp => hs3_frame.eq_of_lt (by omega), hs3_np.symm ▸ hs3_num,
     hs2_E.frame fun p _ hp => hs3_frame.eq_of_lt (by omega),
     hs2_stH.frame_above_fr hwf hf23 (fun p hp => hs3_frame.eq_of_lt hp) hs3_zero⟩⟩

/-- Helper: executes Phases 3b–3c (`phaseFillCost` and `phaseEssCSR`). -/
private theorem exec_safeEdge_phases3bc (F : FlowOracle)
    {w st ℓ capE fr f₂ f₃ : ℕ} {S : Algorithm.GLWState} {E : List (ℕ × ℕ)}
    {s₃ : Data (safeEdgeRegs F)} (hwf : StateWellFormed S) (hV : IsValidWState S)
    (hcrt_max : ∀ v ∈ S.nonterminals, ∀ t ∈ S.terminals,
      S.criticalityCost E v t ≤ S.terminals.length)
    (hp3 : Phase3aPost F st ℓ capE fr S E s₃ f₂ f₃) (hf1 : Fits w 1)
    (hfit_tot : Fits w (fr + safeEdgeTotalMem F ℓ S E
      (EssTableToCSR.essFn S.terminals (fun u t => Algorithm.isEssential S.adj S.terminals t u)))) :
    let ess := EssTableToCSR.essFn S.terminals
      (fun u t => Algorithm.isEssential S.adj S.terminals t u)
    let f₄ := f₃ + S.adj.length * S.terminals.length
    ∃ s₅,
      ExecWithin w ((phaseFillCost F).seq (phaseEssCSR F)) s₃ s₅
        (17 + FillCostPtrs.timeBound S.nonterminals.length S.terminals.length +
          EssTableToCSR.timeBound S.nonterminals.length S.terminals.length) ∧
      (∀ r : Fin (safeEdgeRegs F), r.1 < 17 → r ≠ rFr F → s₅.regs r = s₃.regs r) ∧
      (∀ p < f₃, s₅.mem p = s₃.mem p) ∧ f₄ ≤ s₅.regs (rFr F) ∧
      s₅.regs (rFr F) ≤ f₄ + (S.nonterminals.length + 1) +
        S.nonterminals.length * S.terminals.length ∧
      s₅.regs (rCostPtr F) = f₃ ∧ s₅.regs (rEssOff F) = f₄ ∧
      s₅.regs (rEssTgt F) = f₄ + (S.nonterminals.length + 1) ∧
      s₅.regs (rFr F) = f₄ + (S.nonterminals.length + 1) + essTotal S.nonterminals ess ∧
      HoldsMultiCosts s₅.mem f₃ S.adj.length S.terminals.length ℓ (s₅.regs (rFr F)) S.nonterminals
        S.terminals ess (S.criticalityCost E) ∧
      HoldsEssCSR s₅.mem (s₃.regs (rNtBase F)) f₄ (f₄ + (S.nonterminals.length + 1))
        S.nonterminals ess ∧
      HoldsState s₅.mem st ℓ capE (s₅.regs (rFr F)) S := by
  intro ess f₄
  obtain ⟨s₄, he₄, ⟨hs4_low, hs4_cp, hs4_fr, hs4_costs, hs4_frame, hs4_zero⟩⟩ :=
    exec_phaseFillCost F (nt := S.nonterminals) (ess := ess) s₃ (hV.alive_nodup.filter _)
      (fun v hv => hV.alive_lt v (List.mem_filter.mp hv).left) hp3.holdsNonterms
      (hp3.ntBase_le.trans hp3.fr3_ge) hp3.holdsCrt (hp3.crt_le.trans hp3.fr3_ge) hp3.holdsNums
      hp3.numPtr_le hcrt_max hp3.holdsState.zero_above hp3.regs_rN_eq hp3.regs_rK_eq rfl
      hp3.regs_rNtLen_eq rfl rfl hp3.fr_eq
      (hfit_tot.of_le (by have := hp3.fr3_le; unfold safeEdgeTotalMem; omega)) hf1
  have hs4_stH : HoldsState s₄.mem st ℓ capE f₄ S :=
    hp3.holdsState.frame_above_fr hwf (by omega) (fun p hp => hs4_frame.eq_of_lt hp) hs4_zero
  have htp_le_f4 : termBase st S.adj.length + S.terminals.length ≤ f₄ := by
    have h1 := hs4_stH.state_end_le; have h2 := hwf.terminals_length_le
    dsimp only [termBase, stateEnd] at h1 ⊢; omega
  obtain ⟨s₅, he₅, ⟨hs5_low, hs5_eo, hs5_et, hs5_fr_eq, hs5_fr_le, hs5_csr, hs5_frame,
      hs5_zero⟩⟩ :=
    exec_phaseEssCSR F s₄
      (hp3.holdsNonterms.frame fun p _ hp => hs4_frame.eq_of_lt
        (by have := hp3.ntBase_le; have := hp3.fr3_ge; omega))
      (by have := hp3.ntBase_le; have := hp3.fr3_ge; omega) hs4_stH.terms htp_le_f4
      (hp3.holdsEssG.frame fun p _ hp => hs4_frame.eq_of_lt
        (by have := hp3.essG_le; have := hp3.fr3_ge; omega))
      (by have := hp3.essG_le; have := hp3.fr3_ge; omega) hs4_zero
      ((hs4_low (rK F) (regValLt (by decide)) (regNe (by decide))).trans hp3.regs_rK_eq)
      ((hs4_low (rNtLen F) (regValLt (by decide)) (regNe (by decide))).trans hp3.regs_rNtLen_eq)
      ((hs4_low (rTermPtr F) (regValLt (by decide)) (regNe (by decide))).trans hp3.regs_rTermPtr_eq)
      (hs4_low (rEssG F) (regValLt (by decide)) (regNe (by decide))) hs4_fr
      (hfit_tot.of_le (by have := hp3.fr3_le; unfold safeEdgeTotalMem; omega))
  have hf5_ge : f₄ ≤ s₅.regs (rFr F) := by omega
  refine ⟨s₅, (he₄.seq he₅).mono (by omega),
    fun r hr hne => (hs5_low r (by omega) hne).trans (hs4_low r (by omega) hne),
    fun p hp => (hs5_frame.eq_of_lt (by omega)).trans (hs4_frame.eq_of_lt hp), hf5_ge, hs5_fr_le,
    (hs5_low (rCostPtr F) (regValLt (by decide)) (regNe (by decide))).trans hs4_cp,
    hs5_eo, hs5_et, hs5_fr_eq,
    holdsMultiCosts_frame hs4_costs hf5_ge fun p hp => hs5_frame.eq_of_lt hp, hs5_csr,
    hs4_stH.frame_above_fr hwf hf5_ge (fun p hp => hs5_frame.eq_of_lt hp) hs5_zero⟩

/-- Helper: executes Phases 3b–4 (`phaseFillCost`, `phaseEssCSR`, `phaseSplit`). -/
private theorem exec_safeEdge_phases3bc4 (F : FlowOracle)
    {I : WeightedInstance} {w st ℓ fr L f₂ f₃ : ℕ}
    {S : Algorithm.GLWState} {E : List (ℕ × ℕ)} {α : List (List ℕ)}
    {s₃ : Data (safeEdgeRegs F)}
    (hval : I.IsValid) (hinv : GLWInv I S) (hL_ge : 3 + 3 * I.terminals.length + 3 * I.n + I.m ≤ L)
    (hW_bits : numBits (nontermWeightSum I + 1) ≤ 5 * L ^ 2)
    (hE_len : E.length = S.terminals.length)
    (hα_eq : flowSplitAssignmentOracle F (flowEssentialOracle F) S (S.criticalityCost E) = some α)
    (hp3 : Phase3aPost F st ℓ I.m fr S E s₃ f₂ f₃)
    (hfPow : Fits w (2 ^ ℓ)) (hf1 : Fits w 1)
    (hfr_fit : fr + safeEdgeCFr * (L + 1) ^ safeEdgeDFr F < 2 ^ w)
    (hfit_tot : Fits w (fr + safeEdgeTotalMem F ℓ S E
      (EssTableToCSR.essFn S.terminals (fun u t => Algorithm.isEssential S.adj S.terminals t u)))) :
    let ess := EssTableToCSR.essFn S.terminals
      (fun u t => Algorithm.isEssential S.adj S.terminals t u)
    let inst := splitCostLiveInstance S (S.criticalityCost E) ess
    let W := (S.nonterminals.map fun v => S.weights.getD v 0).sum
    ∃ s₆ T_sc,
      ExecWithin w ((phaseFillCost F).seq ((phaseEssCSR F).seq (phaseSplit F))) s₃ s₆
        (32 + FillCostPtrs.timeBound S.nonterminals.length S.terminals.length +
          EssTableToCSR.timeBound S.nonterminals.length S.terminals.length + T_sc) ∧
      (T_sc : ℝ) ≤
        (SplitCostFromEss.overheadTime S.adj.length S.terminals.length ℓ S.nonterminals
          inst W : ℝ) +
        (flowCallConst F : ℝ) * (MinCostFlow.timeBound F.K F.ε inst + inst.encode.length + 1) ∧
      (∀ r : Fin (safeEdgeRegs F), r.1 < 17 → r ≠ rFr F → s₆.regs r = s₃.regs r) ∧
      (∀ p < f₃, s₆.mem p = s₃.mem p) ∧ f₃ ≤ s₆.regs (rFr F) ∧
      s₆.regs (rFr F) ≤ fr + 2 * E.length + critMemBound (essCalleeCode F) S E +
        essAllMem (essCallee F) S E + PreEncodeRange.memBound E.length +
        S.adj.length * S.terminals.length +
        (S.nonterminals.length + 1 + S.nonterminals.length * S.terminals.length) +
        SplitCostFromEss.memBound F S.adj.length S.terminals.length ℓ S.nonterminals inst W ∧
      s₆.regs (rPosMat F) + S.adj.length * S.terminals.length ≤ s₆.regs (rFr F) ∧
      HoldsPosMatrix s₆.mem (s₆.regs (rPosMat F)) S.adj.length S.terminals.length S.terminals α ∧
      HoldsState s₆.mem st ℓ I.m (s₆.regs (rFr F)) S := by
  intro ess inst W
  have hwf : StateWellFormed S := GLWInv.toStateWellFormed hval hinv
  have hV : IsValidWState S := glwInv_toIsValidWState hinv
  have hcrt_max : ∀ v ∈ S.nonterminals, ∀ t ∈ S.terminals,
      S.criticalityCost E v t ≤ S.terminals.length := fun v _ t _ => by
    unfold Algorithm.GLWState.criticalityCost
    have := List.length_filter_le (fun e => Algorithm.isCritical S.adj S.terminals e v t) E; omega
  obtain ⟨s₅, he45, hs5_low3, hs5_pre, hf5_ge, hs5_fr_le, hs5_cp, hs5_eo, hs5_et, hs5_fr_eq,
      hs5_costs, hs5_csr, hs5_stH⟩ :=
    exec_safeEdge_phases3bc F hwf hV hcrt_max hp3 hf1 hfit_tot
  have hfPow' : Fits w (2 ^ inst.limbWidth) := by
    have hcrt_n : ∀ v ∈ S.nonterminals, ∀ t ∈ ess v, S.criticalityCost E v t ≤ I.n :=
      fun v hv t ht => by
        have := hcrt_max v hv t (List.mem_filter.mp ht).left
        have := hwf.terminals_length_le; have := hinv.adj_len; omega
    have hlw := two_pow_splitCost_limbWidth_le_poly F hinv hL_ge hW_bits
      (fun _ _ => hV.terminals_nodup.filter _)
      (fun _ _ _ ht => (List.mem_filter.mp ht).left) hcrt_n
    exact Nat.lt_of_le_of_lt (hlw.trans (Nat.le_add_left _ fr)) hfr_fit
  obtain ⟨s₆, T_sc, he₆, hT_sc, ⟨hs6_low, hs6_fr_ge, hs6_fr_le, _, hs6_pmLe, hs6_pm, hs6_stH,
      hs6_frame⟩⟩ :=
    exec_phaseSplit F s₅ hwf hV hs5_stH hα_eq hs5_csr
      (by have := hp3.ntBase_le; have := hp3.fr3_ge; omega) (by omega) (by omega) hs5_costs
      ((hs5_low3 (rN F) (regValLt (by decide)) (regNe (by decide))).trans hp3.regs_rN_eq)
      ((hs5_low3 (rK F) (regValLt (by decide)) (regNe (by decide))).trans hp3.regs_rK_eq)
      ((hs5_low3 (rEll F) (regValLt (by decide)) (regNe (by decide))).trans hp3.regs_rEll_eq)
      ((hs5_low3 (rNtLen F) (regValLt (by decide)) (regNe (by decide))).trans hp3.regs_rNtLen_eq)
      (hs5_low3 (rNtBase F) (regValLt (by decide)) (regNe (by decide)))
      ((hs5_low3 (rTermPtr F) (regValLt (by decide)) (regNe (by decide))).trans
        hp3.regs_rTermPtr_eq)
      hs5_eo hs5_et
      ((hs5_low3 (rCapPtr F) (regValLt (by decide)) (regNe (by decide))).trans hp3.regs_rCapPtr_eq)
      ((hs5_low3 (rWtPtr F) (regValLt (by decide)) (regNe (by decide))).trans hp3.regs_rWtPtr_eq)
      hs5_cp rfl hfPow hfPow'
      (hfit_tot.of_le (by have := hp3.fr3_le; unfold safeEdgeTotalMem; omega))
  refine ⟨s₆, T_sc, ?_, hT_sc,
    fun r hr hne => (hs6_low r (by omega) hne).trans (hs5_low3 r hr hne),
    fun p hp => (hs6_frame.eq_of_lt (by omega)).trans (hs5_pre p hp),
    by omega, by have := hp3.fr3_le; dsimp only [inst, W, ess]; omega, hs6_pmLe, hs6_pm, hs6_stH⟩
  obtain ⟨_, _, h45⟩ := he45
  cases h45 with | seq h4 h5 =>
    exact (h4.within.seq (h5.within.seq he₆)).mono (by omega)

/-- Helper: executes Phases 5a–6 (`phaseExtractPos`, `phaseFindSafe`, `phaseDeleteArc`). -/
private theorem exec_safeEdge_phases56 (F : FlowOracle)
    {w st ℓ capE fr f₂ f₃ : ℕ} {S : Algorithm.GLWState} {E : List (ℕ × ℕ)} {α : List (List ℕ)}
    {e : ℕ × ℕ} {s₃ s₆ : Data (safeEdgeRegs F)}
    (hwf : StateWellFormed S) (hV : IsValidWState S) (hE_len : E.length = S.terminals.length)
    (he_find : E.find? (FindSafeEdge.isSafeEdge S α) = some e)
    (hp3 : Phase3aPost F st ℓ capE fr S E s₃ f₂ f₃)
    (hs6_low : ∀ r : Fin (safeEdgeRegs F), r.1 < 17 → r ≠ rFr F → s₆.regs r = s₃.regs r)
    (hs6_pre : ∀ p < f₃, s₆.mem p = s₃.mem p) (hf36 : f₃ ≤ s₆.regs (rFr F))
    (hf6_le : s₆.regs (rFr F) + S.nonterminals.length * S.terminals.length ≤
      fr + safeEdgeTotalMem F ℓ S E
        (EssTableToCSR.essFn S.terminals (fun u t => Algorithm.isEssential S.adj S.terminals t u)))
    (hs6_pmLe : s₆.regs (rPosMat F) + S.adj.length * S.terminals.length ≤ s₆.regs (rFr F))
    (hs6_pm : HoldsPosMatrix s₆.mem (s₆.regs (rPosMat F)) S.adj.length S.terminals.length
      S.terminals α)
    (hs6_stH : HoldsState s₆.mem st ℓ capE (s₆.regs (rFr F)) S)
    (hf1 : Fits w 1)
    (hfit_tot : Fits w (fr + safeEdgeTotalMem F ℓ S E
      (EssTableToCSR.essFn S.terminals (fun u t => Algorithm.isEssential S.adj S.terminals t u)))) :
    let f₇ := s₆.regs (rFr F) + S.nonterminals.length * S.terminals.length
    ∃ s₉,
      ExecWithin w ((phaseExtractPos F).seq ((phaseFindSafe F).seq (phaseDeleteArc F))) s₆ s₉
        (24 + ExtractPosTable.timeBound S.nonterminals.length S.terminals.length +
          ((22 * (S.nonterminals.length * S.terminals.length) + 14) * E.length + 8) +
          (10 * S.adj.length + 13 * Algorithm.numEdges S.adj + 17)) ∧
      s₉.regs (rSt F) = st ∧ s₉.regs (rFr F) = f₇ ∧
      HoldsState s₉.mem st ℓ capE f₇ { S with adj := Algorithm.deleteArc S.adj e.1 e.2 } := by
  intro f₇
  obtain ⟨s₇, he₇, ⟨hs7_low, hs7_ap, hs7_fr, hs7_pos, hs7_frame, hs7_zero⟩⟩ :=
    exec_phaseExtractPos F (nt := S.nonterminals) s₆
      (fun v hv => hV.alive_lt v (List.mem_filter.mp hv).left)
      (hp3.holdsNonterms.frame fun p _ hp => hs6_pre p
        (by have := hp3.ntBase_le; have := hp3.fr3_ge; omega))
      (by have := hp3.ntBase_le; have := hp3.fr3_ge; omega) hs6_pm hs6_pmLe hs6_stH.zero_above
      ((hs6_low (rK F) (regValLt (by decide)) (regNe (by decide))).trans hp3.regs_rK_eq)
      (hs6_low (rNtBase F) (regValLt (by decide)) (regNe (by decide)))
      ((hs6_low (rNtLen F) (regValLt (by decide)) (regNe (by decide))).trans hp3.regs_rNtLen_eq)
      rfl rfl (hfit_tot.of_le hf6_le) hf1
  have hs7_low3 : ∀ r : Fin (safeEdgeRegs F), r.1 < 17 → r ≠ rFr F → s₇.regs r = s₃.regs r :=
    fun r hr hne => (hs7_low r (by omega) hne).trans (hs6_low r hr hne)
  have hs7_pre : ∀ p < f₃, s₇.mem p = s₃.mem p := fun p hp =>
    (hs7_frame.eq_of_lt (by omega)).trans (hs6_pre p hp)
  have hs7_stH : HoldsState s₇.mem st ℓ capE f₇ S :=
    hs6_stH.frame_above_fr hwf (by omega) (fun p hp => hs7_frame.eq_of_lt hp) hs7_zero
  obtain ⟨s₈, he₈, ⟨hs8_mem, hs8_low, _, hs8_hlt, hs8_e⟩⟩ :=
    exec_phaseFindSafe F s₇
      (hp3.holdsEssG.frame fun p _ hp => hs7_pre p
        (by have := hp3.essG_le; have := hp3.fr3_ge; omega))
      (hp3.holdsEssDel.frame fun p _ hp => hs7_pre p
        (by have := hp3.essDel_le; have := hp3.fr3_ge; omega))
      hs7_pos he_find
      (by rw [hs7_low3 (rK F) (regValLt (by decide)) (regNe (by decide)), hp3.regs_rK_eq, hE_len])
      (by rw [hs7_low3 (rCells F) (regValLt (by decide)) (regNe (by decide)), hp3.regs_rCells_eq])
      (hs7_low3 (rEssG F) (regValLt (by decide)) (regNe (by decide)))
      (hs7_low3 (rEssDel F) (regValLt (by decide)) (regNe (by decide))) hs7_ap
      (hfit_tot.of_le (by have := hp3.essG_le; have := hp3.fr3_ge; omega))
      (hfit_tot.of_le (by have := hp3.essDel_le; have := hp3.fr3_ge; omega))
      (hfit_tot.of_le hf6_le) (hfit_tot.of_le (by unfold safeEdgeTotalMem; omega)) hf1
  obtain ⟨s₉, he₉, ⟨hs9_st, hs9_fr, hs9_stH⟩⟩ :=
    exec_phaseDeleteArc F s₈ hwf (hs8_mem ▸ hs7_stH)
      (hp3.holdsPairs.frame fun p _ hp => hs8_mem ▸ hs7_pre p
        (by have := hp3.fr2_ge; have := hp3.fr3_ge; omega))
      (by have := hp3.fr2_ge; have := hp3.fr3_ge; omega) hs8_hlt hs8_e
      (by rw [hs8_low (rSt F) (regValLt (by decide)),
            hs7_low3 (rSt F) (regValLt (by decide)) (regNe (by decide)), hp3.regs_rSt_eq])
      (by rw [hs8_low (rFr F) (regValLt (by decide)), hs7_fr])
      (by rw [hs8_low (rEBase F) (regValLt (by decide)),
            hs7_low3 (rEBase F) (regValLt (by decide)) (regNe (by decide)), hp3.regs_rEBase_eq])
      rfl (hfit_tot.of_le hf6_le)
  exact ⟨s₉, (he₇.seq (he₈.seq he₉)).mono (by omega), hs9_st, hs9_fr, hs9_stH⟩

/-- Execute all nine phases of `safeEdgeProgram F` on a valid state and matching, producing
the updated state, frontier, and exact instruction-count decomposition. -/
private theorem exec_safeEdgeProgram_phases (F : FlowOracle)
    {I : WeightedInstance} {w st ℓ fr L mPtr : ℕ}
    {S : Algorithm.GLWState} {M E : List (ℕ × ℕ)} {α : List (List ℕ)} {e : ℕ × ℕ}
    {x : Data (safeEdgeRegs F)}
    (hval : I.IsValid) (hinv : GLWInv I S) (hm_le : Algorithm.numEdges S.adj ≤ I.m)
    (hL_ge : 3 + 3 * I.terminals.length + 3 * I.n + I.m ≤ L)
    (hW_bits : numBits (nontermWeightSum I + 1) ≤ 5 * L ^ 2)
    (hM_len : M.length = S.terminals.length)
    (hE : Algorithm.secondaryEdges S.adj M = some E) (hE_len : E.length = S.terminals.length)
    (hα_eq : flowSplitAssignmentOracle F (flowEssentialOracle F) S (S.criticalityCost E) = some α)
    (he_find : E.find? (FindSafeEdge.isSafeEdge S α) = some e)
    (hState : HoldsState x.mem st ℓ I.m fr S)
    (hM_pairs : HoldsPairs x.mem mPtr M) (hM_le : mPtr + 2 * M.length ≤ fr)
    (hrSt : x.regs (rSt F) = st) (hrFr : x.regs (rFr F) = fr) (hrMPtr : x.regs (rMatchPtr F) = mPtr)
    (hfPow : Fits w (2 ^ ℓ)) (hfr_fit : fr + safeEdgeCFr * (L + 1) ^ safeEdgeDFr F < 2 ^ w) :
    let ess := EssTableToCSR.essFn S.terminals
      (fun u t => Algorithm.isEssential S.adj S.terminals t u)
    let inst := splitCostLiveInstance S (S.criticalityCost E) ess
    let W := (S.nonterminals.map fun v => S.weights.getD v 0).sum
    ∃ y fr' T_sc,
      ExecWithin w (safeEdgeProgram F) x y
        (95 + SecondaryEdges.timeBound S.adj M + critTimeBound (essCallee F) S E +
          PreEncodeRange.timeBound E.length +
          FillCostPtrs.timeBound S.nonterminals.length S.terminals.length +
          EssTableToCSR.timeBound S.nonterminals.length S.terminals.length + T_sc +
          ExtractPosTable.timeBound S.nonterminals.length S.terminals.length +
          ((22 * (S.nonterminals.length * S.terminals.length) + 14) * E.length + 8) +
          (10 * S.adj.length + 13 * Algorithm.numEdges S.adj + 17)) ∧
      (T_sc : ℝ) ≤
        (SplitCostFromEss.overheadTime S.adj.length S.terminals.length ℓ S.nonterminals
          inst W : ℝ) +
        (flowCallConst F : ℝ) * (MinCostFlow.timeBound F.K F.ε inst + inst.encode.length + 1) ∧
      y.regs (rSt F) = st ∧ y.regs (rFr F) = fr' ∧
      fr ≤ fr' ∧ fr' ≤ fr + safeEdgeCFr * (L + 1) ^ safeEdgeDFr F ∧
      HoldsState y.mem st ℓ I.m fr' { S with adj := Algorithm.deleteArc S.adj e.1 e.2 } := by
  intro ess inst W
  have hwf : StateWellFormed S := GLWInv.toStateWellFormed hval hinv
  have hV : IsValidWState S := glwInv_toIsValidWState hinv
  have htot_mem : safeEdgeTotalMem F ℓ S E ess ≤ safeEdgeCFr * (L + 1) ^ safeEdgeDFr F :=
    safeEdgeTotalMem_le_poly F hinv hState.one_le_limb_width hm_le hE_len hL_ge hW_bits
      (fun _ _ => hV.terminals_nodup.filter _) (fun _ _ _ ht => (List.mem_filter.mp ht).left)
  have hfit_tot : Fits w (fr + safeEdgeTotalMem F ℓ S E ess) :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left htot_mem fr) hfr_fit
  have hw2 : 2 ≤ w := by
    have h4 : 4 < 2 ^ w := by
      have hd : 1 ≤ safeEdgeDFr F := by unfold safeEdgeDFr; omega
      have hp : 4 ≤ (L + 1) ^ safeEdgeDFr F :=
        calc 4 ≤ L + 1 := by omega
          _ = (L + 1) ^ 1 := (pow_one _).symm
          _ ≤ (L + 1) ^ safeEdgeDFr F := Nat.pow_le_pow_right (by omega) hd
      unfold safeEdgeCFr at hfr_fit; omega
    by_contra hlt; have : 2 ^ w ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) (by omega); omega
  have hf1 : Fits w 1 :=
    hfit_tot.of_le (by have hse := hState.state_end_le; dsimp only [stateEnd] at hse; omega)
  obtain ⟨s₃, f₂, f₃, he13, hp3⟩ := exec_safeEdge_phases123a F hw2 hwf hV hM_len hE hE_len hState
    hM_pairs hM_le hrSt hrFr hrMPtr hfPow hfit_tot
  obtain ⟨s₆, T_sc, he36, hT_sc, hs6_low, hs6_pre, hf36, hf6_le, hs6_pmLe, hs6_pm, hs6_stH⟩ :=
    exec_safeEdge_phases3bc4 F hval hinv hL_ge hW_bits hE_len hα_eq hp3 hfPow hf1 hfr_fit hfit_tot
  have hf7_le : s₆.regs (rFr F) + S.nonterminals.length * S.terminals.length ≤
      fr + safeEdgeTotalMem F ℓ S E ess := by
    unfold safeEdgeTotalMem; dsimp only [inst, W, ess]; omega
  obtain ⟨s₉, he69, hs9_st, hs9_fr, hs9_stH⟩ := exec_safeEdge_phases56 F hwf hV hE_len he_find hp3
    hs6_low hs6_pre hf36 hf7_le hs6_pmLe hs6_pm hs6_stH hf1 hfit_tot
  refine ⟨s₉, s₆.regs (rFr F) + S.nonterminals.length * S.terminals.length, T_sc, ?_,
    hT_sc, hs9_st, hs9_fr, by have := hp3.fr2_ge; have := hp3.fr3_ge; omega,
    hf7_le.trans (Nat.add_le_add_left htot_mem fr), hs9_stH⟩
  unfold safeEdgeProgram
  obtain ⟨_, _, h13⟩ := he13; obtain ⟨_, _, h36⟩ := he36; obtain ⟨_, _, h69⟩ := he69
  cases h13 with | seq ha hbc => cases hbc with | seq hb hc =>
  cases h36 with | seq hd hef => cases hef with | seq he hf =>
  cases h69 with | seq hg hhi => cases hhi with | seq hh hi =>
    exact (ha.within.seq (hb.within.seq (hc.within.seq (hd.within.seq (he.within.seq
      (hf.within.seq (hg.within.seq (hh.within.seq hi.within)))))))).mono (by omega)

/-- Helper: the essentiality call count of `safeEdgeProgram` is at most
`(I.n + 1) * (I.terminals.length + 1)`. -/
private theorem safeEdgeEssCalls_length_le {I : WeightedInstance} {S : Algorithm.GLWState}
    {E : List (ℕ × ℕ)} (hwf : StateWellFormed S) (hinv : GLWInv I S)
    (hE_len : E.length = S.terminals.length) :
    (safeEdgeEssCalls S E).length ≤ 1 * (I.n + 1) * (I.terminals.length + 1) := by
  rw [safeEdgeEssCalls_length]
  have h1 : E.length + 1 ≤ I.terminals.length + 1 := by
    have := glwInv_terminals_le hinv; omega
  have h2 : S.nonterminals.length ≤ I.n + 1 := by
    have hnt : S.nonterminals.length ≤ S.alive.length := List.length_filter_le _ _
    have hal := hwf.alive_length_le
    have := hinv.adj_len; omega
  calc (E.length + 1) * S.nonterminals.length
      ≤ (I.terminals.length + 1) * (I.n + 1) := Nat.mul_le_mul h1 h2
    _ = 1 * (I.n + 1) * (I.terminals.length + 1) := by ring

/-- Full specification proof of `safeEdgeCallee F` for `RAM.Step.SafeEdgeCalleeSpec F`. -/
theorem safeEdgeCalleeSpec (F : FlowOracle) :
    RAM.Step.SafeEdgeCalleeSpec F (safeEdgeCallee F) where
  inputs_nodup := by
    simp only [safeEdgeCallee, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or, not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨regNe (by decide), regNe (by decide)⟩, regNe (by decide)⟩
  isRandFree := isRandFree_safeEdgeProgram F
  exec := by
    intro I w st ℓ fr L mPtr S M x hval hpos _ hinv hne hm_le _ hL_ge hW_bits hleaf hM_eq
      hState hM_pairs hM_le hrSt hrFr hrMPtr hfPow hfr_fit
    obtain ⟨E, α, e, hM, hM_len, hk_m, hal_m, hE, hE_len, hα_eq, he_find, hrem⟩ :=
      safeEdge_witnesses F hpos hinv hne hm_le hleaf hM_eq
    obtain ⟨y, fr', T_sc, hex, hT_sc, hst_y, hfr_y, hfr_ge, hfr_le, hholds_y⟩ :=
      exec_safeEdgeProgram_phases F hval hinv hm_le hL_ge hW_bits hM_len hE hE_len hα_eq he_find
        hState hM_pairs hM_le hrSt hrFr hrMPtr hfPow hfr_fit
    let ess := EssTableToCSR.essFn S.terminals
      (fun u t => Algorithm.isEssential S.adj S.terminals t u)
    let inst := splitCostLiveInstance S (S.criticalityCost E) ess
    have hV : IsValidWState S := glwInv_toIsValidWState hinv
    have hwf : StateWellFormed S := GLWInv.toStateWellFormed hval hinv
    have hess_nd : ∀ v ∈ S.nonterminals, (ess v).Nodup := fun _ _ => hV.terminals_nodup.filter _
    have hess_sub : ∀ v ∈ S.nonterminals, ∀ t ∈ ess v, t ∈ S.terminals :=
      fun _ _ _ ht => (List.mem_filter.mp ht).left
    have hcrt_n : ∀ v ∈ S.nonterminals, ∀ t ∈ ess v, S.criticalityCost E v t ≤ I.n :=
      fun v _ t _ => by
        unfold Algorithm.GLWState.criticalityCost
        have h1 := List.length_filter_le (fun e => Algorithm.isCritical S.adj S.terminals e v t) E
        have h2 := hwf.terminals_length_le; have h3 := hinv.adj_len; omega
    refine ⟨y, { S with adj := Algorithm.deleteArc S.adj e.1 e.2 }, fr', _,
      safeEdgeEssCalls S E, [inst], hex, ?_⟩
    exact
      { refines := hrem
        holdsState := hholds_y
        regs_rSt_eq := hst_y
        regs_rFr_eq := hfr_y
        fr_ge := hfr_ge
        fr_le := hfr_le
        ess_len := safeEdgeEssCalls_length_le hwf hinv hE_len
        ess_size := fun inst' hmem => safeEdgeEssCalls_size hinv hal_m hk_m hm_le inst' hmem
        split_len := by simp only [List.length_singleton, le_refl]
        split_size := fun inst' hmem => by
          obtain rfl := List.mem_singleton.mp hmem
          exact glwInv_splitCostFlowSize hinv hess_nd hess_sub hcrt_n
        time_le := safeEdgeTime_real_le F hval hpos hinv hne hState.one_le_limb_width hm_le
          hM.nodup_fst hM_len
          hE_len hal_m hk_m hess_nd hess_sub (by omega) hT_sc }

end Papers.arxiv_2608_30945.RAM.SafeEdge

end
