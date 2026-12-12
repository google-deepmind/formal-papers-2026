/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.DAGProgram.MainLoop
public import Papers.arxiv_2608_30945.DAGProgram.UnweightedPrefix
public import Papers.arxiv_2608_30945.Statement.Main

import Papers.arxiv_2608_30945.Bridge.Output
import Papers.arxiv_2608_30945.DAG.Correctness
import Papers.arxiv_2608_30945.DAG.Structure
import Mathlib.Data.List.GetD

/-!
# Word-RAM complexity of `GLDAGPartition` (Lemma 6.3, Theorem 5, and Corollary 6.1)

This file assembles the five passes of `GLDAGPartition` into a single deterministic 40-register
word-RAM program `glDAGProgram` (standard instruction basis) and proves:

* `glDAGProgram_isRandFree`: `glDAGProgram` is deterministic (`rand`-free).
* `glDAGProgram_computesListInTime`: `glDAGProgram` computes `glDAGPartition` on `I.words` for
  every instance `I` satisfying `Theorem5Hypotheses I` at every fitting word width
  `w ≥ logWidth 4 I.words.length`, within `glDAGTime I w` instructions.
* `lemma_6_3` (**Lemma 6.3**): `glDAGTime I w ≤ 254 * (1 + I.n + I.m * Nat.log 2 I.n)` under
  `Theorem5Hypotheses I` (handling both `n ≥ 2` and the edge case `n ≤ 1`, where acyclicity
  forces `m = 0`).
* `DAGProgram.theorem_5` (**Theorem 5**): derives `Theorem5Statement` from
  `glDAGProgram_computesListInTime`, `lemma_6_3`, and correctness of `glDAGPartition` (re-exported
  with its full statement as `theorem_5` in `Theorems.lean`).
* `DAGProgram.corollary_6_1` (**Corollary 6.1**): `glDAGUnweightedProgram` prepends
  `insertUnitWeightsCode` to `glDAGCode`, reads the unweighted input `I.words` directly, runs in
  `O(1 + n + m log n)` instructions, and witnesses `Corollary61Statement` (re-exported with its
  full statement as `corollary_6_1` in `Theorems.lean`).
* `corollary_6_1_unitWeights`: Corollary 6.1 on the input with unit weights added
  (`I.toUnitWeighted.words`), deduced directly from `Theorem5Statement`.
* Non-vacuity witnesses showing that both `Theorem5Hypotheses` and `Corollary61Hypotheses` are
  satisfied on a non-degenerate DAG.

## References

* M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani, S. Mohammadkhani, *Breaking the Exponential
  Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem*, arXiv:2608.30945v1.
-/

public section

namespace Papers.arxiv_2608_30945

open Finset Cslib.WordRAM DAGProgram

/-! ### Assembled word-RAM program and time bound -/

/-- Complete structured word-RAM code for `GLDAGPartition` (Algorithm 6): layout initialization,
reverse CSR and non-terminal in-degree construction, Kahn's canonical topological sort, initial
heap population, and the main contraction loop. -/
@[expose] def glDAGCode : Code .standard 40 :=
  initLayoutCode.seq (buildRevAndInDegCode.seq (kahnCode.seq (initHeapsCode.seq mainLoopCode)))

/-- Deterministic 40-register word-RAM program for `GLDAGPartition`, halting with the output
array address in `Reg.rOutB`. -/
@[expose] def glDAGProgram : Program .standard 40 :=
  glDAGCode.program Reg.rOutB

/-- `glDAGProgram` is deterministic (`rand`-free). -/
theorem glDAGProgram_isRandFree : glDAGProgram.IsRandFree := by
  rw [glDAGProgram, Code.isRandFree_program]
  exact ⟨isRandFree_initLayoutCode, isRandFree_buildRevAndInDegCode, isRandFree_kahnCode,
    isRandFree_initHeapsCode, isRandFree_mainLoopCode⟩

/-- Explicit instruction-count upper bound for `glDAGProgram` (including the final `halt`). -/
@[expose] def glDAGTime (I : WeightedInstance) (_ : ℕ) : ℕ :=
  169 * I.n + (76 * Nat.log 2 I.n + 178) * I.m + 132

private theorem cap_fits_of_inputFits {I : WeightedInstance} {w : ℕ}
    (hvalid : I.IsValid) (hinfits : InputFits w I.words) :
    ∀ i, i < I.terminals.length → Fits w (I.capacities.getD i 0) := by
  intro i hi
  have hlen : I.capacities.length = I.terminals.length := hvalid.data.capacities_length
  rw [List.getD_eq_getElem _ _ (hlen.symm ▸ hi)]
  have hmem : I.capacities[i]'(hlen.symm ▸ hi) ∈ I.words := by
    simp only [WeightedInstance.words, List.mem_cons, List.mem_append]
    exact .inr (.inr (.inl (.inl (.inl (.inr (List.getElem_mem _))))))
  exact hinfits.right _ hmem

/-- Structured execution certificate for `glDAGCode` from any state whose memory matches
`Data.init I.words`. -/
theorem glDAGCode_spec_of_mem {I : WeightedInstance} {w : ℕ}
    (hhyp : Theorem5Hypotheses I) (hfit : FitsEnvelope I w)
    (hcap_fit : ∀ i, i < I.terminals.length → Fits w (I.capacities.getD i 0))
    {x : Data 40} (hx : x.mem = (Data.init I.words : Data 40).mem) :
    ∃ y, ExecWithin w glDAGCode x y
        (169 * I.n + (76 * Nat.log 2 I.n + 178) * I.m + 131) ∧
      outputList y.mem (y.regs Reg.rOutB) = glDAGPartition I ∧
      Fits w (y.regs Reg.rOutB + (glDAGPartition I).length) := by
  have hvalid := hhyp.isValid
  have hacyc := hhyp.isAcyclic
  obtain ⟨s₁, hs₁_ex, hs₁_st⟩ := initLayoutCode_spec_of_mem hvalid hfit hx
  obtain ⟨s₂, hs₂_ex, hs₂_st⟩ := buildRevAndInDegCode_spec hvalid hfit hs₁_st
  obtain ⟨s₃, hs₃_ex, hs₃_st⟩ := kahnCode_spec hvalid hacyc hfit hs₂_st
  obtain ⟨s₄, hs₄_ex, hs₄_st⟩ := initHeapsCode_spec hvalid hfit hs₃_st
  obtain ⟨y, hy_ex, hy_out, hy_fit⟩ := mainLoopCode_spec hvalid hacyc hfit hcap_fit hs₄_st
  have hex : ExecWithin w glDAGCode x y
      (169 * I.n + (76 * Nat.log 2 I.n + 178) * I.m + 131) := by
    have hseq := hs₁_ex.seq (hs₂_ex.seq (hs₃_ex.seq (hs₄_ex.seq hy_ex)))
    refine hseq.mono ?_
    have hmul : (20 * Nat.log 2 I.n + 24) * I.m + (56 * Nat.log 2 I.n + 108) * I.m =
        (76 * Nat.log 2 I.n + 132) * I.m := by
      rw [← Nat.add_mul]; congr 1; omega
    have hmul2 : (76 * Nat.log 2 I.n + 132) * I.m + 46 * I.m =
        (76 * Nat.log 2 I.n + 178) * I.m := by
      rw [← Nat.add_mul]
    omega
  exact ⟨y, hex, hy_out, hy_fit⟩

/-- `glDAGProgram` computes `glDAGPartition` on `I.words` for every valid acyclic instance with
`Theorem5Hypotheses I` at every fitting word size `w ≥ logWidth 4 I.words.length`, within
`glDAGTime I w` instructions. -/
theorem glDAGProgram_computesListInTime :
    glDAGProgram.ComputesListInTime (fun _ I => I.words) glDAGTime
      (fun I w => Theorem5Hypotheses I ∧ logWidth 4 I.words.length ≤ w) glDAGPartition := by
  have hcode : (glDAGCode.program Reg.rOutB).ComputesListInTime (fun _ I => I.words)
      (fun I _ => (169 * I.n + (76 * Nat.log 2 I.n + 178) * I.m + 131) + 1)
      (fun I w => Theorem5Hypotheses I ∧ logWidth 4 I.words.length ≤ w) glDAGPartition := by
    apply Code.computesListInTime_program
    intro I w ⟨hhyp, hw⟩ hinfits
    exact glDAGCode_spec_of_mem hhyp (fitsEnvelope_of_logWidth hhyp.isValid hw)
      (cap_fits_of_inputFits hhyp.isValid hinfits) rfl
  exact hcode.mono (fun _ _ => le_rfl) (fun _ _ h => h)

/-! ### Lemma 6.3 (Running-time bound) -/

private theorem edges_eq_zero_of_n_le_one {I : WeightedInstance}
    (hvalid : I.IsValid) (hacyc : I.graph.IsAcyclic) (hn : I.n ≤ 1) :
    I.m = 0 := by
  unfold WeightedInstance.m
  match hadj : I.adj with
  | [] => rfl
  | [l] =>
    have hnil : l = [] := by
      by_contra hne
      obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil l hne
      have hlt : u < 1 := by
        have h1 := hvalid.data.adj_lt l (by rw [hadj]; exact List.mem_cons_self ..) u hu
        rw [hadj] at h1; exact h1
      have hu0 : u = 0 := by omega
      subst hu0
      have h0_lt : 0 < I.n := by rw [WeightedInstance.n, hadj]; exact Nat.zero_lt_one
      have hadj0 : I.graph.Adj ⟨0, h0_lt⟩ ⟨0, h0_lt⟩ := by
        dsimp only [WeightedInstance.graph, graphOf]
        rw [hadj]; exact hu
      exact hacyc ⟨0, h0_lt⟩ (Relation.TransGen.single hadj0)
    rw [hnil]; rfl
  | _ :: _ :: _ =>
    have : 2 ≤ I.n := by rw [WeightedInstance.n, hadj]; simp only [List.length_cons]; omega
    omega

/-- Concrete constant bound for **Lemma 6.3**: `glDAGTime I w ≤ 254 * (1 + I.n + I.m * log₂ I.n)`
under `Theorem5Hypotheses I`. -/
theorem glDAGTime_le (I : WeightedInstance) (w : ℕ) (hhyp : Theorem5Hypotheses I) :
    glDAGTime I w ≤ 254 * (1 + I.n + I.m * Nat.log 2 I.n) := by
  unfold glDAGTime
  by_cases hn : I.n ≤ 1
  · have hm0 : I.m = 0 := edges_eq_zero_of_n_le_one hhyp.isValid hhyp.isAcyclic hn
    rw [hm0]; omega
  · have hlog : 1 ≤ Nat.log 2 I.n := Nat.log_pos (by decide) (by omega)
    have hcoeff : 76 * Nat.log 2 I.n + 178 ≤ 254 * Nat.log 2 I.n := by omega
    have hmul : (76 * Nat.log 2 I.n + 178) * I.m ≤ 254 * (I.m * Nat.log 2 I.n) := by
      calc (76 * Nat.log 2 I.n + 178) * I.m
          ≤ (254 * Nat.log 2 I.n) * I.m := Nat.mul_le_mul_right I.m hcoeff
        _ = 254 * (I.m * Nat.log 2 I.n) := by ring
    omega

/-- **Lemma 6.3 (Time complexity of `GLDAGPartition`, Section 6.1).** On every instance satisfying
`Theorem5Hypotheses I`, `glDAGProgram` runs in `O(1 + n + m log n)` word-RAM instructions. -/
theorem lemma_6_3 :
    ∃ C : ℕ, ∀ I w, Theorem5Hypotheses I →
      glDAGTime I w ≤ C * (1 + I.n + I.m * Nat.log 2 I.n) :=
  ⟨254, glDAGTime_le⟩

/-! ### Theorem 5 -/

/-- **Theorem 5 (Section 6).** `glDAGProgram` witnesses `Theorem5Statement`: a deterministic
`O(m log n)`-time word-RAM algorithm for the weighted Győri–Lovász partition problem on
`k`-`T`-connected DAGs, combining `glDAGProgram_computesListInTime`, `lemma_6_3`, and
`glDAGPartition_correct` (Lemma 6.8). -/
theorem DAGProgram.theorem_5 : Theorem5Statement :=
  ⟨40, glDAGProgram, 4, 254, glDAGTime, glDAGPartition,
    ⟨by decide, glDAGProgram_isRandFree, glDAGProgram_computesListInTime, glDAGTime_le,
      glDAGPartition_correct⟩⟩

/-! ### Corollary 6.1 (Unweighted `O(m log n)` DAG algorithm) -/

/-- Corollary 6.1 for a program that reads the instance with unit weights added,
`I.toUnitWeighted.words`. `Corollary61Statement` (`Statement/Main.lean`) asks for a program that
reads the unweighted instance `I.words` itself. -/
@[expose] def Corollary61UnitWeightsStatement : Prop :=
  ∃ (r : ℕ) (p : Program .standard r) (k₀ C : ℕ)
    (time : Instance → ℕ → ℕ) (f : Instance → List ℕ),
    0 < k₀ ∧ p.IsRandFree ∧
    p.ComputesListInTime (fun _ I => I.toUnitWeighted.words) time
      (fun I w => Corollary61Hypotheses I ∧
        logWidth k₀ I.toUnitWeighted.words.length ≤ w) f ∧
    (∀ I w, Corollary61Hypotheses I →
      time I w ≤ C * (1 + I.n + I.toUnitWeighted.m * Nat.log 2 I.n)) ∧
    ∀ I, Corollary61Hypotheses I →
      ∃ part : Fin I.n → Fin I.n, describesPartition (f I) part ∧
        IsGLPartition I.graph I.terminalSet I.capacity part

private theorem toUnitWeighted_weight (I : Instance) (v : Fin I.toUnitWeighted.n) :
    I.toUnitWeighted.weight v = 1 := by
  dsimp only [WeightedInstance.weight, Instance.toUnitWeighted]
  rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact v.isLt),
    List.getElem_replicate]

private theorem toUnitWeighted_hypotheses {I : Instance} (h : Corollary61Hypotheses I) :
    Theorem5Hypotheses I.toUnitWeighted := by
  refine ⟨⟨h.isValid, List.length_replicate⟩, h.isAcyclic, ?_, ?_, h.isKTConnected⟩
  · intro v _
    rw [toUnitWeighted_weight]
    exact Nat.zero_lt_one
  · unfold WeightFitsCapacity
    have hsum_w : ∑ v ∈ univ \ I.toUnitWeighted.terminalSet, I.toUnitWeighted.weight v =
        (univ \ I.terminalSet).card := by
      have hcongr : ∑ v ∈ univ \ I.toUnitWeighted.terminalSet, I.toUnitWeighted.weight v =
          ∑ _v ∈ univ \ I.terminalSet, 1 :=
        Finset.sum_congr rfl fun v _ => toUnitWeighted_weight I v
      exact hcongr.trans (by rw [Finset.sum_const, smul_eq_mul, mul_one])
    have hsum_c : ∑ t ∈ I.toUnitWeighted.terminalSet, I.toUnitWeighted.capacity t =
        I.capacities.sum :=
      sum_capacityOf h.isValid.terminals_nodup h.isValid.terminals_lt h.isValid.capacities_length
    rw [hsum_w, hsum_c, h.capacities_sum]

/-- Non-terminal part sizes of a connected partition sum to `|V \ T|`. -/
private theorem sum_card_partOf_sdiff {I : Instance} {part : Fin I.n → Fin I.n}
    (hconn : IsConnectedPartition I.graph I.terminalSet part) :
    ∑ t ∈ I.terminalSet, (partOf part t \ I.terminalSet).card = (univ \ I.terminalSet).card := by
  have hdisj : Set.PairwiseDisjoint (I.terminalSet : Set (Fin I.n))
      (fun t => partOf part t \ I.terminalSet) := by
    intro t₁ _ t₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [partOf, mem_sdiff, mem_filter, mem_univ, true_and] at hv1 hv2
    exact hne (hv1.left.symm.trans hv2.left)
  rw [← Finset.card_biUnion hdisj]
  congr 1; ext v
  simp only [mem_biUnion, partOf, mem_sdiff, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨_, _, _, hnt⟩ => hnt, fun hnt => ⟨part v, hconn.mem v, rfl, hnt⟩⟩

private theorem isGLPartition_of_unitWeighted {I : Instance}
    (h : Corollary61Hypotheses I) {part : Fin I.n → Fin I.n}
    (hw : IsWeightedPartition I.toUnitWeighted part) :
    IsGLPartition I.graph I.terminalSet I.capacity part := by
  obtain ⟨hconn, hbd⟩ := hw
  have hmax : maxWeight I.toUnitWeighted.terminalSet I.toUnitWeighted.weight ≤ 1 := by
    unfold maxWeight; exact Finset.sup_le fun v _ => le_of_eq (toUnitWeighted_weight I v)
  have hnonterm_le : ∀ t ∈ I.terminalSet, (partOf part t \ I.terminalSet).card ≤ I.capacity t := by
    intro t ht
    have h1 := hbd t ht
    have hpw : partWeight I.toUnitWeighted.terminalSet I.toUnitWeighted.weight part t =
        (partOf part t \ I.terminalSet).card := by
      unfold partWeight
      have hcongr : ∑ v ∈ (partOf part t).filter (· ∉ I.toUnitWeighted.terminalSet),
          I.toUnitWeighted.weight v = ∑ _v ∈ partOf part t \ I.terminalSet, 1 :=
        Finset.sum_congr (by ext v; exact (Finset.mem_filter (s := partOf part t)
          (p := (· ∉ I.terminalSet))).trans Finset.mem_sdiff.symm)
          fun v _ => toUnitWeighted_weight I v
      exact hcongr.trans (by rw [Finset.sum_const, smul_eq_mul, mul_one])
    rw [hpw] at h1
    have hcap_eq : I.toUnitWeighted.capacity t = I.capacity t := rfl
    omega
  have hsum_eq : ∑ t ∈ I.terminalSet, (partOf part t \ I.terminalSet).card =
      ∑ t ∈ I.terminalSet, I.capacity t := by
    rw [sum_card_partOf_sdiff hconn, ← h.capacities_sum]
    exact (sum_capacityOf h.isValid.terminals_nodup h.isValid.terminals_lt
      h.isValid.capacities_length).symm
  have hnonterm_eq := (Finset.sum_eq_sum_iff_of_le hnonterm_le).mp hsum_eq
  refine ⟨hconn, fun t ht => ?_⟩
  have hpart_eq : partOf part t = insert t (partOf part t \ I.terminalSet) := by
    ext v
    simp only [partOf, mem_insert, mem_sdiff, mem_filter, mem_univ, true_and]
    refine ⟨fun hpv => ?_, fun hcase => ?_⟩
    · by_cases hvt : v ∈ I.terminalSet
      · exact Or.inl (by rw [← hconn.self v hvt, hpv])
      · exact Or.inr ⟨hpv, hvt⟩
    · rcases hcase with rfl | ⟨hpv, _⟩
      · exact hconn.self v ht
      · exact hpv
  have ht_not : t ∉ partOf part t \ I.terminalSet := by
    simp only [mem_sdiff, ht, not_true_eq_false, and_false, not_false_eq_true]
  rw [hpart_eq, Finset.card_insert_of_notMem ht_not, hnonterm_eq t ht]

/-- Derivation of **Corollary 6.1** from any proof of `Theorem5Statement` by assigning unit
weights `w_v = 1` to every non-terminal, as in Section 6 of the paper. -/
theorem corollary_6_1_unitWeights_of_theorem_5 (h5 : Theorem5Statement) :
    Corollary61UnitWeightsStatement := by
  obtain ⟨r, p, k₀, C, time, f, hp⟩ := h5
  refine ⟨r, p, k₀, C, fun I w => time I.toUnitWeighted w, fun I => f I.toUnitWeighted,
    hp.width_pos, hp.isRandFree, ?_, ?_, ?_⟩
  · intro I w ⟨hI, hw⟩ hinfits
    exact hp.computes I.toUnitWeighted w ⟨toUnitWeighted_hypotheses hI, hw⟩ hinfits
  · intro I w hI
    exact hp.time_le I.toUnitWeighted w (toUnitWeighted_hypotheses hI)
  · intro I hI
    obtain ⟨part, hdesc, hwp⟩ := hp.correct I.toUnitWeighted (toUnitWeighted_hypotheses hI)
    exact ⟨part, hdesc, isGLPartition_of_unitWeighted hI hwp⟩

/-- Corollary 6.1 on the input with unit weights added, deduced from `DAGProgram.theorem_5`. -/
theorem corollary_6_1_unitWeights : Corollary61UnitWeightsStatement :=
  corollary_6_1_unitWeights_of_theorem_5 DAGProgram.theorem_5

/-- Complete structured word-RAM code for Corollary 6.1 on the unweighted input `I.words`:
prepends `insertUnitWeightsCode` to `glDAGCode`. -/
@[expose] def glDAGUnweightedCode : Code .standard 40 :=
  insertUnitWeightsCode.seq glDAGCode

/-- Deterministic 40-register word-RAM program for Corollary 6.1 reading the unweighted instance
`I.words` and halting with the output array address in `Reg.rOutB`. -/
@[expose] def glDAGUnweightedProgram : Program .standard 40 :=
  glDAGUnweightedCode.program Reg.rOutB

/-- `glDAGUnweightedProgram` is deterministic (`rand`-free). -/
theorem glDAGUnweightedProgram_isRandFree : glDAGUnweightedProgram.IsRandFree := by
  rw [glDAGUnweightedProgram, Code.isRandFree_program]
  exact ⟨isRandFree_insertUnitWeightsCode, isRandFree_initLayoutCode,
    isRandFree_buildRevAndInDegCode, isRandFree_kahnCode, isRandFree_initHeapsCode,
    isRandFree_mainLoopCode⟩

/-- Explicit instruction-count upper bound for `glDAGUnweightedProgram` (including `halt`). -/
@[expose] def glDAGUnweightedTime (I : Instance) (_ : ℕ) : ℕ :=
  181 * I.n + (76 * Nat.log 2 I.n + 185) * I.m + 152

private theorem unweighted_cap_fits_of_inputFits {I : Instance} {w : ℕ}
    (hvalid : I.IsValid) (hinfits : InputFits w I.words) :
    ∀ i, i < I.terminals.length → Fits w (I.capacities.getD i 0) := by
  intro i hi
  have hlen : I.capacities.length = I.terminals.length := hvalid.capacities_length
  rw [List.getD_eq_getElem _ _ (hlen.symm ▸ hi)]
  have hmem : I.capacities[i]'(hlen.symm ▸ hi) ∈ I.words := by
    simp only [Instance.words, List.mem_cons, List.mem_append]
    exact .inr (.inr (.inl (.inl (.inr (List.getElem_mem _)))))
  exact hinfits.right _ hmem

/-- `glDAGUnweightedProgram` computes `glDAGPartition I.toUnitWeighted` directly on the unweighted
input `I.words` for every instance satisfying `Corollary61Hypotheses I` at every fitting word size
`w ≥ logWidth 4 I.words.length`, within `glDAGUnweightedTime I w` instructions. -/
theorem glDAGUnweightedProgram_computesListInTime :
    glDAGUnweightedProgram.ComputesListInTime (fun _ I => I.words) glDAGUnweightedTime
      (fun I w => Corollary61Hypotheses I ∧ logWidth 4 I.words.length ≤ w)
      (fun I => glDAGPartition I.toUnitWeighted) := by
  have hcode : (glDAGUnweightedCode.program Reg.rOutB).ComputesListInTime (fun _ I => I.words)
      (fun I _ => (181 * I.n + (76 * Nat.log 2 I.n + 185) * I.m + 151) + 1)
      (fun I w => Corollary61Hypotheses I ∧ logWidth 4 I.words.length ≤ w)
      (fun I => glDAGPartition I.toUnitWeighted) := by
    apply Code.computesListInTime_program
    intro I w ⟨hhyp, hw⟩ hinfits
    have hfit : FitsEnvelope I.toUnitWeighted w :=
      fitsEnvelope_toUnitWeighted_of_logWidth hhyp.isValid hw
    have hcap_fit := unweighted_cap_fits_of_inputFits hhyp.isValid hinfits
    obtain ⟨s₀, hs₀_ex, hs₀_mem⟩ := insertUnitWeightsCode_spec hhyp.isValid hfit
    obtain ⟨y, hy_ex, hy_out, hy_fit⟩ :=
      glDAGCode_spec_of_mem (toUnitWeighted_hypotheses hhyp) hfit hcap_fit hs₀_mem
    have hex : ExecWithin w glDAGUnweightedCode (.init I.words) y
        (181 * I.n + (76 * Nat.log 2 I.n + 185) * I.m + 151) := by
      refine (hs₀_ex.seq hy_ex).mono ?_
      have hmul : 7 * I.m + (76 * Nat.log 2 I.n + 178) * I.m =
          (76 * Nat.log 2 I.n + 185) * I.m := by
        ring
      -- `I.toUnitWeighted.n` and `I.toUnitWeighted.m` are definitionally `I.n` and `I.m`.
      change 12 * I.n + 7 * I.m + 20 +
        (169 * I.n + (76 * Nat.log 2 I.n + 178) * I.m + 131) ≤ _
      omega
    exact ⟨y, hex, hy_out, hy_fit⟩
  exact hcode.mono (fun _ _ => le_rfl) (fun _ _ h => h)

/-- Concrete `O(1 + n + m log n)` bound for `glDAGUnweightedTime` under `Corollary61Hypotheses`. -/
theorem glDAGUnweightedTime_le (I : Instance) (w : ℕ) (hhyp : Corollary61Hypotheses I) :
    glDAGUnweightedTime I w ≤ 261 * (1 + I.n + I.m * Nat.log 2 I.n) := by
  unfold glDAGUnweightedTime
  by_cases hn : I.n ≤ 1
  · have hm0 : I.m = 0 :=
      edges_eq_zero_of_n_le_one (I := I.toUnitWeighted) ⟨hhyp.isValid, List.length_replicate⟩
        hhyp.isAcyclic hn
    rw [hm0]; omega
  · have hlog : 1 ≤ Nat.log 2 I.n := Nat.log_pos (by decide) (by omega)
    have hcoeff : 76 * Nat.log 2 I.n + 185 ≤ 261 * Nat.log 2 I.n := by omega
    have hmul : (76 * Nat.log 2 I.n + 185) * I.m ≤ 261 * (I.m * Nat.log 2 I.n) := by
      calc (76 * Nat.log 2 I.n + 185) * I.m
          ≤ (261 * Nat.log 2 I.n) * I.m := Nat.mul_le_mul_right I.m hcoeff
        _ = 261 * (I.m * Nat.log 2 I.n) := by ring
    omega

/-- **Corollary 6.1 (Section 6).** `glDAGUnweightedProgram` witnesses `Corollary61Statement`: a
deterministic `O(m log n)`-time word-RAM algorithm reading the unweighted input `I.words` and
partitioning a `k`-`T`-connected DAG into parts of size `c_i + 1`. -/
theorem DAGProgram.corollary_6_1 : Corollary61Statement :=
  ⟨40, glDAGUnweightedProgram, 4, 261, glDAGUnweightedTime,
    fun I => glDAGPartition I.toUnitWeighted,
    ⟨by decide, glDAGUnweightedProgram_isRandFree, glDAGUnweightedProgram_computesListInTime,
      glDAGUnweightedTime_le, fun I hI =>
        let ⟨part, hdesc, hwp⟩ :=
          glDAGPartition_correct I.toUnitWeighted (toUnitWeighted_hypotheses hI)
        ⟨part, hdesc, isGLPartition_of_unitWeighted hI hwp⟩⟩⟩

/-! ### Non-vacuity witnesses -/

/-- Concrete 2-vertex, 1-terminal DAG `0 → 1` (`T = {1}`, `c = [1]`) witnessing
`Corollary61Hypotheses` and (with unit weights) `Theorem5Hypotheses`. -/
private def witnessInstance : Instance where
  adj := [[1], []]
  terminals := [1]
  capacities := [1]

private theorem witnessInstance_acyclic : witnessInstance.graph.IsAcyclic := by
  have hlt : ∀ u v : Fin witnessInstance.n, witnessInstance.graph.Adj u v → u.val < v.val := by
    intro u v huv
    fin_cases u <;> fin_cases v
    · simp only [Instance.graph, graphOf, witnessInstance, List.getD_cons_zero,
        List.mem_singleton, zero_ne_one] at huv
    · decide
    · simp only [Instance.graph, graphOf, witnessInstance, List.getD_cons_succ,
        List.getD_cons_zero, List.not_mem_nil] at huv
    · simp only [Instance.graph, graphOf, witnessInstance, List.getD_cons_succ,
        List.getD_cons_zero, List.not_mem_nil] at huv
  have htrans : ∀ u v : Fin witnessInstance.n,
      Relation.TransGen witnessInstance.graph.Adj u v → u.val < v.val := by
    intro u v htr
    induction htr with
    | single h => exact hlt _ _ h
    | tail _ h ih => exact Nat.lt_trans ih (hlt _ _ h)
  intro v hvv
  exact Nat.lt_irrefl v.val (htrans v v hvv)

/-- Non-vacuity witness for `Corollary61Hypotheses`. -/
theorem corollary61Hypotheses_nonempty : ∃ I : Instance, Corollary61Hypotheses I := by
  refine ⟨witnessInstance, ?_, witnessInstance_acyclic, ?_, ?_⟩
  · refine ⟨?_, by decide, ?_, rfl⟩
    · intro l hl u hu
      simp only [witnessInstance, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · simp only [List.mem_singleton] at hu; subst hu; decide
      · exact absurd hu List.not_mem_nil
    · intro t ht
      simp only [witnessInstance, List.mem_singleton] at ht; subst ht; decide
  · have hT : witnessInstance.terminalSet = {⟨1, by decide⟩} := by decide
    have hcard : witnessInstance.terminalSet.card = 1 := by rw [hT]; decide
    -- `witnessInstance.terminals.length` reduces definitionally to `1`.
    change IsKTConnected witnessInstance.graph witnessInstance.terminalSet 1
    rw [lemma_6_4 witnessInstance.graph witnessInstance.terminalSet 1
      witnessInstance_acyclic hcard]
    intro v hv
    have hv0 : v = ⟨0, by decide⟩ := by
      fin_cases v
      · rfl
      · exfalso; apply hv; rw [hT]; decide
    subst hv0
    have h1 : (⟨1, by decide⟩ : Fin witnessInstance.n) ∈
        {w | witnessInstance.graph.Adj ⟨0, by decide⟩ w} := by
      dsimp only [Set.mem_ofPred_eq, Instance.graph, graphOf]
      simp only [witnessInstance, List.getD_cons_zero, List.mem_singleton]
    have hpos : 0 < ({w | witnessInstance.graph.Adj ⟨0, by decide⟩ w} :
        Set (Fin witnessInstance.n)).ncard :=
      Set.ncard_pos (Set.toFinite _) |>.mpr ⟨⟨1, by decide⟩, h1⟩
    exact hpos
  · decide

/-- Non-vacuity witness for `Theorem5Hypotheses`. -/
theorem theorem5Hypotheses_nonempty : ∃ I : WeightedInstance, Theorem5Hypotheses I :=
  let ⟨I, hI⟩ := corollary61Hypotheses_nonempty
  ⟨I.toUnitWeighted, toUnitWeighted_hypotheses hI⟩

end Papers.arxiv_2608_30945

end
