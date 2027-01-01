/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.Statement.RunningTime
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.Compile
import Mathlib.Data.Finset.Card
import Papers.arxiv_2608_30945.RAM.Bridge.AsymptoticsFlow
import Papers.arxiv_2608_30945.RAM.Bridge.Essential
import Papers.arxiv_2608_30945.RAM.Essential.Layout
import Papers.arxiv_2608_30945.RAM.Essential.NetworkMath
import Papers.arxiv_2608_30945.RAM.Essential.Routine

/-!
# Proposition 3.2 on the word RAM

Assembles the full deterministic word-RAM program for Proposition 3.2:
1. `buildGraphFromInputCode` (`Layout.lean`): parses `EssentialInput.words` into a held CSR graph
   `HoldsGraph` at `g = N + 1` in `O(N)` instructions.
2. `essentialRoutineCode F` (`Routine.lean`): writes `essentialFlowInstance`, invokes the
   minimum-cost flow program `F.P` of [BCKLPPSS23] in an isolated memory window, runs linear-time
   reverse-residual BFS, and writes the essential terminals of `v` at the frontier.

## Main results

* `proposition_3_2_time`: proof of `Proposition32Statement` (`Statement/RunningTime.lean`),
  choosing `k₀ = 4 * F.c + 1` so that the flow window and scratch space fit at every word size
  `w ≥ logWidth k₀ x.words.length`, and turning the instruction count into
  `K * (n + m + 2) ^ (1 + ε (n + m))` via `exists_prop32_time_bound`.

## References

* [BCKLPPSS23] J. van den Brand, L. Chen, R. Kyng, Y. P. Liu, R. Peng, M. Probst Gutenberg,
  S. Sachdeva, A. Sidford, *A Deterministic Almost-Linear Time Algorithm for Minimum-Cost Flow*,
  FOCS 2023; arXiv:2309.16629v1.
* M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani, S. Mohammadkhani, *Breaking the Exponential
  Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem*, arXiv:2608.30945v1.
-/

public section

namespace Papers.arxiv_2608_30945

open Filter Topology Cslib.WordRAM MinCostFlow RAM

/-! ## Word-size and instance-size bounds -/

/-- The number of distinct terminals is at most the number of vertices `x.n`. -/
private theorem terminals_length_le_n {x : EssentialInput} (hx : x.IsValid) :
    x.terminals.length ≤ x.n := by
  have hsub : x.terminals.toFinset ⊆ Finset.range x.n := by
    intro t ht
    exact Finset.mem_range.mpr (hx.terminals_lt t (List.mem_toFinset.mp ht))
  have hcard : x.terminals.toFinset.card ≤ (Finset.range x.n).card := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hx.terminals_nodup, Finset.card_range] at hcard
  exact hcard

/-- Exact word count of `EssentialInput.words`: `3 + k + n + m`. -/
private theorem words_length_eq (x : EssentialInput) :
    x.words.length = 3 + x.terminals.length + x.n + x.m := by
  simp only [EssentialInput.words, EssentialInput.n, EssentialInput.m, List.length_cons,
    List.length_append, List.length_map, List.length_flatten]
  omega

/-- Every word in `e.encode I.limbWidth` for an edge `e` of `essentialFlowInstance` is at most
`2 * (3 + ts.length + adj.length + edgeCount adj)`. -/
private theorem essentialFlow_edge_encode_elem_le {adj : List (List ℕ)} {ts : List ℕ} {v : ℕ}
    (hg : GraphValid adj ts) (hv : v < adj.length)
    {e : Edge} (he : e ∈ (essentialFlowInstance adj ts v).edges)
    {a : ℕ} (hae : a ∈ e.encode (essentialFlowInstance adj ts v).limbWidth) :
    a ≤ 2 * (3 + ts.length + adj.length + edgeCount adj) := by
  let I := essentialFlowInstance adj ts v
  have hend := (essentialFlowInstance_isValid hg.adj_lt hg.terminals_lt hv).left e he
  have hK_lt : ts.length + 1 < 2 ^ I.limbWidth := essentialFlowInstance_K_lt_pow_limbWidth adj ts v
  have h1_lt : 1 < 2 ^ I.limbWidth := by omega
  have he_forms : (e.lower = 0 ∧ (e.upper = 1 ∨ e.upper = (ts.length + 1 : ℤ)) ∧ e.cost = 0) ∨
      (e.lower = 0 ∧ e.upper = (ts.length + 1 : ℤ) ∧ e.cost = -1) := by
    simp only [essentialFlowInstance, List.mem_append, List.mem_map, List.mem_range,
      List.mem_singleton, List.mem_flatMap] at he
    rcases he with ((((⟨u, _, rfl⟩ | rfl) | ⟨_, _, _, _, rfl⟩) | ⟨_, _, rfl⟩) | rfl)
    · refine Or.inl ⟨rfl, ?_, rfl⟩
      by_cases huv : u = v
      · simp only [huv, ↓reduceIte]; exact Or.inr rfl
      · simp only [huv, ↓reduceIte]; exact Or.inl rfl
    · exact Or.inl ⟨rfl, Or.inr rfl, rfl⟩
    · exact Or.inl ⟨rfl, Or.inr rfl, rfl⟩
    · exact Or.inl ⟨rfl, Or.inr rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl, rfl⟩
  simp only [Edge.encode, List.mem_cons, List.mem_append] at hae
  rcases hae with rfl | rfl | ((hlow | hup) | hcost)
  · have : e.tail < 2 * adj.length + 2 := hend.left; omega
  · have : e.head < 2 * adj.length + 2 := hend.right; omega
  · have hl0 : e.lower = 0 := by rcases he_forms with ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> exact h
    rw [hl0, encodeInt_zero] at hlow
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlow
    rcases hlow with rfl | rfl <;> omega
  · have hu_cases : e.upper = 1 ∨ e.upper = (ts.length + 1 : ℤ) := by
      rcases he_forms with ⟨_, h, _⟩ | ⟨_, h, _⟩
      · exact h
      · exact Or.inr h
    rcases hu_cases with hu1 | huK
    · rw [hu1, show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, encodeInt_pos_lt (by decide) h1_lt] at hup
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hup
      rcases hup with rfl | rfl | rfl <;> omega
    · rw [huK, show ((ts.length + 1 : ℤ)) = ((ts.length + 1 : ℕ) : ℤ) from by push_cast; rfl,
        encodeInt_pos_lt (by omega) hK_lt] at hup
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hup
      rcases hup with rfl | rfl | rfl <;> omega
  · rcases he_forms with ⟨_, _, hc0⟩ | ⟨_, _, hc1⟩
    · rw [hc0, encodeInt_zero] at hcost
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcost
      rcases hcost with rfl | rfl <;> omega
    · rw [hc1, encodeInt_neg_one (essentialFlowInstance_limbWidth_pos adj ts v)] at hcost
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcost
      rcases hcost with rfl | rfl | rfl <;> omega

/-- Every word in `(essentialFlowInstance adj ts v).encode` is at most `16 * N ^ 2` where
`N = 3 + ts.length + adj.length + edgeCount adj`. -/
private theorem encode_elem_le {adj : List (List ℕ)} {ts : List ℕ} {v : ℕ}
    (hg : GraphValid adj ts) (hv : v < adj.length) :
    let N := 3 + ts.length + adj.length + edgeCount adj
    ∀ a ∈ (essentialFlowInstance adj ts v).encode, a ≤ 16 * N ^ 2 := by
  intro N a ha
  let I := essentialFlowInstance adj ts v
  have hbl_le : I.bitLength ≤ 16 * N ^ 2 := by
    have h1 := essentialFlowInstance_bitLength_le hg hv
    have hS : adj.length + edgeCount adj + ts.length + 2 ≤ N := by dsimp only [N]; omega
    exact h1.trans (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hS 2))
  have hN_ge : 4 ≤ N := by dsimp only [N]; omega
  have h2N : 2 * N ≤ 16 * N ^ 2 := by nlinarith
  have hm_eq : I.m = adj.length + 1 + edgeCount adj + ts.length + 1 :=
    essentialFlowInstance_m adj ts v
  simp only [Instance.encode, List.mem_cons, List.mem_append, List.mem_flatMap] at ha
  rcases ha with rfl | rfl | rfl | ⟨e, he, hae⟩ | ⟨d, hd, had⟩
  · have hge := essentialFlowInstance_bitLength_ge adj ts v
    have hlt := Nat.log_lt_self 2 (show (essentialFlowInstance adj ts v).bitLength ≠ 0 by omega)
    unfold Instance.limbWidth; dsimp only [I] at hbl_le; omega
  · dsimp only [I, essentialFlowInstance, returnArcInstance, N] at h2N ⊢; omega
  · dsimp only [I] at hm_eq; dsimp only [N] at h2N ⊢; omega
  · exact (essentialFlow_edge_encode_elem_le hg hv he hae).trans h2N
  · have hd0 : d = 0 := List.eq_of_mem_replicate hd
    rw [hd0, encodeInt_zero] at had
    simp only [List.mem_cons, List.not_mem_nil, or_false] at had
    rcases had with rfl | rfl <;> omega

/-- Bounding `wordSize F.c I.encode` by `4 * F.c * (Nat.log 2 x.words.length + 1)`. -/
private theorem wordSize_essential_le (F : FlowOracle) {x : EssentialInput} (hx : x.IsValid) :
    wordSize F.c (essentialFlowInstance x.adj x.terminals x.vertex).encode ≤
      4 * F.c * (Nat.log 2 x.words.length + 1) := by
  let N := x.words.length
  let L := Nat.log 2 N + 1
  let I := essentialFlowInstance x.adj x.terminals x.vertex
  have hN_eq : N = 3 + x.terminals.length + x.n + x.m := words_length_eq x
  have hN_ge : 4 ≤ N := by have : x.vertex < x.n := hx.vertex_lt; omega
  have hL_ge : 3 ≤ L := by
    have hlog : 2 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide) (by omega)
    dsimp only [L]; omega
  have hN_lt : N < 2 ^ L := Nat.lt_pow_succ_log_self (by decide) N
  have hlen : I.encode.length = 13 * x.n + 9 * x.m + 9 * x.terminals.length + 26 := by
    simpa only [EssentialInput.m, edgeCount] using
      essentialFlowInstance_encode_length x.adj x.terminals x.vertex
  have hmax : I.encode.foldr max 0 ≤ 16 * N ^ 2 :=
    foldr_max_le_of_forall fun a ha => by
      have h1 := encode_elem_le (RAM.EssentialInput.IsValid.graphValid hx) hx.vertex_lt a ha
      have hN' : 3 + x.terminals.length + x.adj.length + edgeCount x.adj = N := by
        simpa only [EssentialInput.n, EssentialInput.m, edgeCount] using hN_eq.symm
      rwa [hN'] at h1
  have hsum_le : I.encode.length + I.encode.foldr max 0 + 2 ≤ 32 * N ^ 2 := by
    have hlen_le : I.encode.length ≤ 14 * N := by omega
    nlinarith
  have hsum_lt : I.encode.length + I.encode.foldr max 0 + 2 < 2 ^ (2 * L + 5) := by
    have hsq : N ^ 2 < (2 ^ L) ^ 2 := Nat.pow_lt_pow_left hN_lt (by decide)
    have hpow : 32 * (2 ^ L) ^ 2 = 2 ^ (2 * L + 5) := by
      rw [← Nat.pow_mul, show L * 2 = 2 * L by omega, Nat.pow_add]
      norm_num
      ring
    have h32 : 32 * N ^ 2 < 32 * (2 ^ L) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
    omega
  have hlog_lt : Nat.log 2 (I.encode.length + I.encode.foldr max 0 + 2) < 2 * L + 5 :=
    Nat.log_lt_of_lt_pow (by omega) hsum_lt
  have hlog_le : Nat.log 2 (I.encode.length + I.encode.foldr max 0 + 2) + 1 ≤ 4 * L := by omega
  unfold wordSize
  calc F.c * (Nat.log 2 (I.encode.length + I.encode.foldr max 0 + 2) + 1)
      ≤ F.c * (4 * L) := Nat.mul_le_mul_left F.c hlog_le
    _ = 4 * F.c * L := by ring

/-- `I.bitLength` fits in `w` bits whenever `logWidth (4 * F.c + 1) x.words.length ≤ w`. -/
private theorem prop32_bitLength_fits (F : FlowOracle) {x : EssentialInput} (hx : x.IsValid) {w : ℕ}
    (hw : logWidth (4 * F.c + 1) x.words.length ≤ w) :
    Fits w (essentialFlowInstance x.adj x.terminals x.vertex).bitLength := by
  let N := x.words.length
  let L := Nat.log 2 N + 1
  have hN_eq : N = 3 + x.terminals.length + x.n + x.m := words_length_eq x
  have hN_ge : 4 ≤ N := by have : x.vertex < x.n := hx.vertex_lt; omega
  have hL_ge : 3 ≤ L := by
    have := Nat.le_log_of_pow_le (by decide) (show 2 ^ 2 ≤ N by omega); dsimp only [L]; omega
  have hc_pos : 1 ≤ F.c := F.c_pos
  have h4c1_le : 4 * F.c * L + 1 ≤ w := by
    unfold logWidth at hw; exact (show 4 * F.c * L + 1 ≤ (4 * F.c + 1) * L by nlinarith).trans hw
  rw [fits_iff]
  have hbl_le : (essentialFlowInstance x.adj x.terminals x.vertex).bitLength ≤ 16 * N ^ 2 := by
    have h1 := essentialFlowInstance_bitLength_le (RAM.EssentialInput.IsValid.graphValid hx)
      hx.vertex_lt
    have hS : x.adj.length + edgeCount x.adj + x.terminals.length + 2 ≤ N := by
      simp only [EssentialInput.n, EssentialInput.m] at hN_eq; unfold edgeCount; omega
    exact h1.trans (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hS 2))
  have hsq : N ^ 2 < (2 ^ L) ^ 2 :=
    Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide) N) (by decide)
  have h16 : 16 * N ^ 2 < 2 ^ (2 * L + 4) := by
    have hpow : 16 * (2 ^ L) ^ 2 = 2 ^ (2 * L + 4) := by
      rw [← Nat.pow_mul, show L * 2 = 2 * L by omega, Nat.pow_add]; norm_num; ring
    have : 16 * N ^ 2 < 16 * (2 ^ L) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
    omega
  exact lt_of_le_of_lt hbl_le (lt_of_lt_of_le h16
    (Nat.pow_le_pow_right (by decide) (by nlinarith)))

/-- At word width `w ≥ logWidth (4 * F.c + 1) x.words.length`, both the total scratch/window
footprint and `I.bitLength` fit in a word. -/
private theorem prop32_fits (F : FlowOracle) {x : EssentialInput} (hx : x.IsValid) {w : ℕ}
    (hw : logWidth (4 * F.c + 1) x.words.length ≤ w) :
    Fits w (x.words.length + 1 + graphSize x.n x.terminals.length x.m +
        essRoutineFootprint F x.adj x.terminals x.vertex) ∧
      Fits w (essentialFlowInstance x.adj x.terminals x.vertex).bitLength := by
  refine ⟨?_, prop32_bitLength_fits F hx hw⟩
  let N := x.words.length
  let L := Nat.log 2 N + 1
  let I := essentialFlowInstance x.adj x.terminals x.vertex
  have hN_eq : N = 3 + x.terminals.length + x.n + x.m := words_length_eq x
  have hN_ge : 4 ≤ N := by have : x.vertex < x.n := hx.vertex_lt; omega
  have hL_ge : 3 ≤ L := by
    have := Nat.le_log_of_pow_le (by decide) (show 2 ^ 2 ≤ N by omega); dsimp only [L]; omega
  have hN_lt : N < 2 ^ L := Nat.lt_pow_succ_log_self (by decide) N
  have hc_pos : 1 ≤ F.c := F.c_pos
  have hpow_wP : 2 ^ wordSize F.c I.encode ≤ 2 ^ (4 * F.c * L) :=
    Nat.pow_le_pow_right (by decide) (wordSize_essential_le F hx)
  have hlin_le : x.words.length + 1 + graphSize x.n x.terminals.length x.m +
      (2 * x.n + 2 + reachScratchSize x.n x.m x.terminals.length + x.terminals.length + 2) ≤
      24 * N := by unfold graphSize reachScratchSize reachMH reachNH; omega
  have h24_lt : 24 * N < 2 ^ (4 * F.c * L) := by
    have h1 : 24 * N < 32 * 2 ^ L := by omega
    have h2 : 32 * 2 ^ L = 2 ^ (L + 5) := by rw [Nat.pow_add]; norm_num; ring
    exact lt_of_lt_of_le (h2 ▸ h1) (Nat.pow_le_pow_right (by decide) (by nlinarith))
  have h4c1_le : 4 * F.c * L + 1 ≤ w := by
    unfold logWidth at hw; exact (show 4 * F.c * L + 1 ≤ (4 * F.c + 1) * L by nlinarith).trans hw
  have hpow_w : 2 ^ (4 * F.c * L + 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) h4c1_le
  rw [fits_iff]
  have hfp : x.words.length + 1 + graphSize x.n x.terminals.length x.m +
      essRoutineFootprint F x.adj x.terminals x.vertex =
      x.words.length + 1 + graphSize x.n x.terminals.length x.m +
      (2 * x.n + 2 + reachScratchSize x.n x.m x.terminals.length + x.terminals.length + 2) +
      2 ^ wordSize F.c I.encode := by
    unfold essRoutineFootprint; dsimp only [EssentialInput.n, I]
    simp only [EssentialInput.m, edgeCount]; omega
  rw [hfp]
  have h2pow : 2 ^ (4 * F.c * L) + 2 ^ (4 * F.c * L) = 2 ^ (4 * F.c * L + 1) := by
    rw [Nat.pow_succ]; omega
  omega

/-! ## Full Proposition 3.2 word-RAM program -/

/-- Embed `buildGraphFromInputCode`'s 12 registers into `essRoutineRegs F`. -/
private def prop32BuildReg (F : FlowOracle) (q : Fin 12) : Fin (essRoutineRegs F) :=
  ⟨flowRegs F + q.val, by unfold essRoutineRegs; omega⟩

private theorem prop32BuildReg_injective (F : FlowOracle) :
    Function.Injective (prop32BuildReg F) := by
  intro a b h
  have hv : flowRegs F + a.val = flowRegs F + b.val := congrArg Fin.val h
  exact Fin.ext (by omega)

/-- Copy `(rG, rV, rFr)` from `buildGraphFromInputCode`'s outputs (`+2, +3, +4`) into
`essentialRoutineCode`'s inputs (`+0, +1, +3`) without clobbering. -/
private def prop32PrepEssCode (F : FlowOracle) : Code Basis.standard (essRoutineRegs F) :=
  .seq (.op (.copy (EssReg.rG F) (prop32BuildReg F BuildGraphReg.rG)))
  (.seq (.op (.copy (EssReg.rV F) (prop32BuildReg F BuildGraphReg.rV)))
        (.op (.copy (EssReg.rFr F) (prop32BuildReg F BuildGraphReg.rFr))))

/-- Full structured code for Proposition 3.2: parse input into `HoldsGraph`, then run
`essentialRoutineCode F`. -/
private def prop32Code (F : FlowOracle) : Code Basis.standard (essRoutineRegs F) :=
  .seq (buildGraphFromInputCode.rename (prop32BuildReg F))
  (.seq (prop32PrepEssCode F)
        (essentialRoutineCode F))

private theorem isRandFree_prop32Code (F : FlowOracle) : (prop32Code F).IsRandFree :=
  ⟨isRandFree_rename (prop32BuildReg F) isRandFree_buildGraphFromInputCode,
    ⟨trivial, trivial, trivial⟩, isRandFree_essentialRoutineCode F⟩

private theorem prop32Reg_ne_of_val {F : FlowOracle} {a b : Fin (essRoutineRegs F)}
    (h : a.val ≠ b.val) : a ≠ b :=
  fun heq => h (congrArg Fin.val heq)

private theorem exec_prop32PrepEss (F : FlowOracle) {W g v fr : ℕ}
    {x : Data (essRoutineRegs F)}
    (hrG : x.regs (prop32BuildReg F BuildGraphReg.rG) = g)
    (hrV : x.regs (prop32BuildReg F BuildGraphReg.rV) = v)
    (hrFr : x.regs (prop32BuildReg F BuildGraphReg.rFr) = fr) :
    ∃ y, ExecWithin W (prop32PrepEssCode F) x y 3 ∧
      y.mem = x.mem ∧
      y.regs (EssReg.rG F) = g ∧
      y.regs (EssReg.rV F) = v ∧
      y.regs (EssReg.rFr F) = fr := by
  let x₁ := x.set (EssReg.rG F) (x.regs (prop32BuildReg F BuildGraphReg.rG))
  let x₂ := x₁.set (EssReg.rV F) (x₁.regs (prop32BuildReg F BuildGraphReg.rV))
  let x₃ := x₂.set (EssReg.rFr F) (x₂.regs (prop32BuildReg F BuildGraphReg.rFr))
  have h1 : ExecWithin (B := Basis.standard) W
      (.op (.copy (EssReg.rG F) (prop32BuildReg F BuildGraphReg.rG))) x x₁ 1 := ExecWithin.copy
  have h2 : ExecWithin (B := Basis.standard) W
      (.op (.copy (EssReg.rV F) (prop32BuildReg F BuildGraphReg.rV))) x₁ x₂ 1 := ExecWithin.copy
  have h3 : ExecWithin (B := Basis.standard) W
      (.op (.copy (EssReg.rFr F) (prop32BuildReg F BuildGraphReg.rFr))) x₂ x₃ 1 := ExecWithin.copy
  have hne_g_fr : EssReg.rG F ≠ EssReg.rFr F := prop32Reg_ne_of_val (by
    simp only [EssReg.rG, EssReg.rFr, EssReg.reach, ReachReg.rG, ReachReg.rFr]; omega)
  have hne_g_v : EssReg.rG F ≠ EssReg.rV F := prop32Reg_ne_of_val (by
    simp only [EssReg.rG, EssReg.rV, EssReg.reach, ReachReg.rG, ReachReg.rV]; omega)
  have hne_v_fr : EssReg.rV F ≠ EssReg.rFr F := prop32Reg_ne_of_val (by
    simp only [EssReg.rV, EssReg.rFr, EssReg.reach, ReachReg.rV, ReachReg.rFr]; omega)
  have hne_bv_g : prop32BuildReg F BuildGraphReg.rV ≠ EssReg.rG F := prop32Reg_ne_of_val (by
    simp only [prop32BuildReg, EssReg.rG, EssReg.reach, ReachReg.rG]; omega)
  have hne_bfr_v : prop32BuildReg F BuildGraphReg.rFr ≠ EssReg.rV F := prop32Reg_ne_of_val (by
    simp only [prop32BuildReg, EssReg.rV, EssReg.reach, ReachReg.rV]; omega)
  have hne_bfr_g : prop32BuildReg F BuildGraphReg.rFr ≠ EssReg.rG F := prop32Reg_ne_of_val (by
    simp only [prop32BuildReg, EssReg.rG, EssReg.reach, ReachReg.rG]; omega)
  refine ⟨x₃, h1.seq (h2.seq h3), rfl, ?_, ?_, ?_⟩
  · simp only [x₃, x₂, x₁, Data.set_regs, Function.update_of_ne hne_g_fr,
      Function.update_of_ne hne_g_v, Function.update_self, hrG]
  · simp only [x₃, x₂, x₁, Data.set_regs, Function.update_of_ne hne_v_fr,
      Function.update_self, Function.update_of_ne hne_bv_g, hrV]
  · simp only [x₃, x₂, x₁, Data.set_regs, Function.update_self, Function.update_of_ne hne_bfr_v,
      Function.update_of_ne hne_bfr_g, hrFr]

/-- Size witness `EssentialFlowSize` for `essentialFlowInstance x.adj x.terminals x.vertex`. -/
private theorem essentialFlowSize_of_input (x : EssentialInput) :
    EssentialFlowSize (essentialFlowInstance x.adj x.terminals x.vertex)
      x.n x.m x.terminals.length where
  n_le := le_rfl
  m_le := by
    have hm := essentialFlowInstance_m x.adj x.terminals x.vertex
    dsimp only [EssentialInput.n]
    simp only [EssentialInput.m] at hm ⊢
    omega
  cap_le := essentialFlowInstance_maxCapacity_le x.adj x.terminals x.vertex
  cost_le := essentialFlowInstance_maxCost_le x.adj x.terminals x.vertex

/-! ## Proposition 3.2 -/

/-- Real-valued time bound combining the build, prep, and essential-routine instruction counts. -/
private theorem prop32_time_bound (F : FlowOracle) {x : EssentialInput} (hx : x.IsValid)
    {t_run T_ess : ℕ}
    (ht_le : t_run ≤ (8 * x.n + 9 * x.terminals.length + 7 * x.m + 35) + 3 + T_ess)
    (hT_ess : (T_ess : ℝ) ≤
      (flowCallConst F : ℝ) *
        (timeBound F.K F.ε (essentialFlowInstance x.adj x.terminals x.vertex) +
          (essentialFlowInstance x.adj x.terminals x.vertex).encode.length + 1) +
        (essRoutineOverhead x.n (edgeCount x.adj) x.terminals.length : ℝ)) :
    ((t_run + 1 : ℕ) : ℝ) ≤
      (flowCallConst F : ℝ) *
        timeBound F.K F.ε (essentialFlowInstance x.adj x.terminals x.vertex) +
      ((flowCallConst F : ℝ) * 27 + 566) * ((x.n : ℝ) + x.m + 1) := by
  have hk_le : x.terminals.length ≤ x.n := terminals_length_le_n hx
  let I := essentialFlowInstance x.adj x.terminals x.vertex
  have hlen_I : I.encode.length + 1 ≤ 27 * (x.n + x.m + 1) := by
    have hl := essentialFlowInstance_encode_length x.adj x.terminals x.vertex
    dsimp only [EssentialInput.n, I] at hl hk_le ⊢
    simp only [EssentialInput.m, edgeCount] at hl ⊢; omega
  have hov_le : (8 * x.n + 9 * x.terminals.length + 7 * x.m + 35) + 3 + 1 +
      essRoutineOverhead x.n (edgeCount x.adj) x.terminals.length ≤ 566 * (x.n + x.m + 1) := by
    unfold essRoutineOverhead; simp only [EssentialInput.m, edgeCount]; omega
  have ht1 : ((t_run + 1 : ℕ) : ℝ) ≤
      (((8 * x.n + 9 * x.terminals.length + 7 * x.m + 35) + 3 + T_ess + 1 : ℕ) : ℝ) :=
    Nat.cast_le.mpr (Nat.add_le_add_right ht_le 1)
  have hlen_R : (I.encode.length : ℝ) + 1 ≤ 27 * ((x.n : ℝ) + x.m + 1) := by exact_mod_cast hlen_I
  have hov_R : ((8 * x.n + 9 * x.terminals.length + 7 * x.m + 35) + 3 + 1 +
      essRoutineOverhead x.n (edgeCount x.adj) x.terminals.length : ℝ) ≤
      566 * ((x.n : ℝ) + x.m + 1) := by exact_mod_cast hov_le
  have hTcode_R :
      (((8 * x.n + 9 * x.terminals.length + 7 * x.m + 35) + 3 + T_ess + 1 : ℕ) : ℝ) =
      ((8 * x.n + 9 * x.terminals.length + 7 * x.m + 35) + 3 + 1 : ℝ) + (T_ess : ℝ) := by
    push_cast; ring
  have hmul := mul_le_mul_of_nonneg_left hlen_R (Nat.cast_nonneg (flowCallConst F))
  linarith

/-- **Proposition 3.2** (running time on the word RAM): assuming Theorem 1.1 of [BCKLPPSS23],
one deterministic word-RAM program computes the list of terminals essential for `v` in
`K * (n + m + 2) ^ (1 + ε (n + m))` instructions with `ε → 0`. -/
theorem proposition_3_2_time : Proposition32Statement := by
  intro hMCF
  obtain ⟨F⟩ := FlowOracle.ofStatement hMCF
  obtain ⟨K', ε', hwit⟩ := exists_prop32_time_bound (K := F.K) (C₁ := (flowCallConst F : ℝ))
    (C₂ := (flowCallConst F : ℝ) * 27 + 566) (by positivity) (by positivity) F.tendsto_ε
  refine ⟨essRoutineRegs F, (prop32Code F).program (EssReg.rOut F), 4 * F.c + 1, K', ε',
    ⟨by have := F.c_pos; omega, Code.isRandFree_program.mpr (isRandFree_prop32Code F),
      hwit.tendsto, ?_⟩⟩
  intro x hx w hw _
  obtain ⟨hfit_all, hfit_bits⟩ := prop32_fits F hx hw
  have hinit_comap : (Data.init x.words : Data (essRoutineRegs F)).comap (prop32BuildReg F) =
      (Data.init x.words : Data 12) := rfl
  obtain ⟨x₁, h1, ⟨hrg₁, hrv₁, hrfr₁, hg₁, hzero₁⟩, _⟩ := ExecWithin.rename_post
    (prop32BuildReg_injective F)
    (hinit_comap.symm ▸ buildGraphFromInputCode_spec hx (hfit_all.of_le (Nat.le_add_right _ _)))
  obtain ⟨x₂, h2, hm₂, hrg₂, hrv₂, hrfr₂⟩ := exec_prop32PrepEss F (W := w) hrg₁ hrv₁ hrfr₁
  obtain ⟨y, T_ess, h3, hpost, hT_ess⟩ := essentialRoutineCode_spec F (W := w)
    (by rw [hm₂]; exact hg₁) (RAM.EssentialInput.IsValid.graphValid hx) hx.vertex_lt
    hx.vertex_not_mem hrg₂ hrv₂ hrfr₂ le_rfl (by rw [hm₂]; exact hzero₁) hfit_all hfit_bits
  obtain ⟨t_run, ht_le, hex_run⟩ := (h1.seq (h2.seq h3)).mono
    (show (8 * x.n + 9 * x.terminals.length + 7 * x.m + 35) + (3 + T_ess) ≤
      (8 * x.n + 9 * x.terminals.length + 7 * x.m + 35) + 3 + T_ess by omega)
  let out := outputList y.mem (y.regs (EssReg.rOut F))
  have hfit_out : Fits w (y.regs (EssReg.rOut F) + out.length) :=
    hfit_all.of_le (by have := hpost.fr_eq; have := hpost.fr_le; dsimp only [out]; omega)
  have hess_list : x.IsEssentialList out :=
    { nodup := hpost.out_nodup
      lt := hpost.out_lt
      mem_iff := fun t v hv => by
        rw [show v = ⟨x.vertex, hx.vertex_lt⟩ from Fin.ext hv]; exact hpost.out_mem_iff t }
  have htime := prop32_time_bound F hx ht_le hT_ess
  have hasymp := hwit.bound (essentialFlowInstance x.adj x.terminals x.vertex) x.n x.m
    x.terminals.length (terminals_length_le_n hx) (essentialFlowSize_of_input x)
  exact ⟨out, t_run + 1, ⟨hex_run.executesList (EssReg.rOut F) hfit_out, hess_list,
    htime.trans hasymp⟩⟩

/-- Witness predicate asserting that an `EssentialInput` is valid and non-degenerate (has positive
vertex, edge, and terminal counts). -/
structure IsNonemptyEssentialInput (x : EssentialInput) : Prop where
  /-- The input instance is valid. -/
  isValid : x.IsValid
  /-- The graph has at least one vertex. -/
  n_pos : 0 < x.n
  /-- The graph has at least one edge. -/
  m_pos : 0 < x.m
  /-- The graph has at least one terminal. -/
  terminals_pos : 0 < x.terminals.length

/-- Non-vacuity witness for `Proposition32Statement`: a non-degenerate valid `EssentialInput` with
positive vertex, edge, and terminal counts (vertex `0` connected to terminal `1`). -/
theorem essentialInput_nonempty :
    ∃ x : EssentialInput, IsNonemptyEssentialInput x := by
  refine ⟨⟨[[1], []], [1], 0⟩, ⟨⟨?_, ?_, ?_, ?_, by decide, by decide⟩,
    by decide, by decide, by decide⟩⟩
  · decide
  · decide
  · decide
  · intro t ht
    simp only [List.mem_singleton] at ht
    subst ht
    rfl

end Papers.arxiv_2608_30945

end
