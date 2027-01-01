/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import CslibFrontier.Computability.WordRAM.Notation
public import Papers.arxiv_2608_30945.RAM.Lib.NumBasic
public import Papers.arxiv_2608_30945.RAM.SplitCost.Spec

import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.Linarith
import Papers.arxiv_2608_30945.RAM.SplitCost.SumWeights

/-!
# Decoding essential multiword costs into a single-word table on the word RAM

This file implements `DecodeEssCosts`: given a held essential-terminal CSR table `HoldsEssCSR`,
a terminal index lookup table `HoldsTermIdx`, and a multiword cost pointer table
`HoldsMultiCosts` where every essential cost satisfies `crt v t ≤ n`, it decodes only the
essential entries into a dense `n × k` table of single words (`HoldsWordCosts`) via `ReadWord`
in `((7 * numDigits ℓ n + 22) * k + 12) * ps.length + 7` instructions, without scanning any
non-essential cost.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.SplitCost

open Cslib.WordRAM
open Papers.arxiv_2608_30945.RAM.Lib

/-- Uniqueness of row/column coordinates for flat index `v * k + i` with `i < k`. -/
theorem eq_of_mul_add_eq {v₁ v₂ i₁ i₂ k : ℕ} (hi₁ : i₁ < k) (hi₂ : i₂ < k)
    (heq : v₁ * k + i₁ = v₂ * k + i₂) : v₁ = v₂ ∧ i₁ = i₂ := by
  have h1 : (v₁ * k + i₁) / k = v₁ := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi₁, Nat.zero_add]
  have h2 : (v₂ * k + i₂) / k = v₂ := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi₂, Nat.zero_add]
  have hv : v₁ = v₂ := h1.symm.trans ((congrArg (· / k) heq).trans h2)
  exact ⟨hv, by subst hv; omega⟩

/-- Bound `v * k + i < n * k` when `v < n` and `i < k`. -/
theorem mul_add_lt_mul {v i n k : ℕ} (hv : v < n) (hi : i < k) :
    v * k + i < n * k := by
  have h1 : (v + 1) * k ≤ n * k := Nat.mul_le_mul_right k hv
  rw [Nat.add_mul, one_mul] at h1
  omega

/-! ## `DecodeEssCosts`: decode essential multiword costs into single-word table -/

namespace DecodeEssCosts

/-- Number of vertices `n` (preserved). -/
abbrev nReg : Fin 27 := 0
/-- Number of terminals `k` (preserved). -/
abbrev kReg : Fin 27 := 1
/-- Limb width `ℓ` (preserved). -/
abbrev ell : Fin 27 := 2
/-- Number of non-terminals `|ps|` (preserved). -/
abbrev psLen : Fin 27 := 3
/-- Base address of `ps` (preserved). -/
abbrev psAddr : Fin 27 := 4
/-- CSR offset array for `ess` (preserved). -/
abbrev essOff : Fin 27 := 5
/-- CSR target array for `ess` (preserved). -/
abbrev essTgt : Fin 27 := 6
/-- Terminal index table `termIdx` (preserved). -/
abbrev termIdx : Fin 27 := 7
/-- Multiword cost pointer table `costPtr` (preserved). -/
abbrev costPtr : Fin 27 := 8
/-- Frontier address (advanced by `n * k`). -/
abbrev fr : Fin 27 := 9
/-- Output address of single-word cost table (initial `fr`). -/
abbrev outAddr : Fin 27 := 10
/-- Constant `1`. -/
abbrev one : Fin 27 := 11
/-- Outer loop index over `0 .. psLen - 1`. -/
abbrev iReg : Fin 27 := 12
/-- Current non-terminal `v = ps[i]`. -/
abbrev vReg : Fin 27 := 13
/-- Row offset `v * k`. -/
abbrev vkReg : Fin 27 := 14
/-- Inner loop index over `[essOff[i], essOff[i+1])`. -/
abbrev eReg : Fin 27 := 15
/-- Inner loop limit `essOff[i+1]`. -/
abbrev eEnd : Fin 27 := 16
/-- Terminal index `termIdx[t]`. -/
abbrev tiReg : Fin 27 := 17
/-- Scratch address/value register. -/
abbrev tmp : Fin 27 := 18

/-- Register bank for `ReadWord` (`19..26`). -/
@[expose] def rwBank : Fin 8 → Fin 27 := fun r => ⟨19 + r.1, by omega⟩

private theorem rwBank_injective : Function.Injective rwBank := fun _ _ h =>
  Fin.ext (by have := congrArg Fin.val h; simp only [rwBank] at this; omega)

/-- `ReadWord.addr` in the caller register file. -/
abbrev rwAddr : Fin 27 := rwBank ReadWord.addr
/-- `ReadWord.ell` in the caller register file. -/
abbrev rwEll : Fin 27 := rwBank ReadWord.ell
/-- `ReadWord.res` in the caller register file. -/
abbrev rwRes : Fin 27 := rwBank ReadWord.res

/-- Inner loop body: decode `crt v t` for edge `e` and store it at `outAddr + v * k + ti`. -/
@[expose] def innerBody : Code .standard 27 := ram[
  ⟪ram[ tmp ← essTgt + eReg; tmp ← *tmp; tmp ← termIdx + tmp; tiReg ← *tmp;
        tmp ← costPtr + vkReg; tmp ← tmp + tiReg; rwAddr ← *tmp; rwEll ← ell ]⟫;
  ⟪ReadWord.program.rename rwBank⟫;
  ⟪ram[ tmp ← outAddr + vkReg; tmp ← tmp + tiReg; *tmp ← rwRes; eReg ← eReg + one ]⟫ ]

/-- Outer loop body: iterate over all essential terminals of `ps[i]`. -/
@[expose] def outerBody : Code .standard 27 := ram[
  ⟪ram[ tmp ← psAddr + iReg; vReg ← *tmp; vkReg ← vReg * kReg;
        tmp ← essOff + iReg; eReg ← *tmp; tmp ← tmp + one; eEnd ← *tmp ]⟫;
  while eReg < eEnd do [ ⟪innerBody⟫ ];
  iReg ← iReg + one ]

/-- Decode essential costs `crt v t` (`≤ n`) into `outAddr[v * k + ti]`. -/
@[expose] def program : Code .standard 27 := ram[
  outAddr ← fr;
  one ← #1;
  tmp ← nReg * kReg;
  fr ← fr + tmp;
  iReg ← #0;
  while iReg < psLen do [ ⟪outerBody⟫ ] ]

theorem isRandFree : program.IsRandFree := by decide +kernel

/-- Postcondition of `DecodeEssCosts.program`. -/
structure Spec (x y : Data 27) (n k : ℕ) (ps ts : List ℕ) (ess : ℕ → List ℕ)
    (crt : ℕ → ℕ → ℕ) : Prop where
  /-- `nReg` is preserved. -/
  n_eq : y.regs nReg = x.regs nReg
  /-- `kReg` is preserved. -/
  k_eq : y.regs kReg = x.regs kReg
  /-- `ell` is preserved. -/
  ell_eq : y.regs ell = x.regs ell
  /-- `psLen` is preserved. -/
  psLen_eq : y.regs psLen = x.regs psLen
  /-- `outAddr` holds the initial frontier. -/
  out_eq : y.regs outAddr = x.regs fr
  /-- Frontier advances by `n * k`. -/
  fr_eq : y.regs fr = x.regs fr + n * k
  /-- `outAddr` holds single-word costs for all essential pairs. -/
  holds : HoldsWordCosts y.mem (x.regs fr) n k ps ts ess crt
  /-- Memory outside `[fr, fr + n * k)` is unchanged. -/
  frame : MemUnchangedOutside x.mem y.mem (x.regs fr) (x.regs fr + n * k)

/-- Bundled fixed parameters for `DecodeEssCosts` invariants. -/
private structure Fixed (n k ℓ pAddr eOff eTgt tIdx cPtr f₀ : ℕ) (ps : List ℕ)
    (s : Data 27) : Prop where
  n_eq : s.regs nReg = n
  k_eq : s.regs kReg = k
  ell_eq : s.regs ell = ℓ
  psLen_eq : s.regs psLen = ps.length
  psAddr_eq : s.regs psAddr = pAddr
  essOff_eq : s.regs essOff = eOff
  essTgt_eq : s.regs essTgt = eTgt
  termIdx_eq : s.regs termIdx = tIdx
  costPtr_eq : s.regs costPtr = cPtr
  out_eq : s.regs outAddr = f₀
  fr_eq : s.regs fr = f₀ + n * k
  one_eq : s.regs one = 1

/-- Partial decoding property up to outer index `i`. -/
private def DecodedUpTo (mem : ℕ → ℕ) (f₀ k : ℕ) (ps ts : List ℕ) (ess : ℕ → List ℕ)
    (crt : ℕ → ℕ → ℕ) (i : ℕ) : Prop :=
  ∀ p (hp : p < i) (hplen : p < ps.length) j (hj : j < ts.length),
    ts[j] ∈ ess ps[p] → mem (f₀ + ps[p] * k + j) = crt ps[p] ts[j]

/-- Outer loop invariant at index `i`. -/
private structure OuterInv (n k ℓ pAddr eOff eTgt tIdx cPtr f₀ : ℕ) (ps ts : List ℕ)
    (ess : ℕ → List ℕ) (crt : ℕ → ℕ → ℕ) (m₀ : ℕ → ℕ) (i : ℕ) (s : Data 27) : Prop where
  fixed : Fixed n k ℓ pAddr eOff eTgt tIdx cPtr f₀ ps s
  decoded : DecodedUpTo s.mem f₀ k ps ts ess crt i
  frame : MemUnchangedOutside m₀ s.mem f₀ (f₀ + n * k)

/-- Inner loop invariant at outer index `i` and CSR edge index `e`. -/
private structure InnerInv (n k ℓ pAddr eOff eTgt tIdx cPtr f₀ i : ℕ)
    (ps ts : List ℕ) (hi : i < ps.length) (ess : ℕ → List ℕ) (crt : ℕ → ℕ → ℕ) (m₀ : ℕ → ℕ)
    (e : ℕ) (s : Data 27) : Prop where
  fixed : Fixed n k ℓ pAddr eOff eTgt tIdx cPtr f₀ ps s
  i_eq : s.regs iReg = i
  v_eq : s.regs vReg = ps[i]'hi
  vk_eq : s.regs vkReg = ps[i]'hi * k
  eEnd_eq : s.regs eEnd = essOffset ps ess (i + 1)
  e_ge : essOffset ps ess i ≤ e
  decoded_prev : DecodedUpTo s.mem f₀ k ps ts ess crt i
  decoded_cur : ∀ r (hr : r < (ess (ps[i]'hi)).length), essOffset ps ess i + r < e →
    s.mem (f₀ + (ps[i]'hi) * k + ts.idxOf (ess (ps[i]'hi))[r]) =
      crt (ps[i]'hi) (ess (ps[i]'hi))[r]
  frame : MemUnchangedOutside m₀ s.mem f₀ (f₀ + n * k)

/-- Phase 1 of `DecodeEssCosts.innerBody`: look up `t`, `ti`, and `costPtr[v * k + ti]`. -/
private theorem inner_phase1 {n k ℓ pAddr eOff eTgt tIdx cPtr f₀ i w : ℕ}
    {ps ts : List ℕ} {hi : i < ps.length} {ess : ℕ → List ℕ} {crt : ℕ → ℕ → ℕ} {m₀ : ℕ → ℕ}
    {s : Data 27} (hs : InnerInv n k ℓ pAddr eOff eTgt tIdx cPtr f₀ i ps ts hi ess crt m₀
      (s.regs eReg) s)
    {t ti : ℕ} (ht_read : s.mem (eTgt + s.regs eReg) = t)
    (hti_read : s.mem (tIdx + t) = ti)
    (hcp_read : s.mem (cPtr + ps[i] * k + ti) = m₀ (cPtr + ps[i] * k + ti))
    (hf1 : Fits w (eTgt + s.regs eReg)) (hf2 : Fits w (tIdx + t))
    (hf3 : Fits w (cPtr + ps[i] * k)) (hf4 : Fits w (cPtr + ps[i] * k + ti)) :
    ∃ s₁, ExecWithin w
      (ram[ tmp ← essTgt + eReg; tmp ← *tmp; tmp ← termIdx + tmp; tiReg ← *tmp;
            tmp ← costPtr + vkReg; tmp ← tmp + tiReg; rwAddr ← *tmp; rwEll ← ell ] :
        Code .standard 27) s s₁ 8 ∧
      s₁.mem = s.mem ∧ s₁.regs tiReg = ti ∧
      s₁.regs rwAddr = m₀ (cPtr + ps[i] * k + ti) ∧ s₁.regs rwEll = ℓ ∧
      (∀ r : Fin 27, r.1 < 17 → s₁.regs r = s.regs r) := by
  refine WP.exists_execWithin ?_
  wram_exec [hs.fixed.essTgt_eq, hs.fixed.termIdx_eq, hs.fixed.costPtr_eq, hs.fixed.ell_eq,
    hs.vk_eq, ht_read, hti_read, hcp_read, hf1, hf2, hf3, hf4]
  refine ⟨rfl, by wram_simp, by wram_simp, by wram_simp, fun r hr => ?_⟩
  have h1 : r ≠ tmp := fun h => by subst h; simp only [tmp] at hr; omega
  have h2 : r ≠ tiReg := fun h => by subst h; simp only [tiReg] at hr; omega
  have h3 : r ≠ rwAddr := fun h => by
    subst h; simp only [rwAddr, rwBank, ReadWord.addr] at hr; omega
  have h4 : r ≠ rwEll := fun h => by
    subst h; simp only [rwEll, rwBank, ReadWord.ell] at hr; omega
  wram_simp [h1, h2, h3, h4]

/-- Helper: memory invariants of `InnerInv` after storing `crt ps[i] t` at `f₀ + ps[i] * k + ti`.
-/
private theorem inner_phase3_mem {n k ℓ pAddr eOff eTgt tIdx cPtr f₀ i e r : ℕ}
    {ps ts : List ℕ} {hi : i < ps.length} {ess : ℕ → List ℕ} {crt : ℕ → ℕ → ℕ} {m₀ : ℕ → ℕ}
    {s : Data 27} (hk_eq : ts.length = k) (hps_lt : ∀ v ∈ ps, v < n)
    (hr : r < (ess ps[i]).length) (he_eq : e = essOffset ps ess i + r)
    (ht_mem : (ess ps[i])[r] ∈ ts)
    (hs : InnerInv n k ℓ pAddr eOff eTgt tIdx cPtr f₀ i ps ts hi ess crt m₀ e s) :
    let t := (ess ps[i])[r]
    let ti := ts.idxOf t
    let m' := Function.update s.mem (f₀ + ps[i] * k + ti) (crt ps[i] t)
    (∀ p < i, ∀ (hp : p < ps.length) j (hj : j < ts.length),
      ts[j] ∈ ess ps[p] → m' (f₀ + ps[p] * k + j) = crt ps[p] ts[j]) ∧
    (∀ r' (hr' : r' < (ess ps[i]).length), essOffset ps ess i + r' < e + 1 →
      m' (f₀ + ps[i] * k + ts.idxOf (ess ps[i])[r']) = crt ps[i] (ess ps[i])[r']) ∧
    MemUnchangedOutside m₀ m' f₀ (f₀ + n * k) := by
  set t := (ess ps[i])[r]
  set ti := ts.idxOf t
  have hti_lt : ti < k := hk_eq ▸ List.idxOf_lt_length_of_mem ht_mem
  have hts_ti : ts[ti]'(hk_eq.symm ▸ hti_lt) = t :=
    List.getElem_idxOf (List.idxOf_lt_length_of_mem ht_mem)
  refine ⟨?_, ?_, ?_⟩
  · intro p hp hplen j hj hmem
    by_cases haddr : f₀ + ps[p] * k + j = f₀ + ps[i] * k + ti
    · obtain ⟨hv_eq, hj_eq⟩ := eq_of_mul_add_eq (v₁ := ps[p]) (v₂ := ps[i]) (hk_eq ▸ hj) hti_lt
        (by omega)
      rw [haddr, Function.update_self, hv_eq]; congr 1
      simpa only [hj_eq] using hts_ti.symm
    · rw [Function.update_of_ne haddr]; exact hs.decoded_prev p hp hplen j hj hmem
  · intro r' hr' hlt'
    by_cases hcur : r' = r
    · subst hcur; rw [Function.update_self]
    · by_cases haddr : f₀ + ps[i] * k + ts.idxOf (ess ps[i])[r'] = f₀ + ps[i] * k + ti
      · have hti_eq : ts.idxOf (ess ps[i])[r'] = ti := by omega
        have hget : (ess ps[i])[r'] = t := by
          have hmem' : (ess ps[i])[r'] ∈ ts := List.idxOf_lt_length_iff.mp (by omega)
          have hg1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem')
          rw [← hg1]; simpa only [hti_eq] using hts_ti
        rw [haddr, Function.update_self, hget]
      · rw [Function.update_of_ne haddr]; exact hs.decoded_cur r' hr' (by omega)
  · have hv_lt : ps[i] < n := hps_lt ps[i] (List.getElem_mem hi)
    have hidx_lt : ps[i] * k + ti < n * k := mul_add_lt_mul hv_lt hti_lt
    exact hs.frame.update (by omega) (by omega)

/-- Phase 3 of `DecodeEssCosts.innerBody`: write `crt v t` into `outAddr + v * k + ti` and
increment `eReg`. -/
private theorem inner_phase3 {n k ℓ pAddr eOff eTgt tIdx cPtr f₀ i e r w : ℕ}
    {ps ts : List ℕ} {hi : i < ps.length} {ess : ℕ → List ℕ} {crt : ℕ → ℕ → ℕ} {m₀ : ℕ → ℕ}
    {s s₂ : Data 27} (hk_eq : ts.length = k)
    (hps_lt : ∀ v ∈ ps, v < n)
    (hr : r < (ess ps[i]).length) (he_eq : e = essOffset ps ess i + r)
    (ht_mem : (ess ps[i])[r] ∈ ts)
    (hs : InnerInv n k ℓ pAddr eOff eTgt tIdx cPtr f₀ i ps ts hi ess crt m₀ e s)
    (he_reg : s.regs eReg = e)
    (hs2_mem : s₂.mem = s.mem) (hs2_ti : s₂.regs tiReg = ts.idxOf (ess ps[i])[r])
    (hs2_res : s₂.regs rwRes = crt ps[i] (ess ps[i])[r])
    (hs2_low : ∀ q : Fin 27, q.1 < 17 → s₂.regs q = s.regs q)
    (hf1 : Fits w (f₀ + ps[i] * k))
    (hf2 : Fits w (f₀ + ps[i] * k + ts.idxOf (ess ps[i])[r])) (hf3 : Fits w (e + 1)) :
    ∃ z, ExecWithin w
      (ram[ tmp ← outAddr + vkReg; tmp ← tmp + tiReg; *tmp ← rwRes; eReg ← eReg + one ] :
        Code .standard 27) s₂ z 4 ∧
      InnerInv n k ℓ pAddr eOff eTgt tIdx cPtr f₀ i ps ts hi ess crt m₀ (e + 1) z ∧
      z.regs eReg = e + 1 := by
  have h2out : s₂.regs outAddr = f₀ := (hs2_low outAddr (by decide)).trans hs.fixed.out_eq
  have h2vk : s₂.regs vkReg = ps[i] * k := (hs2_low vkReg (by decide)).trans hs.vk_eq
  have h2one : s₂.regs one = 1 := (hs2_low one (by decide)).trans hs.fixed.one_eq
  have h2e : s₂.regs eReg = e := (hs2_low eReg (by decide)).trans he_reg
  obtain ⟨hprev, hcur, hfr⟩ := inner_phase3_mem hk_eq hps_lt hr he_eq ht_mem hs
  refine WP.exists_execWithin ?_
  wram_exec [h2out, h2vk, h2one, h2e, hs2_ti, hs2_res, hf1, hf2, hf3]
  exact ⟨⟨⟨by wram_simp [(hs2_low nReg (by decide)).trans hs.fixed.n_eq],
      by wram_simp [(hs2_low kReg (by decide)).trans hs.fixed.k_eq],
      by wram_simp [(hs2_low ell (by decide)).trans hs.fixed.ell_eq],
      by wram_simp [(hs2_low psLen (by decide)).trans hs.fixed.psLen_eq],
      by wram_simp [(hs2_low psAddr (by decide)).trans hs.fixed.psAddr_eq],
      by wram_simp [(hs2_low essOff (by decide)).trans hs.fixed.essOff_eq],
      by wram_simp [(hs2_low essTgt (by decide)).trans hs.fixed.essTgt_eq],
      by wram_simp [(hs2_low termIdx (by decide)).trans hs.fixed.termIdx_eq],
      by wram_simp [(hs2_low costPtr (by decide)).trans hs.fixed.costPtr_eq],
      by wram_simp [h2out],
      by wram_simp [(hs2_low fr (by decide)).trans hs.fixed.fr_eq], by wram_simp [h2one]⟩,
    by wram_simp [(hs2_low iReg (by decide)).trans hs.i_eq],
    by wram_simp [(hs2_low vReg (by decide)).trans hs.v_eq],
    by wram_simp [h2vk],
    by wram_simp [(hs2_low eEnd (by decide)).trans hs.eEnd_eq],
    by have := hs.e_ge; omega,
    fun p hp hplen j hj hmem => by
      simp only [Data.set_mem, Data.write_mem, hs2_mem]; exact hprev p hp hplen j hj hmem,
    fun r' hr' hlt' => by
      simp only [Data.set_mem, Data.write_mem, hs2_mem]; exact hcur r' hr' hlt',
    by wram_simp [hs2_mem]; exact hfr⟩, by wram_simp⟩

/-- Phase 2 of `DecodeEssCosts.innerBody`: invoke `ReadWord.program` to decode `crt v t`. -/
private theorem inner_phase2 {n k ℓ pAddr eOff eTgt tIdx cPtr f₀ i e w : ℕ}
    {ps ts : List ℕ} {hi : i < ps.length} {ess : ℕ → List ℕ} {crt : ℕ → ℕ → ℕ} {m₀ : ℕ → ℕ}
    {s s₁ : Data 27} {t ti : ℕ} (hℓ : 1 ≤ ℓ) (hn_le : n ≤ f₀) (hcrt_n : crt ps[i] t ≤ n)
    (hs : InnerInv n k ℓ pAddr eOff eTgt tIdx cPtr f₀ i ps ts hi ess crt m₀ e s)
    (hcost : HoldsNum m₀ (m₀ (cPtr + ps[i] * k + ti)) ℓ (crt ps[i] t) ∧
      m₀ (cPtr + ps[i] * k + ti) + (encodeNum ℓ (crt ps[i] t)).length ≤ f₀)
    (hfit : Fits w (f₀ + n * k))
    (hs1_mem : s₁.mem = s.mem) (hs1_ti : s₁.regs tiReg = ti)
    (hs1_addr : s₁.regs rwAddr = m₀ (cPtr + ps[i] * k + ti))
    (hs1_ell : s₁.regs rwEll = ℓ) (hs1_low : ∀ q : Fin 27, q.1 < 17 → s₁.regs q = s.regs q) :
    ∃ s₂, ExecWithin w (ReadWord.program.rename rwBank) s₁ s₂ (7 * numDigits ℓ n + 8) ∧
      s₂.mem = s.mem ∧ s₂.regs tiReg = ti ∧ s₂.regs rwRes = crt ps[i] t ∧
      (∀ q : Fin 27, q.1 < 17 → s₂.regs q = s.regs q) := by
  have hc_holds : HoldsNum s.mem (m₀ (cPtr + ps[i] * k + ti)) ℓ (crt ps[i] t) :=
    hcost.left.of_memUnchangedOutside_left hs.frame (by
      have := hcost.right; rw [encodeNum_length] at this; omega)
  have hrw := ReadWord.exec (w := w) (v := crt ps[i] t) (s₁.comap rwBank)
    (by rw [Data.comap_mem, Data.comap_regs, Data.comap_regs, hs1_mem, hs1_addr, hs1_ell]
        exact hc_holds)
    (hfit.of_le (by omega))
    (by rw [Data.comap_regs, Data.comap_regs, hs1_addr, hs1_ell]
        exact hfit.of_le (by have := hcost.right; rw [encodeNum_length] at this; omega))
  obtain ⟨s₂, hs2, hs2_spec, hs2_frame⟩ := ExecWithin.rename_post rwBank_injective hrw
  have hnd : numDigits ℓ (crt ps[i] t) ≤ numDigits ℓ n := numDigits_le_of_le hℓ hcrt_n
  have hs2_w : ExecWithin w (ReadWord.program.rename rwBank) s₁ s₂
      (7 * numDigits ℓ (crt ps[i] t) + 8) := by
    simpa only [Data.comap_regs, hs1_ell] using hs2
  exact ⟨s₂, hs2_w.mono (by omega), hs2_spec.mem.trans hs1_mem,
    by rw [hs2_frame tiReg fun p h => by
         have := congrArg Fin.val h; simp only [rwBank, tiReg] at this; omega, hs1_ti],
    hs2_spec.res_eq,
    fun q hq => by
      rw [hs2_frame q fun p h => by have := congrArg Fin.val h; simp only [rwBank] at this; omega,
        hs1_low q hq]⟩

/-- One iteration of `DecodeEssCosts.innerBody` takes at most `7 * numDigits ℓ n + 20` steps. -/
private theorem inner_body_spec {n k ℓ pAddr eOff eTgt tIdx cPtr f₀ i w : ℕ}
    {ps ts : List ℕ} {hi : i < ps.length} {ess : ℕ → List ℕ} {crt : ℕ → ℕ → ℕ} {m₀ : ℕ → ℕ}
    (hk_eq : ts.length = k) (hℓ : 1 ≤ ℓ) (hts_lt : ∀ t ∈ ts, t < n)
    (hps_lt : ∀ v ∈ ps, v < n) (hess_sub : ∀ v ∈ ps, ∀ t ∈ ess v, t ∈ ts)
    (hcrt_le : ∀ v ∈ ps, ∀ t ∈ ess v, crt v t ≤ n)
    (hess : HoldsEssCSR m₀ pAddr eOff eTgt ps ess) (hess_tgt_le : eTgt + essTotal ps ess ≤ f₀)
    (htidx : HoldsTermIdx m₀ tIdx n ts) (htidx_le : tIdx + n ≤ f₀)
    (hcosts : HoldsMultiCosts m₀ cPtr n k ℓ f₀ ps ts ess crt)
    (hfit : Fits w (f₀ + n * k))
    {s : Data 27} (hs : InnerInv n k ℓ pAddr eOff eTgt tIdx cPtr f₀ i ps ts hi ess crt m₀
      (s.regs eReg) s)
    (hlt : s.regs eReg < essOffset ps ess (i + 1)) :
    ∃ z, ExecWithin w innerBody s z (7 * numDigits ℓ n + 20) ∧
      InnerInv n k ℓ pAddr eOff eTgt tIdx cPtr f₀ i ps ts hi ess crt m₀ (s.regs eReg + 1) z ∧
      z.regs eReg = s.regs eReg + 1 := by
  set e := s.regs eReg with he_def
  set r := e - essOffset ps ess i
  have hsucc := essOffset_succ (ess := ess) hi
  have hr : r < (ess ps[i]).length := by have := hs.e_ge; omega
  have he_eq : e = essOffset ps ess i + r := by have := hs.e_ge; omega
  have he_tot : e < essTotal ps ess := lt_of_lt_of_le hlt (essOffset_le_essTotal ps ess (i + 1))
  set t := (ess ps[i])[r]
  have hv_mem : ps[i] ∈ ps := List.getElem_mem hi
  have hv_lt : ps[i] < n := hps_lt ps[i] hv_mem
  have ht_ess : t ∈ ess ps[i] := List.getElem_mem hr
  have ht_ts : t ∈ ts := hess_sub ps[i] hv_mem t ht_ess
  have ht_lt : t < n := hts_lt t ht_ts
  set ti := ts.idxOf t
  have hti_lt_ts : ti < ts.length := List.idxOf_lt_length_of_mem ht_ts
  have hti_lt : ti < k := hk_eq ▸ hti_lt_ts
  have hts_ti : ts[ti]'hti_lt_ts = t := List.getElem_idxOf hti_lt_ts
  have hcost_entry := hcosts.at_ess ps[i] hv_mem hv_lt ti hti_lt_ts hti_lt (hts_ti.symm ▸ ht_ess)
  rw [hts_ti] at hcost_entry
  have ht_read : s.mem (eTgt + e) = t := by
    rw [hs.frame.eq_of_lt (by omega), he_eq]; exact hess.target_at hi hr
  have hti_read : s.mem (tIdx + t) = ti := by
    rw [hs.frame.eq_of_lt (by omega)]; exact htidx.at_mem hts_lt ht_ts
  have hidx_lt : ps[i] * k + ti < n * k := mul_add_lt_mul hv_lt hti_lt
  have hcp_read : s.mem (cPtr + ps[i] * k + ti) = m₀ (cPtr + ps[i] * k + ti) :=
    hs.frame.eq_of_lt (by have := hcosts.arr_le; omega)
  obtain ⟨s₁, hs1, hs1_mem, hs1_ti, hs1_addr, hs1_ell, hs1_low⟩ :=
    inner_phase1 hs ht_read hti_read hcp_read (hfit.of_le (by omega)) (hfit.of_le (by omega))
      (hfit.of_le (by have := hcosts.arr_le; omega)) (hfit.of_le (by have := hcosts.arr_le; omega))
  obtain ⟨s₂, hs2, hs2_mem, hs2_ti, hs2_res, hs2_low⟩ := inner_phase2 hℓ (by omega)
    (hcrt_le ps[i] hv_mem t ht_ess) hs hcost_entry hfit hs1_mem hs1_ti hs1_addr hs1_ell hs1_low
  obtain ⟨z, hz, hinv, he_next⟩ := inner_phase3 hk_eq hps_lt hr he_eq ht_ts hs he_def.symm
    hs2_mem hs2_ti hs2_res hs2_low (hfit.of_le (by omega))
    (hfit.of_le (by dsimp only [ti, t] at hidx_lt; omega)) (hfit.of_le (by omega))
  exact ⟨z, (hs1.seq (hs2.seq hz)).mono (by omega), hinv, he_next⟩

/-- Setup phase of `DecodeEssCosts.outerBody`: load `v = ps[i]`, `vk = v * k`, `e`, `eEnd`. -/
private theorem outer_setup {n k ℓ pAddr eOff eTgt tIdx cPtr f₀ i w : ℕ}
    {ps ts : List ℕ} {ess : ℕ → List ℕ} {crt : ℕ → ℕ → ℕ} {m₀ : ℕ → ℕ} {s : Data 27}
    (hi : i < ps.length)
    (hs : OuterInv n k ℓ pAddr eOff eTgt tIdx cPtr f₀ ps ts ess crt m₀ i s)
    (hi_eq : s.regs iReg = i)
    (hv_read : s.mem (pAddr + i) = ps[i])
    (he0_read : s.mem (eOff + i) = essOffset ps ess i)
    (he1_read : s.mem (eOff + i + 1) = essOffset ps ess (i + 1))
    (hf1 : Fits w (pAddr + i)) (hf2 : Fits w (ps[i] * k))
    (hf3 : Fits w (eOff + i + 1)) :
    ∃ s₁, ExecWithin w
      (ram[ tmp ← psAddr + iReg; vReg ← *tmp; vkReg ← vReg * kReg;
            tmp ← essOff + iReg; eReg ← *tmp; tmp ← tmp + one; eEnd ← *tmp ] :
        Code .standard 27) s s₁ 7 ∧
      InnerInv n k ℓ pAddr eOff eTgt tIdx cPtr f₀ i ps ts hi ess crt m₀
        (essOffset ps ess i) s₁ ∧
      s₁.regs eReg = essOffset ps ess i := by
  have hf_e0 : Fits w (eOff + i) := hf3.of_le (by omega)
  refine WP.exists_execWithin ?_
  wram_exec [hs.fixed.psAddr_eq, hs.fixed.k_eq, hs.fixed.essOff_eq, hs.fixed.one_eq, hi_eq,
    hv_read, he0_read, he1_read, hf1, hf2, hf_e0, hf3]
  refine ⟨⟨⟨by wram_simp [hs.fixed.n_eq], by wram_simp [hs.fixed.k_eq],
    by wram_simp [hs.fixed.ell_eq], by wram_simp [hs.fixed.psLen_eq],
    by wram_simp [hs.fixed.psAddr_eq], by wram_simp [hs.fixed.essOff_eq],
    by wram_simp [hs.fixed.essTgt_eq], by wram_simp [hs.fixed.termIdx_eq],
    by wram_simp [hs.fixed.costPtr_eq], by wram_simp [hs.fixed.out_eq],
    by wram_simp [hs.fixed.fr_eq], by wram_simp [hs.fixed.one_eq]⟩,
    by wram_simp [hi_eq], by wram_simp, by wram_simp, by wram_simp, le_rfl,
    hs.decoded, fun _ _ hlt => by omega, hs.frame⟩, by wram_simp⟩

/-- Finish step of `DecodeEssCosts.outerBody`: increment `iReg` and lift `InnerInv` to
`OuterInv (i + 1)`. -/
private theorem outer_finish {n k ℓ pAddr eOff eTgt tIdx cPtr f₀ i w : ℕ}
    {ps ts : List ℕ} {hi : i < ps.length} {ess : ℕ → List ℕ} {crt : ℕ → ℕ → ℕ} {m₀ : ℕ → ℕ}
    {s₂ : Data 27} (hts_nodup : ts.Nodup) (hf_i1 : Fits w (i + 1))
    (hinv2 : InnerInv n k ℓ pAddr eOff eTgt tIdx cPtr f₀ i ps ts hi ess crt m₀
      (essOffset ps ess (i + 1)) s₂) :
    ∃ z, ExecWithin w (ram[ iReg ← iReg + one ] : Code .standard 27) s₂ z 1 ∧
      OuterInv n k ℓ pAddr eOff eTgt tIdx cPtr f₀ ps ts ess crt m₀ (i + 1) z ∧
      z.regs iReg = i + 1 := by
  have hsucc := essOffset_succ (ess := ess) hi
  refine WP.exists_execWithin ?_
  wram_exec [hinv2.i_eq, hinv2.fixed.one_eq, hf_i1]
  refine ⟨⟨⟨by wram_simp [hinv2.fixed.n_eq], by wram_simp [hinv2.fixed.k_eq],
    by wram_simp [hinv2.fixed.ell_eq], by wram_simp [hinv2.fixed.psLen_eq],
    by wram_simp [hinv2.fixed.psAddr_eq], by wram_simp [hinv2.fixed.essOff_eq],
    by wram_simp [hinv2.fixed.essTgt_eq], by wram_simp [hinv2.fixed.termIdx_eq],
    by wram_simp [hinv2.fixed.costPtr_eq], by wram_simp [hinv2.fixed.out_eq],
    by wram_simp [hinv2.fixed.fr_eq], by wram_simp [hinv2.fixed.one_eq]⟩,
    ?_, hinv2.frame⟩, by wram_simp⟩
  intro p hp hplen j hj hmem
  by_cases hpi : p < i
  · exact hinv2.decoded_prev p hpi hplen j hj hmem
  · have hpeq : p = i := by omega
    subst hpeq
    obtain ⟨r, hr, hget⟩ := List.getElem_of_mem hmem
    have hidx_lt := List.idxOf_lt_length_of_mem (List.getElem_mem hj)
    have hidx_ts : ts.idxOf ts[j] = j :=
      (hts_nodup.getElem_inj_iff (i := ts.idxOf ts[j]) (j := j) (hi := hidx_lt) (hj := hj)).mp
        (List.getElem_idxOf hidx_lt)
    have hcur := hinv2.decoded_cur r hr (by omega)
    rwa [hget, hidx_ts] at hcur

/-- One iteration of `DecodeEssCosts.outerBody` takes at most `(7 * numDigits ℓ n + 22) * k + 10`
instructions. -/
private theorem outer_body_spec {n k ℓ pAddr eOff eTgt tIdx cPtr f₀ w : ℕ}
    {ps ts : List ℕ} {ess : ℕ → List ℕ} {crt : ℕ → ℕ → ℕ} {m₀ : ℕ → ℕ}
    (hk_eq : ts.length = k) (hℓ : 1 ≤ ℓ) (hts_lt : ∀ t ∈ ts, t < n) (hts_nodup : ts.Nodup)
    (hps_lt : ∀ v ∈ ps, v < n) (hess_sub : ∀ v ∈ ps, ∀ t ∈ ess v, t ∈ ts)
    (hess_len : ∀ v ∈ ps, (ess v).length ≤ k)
    (hcrt_le : ∀ v ∈ ps, ∀ t ∈ ess v, crt v t ≤ n)
    (hess : HoldsEssCSR m₀ pAddr eOff eTgt ps ess)
    (hps_le : pAddr + ps.length ≤ f₀)
    (hess_off_le : eOff + (ps.length + 1) ≤ f₀)
    (hess_tgt_le : eTgt + essTotal ps ess ≤ f₀)
    (htidx : HoldsTermIdx m₀ tIdx n ts) (htidx_le : tIdx + n ≤ f₀)
    (hcosts : HoldsMultiCosts m₀ cPtr n k ℓ f₀ ps ts ess crt)
    (hfit : Fits w (f₀ + n * k))
    {s : Data 27} (hs : OuterInv n k ℓ pAddr eOff eTgt tIdx cPtr f₀ ps ts ess crt m₀
      (s.regs iReg) s)
    (hlt : s.regs iReg < ps.length) :
    ∃ z, ExecWithin w outerBody s z ((7 * numDigits ℓ n + 22) * k + 10) ∧
      OuterInv n k ℓ pAddr eOff eTgt tIdx cPtr f₀ ps ts ess crt m₀ (s.regs iReg + 1) z ∧
      z.regs iReg = s.regs iReg + 1 := by
  set i := s.regs iReg with hi_def
  have hv_lt : ps[i] < n := hps_lt ps[i] (List.getElem_mem hlt)
  have hv_read : s.mem (pAddr + i) = ps[i] := by
    rw [hs.frame.eq_of_lt (by omega)]; exact hess.ps_holds.get i hlt
  have he0_read : s.mem (eOff + i) = essOffset ps ess i := by
    rw [hs.frame.eq_of_lt (by omega)]; exact hess.offs i (by omega)
  have he1_read : s.mem (eOff + i + 1) = essOffset ps ess (i + 1) := by
    rw [hs.frame.eq_of_lt (by omega), Nat.add_assoc]; exact hess.offs (i + 1) (by omega)
  have hvk_le : ps[i] * k ≤ n * k := Nat.mul_le_mul_right k hv_lt.le
  obtain ⟨s₁, hs1, hinv1, he1⟩ := outer_setup hlt hs hi_def.symm hv_read he0_read he1_read
    (hfit.of_le (by omega)) (hfit.of_le (by omega)) (hfit.of_le (by omega))
  have hsucc := essOffset_succ (ess := ess) hlt
  obtain ⟨s₂, hs2, hinv2, _⟩ := ExecWithin.loop_count (w := w) (N := essOffset ps ess (i + 1))
    (T := 7 * numDigits ℓ n + 20) (x := s₁) (index := eReg) (limit := eEnd) (body := innerBody)
    (InnerInv n k ℓ pAddr eOff eTgt tIdx cPtr f₀ i ps ts hlt ess crt m₀)
    (fun _ ht => ht.eEnd_eq)
    (fun _ ht hlt' => inner_body_spec hk_eq hℓ hts_lt hps_lt hess_sub hcrt_le hess
      hess_tgt_le htidx htidx_le hcosts hfit ht hlt')
    (by rw [he1]; omega) (he1 ▸ hinv1)
  obtain ⟨z, hz, hout, hi_next⟩ := outer_finish hts_nodup (hfit.of_le (by omega)) hinv2
  have hdiff : essOffset ps ess (i + 1) - s₁.regs eReg ≤ k := by
    rw [he1]; have := hess_len ps[i] (List.getElem_mem hlt); omega
  have hmul : (essOffset ps ess (i + 1) - s₁.regs eReg) * (7 * numDigits ℓ n + 20 + 2) ≤
      (7 * numDigits ℓ n + 22) * k := by
    rw [Nat.mul_comm (7 * numDigits ℓ n + 22)]; exact Nat.mul_le_mul_right _ hdiff
  exact ⟨z, (hs1.seq (hs2.seq hz)).mono (by omega), hout, hi_next⟩

/-- `DecodeEssCosts.program` decodes `crt v t` (`≤ n`) on all essential pairs into a dense
`n × k` table of single words in `((7 * numDigits ℓ n + 22) * k + 12) * ps.length + 7` steps. -/
theorem exec {w n k : ℕ} {ps ts : List ℕ} {ess : ℕ → List ℕ} {crt : ℕ → ℕ → ℕ} (x : Data 27)
    (hn : x.regs nReg = n) (hk : x.regs kReg = k) (hk_eq : ts.length = k)
    (hpsLen : x.regs psLen = ps.length) (hℓ : 1 ≤ x.regs ell)
    (hts_lt : ∀ t ∈ ts, t < n) (hts_nodup : ts.Nodup)
    (hps_lt : ∀ v ∈ ps, v < n) (hess_sub : ∀ v ∈ ps, ∀ t ∈ ess v, t ∈ ts)
    (hess_len : ∀ v ∈ ps, (ess v).length ≤ k)
    (hcrt_le : ∀ v ∈ ps, ∀ t ∈ ess v, crt v t ≤ n)
    (hess : HoldsEssCSR x.mem (x.regs psAddr) (x.regs essOff) (x.regs essTgt) ps ess)
    (hps_le : x.regs psAddr + ps.length ≤ x.regs fr)
    (hess_off_le : x.regs essOff + (ps.length + 1) ≤ x.regs fr)
    (hess_tgt_le : x.regs essTgt + essTotal ps ess ≤ x.regs fr)
    (htidx : HoldsTermIdx x.mem (x.regs termIdx) n ts)
    (htidx_le : x.regs termIdx + n ≤ x.regs fr)
    (hcosts : HoldsMultiCosts x.mem (x.regs costPtr) n k (x.regs ell) (x.regs fr) ps ts ess crt)
    (hfit : Fits w (x.regs fr + n * k)) (hfit1 : Fits w 1) :
    ∃ y, ExecWithin w program x y
        (((7 * numDigits (x.regs ell) n + 22) * k + 12) * ps.length + 7) ∧
      Spec x y n k ps ts ess crt := by
  have hfit_nk : Fits w (n * k) := hfit.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold program
  wram_exec [hn, hk, hfit1, hfit_nk, hfit]
  refine WP.name fun s hs => ?_
  have hloop := ExecWithin.loop_count (w := w) (N := ps.length)
    (T := (7 * numDigits (x.regs ell) n + 22) * k + 10)
    (x := s) (index := iReg) (limit := psLen) (body := outerBody)
    (OuterInv n k (x.regs ell) (x.regs psAddr) (x.regs essOff) (x.regs essTgt)
      (x.regs termIdx) (x.regs costPtr) (x.regs fr) ps ts ess crt x.mem)
    (fun _ ht => ht.fixed.psLen_eq)
    (fun _ ht hlt => outer_body_spec hk_eq hℓ hts_lt hts_nodup hps_lt hess_sub hess_len hcrt_le
      hess hps_le hess_off_le hess_tgt_le htidx htidx_le hcosts hfit ht hlt)
    (by rw [hs]; wram_simp; exact Nat.zero_le _)
    (by
      rw [hs]
      refine ⟨⟨by wram_simp [hn], by wram_simp [hk], by wram_simp, by wram_simp [hpsLen],
        by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
        by wram_simp, by wram_simp⟩,
        fun _ hp => by wram_simp at hp,
        by wram_simp; exact MemUnchangedOutside.refl x.mem (x.regs fr) (x.regs fr + n * k)⟩)
  refine WP.of_spec hloop fun y ⟨hy, _⟩ => ?_
  have hs0 : s.regs iReg = 0 := by rw [hs]; wram_simp
  have hT : (ps.length - s.regs iReg) * ((7 * numDigits (x.regs ell) n + 22) * k + 10 + 2) +
      2 + 1 + 1 + 1 + 1 + 1 ≤ ((7 * numDigits (x.regs ell) n + 22) * k + 12) * ps.length + 7 := by
    have h12 : (7 * numDigits (x.regs ell) n + 22) * k + 10 + 2 =
        (7 * numDigits (x.regs ell) n + 22) * k + 12 := by omega
    rw [hs0, Nat.sub_zero, h12, Nat.mul_comm ps.length]
  refine ⟨hT, hy.fixed.n_eq.trans hn.symm, hy.fixed.k_eq.trans hk.symm, hy.fixed.ell_eq,
    hy.fixed.psLen_eq.trans hpsLen.symm, hy.fixed.out_eq, hy.fixed.fr_eq, ?_, hy.frame⟩
  refine ⟨fun v hv _ j hj _ hmem => ?_⟩
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hv
  exact hy.decoded p hp hp j hj hmem

end DecodeEssCosts

end Papers.arxiv_2608_30945.RAM.SplitCost
