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

import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Setup routines for Proposition 3.6 on the word RAM

Implements and verifies three setup subroutines used before encoding `splitCostFlowInstance`:

* `CollectNonterms`: scans the `n`-word terminal indicator array `isTerm[0 .. n - 1]` and writes
  the non-terminal list `(List.range n).filter (· ∉ ts)` contiguously at `fr` in `10 * n + 8`
  instructions.
* `BuildTermIdx`: allocates an `n`-word lookup table at `fr` and populates `termIdx[ts[i]] = i`
  for `i < k` in `7 * k + 8` instructions (`HoldsTermIdx`).
* `ComputeMinCaps`: given `k` pointers to base-`2 ^ ℓ` capacities `caps[i]` and a pointer to the
  total non-terminal weight `W`, writes the `k`-word pointer array `minCapPtr[i]` selecting
  `min caps[i] W` via `RAM.Lib.MinAddr`, in `(13 * numDigits ℓ W + 32) * k + 8` instructions.

## References

* M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani, S. Mohammadkhani, *Breaking the Exponential
  Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem*, arXiv:2608.30945v1.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.SplitCost

open Cslib.WordRAM
open Papers.arxiv_2608_30945.RAM.Lib

/-! ## `CollectNonterms`: collect `(List.range n).filter (· ∉ ts)` at the frontier -/

namespace CollectNonterms

/-- Vertex count `n` (preserved). -/
abbrev nReg : Fin 9 := 0
/-- Base address of `isTerm[0 .. n - 1]` (preserved). -/
abbrev isTermPtr : Fin 9 := 1
/-- Frontier address (advanced by `ps.length`). -/
abbrev fr : Fin 9 := 2
/-- Output: base address of written non-terminal list (initial `fr`). -/
abbrev psAddr : Fin 9 := 3
/-- Output: number of non-terminals `ps.length`. -/
abbrev psLen : Fin 9 := 4
/-- Constant `0`. -/
abbrev zero : Fin 9 := 5
/-- Constant `1`. -/
abbrev one : Fin 9 := 6
/-- Loop index `v = 0 .. n - 1`. -/
abbrev idx : Fin 9 := 7
/-- Scratch register for `isTerm[v]`. -/
abbrev tmp : Fin 9 := 8

/-- Loop body: if `isTerm[idx] = 0`, append `idx` to `ps` at `fr`. -/
@[expose] def body : Code .standard 9 := ram[
  tmp ← isTermPtr + idx;
  tmp ← *tmp;
  if tmp = zero then [
    *fr ← idx;
    fr ← fr + one;
    psLen ← psLen + one
  ] else [
    tmp ← tmp
  ];
  idx ← idx + one ]

/-- Collect all non-terminals `v < n` with `isTerm[v] = 0` at `fr`. -/
@[expose] def program : Code .standard 9 := ram[
  zero ← #0;
  one ← #1;
  psAddr ← fr;
  psLen ← #0;
  idx ← #0;
  while idx < nReg do [ ⟪body⟫ ] ]

/-- `CollectNonterms.program` is `rand`-free. -/
theorem isRandFree : program.IsRandFree := by decide +kernel

/-- Postcondition of `CollectNonterms.program`. -/
structure Spec (x y : Data 9) (ts : List ℕ) : Prop where
  /-- `nReg` is preserved. -/
  n_eq : y.regs nReg = x.regs nReg
  /-- `isTermPtr` is preserved. -/
  isTerm_eq : y.regs isTermPtr = x.regs isTermPtr
  /-- `psAddr` holds the initial frontier. -/
  psAddr_eq : y.regs psAddr = x.regs fr
  /-- `psLen` holds the non-terminal count. -/
  psLen_eq : y.regs psLen = ((List.range (x.regs nReg)).filter (· ∉ ts)).length
  /-- Frontier advances by `ps.length`. -/
  fr_eq : y.regs fr = x.regs fr + ((List.range (x.regs nReg)).filter (· ∉ ts)).length
  /-- Non-terminals are stored contiguously at `x.regs fr`. -/
  holds : Block.HoldsList (x.regs fr) ((List.range (x.regs nReg)).filter (· ∉ ts)) y.mem
  /-- Memory outside `[fr, fr + ps.length)` is unchanged. -/
  frame : MemUnchangedOutside x.mem y.mem (x.regs fr)
    (x.regs fr + ((List.range (x.regs nReg)).filter (· ∉ ts)).length)

private structure LoopInv (n itPtr f₀ : ℕ) (ts : List ℕ) (m₀ : ℕ → ℕ) (i : ℕ) (s : Data 9) :
    Prop where
  n_eq : s.regs nReg = n
  isTerm_eq : s.regs isTermPtr = itPtr
  psAddr_eq : s.regs psAddr = f₀
  zero_eq : s.regs zero = 0
  one_eq : s.regs one = 1
  psLen_eq : s.regs psLen = ((List.range i).filter (· ∉ ts)).length
  fr_eq : s.regs fr = f₀ + ((List.range i).filter (· ∉ ts)).length
  holds : Block.HoldsList f₀ ((List.range i).filter (· ∉ ts)) s.mem
  frame : MemUnchangedOutside m₀ s.mem f₀ (f₀ + ((List.range i).filter (· ∉ ts)).length)

/-- One iteration of `CollectNonterms.body` takes at most `8` instructions. -/
private theorem body_spec {w n itPtr f₀ : ℕ} {ts : List ℕ} {m₀ : ℕ → ℕ}
    (hisTerm : ∀ v < n, m₀ (itPtr + v) = if v ∈ ts then 1 else 0)
    (hdisj : itPtr + n ≤ f₀) (hfit : Fits w (f₀ + n))
    {s : Data 9} (hs : LoopInv n itPtr f₀ ts m₀ (s.regs idx) s) (hlt : s.regs idx < n) :
    ∃ z, ExecWithin w body s z 8 ∧ LoopInv n itPtr f₀ ts m₀ (s.regs idx + 1) z ∧
      z.regs idx = s.regs idx + 1 := by
  have hplen : ((List.range (s.regs idx)).filter (· ∉ ts)).length ≤ s.regs idx :=
    (List.length_filter_le _ _).trans (by rw [List.length_range])
  have hread : s.mem (itPtr + s.regs idx) = if s.regs idx ∈ ts then 1 else 0 := by
    rw [hs.frame.eq_of_lt (by omega)]; exact hisTerm (s.regs idx) hlt
  have hfit_it : Fits w (itPtr + s.regs idx) := hfit.of_le (by omega)
  have hfit_fr1 : Fits w (f₀ + ((List.range (s.regs idx)).filter (· ∉ ts)).length + 1) :=
    hfit.of_le (by omega)
  have hfit_pl1 : Fits w (((List.range (s.regs idx)).filter (· ∉ ts)).length + 1) :=
    hfit.of_le (by omega)
  have hfit_i1 : Fits w (s.regs idx + 1) := hfit.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold body
  wram_exec [hs.isTerm_eq, hs.zero_eq, hs.one_eq, hs.fr_eq, hs.psLen_eq, hread,
    hfit_it, hfit_fr1, hfit_pl1, hfit_i1]
  · have hnt : s.regs idx ∉ ts := by split_ifs at hc with h; exact h
    have hfilt : (List.range (s.regs idx + 1)).filter (· ∉ ts) =
        (List.range (s.regs idx)).filter (· ∉ ts) ++ [s.regs idx] := by
      rw [List.range_succ, List.filter_append, List.filter_cons,
        ite_eq_left (decide_eq_true hnt), List.filter_nil]
    have hlen' : ((List.range (s.regs idx + 1)).filter (· ∉ ts)).length =
        ((List.range (s.regs idx)).filter (· ∉ ts)).length + 1 := by
      rw [hfilt, List.length_append, List.length_singleton]
    refine ⟨⟨by wram_simp [hs.n_eq], by wram_simp [hs.isTerm_eq], by wram_simp [hs.psAddr_eq],
      by wram_simp [hs.zero_eq], by wram_simp [hs.one_eq], by wram_simp [hlen'],
      by wram_simp [hlen']; omega, ?_, ?_⟩, by wram_simp⟩
    · rw [hfilt]; wram_simp; exact hs.holds.append_one _
    · rw [hlen']; wram_simp
      exact (hs.frame.mono le_rfl (by omega)).update (by omega) (by omega)
  · have hmem : s.regs idx ∈ ts := by
      by_contra hnt; rw [ite_eq_right hnt] at hc; exact hc rfl
    have hfilt : (List.range (s.regs idx + 1)).filter (· ∉ ts) =
        (List.range (s.regs idx)).filter (· ∉ ts) := by
      rw [List.range_succ, List.filter_append, List.filter_cons,
        ite_eq_right (by simp only [decide_eq_true_eq, not_not]; exact hmem),
        List.filter_nil, List.append_nil]
    refine ⟨⟨by wram_simp [hs.n_eq], by wram_simp [hs.isTerm_eq], by wram_simp [hs.psAddr_eq],
      by wram_simp [hs.zero_eq], by wram_simp [hs.one_eq], by wram_simp [hs.psLen_eq, hfilt],
      by wram_simp [hs.fr_eq, hfilt], by wram_simp [hfilt]; exact hs.holds,
      by wram_simp [hfilt]; exact hs.frame⟩, by wram_simp⟩

/-- `CollectNonterms.program` collects `(List.range n).filter (· ∉ ts)` at `fr` in
`10 * n + 8` instructions. -/
theorem exec {w : ℕ} {ts : List ℕ} (x : Data 9)
    (hisTerm : ∀ v < x.regs nReg, x.mem (x.regs isTermPtr + v) = if v ∈ ts then 1 else 0)
    (hdisj : x.regs isTermPtr + x.regs nReg ≤ x.regs fr)
    (hfit : Fits w (x.regs fr + x.regs nReg))
    (hfit1 : Fits w 1) :
    ∃ y, ExecWithin w program x y (10 * x.regs nReg + 8) ∧ Spec x y ts := by
  refine WP.exists_execWithin ?_
  unfold program
  wram_exec [hfit1]
  refine WP.name fun s hs => ?_
  have hloop := ExecWithin.loop_count (w := w) (N := x.regs nReg) (T := 8)
    (x := s) (index := idx) (limit := nReg) (body := body)
    (LoopInv (x.regs nReg) (x.regs isTermPtr) (x.regs fr) ts x.mem)
    (fun _ ht => ht.n_eq)
    (fun t ht hlt => body_spec hisTerm hdisj hfit ht hlt)
    (by rw [hs]; wram_simp; exact Nat.zero_le _)
    (by
      rw [hs]
      refine ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
        by wram_simp; simp only [List.range_zero, List.filter_nil, List.length_nil],
        by wram_simp; simp only [List.range_zero, List.filter_nil, List.length_nil, Nat.add_zero],
        ?_, ?_⟩
      · intro ⟨j, hj⟩
        wram_simp at hj
        simp only [List.range_zero, List.filter_nil, List.length_nil] at hj
        omega
      · wram_simp
        simp only [List.range_zero, List.filter_nil, List.length_nil, Nat.add_zero]
        exact MemUnchangedOutside.refl x.mem (x.regs fr) (x.regs fr))
  refine WP.of_spec hloop fun y ⟨hy, _⟩ => ?_
  have hs0 : s.regs idx = 0 := by rw [hs]; wram_simp
  refine ⟨by rw [hs0, Nat.sub_zero]; omega,
    ⟨hy.n_eq, hy.isTerm_eq, hy.psAddr_eq, hy.psLen_eq, hy.fr_eq, hy.holds, hy.frame⟩⟩

end CollectNonterms

/-! ## `BuildTermIdx`: build `termIdx[ts[i]] = i` at the frontier -/

namespace BuildTermIdx

/-- Vertex count `n` (preserved). -/
abbrev nReg : Fin 8 := 0
/-- Terminal count `k` (preserved). -/
abbrev kReg : Fin 8 := 1
/-- Base address of `ts[0 .. k - 1]` (preserved). -/
abbrev termPtr : Fin 8 := 2
/-- Frontier address (advanced by `n`). -/
abbrev fr : Fin 8 := 3
/-- Output: base address of `termIdx[0 .. n - 1]` (initial `fr`). -/
abbrev idxAddr : Fin 8 := 4
/-- Constant `1`. -/
abbrev one : Fin 8 := 5
/-- Loop index `i = 0 .. k - 1`. -/
abbrev iReg : Fin 8 := 6
/-- Scratch register for `ts[i]` and address. -/
abbrev tmp : Fin 8 := 7

/-- Loop body: store `iReg` at `idxAddr + ts[iReg]`. -/
@[expose] def body : Code .standard 8 := ram[
  tmp ← termPtr + iReg;
  tmp ← *tmp;
  tmp ← idxAddr + tmp;
  *tmp ← iReg;
  iReg ← iReg + one ]

/-- Allocate `[fr, fr + n)` and write `termIdx[ts[i]] = i` for `i < k`. -/
@[expose] def program : Code .standard 8 := ram[
  one ← #1;
  idxAddr ← fr;
  fr ← fr + nReg;
  iReg ← #0;
  while iReg < kReg do [ ⟪body⟫ ] ]

/-- `BuildTermIdx.program` is `rand`-free. -/
theorem isRandFree : program.IsRandFree := by decide +kernel

/-- Postcondition of `BuildTermIdx.program`. -/
structure Spec (x y : Data 8) (ts : List ℕ) : Prop where
  /-- `nReg` is preserved. -/
  n_eq : y.regs nReg = x.regs nReg
  /-- `kReg` is preserved. -/
  k_eq : y.regs kReg = x.regs kReg
  /-- `termPtr` is preserved. -/
  termPtr_eq : y.regs termPtr = x.regs termPtr
  /-- `idxAddr` holds the initial frontier. -/
  idxAddr_eq : y.regs idxAddr = x.regs fr
  /-- Frontier advances by `n`. -/
  fr_eq : y.regs fr = x.regs fr + x.regs nReg
  /-- `termIdx` maps every terminal `ts[i] < n` to `i`. -/
  holds : HoldsTermIdx y.mem (x.regs fr) (x.regs nReg) ts
  /-- Memory outside `[fr, fr + n)` is unchanged. -/
  frame : MemUnchangedOutside x.mem y.mem (x.regs fr) (x.regs fr + x.regs nReg)

private structure LoopInv (n k tPtr f₀ : ℕ) (ts : List ℕ) (m₀ : ℕ → ℕ) (j : ℕ) (s : Data 8) :
    Prop where
  n_eq : s.regs nReg = n
  k_eq : s.regs kReg = k
  termPtr_eq : s.regs termPtr = tPtr
  idxAddr_eq : s.regs idxAddr = f₀
  fr_eq : s.regs fr = f₀ + n
  one_eq : s.regs one = 1
  written : ∀ i, i < j → ∀ (hilen : i < ts.length), ts[i] < n → s.mem (f₀ + ts[i]) = i
  frame : MemUnchangedOutside m₀ s.mem f₀ (f₀ + n)

/-- `BuildTermIdx.program` builds `HoldsTermIdx` at `fr` in `7 * k + 7` instructions. -/
theorem exec {w : ℕ} {ts : List ℕ} (x : Data 8)
    (hk : x.regs kReg = ts.length)
    (hnd : ts.Nodup)
    (hts : Block.HoldsList (x.regs termPtr) ts x.mem)
    (hts_lt : ∀ t ∈ ts, t < x.regs nReg)
    (hdisj : x.regs termPtr + ts.length ≤ x.regs fr)
    (hfit : Fits w (x.regs fr + x.regs nReg))
    (hfit1 : Fits w 1) :
    ∃ y, ExecWithin w program x y (7 * ts.length + 7) ∧ Spec x y ts := by
  set n := x.regs nReg
  set tPtr := x.regs termPtr
  set f₀ := x.regs fr
  refine WP.exists_execWithin ?_
  unfold program
  wram_exec [hfit, hfit1]
  refine WP.name fun s hs => ?_
  have hloop := ExecWithin.loop_count (w := w) (N := ts.length) (T := 5)
    (x := s) (index := iReg) (limit := kReg) (body := body)
    (LoopInv n ts.length tPtr f₀ ts x.mem)
    (fun _ ht => ht.k_eq)
    (fun t ht hlt => by
      have hread : t.mem (tPtr + t.regs iReg) = ts[t.regs iReg] := by
        rw [ht.frame.eq_of_lt (by omega)]; exact hts.get (t.regs iReg) hlt
      have htlt : ts[t.regs iReg] < n := hts_lt _ (List.getElem_mem hlt)
      have hf_tp : Fits w (tPtr + t.regs iReg) := hfit.of_le (by omega)
      have hf_idx : Fits w (f₀ + ts[t.regs iReg]) := hfit.of_le (by omega)
      have hf_j1 : Fits w (t.regs iReg + 1) := by
        have hk_le : ts.length ≤ n := length_le_of_nodup_lt hnd hts_lt
        exact hfit.of_le (by omega)
      refine WP.exists_execWithin ?_
      unfold body
      wram_exec [ht.termPtr_eq, ht.idxAddr_eq, ht.one_eq, hread, hf_tp, hf_idx, hf_j1]
      refine ⟨⟨by wram_simp [ht.n_eq], by wram_simp [ht.k_eq], by wram_simp [ht.termPtr_eq],
        by wram_simp [ht.idxAddr_eq], by wram_simp [ht.fr_eq], by wram_simp [ht.one_eq],
        ?_, ?_⟩, by wram_simp⟩
      · intro i hi hilen hilt
        simp only [Data.set_mem, Data.write_mem]
        by_cases hij : i = t.regs iReg
        · subst hij; rw [Function.update_self]
        · have hne : ts[i] ≠ ts[t.regs iReg] :=
            fun heq => hij ((List.Nodup.getElem_inj_iff hnd).mp heq)
          rw [Function.update_of_ne (by omega)]
          exact ht.written i (by omega) hilen hilt
      · simp only [Data.set_mem, Data.write_mem]
        exact ht.frame.update (by omega) (by omega))
    (by rw [hs]; wram_simp; exact Nat.zero_le _)
    (by
      rw [hs]
      refine ⟨by wram_simp; rfl, by wram_simp [hk], by wram_simp; rfl, by wram_simp; rfl,
        by wram_simp; rfl, by wram_simp, fun _ hi => by wram_simp at hi,
        MemUnchangedOutside.refl x.mem f₀ (f₀ + n)⟩)
  refine WP.of_spec hloop fun y ⟨hy, _⟩ => ?_
  have hs0 : s.regs iReg = 0 := by rw [hs]; wram_simp
  refine ⟨by rw [hs0, Nat.sub_zero]; omega,
    ⟨hy.n_eq, by rw [hy.k_eq, hk], hy.termPtr_eq, hy.idxAddr_eq, hy.fr_eq,
      ⟨fun i hi hlt => hy.written i hi hi hlt⟩, hy.frame⟩⟩

end BuildTermIdx

/-! ## `ComputeMinCaps`: select `min caps[i] W` pointers via `MinAddr` -/

namespace ComputeMinCaps

/-- Terminal count `k` (preserved). -/
abbrev kReg : Fin 20 := 0
/-- Base address of `capPtr[0 .. k - 1]` (preserved). -/
abbrev capPtr : Fin 20 := 1
/-- Address of held total weight `W` (preserved). -/
abbrev wAddr : Fin 20 := 2
/-- Frontier address (advanced by `k`). -/
abbrev fr : Fin 20 := 3
/-- Output: base address of `minCapPtr[0 .. k - 1]` (initial `fr`). -/
abbrev outAddr : Fin 20 := 4
/-- Constant `1`. -/
abbrev one : Fin 20 := 5
/-- Loop index `i = 0 .. k - 1`. -/
abbrev idx : Fin 20 := 6
/-- Embedding of `MinAddr`'s 13 registers into `Fin 20` (`7 .. 19`). -/
@[expose] def minBank (r : Fin 13) : Fin 20 := ⟨7 + r.1, by omega⟩

/-- `minBank` is injective. -/
theorem minBank_injective : minBank.Injective := by
  intro a b h
  exact Fin.ext (by simp only [minBank, Fin.mk.injEq] at h; omega)

/-- Scratch register holding `capPtr[idx]` (`minBank MinAddr.a`). -/
abbrev maA : Fin 20 := minBank MinAddr.a
/-- Scratch register holding `wAddr` (`minBank MinAddr.b`). -/
abbrev maB : Fin 20 := minBank MinAddr.b
/-- Output of `MinAddr` (`minBank MinAddr.res`). -/
abbrev maRes : Fin 20 := minBank MinAddr.res

/-- Loop body: compare `capPtr[idx]` against `wAddr` using `MinAddr` and write the winner at
`fr`. -/
@[expose] def body : Code .standard 20 :=
  .seq ram[
    maA ← capPtr + idx;
    maA ← *maA;
    maB ← wAddr ]
  (.seq (MinAddr.program.rename minBank) ram[
    *fr ← maRes;
    fr ← fr + one;
    idx ← idx + one ])

/-- Compute `minCapPtr[i]` selecting `min caps[i] W` for `i = 0 .. k - 1`. -/
@[expose] def program : Code .standard 20 := ram[
  one ← #1;
  outAddr ← fr;
  idx ← #0;
  while idx < kReg do [ ⟪body⟫ ] ]

/-- `ComputeMinCaps.program` is `rand`-free. -/
theorem isRandFree : program.IsRandFree := by
  refine ⟨trivial, trivial, trivial, ?_, ?_, ?_⟩
  · exact ⟨trivial, trivial, trivial⟩
  · have h := MinAddr.isRandFree
    have hren : ∀ {r r'} (f : Fin r → Fin r') (c : Code .standard r),
        c.IsRandFree → (c.rename f).IsRandFree := by
      intro r r' f c; induction c with
      | op => intro _; trivial
      | seq _ _ ih1 ih2 => intro hc; exact ⟨ih1 hc.left, ih2 hc.right⟩
      | branch _ _ _ ih1 ih2 => intro hc; exact ⟨ih1 hc.left, ih2 hc.right⟩
      | loop _ _ ih => intro hc; exact ih hc
      | rand => intro hc; exact hc
    exact hren minBank MinAddr.program h
  · exact ⟨trivial, trivial, trivial⟩

/-- Postcondition of `ComputeMinCaps.program`. -/
structure Spec (x y : Data 20) (ℓ W : ℕ) (caps : List ℕ) : Prop where
  /-- `kReg` is preserved. -/
  k_eq : y.regs kReg = x.regs kReg
  /-- `capPtr` is preserved. -/
  capPtr_eq : y.regs capPtr = x.regs capPtr
  /-- `wAddr` is preserved. -/
  wAddr_eq : y.regs wAddr = x.regs wAddr
  /-- `outAddr` holds the initial frontier. -/
  outAddr_eq : y.regs outAddr = x.regs fr
  /-- Frontier advances by `caps.length`. -/
  fr_eq : y.regs fr = x.regs fr + caps.length
  /-- Each written pointer holds `min caps[i] W` in base `2 ^ ℓ` below `x.regs fr`. -/
  holds : HoldsCapPtrs y.mem (x.regs fr) ℓ (x.regs fr + caps.length) (caps.map fun c => min c W)
  /-- Memory outside `[fr, fr + caps.length)` is unchanged. -/
  frame : MemUnchangedOutside x.mem y.mem (x.regs fr) (x.regs fr + caps.length)

private structure LoopInv (k cPtr wa f₀ ℓ W : ℕ) (caps : List ℕ) (m₀ : ℕ → ℕ) (j : ℕ)
    (s : Data 20) : Prop where
  k_eq : s.regs kReg = k
  capPtr_eq : s.regs capPtr = cPtr
  wAddr_eq : s.regs wAddr = wa
  outAddr_eq : s.regs outAddr = f₀
  one_eq : s.regs one = 1
  fr_eq : s.regs fr = f₀ + j
  written : ∀ i, i < j → ∀ (hilen : i < caps.length),
    let a := s.mem (f₀ + i)
    HoldsNum s.mem a ℓ (min caps[i] W) ∧ a + (encodeNum ℓ (min caps[i] W)).length ≤ f₀
  frame : MemUnchangedOutside m₀ s.mem f₀ (f₀ + j)

/-- Phase 1 of `ComputeMinCaps.body`: load `capPtr[j]` and `wAddr` into `MinAddr`'s input bank. -/
private theorem body_phase1 {w k cPtr wa f₀ ℓ W : ℕ} {caps : List ℕ} {m₀ : ℕ → ℕ}
    {s : Data 20} (hs : LoopInv k cPtr wa f₀ ℓ W caps m₀ (s.regs idx) s)
    (hptr_read : s.mem (cPtr + s.regs idx) = m₀ (cPtr + s.regs idx))
    (hf_cp : Fits w (cPtr + s.regs idx)) :
    ∃ s₁, ExecWithin w
      (ram[ maA ← capPtr + idx; maA ← *maA; maB ← wAddr ] : Code .standard 20) s s₁ 3 ∧
      s₁.mem = s.mem ∧ s₁.regs maA = m₀ (cPtr + s.regs idx) ∧ s₁.regs maB = wa ∧
      (∀ r : Fin 20, r.1 < 7 → s₁.regs r = s.regs r) := by
  refine WP.exists_execWithin ?_
  wram_exec [hs.capPtr_eq, hs.wAddr_eq, hptr_read, hf_cp]
  refine ⟨rfl, by wram_simp, by wram_simp, fun r hr => ?_⟩
  have hne1 : r ≠ maB := fun h => by subst h; simp only [maB, minBank, MinAddr.b] at hr; omega
  have hne2 : r ≠ maA := fun h => by subst h; simp only [maA, minBank, MinAddr.a] at hr; omega
  wram_simp [hne1, hne2]

/-- Phase 3 of `ComputeMinCaps.body`: store `maRes` at `f₀ + j` and advance `fr` and `idx`. -/
private theorem body_phase3 {w k cPtr wa f₀ ℓ W j ca : ℕ} {caps : List ℕ} {m₀ : ℕ → ℕ}
    {s s₂ : Data 20} (hlt : j < caps.length)
    (hs : LoopInv k cPtr wa f₀ ℓ W caps m₀ j s)
    (hca_holds : HoldsNum s.mem ca ℓ caps[j]) (hca_le : ca + (encodeNum ℓ caps[j]).length ≤ f₀)
    (hW_holds : HoldsNum s.mem wa ℓ W) (hW_le : wa + (encodeNum ℓ W).length ≤ f₀)
    (hs2_mem : s₂.mem = s.mem) (hs2_res : s₂.regs maRes = if caps[j] ≤ W then ca else wa)
    (hs2_low : ∀ r : Fin 20, r.1 < 7 → s₂.regs r = s.regs r) (hidx_eq : s.regs idx = j)
    (hf_fr1 : Fits w (f₀ + j + 1)) (hf_j1 : Fits w (j + 1)) :
    ∃ z, ExecWithin w
      (ram[ *fr ← maRes; fr ← fr + one; idx ← idx + one ] : Code .standard 20) s₂ z 3 ∧
      LoopInv k cPtr wa f₀ ℓ W caps m₀ (j + 1) z ∧ z.regs idx = j + 1 := by
  have h2k : s₂.regs kReg = k := (hs2_low kReg (by decide)).trans hs.k_eq
  have h2cp : s₂.regs capPtr = cPtr := (hs2_low capPtr (by decide)).trans hs.capPtr_eq
  have h2wa : s₂.regs wAddr = wa := (hs2_low wAddr (by decide)).trans hs.wAddr_eq
  have h2oa : s₂.regs outAddr = f₀ := (hs2_low outAddr (by decide)).trans hs.outAddr_eq
  have h2one : s₂.regs one = 1 := (hs2_low one (by decide)).trans hs.one_eq
  have h2fr : s₂.regs fr = f₀ + j := (hs2_low fr (by decide)).trans hs.fr_eq
  have h2idx : s₂.regs idx = j := (hs2_low idx (by decide)).trans hidx_eq
  refine WP.exists_execWithin ?_
  wram_exec [h2k, h2cp, h2wa, h2oa, h2one, h2fr, h2idx, hs2_res, hf_fr1, hf_j1]
  refine ⟨⟨by wram_simp [h2k], by wram_simp [h2cp], by wram_simp [h2wa], by wram_simp [h2oa],
    by wram_simp [h2one], by wram_simp [h2fr]; omega, ?_, ?_⟩, by wram_simp [h2idx]⟩
  · intro i hi hilen
    have hupd : MemUnchangedOutside s.mem
        (Function.update s.mem (f₀ + j) (if caps[j] ≤ W then ca else wa)) (f₀ + j)
        (f₀ + j + 1) :=
      (MemUnchangedOutside.refl s.mem _ _).update (by omega) (by omega)
    dsimp only
    simp only [Data.set_mem, Data.write_mem, hs2_mem]
    by_cases hij : i = j
    · subst hij
      rw [Function.update_self]
      by_cases hle : caps[i] ≤ W
      · rw [ite_eq_left hle] at hupd ⊢
        rw [min_eq_left hle]
        exact ⟨hca_holds.of_memUnchangedOutside_left hupd
          (by rw [encodeNum_length] at hca_le; omega), hca_le⟩
      · rw [ite_eq_right hle] at hupd ⊢
        rw [min_eq_right (Nat.le_of_not_le hle)]
        exact ⟨hW_holds.of_memUnchangedOutside_left hupd
          (by rw [encodeNum_length] at hW_le; omega), hW_le⟩
    · rw [Function.update_of_ne (by omega)]
      obtain ⟨hnum, hle⟩ := hs.written i (by omega) hilen
      exact ⟨hnum.of_memUnchangedOutside_left hupd
        (by rw [encodeNum_length] at hle; omega), hle⟩
  · wram_simp [hs2_mem]
    exact (hs.frame.mono le_rfl (by omega)).update (by omega) (by omega)

/-- One iteration of `ComputeMinCaps.body` takes at most `13 * numDigits ℓ W + 28` instructions. -/
private theorem body_spec {w k cPtr wa f₀ ℓ W : ℕ} {caps : List ℕ} {m₀ : ℕ → ℕ}
    (hℓ : 1 ≤ ℓ) (hcaps : HoldsCapPtrs m₀ cPtr ℓ f₀ caps)
    (hW : HoldsNum m₀ wa ℓ W) (hW_le : wa + (encodeNum ℓ W).length ≤ f₀)
    (hfit : Fits w (f₀ + caps.length))
    {s : Data 20} (hs : LoopInv k cPtr wa f₀ ℓ W caps m₀ (s.regs idx) s)
    (hlt : s.regs idx < caps.length) :
    ∃ z, ExecWithin w body s z (13 * numDigits ℓ W + 28) ∧
      LoopInv k cPtr wa f₀ ℓ W caps m₀ (s.regs idx + 1) z ∧ z.regs idx = s.regs idx + 1 := by
  set j := s.regs idx with hj_def
  have hcap_j := hcaps.at_idx j hlt
  have hptr_read : s.mem (cPtr + j) = m₀ (cPtr + j) :=
    hs.frame.eq_of_lt (lt_of_lt_of_le (by omega) hcaps.arr_le)
  set ca := m₀ (cPtr + j)
  have hca_holds : HoldsNum s.mem ca ℓ caps[j] :=
    hcap_j.left.of_memUnchangedOutside_left hs.frame (by rw [encodeNum_length] at hcap_j; omega)
  have hW_holds : HoldsNum s.mem wa ℓ W :=
    hW.of_memUnchangedOutside_left hs.frame (by rw [encodeNum_length] at hW_le; omega)
  have hf_cp : Fits w (cPtr + j) := hfit.of_le (by have := hcaps.arr_le; omega)
  have hf_ca : Fits w (ca + 2 + numDigits ℓ caps[j]) :=
    hfit.of_le (by have := hcap_j.right; rw [encodeNum_length] at this; omega)
  have hf_wa : Fits w (wa + 2 + numDigits ℓ W) :=
    hfit.of_le (by rw [encodeNum_length] at hW_le; omega)
  obtain ⟨s₁, hs1, hs1_mem, hs1_a, hs1_b, hs1_low⟩ := body_phase1 hs hptr_read hf_cp
  have hcA : (s₁.comap minBank).regs MinAddr.a = ca := hs1_a
  have hcB : (s₁.comap minBank).regs MinAddr.b = wa := hs1_b
  have hmin := MinAddr.exec (w := w) (ℓ := ℓ) (u := caps[j]) (v := W) (s₁.comap minBank) hℓ
    (by rw [Data.comap_mem, hs1_mem, hcA]; exact hca_holds)
    (by rw [Data.comap_mem, hs1_mem, hcB]; exact hW_holds)
    (by rw [hcA]; exact hf_ca) (by rw [hcB]; exact hf_wa)
  obtain ⟨s₂, hs2, hs2_spec, hs2_frame⟩ := ExecWithin.rename_post minBank_injective hmin
  have hs2_low : ∀ r : Fin 20, r.1 < 7 → s₂.regs r = s.regs r := fun r hr => by
    have hnot : ∀ q : Fin 13, minBank q ≠ r := fun q h => by
      have hv := congrArg Fin.val h; simp only [minBank] at hv; omega
    rw [hs2_frame r hnot, hs1_low r hr]
  have hs2_res : s₂.regs maRes = if caps[j] ≤ W then ca else wa := by
    have h := hs2_spec.res_eq
    rw [hcA, hcB] at h; exact h
  obtain ⟨z, hz, hinv, hidx⟩ := body_phase3 hlt hs hca_holds hcap_j.right hW_holds hW_le
    (hs2_spec.mem.trans hs1_mem) hs2_res hs2_low hj_def.symm
    (hfit.of_le (by omega)) (hfit.of_le (by omega))
  have htime : 3 + (13 * min (numDigits ℓ caps[j]) (numDigits ℓ W) + 22) + 3 ≤
      13 * numDigits ℓ W + 28 := by
    have := Nat.min_le_right (numDigits ℓ caps[j]) (numDigits ℓ W); omega
  exact ⟨z, (hs1.seq (hs2.seq hz)).mono htime, hinv, hidx⟩

/-- `ComputeMinCaps.program` computes the `min caps[i] W` pointer array at `fr` in
`(13 * numDigits ℓ W + 30) * caps.length + 6` instructions. -/
theorem exec {w ℓ W : ℕ} {caps : List ℕ} (x : Data 20)
    (hk : x.regs kReg = caps.length) (hℓ : 1 ≤ ℓ)
    (hcaps : HoldsCapPtrs x.mem (x.regs capPtr) ℓ (x.regs fr) caps)
    (hW : HoldsNum x.mem (x.regs wAddr) ℓ W)
    (hW_le : x.regs wAddr + (encodeNum ℓ W).length ≤ x.regs fr)
    (hfit : Fits w (x.regs fr + caps.length))
    (hfit1 : Fits w 1) :
    ∃ y, ExecWithin w program x y ((13 * numDigits ℓ W + 30) * caps.length + 6) ∧
      Spec x y ℓ W caps := by
  refine WP.exists_execWithin ?_
  unfold program
  wram_exec [hfit1]
  refine WP.name fun s hs => ?_
  have hloop := ExecWithin.loop_count (w := w) (N := caps.length) (T := 13 * numDigits ℓ W + 28)
    (x := s) (index := idx) (limit := kReg) (body := body)
    (LoopInv caps.length (x.regs capPtr) (x.regs wAddr) (x.regs fr) ℓ W caps x.mem)
    (fun _ ht => ht.k_eq)
    (fun t ht hlt => body_spec hℓ hcaps hW hW_le hfit ht hlt)
    (by rw [hs]; wram_simp; exact Nat.zero_le _)
    (by
      rw [hs]
      refine ⟨by wram_simp [hk], by wram_simp, by wram_simp, by wram_simp, by wram_simp,
        by wram_simp, fun _ hi => by wram_simp at hi,
        by wram_simp; exact MemUnchangedOutside.refl x.mem (x.regs fr) (x.regs fr)⟩)
  refine WP.of_spec hloop fun y ⟨hy, _⟩ => ?_
  have hs0 : s.regs idx = 0 := by rw [hs]; wram_simp
  refine ⟨by rw [hs0, Nat.sub_zero]; nlinarith,
    ⟨by rw [hy.k_eq, hk], hy.capPtr_eq, hy.wAddr_eq, hy.outAddr_eq, hy.fr_eq, ?_, hy.frame⟩⟩
  refine ⟨by rw [List.length_map], fun i hi => ?_⟩
  rw [List.length_map] at hi
  obtain ⟨hnum, hle⟩ := hy.written i hi hi
  simpa only [List.getElem_map] using ⟨hnum, hle.trans (Nat.le_add_right _ _)⟩

end ComputeMinCaps

end Papers.arxiv_2608_30945.RAM.SplitCost

end
