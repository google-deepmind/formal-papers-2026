/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import CslibFrontier.Computability.WordRAM.ListOutput
public import Papers.arxiv_2608_30945.RAM.Call.Flow
public import Papers.arxiv_2608_30945.RAM.Lib.EncodePass1

import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Data.List.TakeDrop

/-!
# Encoding a minimum-cost flow instance on the word RAM

This file completes `EncodeInstance`, a two-pass structured word-RAM routine that writes
`I.encode.length :: I.encode` at the memory frontier `fr` from an in-memory representation
(`HoldsInstance` with `InstanceBelow`) whose capacities, costs, and demands are held in base
`2 ^ ℓ`.

* **Pass 1** (`EncodePass1.lean`) computes `I.bitLength` and `I.limbWidth` without modifying memory
  in `8 * I.bitLength + 95 * I.m + 27 * I.n + 35` instructions (using `NatLog`'s shift loop).
* **Pass 2** writes `[I.limbWidth, I.n, I.m]`, the encoded edges (tail, head, and base-`2 ^ ℓ'`
  conversions of `lower`, `upper`, `cost` via `ConvertInt`), the encoded demands, and the prefix
  length `I.encode.length` at `outAddr = x.regs fr`, in at most
  `12 * I.encode.length + 17 * instanceInputDigits ℓ I + 19` instructions.

The postcondition `EncodeInstance.Spec` matches `RAM.FlowWindow` (`Spec.flowWindow`), allowing
callers to invoke `RAM.callFlow` directly at `y.regs outAddr`. The total instruction bound is
`26 * I.encode.length + 17 * instanceInputDigits ℓ I + 8 * I.bitLength + 54`.
-/

public section

namespace Papers.arxiv_2608_30945.RAM.Lib

open Cslib.WordRAM

namespace EncodeInstance

/-- Read `*ptr`, write it to `*fr`, and advance `fr` and `ptr` by `1`. -/
def emitWordAtPtr : Code .standard 32 := ram[
  tmp ← *ptr;
  *fr ← tmp;
  fr ← fr + one;
  ptr ← ptr + one
]

/-- Convert the signed base-`2 ^ ellIn` integer at `*ptr` into base `2 ^ limbW` at `fr`, advancing
`fr` by `2 + intDigits limbW z` and `ptr` by `1`. -/
def emitIntAtPtr : Code .standard 32 := ram[
  cSrc ← *ptr;
  cEllIn ← ellIn;
  cEllOut ← limbW;
  cFr ← fr;
  ⟪ConvertInt.program.rename convBank⟫;
  fr ← cFr;
  ptr ← ptr + one
]

/-- Pass 2 header: save `outAddr = fr`, write `limbW`, `nReg`, `mReg` at `fr + 1..3`, and reset
`ptr ← edgeBase`, `idx ← 0`. -/
def pass2Init : Code .standard 32 := ram[
  outAddr ← fr;
  fr ← fr + one;
  *fr ← limbW;
  fr ← fr + one;
  *fr ← nReg;
  fr ← fr + one;
  *fr ← mReg;
  fr ← fr + one;
  ptr ← edgeBase;
  idx ← #0
]

/-- Pass 2 edge loop body: write `tail`, `head`, then convert `lower`, `upper`, `cost`. -/
def pass2EdgeBody : Code .standard 32 := ram[
  ⟪emitWordAtPtr⟫;
  ⟪emitWordAtPtr⟫;
  ⟪emitIntAtPtr⟫;
  ⟪emitIntAtPtr⟫;
  ⟪emitIntAtPtr⟫;
  idx ← idx + one
]

/-- Pass 2 demand loop body: convert `d_v` and advance `idx`. -/
def pass2DemBody : Code .standard 32 := ram[
  ⟪emitIntAtPtr⟫;
  idx ← idx + one
]

/-- Pass 2 trailer: store `I.encode.length = fr - (outAddr + 1)` at `outAddr`. -/
def pass2Finish : Code .standard 32 := ram[
  tmp ← outAddr + one;
  tmp ← fr - tmp;
  *outAddr ← tmp
]

/-- Pass 2: write `I.encode.length :: I.encode` at the frontier `fr`. -/
def pass2 : Code .standard 32 := ram[
  ⟪pass2Init⟫;
  while idx < mReg do [ ⟪pass2EdgeBody⟫ ];
  ptr ← demBase;
  idx ← #0;
  while idx < nReg do [ ⟪pass2DemBody⟫ ];
  ⟪pass2Finish⟫
]

/-- Full two-pass instance encoder: compute `I.bitLength` and `I.limbWidth`, then write
`I.encode.length :: I.encode` at `fr`. -/
def program : Code .standard 32 := ram[
  ⟪pass1⟫;
  ⟪pass2⟫
]

/-- `EncodeInstance.program` uses no randomness. -/
theorem isRandFree : program.IsRandFree := by
  have hc : ConvertInt.program.IsRandFree := ConvertInt.isRandFree
  have hp1 : pass1.IsRandFree := pass1_isRandFree
  unfold program pass2 pass2Init pass2EdgeBody pass2DemBody pass2Finish emitWordAtPtr emitIntAtPtr
  refine ⟨hp1, ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial⟩,
    ⟨⟨trivial, trivial, trivial, trivial⟩, ⟨trivial, trivial, trivial, trivial⟩,
     ⟨trivial, trivial, trivial, trivial, isRandFree_rename _ hc, trivial, trivial⟩,
     ⟨trivial, trivial, trivial, trivial, isRandFree_rename _ hc, trivial, trivial⟩,
     ⟨trivial, trivial, trivial, trivial, isRandFree_rename _ hc, trivial, trivial⟩, trivial⟩,
    trivial, trivial,
    ⟨⟨trivial, trivial, trivial, trivial, isRandFree_rename _ hc, trivial, trivial⟩, trivial⟩,
    ⟨trivial, trivial, trivial⟩⟩

/-- Postcondition of `EncodeInstance.program`. -/
structure Spec (x y : Data 32) (I : MinCostFlow.Instance) : Prop where
  /-- Cell `x.regs fr` holds `I.encode.length`. -/
  len_eq : y.mem (x.regs fr) = I.encode.length
  /-- Cells `x.regs fr + 1, …, x.regs fr + I.encode.length` hold `I.encode`. -/
  holds_encode : Block.HoldsList (x.regs fr + 1) I.encode y.mem
  /-- `outAddr` returns the starting address `x.regs fr`. -/
  out_eq : y.regs outAddr = x.regs fr
  /-- `limbW` holds `I.limbWidth`. -/
  limbW_eq : y.regs limbW = I.limbWidth
  /-- `bitLen` holds `I.bitLength`. -/
  bitLen_eq : y.regs bitLen = I.bitLength
  /-- `nReg` is preserved (`I.n`). -/
  n_eq : y.regs nReg = I.n
  /-- `mReg` is preserved (`I.m`). -/
  m_eq : y.regs mReg = I.m
  /-- `edgeBase` is preserved. -/
  edgeBase_eq : y.regs edgeBase = x.regs edgeBase
  /-- `demBase` is preserved. -/
  demBase_eq : y.regs demBase = x.regs demBase
  /-- `ellIn` is preserved. -/
  ellIn_eq : y.regs ellIn = x.regs ellIn
  /-- `fr` advances to `x.regs fr + 1 + I.encode.length`. -/
  fr_eq : y.regs fr = x.regs fr + 1 + I.encode.length
  /-- Memory outside `[x.regs fr, x.regs fr + 1 + I.encode.length)` is unchanged. -/
  frame : MemUnchangedOutside x.mem y.mem (x.regs fr) (x.regs fr + 1 + I.encode.length)

/-- When memory at and above the initial frontier is zero, `EncodeInstance` produces a
`RAM.FlowWindow` for `I.encode` at `x.regs fr` for any subprogram width `w_P`. -/
theorem Spec.flowWindow {x y : Data 32} {I : MinCostFlow.Instance} (hs : Spec x y I)
    (hz : ZeroAbove x.mem (x.regs fr)) (w_P : ℕ) :
    FlowWindow y.mem (x.regs fr) w_P I.encode :=
  ⟨hs.len_eq, fun i hi => hs.holds_encode.get i hi,
   fun a ha _ => (hz.of_frontier_step hs.frame (by omega)) a ha⟩

/-- The length-prefixed array at `x.regs fr` equals `I.encode`. -/
theorem Spec.outputList_eq {x y : Data 32} {I : MinCostFlow.Instance} (hs : Spec x y I) :
    outputList y.mem (x.regs fr) = I.encode :=
  outputList_eq_iff.mpr ⟨hs.len_eq, hs.holds_encode⟩

/-- `ZeroAbove` at the frontier is preserved across `EncodeInstance`. -/
theorem Spec.zeroAbove {x y : Data 32} {I : MinCostFlow.Instance} (hs : Spec x y I)
    (hz : ZeroAbove x.mem (x.regs fr)) : ZeroAbove y.mem (y.regs fr) := by
  rw [hs.fr_eq]
  exact hz.of_frontier_step hs.frame (by omega)

/-- For a valid instance, `Fits w (2 ^ I.limbWidth)` implies every edge endpoint fits in `w`. -/
theorem fits_ends_of_isValid {w : ℕ} {I : MinCostFlow.Instance} (hvalid : I.IsValid)
    (hf_pow' : Fits w (2 ^ I.limbWidth)) :
    ∀ e ∈ I.edges, Fits w e.tail ∧ Fits w e.head := by
  have hbl := bitLength_lt_two_pow_limbWidth I
  have hn : I.n ≤ I.bitLength := by
    have h1 := two_mul_demand_le_demBits I
    rw [hvalid.right] at h1
    unfold MinCostFlow.Instance.bitLength
    omega
  intro e he
  have ⟨ht, hh⟩ := hvalid.left e he
  exact ⟨hf_pow'.of_le (by omega), hf_pow'.of_le (by omega)⟩

/-! ### Pass 2 subprogram proofs -/

/-- Persistent registers unchanged across Pass 2 helper calls. -/
private structure P2Fixed (n₀ m₀ e₀ d₀ ℓ f₀ ℓ' bl : ℕ) (s : Data 32) : Prop where
  n_eq : s.regs nReg = n₀
  m_eq : s.regs mReg = m₀
  e_eq : s.regs edgeBase = e₀
  d_eq : s.regs demBase = d₀
  ell_eq : s.regs ellIn = ℓ
  out_eq : s.regs outAddr = f₀
  limbW_eq : s.regs limbW = ℓ'
  bitLen_eq : s.regs bitLen = bl
  one_eq : s.regs one = 1

/-- Any register `< 12` is outside `convBank`. -/
private theorem convBank_ne_of_lt {i : Fin 32} (hi : i.1 < 12) (j : Fin 20) : convBank j ≠ i := by
  intro h; have := congrArg Fin.val h; simp only [convBank] at this; omega

/-- Reading another register after `Data.set` returns the original value. -/
private theorem set_regs_of_ne' {r : ℕ} (x : Data r) {i j : Fin r} (h : j ≠ i) (v : ℕ) :
    (x.set i v).regs j = x.regs j := by
  simp only [Data.set, Function.update_of_ne h]

/-- Appending one word via `emitWordAtPtr` takes `4` instructions. -/
private theorem exec_emitWordAtPtr {w f₀ v : ℕ} {m₀ : ℕ → ℕ} {written : List ℕ} {s : Data 32}
    (h1 : s.regs one = 1) (hfr : s.regs fr = f₀ + 1 + written.length)
    (hptr_lt : s.regs ptr < f₀) (hread : m₀ (s.regs ptr) = v)
    (hwritten : Block.HoldsList (f₀ + 1) written s.mem)
    (hframe : MemUnchangedOutside m₀ s.mem f₀ (f₀ + 1 + written.length))
    (hf_fr1 : Fits w (f₀ + 1 + written.length + 1))
    (hf_ptr1 : Fits w (s.regs ptr + 1)) :
    ∃ t, ExecWithin w emitWordAtPtr s t 4 ∧
      Block.HoldsList (f₀ + 1) (written ++ [v]) t.mem ∧
      MemUnchangedOutside m₀ t.mem f₀ (f₀ + 1 + (written ++ [v]).length) ∧
      t.regs fr = f₀ + 1 + (written ++ [v]).length ∧
      t.regs ptr = s.regs ptr + 1 ∧
      ∀ r : Fin 32, r.1 < 12 → r ≠ fr → r ≠ ptr → t.regs r = s.regs r := by
  have hread_s : s.mem (s.regs ptr) = v := by rw [hframe.eq_of_lt hptr_lt, hread]
  refine WP.exists_execWithin ?_
  unfold emitWordAtPtr
  wram_exec [h1, hfr, hread_s, hf_fr1, hf_ptr1]
  refine ⟨?_, ?_, by wram_simp [List.length_append, List.length_singleton]; omega,
    by wram_simp, fun r hr hne1 hne2 => by
      have hne_t : r ≠ tmp := fun h => by subst h; have : tmp.1 = 30 := rfl; omega
      wram_simp [hne1, hne2, hne_t]⟩
  · wram_simp
    exact hwritten.append_one v
  · wram_simp [List.length_append, List.length_singleton]
    exact (hframe.mono le_rfl (by omega)).update (by omega) (by omega)

/-- Frame-preserving copy of `P2Fixed` when registers `< 12` other than `fr`, `ptr`, `idx` match. -/
private theorem P2Fixed.of_regs_lt {n₀ m₀ e₀ d₀ ℓ f₀ lw bl : ℕ} {s t : Data 32}
    (hsf : P2Fixed n₀ m₀ e₀ d₀ ℓ f₀ lw bl s)
    (heq : ∀ r : Fin 32, r.1 < 12 → r ≠ fr → r ≠ ptr → r ≠ idx → t.regs r = s.regs r) :
    P2Fixed n₀ m₀ e₀ d₀ ℓ f₀ lw bl t :=
  ⟨by rw [heq nReg (by decide) (by decide) (by decide) (by decide), hsf.n_eq],
   by rw [heq mReg (by decide) (by decide) (by decide) (by decide), hsf.m_eq],
   by rw [heq edgeBase (by decide) (by decide) (by decide) (by decide), hsf.e_eq],
   by rw [heq demBase (by decide) (by decide) (by decide) (by decide), hsf.d_eq],
   by rw [heq ellIn (by decide) (by decide) (by decide) (by decide), hsf.ell_eq],
   by rw [heq outAddr (by decide) (by decide) (by decide) (by decide), hsf.out_eq],
   by rw [heq limbW (by decide) (by decide) (by decide) (by decide), hsf.limbW_eq],
   by rw [heq bitLen (by decide) (by decide) (by decide) (by decide), hsf.bitLen_eq],
   by rw [heq one (by decide) (by decide) (by decide) (by decide), hsf.one_eq]⟩

/-- Four-instruction preamble of `emitIntAtPtr` loading `ConvertInt` arguments. -/
private theorem exec_emitIntAtPtr_pre {w f₀ ℓ ℓ' : ℕ} {m₀ : ℕ → ℕ} {written : List ℕ}
    {s : Data 32} (hell : s.regs ellIn = ℓ) (hlw : s.regs limbW = ℓ')
    (hfr : s.regs fr = f₀ + 1 + written.length)
    (hread_s : s.mem (s.regs ptr) = m₀ (s.regs ptr)) :
    let a := (((s.set cSrc (m₀ (s.regs ptr))).set cEllIn ℓ).set cEllOut ℓ').set cFr
      (f₀ + 1 + written.length)
    ExecWithin w (ram[
        cSrc ← *ptr; cEllIn ← ellIn; cEllOut ← limbW; cFr ← fr ] : Code .standard 32) s a 4 ∧
      (∀ r : Fin 32, r.1 < 12 → a.regs r = s.regs r) := by
  intro a
  refine ⟨?_, fun r hr => ?_⟩
  · have c1 : ExecWithin w (Code.op (.load cSrc ptr) : Code .standard 32) s
        (s.set cSrc (m₀ (s.regs ptr))) 1 := by rw [← hread_s]; exact ExecWithin.load
    have c2 : ExecWithin w (Code.op (.copy cEllIn ellIn) : Code .standard 32)
        (s.set cSrc (m₀ (s.regs ptr))) ((s.set cSrc (m₀ (s.regs ptr))).set cEllIn ℓ) 1 := by
      have h : (s.set cSrc (m₀ (s.regs ptr))).regs ellIn = ℓ := by
        rw [set_regs_of_ne' _ (by decide), hell]
      rw [← h]; exact ExecWithin.copy
    have c3 : ExecWithin w (Code.op (.copy cEllOut limbW) : Code .standard 32)
        ((s.set cSrc (m₀ (s.regs ptr))).set cEllIn ℓ)
        (((s.set cSrc (m₀ (s.regs ptr))).set cEllIn ℓ).set cEllOut ℓ') 1 := by
      have h : ((s.set cSrc (m₀ (s.regs ptr))).set cEllIn ℓ).regs limbW = ℓ' := by
        rw [set_regs_of_ne' _ (by decide), set_regs_of_ne' _ (by decide), hlw]
      rw [← h]; exact ExecWithin.copy
    have c4 : ExecWithin w (Code.op (.copy cFr fr) : Code .standard 32)
        (((s.set cSrc (m₀ (s.regs ptr))).set cEllIn ℓ).set cEllOut ℓ') a 1 := by
      have h : (((s.set cSrc (m₀ (s.regs ptr))).set cEllIn ℓ).set cEllOut ℓ').regs fr =
          f₀ + 1 + written.length := by
        rw [set_regs_of_ne' _ (by decide), set_regs_of_ne' _ (by decide),
          set_regs_of_ne' _ (by decide), hfr]
      dsimp only [a]; rw [← h]; exact ExecWithin.copy
    exact c1.seq (c2.seq (c3.seq c4))
  · dsimp only [a]
    rw [set_regs_of_ne' _ (convBank_ne_of_lt hr _).symm,
      set_regs_of_ne' _ (convBank_ne_of_lt hr _).symm,
      set_regs_of_ne' _ (convBank_ne_of_lt hr _).symm,
      set_regs_of_ne' _ (convBank_ne_of_lt hr _).symm]

/-- Two-instruction epilogue of `emitIntAtPtr`: copy `cFr` to `fr` and increment `ptr`. -/
private theorem exec_emitIntAtPtr_tail {w f₀ ℓ' : ℕ} {z : ℤ} {s u : Data 32} {written : List ℕ}
    (h1 : s.regs one = 1) (hf_ptr1 : Fits w (s.regs ptr + 1))
    (hu_fr_reg : u.regs cFr = f₀ + 1 + (written ++ MinCostFlow.encodeInt ℓ' z).length)
    (hu_lt : ∀ r : Fin 32, r.1 < 12 → u.regs r = s.regs r) :
    let t := (u.set fr (f₀ + 1 + (written ++ MinCostFlow.encodeInt ℓ' z).length)).set ptr
      (s.regs ptr + 1)
    ExecWithin w (ram[ fr ← cFr; ptr ← ptr + one ] : Code .standard 32) u t 2 := by
  intro t
  have c1 : ExecWithin w (Code.op (.copy fr cFr) : Code .standard 32) u
      (u.set fr (f₀ + 1 + (written ++ MinCostFlow.encodeInt ℓ' z).length)) 1 := by
    rw [← hu_fr_reg]; exact ExecWithin.copy
  have hup : (u.set fr (f₀ + 1 + (written ++ MinCostFlow.encodeInt ℓ' z).length)).regs ptr =
      s.regs ptr := by rw [set_regs_of_ne' _ (by decide), hu_lt ptr (by decide)]
  have hu1 : (u.set fr (f₀ + 1 + (written ++ MinCostFlow.encodeInt ℓ' z).length)).regs one = 1 := by
    rw [set_regs_of_ne' _ (by decide), hu_lt one (by decide), h1]
  have c2 : ExecWithin w (Code.op (.bin .add ptr ptr one) : Code .standard 32)
      (u.set fr (f₀ + 1 + (written ++ MinCostFlow.encodeInt ℓ' z).length)) t 1 := by
    simpa only [t, BinOp.eval, hup, hu1] using
      ExecWithin.bin (w := w) (f := .add) (d := ptr) (i := ptr) (j := one)
        (x := u.set fr (f₀ + 1 + (written ++ MinCostFlow.encodeInt ℓ' z).length))
        (by simpa only [BinOp.eval, hup, hu1] using hf_ptr1)
  exact c1.seq c2

/-- Converting and appending `*ptr` via `emitIntAtPtr` takes
`17 * intDigits ℓ z + 8 * intDigits ℓ' z + 21` instructions. -/
private theorem exec_emitIntAtPtr {w f₀ ℓ ℓ' : ℕ} {z : ℤ} {m₀ : ℕ → ℕ} {written : List ℕ}
    {s : Data 32} (hℓ : 1 ≤ ℓ) (hℓ' : 1 ≤ ℓ')
    (hf_pow : Fits w (2 ^ ℓ)) (hf_pow' : Fits w (2 ^ ℓ'))
    (h1 : s.regs one = 1) (hell : s.regs ellIn = ℓ) (hlw : s.regs limbW = ℓ')
    (hfr : s.regs fr = f₀ + 1 + written.length)
    (hptr_lt : s.regs ptr < f₀)
    (hz : HoldsInt m₀ (m₀ (s.regs ptr)) ℓ z)
    (hz_below : m₀ (s.regs ptr) + 2 + intDigits ℓ z ≤ f₀)
    (hwritten : Block.HoldsList (f₀ + 1) written s.mem)
    (hframe : MemUnchangedOutside m₀ s.mem f₀ (f₀ + 1 + written.length))
    (hf_ptr1 : Fits w (s.regs ptr + 1))
    (hf_end : Fits w (f₀ + 1 + (written ++ MinCostFlow.encodeInt ℓ' z).length)) :
    ∃ t, ExecWithin w emitIntAtPtr s t (17 * intDigits ℓ z + 8 * intDigits ℓ' z + 21) ∧
      Block.HoldsList (f₀ + 1) (written ++ MinCostFlow.encodeInt ℓ' z) t.mem ∧
      MemUnchangedOutside m₀ t.mem f₀ (f₀ + 1 + (written ++ MinCostFlow.encodeInt ℓ' z).length) ∧
      t.regs fr = f₀ + 1 + (written ++ MinCostFlow.encodeInt ℓ' z).length ∧
      t.regs ptr = s.regs ptr + 1 ∧
      ∀ r : Fin 32, r.1 < 12 → r ≠ fr → r ≠ ptr → t.regs r = s.regs r := by
  let a := (((s.set cSrc (m₀ (s.regs ptr))).set cEllIn ℓ).set cEllOut ℓ').set cFr
    (f₀ + 1 + written.length)
  obtain ⟨hpre, ha_lt⟩ := exec_emitIntAtPtr_pre (w := w) hell hlw hfr (hframe.eq_of_lt hptr_lt)
  have hc_src : (a.comap convBank).regs ConvertInt.src = m₀ (s.regs ptr) := by
    dsimp only [a, Data.comap, Function.comp_apply]; wram_simp
  have hc_in : (a.comap convBank).regs ConvertInt.ellIn = ℓ := by
    dsimp only [a, Data.comap, Function.comp_apply]; wram_simp
  have hc_out : (a.comap convBank).regs ConvertInt.ellOut = ℓ' := by
    dsimp only [a, Data.comap, Function.comp_apply]; wram_simp
  have hc_fr : (a.comap convBank).regs ConvertInt.fr = f₀ + 1 + written.length := by
    dsimp only [a, Data.comap, Function.comp_apply]; wram_simp
  have hz_a : HoldsInt (a.comap convBank).mem ((a.comap convBank).regs ConvertInt.src)
      ((a.comap convBank).regs ConvertInt.ellIn) z := by
    rw [hc_src, hc_in]; exact hz.of_memUnchangedOutside_left hframe hz_below
  have hlen_app : (written ++ MinCostFlow.encodeInt ℓ' z).length =
      written.length + (2 + intDigits ℓ' z) := by rw [List.length_append, length_encodeInt]
  obtain ⟨u, hu_exec, hu_spec, hu_frame⟩ := ExecWithin.rename_post convBank_injective
    (ConvertInt.exec (w := w) (z := z) (a.comap convBank) (hc_in ▸ hℓ) (hc_out ▸ hℓ')
      (hc_in ▸ hf_pow) (hc_out ▸ hf_pow') hz_a (by rw [hc_src, hc_in, hc_fr]; omega)
      (by rw [hc_fr, hc_out]; exact hf_end.of_le (by omega)))
  have hu_holds : HoldsInt u.mem (f₀ + 1 + written.length) ℓ' z := by
    have h := hu_spec.holds; rwa [hc_fr, hc_out] at h
  have hu_fr_reg : u.regs cFr = f₀ + 1 + (written ++ MinCostFlow.encodeInt ℓ' z).length := by
    have h := hu_spec.fr_eq; rw [hc_fr, hc_out] at h
    dsimp only [Data.comap, Function.comp_apply] at h; dsimp only [cFr]; omega
  have hu_mframe : MemUnchangedOutside s.mem u.mem (f₀ + 1 + written.length)
      (f₀ + 1 + (written ++ MinCostFlow.encodeInt ℓ' z).length) := by
    have h := hu_spec.frame; rw [hc_fr, hc_out] at h; exact h.mono le_rfl (by omega)
  have hu_lt : ∀ r : Fin 32, r.1 < 12 → u.regs r = s.regs r :=
    fun r hr => by rw [hu_frame r (convBank_ne_of_lt hr), ha_lt r hr]
  let t := (u.set fr (f₀ + 1 + (written ++ MinCostFlow.encodeInt ℓ' z).length)).set ptr
    (s.regs ptr + 1)
  have htail := exec_emitIntAtPtr_tail (w := w) (written := written) h1 hf_ptr1 hu_fr_reg hu_lt
  have hcomb : ExecWithin w emitIntAtPtr s t (17 * intDigits ℓ z + 8 * intDigits ℓ' z + 21) := by
    obtain ⟨n1, hn1, he1⟩ := hpre; obtain ⟨n2, hn2, he2⟩ := hu_exec
    obtain ⟨n3, hn3, he3⟩ := htail; rw [hc_in, hc_out] at hn2
    cases he1 with | seq h11 h12 => cases h12 with | seq h12 h13 =>
    cases h13 with | seq h13 h14 =>
    exact ⟨_, by omega, h11.seq (h12.seq (h13.seq (h14.seq (he2.seq he3))))⟩
  refine ⟨t, hcomb, ?_, ?_, by dsimp only [t]; wram_simp, by dsimp only [t]; wram_simp,
    fun r hr hne1 hne2 => by
      dsimp only [t]; rw [set_regs_of_ne' _ hne2, set_regs_of_ne' _ hne1, hu_lt r hr]⟩
  · dsimp only [t]; rw [Data.set_mem, Data.set_mem, Block.holdsList_append_iff]
    exact ⟨holdsList_of_memUnchangedOutside_left hwritten hu_mframe le_rfl, hu_holds⟩
  · dsimp only [t]; rw [Data.set_mem, Data.set_mem]
    exact hframe.trans_adj hu_mframe (by omega) (by omega)

/-- Prefix of `I.encode` after writing header `[I.limbWidth, I.n, I.m]` and `i` edges. -/
private def edgePrefix (I : MinCostFlow.Instance) (i : ℕ) : List ℕ :=
  I.limbWidth :: I.n :: I.m :: (I.edges.take i).flatMap (MinCostFlow.Edge.encode I.limbWidth)

/-- Prefix of `I.encode` after writing header, all edges, and `v` demands. -/
private def demPrefix (I : MinCostFlow.Instance) (v : ℕ) : List ℕ :=
  I.limbWidth :: I.n :: I.m ::
    (I.edges.flatMap (MinCostFlow.Edge.encode I.limbWidth) ++
      (I.demand.take v).flatMap (MinCostFlow.encodeInt I.limbWidth))

private theorem edgePrefix_length_le (I : MinCostFlow.Instance) (i : ℕ) :
    (edgePrefix I i).length ≤ I.encode.length := by
  have hsub : ((I.edges.take i).flatMap (MinCostFlow.Edge.encode I.limbWidth)).length ≤
      (I.edges.flatMap (MinCostFlow.Edge.encode I.limbWidth)).length := by
    have := (List.take_sublist i I.edges).flatMap (MinCostFlow.Edge.encode I.limbWidth)
    exact this.length_le
  simp only [edgePrefix, MinCostFlow.Instance.encode, List.length_cons, List.length_append]
  omega

private theorem demPrefix_length_le (I : MinCostFlow.Instance) (v : ℕ) :
    (demPrefix I v).length ≤ I.encode.length := by
  have hsub : ((I.demand.take v).flatMap (MinCostFlow.encodeInt I.limbWidth)).length ≤
      (I.demand.flatMap (MinCostFlow.encodeInt I.limbWidth)).length := by
    have := (List.take_sublist v I.demand).flatMap (MinCostFlow.encodeInt I.limbWidth)
    exact this.length_le
  simp only [demPrefix, MinCostFlow.Instance.encode, List.length_cons, List.length_append]
  omega

/-- Emit `e.tail` and `e.head` for edge `e` in `pass2EdgeBody`. -/
private theorem pass2Edge_endpoints {w p ℓ f₀ ℓ' : ℕ} {e : MinCostFlow.Edge}
    {m₀ : ℕ → ℕ} {written : List ℕ} {s : Data 32}
    (h1 : s.regs one = 1) (hptr : s.regs ptr = p) (hfr : s.regs fr = f₀ + 1 + written.length)
    (he : HoldsEdge m₀ p ℓ e) (heb : EdgeBelow m₀ p ℓ f₀ e)
    (hwr : Block.HoldsList (f₀ + 1) written s.mem)
    (hframe : MemUnchangedOutside m₀ s.mem f₀ (f₀ + 1 + written.length))
    (hf_end : Fits w (f₀ + 1 + (((((written ++ [e.tail]) ++ [e.head]) ++
      MinCostFlow.encodeInt ℓ' e.lower) ++ MinCostFlow.encodeInt ℓ' e.upper) ++
      MinCostFlow.encodeInt ℓ' e.cost).length)) :
    ∃ s2, ExecWithin w (emitWordAtPtr.seq emitWordAtPtr) s s2 8 ∧
      Block.HoldsList (f₀ + 1) ((written ++ [e.tail]) ++ [e.head]) s2.mem ∧
      MemUnchangedOutside m₀ s2.mem f₀ (f₀ + 1 + ((written ++ [e.tail]) ++ [e.head]).length) ∧
      s2.regs fr = f₀ + 1 + ((written ++ [e.tail]) ++ [e.head]).length ∧
      s2.regs ptr = p + 2 ∧
      ∀ r : Fin 32, r.1 < 12 → r ≠ fr → r ≠ ptr → s2.regs r = s.regs r := by
  have hf_p : ∀ k ≤ 2, Fits w (p + k) := fun k hk => hf_end.of_le (by have := heb.rec_below; omega)
  obtain ⟨s1, hs1_exec, hs1_wr, hs1_mfr, hs1_fr, hs1_ptr, hs1_r⟩ :=
    exec_emitWordAtPtr (w := w) (s := s) (v := e.tail) h1 hfr
      (by have := heb.rec_below; omega) (by rw [hptr]; exact he.tail_eq) hwr hframe
      (hf_end.of_le (by simp only [List.length_append, List.length_singleton]; omega))
      (by rw [hptr]; exact hf_p 1 (by omega))
  obtain ⟨s2, hs2_exec, hs2_wr, hs2_mfr, hs2_fr, hs2_ptr, hs2_r⟩ :=
    exec_emitWordAtPtr (w := w) (s := s1) (v := e.head)
      (by rw [hs1_r one (by decide) (by decide) (by decide), h1]) hs1_fr
      (by rw [hs1_ptr, hptr]; have := heb.rec_below; omega)
      (by rw [hs1_ptr, hptr]; exact he.head_eq) hs1_wr hs1_mfr
      (hf_end.of_le (by simp only [List.length_append, List.length_singleton]; omega))
      (by rw [hs1_ptr, hptr]; exact hf_p 2 (by omega))
  exact ⟨s2, hs1_exec.seq hs2_exec, hs2_wr, hs2_mfr, hs2_fr,
    by rw [hs2_ptr, hs1_ptr, hptr],
    fun r hr h1' h2' => by rw [hs2_r r hr h1' h2', hs1_r r hr h1' h2']⟩

/-- Emit `e.lower`, `e.upper`, and `e.cost` for edge `e` in `pass2EdgeBody`. -/
private theorem pass2Edge_ints {w p ℓ f₀ ℓ' : ℕ} {e : MinCostFlow.Edge}
    {m₀ : ℕ → ℕ} {written : List ℕ} {s : Data 32}
    (hℓ : 1 ≤ ℓ) (hℓ' : 1 ≤ ℓ') (hf_pow : Fits w (2 ^ ℓ)) (hf_pow' : Fits w (2 ^ ℓ'))
    (h1 : s.regs one = 1) (hell : s.regs ellIn = ℓ) (hlw : s.regs limbW = ℓ')
    (hptr : s.regs ptr = p + 2) (hfr : s.regs fr = f₀ + 1 + written.length)
    (he : HoldsEdge m₀ p ℓ e) (heb : EdgeBelow m₀ p ℓ f₀ e)
    (hwr : Block.HoldsList (f₀ + 1) written s.mem)
    (hframe : MemUnchangedOutside m₀ s.mem f₀ (f₀ + 1 + written.length))
    (hf_end : Fits w (f₀ + 1 + (((written ++ MinCostFlow.encodeInt ℓ' e.lower) ++
      MinCostFlow.encodeInt ℓ' e.upper) ++ MinCostFlow.encodeInt ℓ' e.cost).length)) :
    ∃ s5, ExecWithin w (emitIntAtPtr.seq (emitIntAtPtr.seq emitIntAtPtr)) s s5
        (17 * edgeInputDigits ℓ e +
          8 * (intDigits ℓ' e.lower + intDigits ℓ' e.upper + intDigits ℓ' e.cost) + 63) ∧
      Block.HoldsList (f₀ + 1) (((written ++ MinCostFlow.encodeInt ℓ' e.lower) ++
        MinCostFlow.encodeInt ℓ' e.upper) ++ MinCostFlow.encodeInt ℓ' e.cost) s5.mem ∧
      MemUnchangedOutside m₀ s5.mem f₀ (f₀ + 1 + (((written ++ MinCostFlow.encodeInt ℓ' e.lower) ++
        MinCostFlow.encodeInt ℓ' e.upper) ++ MinCostFlow.encodeInt ℓ' e.cost).length) ∧
      s5.regs fr = f₀ + 1 + (((written ++ MinCostFlow.encodeInt ℓ' e.lower) ++
        MinCostFlow.encodeInt ℓ' e.upper) ++ MinCostFlow.encodeInt ℓ' e.cost).length ∧
      s5.regs ptr = p + 5 ∧
      ∀ r : Fin 32, r.1 < 12 → r ≠ fr → r ≠ ptr → s5.regs r = s.regs r := by
  have hf_p : ∀ k ≤ 5, Fits w (p + k) := fun k hk => hf_end.of_le (by have := heb.rec_below; omega)
  obtain ⟨s3, hs3_exec, hs3_wr, hs3_mfr, hs3_fr, hs3_ptr, hs3_r⟩ :=
    exec_emitIntAtPtr (w := w) (z := e.lower) hℓ hℓ' hf_pow hf_pow' (s := s) h1 hell hlw hfr
      (by rw [hptr]; have := heb.rec_below; omega)
      (by rw [hptr]; exact he.lower_holds) (by rw [hptr]; exact heb.lower_below) hwr hframe
      (by rw [hptr]; exact hf_p 3 (by omega))
      (hf_end.of_le (by simp only [List.length_append]; omega))
  obtain ⟨s4, hs4_exec, hs4_wr, hs4_mfr, hs4_fr, hs4_ptr, hs4_r⟩ :=
    exec_emitIntAtPtr (w := w) (z := e.upper) hℓ hℓ' hf_pow hf_pow' (s := s3)
      (by rw [hs3_r one (by decide) (by decide) (by decide), h1])
      (by rw [hs3_r ellIn (by decide) (by decide) (by decide), hell])
      (by rw [hs3_r limbW (by decide) (by decide) (by decide), hlw]) hs3_fr
      (by rw [hs3_ptr, hptr]; have := heb.rec_below; omega)
      (by rw [hs3_ptr, hptr]; exact he.upper_holds) (by rw [hs3_ptr, hptr]; exact heb.upper_below)
      hs3_wr hs3_mfr (by rw [hs3_ptr, hptr]; exact hf_p 4 (by omega))
      (hf_end.of_le (by simp only [List.length_append]; omega))
  obtain ⟨s5, hs5_exec, hs5_wr, hs5_mfr, hs5_fr, hs5_ptr, hs5_r⟩ :=
    exec_emitIntAtPtr (w := w) (z := e.cost) hℓ hℓ' hf_pow hf_pow' (s := s4)
      (by rw [hs4_r one (by decide) (by decide) (by decide),
              hs3_r one (by decide) (by decide) (by decide), h1])
      (by rw [hs4_r ellIn (by decide) (by decide) (by decide),
              hs3_r ellIn (by decide) (by decide) (by decide), hell])
      (by rw [hs4_r limbW (by decide) (by decide) (by decide),
              hs3_r limbW (by decide) (by decide) (by decide), hlw]) hs4_fr
      (by rw [hs4_ptr, hs3_ptr, hptr]; have := heb.rec_below; omega)
      (by rw [hs4_ptr, hs3_ptr, hptr, show p + 2 + 1 + 1 = p + 4 by omega]; exact he.cost_holds)
      (by rw [hs4_ptr, hs3_ptr, hptr, show p + 2 + 1 + 1 = p + 4 by omega]; exact heb.cost_below)
      hs4_wr hs4_mfr (by rw [hs4_ptr, hs3_ptr, hptr]; exact hf_p 5 (by omega)) hf_end
  exact ⟨s5, (hs3_exec.seq (hs4_exec.seq hs5_exec)).mono (by unfold edgeInputDigits; omega),
    hs5_wr, hs5_mfr, hs5_fr, by rw [hs5_ptr, hs4_ptr, hs3_ptr, hptr],
    fun r hr h1' h2' => by rw [hs5_r r hr h1' h2', hs4_r r hr h1' h2', hs3_r r hr h1' h2']⟩

/-- One iteration of `pass2EdgeBody` on edge `i < I.m`. -/
private theorem pass2EdgeBody_step {w e₀ d₀ ℓ f₀ : ℕ} {I : MinCostFlow.Instance} {m₀ : ℕ → ℕ}
    (hℓ : 1 ≤ ℓ) (hf_pow : Fits w (2 ^ ℓ)) (hf_pow' : Fits w (2 ^ I.limbWidth))
    (hf_fr : Fits w (f₀ + 1 + I.encode.length))
    (hinst : HoldsInstance m₀ e₀ d₀ ℓ I) (hbelow : InstanceBelow m₀ e₀ d₀ ℓ f₀ I)
    {s : Data 32} (hsf : P2Fixed I.n I.m e₀ d₀ ℓ f₀ I.limbWidth I.bitLength s)
    (hlt : s.regs idx < I.m) (hptr : s.regs ptr = e₀ + 5 * s.regs idx)
    (hfr : s.regs fr = f₀ + 1 + (edgePrefix I (s.regs idx)).length)
    (hwr : Block.HoldsList (f₀ + 1) (edgePrefix I (s.regs idx)) s.mem)
    (hframe : MemUnchangedOutside m₀ s.mem f₀ (f₀ + 1 + (edgePrefix I (s.regs idx)).length)) :
    ∃ t, ExecWithin w pass2EdgeBody s t
        (17 * edgeInputDigits ℓ (I.edges[s.regs idx]'hlt) +
          9 * (MinCostFlow.Edge.encode I.limbWidth (I.edges[s.regs idx]'hlt)).length) ∧
      P2Fixed I.n I.m e₀ d₀ ℓ f₀ I.limbWidth I.bitLength t ∧
      t.regs idx = s.regs idx + 1 ∧ t.regs ptr = e₀ + 5 * (s.regs idx + 1) ∧
      t.regs fr = f₀ + 1 + (edgePrefix I (s.regs idx + 1)).length ∧
      Block.HoldsList (f₀ + 1) (edgePrefix I (s.regs idx + 1)) t.mem ∧
      MemUnchangedOutside m₀ t.mem f₀ (f₀ + 1 + (edgePrefix I (s.regs idx + 1)).length) := by
  let e := I.edges[s.regs idx]'hlt
  have he : HoldsEdge m₀ (e₀ + 5 * s.regs idx) ℓ e := hinst.edges (s.regs idx) hlt
  have heb : EdgeBelow m₀ (e₀ + 5 * s.regs idx) ℓ f₀ e := hbelow.edges_below (s.regs idx) hlt
  have hℓ' : 1 ≤ I.limbWidth := by have := two_le_limbWidth I; omega
  have happ : edgePrefix I (s.regs idx + 1) =
      ((((edgePrefix I (s.regs idx) ++ [e.tail]) ++ [e.head]) ++
        MinCostFlow.encodeInt I.limbWidth e.lower) ++
        MinCostFlow.encodeInt I.limbWidth e.upper) ++
        MinCostFlow.encodeInt I.limbWidth e.cost := by
    simp only [edgePrefix, List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some,
      List.flatMap_append, List.flatMap_singleton, MinCostFlow.Edge.encode, List.append_assoc,
      List.cons_append, List.nil_append]; rfl
  have hf_end : Fits w (f₀ + 1 + (((((edgePrefix I (s.regs idx) ++ [e.tail]) ++ [e.head]) ++
      MinCostFlow.encodeInt I.limbWidth e.lower) ++ MinCostFlow.encodeInt I.limbWidth e.upper) ++
      MinCostFlow.encodeInt I.limbWidth e.cost).length) :=
    hf_fr.of_le (by rw [← happ]; have := edgePrefix_length_le I (s.regs idx + 1); omega)
  have hf_i1 : Fits w (s.regs idx + 1) := hf_fr.of_le (by have := encode_length_ge I; omega)
  obtain ⟨s2, hs2_exec, hs2_wr, hs2_mfr, hs2_fr, hs2_ptr, hs2_r⟩ :=
    pass2Edge_endpoints hsf.one_eq hptr hfr he heb hwr hframe hf_end
  obtain ⟨s5, hs5_exec, hs5_wr, hs5_mfr, hs5_fr, hs5_ptr, hs5_r⟩ :=
    pass2Edge_ints hℓ hℓ' hf_pow hf_pow' (s := s2)
      (by rw [hs2_r one (by decide) (by decide) (by decide), hsf.one_eq])
      (by rw [hs2_r ellIn (by decide) (by decide) (by decide), hsf.ell_eq])
      (by rw [hs2_r limbW (by decide) (by decide) (by decide), hsf.limbW_eq])
      hs2_ptr hs2_fr he heb hs2_wr hs2_mfr hf_end
  have hs5_lt : ∀ r : Fin 32, r.1 < 12 → r ≠ fr → r ≠ ptr → s5.regs r = s.regs r :=
    fun r hr h1 h2 => by rw [hs5_r r hr h1 h2, hs2_r r hr h1 h2]
  let t := s5.set idx (s.regs idx + 1)
  have hinc : ExecWithin w (Code.op (.bin .add idx idx one) : Code .standard 32) s5 t 1 := by
    have hi : s5.regs idx = s.regs idx := hs5_lt idx (by decide) (by decide) (by decide)
    have h1 : s5.regs one = 1 := by
      rw [hs5_lt one (by decide) (by decide) (by decide), hsf.one_eq]
    simpa only [t, BinOp.eval, hi, h1] using
      ExecWithin.bin (w := w) (f := .add) (d := idx) (i := idx) (j := one) (x := s5)
        (by simpa only [BinOp.eval, hi, h1] using hf_i1)
  have hlen_e := length_edgeEncode I.limbWidth e
  have hcomb : ExecWithin w pass2EdgeBody s t
      (17 * edgeInputDigits ℓ e + 9 * (MinCostFlow.Edge.encode I.limbWidth e).length) := by
    obtain ⟨n1, hn1, he1⟩ := hs2_exec; obtain ⟨n2, hn2, he2⟩ := hs5_exec
    obtain ⟨n3, hn3, he3⟩ := hinc
    cases he1 with | seq h11 h12 => cases he2 with | seq h21 h22 => cases h22 with | seq h22 h23 =>
    exact ⟨_, by unfold edgeInputDigits at hlen_e hn2 ⊢; omega,
      h11.seq (h12.seq (h21.seq (h22.seq (h23.seq he3))))⟩
  refine ⟨t, hcomb, hsf.of_regs_lt (fun r hr h1 h2 h3 => by
      dsimp only [t]; rw [set_regs_of_ne' _ h3, hs5_lt r hr h1 h2]),
    by dsimp only [t]; wram_simp, by dsimp only [t]; wram_simp [hs5_ptr]; omega,
    by dsimp only [t]; wram_simp [hs5_fr, ← happ],
    by dsimp only [t]; rw [Data.set_mem, happ]; exact hs5_wr,
    by dsimp only [t]; rw [Data.set_mem, happ]; exact hs5_mfr⟩

/-- Inductive suffix proof of the Pass 2 edge loop with `R = I.m - s.regs idx` remaining edges. -/
private theorem exec_pass2EdgeLoop_aux {w e₀ d₀ ℓ f₀ : ℕ} {I : MinCostFlow.Instance} {m₀ : ℕ → ℕ}
    (hℓ : 1 ≤ ℓ) (hf_pow : Fits w (2 ^ ℓ)) (hf_pow' : Fits w (2 ^ I.limbWidth))
    (hf_fr : Fits w (f₀ + 1 + I.encode.length))
    (hinst : HoldsInstance m₀ e₀ d₀ ℓ I) (hbelow : InstanceBelow m₀ e₀ d₀ ℓ f₀ I) :
    ∀ R, ∀ {s : Data 32}, P2Fixed I.n I.m e₀ d₀ ℓ f₀ I.limbWidth I.bitLength s →
      s.regs idx ≤ I.m → I.m - s.regs idx = R → s.regs ptr = e₀ + 5 * s.regs idx →
      s.regs fr = f₀ + 1 + (edgePrefix I (s.regs idx)).length →
      Block.HoldsList (f₀ + 1) (edgePrefix I (s.regs idx)) s.mem →
      MemUnchangedOutside m₀ s.mem f₀ (f₀ + 1 + (edgePrefix I (s.regs idx)).length) →
      ∃ t, ExecWithin w (Code.loop (.lt idx mReg) pass2EdgeBody) s t
          (17 * ((I.edges.drop (s.regs idx)).map (edgeInputDigits ℓ)).sum +
            10 * ((I.edges.drop (s.regs idx)).flatMap (MinCostFlow.Edge.encode I.limbWidth)).length
            + 2) ∧
        P2Fixed I.n I.m e₀ d₀ ℓ f₀ I.limbWidth I.bitLength t ∧
        t.regs fr = f₀ + 1 + (demPrefix I 0).length ∧
        Block.HoldsList (f₀ + 1) (demPrefix I 0) t.mem ∧
        MemUnchangedOutside m₀ t.mem f₀ (f₀ + 1 + (demPrefix I 0).length) := by
  intro R
  induction R with
  | zero =>
    intro s hsf hle hR hptr hfr hwr hframe
    have heq : s.regs idx = I.m := by omega
    have hexit := ExecWithin.loop_exit (B := .standard) (w := w) (body := pass2EdgeBody)
      (cond := .lt idx mReg) (x := s) (by simp only [Cond.holds_lt, hsf.m_eq]; omega)
    have hpf : edgePrefix I (s.regs idx) = demPrefix I 0 := by
      simp only [edgePrefix, demPrefix, heq, show I.m = I.edges.length from rfl, List.take_length,
        List.take_zero, List.flatMap_nil, List.append_nil]
    rw [hpf] at hfr hwr hframe
    exact ⟨s, hexit.mono (by omega), hsf, hfr, hwr, hframe⟩
  | succ R ih =>
    intro s hsf hle hR hptr hfr hwr hframe
    have hlt : s.regs idx < I.m := by omega
    have hcond : (Cond.lt idx mReg).Holds s := by simp only [Cond.holds_lt, hsf.m_eq]; exact hlt
    have hdrop1 : ((I.edges.drop (s.regs idx)).map (edgeInputDigits ℓ)).sum =
        edgeInputDigits ℓ (I.edges[s.regs idx]'hlt) +
        ((I.edges.drop (s.regs idx + 1)).map (edgeInputDigits ℓ)).sum := by
      rw [List.drop_eq_getElem_cons hlt, List.map_cons, List.sum_cons]
    have hdrop2 :
        ((I.edges.drop (s.regs idx)).flatMap (MinCostFlow.Edge.encode I.limbWidth)).length =
        (MinCostFlow.Edge.encode I.limbWidth (I.edges[s.regs idx]'hlt)).length +
        ((I.edges.drop (s.regs idx + 1)).flatMap (MinCostFlow.Edge.encode I.limbWidth)).length := by
      rw [List.drop_eq_getElem_cons hlt, List.flatMap_cons, List.length_append]
    have hge8 : 8 ≤ (MinCostFlow.Edge.encode I.limbWidth (I.edges[s.regs idx]'hlt)).length := by
      rw [length_edgeEncode]; omega
    obtain ⟨u, hu_exec, huf, hui, hup, hufr, huwr, humfr⟩ :=
      pass2EdgeBody_step hℓ hf_pow hf_pow' hf_fr hinst hbelow hsf hlt hptr hfr hwr hframe
    obtain ⟨t, ht_exec, htf, htfr, htwr, htmfr⟩ :=
      ih huf (by omega) (by omega) (by omega) (by rw [hui]; exact hufr)
        (by rw [hui]; exact huwr) (by rw [hui]; exact humfr)
    exact ⟨t, (ExecWithin.loop_iter hcond hu_exec ht_exec).mono
      (by rw [hui, hdrop1, hdrop2]; omega), htf, htfr, htwr, htmfr⟩

/-- Full Pass 2 edge loop over `0 .. I.m - 1`. -/
private theorem exec_pass2EdgeLoop {w e₀ d₀ ℓ f₀ : ℕ} {I : MinCostFlow.Instance} {m₀ : ℕ → ℕ}
    (hℓ : 1 ≤ ℓ) (hf_pow : Fits w (2 ^ ℓ)) (hf_pow' : Fits w (2 ^ I.limbWidth))
    (hf_fr : Fits w (f₀ + 1 + I.encode.length))
    (hinst : HoldsInstance m₀ e₀ d₀ ℓ I) (hbelow : InstanceBelow m₀ e₀ d₀ ℓ f₀ I)
    {s : Data 32} (hsf : P2Fixed I.n I.m e₀ d₀ ℓ f₀ I.limbWidth I.bitLength s)
    (hi0 : s.regs idx = 0) (hptr0 : s.regs ptr = e₀)
    (hfr0 : s.regs fr = f₀ + 1 + 3)
    (hwr0 : Block.HoldsList (f₀ + 1) [I.limbWidth, I.n, I.m] s.mem)
    (hframe0 : MemUnchangedOutside m₀ s.mem f₀ (f₀ + 1 + 3)) :
    ∃ t, ExecWithin w (Code.loop (.lt idx mReg) pass2EdgeBody) s t
        (17 * (I.edges.map (edgeInputDigits ℓ)).sum +
          10 * (I.edges.flatMap (MinCostFlow.Edge.encode I.limbWidth)).length + 2) ∧
      P2Fixed I.n I.m e₀ d₀ ℓ f₀ I.limbWidth I.bitLength t ∧
      t.regs fr = f₀ + 1 + (demPrefix I 0).length ∧
      Block.HoldsList (f₀ + 1) (demPrefix I 0) t.mem ∧
      MemUnchangedOutside m₀ t.mem f₀ (f₀ + 1 + (demPrefix I 0).length) := by
  have h0 : edgePrefix I (s.regs idx) = [I.limbWidth, I.n, I.m] := by
    simp only [edgePrefix, hi0, List.take_zero, List.flatMap_nil]
  have h := exec_pass2EdgeLoop_aux hℓ hf_pow hf_pow' hf_fr hinst hbelow I.m hsf (by omega)
    (by omega) (by omega) (by rw [h0]; exact hfr0) (by rw [h0]; exact hwr0)
    (by rw [h0]; exact hframe0)
  rwa [hi0, List.drop_zero] at h

/-- One iteration of `pass2DemBody` on vertex `v < I.n`. -/
private theorem pass2DemBody_step {w e₀ d₀ ℓ f₀ : ℕ} {I : MinCostFlow.Instance} {m₀ : ℕ → ℕ}
    (hℓ : 1 ≤ ℓ) (hf_pow : Fits w (2 ^ ℓ)) (hf_pow' : Fits w (2 ^ I.limbWidth))
    (hf_fr : Fits w (f₀ + 1 + I.encode.length))
    (hinst : HoldsInstance m₀ e₀ d₀ ℓ I) (hbelow : InstanceBelow m₀ e₀ d₀ ℓ f₀ I)
    {s : Data 32} (hsf : P2Fixed I.n I.m e₀ d₀ ℓ f₀ I.limbWidth I.bitLength s)
    (hlt : s.regs idx < I.demand.length) (hptr : s.regs ptr = d₀ + s.regs idx)
    (hfr : s.regs fr = f₀ + 1 + (demPrefix I (s.regs idx)).length)
    (hwr : Block.HoldsList (f₀ + 1) (demPrefix I (s.regs idx)) s.mem)
    (hframe : MemUnchangedOutside m₀ s.mem f₀ (f₀ + 1 + (demPrefix I (s.regs idx)).length)) :
    ∃ t, ExecWithin w pass2DemBody s t
        (17 * intDigits ℓ (I.demand[s.regs idx]'hlt) +
          11 * (MinCostFlow.encodeInt I.limbWidth (I.demand[s.regs idx]'hlt)).length) ∧
      P2Fixed I.n I.m e₀ d₀ ℓ f₀ I.limbWidth I.bitLength t ∧
      t.regs idx = s.regs idx + 1 ∧ t.regs ptr = d₀ + (s.regs idx + 1) ∧
      t.regs fr = f₀ + 1 + (demPrefix I (s.regs idx + 1)).length ∧
      Block.HoldsList (f₀ + 1) (demPrefix I (s.regs idx + 1)) t.mem ∧
      MemUnchangedOutside m₀ t.mem f₀ (f₀ + 1 + (demPrefix I (s.regs idx + 1)).length) := by
  let d := I.demand[s.regs idx]'hlt
  have hℓ' : 1 ≤ I.limbWidth := by have := two_le_limbWidth I; omega
  have happ : demPrefix I (s.regs idx + 1) =
      demPrefix I (s.regs idx) ++ MinCostFlow.encodeInt I.limbWidth d := by
    simp only [demPrefix, List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some,
      List.flatMap_append, List.flatMap_singleton, List.append_assoc, List.cons_append]; rfl
  have hlen_next := demPrefix_length_le I (s.regs idx + 1)
  have hf_v1 : Fits w (s.regs idx + 1) := hf_fr.of_le (by have := encode_length_ge I; omega)
  obtain ⟨u, hu_exec, hu_wr, hu_mfr, hu_fr, hu_ptr, hu_r⟩ :=
    exec_emitIntAtPtr (w := w) (z := d) hℓ hℓ' hf_pow hf_pow' (s := s)
      hsf.one_eq hsf.ell_eq hsf.limbW_eq hfr
      (by rw [hptr]; have := hbelow.demArr_below; have := hinst.demand_len; omega)
      (by rw [hptr]; exact hinst.demands (s.regs idx) hlt)
      (by rw [hptr]; exact hbelow.demands_below (s.regs idx) hlt)
      hwr hframe
      (hf_fr.of_le (by rw [hptr]; have := hbelow.demArr_below; have := hinst.demand_len; omega))
      (hf_fr.of_le (by rw [← happ]; omega))
  let t := u.set idx (s.regs idx + 1)
  have hinc : ExecWithin w (Code.op (.bin .add idx idx one) : Code .standard 32) u t 1 := by
    have hi : u.regs idx = s.regs idx := hu_r idx (by decide) (by decide) (by decide)
    have h1 : u.regs one = 1 := by rw [hu_r one (by decide) (by decide) (by decide), hsf.one_eq]
    simpa only [t, BinOp.eval, hi, h1] using
      ExecWithin.bin (w := w) (f := .add) (d := idx) (i := idx) (j := one) (x := u)
        (by simpa only [BinOp.eval, hi, h1] using hf_v1)
  have hlen_d := length_encodeInt I.limbWidth d
  refine ⟨t, (hu_exec.seq hinc).mono (by dsimp only [d] at hlen_d ⊢; omega),
    ⟨by dsimp only [t]; wram_simp [hu_r nReg (by decide) (by decide) (by decide), hsf.n_eq],
     by dsimp only [t]; wram_simp [hu_r mReg (by decide) (by decide) (by decide), hsf.m_eq],
     by dsimp only [t]; wram_simp [hu_r edgeBase (by decide) (by decide) (by decide), hsf.e_eq],
     by dsimp only [t]; wram_simp [hu_r demBase (by decide) (by decide) (by decide), hsf.d_eq],
     by dsimp only [t]; wram_simp [hu_r ellIn (by decide) (by decide) (by decide), hsf.ell_eq],
     by dsimp only [t]; wram_simp [hu_r outAddr (by decide) (by decide) (by decide), hsf.out_eq],
     by dsimp only [t]; wram_simp [hu_r limbW (by decide) (by decide) (by decide), hsf.limbW_eq],
     by dsimp only [t]; wram_simp [hu_r bitLen (by decide) (by decide) (by decide), hsf.bitLen_eq],
     by dsimp only [t]; wram_simp [hu_r one (by decide) (by decide) (by decide), hsf.one_eq]⟩,
    by dsimp only [t]; wram_simp, by dsimp only [t]; wram_simp [hu_ptr, hptr]; omega,
    by dsimp only [t]; wram_simp [hu_fr, ← happ],
    by dsimp only [t]; rw [Data.set_mem, happ]; exact hu_wr,
    by dsimp only [t]; rw [Data.set_mem, happ]; exact hu_mfr⟩

/-- Full Pass 2 demand loop over `0 .. I.n - 1`. -/
private theorem exec_pass2DemLoop {w e₀ d₀ ℓ f₀ : ℕ} {I : MinCostFlow.Instance} {m₀ : ℕ → ℕ}
    (hℓ : 1 ≤ ℓ) (hf_pow : Fits w (2 ^ ℓ)) (hf_pow' : Fits w (2 ^ I.limbWidth))
    (hf_fr : Fits w (f₀ + 1 + I.encode.length))
    (hinst : HoldsInstance m₀ e₀ d₀ ℓ I) (hbelow : InstanceBelow m₀ e₀ d₀ ℓ f₀ I)
    {s : Data 32} (hsf : P2Fixed I.n I.m e₀ d₀ ℓ f₀ I.limbWidth I.bitLength s)
    (hi0 : s.regs idx = 0) (hptr0 : s.regs ptr = d₀)
    (hfr0 : s.regs fr = f₀ + 1 + (demPrefix I 0).length)
    (hwr0 : Block.HoldsList (f₀ + 1) (demPrefix I 0) s.mem)
    (hframe0 : MemUnchangedOutside m₀ s.mem f₀ (f₀ + 1 + (demPrefix I 0).length)) :
    ∃ t, ExecWithin w (Code.loop (.lt idx nReg) pass2DemBody) s t
        (17 * (I.demand.map (intDigits ℓ)).sum +
          12 * (I.demand.flatMap (MinCostFlow.encodeInt I.limbWidth)).length + 2) ∧
      P2Fixed I.n I.m e₀ d₀ ℓ f₀ I.limbWidth I.bitLength t ∧
      t.regs fr = f₀ + 1 + I.encode.length ∧
      Block.HoldsList (f₀ + 1) I.encode t.mem ∧
      MemUnchangedOutside m₀ t.mem f₀ (f₀ + 1 + I.encode.length) := by
  suffices ∀ R, ∀ {s : Data 32}, P2Fixed I.n I.m e₀ d₀ ℓ f₀ I.limbWidth I.bitLength s →
      s.regs idx ≤ I.n → I.n - s.regs idx = R → s.regs ptr = d₀ + s.regs idx →
      s.regs fr = f₀ + 1 + (demPrefix I (s.regs idx)).length →
      Block.HoldsList (f₀ + 1) (demPrefix I (s.regs idx)) s.mem →
      MemUnchangedOutside m₀ s.mem f₀ (f₀ + 1 + (demPrefix I (s.regs idx)).length) →
      ∃ t, ExecWithin w (Code.loop (.lt idx nReg) pass2DemBody) s t
          (17 * ((I.demand.drop (s.regs idx)).map (intDigits ℓ)).sum +
            12 * ((I.demand.drop (s.regs idx)).flatMap (MinCostFlow.encodeInt I.limbWidth)).length
            + 2) ∧
        P2Fixed I.n I.m e₀ d₀ ℓ f₀ I.limbWidth I.bitLength t ∧
        t.regs fr = f₀ + 1 + I.encode.length ∧
        Block.HoldsList (f₀ + 1) I.encode t.mem ∧
        MemUnchangedOutside m₀ t.mem f₀ (f₀ + 1 + I.encode.length) by
    have := this I.n hsf (by omega) (by omega) (by omega) (by rw [hi0]; exact hfr0)
      (by rw [hi0]; exact hwr0) (by rw [hi0]; exact hframe0)
    rwa [hi0, List.drop_zero] at this
  intro R
  induction R with
  | zero =>
    intro s hsf hle hR hptr hfr hwr hframe
    have heq : s.regs idx = I.n := by omega
    have hexit := ExecWithin.loop_exit (B := .standard) (w := w) (body := pass2DemBody)
      (cond := .lt idx nReg) (x := s) (by simp only [Cond.holds_lt, hsf.n_eq]; omega)
    have hpf : demPrefix I (s.regs idx) = I.encode := by
      simp only [demPrefix, MinCostFlow.Instance.encode, heq, ← hinst.demand_len, List.take_length]
    rw [hpf] at hfr hwr hframe
    exact ⟨s, hexit.mono (by omega), hsf, hfr, hwr, hframe⟩
  | succ R ih =>
    intro s hsf hle hR hptr hfr hwr hframe
    have hlt : s.regs idx < I.demand.length := by rw [hinst.demand_len]; omega
    have hcond : (Cond.lt idx nReg).Holds s := by
      simp only [Cond.holds_lt, hsf.n_eq]; rw [← hinst.demand_len]; exact hlt
    have hdrop1 : ((I.demand.drop (s.regs idx)).map (intDigits ℓ)).sum =
        intDigits ℓ (I.demand[s.regs idx]'hlt) +
        ((I.demand.drop (s.regs idx + 1)).map (intDigits ℓ)).sum := by
      rw [List.drop_eq_getElem_cons hlt, List.map_cons, List.sum_cons]
    have hdrop2 :
        ((I.demand.drop (s.regs idx)).flatMap (MinCostFlow.encodeInt I.limbWidth)).length =
        (MinCostFlow.encodeInt I.limbWidth (I.demand[s.regs idx]'hlt)).length +
        ((I.demand.drop (s.regs idx + 1)).flatMap (MinCostFlow.encodeInt I.limbWidth)).length := by
      rw [List.drop_eq_getElem_cons hlt, List.flatMap_cons, List.length_append]
    have hge2 : 2 ≤ (MinCostFlow.encodeInt I.limbWidth (I.demand[s.regs idx]'hlt)).length := by
      rw [length_encodeInt]; omega
    obtain ⟨u, hu_exec, huf, hui, hup, hufr, huwr, humfr⟩ :=
      pass2DemBody_step hℓ hf_pow hf_pow' hf_fr hinst hbelow hsf hlt hptr hfr hwr hframe
    obtain ⟨t, ht_exec, htf, htfr, htwr, htmfr⟩ :=
      ih huf (by omega) (by omega) (by omega) (by rw [hui]; exact hufr)
        (by rw [hui]; exact huwr) (by rw [hui]; exact humfr)
    exact ⟨t, (ExecWithin.loop_iter hcond hu_exec ht_exec).mono
      (by rw [hui, hdrop1, hdrop2]; omega), htf, htfr, htwr, htmfr⟩

/-- Execution of `pass2Init`: writes the 3-word header `[limbWidth, n, m]` at `fr + 1`. -/
private theorem exec_pass2Init {w : ℕ} {I : MinCostFlow.Instance} {x s : Data 32}
    (hf_fr : Fits w (x.regs fr + 1 + I.encode.length)) (hp1 : Pass1Spec x s I) :
    ∃ u, ExecWithin w pass2Init s u 10 ∧
      P2Fixed I.n I.m (x.regs edgeBase) (x.regs demBase) (x.regs ellIn) (x.regs fr)
        I.limbWidth I.bitLength u ∧
      u.regs idx = 0 ∧ u.regs ptr = x.regs edgeBase ∧ u.regs fr = x.regs fr + 1 + 3 ∧
      Block.HoldsList (x.regs fr + 1) [I.limbWidth, I.n, I.m] u.mem ∧
      MemUnchangedOutside x.mem u.mem (x.regs fr) (x.regs fr + 1 + 3) := by
  have hge3 : 3 ≤ I.encode.length := by have := encode_length_ge I; omega
  have hf_f1 : Fits w (x.regs fr + 1) := hf_fr.of_le (by omega)
  have hf_f2 : Fits w (x.regs fr + 1 + 1) := hf_fr.of_le (by omega)
  have hf_f3 : Fits w (x.regs fr + 1 + 1 + 1) := hf_fr.of_le (by omega)
  have hf_f4 : Fits w (x.regs fr + 1 + 1 + 1 + 1) := hf_fr.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold pass2Init
  wram_exec [hp1.fr_eq, hp1.one_eq, hp1.limbW_eq, hp1.n_eq, hp1.m_eq, hp1.edgeBase_eq,
    hf_f1, hf_f2, hf_f3, hf_f4]
  refine ⟨⟨by wram_simp [hp1.n_eq], by wram_simp [hp1.m_eq], by wram_simp [hp1.edgeBase_eq],
    by wram_simp [hp1.demBase_eq], by wram_simp [hp1.ellIn_eq], by wram_simp,
    by wram_simp [hp1.limbW_eq], by wram_simp [hp1.bitLen_eq], by wram_simp [hp1.one_eq]⟩,
    by wram_simp, by wram_simp, by wram_simp, ?_, ?_⟩
  · rw [Block.holdsList_cons_iff, Block.holdsList_cons_iff, Block.holdsList_cons_iff]
    refine ⟨by wram_simp, by wram_simp, by wram_simp, Block.holdsList_nil _ _⟩
  · wram_simp; rw [hp1.mem]
    exact (((MemUnchangedOutside.refl x.mem (x.regs fr) (x.regs fr + 1 + 3)).update
      (by omega) (by omega)).update (by omega) (by omega)).update (by omega) (by omega)

/-- Execution of `pass2Finish`: writes `I.encode.length` at `outAddr`. -/
private theorem exec_pass2Finish {w : ℕ} {I : MinCostFlow.Instance} {x t : Data 32}
    (hf_fr : Fits w (x.regs fr + 1 + I.encode.length))
    (htf : P2Fixed I.n I.m (x.regs edgeBase) (x.regs demBase) (x.regs ellIn) (x.regs fr)
      I.limbWidth I.bitLength t)
    (htfr : t.regs fr = x.regs fr + 1 + I.encode.length)
    (htwr : Block.HoldsList (x.regs fr + 1) I.encode t.mem)
    (htmfr : MemUnchangedOutside x.mem t.mem (x.regs fr) (x.regs fr + 1 + I.encode.length)) :
    ∃ y, ExecWithin w pass2Finish t y 3 ∧ Spec x y I := by
  have hf_f1 : Fits w (x.regs fr + 1) := hf_fr.of_le (by omega)
  have hf_len : Fits w I.encode.length := hf_fr.of_le (by omega)
  have hsub : x.regs fr + 1 + I.encode.length - (x.regs fr + 1) = I.encode.length := by omega
  refine WP.exists_execWithin ?_
  unfold pass2Finish
  wram_exec [htf.out_eq, htf.one_eq, htfr, hf_f1, hsub, hf_len]
  refine ⟨by wram_simp, ?_, by wram_simp [htf.out_eq], by wram_simp [htf.limbW_eq],
    by wram_simp [htf.bitLen_eq], by wram_simp [htf.n_eq], by wram_simp [htf.m_eq],
    by wram_simp [htf.e_eq], by wram_simp [htf.d_eq], by wram_simp [htf.ell_eq],
    by wram_simp [htfr], ?_⟩
  · wram_simp
    exact holdsList_of_memUnchangedOutside_right htwr
      ((MemUnchangedOutside.refl t.mem (x.regs fr) (x.regs fr + 1)).update (by omega) (by omega))
      le_rfl
  · wram_simp; exact htmfr.update (by omega) (by omega)

/-- Execution of `pass2` after `pass1` completes. -/
private theorem exec_pass2 {w : ℕ} {I : MinCostFlow.Instance} {x s : Data 32}
    (hℓ : 1 ≤ x.regs ellIn) (hf_pow : Fits w (2 ^ x.regs ellIn))
    (hf_pow' : Fits w (2 ^ I.limbWidth))
    (hf_fr : Fits w (x.regs fr + 1 + I.encode.length))
    (hinst : HoldsInstance x.mem (x.regs edgeBase) (x.regs demBase) (x.regs ellIn) I)
    (hbelow : InstanceBelow x.mem (x.regs edgeBase) (x.regs demBase) (x.regs ellIn) (x.regs fr) I)
    (hp1 : Pass1Spec x s I) :
    ∃ y, ExecWithin w pass2 s y
        (12 * I.encode.length + 17 * instanceInputDigits (x.regs ellIn) I + 19) ∧
      Spec x y I := by
  obtain ⟨u, hu_exec, huf, hui, hup, hufr, huwr, humfr⟩ := exec_pass2Init hf_fr hp1
  obtain ⟨v, hv_exec, hvf, hvfr, hvwr, hvmfr⟩ :=
    exec_pass2EdgeLoop hℓ hf_pow hf_pow' hf_fr hinst hbelow huf hui hup hufr huwr humfr
  let v1 := (v.set ptr (x.regs demBase)).set idx 0
  have hv1_exec : ExecWithin w (ram[ ptr ← demBase; idx ← #0 ] : Code .standard 32) v v1 2 := by
    have c1 : ExecWithin w (Code.op (.copy ptr demBase) : Code .standard 32) v
        (v.set ptr (x.regs demBase)) 1 := by rw [← hvf.d_eq]; exact ExecWithin.copy
    exact c1.seq (ExecWithin.const (fits_zero w))
  have hv1_f : P2Fixed I.n I.m (x.regs edgeBase) (x.regs demBase) (x.regs ellIn) (x.regs fr)
      I.limbWidth I.bitLength v1 :=
    hvf.of_regs_lt (fun r _ _ h2 h3 => by
      dsimp only [v1]; rw [set_regs_of_ne' _ h3, set_regs_of_ne' _ h2])
  obtain ⟨t, ht_exec, htf, htfr, htwr, htmfr⟩ :=
    exec_pass2DemLoop hℓ hf_pow hf_pow' hf_fr hinst hbelow hv1_f
      (by dsimp only [v1]; wram_simp) (by dsimp only [v1]; wram_simp)
      (by dsimp only [v1]; wram_simp [hvfr]) (by dsimp only [v1]; exact hvwr)
      (by dsimp only [v1]; exact hvmfr)
  obtain ⟨y, hy_exec, hy_spec⟩ := exec_pass2Finish hf_fr htf htfr htwr htmfr
  have hlen_split : (I.edges.flatMap (MinCostFlow.Edge.encode I.limbWidth)).length +
      (I.demand.flatMap (MinCostFlow.encodeInt I.limbWidth)).length + 3 = I.encode.length := by
    simp only [MinCostFlow.Instance.encode, List.length_cons, List.length_append]
  have hcomb : ExecWithin w pass2 s y
      (12 * I.encode.length + 17 * instanceInputDigits (x.regs ellIn) I + 19) := by
    obtain ⟨n1, hn1, he1⟩ := hu_exec; obtain ⟨n2, hn2, he2⟩ := hv_exec
    obtain ⟨n3, hn3, he3⟩ := hv1_exec; obtain ⟨n4, hn4, he4⟩ := ht_exec
    obtain ⟨n5, hn5, he5⟩ := hy_exec; unfold instanceInputDigits
    cases he3 with | seq h31 h32 =>
    exact ⟨_, by omega, he1.seq (he2.seq (h31.seq (h32.seq (he4.seq he5))))⟩
  exact ⟨y, hcomb, hy_spec⟩

/-- `EncodeInstance.program` writes `I.encode.length :: I.encode` at `x.regs fr` and advances `fr`
to `x.regs fr + 1 + I.encode.length`, in at most
`26 * I.encode.length + 17 * instanceInputDigits (x.regs ellIn) I + 8 * I.bitLength + 54`
instructions. -/
theorem exec {w : ℕ} {I : MinCostFlow.Instance} (x : Data 32)
    (hℓ : 1 ≤ x.regs ellIn) (hf_pow : Fits w (2 ^ x.regs ellIn))
    (hf_pow' : Fits w (2 ^ I.limbWidth))
    (hf_ends : ∀ e ∈ I.edges, Fits w e.tail ∧ Fits w e.head)
    (hf_fr : Fits w (x.regs fr + 1 + I.encode.length))
    (hn : x.regs nReg = I.n) (hm : x.regs mReg = I.m)
    (hinst : HoldsInstance x.mem (x.regs edgeBase) (x.regs demBase) (x.regs ellIn) I)
    (hbelow : InstanceBelow x.mem (x.regs edgeBase) (x.regs demBase) (x.regs ellIn) (x.regs fr) I) :
    ∃ y, ExecWithin w program x y
        (26 * I.encode.length + 17 * instanceInputDigits (x.regs ellIn) I + 8 * I.bitLength + 54) ∧
      Spec x y I := by
  obtain ⟨s, hs_exec, hs_spec⟩ :=
    exec_pass1 x hℓ hf_pow hf_pow' hf_ends hf_fr hn hm hinst hbelow
  obtain ⟨y, hy_exec, hy_spec⟩ :=
    exec_pass2 hℓ hf_pow hf_pow' hf_fr hinst hbelow hs_spec
  have hge := encode_length_ge I
  rw [hinst.demand_len] at hge
  exact ⟨y, (hs_exec.seq hy_exec).mono (by omega), hy_spec⟩

end EncodeInstance

end Papers.arxiv_2608_30945.RAM.Lib
