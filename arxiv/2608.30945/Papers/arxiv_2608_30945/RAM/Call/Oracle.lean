/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import CslibFrontier.Computability.WordRAM.Structured
public import Papers.arxiv_2608_30945.Statement.AlmostLinearFlow

/-!
# Unpacked minimum-cost flow oracle

This file unpacks `MinCostFlow.MinCostFlowStatement` (Theorem 1.1 of [BCKLPPSS23]) into a
structure `FlowOracle` so that word-RAM routines and proofs can refer to the fixed program `P`,
its register count `r`, word-size multiplier `c`, and time parameters `K` and `ε` directly.

It also defines `F.answer I`, the unique list returned by `F.P` on a valid instance `I`, proves
its specification and uniqueness from determinism of `Cslib.WordRAM.step`, and derives `0 < F.c`
together with `InputFits` for `MinCostFlow.wordSize`.

## References

* [BCKLPPSS23] J. van den Brand, L. Chen, R. Kyng, Y. P. Liu, R. Peng, M. Probst Gutenberg,
  S. Sachdeva, A. Sidford, *A Deterministic Almost-Linear Time Algorithm for Minimum-Cost Flow*,
  FOCS 2023; arXiv:2309.16629v1.
-/

public section

namespace Papers.arxiv_2608_30945.RAM

open Filter Topology Cslib.WordRAM MinCostFlow

/-- Unpacked data of `MinCostFlow.MinCostFlowStatement`: a single deterministic word-RAM program
solving exact minimum-cost flow in almost-linear time. -/
structure FlowOracle where
  /-- Number of registers of the minimum-cost flow program. -/
  r : ℕ
  /-- The deterministic minimum-cost flow program over the standard basis. -/
  P : Program Basis.standard r
  /-- Word-size multiplier `c` in `MinCostFlow.wordSize c I.encode`. -/
  c : ℕ
  /-- Constant factor for the linear vertex-reading term in `MinCostFlow.timeBound`. -/
  K : ℝ
  /-- Sub-polynomial exponent `ε(m) → 0` in `MinCostFlow.timeBound`. -/
  ε : ℕ → ℝ
  /-- The program uses no `rand` instruction. -/
  isRandFree : P.IsRandFree
  /-- The exponent `ε(m)` tends to `0` as `m → ∞`. -/
  tendsto_ε : Tendsto ε atTop (𝓝 0)
  /-- On every valid instance `I`, `P` halts with a correct answer within `timeBound K ε I`
  instructions at word size `wordSize c I.encode`. -/
  run_spec : ∀ I : Instance, I.IsValid → ∃ out time,
    ExecutesList (wordSize c I.encode) P (.init I.encode) out time ∧
      I.IsCorrectAnswer out ∧ (time : ℝ) ≤ timeBound K ε I

/-- Unpack `MinCostFlowStatement` into a `Nonempty FlowOracle`. -/
theorem FlowOracle.ofStatement (h : MinCostFlowStatement) : Nonempty FlowOracle := by
  rcases h with ⟨r, P, c, K, ε, hrf, hε, hrun⟩
  exact ⟨⟨r, P, c, K, ε, hrf, hε, hrun⟩⟩

/-! ## Determinism of list-valued word-RAM executions -/

/-- Determinism of multi-step runs: two `m`-step runs from the same state reach the same state. -/
private theorem runs_unique {B : Basis} {r w m : ℕ} {p : Program B r} {s t₁ t₂ : State r}
    (h₁ : Runs w p s t₁ m) (h₂ : Runs w p s t₂ m) : t₁ = t₂ := by
  induction h₁ generalizing t₂ with
  | refl =>
    cases h₂
    rfl
  | @tail u v k _ huv ih =>
    cases h₂ with
    | tail _ _ _ h₂pre h₂step =>
      have hu : u = _ := ih h₂pre
      subst hu
      exact Outcome.next.inj (huv.symm.trans h₂step)

/-- A deterministic list-valued execution uniquely determines both the output list and the
instruction count. -/
theorem executesList_unique {B : Basis} {r w n₁ n₂ : ℕ} {p : Program B r} {s : State r}
    {l₁ l₂ : List ℕ} (h₁ : ExecutesList w p s l₁ n₁) (h₂ : ExecutesList w p s l₂ n₂) :
    l₁ = l₂ ∧ n₁ = n₂ := by
  obtain ⟨t₁, m₁, v₁, hr₁, hh₁, hl₁, -, rfl⟩ := h₁
  obtain ⟨t₂, m₂, v₂, hr₂, hh₂, hl₂, -, rfl⟩ := h₂
  have hex₁ : Executes w p s v₁ (m₁ + 1) := ⟨t₁, m₁, hr₁, hh₁, rfl⟩
  have hex₂ : Executes w p s v₂ (m₂ + 1) := ⟨t₂, m₂, hr₂, hh₂, rfl⟩
  obtain ⟨rfl, hn⟩ := hex₁.unique hex₂
  have hm : m₁ = m₂ := Nat.succ.inj hn
  subst hm
  have ht : t₁ = t₂ := runs_unique hr₁ hr₂
  subst ht
  exact ⟨hl₁.symm.trans hl₂, rfl⟩

namespace FlowOracle

/-- The specification of a run of `F.P` on instance `I` returning `out` in `time` instructions. -/
structure AnswerSpec (F : FlowOracle) (I : Instance) (out : List ℕ) (time : ℕ) : Prop where
  /-- `F.P` halts from `.init I.encode` at `wordSize F.c I.encode` with list output `out`. -/
  executesList : ExecutesList (wordSize F.c I.encode) F.P (.init I.encode) out time
  /-- `out` is a correct answer for `I`. -/
  isCorrect : I.IsCorrectAnswer out
  /-- The instruction count obeys `timeBound F.K F.ε I`. -/
  time_le : (time : ℝ) ≤ timeBound F.K F.ε I

/-- The unique list returned by `F.P` on a valid instance `I` (and `[]` on invalid instances). -/
noncomputable def answer (F : FlowOracle) (I : Instance) : List ℕ :=
  open Classical in
  if h : I.IsValid then (F.run_spec I h).choose else []

/-- On any valid instance `I`, `F.P` returns `F.answer I`, which is correct and computed within
`timeBound F.K F.ε I` instructions. -/
theorem answer_spec (F : FlowOracle) {I : Instance} (hI : I.IsValid) :
    ∃ time, F.AnswerSpec I (F.answer I) time := by
  have h := (F.run_spec I hI).choose_spec
  rcases h with ⟨time, hex, hcorr, htime⟩
  refine ⟨time, ?_, ?_, htime⟩
  · simpa only [answer, hI, ↓reduceDIte] using hex
  · simpa only [answer, hI, ↓reduceDIte] using hcorr

/-- On any valid instance `I`, `F.answer I` is a correct answer. -/
theorem answer_isCorrect (F : FlowOracle) {I : Instance} (hI : I.IsValid) :
    I.IsCorrectAnswer (F.answer I) := by
  obtain ⟨_, hspec⟩ := F.answer_spec hI
  exact hspec.isCorrect

/-- Uniqueness of `F.answer I`: any halting list-valued execution of `F.P` from `.init I.encode`
at word size `wordSize F.c I.encode` returns `F.answer I`. -/
theorem answer_eq_of_executesList (F : FlowOracle) {I : Instance} (hI : I.IsValid)
    {out : List ℕ} {time : ℕ}
    (h : ExecutesList (wordSize F.c I.encode) F.P (.init I.encode) out time) :
    out = F.answer I := by
  obtain ⟨_, hspec⟩ := F.answer_spec hI
  exact (executesList_unique h hspec.executesList).left

/-- Every correct answer for any instance is nonempty (`[0]` or `1 :: …`). -/
private theorem length_pos_of_isCorrectAnswer {I : Instance} {out : List ℕ}
    (h : I.IsCorrectAnswer out) : 0 < out.length := by
  rcases h with ⟨rfl, _⟩ | ⟨_, _, rfl⟩
  · decide
  · simp only [List.length_cons]
    omega

/-- The word-size multiplier `F.c` is strictly positive: at word size `0` no valid instance can
return a nonempty output list because `Fits 0 (v + out.length)` requires `v + out.length < 1`. -/
theorem c_pos (F : FlowOracle) : 0 < F.c := by
  by_contra hc
  have hc0 : F.c = 0 := by omega
  let emptyInst : Instance := ⟨0, [], []⟩
  have hvalid : emptyInst.IsValid := ⟨fun _ he => (by cases he), rfl⟩
  obtain ⟨time, hspec⟩ := F.answer_spec hvalid
  have hw0 : wordSize F.c emptyInst.encode = 0 := by
    simp only [wordSize, hc0, zero_mul]
  obtain ⟨_, _, v, _, _, _, hfit, _⟩ := hspec.executesList
  rw [hw0, fits_iff] at hfit
  have hpos : 0 < (F.answer emptyInst).length := length_pos_of_isCorrectAnswer hspec.isCorrect
  omega

/-- Every element of a list is bounded by `foldr max 0`. -/
private theorem le_foldr_max {l : List ℕ} {v : ℕ} (hv : v ∈ l) : v ≤ l.foldr max 0 := by
  induction l with
  | nil => cases hv
  | cons a t ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hv with rfl | ht
    · exact le_max_left v (t.foldr max 0)
    · exact (ih ht).trans (le_max_right a (t.foldr max 0))

/-- For any positive `c` and list `input`, `wordSize c input` is at least `2`. -/
theorem two_le_wordSize {c : ℕ} (hc : 0 < c) (input : List ℕ) :
    2 ≤ wordSize c input := by
  have hlog : 1 ≤ Nat.log 2 (input.length + input.foldr max 0 + 2) :=
    Nat.le_log_of_pow_le (by decide) (by omega)
  have h1 : 2 ≤ Nat.log 2 (input.length + input.foldr max 0 + 2) + 1 := by omega
  have hmul : 1 * 2 ≤ c * (Nat.log 2 (input.length + input.foldr max 0 + 2) + 1) :=
    Nat.mul_le_mul hc h1
  simpa only [wordSize, one_mul] using hmul

/-- For any positive `c`, `input.length + input.foldr max 0 + 2 < 2 ^ wordSize c input`. -/
theorem lt_two_pow_wordSize {c : ℕ} (hc : 0 < c) (input : List ℕ) :
    input.length + input.foldr max 0 + 2 < 2 ^ wordSize c input := by
  have h1 : input.length + input.foldr max 0 + 2 <
      2 ^ (Nat.log 2 (input.length + input.foldr max 0 + 2) + 1) :=
    Nat.lt_pow_succ_log_self (by decide) _
  have hle : Nat.log 2 (input.length + input.foldr max 0 + 2) + 1 ≤ wordSize c input := by
    have hmul : 1 * (Nat.log 2 (input.length + input.foldr max 0 + 2) + 1) ≤
        c * (Nat.log 2 (input.length + input.foldr max 0 + 2) + 1) :=
      Nat.mul_le_mul_right _ hc
    simpa only [wordSize, one_mul] using hmul
  exact h1.trans_le (Nat.pow_le_pow_right (by decide) hle)

/-- For any positive `c`, every input list fits in `wordSize c input` bits. -/
theorem inputFits_wordSize {c : ℕ} (hc : 0 < c) (input : List ℕ) :
    InputFits (wordSize c input) input := by
  have hlt := lt_two_pow_wordSize hc input
  refine ⟨?_, fun v hv => ?_⟩
  · rw [fits_iff]
    omega
  · have hle : v ≤ input.foldr max 0 := le_foldr_max hv
    rw [fits_iff]
    omega

end FlowOracle

/-- Renaming registers preserves `Code.IsRandFree`. -/
theorem isRandFree_rename {B : Basis} {r s : ℕ} (f : Fin r → Fin s) {c : Code B r}
    (h : c.IsRandFree) : (c.rename f).IsRandFree := by
  induction c with
  | op _ => trivial
  | rand _ _ => exact h
  | seq _ _ ih1 ih2 => exact ⟨ih1 h.left, ih2 h.right⟩
  | branch _ _ _ ih1 ih2 => exact ⟨ih1 h.left, ih2 h.right⟩
  | loop _ _ ih => exact ih h

/-- Upper bound on `List.foldr max 0` from a pointwise upper bound. -/
theorem foldr_max_le_of_forall {l : List ℕ} {B : ℕ} (h : ∀ x ∈ l, x ≤ B) :
    l.foldr max 0 ≤ B := by
  induction l with
  | nil => exact Nat.zero_le B
  | cons a rest ih =>
    simp only [List.foldr_cons]
    exact max_le (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem a hx))

/-- Every minimum-cost flow instance has `4 ≤ I.bitLength`. -/
theorem four_le_bitLength (I : MinCostFlow.Instance) : 4 ≤ I.bitLength := by
  unfold MinCostFlow.Instance.bitLength MinCostFlow.intBits
  omega

/-- Every minimum-cost flow instance has `2 ≤ I.limbWidth`. -/
theorem two_le_limbWidth (I : MinCostFlow.Instance) : 2 ≤ I.limbWidth := by
  have h4 := four_le_bitLength I
  have hlog : 1 ≤ Nat.log 2 I.bitLength := Nat.le_log_of_pow_le (by decide) (by omega)
  unfold MinCostFlow.Instance.limbWidth
  omega

/-- Every minimum-cost flow instance satisfies `I.limbWidth ≤ I.bitLength`. -/
theorem limbWidth_le_bitLength (I : MinCostFlow.Instance) : I.limbWidth ≤ I.bitLength := by
  have h4 := four_le_bitLength I
  have hlt : Nat.log 2 I.bitLength < I.bitLength := Nat.log_lt_self 2 (by omega)
  unfold MinCostFlow.Instance.limbWidth
  omega

end Papers.arxiv_2608_30945.RAM
