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

public import Papers.arxiv_2611_05981.LocalBinary
public import Papers.arxiv_2611_05981.PolyAggregate
public import Papers.arxiv_2611_05981.LooseRun

/-!
# A read-only store of signed clauses and incidence lists
-/

namespace Papers.arxiv_2611_05981.LocalTime

public section

noncomputable section

open Finset Time Looseness

section

variable {n m : ℕ}

/-- A variable address reads its incidence list. A clause address reads its
scope together with the variables where its literal is true in the input. -/
@[expose] def readRow (F : Formula n m) (x : Assignment n) (R : Index n m) (key : Word) :
    Word :=
  let i := number key.tail
  if key.head.test then
    if h : i < m then
      let C := F ⟨i, h⟩
      code (C.vars, sat C x)
    else .nil
  else
    if h : i < n then code R[i] else .nil

/-- Pay for decoding, scanning and binary serialization. The fourth power
allows insertion sorting with quadratic comparisons, including addresses.
All rows take their values directly from the input and the index. -/
@[expose] def records (F : Formula n m) (x : Assignment n) (R : Index n m) : Port :=
  fun key ↦
    let a := readRow F x R key
    ⟨a, (1 + width n + width m + key.size + a.size) ^ 4⟩

theorem read_clause (F : Formula n m) (x : Assignment n) (R : Index n m) (c : Fin m) :
    readRow F x R (code (true, c)) = code ((F c).vars, sat (F c) x) := by
  simp only [readRow, code_pair, Word.tail, Word.head, read_code]
  simp [c.isLt, show (code true).test = true from rfl]

theorem read_var (F : Formula n m) (x : Assignment n) (R : Index n m) (v : Fin n) :
    readRow F x R (code (false, v)) = code R[v.val] := by
  simp only [readRow, code_pair, Word.tail, Word.head, read_code]
  simp [v.isLt, show (code false).test = false from rfl]

end

variable {Γ Δ : World} {n m q : Γ → ℕ} {F : ∀ i, Formula (n i) (m i)}
  {x : ∀ i, Assignment (n i)} {v u : ∀ i, Fin (n i)} {c : ∀ i, Fin (m i)}
  {d e : ∀ i, Plan (n i) (m i)} {U W : ∀ i, Finset (Fin (n i))}

/-- The store and the uniform size bounds visible to the proof of the local program. -/
structure Indexed (Γ : World) {n m : Γ → ℕ} (F : ∀ i, Formula (n i) (m i))
    (x : ∀ i, Assignment (n i)) : Prop where
  store : ∀ i, Γ.port i = records (F i) (x i) (build (F i))
  vars : Time.Small Γ (fun i ↦ width (n i))
  clauses : Time.Small Γ (fun i ↦ width (m i))
  arity : ∃ k : Γ → ℕ, Time.Small Γ k ∧ ∀ i c, ((F i) c).vars.card ≤ k i
  degree : ∀ i, Low (F i) (cap (n i))

theorem Indexed.along (h : Indexed Γ F x) (ρ : Access Δ Γ) :
    Indexed Δ (fun i ↦ F (ρ i)) (fun i ↦ x (ρ i)) := by
  obtain ⟨k, hk, hw⟩ := h.arity
  exact ⟨fun i ↦ (ρ.records i).symm.trans (h.store _), h.vars.along ρ, h.clauses.along ρ,
    ⟨_, hk.along ρ, fun i ↦ hw (ρ i)⟩, fun i ↦ h.degree (ρ i)⟩

theorem Indexed.get {A B : Γ → Type} [∀ i, Store (A i)] [∀ i, Store (B i)]
    {key : ∀ i, A i} {y : ∀ i, B i} (h : Indexed Γ F x) (hk : Fast Γ key) (hy : Fits Γ y)
    (hr : ∀ i, readRow (F i) (x i) (build (F i)) (code (key i)) = code (y i)) :
    Fast Γ y := by
  have he (i : Γ) : (Γ.port i (code (key i))).value = code (y i) := by
    rw [h.store]
    exact hr i
  refine (hk.raw.fetch (hy.size.mono fun i ↦ (congrArg Word.size (he i)).le) ?_).congr he
  have ht := ((((Time.Small.const Γ 1).add h.vars).add h.clauses).add hk.fits.size).add hy.size
  refine (ht.pow 4).mono fun i ↦ ?_
  simp only [h.store, records, hr, le_refl]

end

end

end Papers.arxiv_2611_05981.LocalTime
