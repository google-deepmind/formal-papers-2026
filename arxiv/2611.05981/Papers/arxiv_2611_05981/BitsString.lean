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

public import Papers.arxiv_2611_05981.BitsRun

/-!
# A single fixed-length binary input for the randomized algorithm
-/

namespace Papers.arxiv_2611_05981.FairBits

public section

section

open Finset

open Connectivity LocalRepair

variable {n k m t r : ℕ}

/-- A block of independent fair bits. -/
abbrev Block (a : ℕ) := Fin a → Bool

/-- Split at a prescribed offset, then decode the two pieces. -/
@[expose] def splitBits {a b : ℕ} {A B : Type} (e : Block a ≃ A) (f : Block b ≃ B) :
    Block (a + b) ≃ A × B :=
  ((Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow (Fin a) (Fin b) Bool)).trans (Equiv.prodCongr e f)

/-- Split into blocks of the same width. -/
@[expose] def rowsBits {a : ℕ} {A : Type} (e : Block a ≃ A) (d : ℕ) :
    Block (d * a) ≃ (Fin d → A) :=
  ((Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans
    (Equiv.curry (Fin d) (Fin a) Bool)).trans (Equiv.arrowCongr (Equiv.refl _) e)

/-- Exact number of bits consumed by a single attempt. -/
@[expose] def count (n k m t : ℕ) :=
  m * (n * width n k m t + k) + t * (n * width n k m t + 1)

/-- Group a single block of bits by clause and update and then by variable. -/
@[expose] def parse (n k m t : ℕ) :
    Block (count n k m t) ≃ Seed n k m t (width n k m t) :=
  let e := rowsBits (Equiv.refl (Block (width n k m t))) n
  splitBits (rowsBits (splitBits e (Equiv.refl (Block k))) m)
    (rowsBits (splitBits e (Equiv.funUnique (Fin 1) Bool)) t)

/-- Exact size of the random tape, including the second attempt. -/
@[expose] def bits (n k m t : ℕ) := count n k m t + count n k m t

/-- Every input of the two-attempt algorithm has one and only one encoding. -/
@[expose] def unpack (n k m t : ℕ) : Block (bits n k m t) ≃ Input n k m t :=
  splitBits (parse _ _ _ _) (parse _ _ _ _)

/-- Algorithm with fixed integer parameters and only fair input bits. -/
@[expose] def solve (hn : 0 < n) (hk : k ≤ n) (limit b T : ℕ) (d : FormulaDraw n k m)
    (σ τ : Assignment n) (x : Block (bits n k m (T * n))) : Option (List (Fin n)) :=
  run hn hk limit b d σ τ (unpack n k m (T * n) x)

theorem solve_correct {hn : 0 < n} {hk : k ≤ n} {limit b T : ℕ} {d : FormulaDraw n k m}
    {σ τ : Assignment n} {x : Block (bits n k m (T * n))} {w : List (Fin n)}
    (h : solve hn hk limit b T d σ τ x = some w) :
    SatisfyingPath (drawFormula d) univ σ τ w ∧ w.length ≤ budget n m T b :=
  run_sound h

/-- Fraction of successful bit strings out of all strings of the prescribed length. -/
@[expose] noncomputable def chance (hn : 0 < n) (hk : k ≤ n) (limit b T : ℕ)
    (d : FormulaDraw n k m) (σ τ : Assignment n) :=
  (#{x | (solve hn hk limit b T d σ τ x).isSome} : ℝ) / 2 ^ bits n k m (T * n)

theorem chance_eq (hn : 0 < n) (hk : k ≤ n) (limit b T : ℕ)
    (d : FormulaDraw n k m) (σ τ : Assignment n) :
    chance hn hk limit b T d σ τ = probability hn hk limit b (T * n) d σ τ := by
  let a := bits n k m (T * n)
  let e := unpack n k m (T * n)
  let s : Fintype (Seed n k m (T * n) (width n k m (T * n))) := inferInstance
  have hc : Fintype.card (Input n k m (T * n)) = 2 ^ a := by
    rw [← Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  unfold chance probability freq
  rw [hc, Nat.cast_pow, Nat.cast_ofNat]
  refine congrArg (fun y : ℕ ↦ (y : ℝ) / 2 ^ a) ?_
  refine card_bij (fun x _ ↦ e x) (fun x hx ↦ mem_filter.mpr
    ⟨mem_univ _, (mem_filter.mp hx).2⟩) (fun _ _ _ _ h ↦ e.injective h) ?_
  intro y hy
  obtain ⟨x, rfl⟩ := e.surjective y
  exact ⟨x, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩, rfl⟩

end

end

end Papers.arxiv_2611_05981.FairBits
