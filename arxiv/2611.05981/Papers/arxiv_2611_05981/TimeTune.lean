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

public import Papers.arxiv_2611_05981.TimeBest
public import Papers.arxiv_2611_05981.TimeGuard

/-!
# An executable version with no supplied parameter bounds
-/

namespace Papers.arxiv_2611_05981.Time

public section

section

open Finset

open FairBits

variable {n k m : ℕ} {hn : 0 < n} {hk : k ≤ n} {d : FormulaDraw n k m}
  {σ τ : Assignment n} {u : Block (bits n k m (n * n))}

/-- Try one set of integer parameters if the complete tree search fits the cutoff.
All runs use prefixes of the same bit string. -/
@[expose] def attempt (hn : 0 < n) (hk : k ≤ n) (d : FormulaDraw n k m)
    (σ τ : Assignment n) (u : Block (bits n k m (n * n))) (r b T : Fin (n + 1)) :=
  if capped n k r ≤ n then
    solve hn hk r b T d σ τ (prefixBits (bits_mono (Nat.le_of_lt_succ T.isLt)) u)
  else none

/-- The three loops implement a single algorithm for every width. -/
@[expose] def tune (hn : 0 < n) (hk : k ≤ n) (d : FormulaDraw n k m)
    (σ τ : Assignment n) (u : Block (bits n k m (n * n))) :=
  best fun r ↦ best fun b ↦ best fun T ↦ attempt hn hk d σ τ u r b T

theorem tune_correct {w : List (Fin n)} (h : tune hn hk d σ τ u = some w) :
    SatisfyingPath (drawFormula d) univ σ τ w := by
  obtain ⟨r, hr⟩ := best_mem h
  obtain ⟨b, hb⟩ := best_mem hr
  obtain ⟨T, ht⟩ := best_mem hb
  unfold attempt at ht
  split at ht
  · exact (solve_correct ht).1
  · contradiction

theorem tune_short {r b T : ℕ} {w : List (Fin n)} (hr : r ≤ n) (hb : b ≤ n)
    (ht : T ≤ n) (hc : (k + 1) ^ r ≤ n)
    (hw : solve hn hk r b T d σ τ (prefixBits (bits_mono ht) u) = some w) :
    ∃ v, tune hn hk d σ τ u = some v ∧ v.length ≤ w.length := by
  let i := (⟨r, Nat.lt_succ_of_le hr⟩ : Fin (n + 1))
  let j := (⟨b, Nat.lt_succ_of_le hb⟩ : Fin (n + 1))
  let t := (⟨T, Nat.lt_succ_of_le ht⟩ : Fin (n + 1))
  let f := attempt hn hk d σ τ u
  have he : f i j t = some w := by
    unfold f attempt
    rw [ite_eq_left ((capped_le n k r).mpr hc)]
    exact hw
  obtain ⟨x, hx, hxl⟩ := best_short (f := f i j) he
  obtain ⟨y, hy, hyl⟩ := best_short (f := fun b ↦ best (f i b)) (j := j) hx
  obtain ⟨z, hz, hzl⟩ := best_short (f := fun r ↦ best fun b ↦ best (f r b)) (j := i) hy
  exact ⟨z, hz, hzl.trans (hyl.trans hxl)⟩

end

end

end Papers.arxiv_2611_05981.Time
