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

public import Papers.arxiv_2611_05981.LocalSetup

/-!
# The complete clocked algorithm, including failure
-/

namespace Papers.arxiv_2611_05981.LocalTime

public section

noncomputable section

open Finset Time Looseness

variable {n m k b D : ℕ} {F : Formula n m} {p : Program}

/-- Compute the number of attachments by division and encode the initial
registers. The constant covers the sixteenth power and the call overhead. -/
@[expose] def invoke (p : Program) (k : ℕ) (F : Formula n m) (x : Assignment n) (v : Fin n) :
    Option (Index n m) → Output
  | none => ⟨.nil, 2⟩
  | some R =>
    let a := divide k (n ^ 16)
    let e := code (v, a.1)
    let z := p.runWith (records F x R) e
    ⟨z.value, 24 + a.2 + e.size + z.ticks⟩

/-- The word RAM preprocessing pass followed by the binary-tree machine
with read access to incidence lists and signed clauses. -/
@[expose] def machine (p : Program) (k : ℕ) (F : Formula n m) (x : Assignment n) (v : Fin n) :=
  let z := prepare F
  let y := invoke p k F x v z.1
  Output.mk y.value (z.2 + y.ticks)

theorem invoke_bound (n m k D : ℕ) (v : Fin n) (q : ℕ) :
    24 + (2 + 6 * q) + (code (v, q)).size + span n m k q ^ D ≤
      64 * span n m k q ^ (D + 1) := by
  have hs : 1 ≤ span n m k q := by unfold span; omega
  have hh := le_self_pow₀ hs (Nat.succ_ne_zero D)
  have ht := Nat.pow_le_pow_right hs (Nat.le_succ D)
  rw [code_pair, Word.size, size_nat]
  rw [Nat.succ_eq_add_one] at ht hh
  have hu := size_code v
  unfold span at *
  omega

theorem Works.clock (h : Works p b D) (hw : ∀ c, (F c).vars.card ≤ k)
    (x : Assignment n) (v : Fin n) :
    (machine p k F x v).value = code (run k b F x v) ∧
      (machine p k F x v).ticks ≤ unitCost k * (n + m + 1) +
        64 * span n m k (rounds n k) ^ (D + 1) := by
  rw [machine]
  simp only [prepare_eq, run, runAt]
  split
  next he =>
    obtain ⟨hv, ht⟩ := h k (rounds n k) F x v hw (degreeCheck_iff.mp he)
    simp only [invoke, divide_eq, ← show rounds n k = Nat.log k (n ^ 16) from rfl]
    exact ⟨hv, Nat.add_le_add (prepare_le hw)
      ((Nat.add_le_add_left ht _).trans (invoke_bound n m k D v _))⟩
  next =>
    have hs : 1 ≤ span n m k (rounds n k) := by unfold span; omega
    exact ⟨rfl, Nat.add_le_add (prepare_le hw)
      (le_trans (by decide : 2 ≤ 64 * 1) (Nat.mul_le_mul_left _ (one_le_pow₀ hs)))⟩

theorem output_injective (n : ℕ) :
    Function.Injective (code : Option (List (Fin n)) → Word) := Separates.inj

end

end

end Papers.arxiv_2611_05981.LocalTime
