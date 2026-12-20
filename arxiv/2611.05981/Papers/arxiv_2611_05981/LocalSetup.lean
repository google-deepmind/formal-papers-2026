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

public import Papers.arxiv_2611_05981.LocalScan

/-!
# Explicit clock for the preprocessing pass and logarithmic parameters
-/

namespace Papers.arxiv_2611_05981.LocalTime

public section

noncomputable section

open Finset Time Looseness

variable {n m k : ℕ} {F : Formula n m}

/-- Compute an integer logarithm by division, paying for tests and updates. -/
@[expose] def divide (b a : ℕ) : ℕ × ℕ :=
  if h : 1 < b ∧ b ≤ a then
    let z := divide b (a / b)
    (z.1 + 1, z.2 + 6)
  else (0, 2)
termination_by a
decreasing_by exact Nat.div_lt_self (by omega) h.1

theorem divide_eq (b a : ℕ) : divide b a = (Nat.log b a, 2 + 6 * Nat.log b a) := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    rw [divide]
    split
    next h =>
      rw [ih (a / b) (Nat.div_lt_self (by omega) h.1), Nat.log_of_one_lt_of_le h.1 h.2]
      simp only [Prod.mk.injEq, true_and]
      omega
    next h =>
      rw [Nat.log_eq_zero_iff.mpr (by omega : a < b ∨ b ≤ 1)]

/-- Allocate row heads, traverse the clause indices, construct the table and
check it. In addition to the scan clocks, pay for initializing the array and
enumerating the two index ranges. -/
@[expose] def prepare (F : Formula n m) : Option (Index n m) × ℕ :=
  let r := divide 2 n
  let u := fill F (List.finRange m) (Vector.replicate n [])
  let z := checkRows u.1 (4 * (r.1 + 1)) (List.finRange n)
  (if z.1 then some u.1 else none, 6 * (n + m + 1) + r.2 + u.2 + z.2)

theorem prepare_eq (F : Formula n m) :
    (prepare F).1 = if degreeCheck (build F) (cap n) then some (build F) else none := by
  have hf : (fill F (List.finRange m) (Vector.replicate n [])).1 = build F := fill_eq ..
  simp only [prepare, divide_eq, hf, degree_eq, cap]
  rfl

/-- Cost budget per variable or occurrence at the given maximum width. -/
@[expose] def unitCost (k : ℕ) := 32 + 4 * (1 + k) ^ 2 + 6 * k

theorem prepare_le (hw : ∀ c, (F c).vars.card ≤ k) :
    (prepare F).2 ≤ unitCost k * (n + m + 1) := by
  have hf : (fill F (List.finRange m) (Vector.replicate n [])).1 = build F := fill_eq ..
  have hb := fill_le hw (List.finRange m) (Vector.replicate n [])
  rw [List.length_finRange] at hb
  have he : ∑ c, (F c).vars.card ≤ m * k := by
    simpa using (sum_le_sum (s := univ) fun c _ ↦ hw c)
  have hl : Nat.log 2 n ≤ n := Nat.log_le_self _ _
  simp only [prepare, divide_eq, hf, degree_eq]
  unfold unitCost
  nlinarith only [hb, he, hl, Nat.zero_le (n * k), Nat.zero_le (1 + k),
    Nat.zero_le (n * (1 + k) ^ 2), Nat.zero_le m, Nat.zero_le n, Nat.zero_le k,
    Nat.zero_le ((1 + k) ^ 2)]

end

end

end Papers.arxiv_2611_05981.LocalTime
