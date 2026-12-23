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

public import Papers.arxiv_2611_05981.RAMLoop

/-!
# Target construction and the full repair loop
-/

namespace Papers.arxiv_2611_05981.RepairRAM

public section

section

open Finset LocalRepair

variable {n m k b : ℕ} {F : Formula n m} {I : Finset (Fin m)} {x : Assignment n}
  {W : Finset (Fin n)} {s t : State F I x}

/-- Write the three bitmaps for matched, positively matched, and tree
variables. Each matched pair looks up two signs in the corresponding row. -/
@[expose] def outputCost (s : State F I x) :=
  32 * (n + m + 1 + visits s + ∑ j ∈ s.J, (F j).vars.card)

theorem outputCost_le (hw : ∀ j, (F j).vars.card ≤ k) (hv : Valid s W k) :
    outputCost s ≤ 32 * (4 + k) * (n + m + 1) := by
  have hh := sum_le_sum (s := s.J) (fun j _ ↦ hw j)
  rw [sum_const, smul_eq_mul, mul_comm] at hh
  have hj : s.J.card ≤ m := (card_le_univ s.J).trans_eq (Fintype.card_fin _)
  have hr := visits_le hv
  rw [outputCost, mul_assoc, add_mul]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add (by omega)
    (hh.trans (Nat.mul_le_mul_left _ (by omega))))

/-- The initialization and all actual transitions in the prescribed order.
On success, also build the target assignment. -/
@[expose] def process (k b : ℕ) (F : Formula n m) (I : Finset (Fin m)) (x : Assignment n)
    (W : Finset (Fin n)) : Option (Finset (Fin n) × Assignment n) × ℕ :=
  let p := repeatStep k b (n + n / 2 + 1) (initial F I x W)
  let c := 16 * (n + m + 1) + p.2
  match p.1 with
  | none => (none, c)
  | some s => (some (s.U, target s), c + outputCost s)

theorem process_eq (k b : ℕ) :
    (process k b F I x W).1 = run (F := F) (I := I) (x := x) (search b) W := by
  simp only [process, repeatStep_eq, run]
  cases loop (search b) (n + n / 2 + 1) (initial F I x W) <;> rfl

theorem output_valid (hb : ∀ a : ℕ, a ≤ b ↔ (a : ℝ) ≤ Real.log k ^ 6)
    (he : (repeatStep k b (n + n / 2 + 1) (initial F I x W)).1 = some s) : Valid s W k := by
  rw [repeatStep_eq] at he
  obtain ⟨u, _, hu, h⟩ := loop_spec (searches hb)
    (valid_initial (F := F) (I := I) (x := x) (W := W)) (a := n + n / 2 + 1) (by omega)
  rw [he] at h
  rcases h with ⟨h, _⟩ | ⟨h, _⟩
  · exact Option.some.inj h ▸ hu
  · contradiction

/-- Total coefficient for the ordered loop, initialization and output. -/
@[expose] def loopFactor (k b : ℕ) := 17 + 2 * stepFactor k b + 32 * (4 + k)

theorem process_le (hw : ∀ j, (F j).vars.card ≤ k)
    (hb : ∀ a : ℕ, a ≤ b ↔ (a : ℝ) ≤ Real.log k ^ 6) :
    (process k b F I x W).2 ≤ loopFactor k b * ((n + 1) * (n + m + 1)) := by
  have ha := repeatStep_le hw valid_initial (compact_initial F I x W) hb (n + n / 2 + 1)
  have ht : n + n / 2 + 1 ≤ 2 * (n + 1) := by omega
  have hu := ha.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ ht) 1)
  rw [mul_assoc, mul_left_comm (n + 1), ← mul_assoc 2 (stepFactor k b)] at hu
  have hi : n + m + 1 ≤ (n + 1) * (n + m + 1) := Nat.le_mul_of_pos_left _ (by omega)
  rw [loopFactor, add_mul, add_mul]
  unfold process
  dsimp only
  split
  · omega
  next s he =>
    have hg := (outputCost_le hw (output_valid hb he)).trans (Nat.mul_le_mul_left _ hi)
    omega

end

end

end Papers.arxiv_2611_05981.RepairRAM
