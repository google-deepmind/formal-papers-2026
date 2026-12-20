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

public import Papers.arxiv_2611_05981.RAMOrder

/-!
# Counting stable partition scans
-/

namespace Papers.arxiv_2611_05981.RepairRAM

public section

section

open Finset LocalRepair

variable {A B : Type} [LinearOrder B] {l : List A} {D : List B}

/-- Charge every element inspected for every digit, including one
extra unit per bucket for loop overhead and empty lists. -/
@[expose] def digitRun (D : List B) : ℕ → (A → List B) → List A → List A × ℕ
  | 0, _, l => (l, 0)
  | k + 1, f, l =>
    let p := digitRun D k (fun a ↦ (f a).tail) l
    let h := symbols D
    (pass h (fun a ↦ (f a).take 1) p.1, p.2 + h.length * (p.1.length + 1))

theorem digitRun_eq (hd : D.Pairwise (· < ·)) (hc : ∀ b, b ∈ D) (k : ℕ)
    (f : A → List B) (hl : l.Nodup) :
    digitRun D k f l = (radix D k f l, k * ((D.length + 1) * (l.length + 1))) := by
  induction k generalizing f with
  | zero => simp [digitRun, radix]
  | succ k ih =>
    rw [digitRun, radix, ih]
    simp only [symbols, List.length_cons, List.length_map,
      (radix_perm hd hc k (fun a ↦ (f a).tail) hl).length_eq, Nat.succ_mul]

variable {n m k b : ℕ} {F : Formula n m} {I : Finset (Fin m)} {x : Assignment n}

/-- Counted list ordering. Every digit access is charged enough to
recompute a key by sorting one clause, even without caching it. -/
@[expose] def sorted (F : Formula n m) (I : Finset (Fin m)) (x : Assignment n) (k : ℕ) :
    List (Fin m) × ℕ :=
  let l := pass [false, true] (fun j ↦ decide (j ∈ I)) (List.finRange m)
  let p := digitRun [false, true] k (truth F x) l
  let q := digitRun (List.finRange n) k (scope F) p.1
  (q.1, 32 * (k + 2) ^ 2 * (2 * (m + 1) + p.2 + q.2))

theorem sorted_eq (F : Formula n m) (I : Finset (Fin m)) (x : Assignment n) (k : ℕ) :
    sorted F I x k = (arrange F I x k, 32 * (k + 2) ^ 2 *
      (2 * (m + 1) + k * (3 * (m + 1)) + k * ((n + 1) * (m + 1)))) := by
  have h := pass_perm bits_sorted (fun j ↦ decide (j ∈ I)) (fun _ ↦ mem_bits _)
    (List.nodup_finRange m)
  have l := h.nodup_iff.mpr (List.nodup_finRange _)
  have g := radix_perm bits_sorted mem_bits k (truth F x) l
  unfold sorted arrange
  simp only [digitRun_eq bits_sorted mem_bits k (truth F x) l,
    digitRun_eq (List.pairwise_lt_finRange n) List.mem_finRange k (scope F)
      (g.nodup_iff.mpr l), g.length_eq, h.length_eq, List.length_finRange]
  rfl

/-- Multiplicative allowance for the initial ordering. -/
@[expose] def digitFactor (k : ℕ) := 32 * (k + 2) ^ 2 * (2 + k * 3 + k)

theorem sorted_le (F : Formula n m) (I : Finset (Fin m)) (x : Assignment n) (k : ℕ) :
    (sorted F I x k).2 ≤ digitFactor k * ((n + 1) * (n + m + 1)) := by
  have h : m + 1 ≤ (n + 1) * (n + m + 1) :=
    (show m + 1 ≤ n + m + 1 by omega).trans (Nat.le_mul_of_pos_left _ (by omega))
  rw [sorted_eq, digitFactor, mul_assoc (32 * _), add_mul _ k,
    add_mul 2 (k * 3), mul_assoc k 3]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 3 h)))
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))))

end

end

end Papers.arxiv_2611_05981.RepairRAM
