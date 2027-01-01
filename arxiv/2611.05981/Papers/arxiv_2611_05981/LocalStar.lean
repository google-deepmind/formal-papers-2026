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

public import Papers.arxiv_2611_05981.GraphTruncate

/-!
# Reinserting a star into a joint law on a tuple of sites
-/

namespace Papers.arxiv_2611_05981.LocalLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary GraphLaw

variable {l d N a : ℕ} {A : Type} [Fintype A]

/-- Law of the bits in an ordered tuple. -/
abbrev Law (l : ℕ) := CoreLaw.Dist (Assignment l)

/-- Test of the prior and posterior distributions of the tuple. -/
abbrev Test (l : ℕ) := Law l → Law l → ℝ

theorem dist_eq {p q : CoreLaw.Dist A} (h : ∀ x, p.wt x = q.wt x) : p = q := by
  cases p
  cases q
  congr
  exact funext h

theorem sum_cons (f : Assignment (l + 1) → ℝ) :
    ∑ x, f x = ∑ b, ∑ x : Assignment l, f (Fin.cons b x) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ ↦ Bool)), Fintype.sum_prod_type]
  rfl

/-- First l bits of the tuple. -/
@[expose] def left (l a : ℕ) (x : Assignment (l + a)) : Assignment l :=
  fun i ↦ x (Fin.castAdd a i)

/-- Remaining a bits of the tuple. -/
@[expose] def right (l a : ℕ) (x : Assignment (l + a)) : Assignment a :=
  fun i ↦ x (Fin.natAdd l i)

theorem left_append (x : Assignment l) (y : Assignment a) : left l a (Fin.append x y) = x := by
  funext i
  simp [left]

theorem right_append (x : Assignment l) (y : Assignment a) : right l a (Fin.append x y) = y := by
  funext i
  simp [right]

/-- Expected number of allowed root values. -/
@[expose] def total (l : ℕ) (s : Fin N → Signs d) (p : Law (l + N * d)) :=
  ∑ b : Bool, p.pr (fun x ↦ accepts s b (right l (N * d) x))

/-- Weight for the root and preserved tuple, summing over the child bits. -/
@[expose] def entry (l : ℕ) (s : Fin N → Signs d) (p : Law (l + N * d))
    (z : Assignment (l + 1)) :=
  p.pr fun x ↦ accepts s (z 0) (right l (N * d) x) ∧ left l (N * d) x = Fin.tail z

variable (l : ℕ) (s : Fin N → Signs d) (p q : Law (l + N * d))

theorem total_mem : total l s p ∈ Set.Icc (0 : ℝ) 2 :=
  ⟨sum_nonneg fun _ _ ↦ p.nonneg _,
    (sum_le_sum fun _ _ ↦ p.le_one _).trans (by norm_num)⟩

theorem total_diff : |total l s p - total l s q| ≤ 2 * tv p q := by
  rw [total, total, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun _ _ ↦ pr_sub p q _).trans (by simp))

theorem entry_pos (z) : 0 ≤ entry l s p z := p.nonneg _

theorem entry_sum : ∑ z, entry l s p z = total l s p := by
  rw [sum_cons, total]
  refine sum_congr rfl fun b _ ↦ ?_
  simp only [entry, Fin.cons_zero, Fin.tail_cons]
  exact (p.partition _ (left l (N * d))).symm

/-- Normalized update, with an arbitrary probability law on the zero-weight case. -/
@[expose] def push : Law (l + 1) :=
  if h : 0 < total l s p then
    { wt := fun z ↦ entry l s p z / total l s p
      pos := fun z ↦ div_nonneg (entry_pos _ _ _ z) h.le
      total := by rw [← sum_div, entry_sum, div_self h.ne'] }
  else Pinning.point default

theorem push_wt (z : Assignment (l + 1)) :
    total l s p * (push l s p).wt z = entry l s p z := by
  rcases (total_mem l s p).1.eq_or_lt with h|h
  · rw [← h, zero_mul]
    exact le_antisymm (entry_pos _ _ _ _) ((single_le_sum (fun x _ ↦ entry_pos l s p x)
      (mem_univ z)).trans_eq ((entry_sum _ _ _).trans h.symm))
  rw [push, dite_eq_left h]
  exact mul_div_cancel₀ _ h.ne'

end

end

end Papers.arxiv_2611_05981.LocalLaw
