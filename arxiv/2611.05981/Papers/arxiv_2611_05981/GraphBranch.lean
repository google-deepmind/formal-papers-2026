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

public import Papers.arxiv_2611_05981.GraphSeparated

/-!
# Disjoint branch decomposition of a tree neighborhood
-/

namespace Papers.arxiv_2611_05981.GraphLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary

open Augmentation

variable {n d m K K' r l N : ℕ}

/-- The variable sets of the branches are pairwise disjoint, including their leaves. -/
@[expose] def Separate (F : Instance n (d + 1)) (r : ℕ) (I : Fin l → Fin n) : Prop :=
  ∀ i j, i ≠ j → Disjoint (variableBall (neighbors F) r (I i))
    (variableBall (neighbors F) r (I j))

/-- Recursive definition of a rooted tree ball with each branching degree below K.
The root is deleted along with all its incident clauses before recursing, and the
remaining child balls share no variables. Each incident occurrence has a separate row. -/
@[expose] def Branch (K : ℕ) : ∀ {n : ℕ}, ℕ → Instance n (d + 1) → Fin n → Prop
  | _, 0, _, _ => True
  | 0, _ + 1, _, _ => True
  | n + 1, r + 1, F, v =>
    ∃ (m N : ℕ) (y : FormulaDraw n (d + 1) m) (x : Fin N → Ordered n d),
      F = rebuild v y x ∧ N < K ∧ Separate (bag y) r (partners x) ∧
        ∀ i, Branch K r (bag y) (partners x i)

theorem branch_rebuild (v : Fin (n + 1)) (y : FormulaDraw n (d + 1) m)
    (x : Fin N → Ordered n d) (h : N < K) (hs : Separate (bag y) r (partners x))
    (hb : ∀ i, Branch K r (bag y) (partners x i)) :
    Branch K (r + 1) (rebuild v y x) v := by
  rw [Branch]
  exact ⟨m, N, y, x, rfl, h, hs, hb⟩

theorem Branch.mono {F : Instance n (d + 1)} {v : Fin n}
    (h : Branch K r F v) (hle : K ≤ K') : Branch K' r F v := by
  induction r generalizing n with
  | zero => rw [Branch]; trivial
  | succ r ih =>
    cases n with
    | zero => exact Fin.elim0 v
    | succ n =>
      rw [Branch] at h
      obtain ⟨m, N, y, x, rfl, hN, hs, hb⟩ := h
      exact branch_rebuild v y x (hN.trans_le hle) hs (fun i ↦ ih (hb i))

theorem Branch.stable {F : Instance n (d + 1)} {v : Fin n}
    (h : Branch K r F v) (hle : K ≤ K') : prior K' r F v = prior K r F v := by
  induction r generalizing n with
  | zero => rfl
  | succ r ih =>
    cases n with
    | zero => exact Fin.elim0 v
    | succ n =>
      rw [Branch] at h
      obtain ⟨m, N, y, x, rfl, hN, _, hb⟩ := h
      rw [rebuild, prior_restore, prior_restore, ite_eq_left hN, ite_eq_left (hN.trans_le hle)]
      have he : prior K' r (bag y) ∘ partners x = prior K r (bag y) ∘ partners x :=
        funext fun i ↦ ih (hb i)
      rw [matrix, matrix, he]

theorem prior_large {F : Instance n (d + 1)} (v : Fin n) (r : ℕ)
    (h : F.card < K) (h' : F.card < K') : prior K r F v = prior K' r F v := by
  induction r generalizing v F with
  | zero => rfl
  | succ r ih =>
    have hi : (incident F v).card ≤ F.card := Multiset.card_le_card (Multiset.filter_le _ _)
    have hr : (rest F v).card ≤ F.card := Multiset.card_le_card (Multiset.filter_le _ _)
    rw [prior, prior, ite_eq_left (hi.trans_lt h), ite_eq_left (hi.trans_lt h')]
    exact congrArg (fun q ↦ normalize (likelihood F q v))
      (funext fun j ↦ ih j (hr.trans_lt h) (hr.trans_lt h'))

open scoped Classical in
/-- Free-boundary tree marginal, taking value one half on non-tree neighborhoods. -/
@[expose] def treePrior (r : ℕ) (F : Instance n (d + 1)) (v : Fin n) :=
  if ∃ K, Branch K r F v then prior (F.card + 1) r F v else 1 / 2

theorem Branch.prior_eq {F : Instance n (d + 1)} {v : Fin n} (h : Branch K r F v) :
    treePrior r F v = prior K r F v := by
  rw [treePrior, ite_eq_left (show ∃ K, Branch K r F v from ⟨K, h⟩)]
  exact (prior_large v r (Nat.lt_succ_self _) (show F.card < F.card + 1 + K by omega)).trans
    (h.stable (by omega))

end

end

end Papers.arxiv_2611_05981.GraphLaw
