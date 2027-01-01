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

public import Papers.arxiv_2611_05981.BitsSymmetry

/-!
# Decoding auxiliary clauses and Glauber proposals from fair bits
-/

namespace Papers.arxiv_2611_05981.FairBits

public section

section

open Finset

variable {n k m t r : ℕ}

/-- Positions of the sign bits are read in increasing variable order. -/
@[expose] def positions (s : Scope n k) : Fin k ≃ ↥s.val :=
  (s.val.orderIsoOfFin (mem_powersetCard.mp s.property).2).toEquiv

/-- The k sign bits specify a unique signing of the chosen scope. -/
@[expose] def signEquiv (n k : ℕ) : Scope n k × (Fin k → Bool) ≃ RandomClause n k where
  toFun x := ⟨x.1, fun i ↦ x.2 ((positions x.1).symm i)⟩
  invFun c := (c.1, fun i ↦ c.2 (positions c.1 i))
  left_inv x := by simp
  right_inv c := by simp

/-- Raw random bits for a single decoded formula and schedule. -/
abbrev Seed (n k m t r : ℕ) :=
  (Fin m → Keys n r × (Fin k → Bool)) × (Fin t → Keys n r × Bool)

/-- Random inputs used by the connectivity procedure. -/
abbrev Tape (n k m t : ℕ) := FormulaDraw n k m × Schedule n t

/-- Every string gives an input tape, including strings with tied keys. -/
@[expose] def decode (hn : 0 < n) (hk : k ≤ n) (x : Seed n k m t r) : Tape n k m t :=
  (fun j ↦ signEquiv n k (pick hk (x.1 j).1, (x.1 j).2),
    fun j ↦ (chooseOne hn (x.2 j).1, (x.2 j).2))

/-- The event of distinct keys in each row. There is no comparison across rows. -/
@[expose] noncomputable def good (n k m t r : ℕ) : Finset (Seed n k m t r) :=
  (Fintype.piFinset fun _ : Fin m ↦ distinct n r ×ˢ univ) ×ˢ
    (Fintype.piFinset fun _ : Fin t ↦ distinct n r ×ˢ univ)

theorem Balanced.after {A B C : Type} {S : Finset A} {f : A → B}
    (h : Balanced S f) (e : B ≃ C) : Balanced S (fun x ↦ e (f x)) := by
  intro x y
  obtain ⟨p, hp⟩ := h (e.symm x) (e.symm y)
  refine ⟨p, fun a ha hx ↦ ?_⟩
  have hh := hp _ ha (e.eq_symm_apply.mpr hx)
  exact ⟨hh.1, e.eq_symm_apply.mp hh.2⟩

theorem decode_balanced (hn : 0 < n) (hk : k ≤ n) (m t r : ℕ) :
    Balanced (good n k m t r) (decode hn hk) :=
  ((((balanced_scope hk r).prod (balanced_id (Fin k → Bool))).after
    (signEquiv n k)).tuple m).prod
      (((balanced_coordinate hn r).prod (balanced_id Bool)).tuple t)

end

end

end Papers.arxiv_2611_05981.FairBits
