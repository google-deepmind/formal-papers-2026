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

public import Papers.arxiv_2611_05981.TimeTune

/-!
# Shared random bits preserve the probability for every fixed attempt
-/

namespace Papers.arxiv_2611_05981.Time

public section

section

open Finset

open FairBits

theorem balanced_prefix {a b : ℕ} (h : a ≤ b) : Balanced univ (prefixBits h) := by
  intro x y
  let e (j : Fin b) : Equiv.Perm Bool :=
    if hj : j.val < a then Equiv.swap (x ⟨j.val, hj⟩) (y ⟨j.val, hj⟩) else Equiv.refl _
  refine ⟨Equiv.piCongrRight e, fun u _ hu ↦ ⟨mem_univ _, ?_⟩⟩
  funext j
  change e (Fin.castLE h j) (u (Fin.castLE h j)) = y j
  have hv : u (Fin.castLE h j) = x j := congrFun hu j
  rw [hv]
  unfold e
  rw [dite_eq_left (show (Fin.castLE h j).val < a from j.isLt)]
  exact Equiv.swap_apply_left _ _

variable {n k m : ℕ}

/-- Success includes a length test, even when the algorithm tries a larger budget
than the one used in the analysis. -/
@[expose] def short (L : ℕ) (o : Option (List (Fin n))) : Bool :=
  o.any fun w ↦ decide (w.length ≤ L)

/-- Probability of a short path for this pair of supplied assignments. -/
@[expose] noncomputable def shortRate (hn : 0 < n) (hk : k ≤ n) (L : ℕ)
    (d : FormulaDraw n k m) (σ τ : Assignment n) :=
  freq (univ.filter fun u ↦ short L (tune hn hk d σ τ u))

theorem tune_dominates (hn : 0 < n) (hk : k ≤ n) {r b T : ℕ} (hr : r ≤ n) (hb : b ≤ n)
    (ht : T ≤ n) (hc : (k + 1) ^ r ≤ n) (d : FormulaDraw n k m) (σ τ : Assignment n) :
    chance hn hk r b T d σ τ ≤ shortRate hn hk (Connectivity.budget n m T b) d σ τ := by
  let S := univ.filter fun u ↦ (solve hn hk r b T d σ τ u).isSome
  have hs : chance hn hk r b T d σ τ = freq S := by
    simp only [chance, freq, S, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_ofNat]
  have h : bits n k m (T * n) ≤ bits n k m (n * n) := bits_mono ht
  have hl := (balanced_prefix h).lower S
  rw [freq_univ, one_mul] at hl
  rw [hs]
  apply hl.trans
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (Nat.cast_nonneg _)
  intro u hu
  have hx := (mem_filter.mp (mem_filter.mp hu).2).2
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hx
  obtain ⟨v, hv, hvl⟩ := tune_short (u := u) hr hb ht hc hw
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rw [hv]
  exact decide_eq_true (hvl.trans (solve_correct hw).2)

end

end

end Papers.arxiv_2611_05981.Time
