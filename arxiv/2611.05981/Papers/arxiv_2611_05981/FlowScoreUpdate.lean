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

public import Papers.arxiv_2611_05981.FlowScoreRealize

/-!
# Averaging the actual local update over all plantings of a finite tree
-/

namespace Papers.arxiv_2611_05981.FlowScore

public section

noncomputable section

open Real Filter Finset TreeFlow SoftField Reveal

variable {d t r n m : ℕ} {S : Finset (Shape d)} {θ : ℝ}

/-- The normalized root movement is a bounded statistic of Algorithm 1. -/
theorem rootFlow_unit (F : Formula n m) (I : Finset (Fin m)) (o : Fin n) (k r : ℕ)
    (hp : θ ∈ Set.Icc (0 : ℝ) 1) (x : Assignment n) (hx : Satisfies F I x) :
    rootFlow F I o k r θ x ∈ Set.Icc (0 : ℝ) 1 := by
  have hm (y : Assignment n) : 0 ≤ Reveal.update F I o k r θ x y := update_nonneg hp
  have hs : ∑ y, Reveal.update F I o k r θ x y = 1 := by rw [sum_update hp, ite_eq_left hx]
  refine ⟨sum_nonneg fun y _ ↦ ite_nonneg (div_nonneg (hm y) (by positivity)) le_rfl,
    le_trans (sum_le_sum ?_) hs.le⟩
  intro y _
  split
  next h =>
    have hd : 1 ≤ hammingDist x y := by
      rw [← card_delta]
      exact card_pos.mpr ⟨o, mem_delta.mpr h⟩
    exact div_le_self (hm y) (by exact_mod_cast hd)
  next => exact hm y

/-- Expected score of an indexed realization for a fixed spin assignment. -/
@[expose] def fixed (D : Diagram S (r + 1)) (u : D.V ≃ Fin n) (e : D.C ≃ Fin m)
    (k : ℕ) (θ : ℝ) (x : Assignment n) :=
  rootFlow (D.formula u e x) univ (u D.root) k r θ x

theorem fixed_bounds (hs : Admissible S) (hp : θ ∈ Set.Icc (0 : ℝ) 1)
    {w : Plain S r} {D : Diagram S (r + 1)} (h : Positions D (r + 1) D.root w)
    (u : D.V ≃ Fin n) (e : D.C ≃ Fin m) (k : ℕ) (x : Assignment n) :
    fixed D u e k θ x ∈ Set.Icc (average k θ w) 1 := by
  have hh := h.realizes u e x
  rw [D.zero] at hh
  exact ⟨hh.flow (D.acyclic u e x) (D.valid u e x hs) hp k,
    (rootFlow_unit _ _ _ _ _ hp _ (D.valid u e x hs)).2⟩

/-- Choose a finite indexing of the exact ordered sample. -/
@[expose] def diagram (w : Plain S r) : Diagram S (r + 1) :=
  Classical.choose (positions S (r + 1) w)

/-- The spin assignment is uniform on all variables of the sampled tree. -/
@[expose] def spinAverage (k : ℕ) (θ : ℝ) (w : Plain S r) :=
  let D := diagram w
  (∑ x, fixed D (Fintype.equivFin D.V) (Fintype.equivFin D.C) k θ x) /
    Fintype.card (Assignment (Fintype.card D.V))

theorem spinAverage_bounds (hs : Admissible S) (hp : θ ∈ Set.Icc (0 : ℝ) 1)
    (k : ℕ) (w : Plain S r) :
    spinAverage k θ w ∈ Set.Icc (average k θ w) 1 := by
  let D := diagram w
  let A := Assignment (Fintype.card D.V)
  have hh : Positions D (r + 1) D.root w := Classical.choose_spec (positions S (r + 1) w)
  have hb := fixed_bounds hs hp hh (Fintype.equivFin D.V) (Fintype.equivFin D.C) k
  have hn : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨(le_div_iff₀ hn).mpr ?_, (div_le_iff₀ hn).mpr ?_⟩
  · simpa only [sum_const, card_univ, nsmul_eq_mul, mul_comm] using
      sum_le_sum (s := univ) (fun x _ ↦ (hb x).1)
  · simpa only [sum_const, card_univ, nsmul_eq_mul, mul_one, one_mul] using
      sum_le_sum (s := univ) (fun x _ ↦ (hb x).2)

end

end

end Papers.arxiv_2611_05981.FlowScore
