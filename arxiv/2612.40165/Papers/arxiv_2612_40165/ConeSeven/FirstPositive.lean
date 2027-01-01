/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The lower bound theorem for cubical polytopes.
   arXiv:2612.40165v1, 24 December 2026.
   https://arxiv.org/abs/2612.40165v1
   The author retains copyright in the paper.
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.arxiv_2612_40165.ConeSeven.DistantPair

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# The first positive sign controls all distant pairs

The first of two distant zeros forces a large preceding entry and a
positive preceding sign. Earlier entries must also be large, and their
signs negative. Thus there is at most one possible starting position
for distant pairs at each vertex.
-/

open Set Filter Topology Cubical.ConeSeven

noncomputable section

namespace Cubical.ConeSeven.AKN.Quadratic

variable {r : ℕ} {P : Params r} {s : Word r} {i : Fin r} {j : Slot r} {y : Y}

/-- Index of the first positive chain sign among the first `r` signs. -/
def First (s : Word r) (i : Fin r) : Prop :=
  s (.inl i.castSucc) = true ∧ ∀ k : Fin r, k.val < i.val → s (.inl k.castSucc) = false

theorem First.unique {k : Fin r} (hi : First s i) (hk : First s k) : i = k := by
  rcases lt_trichotomy i.val k.val with h | h | h
  · have := hk.2 i h
    simp [hi.1] at this
  · exact Fin.ext h
  · have := hi.2 k h
    simp [hk.1] at this

theorem budget_nonneg (P : Params r) (z : Z) : 0 ≤ budget P z :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem twice_le_budget (P : Params r) (k : Fin r) (z : Z) :
    2 * (P.2 k ⬝ᵥ z) ≤ budget P z :=
  mul_le_mul_of_nonneg_left ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun a => |P.2 a ⬝ᵥ z|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ _))) (by norm_num)

private theorem previous (hp : 0 < P.1) (he : P.1 < 1 / 2) (hy : Feasible P s y)
    (k : Fin r) (hlarge : budget P (tail y) < row P s y (k.val + 1)) :
    s (.inl k.castSucc) = false ∧ budget P (tail y) < row P s y k.val := by
  have hb := twice_le_budget P k (tail y)
  have hc := budget_nonneg P (tail y)
  have hx : 0 ≤ row P s y k.val := hy.2 (.inl k.castSucc)
  change budget P (tail y) < value P s y (.inl k.succ) at hlarge
  rw [value_step, value_left, Fin.val_castSucc] at hlarge
  cases hsign : s (.inl k.castSucc) with
  | false =>
    rw [hsign, signVal_false] at hlarge
    exact ⟨rfl, by linarith [mul_le_mul_of_nonneg_right he.le hx]⟩
  | true =>
    rw [hsign, signVal_true] at hlarge
    exfalso
    linarith [mul_nonneg hp.le hx]

private theorem earlier (hp : 0 < P.1) (he : P.1 < 1 / 2) (hy : Feasible P s y)
    {m : ℕ} (hm : m ≤ r) (hlarge : budget P (tail y) < row P s y m) :
    ∀ k : Fin r, k.val < m → s (.inl k.castSucc) = false := by
  induction m with
  | zero => intro k hk; omega
  | succ m ih =>
    let u : Fin r := ⟨m, hm⟩
    obtain ⟨hu, hprev⟩ := previous hp he hy u hlarge
    intro k hk
    by_cases h : k.val = m
    · have hku : k = u := Fin.ext h
      rwa [hku]
    exact ih (by omega) hprev k (by omega)

theorem first_of_gap (hp : 0 < P.1) (he : P.1 < 1 / 2) (hy : Feasible P s y)
    (hi : value P s y (.inl i.succ) = 0)
    (hgap : P.1 * budget P (tail y) < P.2 i ⬝ᵥ tail y) : First s i := by
  have hx : 0 ≤ row P s y i.val := hy.2 (.inl i.castSucc)
  rw [value_step, value_left, Fin.val_castSucc] at hi
  have hs : s (.inl i.castSucc) = true := by
    cases hsign : s (.inl i.castSucc) with
    | false =>
      rw [hsign, signVal_false] at hi
      linarith [mul_nonneg hp.le hx, mul_nonneg hp.le (budget_nonneg P (tail y))]
    | true => rfl
  rw [hs, signVal_true, mul_one] at hi
  have hl : budget P (tail y) < row P s y i.val :=
    lt_of_mul_lt_mul_left (by linarith : P.1 * budget P (tail y) < P.1 * row P s y i.val) hp.le
  exact ⟨hs, earlier hp he hy i.isLt.le hl⟩

/-- Normalize only the anchors. Their total is nonzero whenever a chain
entry vanishes, by triangularity and exclusion of the zero normal. -/
theorem normalize (hp : 0 < P.1) (hy : Feasible P s y)
    (hi : value P s y (.inl i.succ) = 0) :
    ∃ a : ℝ, 0 < a ∧ Feasible P s (a • y) ∧ tail (a • y) ∈ simplex := by
  have hn : tail y ≠ 0 := fun h =>
    row_ne_zero hp.ne' s hy.1 h (Nat.succ_le_of_lt i.isLt) hi
  have hz (k : Fin 6) : 0 ≤ tail y k := hy.2 (.inr k)
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hn
  have hs : 0 < ∑ k, tail y k := Finset.sum_pos' (fun k _ => hz k)
    ⟨k, Finset.mem_univ _, lt_of_le_of_ne (hz k) (Ne.symm hk)⟩
  let a := (∑ k, tail y k)⁻¹
  have ha : 0 < a := inv_pos.mpr hs
  refine ⟨a, ha, ⟨smul_ne_zero ha.ne' hy.1, ?_⟩, ?_, ?_⟩
  · intro j
    rw [value_smul]
    exact mul_nonneg ha.le (hy.2 _)
  · intro j
    exact mul_nonneg ha.le (hz _)
  simp only [tail_smul, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  exact inv_mul_cancel₀ hs.ne'

/-- The first zero of a distant pair immediately follows the first positive sign. -/
def Sparse (P : Params r) : Prop :=
  ∀ (s : Word r) (i : Fin r) (j : Slot r), i.val + 2 ≤ j.val →
    ∀ y, Feasible P s y → value P s y (.inl i.succ) = 0 →
      value P s y (slot r j) = 0 → First s i

theorem sparse_of_gap (hp : 0 < P.1) (he : P.1 < 1 / 2)
    (hgap : ∀ (s : Word r) (i : Fin r) (j : Slot r), i.val + 2 ≤ j.val →
      ∀ z ∈ simplex, Triple P s i j z → P.1 * budget P z < P.2 i ⬝ᵥ z) :
    Sparse P := by
  intro s i j hij y hy hi hj
  obtain ⟨a, _, hw, hz⟩ := normalize hp hy hi
  have hi' : value P s (a • y) (.inl i.succ) = 0 := by rw [value_smul, hi, mul_zero]
  apply first_of_gap hp he hw hi'
  apply hgap s i j hij _ hz
  refine ⟨suffix_nonneg hw hi' (by omega) (by omega), ?_,
    suffix_nonneg hw hi' (by omega) (by omega)⟩
  rw [suffix_eq hi' (by omega) j.isLt, value_smul]
  change a * value P s y (slot r j) = 0
  rw [hj, mul_zero]

theorem eventually_sparse (r : ℕ) :
    ∀ᶠ P in 𝓝 (base r), 0 < P.1 → Sparse P := by
  have hg : ∀ᶠ P in 𝓝 (base r), ∀ (s : Word r) (i : Fin r) (j : Slot r),
      i.val + 2 ≤ j.val → ∀ z ∈ simplex,
        Triple P s i j z → P.1 * budget P z < P.2 i ⬝ᵥ z := by
    refine eventually_all.mpr fun s => eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i.val + 2 ≤ j.val
    · exact (eventually_gap s i j hij).mono fun _ h _ => h
    exact Eventually.of_forall fun _ h => (hij h).elim
  have he : ∀ᶠ P in 𝓝 (base r), P.1 < 1 / 2 :=
    continuous_fst.continuousAt.eventually_lt continuousAt_const (by norm_num [base])
  exact (hg.and he).mono fun _ h hp => sparse_of_gap hp h.2 h.1

end Cubical.ConeSeven.AKN.Quadratic

end
end Papers.arxiv_2612_40165
