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

public import Papers.arxiv_2612_40165.ConeSeven.Suffix

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# A uniform gap at the first of two distant zeros

At the second zero the limiting quadratic is nonnegative on either
side. It must therefore be strictly positive at a grid point two or
more steps to its left. Otherwise three consecutive samples vanish,
contradicting normalization. Compactness makes the strict inequality
uniform in the choice of normalized anchor vector.
-/

open Set Filter Topology Cubical.ConeSeven

noncomputable section

namespace Cubical.ConeSeven.AKN.Quadratic

variable {r : ℕ} {P : Params r} {s : Word r} {i : Fin r} {j : Slot r} {z : Z}

/-- Real anchor simplex, including its boundary. -/
def simplex : Set Z := {w | (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1}

theorem compact_simplex : IsCompact simplex := by
  apply (isCompact_Icc (a := (0 : Z)) (b := 1)).of_isClosed_subset
  · unfold simplex
    apply IsClosed.and
    · rw [Set.ofPred_forall]
      exact isClosed_iInter fun k => isClosed_le continuous_const (continuous_apply k)
    exact isClosed_eq (by fun_prop) continuous_const
  intro w hw
  refine ⟨hw.1, fun k => ?_⟩
  exact (Finset.single_le_sum (f := w) (fun a _ => hw.1 a) (Finset.mem_univ k)).trans_eq hw.2

theorem three_samples (hz : z ∈ simplex) (x : ℝ)
    (hl : 0 ≤ quad z (x - 1)) (he : quad z x = 0) (hr : 0 ≤ quad z (x + 1)) :
    0 < quad z (x - 1) ∨ 0 < quad z (x + 1) := by
  by_contra! h
  have ha := hl.antisymm h.1
  have hb := hr.antisymm h.2
  have hall (t : ℝ) : quad z t = 0 := by
    have hu := quad_shift z x (x - t)
    rw [sub_sub_cancel, ← ha, he, ← hb] at hu
    simpa using hu
  have h0 := hall 0
  have h1 := hall 1
  have h2 := hall 2
  rw [quad_zero] at h0
  rw [quad_one] at h1
  rw [quad_two, lastFour] at h2
  have hs := hz.2
  simp [Fin.sum_univ_succ] at hs
  linarith

theorem quad_gap (hz : z ∈ simplex) {x a : ℝ} (ha : 1 < a)
    (hl : 0 ≤ quad z (x - 1)) (he : quad z x = 0) (hr : 0 ≤ quad z (x + 1)) :
    0 < quad z (x - a) := by
  have hp : 0 < a := one_pos.trans ha
  have hq : 0 < a - 1 := sub_pos.mpr ha
  have hc : 0 < a * (a + 1) / 2 := by positivity
  have hd : 0 < a * (a - 1) / 2 := by positivity
  rw [quad_shift, he, mul_zero, add_zero]
  rcases three_samples hz x hl he hr with h | h
  · exact add_pos_of_pos_of_nonneg (mul_pos hc h) (mul_nonneg hd.le hr)
  exact add_pos_of_nonneg_of_pos (mul_nonneg hc.le hl) (mul_pos hd h)

/-- The conditions read from the second zero and both its neighbours. -/
def Triple (P : Params r) (s : Word r) (i : Fin r) (j : Slot r) (z : Z) : Prop :=
  0 ≤ suffix P s i z (j.val - 1) ∧ suffix P s i z j.val = 0 ∧
    0 ≤ suffix P s i z (j.val + 1)

theorem triple_closed (s : Word r) (i : Fin r) (j : Slot r) :
    IsClosed {q : Params r × Z | Triple q.1 s i j q.2} := by
  unfold Triple
  exact IsClosed.and (isClosed_le continuous_const (continuous_suffix _ _ _))
    (IsClosed.and (isClosed_eq (continuous_suffix _ _ _) continuous_const)
      (isClosed_le continuous_const (continuous_suffix _ _ _)))

theorem base_gap (hz : z ∈ simplex) (hij : i.val + 2 ≤ j.val)
    (h : Triple (base r) s i j z) : 0 < quadraticRows r i ⬝ᵥ z := by
  obtain ⟨hl, he, hr⟩ := h
  rw [suffix_base _ _ _ (by omega) (by omega)] at hl he hr
  let x := node r (j.val + 1)
  let a := (j.val : ℝ) - i.val
  have ha : 1 < a := by
    have h' : (i.val : ℝ) + 2 ≤ j.val := by exact_mod_cast hij
    unfold a
    linarith
  have hx : node r (j.val - 1 + 1) = x - 1 := by
    rw [Nat.sub_add_cancel (by omega)]
    simp [x, node_step]
  have hx' : node r (j.val + 1 + 1) = x + 1 := node_step _ _
  rw [hx] at hl
  rw [hx'] at hr
  have heq : location i = x - a := by
    simp only [x, a, location, node, Nat.cast_add, Nat.cast_one]
    ring
  rw [quadratic_dot, heq]
  exact quad_gap hz ha hl he hr

/-- Twice a bound for the absolute values of all right-hand sides. -/
def budget (P : Params r) (z : Z) : ℝ := 2 * ∑ k : Fin r, |P.2 k ⬝ᵥ z|

theorem continuous_budget (r : ℕ) :
    Continuous (fun q : Params r × Z => budget q.1 q.2) := by
  simp only [budget, dotProduct]
  fun_prop

theorem eventually_gap (s : Word r) (i : Fin r) (j : Slot r) (hij : i.val + 2 ≤ j.val) :
    ∀ᶠ P in 𝓝 (base r), ∀ z ∈ simplex,
      Triple P s i j z → P.1 * budget P z < P.2 i ⬝ᵥ z := by
  apply compact_simplex.eventually_forall_of_forall_eventually
  intro z hz
  by_cases h : Triple (base r) s i j z
  · have hl : Continuous (fun q : Params r × Z => q.1.1 * budget q.1 q.2) :=
      (continuous_fst.fst).mul (continuous_budget r)
    have hr : Continuous (fun q : Params r × Z => q.1.2 i ⬝ᵥ q.2) := by
      simp only [dotProduct]
      fun_prop
    have he : (base r).1 * budget (base r) z < (base r).2 i ⬝ᵥ z := by
      simpa only [base, zero_mul] using base_gap hz hij h
    exact (hl.continuousAt.eventually_lt hr.continuousAt
      (x₀ := (base r, z)) he).mono fun _ hv _ => hv
  have he := (triple_closed s i j).isOpen_compl.eventually_mem
    (x := (base r, z)) h
  exact he.mono fun _ hv ht => (hv ht).elim

end Cubical.ConeSeven.AKN.Quadratic

end
end Papers.arxiv_2612_40165
