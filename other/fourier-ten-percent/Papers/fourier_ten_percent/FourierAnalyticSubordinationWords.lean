/-
Copyright (c) 2026 Muhammad Nadir Shah Khan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Muhammad Nadir Shah Khan
-/
module

/- Source paper attribution (adapted work):
Adapted from Muhammad Nadir Shah Khan's “A Lean-verified norm limit for a random
principal Fourier submatrix” (CC BY 4.0). The proof code is licensed under Apache 2.0.
Source: https://claude.ai/artifact/CGCA72AQ9DErRmjm2F6Jqw
Source license: https://creativecommons.org/licenses/by/4.0/
-/

public import Papers.fourier_ten_percent.FourierAnalyticSubordination
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Vacuum moments in the alternating-line representation of the two Bernoulli factors. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierAnalyticSubordination

open scoped InnerProductSpace ComplexConjugate

/-- Unit mass at an even or odd vertex of the word line. -/
@[expose] def evenVertex (i : ℤ) : Vertices := WithLp.toLp 2 (lp.single 2 i 1, 0)
/-- The unit basis vector at odd vertex `i`. -/
@[expose] def oddVertex (i : ℤ) : Vertices := WithLp.toLp 2 (0, lp.single 2 i 1)

private lemma single_value (i j : ℤ) : lp.single (E := fun _ : ℤ => ℂ) 2 i 1 j =
    if j = i then 1 else 0 := by
  by_cases h : j = i <;> simp [h, Pi.single_eq_of_ne]

theorem Matching.projection_even (m : Matching) (i : ℤ) :
    m.projection (evenVertex i) =
    ((m.u i : ℂ)^2) • evenVertex i +
    ((m.u i : ℂ)*m.v i) • oddVertex (m.k.symm i) := by
  let z := evenVertex i
  have eval (j : ℤ) : m.inclusion.toContinuousLinearMap.adjoint z j =
      (m.u j : ℂ) * (if j = i then 1 else 0) := by
    rw [Matching.adjoint_apply]
    change ↑(m.u j) * lp.single (E := fun _ : ℤ => ℂ) 2 i 1 j + ↑(m.v j) * 0 = _
    rw [single_value]; ring
  apply WithLp.ofLp_injective
  apply Prod.ext <;> apply lp.ext <;> funext j
  · change ↑(m.u j) * (m.inclusion.toContinuousLinearMap.adjoint z j) =
      _ * lp.single (E := fun _ : ℤ => ℂ) 2 i 1 j + _ * 0
    rw [eval, single_value]; split_ifs with hj
    · subst j; ring
    · ring
  · change ↑(m.v (m.k j)) * (m.inclusion.toContinuousLinearMap.adjoint z (m.k j)) =
      _ * 0 + _ * lp.single (E := fun _ : ℤ => ℂ) 2 (m.k.symm i) 1 j
    rw [eval, single_value]
    by_cases hj : j = m.k.symm i
    · subst j; simp; ring
    · have hn : m.k j ≠ i := fun hk => hj (m.k.eq_symm_apply.mpr hk)
      simp [hj, hn]

theorem Matching.projection_odd (m : Matching) (i : ℤ) :
    m.projection (oddVertex (m.k.symm i)) =
    ((m.u i : ℂ)*m.v i) • evenVertex i +
    ((m.v i : ℂ)^2) • oddVertex (m.k.symm i) := by
  let z := oddVertex (m.k.symm i)
  have eval (j : ℤ) : m.inclusion.toContinuousLinearMap.adjoint z j =
      (m.v j : ℂ) * (if j = i then 1 else 0) := by
    rw [Matching.adjoint_apply]
    change ↑(m.u j) * 0 + ↑(m.v j) *
        lp.single (E := fun _ : ℤ => ℂ) 2 (m.k.symm i) 1 (m.k.symm j) = _
    rw [single_value]; simp
  apply WithLp.ofLp_injective
  apply Prod.ext <;> apply lp.ext <;> funext j
  · change ↑(m.u j) * (m.inclusion.toContinuousLinearMap.adjoint z j) =
      _ * lp.single (E := fun _ : ℤ => ℂ) 2 i 1 j + _ * 0
    rw [eval, single_value]; split_ifs with hj
    · subst j; ring
    · ring
  · change ↑(m.v (m.k j)) * (m.inclusion.toContinuousLinearMap.adjoint z (m.k j)) =
      _ * 0 + _ * lp.single (E := fun _ : ℤ => ℂ) 2 (m.k.symm i) 1 j
    rw [eval, single_value]
    by_cases hj : j = m.k.symm i
    · subst j; simp; ring
    · have hn : m.k j ≠ i := fun hk => hj (m.k.eq_symm_apply.mpr hk)
      simp [hj, hn]

/-- The generator of the centered subspace of a two-point probability algebra. -/
@[expose] def centered (m : Matching) (s : ℝ) : Vertices →L[ℂ] Vertices :=
  m.projection - ((s : ℂ)^2) • ContinuousLinearMap.id ℂ Vertices

private theorem centered_even (m : Matching) (i : ℤ) (s t : ℝ) (hu : m.u i = s) (hv : m.v i = t) :
    centered m s (evenVertex i) = ((s : ℂ)*t) • oddVertex (m.k.symm i) := by
  change m.projection (evenVertex i) - (s : ℂ)^2 • evenVertex i = _
  rw [m.projection_even, hu, hv]; abel

private theorem centered_odd (m : Matching) (i : ℤ) (s t : ℝ) (hu : m.u i = t) (hv : m.v i = s) :
    centered m s (oddVertex (m.k.symm i)) = ((s : ℂ)*t) • evenVertex i := by
  change m.projection (oddVertex (m.k.symm i)) - (s : ℂ)^2 • oddVertex (m.k.symm i) = _
  rw [m.projection_odd, hu, hv, mul_comm (t : ℂ)]; abel

section Bernoulli

variable (s t : ℝ) (h : s ^ 2 + t ^ 2 = 1)

private abbrev A := centered (leftMatching s t h) s
private abbrev B := centered (rightMatching s t h) s

private theorem Apos (n : ℕ) :
    A s t h (evenVertex n) = ((s : ℂ)*t) • oddVertex n := by
  exact centered_even (leftMatching s t h) (n : ℤ) s t
    (by simp [leftMatching]) (by simp [leftMatching])

private theorem Bpos (n : ℕ) :
    B s t h (oddVertex n) = ((s : ℂ)*t) • evenVertex ((n:ℤ)+1) := by
  have hn : ¬ (n : ℤ)+1 ≤ 0 := by omega
  simpa [B, rightMatching, Equiv.addRight] using centered_odd (rightMatching s t h)
    ((n : ℤ)+1) s t (by simp [rightMatching, hn]) (by simp [rightMatching, hn])

private theorem Bneg (n : ℕ) :
    B s t h (evenVertex (-(n : ℤ))) = ((s : ℂ)*t) • oddVertex (-(n : ℤ)-1) := by
  have hn : -(n : ℤ) ≤ 0 := by omega
  simpa [B, rightMatching, Equiv.addRight, sub_eq_add_neg] using centered_even (rightMatching s t h)
    (-(n : ℤ)) s t (by simp [rightMatching, hn]) (by simp [rightMatching, hn])

private theorem Aneg (n : ℕ) :
    A s t h (oddVertex (-(n : ℤ)-1)) = ((s : ℂ)*t) • evenVertex (-(n : ℤ)-1) := by
  have hn : ¬ 0 ≤ -(n : ℤ)-1 := by omega
  exact centered_odd (leftMatching s t h) (-(n : ℤ)-1) s t
    (by exact ite_eq_right hn) (by exact ite_eq_right hn)

private theorem left_pairs (n : ℕ) :
    ((B s t h * A s t h)^n) (evenVertex 0) =
      ((s : ℂ)*t)^(2*n) • evenVertex n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', _root_.mul_apply_eq_comp, ih, map_smul]
    simp only [_root_.mul_apply_eq_comp, Apos, map_smul, Bpos, smul_smul, Nat.cast_succ,
      pow_add, Nat.mul_succ, pow_two]

private theorem right_pairs (n : ℕ) :
    ((A s t h * B s t h)^n) (evenVertex 0) =
      ((s : ℂ)*t)^(2*n) • evenVertex (-(n : ℤ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', _root_.mul_apply_eq_comp, ih, map_smul]
    simp only [_root_.mul_apply_eq_comp, Bneg, map_smul, Aneg, smul_smul, Nat.cast_succ,
      neg_add_rev, pow_add, Nat.mul_succ, pow_two]
    rw [show -(n:ℤ)-1=(-1) + -(n:ℤ) by ring]

/-- Vacuum expectation at the empty word (the even vertex indexed by zero). -/
@[expose] def vacuumMean (T : Vertices →L[ℂ] Vertices) : ℂ := (T (evenVertex 0)).fst 0

private theorem even_at_root (i : ℤ) (c : ℂ) :
    (c • evenVertex i).fst 0 = if (0 : ℤ) = i then c else 0 := by
  change c * lp.single (E := fun _ : ℤ => ℂ) 2 i 1 0 = _
  rw [single_value]; split_ifs <;> ring

private theorem odd_at_root (i : ℤ) (c : ℂ) : (c • oddVertex i).fst 0 = 0 := by
  change c * 0 = 0
  ring

/-- Both factors have mass `s²` in the vacuum state. -/
theorem vacuum_marginals :
    vacuumMean (leftMatching s t h).projection = (s : ℂ)^2 ∧
    vacuumMean (rightMatching s t h).projection = (s : ℂ)^2 := by
  constructor <;> unfold vacuumMean <;> rw [Matching.projection_even]
  all_goals
    change _ * lp.single (E := fun _ : ℤ => ℂ) 2 (0 : ℤ) 1 0 + _ * 0 = _
    simp [leftMatching, rightMatching]

/-- All nonempty alternating centered moments vanish. The four formulas
represent the two starting letters and the even/odd lengths. Every centered
element of a binary factor is a scalar multiple of its centered projection. -/
theorem vacuum_centered_alternating (n : ℕ) :
    let P := centered (leftMatching s t h) s
    let Q := centered (rightMatching s t h) s
    vacuumMean ((Q*P)^(n+1)) = 0 ∧ vacuumMean ((P*Q)^(n+1)) = 0 ∧
    vacuumMean (P*(Q*P)^n) = 0 ∧ vacuumMean (Q*(P*Q)^n) = 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold vacuumMean; rw [left_pairs, even_at_root, ite_eq_right (by omega)]
  · unfold vacuumMean; rw [right_pairs, even_at_root, ite_eq_right (by omega)]
  · unfold vacuumMean
    rw [_root_.mul_apply_eq_comp, left_pairs, map_smul, Apos, smul_smul, odd_at_root]
  · unfold vacuumMean
    rw [_root_.mul_apply_eq_comp, right_pairs, map_smul, Bneg, smul_smul, odd_at_root]

end Bernoulli
end FourierAnalyticSubordination

end

end Papers.fourier_ten_percent
