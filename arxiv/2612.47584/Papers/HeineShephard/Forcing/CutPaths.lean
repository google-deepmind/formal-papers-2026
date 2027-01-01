/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.HeineShephard.Forcing.ShearBoundary

/-!
# All minimizers at a transition in §6.1

Equality in the discrete Picone inequality makes the quotient by the
positive sine mode constant on the interior vertices. This gives the
one-parameter family at the cut and its exact area.
-/

@[expose] public section
noncomputable section

namespace Papers.HeineShephard.Arithmetic.Shear

open Real Finset

variable {n : ℕ} {u s v : Vertices} {l : ℝ}

private theorem Mode.null (hs : Mode n l s) (hv : EndsZero n v) (hq : quad n l v = 0) :
    ∃ c : ℝ, ∀ j ≤ n, v j = c * s j := by
  have hx (j : ℕ) (hj : j ≤ n) : 0 < s j ∨ s j = 0 ∧ v j = 0 := by
    by_cases h : j = 0
    · subst j
      exact Or.inr ⟨hs.1.1, hv.1⟩
    by_cases h' : j = n
    · subst j
      exact Or.inr ⟨hs.1.2, hv.2⟩
    exact Or.inl (hs.2.1 j (by omega) (by omega))
  let w : Vertices := fun j => v j ^ 2 / s j
  have hw : EndsZero n w := by simp [EndsZero, w, hv.1, hv.2]
  have he : normSq n v = ∑ j ∈ range n, s j * w j := by
    apply sum_congr rfl
    intro j hj
    rcases hx j (mem_range.mp hj).le with h | h
    · unfold w
      field_simp
    · simp [h.1, h.2]
  have ht : (∑ j ∈ range n, step s j * step w j) = kinetic n v := by
    rw [hs.pairing hw, ← he]
    unfold quad at hq
    linarith
  have hle (j : ℕ) (hj : j ∈ range n) : step s j * step w j ≤ step v j ^ 2 :=
    picone_step (hx j (mem_range.mp hj).le) (hx (j+1) (mem_range.mp hj))
  refine ⟨v 1 / s 1, fun j => ?_⟩
  induction j with
  | zero => simp [hv.1, hs.1.1]
  | succ j ih =>
    intro h
    rcases h.eq_or_lt with h | h
    · rw [h, hv.2, hs.1.2, mul_zero]
    have hb := hs.2.1 (j+1) (Nat.succ_pos j) h
    by_cases hj : j = 0
    · subst j
      exact (div_mul_cancel₀ _ hb.ne').symm
    have ha := hs.2.1 j (by omega) (by omega)
    have hg := (sum_eq_sum_iff_of_le hle).mp ht j (mem_range.mpr (by omega))
    simp only [step, w] at hg
    field_simp at hg
    have hz : (v j * s (j+1) - v (j+1) * s j)^2 = 0 := by linarith
    have hp := sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
    rw [ih (by omega)] at hp
    apply mul_right_cancel₀ ha.ne'
    rw [← hp]
    ring

/-- The area and energy of the family at λₙ. These identities hold before
imposing the inequalities on the successive drops. -/
theorem transition_values (hn : 2 ≤ n) (c : ℝ) :
    let v := vary (profile n (angle n)) (sineMode n) c
    score n (cut n) v = n * cut n / 4 ∧ massArea n v = n / 8 - n * c^2 / 2 := by
  have hp : 0 < n := by omega
  have hs := sine_mode hn
  have ht : Stationary n (cut n) (profile n (angle n)) := profile_stationary
  have hnorm : normSq n (sineMode n) = 4 * massArea n (profile n (angle n)) := by
    rw [normSq, massArea, mul_sum]
    apply sum_congr rfl
    intro j _
    rw [profile_cut hp, sineMode, sin_sq]
    ring
  let f (j : ℕ) := (1 - 2 * profile n (angle n) j) * sineMode n j
  have hz : areaVariation n (profile n (angle n)) (sineMode n) = 0 := by
    have h : (∑ j ∈ range (n+1), f j) = -∑ j ∈ range (n+1), f j := by
      conv_lhs => rw [← sum_range_reflect f (n+1)]
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro j hj
      have hj' : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
      simp only [f, profile_cut hp, sineMode]
      rw [show n + 1 - 1 - j = n - j by omega, Nat.cast_sub hj', sub_mul (n : ℝ) (j : ℝ),
        angle_mul hp, sin_pi_sub, cos_pi_sub]
      ring
    rw [sum_range_succ, show f n = 0 by simp [f, hs.1.2]] at h
    change (∑ j ∈ range n, f j) = 0
    linarith
  dsimp only
  rw [score_vary, ht.first hs.1, hs.quad_eq, cut_value hn, massArea_vary,
    hnorm, hz, profile_corner_area hn]
  constructor <;> ring

/-- Subject to monotonicity, the whole family of minimizers consists of
the cosine profile plus a multiple of the first sine mode. In the paper's
tail coordinates take the complement of the displayed cumulative profile. -/
theorem transition_minimizers (hn : 2 ≤ n) (hu : Path n u) :
    Optimal n (cut n) u ↔ ∃ c : ℝ, ∀ j ≤ n,
      u j = (1 - cos (j * angle n)) / 2 + c * sin (j * angle n) := by
  let v := profile n (angle n)
  have hp : 0 < n := by omega
  have hv : Optimal n (cut n) v := profile_optimal hn
    (angle_lt hp (Nat.lt_succ_self _)).le le_rfl
  have hs : Stationary n (cut n) v := profile_stationary
  constructor
  · intro ho
    have h₀ : EndsZero n (u-v) := by simp [EndsZero, hu.start, hv.start, hu.finish, hv.finish]
    have hq : quad n (cut n) (u-v) = 0 := by
      have h := score_vary n (cut n) v (u-v) 1
      rw [show vary v (u-v) 1 = u by funext j; simp [vary], hs.first h₀] at h
      linarith [ho.lower n v hv.toPath, hv.lower n u hu]
    obtain ⟨c, hc⟩ := (sine_mode hn).null h₀ hq
    refine ⟨c, fun j hj => ?_⟩
    have he := hc j hj
    rw [Pi.sub_apply, show v j = _ from profile_cut hp j, sineMode] at he
    linarith
  · rintro ⟨c, hc⟩
    let z := vary v (sineMode n) c
    have he (j : ℕ) (hj : j ≤ n) : u j = z j := by
      unfold z
      rw [hc _ hj, vary, sineMode, show v j = _ from profile_cut hp j]
    have ha : massArea n u = massArea n z := by
      exact sum_congr rfl fun j hj => by rw [he j (mem_range.mp hj).le]
    have hk : kinetic n u = kinetic n z := by
      exact sum_congr rfl fun j hj => by
        rw [step, step, he j (mem_range.mp hj).le, he (j+1) (mem_range.mp hj)]
    apply hv.of_same_score hu
    rw [show score n (cut n) u = score n (cut n) z by rw [score, hk, ha, score]]
    exact (transition_values hn c).1.trans (cut_value hn).symm

end Papers.HeineShephard.Arithmetic.Shear
end
