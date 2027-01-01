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

public import Papers.HeineShephard.Forcing.RationalChain

/-!
# The shape forced by rational shear data
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Arithmetic.Forcing

open VolumePolynomials VolumePolynomials.BodySupport Shear PolytopeGeometry
open scoped Pointwise

variable {n : ℕ}

theorem tilt_zonogon (w : Fin n → ℝ) (s t : ℝ) :
    mapBody (tilt s 1) (zonogon w (locations n t)) = zonogon w (locations n (s + t)) := by
  change mapBodyHom (tilt s 1) (∑ i, w i • bar (locations n t i, 1)) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change mapBody (tilt s 1) _ = _
  rw [mapBody_smul, bar_map, tilt_apply]
  simp [locations, add_assoc, add_comm]

/-- The arithmetic data are achieved by an explicit polygon. The shear parameter ranges over
all possible translates of its slope set in the equality case. -/
theorem prescribed (hn : 3 ≤ n) :
    ∃ (a v : ℚ) (w : Fin n → ℝ), 0 < (a : ℝ) ∧ 1 / 2 < (v : ℝ) ∧ (∀ i, 0 < w i) ∧
      (ht (zonogon w (locations n 0)) = 1 ∧ area (zonogon w (locations n 0)) = a ∧
        mixed (zonogon w (locations n 0)) = v) ∧
      ∀ K : K2, ht K = 1 → area K = a → mixed K = v →
        ∃ (t : ℝ) (p : P2), K = translateBody p (zonogon w (locations n t)) := by
  have hn₂ : 2 ≤ n := by omega
  have hn₀ : 0 < n := by omega
  obtain ⟨r, hr, hr'⟩ := exists_rat_btwn (cut_lt hn₀ (Nat.lt_succ_self n))
  let θ := argument r
  let u := Shear.profile n θ
  have ho : Optimal n r u := phase_optimal hn₂ hr.le hr'.le
  obtain ⟨hθ, hnθ, hθr⟩ := phase_arguments hn₂ hr.le hr'.le
  have ht := (angle_pos (Nat.succ_pos n)).trans_le hθ
  have hu : θ < angle n := hnθ.lt_of_ne (by
    intro heq
    rw [heq] at hθr
    exact hr'.ne hθr.symm)
  have hs : Stationary n r u := by
    simpa only [hθr] using (profile_stationary (n := n) (θ := argument (r : ℝ)))
  have hpos : ∀ j < n, 0 < step u j := profile_strict hn₀ ht hnθ
  have hq := rational_profile ho.toPath hs hθr ht hu
  obtain ⟨a, e, ha, he⟩ := rational_data hq
  obtain ⟨ha', hv'⟩ := strict_data hn ho.toPath hpos
  refine ⟨a, a + e, weights n u, by rwa [ha], by rwa [Rat.cast_add, ha, he],
    fun i => hpos _ i.isLt, ?_, ?_⟩
  · rw [Rat.cast_add, ha, he]
    have he' : locations n 0 = fun i => (i.val : ℝ) := by funext i; simp [locations]
    rw [he']
    exact ho.toPath.zonogon_values
  intro K hh hk hv
  rw [ha] at hk
  rw [Rat.cast_add, ha, he] at hv
  apply open_rigidity hn₂ hr hr' hh (by rwa [hk])
  rw [cost, hv, hk, ho.value ((cut_pos (Nat.succ_pos n)).trans hr), score]
  ring

end Papers.HeineShephard.Arithmetic.Forcing
