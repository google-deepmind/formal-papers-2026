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

public import Papers.HeineShephard.Forcing.Polygons
public import Papers.HeineShephard.Forcing.Series

/-!
# The two polygonal examples in §§6.1 and 6.2

The path variables in this development are cumulative masses. The tails of
the paper are their complements. Centering each edge changes only a translation.
-/

@[expose] public section
noncomputable section

namespace Papers.HeineShephard.Arithmetic.Forcing

open VolumePolynomials Shear

/-- At λ = 1/4 the four positive drops give an octagon with the stated area and deficit. -/
theorem baseline_example :
    let K := zonogon (weights 4 baseline) (locations 4 0)
    Polygon 8 K ∧ ht K = 1 ∧ area K = 19 / 36 ∧ mixed K - area K = 5 / 36 := by
  have hw (i : Fin 4) : 0 < weights 4 baseline i := by
    fin_cases i <;> norm_num [weights, step, baseline]
  refine ⟨polygon_zonogon (by decide : 0 < 4) hw 0, ?_⟩
  obtain ⟨hh, ha, hm⟩ := baseline_path.zonogon_values
  have hd : kinetic 4 baseline = 5 / 18 := by
    norm_num [kinetic, Finset.sum_range_succ, step, baseline]
  rw [show locations 4 0 = fun i => (i.val : ℝ) by ext; simp [locations]]
  exact ⟨hh, ha.trans baseline_area, by rw [hm, ha, hd]; ring⟩

private def signs : Fin 6 → Fin 3 → Bool :=
  ![![false, false, false], ![true, false, false], ![true, true, false],
    ![true, true, true], ![false, true, true], ![false, false, true]]

/-- Three nonparallel generators in angular order yield a hexagon.
The orientation sign permits either order. -/
theorem three_bars (e : Fin 3 → P2) (σ : ℝ)
    (h₀₁ : 0 < σ * detDir (e 0) (e 1)) (h₀₂ : 0 < σ * detDir (e 0) (e 2))
    (h₁₂ : 0 < σ * detDir (e 1) (e 2)) : Polygon 6 (∑ i, bar (e i)) := by
  have inj : Function.Injective signs := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | simp [signs] at h
  have strict (k : Fin 6) : ∃ l : L2, ∀ i, if signs k i then 0 < l (e i) else l (e i) < 0 := by
    let u (i : Fin 3) := σ • detDir (e i)
    let l : Fin 6 → L2 := ![u 2 - u 0, -(u 0 + u 1), -(u 1 + u 2),
      u 0 - u 2, u 0 + u 1, u 1 + u 2]
    refine ⟨l k, fun i => ?_⟩
    simp only [detDir_apply] at h₀₁ h₀₂ h₁₂
    fin_cases k <;> fin_cases i <;> simp [l, u, signs] <;> linarith
  have cover (l : L2) : ∃ k, ∀ i, if signs k i then 0 ≤ l (e i) else l (e i) ≤ 0 := by
    have hu : (σ * detDir (e 0) (e 2)) • e 1 =
        (σ * detDir (e 1) (e 2)) • e 0 + (σ * detDir (e 0) (e 1)) • e 2 := by
      ext <;> simp <;> ring
    have hv := congrArg l hu
    simp only [map_add, map_smul, smul_eq_mul] at hv
    rcases le_total (l (e 0)) 0 with h₀ | h₀ <;> rcases le_total (l (e 2)) 0 with h₂ | h₂
    · have h₁ := nonpos_of_mul_nonpos_right
        (hv.le.trans (add_nonpos (mul_nonpos_of_nonneg_of_nonpos h₁₂.le h₀)
          (mul_nonpos_of_nonneg_of_nonpos h₀₁.le h₂))) h₀₂
      exact ⟨0, by intro i; fin_cases i <;> simp [signs, h₀, h₁, h₂]⟩
    · rcases le_total (l (e 1)) 0 with h₁ | h₁
      · exact ⟨5, by intro i; fin_cases i <;> simp [signs] <;> linarith⟩
      · exact ⟨4, by intro i; fin_cases i <;> simp [signs] <;> linarith⟩
    · rcases le_total (l (e 1)) 0 with h₁ | h₁
      · exact ⟨1, by intro i; fin_cases i <;> simp [signs] <;> linarith⟩
      · exact ⟨2, by intro i; fin_cases i <;> simp [signs] <;> linarith⟩
    · have h₁ := nonneg_of_mul_nonneg_right
        ((add_nonneg (mul_nonneg h₁₂.le h₀) (mul_nonneg h₀₁.le h₂)).trans_eq hv.symm) h₀₂
      exact ⟨3, by intro i; fin_cases i <;> simp [signs, h₀, h₁, h₂]⟩
  have hc := Bars.count inj strict cover
  simpa [Polygon] using hc

private theorem hexagon_count :
    Polygon 6 (zonogon (fun _ : Fin 3 => 1 / 3) ![0, 1, 3]) := by
  let e (i : Fin 3) : P2 := (1 / 3 : ℝ) • (![0, 1, 3] i, 1)
  have he : zonogon (fun _ : Fin 3 => 1 / 3) ![0, 1, 3] = ∑ i, bar (e i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold e
    rw [bar_scale, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
  rw [he]
  apply three_bars e (-1) <;> norm_num [e]

/-- The hexagon (E + RE + R³E)/3 at the marked point of Figure 4. -/
theorem hexagon_example :
    let K := zonogon (fun _ : Fin 3 => 1 / 3) ![0, 1, 3]
    Polygon 6 K ∧ ht K = 1 ∧ area K = 2 / 3 ∧ mixed K - area K = 1 / 6 ∧
      breadth K xAxis = 4 / 3 ∧ breadth (shear K) xAxis = 7 / 3 := by
  let t : Fin 3 → ℝ := ![0, 1, 3]
  let w (_ : Fin 3) : ℝ := 1 / 3
  have hw : Law w := ⟨fun _ => by norm_num [w], by norm_num [w, Fin.sum_univ_three]⟩
  have ha := hw.area_zonogon t
  have hm := hw.mixed_zonogon t
  norm_num [energy, spacing, collision, tent, Fin.sum_univ_three, w, t] at ha hm
  refine ⟨hexagon_count, hw.ht_zonogon t, by linarith, by linarith, ?_, ?_⟩
  · rw [zonogon, breadth_sum]
    simp_rw [breadth_smul _ _ (by norm_num : (0 : ℝ) ≤ 1 / 3), breadth_bar]
    norm_num [Fin.sum_univ_three]
  · rw [shear_zonogon, zonogon, breadth_sum]
    simp_rw [breadth_smul _ _ (by norm_num : (0 : ℝ) ≤ 1 / 3), breadth_bar]
    norm_num [Fin.sum_univ_three]

end Papers.HeineShephard.Arithmetic.Forcing
end
