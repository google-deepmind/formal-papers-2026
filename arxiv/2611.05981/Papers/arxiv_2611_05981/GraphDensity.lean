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

public import Papers.arxiv_2611_05981.GraphUniform

/-!
# Two-parameter density limits and the cavity size shifts
-/

namespace Papers.arxiv_2611_05981.GraphLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary

open Filter
open scoped Topology

variable {α : ℝ} {A : Type} {l : Filter A} {n m : A → ℕ}

/-- An index is an excess number of variables over the width, and a clause count. -/
abbrev Index := ℕ × ℕ

/-- Joint upper and lower limits over all sizes approaching the specified density. -/
@[expose] def density (α : ℝ) : Filter Index :=
  comap (fun i : Index ↦ (i.1, (i.2 : ℝ) / i.1)) (atTop ×ˢ 𝓝 α)

/-- Add sites to the ambient space. -/
@[expose] def more (j : ℕ) (i : Index) : Index := (i.1 + j, i.2)

/-- Remove sites and a fixed number of clauses. -/
@[expose] def fewer (j N : ℕ) (i : Index) : Index := (i.1 - j, i.2 - N)

theorem density_sites (α : ℝ) : Tendsto Prod.fst (density α) atTop := by
  have h := tendsto_fst.comp (tendsto_comap (f := fun i : Index ↦ (i.1, (i.2 : ℝ) / i.1))
    (x := atTop ×ˢ 𝓝 α))
  exact h

theorem density_ratio (α : ℝ) :
    Tendsto (fun i : Index ↦ (i.2 : ℝ) / i.1) (density α) (𝓝 α) :=
  tendsto_snd.comp tendsto_comap

theorem shift_numerator (hn : Tendsto n l atTop)
    (h : Tendsto (fun i ↦ (m i : ℝ) / n i) l (𝓝 α)) (N : ℕ) :
    Tendsto (fun i ↦ (↑(m i - N) : ℝ) / n i) l (𝓝 α) := by
  have hh := h.sub ((tendsto_const_nhds (x := (N : ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop.comp hn))
  rw [sub_zero] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hh h
  · intro i
    simp only [Function.comp_apply, ← sub_div]
    exact div_le_div_of_nonneg_right (by
      apply sub_le_iff_le_add.mpr
      exact_mod_cast (show m i ≤ m i - N + N by omega)) (by positivity)
  exact fun _ ↦ div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity)

theorem density_more (α : ℝ) (j : ℕ) : Tendsto (more j) (density α) (density α) := by
  apply tendsto_comap_iff.mpr
  refine ((tendsto_add_atTop_nat j).comp (density_sites α)).prodMk ?_
  have ht := (tendsto_const_nhds (x := (j : ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop.comp (density_sites α))
  have hh := (density_ratio α).div (ht.const_add 1) (by norm_num)
  rw [add_zero, div_one] at hh
  apply hh.congr'
  filter_upwards [(density_sites α).eventually (eventually_ge_atTop 1)] with i hi
  change 1 ≤ i.1 at hi
  change (i.2 : ℝ) / i.1 / (1 + j / i.1) = i.2 / (↑(i.1 + j) : ℝ)
  rw [Nat.cast_add]
  field_simp

theorem density_fewer (α : ℝ) (j N : ℕ) : Tendsto (fewer j N) (density α) (density α) := by
  apply tendsto_comap_iff.mpr
  refine ((tendsto_sub_atTop_nat j).comp (density_sites α)).prodMk ?_
  have ht := (tendsto_const_nhds (x := (j : ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop.comp (density_sites α))
  have hh := (shift_numerator (density_sites α) (density_ratio α) N).div
    (tendsto_const_nhds (x := (1 : ℝ)) |>.sub ht) (by norm_num)
  rw [sub_zero, div_one] at hh
  apply hh.congr'
  filter_upwards [(density_sites α).eventually (eventually_ge_atTop (j + 1))] with i hi
  change j + 1 ≤ i.1 at hi
  change (↑(i.2 - N) : ℝ) / i.1 / (1 - j / i.1) = ↑(i.2 - N) / (↑(i.1 - j) : ℝ)
  rw [Nat.cast_sub (show j ≤ i.1 by omega)]
  have hi' : 0 < (i.1 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj : (j : ℝ) < i.1 := by exact_mod_cast hi
  field_simp

theorem map_more (α : ℝ) (j : ℕ) : Filter.map (more j) (density α) = density α := by
  apply le_antisymm (density_more α j)
  have he : more j ∘ fewer j 0 =ᶠ[density α] id := by
    filter_upwards [(density_sites α).eventually (eventually_ge_atTop j)] with i hi
    simp [more, fewer, Nat.sub_add_cancel (show j ≤ i.1 from hi)]
  have ht := Filter.map_mono (show Filter.map (fewer j 0) (density α) ≤ density α from
    density_fewer α j 0) (m := more j)
  rwa [Filter.map_map, Filter.map_congr he, Filter.map_id] at ht

theorem floor_density (hα : 0 ≤ α) :
    Tendsto (fun n : ℕ ↦ (n, ⌊α * n⌋₊)) atTop (density α) := by
  apply tendsto_comap_iff.mpr
  refine tendsto_id.prodMk ?_
  have hh := (tendsto_const_nhds (x := α)).sub
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [sub_zero] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hh tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hp : 0 < (n : ℝ) := by exact_mod_cast hn
    change α - 1 / n ≤ (↑⌊α * n⌋₊ : ℝ) / n
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hp]
    exact (Nat.lt_floor_add_one _).le
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  exact (div_le_iff₀ hp).mpr (Nat.floor_le (mul_nonneg hα hp.le))

theorem density_live (hα : 0 ≤ α) : (density α).NeBot := (floor_density hα).neBot

/-- The actual variable count when the number of partners is `d`. -/
@[expose] def size (d n : ℕ) := d + 1 + n

theorem fits (d n : ℕ) : d + 1 ≤ size d n := Nat.le_add_right _ _

theorem positive (d n : ℕ) : 0 < size d n := (Nat.succ_pos d).trans_le (fits d n)

theorem size_limit (d : ℕ) (α : ℝ) :
    Tendsto (fun i : Index ↦ size d i.1) (density α) atTop :=
  tendsto_atTop_mono (fun _ ↦ Nat.le_add_left _ _) (density_sites α)

theorem actual_ratio (d : ℕ) (α : ℝ) :
    Tendsto (fun i : Index ↦ (i.2 : ℝ) / size d i.1) (density α) (𝓝 α) := by
  have hh := (density_ratio α).comp (density_more α (d + 1))
  simpa only [Function.comp_def, more, size, Nat.add_comm (d + 1)] using hh

end

end

end Papers.arxiv_2611_05981.GraphLaw
