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

public import Papers.HeineShephard.Four.CutCubic

/-!
# Finite witnesses for the lower bound in Theorem 4.1

The number of sloping edges is fixed by (4.7). All bounds in this file
hold for every `0 < ε ≤ 1/16` and every aspect ratio `R > 1`.
-/

namespace Papers.HeineShephard

@[expose] public section

noncomputable section

open Set MeasureTheory Module
open scoped Pointwise

namespace VolumePolynomials.SectionFour

open Filter PlanarInteraction PlanarExtrusion PlanarCorner PlanarEdges OAI.Paper092
open scoped Topology

/-- The length of the geometric progression in (4.7). -/
def cutLength (ε : ℝ) : ℕ := ⌊Real.log (1 / ε) / Real.log 4⌋₊

variable {ε m R : ℝ}

theorem length_bounds (he : 0 < ε) (hs : ε ≤ 1 / 16) :
    2 ≤ cutLength ε ∧ ε * 4 ^ cutLength ε ≤ 1 ∧
      Real.log (1 / ε) ≤ 2 * cutLength ε * Real.log 4 := by
  have hp := Real.log_pos (by norm_num : (1 : ℝ) < 4)
  have hlo : (4 : ℝ)^2 ≤ 1 / ε := by
    rw [le_div_iff₀ he]
    linarith
  have h := Real.log_le_log (by norm_num) hlo
  rw [Real.log_pow] at h
  have hratio := (le_div_iff₀ hp).mpr h
  have hl : 2 ≤ cutLength ε := Nat.le_floor hratio
  have hl' : 2 ≤ (cutLength ε : ℝ) := by exact_mod_cast hl
  have ht : 0 ≤ Real.log (1 / ε) / Real.log 4 := by
    exact (Nat.cast_nonneg _).trans hratio
  have h₁ := (le_div_iff₀ hp).mp (Nat.floor_le ht)
  have h₂ := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (Real.log (1 / ε) / Real.log 4))
  refine ⟨hl, ?_, ?_⟩
  · rw [mul_comm, ← le_div_iff₀ he, ← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_pow]
    exact h₁
  · refine h₂.le.trans (mul_le_mul_of_nonneg_right ?_ hp.le)
    change (cutLength ε : ℝ) + 1 ≤ _
    linarith

/-- The normalization tends to one, with error at most the allowed loss. -/
theorem tendsto_retained (hR : 1 < R) (hm : 1 ≤ m) :
    Tendsto (fun ε => retained (cutLength ε) R (amplitudeSq (cutLength ε) ε m) m)
      (𝓝[>] 0) (𝓝 1) := by
  have h₁ : Tendsto (fun ε : ℝ => 1 - ε) (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
  have he : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      1 - ε ≤ retained (cutLength ε) R (amplitudeSq (cutLength ε) ε m) m ∧
      retained (cutLength ε) R (amplitudeSq (cutLength ε) ε m) m ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))]
      with ε hε hsmall
    obtain ⟨hn, hs, _⟩ := length_bounds hε (le_of_lt hsmall)
    exact retained_bounds hn hR hm hε hs
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ tendsto_const_nhds
    (he.mono fun _ h => h.1) (he.mono fun _ h => h.2)

/-- A single constant works for both the polygonal and zonoid examples. -/
def lowerConstant : ℝ := 1 / (192 * Real.log 4)

theorem lowerConstant_pos : 0 < lowerConstant := by
  exact one_div_pos.mpr (mul_pos (by norm_num) (Real.log_pos (by norm_num)))

theorem geometric_witness (hR : 1 < R) (he : 0 < ε) (hs : ε ≤ 1 / 16)
    (symm : Bool) :
    let n := cutLength ε
    let m := copies symm
    let q := amplitudeSq n ε m
    let a := Real.sqrt q
    let c := cutScale R q
    1 - ε ≤ cutCoefficient n R q m ∧
    lowerConstant * ε ^ 2 * Real.log (1 / ε) ≤ cutGain n R q m ∧
    ∃ (A B : ConvexBody Plane) (r : ℝ), 0 < r ∧
      Realizes (fun i => r • cubicTuple A B B i) (cutFamily n R q m) ∧
      (symm = false → Cut A (merged n c) ∧ Cut B (progression n a)) ∧
      (symm = true → A.IsZonotope ∧ B.IsZonotope ∧
        ZonoidRealizable (cutFamily n R q m)) := by
  intro n m q a c
  obtain ⟨hn, hsmall, hlog⟩ := length_bounds he hs
  have hm : 1 ≤ m ∧ m ≤ 2 := by cases symm <;> norm_num [m, copies]
  have hq : 0 < q := amplitude_pos hn he hm.1
  have ha : 0 < a := Real.sqrt_pos.mpr hq
  have heq : a ^ 2 = q := Real.sq_sqrt hq.le
  have hc : 0 < c := (by positivity : 0 < q / 2).trans_le (scale_bounds hR hq).1
  have hc' : c ≤ a ^ 2 := heq.symm ▸ (scale_bounds hR hq).2
  have hfit : 2 * a * 2 ^ n ≤ 1 := fits_of_amplitude hn hm.1 he hsmall
  obtain ⟨ht, hb, hw⟩ := cut_estimates hn hR hm.1 hm.2 he (by linarith) hsmall
  refine ⟨hb, le_trans ?_ hw, ?_⟩
  · have hp := Real.log_pos (by norm_num : (1 : ℝ) < 4)
    unfold lowerConstant
    field_simp
    linarith
  · cases symm
    · obtain ⟨A, B, hA, hB, hd⟩ := one_cut hR ha hc hc' hfit
      obtain ⟨r, hr, hreal⟩ := hd.dilation hR heq ht
      exact ⟨A, B, r, hr, hreal, fun _ => ⟨hA, hB⟩, by simp⟩
    · obtain ⟨A, B, _, _, hd, hz, hz'⟩ := two_cuts hR ha hc hc' hfit
      obtain ⟨r, hr, hreal⟩ := hd.dilation hR heq ht
      exact ⟨A, B, r, hr, hreal, by simp, fun _ => ⟨hz.2, hz'.2,
        hd.zonoids hR heq ht hz.1 hz'.1⟩⟩

end VolumePolynomials.SectionFour

end

end

end Papers.HeineShephard
