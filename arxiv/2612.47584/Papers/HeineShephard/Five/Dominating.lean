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

public import Papers.HeineShephard.Five.Levels

/-!
# Dominating polytopes and the intersection of the comparison levels

The same estimate applies to the actual widths and to widths rounded up
to multiples of 1/(2n). The first choice gives Proposition 5.2, the second
gives the outer covering by finitely many polytopes in §5.4.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Comparison

open VolumePolynomials CoeffSpace Approximation Filter
open scoped Pointwise Topology

variable {n d s : ℕ} {K : Fin n → Body d} {c : Coefficients n d}

theorem evaluate_constant (c : Coefficients n d) (r : ℝ) :
    evaluate c (fun _ => r) = (∑ i, c i) * r ^ d := by
  rw [evaluate, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.prod_pow_eq_pow_sum, α.property]

/-- The factor m measures the loss in rounding the widths. -/
theorem Witness.round {hs : 0 < s} (h : Witness (gridFan d hs) K c)
    (r : Fin n → ℝ) (hr : ∀ i, widthSum (K i) ≤ r i)
    {m : ℝ} (hm : 0 ≤ m) (hsum : ∑ i, r i ≤ m * widthSum (∑ i, K i)) :
    ∃ B : Fin n → GridHull d s,
      let P := fun i => r i • (B i).body
      (∀ i, K i ≤ P i) ∧ (∀ i, P i ≤ K i + (r i / s) • coordinateCube d) ∧
        c ≤ coefficientMap P ∧ bodyVolume (∑ i, P i) ≤ (1 + m * 4 * (d : ℝ)^2 / s)^d := by
  have hr' (i) := (widthSum_nonneg _).trans (hr i)
  choose B hlo hhi using fun i => GridHull.outer hs (h.zero i) (hr' i)
    ((le_widthSum_cube (h.zero i)).trans (cube_mono (widthSum_nonneg _) (hr i)))
  let P (i) := r i • (B i).body
  have ht (i) : (gridFan d hs).IsTest (P i) := ((B i).test hs).smul (hr' i)
  refine ⟨B, hlo, hhi, h.comparison.majorizes ht hlo, ?_⟩
  let S := ∑ i, K i
  let δ := m * 4 * (d : ℝ)^2 / s
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have he : (∑ i, (r i / s) • coordinateCube d) ≤ δ • S := by
    rw [sum_smul_one_body _ _ _ (fun i _ => div_nonneg (hr' i) (Nat.cast_nonneg _)),
      ← Finset.sum_div]
    calc
      _ ≤ (m * widthSum S / s) • coordinateCube d :=
        cube_mono (div_nonneg (Finset.sum_nonneg fun i _ => hr' i) (Nat.cast_nonneg _))
          (div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _))
      _ = (m / s) • (widthSum S • coordinateCube d) := by
        rw [smul_smul, div_mul_eq_mul_div]
      _ ≤ (m / s) • ((4 * (d : ℝ)^2) • S) := by
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨x, h.inner hx, rfl⟩
      _ = _ := by rw [smul_smul, div_mul_eq_mul_div, ← mul_assoc]
  have hi : (∑ i, P i) ≤ weightedSum K (fun _ => 1 + δ) := by
    have hu := sum_body_mono hhi
    rw [Finset.sum_add_distrib] at hu
    apply hu.trans
    rw [weightedSum, ← Finset.smul_sum, body_add_smul _ zero_le_one hδ, one_smul]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact ⟨x, hx, y, he hy, rfl⟩
  have ht' : (gridFan d hs).IsTest (∑ i, P i) := by
    simpa only [weightedSum_one] using Fan.IsTest.weighted ht (fun _ => zero_le_one)
  have hc := h.comparison.lower (fun _ => add_nonneg zero_le_one hδ) ht' hi
  rwa [evaluate_constant, h.simplex.2, one_mul] at hc

/-- The test polytopes of Proposition 5.2 with the sharper, unrounded bound. -/
theorem dominating_tests {hs : 0 < s} (hc : c ∈ level n d hs) :
    ∃ P : Fin n → Body d, (∀ i, (gridFan d hs).IsTest (P i)) ∧
      c ≤ coefficientMap P ∧ bodyVolume (∑ i, P i) ≤ (1 + 4 * (d : ℝ)^2 / s)^d := by
  obtain ⟨K, h⟩ := hc
  obtain ⟨B, _, _, hm, hB⟩ := h.round (fun i => widthSum (K i)) (fun _ => le_rfl)
    zero_le_one (by rw [one_mul, widthSum_sum])
  rw [one_mul] at hB
  exact ⟨_, fun i => ((B i).test hs).smul (widthSum_nonneg (K i)), hm, hB⟩

private theorem inv_pow_estimate {r : ℝ} (hr : 1 ≤ r) (d : ℕ) :
    1 - (r ^ d)⁻¹ ≤ d * (r - 1) := by
  have hp := one_pos.trans_le hr
  have hi : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr
  induction d with
  | zero => simp
  | succ d ih =>
    have he : 1 - r⁻¹ ≤ r - 1 := by
      have hh := mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hr)
      rwa [sub_mul, one_mul, mul_one, mul_inv_cancel₀ hp.ne'] at hh
    have hu := mul_le_of_le_one_left (sub_nonneg.mpr hi)
      (inv_le_one_of_one_le₀ (one_le_pow₀ hr (n := d)))
    rw [pow_succ, mul_inv, Nat.cast_succ]
    linarith

/-- Equation (5.5) from coefficientwise domination. -/
theorem normalize_majorant (hd : 0 < d) (hc : InSimplex c)
    {g : Coefficients n d} (hg : g ∈ VolumeLocus n d) (hle : c ≤ g)
    {r : ℝ} (hr : 1 ≤ r) (hv : (∑ i, g i) ≤ r ^ d) :
    let b := (∑ i, g i)⁻¹ • g
    b ∈ Normalized n d ∧ gap c b ≤ 2 * (1 - (r ^ d)⁻¹) ∧
      2 * (1 - (r ^ d)⁻¹) ≤ 2 * d * (r - 1) := by
  let S := ∑ i, g i
  have hs : 1 ≤ S := hc.2.symm.trans_le (Finset.sum_le_sum fun i _ => hle i)
  have hp := one_pos.trans_le hs
  have hi := inv_le_one_of_one_le₀ hs
  let b := S⁻¹ • g
  have hb : b ∈ Normalized n d := (normalize_iff hd hp).mp hg
  refine ⟨hb, ?_, by nlinarith only [inv_pow_estimate hr d]⟩
  calc
    gap c b ≤ ∑ i, ((c i - S⁻¹ * c i) + (b i - S⁻¹ * c i)) := by
      refine Finset.sum_le_sum fun i _ => abs_sub_le_iff.mpr ?_
      have hl := mul_le_of_le_one_left (hc.1 i) hi
      have hu : S⁻¹ * c i ≤ b i := mul_le_mul_of_nonneg_left (hle i) (inv_nonneg.mpr hp.le)
      constructor <;> linarith
    _ = 2 * (1 - S⁻¹) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hc.2, hb.2]
      ring
    _ ≤ _ := by gcongr

theorem near_majorant (hd : 0 < d) (hc : InSimplex c)
    {P : Fin n → Body d} (hm : c ≤ coefficientMap P)
    {r : ℝ} (hr : 1 ≤ r) (hv : bodyVolume (∑ i, P i) ≤ r ^ d) :
    Near c (2 * d * (r - 1)) := by
  rw [← (coefficientMap_realizes P).sum_coefficients] at hv
  obtain ⟨hb, h₁, h₂⟩ := normalize_majorant hd hc ⟨P, coefficientMap_realizes P⟩ hm hr hv
  exact ⟨_, hb, h₁.trans h₂⟩

theorem level_near (hd : 0 < d) {hs : 0 < s} (hc : c ∈ level n d hs) :
    Near c (8 * (d : ℝ)^3 / s) := by
  obtain ⟨_, _, hm, hv⟩ := dominating_tests hc
  obtain ⟨_, h⟩ := hc
  apply (near_majorant hd h.simplex hm (le_add_of_nonneg_right (by positivity)) hv).mono
  exact le_of_eq (by ring)

theorem level_intersection (n : ℕ) (hd : 0 < d) :
    (⋂ s : ℕ, ⋂ hs : 0 < s, level n d hs) = Normalized n d := by
  ext c
  simp only [Set.mem_iInter]
  refine ⟨fun h => mem_of_eventually_near hd (L := 8 * (d : ℝ)^3)
    (Eventually.of_forall fun k => ?_), fun h _ hs => normalized_subset_level hd hs h⟩
  simpa only [eps_eq, Nat.cast_succ, mul_one_div] using level_near hd (h (k + 1) (Nat.succ_pos k))

/-- Proposition 5.2 for the normal fans cut out by integer vectors. -/
theorem proposition_5_2 (n : ℕ) (hd : 0 < d) :
    (∀ s t (hs : 0 < s) (ht : 0 < t), s ≤ t → level n d ht ⊆ level n d hs) ∧
    (∀ s (hs : 0 < s), IsCompact (level n d hs)) ∧
    (⋂ s : ℕ, ⋂ hs : 0 < s, level n d hs) = Normalized n d ∧
    ∀ s (hs : 0 < s), ∀ c ∈ level n d hs, ∃ P : Fin n → Body d,
      (∀ i, (gridFan d hs).IsTest (P i)) ∧ c ≤ coefficientMap P ∧
      bodyVolume (∑ i, P i) ≤ (1 + 4 * (d : ℝ)^2 / s)^d :=
  ⟨fun _ _ => level_antitone, fun _ => level_compact n hd,
    level_intersection n hd, fun _ _ _ => dominating_tests⟩

end Papers.HeineShephard.Comparison

end
