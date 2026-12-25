module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Explicit Density Bounds for a Single-Source Sandpile on the Infinite
Percolation Cluster", Hexagon 2612.02621v1 (2026),
https://hexagonmath.org/2612.02621v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/sandpile-density/tree/13010f88ea0f0efa326730246503d5b718a3c29c
-/

public import Papers.sandpile_density.PortClusterDelete
public import Papers.sandpile_density.PortClusterSquares
public import Papers.sandpile_density.PortClusterMeans
public import Papers.sandpile_density.PortShellTranslation

/-!
# Averaging the cycle deletion bound

Every site has the same chance of percolating. Give each site the value of its
open degree if it percolates and zero otherwise. The expected value is
`2 θ m`. We integrate the counting inequality before taking a limit in the
size of the box.
-/

namespace Papers.sandpile_density

@[expose] public section

namespace Sandpile.ClusterExpansion

open MeasureTheory Sandpile.Density

variable {d : ℕ}

open scoped Classical in
private theorem origin_reach_measurable (d : ℕ) :
    MeasurableSet (Shell.infiniteReach Shell.opens Set.univ (0 : Site d)) := by
  rw [← readShell_infinite]
  exact (measurableSet_infClusterEvent d).preimage (readShell d).measurable

open scoped Classical in
private theorem reach_translate_origin (x : Site d) :
    (Shell.configTranslate (-x)) ⁻¹' Shell.infiniteReach Shell.opens Set.univ (0 : Site d) =
      Shell.infiniteReach Shell.opens Set.univ x := by
  ext ω
  simpa only [Set.mem_preimage, Finset.image_empty, Finset.coe_empty, Set.compl_empty,
    add_neg_cancel] using Shell.infiniteReach_translate (-x) x ∅ ω

open scoped Classical in
private theorem reach_at_site (p : unitInterval) (x : Site d) :
    MeasurableSet (Shell.infiniteReach Shell.opens Set.univ x) ∧
    (Shell.iidBonds (Shell.Bond d) p).real (Shell.infiniteReach Shell.opens Set.univ x) =
      theta d p := by
  rw [← reach_translate_origin]
  have hm := Shell.configTranslate_preserving (-x) p
  refine ⟨(origin_reach_measurable d).preimage hm.measurable, ?_⟩
  rw [theta_eq_escape d p, Shell.escape, Set.compl_empty, measureReal_def, measureReal_def,
    hm.measure_preimage (origin_reach_measurable d).nullMeasurableSet]

open scoped Classical in
private theorem integrable_shellDegree (p : unitInterval) (d : ℕ) :
    Integrable shellDegree (Shell.iidBonds (Shell.Bond d) p) := by
  have he : (shellDegree (d := d)) = degZeroR ∘ readShell d :=
    funext fun ω => (readShell_degree ω).symm
  rw [he]
  apply (readShell_preserving d p).integrable_comp_of_integrable
  unfold degZeroR
  refine integrable_finsetSum _ fun e _ => ?_
  have h : (fun ω : Config d => if ω e then (1 : ℝ) else 0) =
      {ω : Config d | ω e = true}.indicator (fun _ => (1 : ℝ)) := by
    funext ω
    by_cases h : ω e = true <;> simp [Set.indicator, h]
  rw [h]
  exact (integrable_const (1 : ℝ)).indicator (Shell.measurable_opens e)

open scoped Classical in
private noncomputable def percolatingDegree (x : Site d) (ω : Shell.Bond d → Bool) : ℝ :=
  if ω ∈ Shell.infiniteReach Shell.opens Set.univ x then
    ({e : Shell.Bond d | x ∈ e.val ∧ ω e = true}.ncard : ℝ)
  else 0

open scoped Classical in
private theorem percolatingDegree_eq (x : Site d) :
    percolatingDegree x =
      (Shell.infiniteReach Shell.opens Set.univ (0 : Site d)).indicator shellDegree ∘
        Shell.configTranslate (-x) := by
  funext ω
  have he : {e : Shell.Bond d | x ∈ e.val ∧ ω e = true} =
      Shell.bondTranslate x '' {e : Shell.Bond d |
        (0 : Site d) ∈ e.val ∧ Shell.configTranslate (-x) ω e = true} := by
    ext e
    obtain ⟨b, rfl⟩ := (Shell.bondTranslate_bijective x).surjective e
    simp only [Set.mem_image, (Shell.bondTranslate_bijective x).injective.eq_iff, exists_eq_right]
    have hb := Shell.bondTranslate_mem x 0 b
    rw [zero_add] at hb
    simp only [Set.mem_ofPred, hb, Shell.configTranslate, Function.comp_apply, neg_neg]
  have hr : Shell.configTranslate (-x) ω ∈
      Shell.infiniteReach Shell.opens Set.univ (0 : Site d) ↔
      ω ∈ Shell.infiniteReach Shell.opens Set.univ x :=
    Set.ext_iff.mp (reach_translate_origin x) ω
  simp only [percolatingDegree, he, Set.ncard_image_of_injective _
    (Shell.bondTranslate_bijective x).injective, Function.comp_apply, Set.indicator_apply,
    hr, shellDegree]

open scoped Classical in
private theorem percolatingDegree_integral (p : unitInterval) (ht : 0 < theta d p) (x : Site d) :
    Integrable (percolatingDegree x) (Shell.iidBonds (Shell.Bond d) p) ∧
      (∫ ω, percolatingDegree x ω ∂Shell.iidBonds (Shell.Bond d) p) =
        2 * meanHalfDeg d p * theta d p := by
  let e : (Shell.Bond d → Bool) ≃ᵐ (Shell.Bond d → Bool) :=
    { toFun := Shell.configTranslate (-x)
      invFun := Shell.configTranslate x
      left_inv := fun ω => by simpa using Shell.configTranslate_cancel (-x) ω
      right_inv := Shell.configTranslate_cancel x
      measurable_toFun := (Shell.configTranslate_preserving (-x) p).measurable
      measurable_invFun := (Shell.configTranslate_preserving x p).measurable }
  have hm := Shell.configTranslate_preserving (-x) p
  have hi := (integrable_shellDegree p d).indicator (origin_reach_measurable d)
  rw [percolatingDegree_eq]
  refine ⟨hm.integrable_comp_of_integrable hi, ?_⟩
  simp only [Function.comp_apply]
  rw [hm.integral_comp e.measurableEmbedding _, integral_indicator (origin_reach_measurable d),
    meanHalfDeg_eq_shell, shellMeanHalfDeg, ← theta_eq_escape]
  field_simp

open scoped Classical in
private noncomputable def eventCount {ι : Type} (F : Finset ι)
    (A : ι → Set (Shell.Bond d → Bool)) (ω : Shell.Bond d → Bool) : ℝ :=
  ((F.filter (fun a => ω ∈ A a)).card : ℝ)

open scoped Classical in
private theorem eventCount_integral {ι : Type} (p : unitInterval) (F : Finset ι)
    (A : ι → Set (Shell.Bond d → Bool)) (hm : ∀ a, MeasurableSet (A a)) :
    Integrable (eventCount F A) (Shell.iidBonds (Shell.Bond d) p) ∧
    (∫ ω, eventCount F A ω ∂Shell.iidBonds (Shell.Bond d) p) =
      ∑ a ∈ F, (Shell.iidBonds (Shell.Bond d) p).real (A a) := by
  have he : eventCount F A = fun ω => ∑ a ∈ F, (A a).indicator (fun _ => (1 : ℝ)) ω := by
    funext ω
    simp only [eventCount, Set.indicator_apply, Finset.sum_boole]
  have hi (a : ι) : Integrable ((A a).indicator (fun _ => (1 : ℝ)))
      (Shell.iidBonds (Shell.Bond d) p) := (integrable_const _).indicator (hm a)
  rw [he]
  refine ⟨integrable_finsetSum _ (fun a _ => hi a), ?_⟩
  rw [integral_finsetSum _ (fun a _ => hi a)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_indicator (hm a), setIntegral_const, smul_eq_mul, mul_one]

open scoped Classical in
/-- Integrate a pointwise count of percolating sites and qualifying events.
Only a common lower bound on the event probabilities is needed. -/
private theorem count_expectation {ι : Type} (p : unitInterval) (ht : 0 < theta d p)
    (W U : Finset (Site d)) (F : Finset ι) (A : ι → Set (Shell.Bond d → Bool)) (b : ℝ)
    (hm : ∀ a, MeasurableSet (A a))
    (hl : ∀ a ∈ F, b ≤ (Shell.iidBonds (Shell.Bond d) p).real (A a))
    (hc : ∀ ω : Shell.Bond d → Bool, 2 * ((W.filter (fun x =>
      ω ∈ Shell.infiniteReach Shell.opens Set.univ x)).card +
      (F.filter (fun a => ω ∈ A a)).card) ≤
      ∑ y ∈ U, if ω ∈ Shell.infiniteReach Shell.opens Set.univ y then
        {e : Shell.Bond d | y ∈ e.val ∧ ω e = true}.ncard else 0) :
    (W.card : ℝ) * theta d p + F.card * b ≤ U.card * meanHalfDeg d p * theta d p := by
  have hw := eventCount_integral p W (Shell.infiniteReach Shell.opens Set.univ)
    (fun x => (reach_at_site p x).1)
  have ha := eventCount_integral p F A hm
  have hu (x : Site d) (_ : x ∈ U) :
      Integrable (percolatingDegree x) (Shell.iidBonds (Shell.Bond d) p) :=
    (percolatingDegree_integral p ht x).1
  have hi := integral_mono ((hw.1.add ha.1).const_mul 2) (integrable_finsetSum _ hu) (by
    intro ω
    change 2 * (eventCount W _ ω + eventCount F A ω) ≤ ∑ y ∈ U, percolatingDegree y ω
    have h := (Nat.cast_le (α := ℝ)).mpr (hc ω)
    simpa only [eventCount, percolatingDegree, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add,
      Nat.cast_sum, apply_ite Nat.cast, Nat.cast_zero] using h)
  rw [integral_const_mul] at hi
  simp only [Pi.add_apply] at hi
  rw [integral_add hw.1 ha.1, hw.2, ha.2, integral_finsetSum _ hu] at hi
  simp_rw [fun x => (reach_at_site p x).2, fun x => (percolatingDegree_integral p ht x).2] at hi
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul] at hi
  have hb : (F.card : ℝ) * b ≤ ∑ a ∈ F, (Shell.iidBonds (Shell.Bond d) p).real (A a) := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hl
  linarith

open scoped Classical in
/-- Finite-volume estimate for the mean degree. The larger set includes
the first neighbours of `W` and every far corner of a square counted in `W`. -/
theorem cycleExpectation_bound (hd : 2 ≤ d) (p : unitInterval) (hp : 0 < (p : ℝ))
    (ht : 0 < theta d p) (i : Fin d) (W U : Finset (Site d))
    (hWU : W ⊆ U) (hstep : ∀ x ∈ W, ∀ s : Step d, stepSite x s ∈ U)
    (hcorner : ∀ x ∈ W, ∀ j, j ≠ i → x + unitVec i + unitVec j ∈ U) :
    (W.card : ℝ) * (1 + ((d : ℝ) - 1) * (1 - (1 - 1 / 4) * (1 - (p : ℝ)) ^ (2*d))⁻¹ *
      (p : ℝ)^4) * theta d p ≤ (U.card : ℝ) * meanHalfDeg d p * theta d p := by
  let F := W ×ˢ (Finset.univ.erase i)
  let A (a : Site d × Fin d) := cycleSquare a.1 i a.2
  let b := (p : ℝ)^4 * theta d p * (1 - (1 - 1 / 4) * (1 - (p : ℝ)) ^ (2*d))⁻¹
  have hm (a : Site d × Fin d) : MeasurableSet (A a) :=
    cycleSquare_measurable a.1 i a.2
  have hl (a : Site d × Fin d) (ha : a ∈ F) :
      b ≤ (Shell.iidBonds (Shell.Bond d) p).real (A a) :=
    cycleSquare_lower p hp a.1 (Finset.ne_of_mem_erase (Finset.mem_product.mp ha).2).symm
  have h := count_expectation p ht W U F A b hm hl
    (fun ω => cycleDeletion_bound i W U ω hWU hstep hcorner)
  apply le_of_eq_of_le _ h
  rw [show F.card = W.card * (d - 1) by
        unfold F
        rw [Finset.card_product,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin],
      Nat.cast_mul, Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one]
  unfold b
  ring

end Sandpile.ClusterExpansion

end

end Papers.sandpile_density
