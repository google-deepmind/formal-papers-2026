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

public import Papers.HeineShephard.VolumePolynomial.BodyNormalization
public import Papers.HeineShephard.VolumePolynomial.Foundation
public import Papers.HeineShephard.VolumePolynomial.RationalPolytopeRepresentation

namespace Papers.HeineShephard

@[expose] public section RationalBoxVolume

/-!
# Certified rational volume approximation

Closed rational halfspaces are tested on the extremal vertices of rational
grid boxes. The inner and outer counts are rational bounds on actual Lebesgue
volume. Their difference tends to zero, including for empty or degenerate
polytopes, because a convex set has null frontier. Searching the decidable
rational gap test therefore gives a terminating executable approximation.
-/

open Set Filter Metric MeasureTheory
open scoped BigOperators Topology

namespace VolumePolynomials.RationalElimination

namespace Inequality

/-- Rational evaluation of the linear form of the inequality. -/
def rationalValue {n : ℕ} (p : Inequality n) (x : Fin n → ℚ) : ℚ :=
  ∑ i, p.coefficient i * x i

theorem value_cast {n : ℕ} (p : Inequality n) (x : Fin n → ℚ) :
    p.value (fun i => (x i : ℝ)) = (p.rationalValue x : ℝ) := by
  simp [value, rationalValue]

theorem continuous_value {n : ℕ} (p : Inequality n) : Continuous p.value := by
  change Continuous (fun x : Fin n → ℝ => ∑ i, (p.coefficient i : ℝ) * x i)
  fun_prop

/-- Grid corner maximizing the linear form on the closed cell. -/
def upperCorner {n : ℕ} (p : Inequality n) (k : ℕ) (ν : Fin n → ℤ) : Fin n → ℚ :=
  fun i => if 0 ≤ p.coefficient i then ((ν i : ℚ) + 1) / (k + 1) else (ν i : ℚ) / (k + 1)

/-- Grid corner minimizing the linear form on the closed cell. -/
def lowerCorner {n : ℕ} (p : Inequality n) (k : ℕ) (ν : Fin n → ℤ) : Fin n → ℚ :=
  (negative p).upperCorner k ν

end Inequality

/-- Grid box of side length 1/(k+1) at the given integer index. -/
noncomputable abbrev cell {n : ℕ} (k : ℕ) (ν : Fin n → ℤ) : BoxIntegral.Box (Fin n) :=
  BoxIntegral.unitPartition.box (k + 1) ν

/-- Bounding box extending the coordinate radius R by one on each side. -/
noncomputable def ambientBox (n R : ℕ) : BoxIntegral.Box (Fin n) :=
  ⟨fun _ => -((R : ℝ) + 1), fun _ => (R : ℝ) + 1,
    fun _ => by linarith [Nat.cast_nonneg (α := ℝ) R]⟩

theorem ambientBox_integral (n R : ℕ) : BoxIntegral.hasIntegralVertices (ambientBox n R) := by
  exact ⟨fun _ => -((R : ℤ) + 1), fun _ => (R : ℤ) + 1,
    fun _ => by simp [ambientBox], fun _ => by simp [ambientBox]⟩

/-- The explicit finite integer index set; no real-set membership is computed. -/
def gridIndices (n R k : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset (fun _ => Finset.Ico (-((R : ℤ) + 1) * ((k : ℤ) + 1))
    (((R : ℤ) + 1) * ((k : ℤ) + 1)))

theorem mem_gridIndices_iff {n R k : ℕ} (ν : Fin n → ℤ) :
    ν ∈ gridIndices n R k ↔ cell k ν ≤ ambientBox n R := by
  have hk : 0 < (k : ℝ) + 1 := by positivity
  rw [gridIndices, Fintype.mem_piFinset, BoxIntegral.Box.le_iff_bounds]
  simp only [Finset.mem_Ico, Pi.le_def, ambientBox, cell,
    BoxIntegral.unitPartition.box_lower, BoxIntegral.unitPartition.box_upper, Nat.cast_add,
    Nat.cast_one]
  constructor
  · intro h
    constructor
    · intro i
      apply (le_div_iff₀ hk).mpr
      exact_mod_cast (h i).1
    · intro i
      apply (div_le_iff₀ hk).mpr
      exact_mod_cast (Int.add_one_le_iff.mpr (h i).2)
  · rintro ⟨hl, hu⟩ i
    constructor
    · exact_mod_cast (le_div_iff₀ hk).mp (hl i)
    · apply Int.add_one_le_iff.mp
      exact_mod_cast (div_le_iff₀ hk).mp (hu i)

theorem index_mem_gridIndices {n R k : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ ambientBox n R) :
    BoxIntegral.unitPartition.index (k + 1) x ∈ gridIndices n R k := by
  rw [mem_gridIndices_iff]
  exact BoxIntegral.unitPartition.mem_admissibleIndex_iff.mp
    (BoxIntegral.unitPartition.mem_admissibleIndex_of_mem_box (k + 1)
      (ambientBox_integral n R) hx)

theorem upperCorner_mem {n : ℕ} (p : Inequality n) (k : ℕ) (ν : Fin n → ℤ) :
    (fun i => (p.upperCorner k ν i : ℝ)) ∈ BoxIntegral.Box.Icc (cell k ν) := by
  have hk : 0 < (k : ℝ) + 1 := by positivity
  rw [BoxIntegral.Box.Icc_eq_pi]
  intro i _
  simp only [Inequality.upperCorner, cell, BoxIntegral.unitPartition.box_lower,
    BoxIntegral.unitPartition.box_upper, Set.mem_Icc, Nat.cast_add, Nat.cast_one]
  split_ifs <;> push_cast <;> constructor <;> first | rfl | gcongr; linarith

theorem lowerCorner_mem {n : ℕ} (p : Inequality n) (k : ℕ) (ν : Fin n → ℤ) :
    (fun i => (p.lowerCorner k ν i : ℝ)) ∈ BoxIntegral.Box.Icc (cell k ν) :=
  upperCorner_mem (negative p) k ν

theorem value_le_upperCorner {n : ℕ} (p : Inequality n) (k : ℕ) (ν : Fin n → ℤ)
    {x : Fin n → ℝ} (hx : x ∈ BoxIntegral.Box.Icc (cell k ν)) :
    p.value x ≤ (p.rationalValue (p.upperCorner k ν) : ℝ) := by
  rw [← p.value_cast]
  apply Finset.sum_le_sum
  intro i hi
  have hxi : (cell k ν).lower i ≤ x i ∧ x i ≤ (cell k ν).upper i :=
    ⟨hx.1 i, hx.2 i⟩
  by_cases ha : 0 ≤ p.coefficient i
  · have ha' : 0 ≤ (p.coefficient i : ℝ) := by exact_mod_cast ha
    simpa only [Inequality.upperCorner, ite_eq_left ha, Rat.cast_div, Rat.cast_add,
      Rat.cast_intCast, Rat.cast_natCast, Rat.cast_one, cell,
      BoxIntegral.unitPartition.box_upper, Nat.cast_add, Nat.cast_one] using
      mul_le_mul_of_nonneg_left hxi.2 ha'
  · have ha' : (p.coefficient i : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt (lt_of_not_ge ha))
    simpa only [Inequality.upperCorner, ite_eq_right ha, Rat.cast_div, Rat.cast_intCast,
      Rat.cast_natCast, Rat.cast_add, Rat.cast_one, cell,
      BoxIntegral.unitPartition.box_lower, Nat.cast_add, Nat.cast_one] using
      mul_le_mul_of_nonpos_left hxi.1 ha'

theorem lowerCorner_le_value {n : ℕ} (p : Inequality n) (k : ℕ) (ν : Fin n → ℤ)
    {x : Fin n → ℝ} (hx : x ∈ BoxIntegral.Box.Icc (cell k ν)) :
    (p.rationalValue (p.lowerCorner k ν) : ℝ) ≤ p.value x := by
  have h := value_le_upperCorner (negative p) k ν hx
  rw [← Inequality.value_cast, negative_value, negative_value] at h
  rw [← p.value_cast]
  exact neg_le_neg_iff.mp h

/-- Real points satisfying every rational inequality in the system. -/
def solutionSet {n : ℕ} (S : List (Inequality n)) : Set (Fin n → ℝ) :=
  {x | Satisfies S x}

theorem isClosed_solutionSet {n : ℕ} (S : List (Inequality n)) :
    IsClosed (solutionSet S) := by
  have heq : solutionSet S =
      ⋂ p : Inequality n, ⋂ (_ : p ∈ S), {x | p.value x ≤ (p.bound : ℝ)} := by
    ext x
    simp only [solutionSet, Set.mem_ofPred_eq, Satisfies, Inequality.Holds, Set.mem_iInter]
  rw [heq]
  exact isClosed_iInter fun p => isClosed_iInter fun _ : p ∈ S =>
    isClosed_le p.continuous_value (continuous_const : Continuous (fun _ : Fin n →
      ℝ => (p.bound : ℝ)))

theorem convex_solutionSet {n : ℕ} (S : List (Inequality n)) :
    Convex ℝ (solutionSet S) := by
  intro x hx y hy a b ha hb hab p hp
  have hpX := hx p hp
  have hpY := hy p hp
  have heq : p.value (a • x + b • y) = a * p.value x + b * p.value y := by
    simp only [Inequality.value, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring
  change p.value (a • x + b • y) ≤ (p.bound : ℝ)
  rw [heq]
  calc
    _ ≤ a * (p.bound : ℝ) + b * (p.bound : ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_left hpX ha) (mul_le_mul_of_nonneg_left hpY hb)
    _ = (p.bound : ℝ) := by rw [← add_mul, hab, one_mul]

/-- Every inequality holds at its maximizing corner of the cell. -/
def innerTest {n : ℕ} (S : List (Inequality n)) (k : ℕ) (ν : Fin n → ℤ) : Prop :=
  ∀ p ∈ S, p.rationalValue (p.upperCorner k ν) ≤ p.bound

/-- Every inequality holds at its minimizing corner of the cell. -/
def outerTest {n : ℕ} (S : List (Inequality n)) (k : ℕ) (ν : Fin n → ℤ) : Prop :=
  ∀ p ∈ S, p.rationalValue (p.lowerCorner k ν) ≤ p.bound

instance innerTestDecidable {n : ℕ} (S : List (Inequality n)) (k : ℕ) (ν : Fin n → ℤ) :
    Decidable (innerTest S k ν) := by unfold innerTest; infer_instance

instance outerTestDecidable {n : ℕ} (S : List (Inequality n)) (k : ℕ) (ν : Fin n → ℤ) :
    Decidable (outerTest S k ν) := by unfold outerTest; infer_instance

theorem innerTest_iff {n : ℕ} (S : List (Inequality n)) (k : ℕ) (ν : Fin n → ℤ) :
    innerTest S k ν ↔ BoxIntegral.Box.Icc (cell k ν) ⊆ solutionSet S := by
  constructor
  · intro h x hx p hp
    apply (value_le_upperCorner p k ν hx).trans
    exact_mod_cast h p hp
  · intro h p hp
    have hv := h (upperCorner_mem p k ν) p hp
    rw [Inequality.Holds, Inequality.value_cast] at hv
    exact_mod_cast hv

theorem outerTest_of_mem {n : ℕ} (S : List (Inequality n)) (k : ℕ) (ν : Fin n → ℤ)
    {x : Fin n → ℝ} (hx : x ∈ BoxIntegral.Box.Icc (cell k ν)) (hs : x ∈ solutionSet S) :
    outerTest S k ν := by
  intro p hp
  have h := (lowerCorner_le_value p k ν hx).trans (hs p hp)
  exact_mod_cast h

/-- Grid indices whose boxes pass the inner test. -/
def innerIndices {n : ℕ} (S : List (Inequality n)) (R k : ℕ) : Finset (Fin n → ℤ) :=
  (gridIndices n R k).filter (innerTest S k)

/-- Grid indices whose boxes pass the outer test. -/
def outerIndices {n : ℕ} (S : List (Inequality n)) (R k : ℕ) : Finset (Fin n → ℤ) :=
  (gridIndices n R k).filter (outerTest S k)

/-- Union of the grid cells indexed by the chosen finite set. -/
noncomputable def gridUnion {n : ℕ} (k : ℕ) (A : Finset (Fin n → ℤ)) : Set (Fin n → ℝ) :=
  ⋃ ν ∈ A, (cell k ν : Set (Fin n → ℝ))

theorem measurableSet_gridUnion {n : ℕ} (k : ℕ) (A : Finset (Fin n → ℤ)) :
    MeasurableSet (gridUnion k A) := by
  exact Finset.measurableSet_biUnion A (fun ν _ => (cell k ν).measurableSet_coe)

theorem mem_gridUnion_iff {n : ℕ} (k : ℕ) (A : Finset (Fin n → ℤ)) (x : Fin n → ℝ) :
    x ∈ gridUnion k A ↔ BoxIntegral.unitPartition.index (k + 1) x ∈ A := by
  simp only [gridUnion, Set.mem_iUnion]
  constructor
  · rintro ⟨ν, hν, hx⟩
    have heq := BoxIntegral.unitPartition.mem_box_iff_index.mp hx
    rw [heq]
    exact hν
  · intro h
    exact ⟨_, h, BoxIntegral.unitPartition.mem_box_iff_index.mpr rfl⟩

theorem gridUnion_subset_ambient {n R k : ℕ} {A : Finset (Fin n → ℤ)}
    (hA : A ⊆ gridIndices n R k) : gridUnion k A ⊆ ambientBox n R := by
  intro x hx
  simp only [gridUnion, Set.mem_iUnion] at hx
  obtain ⟨ν, hν, hx⟩ := hx
  exact (mem_gridIndices_iff ν).mp (hA hν) hx

theorem volume_gridUnion {n : ℕ} (k : ℕ) (A : Finset (Fin n → ℤ)) :
    volume.real (gridUnion k A) = (A.card : ℝ) / ((k : ℝ) + 1) ^ n := by
  rw [gridUnion, measureReal_biUnion_finset
    (h := fun ν _ ↦ (cell k ν).isBounded.measure_lt_top.ne)]
  · simp [measureReal_def, cell, BoxIntegral.unitPartition.volume_box,
      div_eq_mul_inv, ENNReal.toReal_add]
  · intro ν hν ν' hν' hne
    exact BoxIntegral.unitPartition.disjoint.mp hne
  · intro ν hν
    exact (cell k ν).measurableSet_coe

/-- Volume lower estimate obtained by counting the accepted inner boxes. -/
def lowerVolume {n : ℕ} (S : List (Inequality n)) (R k : ℕ) : ℚ :=
  ((innerIndices S R k).card : ℚ) / ((k : ℚ) + 1) ^ n

/-- Volume upper estimate obtained by counting the accepted outer boxes. -/
def upperVolume {n : ℕ} (S : List (Inequality n)) (R k : ℕ) : ℚ :=
  ((outerIndices S R k).card : ℚ) / ((k : ℚ) + 1) ^ n

theorem lowerVolume_eq {n : ℕ} (S : List (Inequality n)) (R k : ℕ) :
    (lowerVolume S R k : ℝ) = volume.real (gridUnion k (innerIndices S R k)) := by
  rw [volume_gridUnion]
  simp [lowerVolume]

theorem upperVolume_eq {n : ℕ} (S : List (Inequality n)) (R k : ℕ) :
    (upperVolume S R k : ℝ) = volume.real (gridUnion k (outerIndices S R k)) := by
  rw [volume_gridUnion]
  simp [upperVolume]

theorem innerUnion_subset {n : ℕ} (S : List (Inequality n)) (R k : ℕ) :
    gridUnion k (innerIndices S R k) ⊆ solutionSet S := by
  intro x hx
  simp only [gridUnion, Set.mem_iUnion] at hx
  obtain ⟨ν, hν, hx⟩ := hx
  exact (innerTest_iff S k ν).mp (Finset.mem_filter.mp hν).2
    (BoxIntegral.Box.coe_subset_Icc hx)

theorem subset_outerUnion {n : ℕ} (S : List (Inequality n)) (R k : ℕ)
    (hbound : solutionSet S ⊆ ambientBox n R) :
    solutionSet S ⊆ gridUnion k (outerIndices S R k) := by
  intro x hx
  rw [mem_gridUnion_iff]
  exact Finset.mem_filter.mpr ⟨index_mem_gridIndices (hbound hx),
    outerTest_of_mem S k _ (BoxIntegral.Box.coe_subset_Icc
      (BoxIntegral.unitPartition.mem_box_iff_index.mpr rfl)) hx⟩

theorem volume_bounds {n : ℕ} (S : List (Inequality n)) (R k : ℕ)
    (hbound : solutionSet S ⊆ ambientBox n R) :
    (lowerVolume S R k : ℝ) ≤ volume.real (solutionSet S) ∧
      volume.real (solutionSet S) ≤ (upperVolume S R k : ℝ) := by
  rw [lowerVolume_eq, upperVolume_eq]
  constructor
  · exact measureReal_mono (innerUnion_subset S R k)
      ((ambientBox n R).isBounded.subset hbound).measure_lt_top.ne
  · exact measureReal_mono (subset_outerUnion S R k hbound)
      ((ambientBox n R).isBounded.subset
        (gridUnion_subset_ambient (Finset.filter_subset _ _))).measure_lt_top.ne

theorem eventually_mem_innerUnion {n : ℕ} (S : List (Inequality n)) (R : ℕ)
    (hbound : solutionSet S ⊆ ambientBox n R) {x : Fin n → ℝ}
    (hx : x ∈ interior (solutionSet S)) :
    ∀ᶠ k in atTop, x ∈ gridUnion k (innerIndices S R k) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hevent := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
    (gt_mem_nhds hε)
  filter_upwards [hevent] with k hk
  rw [mem_gridUnion_iff]
  refine Finset.mem_filter.mpr ⟨index_mem_gridIndices (hbound (interior_subset hx)), ?_⟩
  rw [innerTest_iff]
  intro y hy
  apply interior_subset (hball ?_)
  apply (dist_le_diam_of_mem (BoxIntegral.Box.isBounded_Icc _) hy
    (BoxIntegral.Box.coe_subset_Icc
      (BoxIntegral.unitPartition.mem_box_iff_index.mpr rfl))).trans_lt
  exact (BoxIntegral.unitPartition.diam_boxIcc (k + 1) _).trans_lt (by simpa using hk)

theorem lowerCorner_index_tendsto {n : ℕ} (p : Inequality n) (x : Fin n → ℝ) :
    Tendsto (fun k => fun i =>
      (p.lowerCorner k (BoxIntegral.unitPartition.index (k + 1) x) i : ℝ)) atTop (𝓝 x) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hε))
  refine ⟨N, fun k hk => ?_⟩
  apply (dist_le_diam_of_mem (BoxIntegral.Box.isBounded_Icc _) (lowerCorner_mem p k _)
    (BoxIntegral.Box.coe_subset_Icc
      (BoxIntegral.unitPartition.mem_box_iff_index.mpr rfl))).trans_lt
  exact (BoxIntegral.unitPartition.diam_boxIcc (k + 1) _).trans_lt (by simpa using hN k hk)

theorem eventually_notMem_outerUnion {n : ℕ} (S : List (Inequality n)) (R : ℕ)
    {x : Fin n → ℝ} (hx : x ∉ solutionSet S) :
    ∀ᶠ k in atTop, x ∉ gridUnion k (outerIndices S R k) := by
  obtain ⟨p, hp, hpx⟩ : ∃ p ∈ S, (p.bound : ℝ) < p.value x := by
    simpa only [solutionSet, Set.mem_ofPred_eq, Satisfies, Inequality.Holds,
      not_forall, not_le, exists_prop] using hx
  have hevent := (p.continuous_value.tendsto x |>.comp (lowerCorner_index_tendsto p x)).eventually
    (lt_mem_nhds hpx)
  filter_upwards [hevent] with k hk hxk
  rw [mem_gridUnion_iff] at hxk
  have htest := (Finset.mem_filter.mp hxk).2 p hp
  dsimp only [Function.comp_def] at hk
  rw [Inequality.value_cast] at hk
  exact (not_lt_of_ge (by exact_mod_cast htest)) hk

theorem tendsto_volume_bounds {n : ℕ} (S : List (Inequality n)) (R : ℕ)
    (hbound : solutionSet S ⊆ ambientBox n R) :
    Tendsto (fun k => (lowerVolume S R k : ℝ)) atTop (𝓝 (volume.real (solutionSet S))) ∧
    Tendsto (fun k => (upperVolume S R k : ℝ)) atTop (𝓝 (volume.real (solutionSet S))) := by
  have hfinite : volume (solutionSet S) ≠ ⊤ :=
    ((ambientBox n R).isBounded.subset hbound).measure_lt_top.ne
  have hnull := (convex_solutionSet S).addHaar_frontier volume
  have hae : ∀ᵐ x ∂volume, x ∉ frontier (solutionSet S) :=
    measure_eq_zero_iff_ae_notMem.mp hnull
  have hinner : Tendsto (fun k => volume (gridUnion k (innerIndices S R k)))
      atTop (𝓝 (volume (solutionSet S))) := by
    apply tendsto_measure_of_ae_tendsto_indicator atTop (isClosed_solutionSet S).measurableSet
      (fun k => measurableSet_gridUnion k _) (ambientBox n R).measurableSet_coe
      (ambientBox n R).isBounded.measure_lt_top.ne
    · exact Eventually.of_forall (fun k => gridUnion_subset_ambient (Finset.filter_subset _ _))
    · filter_upwards [hae] with x hx
      by_cases hxS : x ∈ solutionSet S
      · have hxi := (mem_interior_iff_notMem_frontier hxS).mpr hx
        filter_upwards [eventually_mem_innerUnion S R hbound hxi] with k hk
        exact iff_of_true hk hxS
      · exact Eventually.of_forall (fun k => iff_of_false
          (fun h => hxS (innerUnion_subset S R k h)) hxS)
  have houter : Tendsto (fun k => volume (gridUnion k (outerIndices S R k)))
      atTop (𝓝 (volume (solutionSet S))) := by
    apply tendsto_measure_of_ae_tendsto_indicator atTop (isClosed_solutionSet S).measurableSet
      (fun k => measurableSet_gridUnion k _) (ambientBox n R).measurableSet_coe
      (ambientBox n R).isBounded.measure_lt_top.ne
    · exact Eventually.of_forall (fun k => gridUnion_subset_ambient (Finset.filter_subset _ _))
    · filter_upwards [hae] with x hx
      by_cases hxS : x ∈ solutionSet S
      · exact Eventually.of_forall (fun k => iff_of_true (subset_outerUnion S R k hbound hxS) hxS)
      · filter_upwards [eventually_notMem_outerUnion S R hxS] with k hk
        exact iff_of_false hk hxS
  constructor
  · simpa only [Function.comp_def, lowerVolume_eq, measureReal_def] using
      (ENNReal.tendsto_toReal hfinite).comp hinner
  · simpa only [Function.comp_def, upperVolume_eq, measureReal_def] using
      (ENNReal.tendsto_toReal hfinite).comp houter

theorem exists_gap_lt {n : ℕ} (S : List (Inequality n)) (R : ℕ)
    (hbound : solutionSet S ⊆ ambientBox n R) (ε : ℚ) (hε : 0 < ε) :
    ∃ k, upperVolume S R k - lowerVolume S R k < ε := by
  have he : 0 < (ε : ℝ) := by exact_mod_cast hε
  have h := (tendsto_volume_bounds S R hbound).2.sub (tendsto_volume_bounds S R hbound).1
  rw [sub_self] at h
  obtain ⟨k, hk⟩ := (h.eventually (gt_mem_nhds he)).exists
  exact ⟨k, by exact_mod_cast hk⟩

/-- A terminating rational-arithmetic search, using only the proved existence
of an accepted index as its termination certificate. -/
def approximateVolume {n : ℕ} (S : List (Inequality n)) (R : ℕ)
    (hbound : solutionSet S ⊆ ambientBox n R) (ε : ℚ) (hε : 0 < ε) : ℚ :=
  lowerVolume S R (Nat.find (exists_gap_lt S R hbound ε hε))

theorem approximateVolume_correct {n : ℕ} (S : List (Inequality n)) (R : ℕ)
    (hbound : solutionSet S ⊆ ambientBox n R) (ε : ℚ) (hε : 0 < ε) :
    |(approximateVolume S R hbound ε hε : ℝ) - volume.real (solutionSet S)| < (ε : ℝ) := by
  let k := Nat.find (exists_gap_lt S R hbound ε hε)
  have hk := Nat.find_spec (exists_gap_lt S R hbound ε hε)
  have hb := volume_bounds S R k hbound
  have hg : (upperVolume S R k : ℝ) - (lowerVolume S R k : ℝ) < (ε : ℝ) := by
    exact_mod_cast hk
  change |(lowerVolume S R k : ℝ) - volume.real (solutionSet S)| < (ε : ℝ)
  rw [abs_of_nonpos (sub_nonpos.mpr hb.1)]
  linarith

end VolumePolynomials.RationalElimination

end RationalBoxVolume

@[expose] public section RationalInterpolation

/-!
# Explicit rational extraction of every coefficient

Substitution `tᵢ = z^((d+2)^i)` sends distinct degree-`d` monomials to distinct
powers of `z`, all below `(d+2)^n`. Ordinary univariate Lagrange interpolation
at the positive integers then extracts every coefficient by a fixed rational
linear combination of volume evaluations. The larger sampling set avoids
any unproved multivariate interpolation theorem.
-/

open Finset Polynomial
open scoped BigOperators

namespace VolumePolynomials

/-- Natural exponent encoding the multi-index in base d+2. -/
def coefficientCode {n d : ℕ} (α : MultiIndex n d) : ℕ :=
  Nat.ofDigits (d + 2) (List.ofFn fun i => (α.val i : ℕ))

/-- Number of interpolation nodes for the base-(d+2) exponent encoding. -/
def interpolationSize (n d : ℕ) : ℕ := (d + 2) ^ n

theorem coefficientCode_lt {n d : ℕ} (α : MultiIndex n d) :
    coefficientCode α < interpolationSize n d := by
  have h := Nat.ofDigits_lt_base_pow_length (b := d + 2) (by omega)
    (l := List.ofFn fun i => (α.val i : ℕ)) (by
      intro k hk
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hk
      exact (α.val i).isLt.trans (by omega))
  simpa only [coefficientCode, interpolationSize, List.length_ofFn] using h

theorem coefficientCode_injective (n d : ℕ) :
    Function.Injective (coefficientCode (n := n) (d := d)) := by
  intro α β h
  have hlist := Nat.ofDigits_inj_of_len_eq (b := d + 2) (by omega)
    (by simp : (List.ofFn fun i => (α.val i : ℕ)).length =
      (List.ofFn fun i => (β.val i : ℕ)).length)
    (by
      intro k hk
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hk
      exact (α.val i).isLt.trans (by omega))
    (by
      intro k hk
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hk
      exact (β.val i).isLt.trans (by omega)) h
  have hfun := List.ofFn_injective hlist
  apply Subtype.ext
  funext i
  exact Fin.ext (congrFun hfun i)

theorem coefficientCode_eq_sum {n d : ℕ} (α : MultiIndex n d) :
    coefficientCode α = ∑ i : Fin n, (α.val i : ℕ) * (d + 2) ^ (i : ℕ) := by
  have hmap : (List.ofFn fun i => (α.val i : ℕ)).mapIdx
      (fun i a => a * (d + 2) ^ i) =
      List.ofFn (fun i : Fin n => (α.val i : ℕ) * (d + 2) ^ (i : ℕ)) := by
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      simp
  rw [coefficientCode, Nat.ofDigits_eq_sum_mapIdx, hmap, List.sum_ofFn]

/-- Positive rational interpolation node with value j+1. -/
def interpolationNode {n d : ℕ} (j : Fin (interpolationSize n d)) : ℚ :=
  (j.val : ℚ) + 1

/-- Coordinate weight evaluating the encoded monomial at the selected interpolation node. -/
def interpolationWeight {n d : ℕ} (j : Fin (interpolationSize n d)) (i : Fin n) : ℚ :=
  interpolationNode j ^ ((d + 2) ^ (i : ℕ))

/-- Coefficients of the product of the normalized linear factors
`(X-a)/(x-a)`. This recursion uses only executable rational arithmetic. -/
def lagrangeCoefficient (x : ℚ) : List ℚ → ℕ → ℚ
  | [], m => if m = 0 then 1 else 0
  | a :: l, 0 => (x - a)⁻¹ * (-(a * lagrangeCoefficient x l 0))
  | a :: l, m + 1 =>
      (x - a)⁻¹ * (lagrangeCoefficient x l m - a * lagrangeCoefficient x l (m + 1))

theorem lagrangeCoefficient_eq (x : ℚ) (l : List ℚ) (m : ℕ) :
    lagrangeCoefficient x l m =
      ((l.map (Lagrange.basisDivisor x)).prod).coeff m := by
  induction l generalizing m with
  | nil => simp [lagrangeCoefficient, Polynomial.coeff_one]
  | cons a l ih =>
      cases m with
      | zero =>
          simp only [lagrangeCoefficient, List.map_cons, List.prod_cons,
            Lagrange.basisDivisor, mul_assoc, sub_mul, Polynomial.coeff_C_mul,
            Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero, zero_sub, ih]
      | succ m =>
          simp only [lagrangeCoefficient, List.map_cons, List.prod_cons,
            Lagrange.basisDivisor, mul_assoc, sub_mul, Polynomial.coeff_C_mul,
            Polynomial.coeff_sub, Polynomial.coeff_X_mul, ih]

/-- Every arithmetic entry is rational, with a finite, executable formula.
The definition does not call Mathlib's noncomputable polynomial operations. -/
def coefficientExtractionWeight {n d : ℕ} (α : MultiIndex n d)
    (j : Fin (interpolationSize n d)) : ℚ :=
  lagrangeCoefficient (interpolationNode j)
    (((List.finRange (interpolationSize n d)).filter (fun k => decide (k ≠ j))).map
      interpolationNode) (coefficientCode α)

/-- The executable recursion computes the exact Lagrange coefficient. -/
theorem coefficientExtractionWeight_eq {n d : ℕ} (α : MultiIndex n d)
    (j : Fin (interpolationSize n d)) :
    coefficientExtractionWeight α j =
      (Lagrange.basis Finset.univ (interpolationNode (n := n) (d := d)) j).coeff
        (coefficientCode α) := by
  let l := (List.finRange (interpolationSize n d)).filter (fun k => decide (k ≠ j))
  have hl : l.Nodup := (List.nodup_finRange _).filter _
  have hs : l.toFinset = (Finset.univ : Finset (Fin (interpolationSize n d))).erase j := by
    ext k
    simp [l, and_comm]
  unfold coefficientExtractionWeight
  rw [lagrangeCoefficient_eq]
  simp only [List.map_map]
  rw [← List.prod_toFinset _ hl, hs]
  rfl

theorem interpolationNode_pos {n d : ℕ} (j : Fin (interpolationSize n d)) :
    0 < interpolationNode j := by
  dsimp [interpolationNode]
  positivity

theorem interpolationWeight_pos {n d : ℕ} (j : Fin (interpolationSize n d)) (i : Fin n) :
    0 < interpolationWeight j i := pow_pos (interpolationNode_pos j) _

/-- Univariate polynomial whose exponents encode the original homogeneous multi-indices. -/
noncomputable def codedPolynomial {n d : ℕ} (c : Coefficients n d) : Polynomial ℝ :=
  ∑ α, Polynomial.monomial (coefficientCode α) (c α)

theorem codedPolynomial_coeff {n d : ℕ} (c : Coefficients n d) (α : MultiIndex n d) :
    (codedPolynomial c).coeff (coefficientCode α) = c α := by
  classical
  simp only [codedPolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    Finsupp.single_apply,
    (coefficientCode_injective n d).eq_iff]
  simp

theorem codedPolynomial_degree_lt {n d : ℕ} (c : Coefficients n d) :
    (codedPolynomial c).degree < interpolationSize n d := by
  classical
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  rw [codedPolynomial, Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro α _
  exact Polynomial.coeff_monomial_of_ne (c α)
    (ne_of_gt ((coefficientCode_lt α).trans_le hm))

theorem codedPolynomial_eval {n d : ℕ} (c : Coefficients n d) (z : ℝ) :
    (codedPolynomial c).eval z = evaluate c (fun i => z ^ ((d + 2) ^ (i : ℕ))) := by
  classical
  simp only [codedPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_monomial, evaluate]
  apply Finset.sum_congr rfl
  intro α _
  rw [coefficientCode_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [← pow_mul, Nat.mul_comm]

theorem map_rational_lagrange_basis {n d : ℕ}
    (j : Fin (interpolationSize n d)) :
    Polynomial.map (algebraMap ℚ ℝ)
      (Lagrange.basis Finset.univ (interpolationNode (n := n) (d := d)) j) =
      Lagrange.basis Finset.univ (fun k : Fin (interpolationSize n d) =>
        (interpolationNode k : ℝ)) j := by
  classical
  simp [Lagrange.basis, Lagrange.basisDivisor, Polynomial.map_prod,
    Polynomial.map_mul, Polynomial.map_sub]

/-- Exact coefficient recovery from a fixed finite list of strictly positive
integer weight vectors. There is no coefficient omission or bounded parameter
restriction in this statement. -/
theorem coefficient_eq_rational_samples {n d : ℕ} (c : Coefficients n d)
    (α : MultiIndex n d) :
    c α = ∑ j : Fin (interpolationSize n d),
      (coefficientExtractionWeight α j : ℝ) *
        evaluate c (fun i => (interpolationWeight j i : ℝ)) := by
  classical
  have hnode : Set.InjOn (fun j : Fin (interpolationSize n d) =>
      (interpolationNode j : ℝ))
      (↑(Finset.univ : Finset (Fin (interpolationSize n d))) : Set _) := by
    intro i _ j _ hij
    apply Fin.ext
    have hrat : interpolationNode i = interpolationNode j := Rat.cast_injective hij
    have hval : (i.val : ℚ) = (j.val : ℚ) := add_right_cancel hrat
    exact Nat.cast_injective hval
  have hdeg : (codedPolynomial c).degree <
      (Finset.univ : Finset (Fin (interpolationSize n d))).card := by
    simpa using codedPolynomial_degree_lt c
  have hp := Lagrange.eq_interpolate (f := codedPolynomial c) hnode hdeg
  have hcoeff := congrArg (fun p : Polynomial ℝ => p.coeff (coefficientCode α)) hp
  rw [codedPolynomial_coeff, Lagrange.interpolate_apply, Polynomial.finsetSum_coeff] at hcoeff
  refine hcoeff.trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [Polynomial.coeff_C_mul, codedPolynomial_eval]
  have hw : (Lagrange.basis Finset.univ
      (fun k : Fin (interpolationSize n d) => (interpolationNode k : ℝ)) j).coeff
        (coefficientCode α) = (coefficientExtractionWeight α j : ℝ) := by
    rw [← map_rational_lagrange_basis, Polynomial.coeff_map]
    exact congrArg (fun q : ℚ => (q : ℝ)) (coefficientExtractionWeight_eq α j).symm
  rw [hw, mul_comm]
  simp only [interpolationWeight, Rat.cast_pow]

/-- Sum of the absolute extraction weights over all coefficients and interpolation nodes. -/
def coefficientExtractionBound (n d : ℕ) : ℚ :=
  ∑ α : MultiIndex n d, ∑ j : Fin (interpolationSize n d),
    |coefficientExtractionWeight α j|

theorem coefficientExtractionBound_nonneg (n d : ℕ) :
    0 ≤ coefficientExtractionBound n d :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))

/-- The interpolation formula supplies an explicit rational modulus for
coefficient error from uniformly bounded sample-evaluation errors. -/
theorem abs_coefficient_sub_le_of_samples {n d : ℕ} (c c' : Coefficients n d)
    {η : ℝ} (hη : 0 ≤ η)
    (hsample : ∀ j : Fin (interpolationSize n d),
      |evaluate c (fun i => (interpolationWeight j i : ℝ)) -
        evaluate c' (fun i => (interpolationWeight j i : ℝ))| ≤ η)
    (α : MultiIndex n d) :
    |c α - c' α| ≤ (coefficientExtractionBound n d : ℝ) * η := by
  classical
  rw [coefficient_eq_rational_samples c α, coefficient_eq_rational_samples c' α,
    ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j : Fin (interpolationSize n d),
        |(coefficientExtractionWeight α j : ℝ)| * η := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro j _
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (hsample j) (abs_nonneg _)
    _ = (∑ j : Fin (interpolationSize n d),
        |(coefficientExtractionWeight α j : ℝ)|) * η := (Finset.sum_mul _ _ _).symm
    _ ≤ (coefficientExtractionBound n d : ℝ) * η := by
      apply mul_le_mul_of_nonneg_right _ hη
      simp only [coefficientExtractionBound, Rat.cast_sum, Rat.cast_abs]
      exact Finset.single_le_sum
        (fun β _ => Finset.sum_nonneg (fun j _ =>
          abs_nonneg (coefficientExtractionWeight β j : ℝ)))
        (Finset.mem_univ α)

end VolumePolynomials

end RationalInterpolation

end Papers.HeineShephard
