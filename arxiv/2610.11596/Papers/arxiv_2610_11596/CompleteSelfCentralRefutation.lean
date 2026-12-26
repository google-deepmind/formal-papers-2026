module

public import Papers.arxiv_2610_11596.Bicentral
public import Papers.arxiv_2610_11596.Conjectures
public import Papers.arxiv_2610_11596.Defs
public import Papers.arxiv_2610_11596.Diametrical
public import Papers.arxiv_2610_11596.Examples
public import Papers.arxiv_2610_11596.Extremal
public import Mathlib.Data.Nat.Bitwise

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-
Released under Apache 2.0 license as described in the file LICENSE.
Source paper attribution (adapted work):
   Adapted from: Oleksiy Dovgoshey and Olga Rovenska, "On the Graph Corresponding
   to Center of Distances of Metric Space", arXiv:2610.11596 (v1),
   https://arxiv.org/abs/2610.11596. Copyright (c) 2026 Oleksiy Dovgoshey and
   Olga Rovenska, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: explicit 64-point XOR metric counterexample
   and formal refutation of Conjecture 4.1 (`CompleteSelfCentralConjecture`) in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

/-!
# Refutation of the Complete Self-Central Conjecture

This module constructs the explicit 64-point XOR metric space and proves that it is a
counterexample to the complete self-central conjecture.  Its distance is zero on the diagonal
and `100 + (i xor j)` off the diagonal.

The proof establishes that every distance row has the same 64 values, so the center of distances
has cardinality 64.  Since every off-diagonal distance belongs to the center, the central graph is
complete.  Consequently order 64 satisfies the left side of Conjecture 4.1 although it is not one
of the claimed orders `1`, `2`, and `4`.
-/

@[expose] public section

namespace Papers.arxiv_2610_11596

/-! ### The explicit XOR distance -/

/-- The order-64 XOR distance, zero on the diagonal and `100 + (i xor j)` off it. -/
noncomputable def xor64Dist (i j : Fin 64) : ℝ :=
  if i = j then 0 else 100 + ((i.val ^^^ j.val : ℕ) : ℝ)
/-- The XOR difference of two points of `Fin 64`, viewed again as a point of `Fin 64`. -/
def xor64Diff (i j : Fin 64) : Fin 64 :=
  ⟨i.val ^^^ j.val,
    by
      have h : i.val ^^^ j.val < 2 ^ 6 :=
        Nat.xor_lt_two_pow (n := 6) (by simp) (by simp)
      norm_num at h
      exact h⟩

/-- The value indexed by an XOR difference: zero at zero and `100 + r` otherwise. -/
noncomputable def xor64CenterValue (r : Fin 64) : ℝ :=
  if r = 0 then 0 else 100 + (r.val : ℝ)

/-- The finite set of values indexed by all XOR differences. -/
noncomputable def xor64CenterSet : Set ℝ :=
  ↑((Finset.univ : Finset (Fin 64)).image xor64CenterValue)

/-- The XOR distance vanishes on the diagonal. -/
theorem xor64_dist_self (i : Fin 64) : xor64Dist i i = 0 := by
  simp [xor64Dist]
/-- The XOR distance is symmetric. -/
theorem xor64_dist_comm (i j : Fin 64) : xor64Dist i j = xor64Dist j i := by
  by_cases hij : i = j
  · subst hij
    rfl
  · have hji : j ≠ i := Ne.symm hij
    simp only [xor64Dist, hij, hji, ↓reduceIte]
    rw [Nat.xor_comm]

/-- Every XOR distance is nonnegative. -/
theorem xor64_dist_nonneg (i j : Fin 64) : 0 ≤ xor64Dist i j := by
  by_cases hij : i = j
  · simp [xor64Dist, hij]
  · simp only [xor64Dist, hij, ↓reduceIte]
    positivity
/-- Distinct points have XOR distance between `100` and `163`. -/
theorem xor64_dist_bounds {i j : Fin 64} (hij : i ≠ j) :
    100 ≤ xor64Dist i j ∧ xor64Dist i j ≤ 163 := by
  simp only [xor64Dist, hij, ↓reduceIte]
  have hi : i.val < 2 ^ 6 := by simp
  have hj : j.val < 2 ^ 6 := by simp
  have hlt : i.val ^^^ j.val < 64 := Nat.xor_lt_two_pow hi hj
  have hleNat : i.val ^^^ j.val ≤ 63 := by omega
  have hle : ((i.val ^^^ j.val : ℕ) : ℝ) ≤ 63 := by exact_mod_cast hleNat
  have hnonneg : (0 : ℝ) ≤ ((i.val ^^^ j.val : ℕ) : ℝ) := Nat.cast_nonneg _
  constructor
  · linarith only [hnonneg]
  · linarith only [hle]

/-- Distinct points have XOR distance at least one. -/
theorem xor64_dist_ge_one_of_ne {i j : Fin 64} (hij : i ≠ j) :
    1 ≤ xor64Dist i j := by
  have h := (xor64_dist_bounds hij).1
  linarith
/-- The XOR distance satisfies the triangle inequality. -/
theorem xor64_dist_triangle (i j k : Fin 64) :
    xor64Dist i j ≤ xor64Dist i k + xor64Dist k j := by
  by_cases hij : i = j
  · rw [hij, xor64_dist_self]
    exact add_nonneg (xor64_dist_nonneg j k) (xor64_dist_nonneg k j)
  · by_cases hik : i = k
    · subst hik
      simp [xor64_dist_self]
    · by_cases hkj : k = j
      · subst hkj
        simp [xor64_dist_self]
      · have hijUpper := (xor64_dist_bounds hij).2
        have hikLower := (xor64_dist_bounds hik).1
        have hkjLower := (xor64_dist_bounds hkj).1
        linarith

/-! ### The induced metric space -/
/-- The metric space on `Fin 64` induced by the XOR distance. -/
@[instance_reducible]
noncomputable def xor64MetricSpace : MetricSpace (Fin 64) where
  dist := xor64Dist
  dist_self := xor64_dist_self
  dist_comm := xor64_dist_comm
  dist_triangle := fun x y z ↦ xor64_dist_triangle x z y
  eq_of_dist_eq_zero := fun {x y} h ↦ by
    by_contra hne
    have hge := xor64_dist_ge_one_of_ne hne
    linarith
/-- The metric-space distance is definitionally the explicit XOR distance. -/
theorem xor64_metric_space_dist (i j : Fin 64) :
    @dist (Fin 64) xor64MetricSpace.toPseudoMetricSpace.toDist i j = xor64Dist i j := rfl

/-! ### XOR differences and distance rows -/

/-- The XOR difference of a point with itself is zero. -/
theorem xor64_diff_self (i : Fin 64) : xor64Diff i i = 0 := by
  apply Fin.ext
  simp [xor64Diff]
private theorem nat_xor_eq_zero_imp_eq {a b : ℕ} (h : a ^^^ b = 0) : a = b := by
  have h1 : (a ^^^ b) ^^^ b = b := by
    rw [h]
    exact Nat.zero_xor b
  have h2 : (a ^^^ b) ^^^ b = a := by
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  exact h2.symm.trans h1

/-- Distinct points have nonzero XOR difference. -/
theorem xor64_diff_ne_zero_of_ne {i j : Fin 64} (hij : i ≠ j) :
    xor64Diff i j ≠ 0 := by
  intro h
  apply hij
  apply Fin.ext
  have hval : i.val ^^^ j.val = 0 := congrArg Fin.val h
  exact nat_xor_eq_zero_imp_eq hval

/-- XORing twice by the same point cancels. -/
theorem xor64_diff_cancel (r p : Fin 64) : xor64Diff (xor64Diff r p) p = r := by
  apply Fin.ext
  change (r.val ^^^ p.val) ^^^ p.val = r.val
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
/-- Every XOR distance is the center value indexed by its XOR difference. -/
theorem xor64_dist_eq_center_value (i j : Fin 64) :
    xor64Dist i j = xor64CenterValue (xor64Diff i j) := by
  by_cases hij : i = j
  · subst hij
    rw [xor64_dist_self, xor64_diff_self]
    simp [xor64CenterValue]
  · have hdiff : xor64Diff i j ≠ 0 := xor64_diff_ne_zero_of_ne hij
    rw [xor64Dist, xor64CenterValue]
    simp only [hij, hdiff, ↓reduceIte]
    rfl

/-- Every indexed center value is nonnegative. -/
theorem xor64_center_value_nonneg (r : Fin 64) : 0 ≤ xor64CenterValue r := by
  unfold xor64CenterValue
  split_ifs
  · exact le_rfl
  · positivity

/-- The indexed center values are pairwise distinct. -/
theorem xor64_center_value_injective : Function.Injective xor64CenterValue := by
  intro r s hrs
  by_cases hr : r = 0
  · by_cases hs : s = 0
    · rw [hr, hs]
    · simp only [xor64CenterValue, hr, hs, ↓reduceIte] at hrs
      have hspos : (0 : ℝ) < 100 + (s.val : ℝ) := by positivity
      linarith
  · by_cases hs : s = 0
    · simp only [xor64CenterValue, hr, hs, ↓reduceIte] at hrs
      have hrpos : (0 : ℝ) < 100 + (r.val : ℝ) := by positivity
      linarith
    · simp only [xor64CenterValue, hr, hs, ↓reduceIte] at hrs
      have hcast : (r.val : ℝ) = (s.val : ℝ) := by linarith
      exact Fin.ext (by exact_mod_cast hcast)

/-! ### Center of distances and the complete central graph -/

/-- The center of distances of the XOR metric is exactly the set of 64 indexed values. -/
theorem xor64_center_of_distances_eq :
    @centerOfDistances (Fin 64) xor64MetricSpace.toPseudoMetricSpace = xor64CenterSet := by
  let _ : MetricSpace (Fin 64) := xor64MetricSpace
  ext t
  rw [mem_centerOfDistances_iff, xor64CenterSet]
  constructor
  · rintro ⟨_, hall⟩
    obtain ⟨y, hy⟩ := hall 0
    rw [xor64_metric_space_dist] at hy
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨xor64Diff y 0, Finset.mem_univ _, ?_⟩)
    rw [← hy]
    exact (xor64_dist_eq_center_value y 0).symm
  · intro ht
    rcases Finset.mem_image.mp (Finset.mem_coe.mp ht) with ⟨r, _, rfl⟩
    refine ⟨xor64_center_value_nonneg r, fun p ↦ ⟨xor64Diff r p, ?_⟩⟩
    rw [xor64_metric_space_dist, xor64_dist_eq_center_value, xor64_diff_cancel]

/-- The indexed center set has cardinality 64. -/
theorem xor64_center_set_ncard : xor64CenterSet.ncard = 64 := by
  rw [xor64CenterSet, Set.ncard_coe_finset,
    Finset.card_image_of_injective _ xor64_center_value_injective, Finset.card_fin]

/-- The XOR metric is 64-central. -/
theorem xor64_is_k_central : @IsKCentral (Fin 64) xor64MetricSpace 64 := by
  refine ⟨?_, ?_⟩
  · rw [xor64_center_of_distances_eq]
    exact Finset.finite_toSet _
  · rw [xor64_center_of_distances_eq, xor64_center_set_ncard]

/-- The central graph of the XOR metric is complete. -/
theorem xor64_central_graph_eq_top :
    @centralGraph (Fin 64) xor64MetricSpace.toPseudoMetricSpace = ⊤ := by
  let _ : MetricSpace (Fin 64) := xor64MetricSpace
  ext i j
  rw [centralGraph_adj, SimpleGraph.top_adj]
  constructor
  · exact fun h ↦ h.1
  · intro hij
    refine ⟨hij, ?_⟩
    rw [xor64_center_of_distances_eq]
    change xor64Dist i j ∈ xor64CenterSet
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨xor64Diff i j, Finset.mem_univ _, ?_⟩)
    exact (xor64_dist_eq_center_value i j).symm

/-! ### Refutation of Conjecture 4.1 -/

/-- Order 64 admits a metric with complete central graph and center cardinality 64. -/
theorem admitsCompleteKCentralOfOrder_sixtyFour : AdmitsCompleteKCentralOfOrder 64 :=
  ⟨xor64MetricSpace, xor64_central_graph_eq_top, xor64_is_k_central⟩

/-- The concrete 64-point witness is nonempty and satisfies the admissibility predicate. -/
theorem xor64_nonvacuity_witness :
    Nonempty (Fin 64) ∧ AdmitsCompleteKCentralOfOrder 64 :=
  ⟨⟨0⟩, admitsCompleteKCentralOfOrder_sixtyFour⟩
/-- The type-level complete self-central conjecture fails on `Fin 64`. -/
theorem not_completeSelfCentralConjectureFor_fin_sixtyFour :
    ¬ CompleteSelfCentralConjectureFor (Fin 64) := by
  intro h
  have hleft := admitsCompleteKCentralOfOrder_iff.mp admitsCompleteKCentralOfOrder_sixtyFour
  have hright := h.mp hleft
  norm_num at hright

/-- The global complete self-central conjecture is false. -/
theorem not_completeSelfCentralConjecture : ¬ CompleteSelfCentralConjecture := by
  intro h
  have hright := (h 64).mp admitsCompleteKCentralOfOrder_sixtyFour
  norm_num at hright

end Papers.arxiv_2610_11596
