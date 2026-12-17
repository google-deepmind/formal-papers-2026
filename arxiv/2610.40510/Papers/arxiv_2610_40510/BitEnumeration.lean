module

/-
Formalization of Section 5.4 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.BitGraph

import CslibFrontier.Foundations.Data.List.EraseDupsBy
import Mathlib.Analysis.Complex.ExponentialBounds
import PaperLib.Combinatorics.SimpleGraph.PolymerModel.ConnectedSubgraphs

/-!
# Connected sets and Möbius inversion in the bit algorithm

The cap on each list is exponential only in the requested degree. It never discards a connected
set, subset or colouring on a graph of maximum degree at most `d`.
-/

public section

namespace Papers.arxiv_2610_40510.BitCounting

variable {d n q m K : ℕ}

/-- A common cap on all three enumerations, independent of the graph order. -/
@[expose] def budget (d q m : ℕ) : ℕ := 3 * (3 * (d + 1) + q + 2) ^ (2 * m)

lemma le_budget {s x : ℕ} (hs : s ≤ 2 * m) (hx : x ≤ 3 * (d + 1) + q + 2) :
    x ^ s ≤ budget d q m := by
  refine (Nat.pow_le_pow_left hx s).trans ?_
  exact (Nat.pow_le_pow_right (by omega) hs).trans (Nat.le_mul_of_pos_left _ (by decide))

lemma budget_card (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ u : Fin n, G.degree u ≤ d) (v : Fin n) {s : ℕ} (hs : s ≤ 2 * m) :
    (enumRootedConn G d v s).val.card ≤ budget d q m := by
  have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hb : ((enumRootedConn G d v s).val.card : ℝ) ≤
      3 * ((3 : ℝ) * ((d + 1 : ℕ) : ℝ)) ^ s :=
    (enumRootedConn_card_le G hdeg v s).trans (by gcongr)
  have hb' : (enumRootedConn G d v s).val.card ≤ 3 * (3 * (d + 1)) ^ s := by exact_mod_cast hb
  exact hb'.trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by omega :
    3 * (d + 1) ≤ 3 * (d + 1) + q + 2) s).trans (Nat.pow_le_pow_right (by omega) hs)))

private lemma step_image (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (r : ℕ) {L : List (List ℕ)}
    (hL : L.toFinset = (enumRootedConn G d v (r + 1)).val.image vertices) :
    (L.flatMap fun S => S.flatMap fun u =>
      ((List.range (gOrder (matrixBits G))).filter fun w =>
        gAdj (matrixBits G) u w && !decide (w ∈ S)).map
          fun w => gInsert (gOrder (matrixBits G)) w S).toFinset =
      (enumRootedConn G d v (r + 2)).val.image vertices := by
  ext R
  rw [matrixBits_order]
  have hmem : ∀ S, S ∈ L ↔ ∃ T ∈ (enumRootedConn G d v (r + 1)).val, vertices T = S := by
    intro S
    rw [← List.mem_toFinset, hL, Finset.mem_image]
  rw [enumRootedConn]
  simp only [List.mem_toFinset, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Finset.mem_image,
    Finset.mem_biUnion,
    Finset.mem_filter, SimpleGraph.mem_neighborFinset]
  constructor
  · rintro ⟨S, hS, u, hu, w, ⟨hw, ha, hn⟩, rfl⟩
    obtain ⟨T, hT, rfl⟩ := (hmem S).mp hS
    obtain ⟨i, hi, rfl⟩ := mem_vertices_iff.mp hu
    let j : Fin n := ⟨w, hw⟩
    refine ⟨insert j T, ⟨T, hT, i, hi, j, ⟨(matrixBits_adj G i j).mp ha,
      fun hj => hn (mem_vertices.mpr hj)⟩, rfl⟩, (vertices_insert T j).symm⟩
  · rintro ⟨_, ⟨T, hT, i, hi, j, ⟨ha, hj⟩, rfl⟩, rfl⟩
    exact ⟨vertices T, (hmem _).mpr ⟨T, hT, rfl⟩, i.val, mem_vertices.mpr hi, j.val,
      ⟨j.isLt, (matrixBits_adj G i j).mpr ha, fun h => hj (mem_vertices.mp h)⟩,
      vertices_insert T j⟩

lemma gRoot_nodup (A : List Bool) (K v r : ℕ) : (gRoot A K v r).Nodup := by
  cases r with
  | zero => simp [gRoot]
  | succ r =>
    rw [gRoot, Function.iterate_succ_apply', gExtend]
    exact (List.nodup_eraseDupsBy_eq _).take

lemma gRoot_spec (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ u : Fin n, G.degree u ≤ d) (v : Fin n) (hK : budget d q m ≤ K)
    {r : ℕ} (hr : r + 1 ≤ 2 * m) :
    (gRoot (matrixBits G) K v.val r).toFinset =
      (enumRootedConn G d v (r + 1)).val.image vertices := by
  induction r with
  | zero => simp [gRoot, enumRootedConn]
  | succ r ih =>
    let L := gRoot (matrixBits G) K v.val r
    let U := L.flatMap fun S => S.flatMap fun u =>
      ((List.range (gOrder (matrixBits G))).filter fun w =>
        gAdj (matrixBits G) u w && !decide (w ∈ S)).map
          fun w => gInsert (gOrder (matrixBits G)) w S
    let W := U.eraseDupsBy fun a b => decide (a = b)
    have hu : U.toFinset = (enumRootedConn G d v (r + 2)).val.image vertices :=
      step_image G v r (ih (by omega))
    have hw : W.toFinset = U.toFinset := by
      ext S; simp only [W, List.mem_toFinset, List.mem_eraseDupsBy_eq]
    have hlen : W.length ≤ K := by
      rw [← List.toFinset_card_of_nodup (List.nodup_eraseDupsBy_eq U), hw, hu]
      exact Finset.card_image_le.trans ((budget_card G hdeg v hr).trans hK)
    rw [gRoot, Function.iterate_succ_apply']
    change (W.take K).toFinset = _
    rw [List.take_of_length_le hlen, hw, hu]

/-- Rooted enumeration, using the least vertex as the unique root. -/
@[expose] def rootedSum (A : List Bool) (K M : ℕ) (f : List ℕ → ℚ) : ℚ :=
  ((List.range M).map fun r =>
    ((List.range (gOrder A)).map fun v =>
      (((gRoot A K v r).filter fun S => S.all fun u => decide (v ≤ u)).map f).sum).sum).sum

/-- Inclusion-exclusion on an encoded set of vertices. -/
@[expose] def subsetSum (K : ℕ) (f : List ℕ → ℚ) (S : List ℕ) : ℚ :=
  ((List.range (min K (2 ^ S.length))).map fun c =>
    (-1 : ℚ) ^ (S.length - (gSub S c).length) * f (gSub S c)).sum

lemma subsetSum_spec (S : Finset (Fin n)) (hK : 2 ^ S.card ≤ K)
    (f : List ℕ → ℚ) (F : Finset (Fin n) → ℚ)
    (hf : ∀ T ⊆ S, f (vertices T) = F T) :
    subsetSum K f (vertices S) = mobiusCumulant F S := by
  rw [subsetSum, sum_subsets S hK (fun T => (-1 : ℚ) ^ ((vertices S).length - T.length) * f T),
    mobiusCumulant]
  exact Finset.sum_congr rfl fun T hT => by
    rw [hf T (Finset.mem_powerset.mp hT), length_vertices, length_vertices]

private lemma root_set_size (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (v : Fin n) (s : ℕ) {S : Finset (Fin n)}
    (h : S ∈ (enumRootedConn G d v s).val) : S.card = s := by
  induction s generalizing S with
  | zero => simp [enumRootedConn] at h
  | succ s ih =>
    cases s with
    | zero => simp [enumRootedConn] at h; simp [h]
    | succ s =>
      rw [enumRootedConn] at h
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter] at h
      obtain ⟨T, hT, _, _, _, ⟨_, hn⟩, rfl⟩ := h
      rw [Finset.card_insert_of_notMem hn, ih hT]

lemma rootedSum_spec (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ u : Fin n, G.degree u ≤ d) (hK : budget d q m ≤ K) {M : ℕ} (hM : M ≤ 2 * m)
    (f : List ℕ → ℚ) (F : Finset (Fin n) → ℚ)
    (hf : ∀ S : Finset (Fin n), S.card ≤ M → f (vertices S) = F S) :
    rootedSum (matrixBits G) K M f =
      ∑ s ∈ Finset.Icc 1 M, ∑ v : Fin n,
        ∑ S ∈ (enumRootedConn G d v s).val.filter (fun S => ∀ u ∈ S, v ≤ u), F S := by
  rw [rootedSum, matrixBits_order, sum_range_list, ← Finset.Ico_add_one_right_eq_Icc,
    Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrM := Finset.mem_range.mp hr
  rw [sum_range_list, Finset.sum_range, add_comm 1 r]
  refine Finset.sum_congr rfl fun v _ => ?_
  let C := (enumRootedConn G d v (r + 1)).val
  let pred := fun S : List ℕ => S.all fun u => decide (v.val ≤ u)
  have hp : ∀ S : Finset (Fin n), pred (vertices S) = true ↔ ∀ u ∈ S, v ≤ u := by
    intro S
    simp only [pred, List.all_eq_true, decide_eq_true_eq]
    refine ⟨fun h u hu => h u.val (mem_vertices.mpr hu), ?_⟩
    intro h i hi
    obtain ⟨u, hu, rfl⟩ := mem_vertices_iff.mp hi
    exact h u hu
  have hC : ((C.image vertices).filter fun T => pred T = true) =
      (C.filter fun S => ∀ u ∈ S, v ≤ u).image vertices := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨S, hS, rfl⟩, hf'⟩
      exact ⟨S, ⟨hS, (hp S).mp hf'⟩, rfl⟩
    · rintro ⟨S, ⟨hS, ha⟩, rfl⟩
      exact ⟨⟨S, hS, rfl⟩, (hp S).mpr ha⟩
  rw [← List.sum_toFinset f ((gRoot_nodup _ _ _ _).filter _), List.toFinset_filter,
    gRoot_spec G hdeg v hK (by omega), hC, Finset.sum_image vertices_injective.injOn]
  refine Finset.sum_congr rfl fun S hS => hf S ?_
  rw [root_set_size G d v _ (Finset.mem_filter.mp hS).1]
  omega

end Papers.arxiv_2610_40510.BitCounting
