/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic

/-! # Finite nets with centers in a compact set of ridge penalties -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Set
open scoped Pointwise
local notation "P" => ℝ × ℝ

/-- Pick one member of the set from each occupied cell. -/
private theorem net_of_cells {ι : Type*} (grid : Finset ι)
    (K : Set P) (key : P → ι) (r : ℝ) (hgrid : ∀ z ∈ K, key z ∈ grid)
    (hclose : ∀ z ∈ K, ∀ w ∈ K, key z = key w → dist z w ≤ r) :
    ∃ N : Finset P, (↑N : Set P) ⊆ K ∧
      (∀ z ∈ K, ∃ w ∈ N, dist z w ≤ r) ∧ N.card ≤ grid.card := by
  classical
  let cells := grid.filter (fun i ↦ ∃ z ∈ K, key z = i)
  have present (i : ↥cells) : ∃ z ∈ K, key z = i.val := (Finset.mem_filter.mp i.property).2
  let representative := fun i : ↥cells ↦ (present i).choose
  have spec (i : ↥cells) : representative i ∈ K ∧ key (representative i) = i.val :=
    (present i).choose_spec
  refine ⟨cells.attach.image representative, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
    exact (spec i).1
  · intro z hz
    have hi : key z ∈ cells := Finset.mem_filter.mpr ⟨hgrid z hz,z,hz,rfl⟩
    let i : ↥cells := ⟨key z,hi⟩
    exact ⟨representative i, Finset.mem_image.mpr ⟨i,Finset.mem_attach _ _,rfl⟩,
      hclose z hz _ (spec i).1 (spec i).2.symm⟩
  · calc (cells.attach.image representative).card ≤ cells.attach.card := Finset.card_image_le
         _ = cells.card := Finset.card_attach
         _ ≤ grid.card := Finset.card_filter_le _ _

/-- Points with the same shifted floor index are at most one cell width apart. -/
private theorem dist_le_of_same_floor {b r a c : ℝ} (hr : 0 < r)
    (ha : 0 ≤ a+b) (hc : 0 ≤ c+b) (h : ⌊(a+b)/r⌋₊ = ⌊(c+b)/r⌋₊) : |a-c| ≤ r := by
  have ha₁ := Nat.floor_le (div_nonneg ha hr.le)
  have ha₂ := Nat.lt_floor_add_one ((a+b)/r)
  have hc₁ := Nat.floor_le (div_nonneg hc hr.le)
  have hc₂ := Nat.lt_floor_add_one ((c+b)/r)
  rw [← h] at hc₁ hc₂
  rw [le_div_iff₀ hr] at ha₁ hc₁
  rw [div_lt_iff₀ hr] at ha₂ hc₂
  rw [abs_le]
  constructor <;> nlinarith only [ha₁,ha₂,hc₁,hc₂]

/-- A compact set in the penalty plane has an internal net of radius `r` and
cardinality at most `A/r²`, with `A` independent of `0 < r ≤ 1`. The distance is
the maximum of the two coordinate distances. -/
theorem exists_penaltyNet (K : Set P) (hK : IsCompact K) :
    ∃ A : ℝ, 0 < A ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → ∃ N : Finset P, (↑N : Set P) ⊆ K ∧
      (∀ z ∈ K, ∃ w ∈ N, dist z w ≤ r) ∧ (N.card : ℝ) ≤ A/r^2 := by
  classical
  obtain ⟨b₀,hball⟩ := hK.isBounded.subset_closedBall (0 : P)
  let b := |b₀| + 1
  have hb : 0 < b := by dsimp [b]; positivity
  have hb₀ : b₀ ≤ b := by dsimp [b]; linarith only [le_abs_self b₀]
  have box (z : P) (hz : z ∈ K) : |z.1| ≤ b ∧ |z.2| ≤ b := by
    have h : dist z (0 : P) ≤ b := (hball hz).trans hb₀
    simpa only [Prod.dist_eq,Real.dist_eq,Prod.fst_zero,Prod.snd_zero,sub_zero,max_le_iff] using h
  refine ⟨(2*b+1)^2,by positivity,?_⟩
  intro r hr hr₁
  let cell (u : ℝ) := ⌊(u+b)/r⌋₊
  let key (z : P) := (cell z.1,cell z.2)
  let M := ⌊2*b/r⌋₊+1
  let grid := Finset.range M ×ˢ Finset.range M
  have hcell {a : ℝ} (ha : |a| ≤ b) : cell a < M := by
    apply Nat.lt_succ_of_le
    apply Nat.floor_mono
    exact div_le_div_of_nonneg_right (by linarith only [(abs_le.mp ha).2]) hr.le
  obtain ⟨N,hNK,hcover,hcount⟩ := net_of_cells grid K key r
    (fun z hz ↦ Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hcell (box z hz).1),
      Finset.mem_range.mpr (hcell (box z hz).2)⟩) (by
        intro z hz w hw heq
        have near {a c : ℝ} (ha : |a| ≤ b) (hc : |c| ≤ b) (he : cell a = cell c) :
            |a-c| ≤ r := dist_le_of_same_floor hr (by linarith only [(abs_le.mp ha).1])
              (by linarith only [(abs_le.mp hc).1]) he
        rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff]
        exact ⟨near (box z hz).1 (box w hw).1 (congrArg Prod.fst heq),
          near (box z hz).2 (box w hw).2 (congrArg Prod.snd heq)⟩)
  have keyCount : (M : ℝ)*r ≤ 2*b+1 := by
    have hf := (le_div_iff₀ hr).mp (Nat.floor_le (show 0 ≤ 2*b/r by positivity))
    dsimp [M]
    push_cast
    nlinarith only [hf,hr₁]
  have count : (N.card : ℝ) ≤ (M : ℝ)^2 := by
    have hn : N.card ≤ M*M := by simpa [grid] using hcount
    exact_mod_cast (by simpa only [sq] using hn : N.card ≤ M^2)
  refine ⟨N,hNK,hcover,(le_div_iff₀ (sq_pos_of_pos hr)).mpr ?_⟩
  calc (N.card : ℝ)*r^2 ≤ (M:ℝ)^2*r^2 := mul_le_mul_of_nonneg_right count (sq_nonneg _)
       _ = ((M:ℝ)*r)^2 := (mul_pow ..).symm
       _ ≤ (2*b+1)^2 := pow_le_pow_left₀ (by positivity) keyCount 2

end Papers.arxiv_2612_50207
