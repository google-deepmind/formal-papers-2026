/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.NoiseRootPenaltyOrder
public import Papers.arxiv_2612_50207.NoiseEdgeSpectralCertificate
public import Papers.arxiv_2612_50207.SphericalExteriorLimit
import Mathlib.Tactic

/-! # The largest noise root as a lower bound for the restored pencil -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix MeasureTheory

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "J" n => Fin (p n + 1) ⊕ Fin (q n + 1)

/-- Restoring the two signal columns cannot decrease the largest ridge root.
Shifting by the full leading root gives a positive semidefinite pencil, and
its restriction to the noise coordinates remains positive semidefinite. -/
theorem PairedBulkRestoration.largestNoiseRoot_le_full {P : ∀ n, Measure (Ω n)}
    {T : Bool → ∀ n, Ω n → Matrix (Fin n) (J n) ℝ} {ρ : ℝ}
    (B : PairedBulkRestoration P T ρ) (c : Bool) {n : ℕ} (hn : 0 < n) (ω : Ω n)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    largestNoiseRoot n (B.noise c n ω) x y ≤ selectedRidgeRoot x y
      ⟨0, by simp⟩ (empiricalGram (T c n ω)) := by
  classical
  let Z := T c n ω
  let i : Fin (Fintype.card (J n)) := ⟨0, by simp⟩
  let t := selectedRidgeRoot x y i (empiricalGram Z)
  change largestNoiseRoot n (B.noise c n ω) x y ≤ t
  obtain ⟨F,hroot,_⟩ := selectedRidgeBasis_spec (empiricalGram Z) (empiricalGram_posSemidef Z) hx hy
  have hfull : (bulkShiftedPencil n Z x y t).PosSemidef := by
    apply (bulkShiftedPencil_posSemidef_iff n Z hx hy t).mpr
    intro j
    change selectedRidgeRoot x y j (empiricalGram Z) ≤ selectedRidgeRoot x y i (empiricalGram Z)
    rw [← hroot j, ← hroot i]
    exact F.decreasing (show i ≤ j from Nat.zero_le _)
  obtain ⟨H,hH⟩ := B.restore c n hn
  have hblocks : (empiricalShiftedBlocks Z x y t (B.rotation n) (order (p n) (q n))).PosSemidef := by
    simpa only [empiricalShiftedBlocks, bulkShiftedPencil, bulkGram, empiricalGram,
      conjTranspose_eq_transpose_of_trivial] using
      (hfull.conjTranspose_mul_mul_same (B.rotation n)).submatrix (order (p n) (q n))
  have hnoise : (bulkShiftedPencil n (B.noise c n ω) x y t).PosSemidef := by
    have hbulk := hblocks.submatrix Sum.inr
    change (empiricalShiftedBlocks (T c n ω) x y t (B.rotation n) _).toBlocks₂₂.PosSemidef at hbulk
    rw [H.blocks ω x y t] at hbulk
    rw [← hH]
    simp only [bulkShiftedPencil, bulkGram]
    rw [pencil_design n (H.noise ω) x y t]
    exact hbulk
  have hnonneg : 0 ≤ t := by
    change 0 ≤ selectedRidgeRoot x y i (empiricalGram Z)
    rw [← hroot i]
    exact F.ridgeRoot_nonneg_of_lt_max i (by dsimp [i]; omega)
  by_contra hl
  obtain ⟨j,hj⟩ := exists_root_gt_of_lt_largestNoiseRoot n (B.noise c n ω) x y
    hnonneg (lt_of_not_ge hl)
  exact (not_lt_of_ge ((bulkShiftedPencil_posSemidef_iff n _ hx hy t).mp hnoise j)) hj

end Papers.arxiv_2612_50207.SphericalDesign
