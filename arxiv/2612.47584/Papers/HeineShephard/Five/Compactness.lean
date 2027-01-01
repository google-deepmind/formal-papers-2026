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

public import Papers.HeineShephard.Five.NormalBound

/-!
# Passing to arbitrary compact convex sets

The witnesses for all exponents lie in one compact product. A single
subsequence therefore preserves the identities for every test and weight,
including zero weights.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Comparison

open VolumePolynomials
open Set MeasureTheory Module
open scoped Pointwise Topology

variable {n d : ℕ} {Q : Fan d}

open BodySupport Filter Metric

/-- All the atom lists for a fixed choice of n and fan, bounded in dual norm. -/
def boundedAtoms (Q : Fan d) (n : ℕ) (C : ℝ) : Set (Atoms Q n) :=
  {A | ∀ F α i, A F α i ∈ closedBall (0 : Normal d) C}

theorem compact_boundedAtoms (Q : Fan d) (n : ℕ) (C : ℝ) :
    IsCompact (boundedAtoms Q n C) := by
  let B := closedBall (0 : Normal d) C
  have hB (F : Q.Face) : IsCompact {v : Fin (n + F.j) → Normal d | ∀ i, v i ∈ B} :=
    isCompact_pi_infinite (s := fun _ => B) fun _ => isCompact_closedBall _ _
  let S (F : Q.Face) := {v : Fin (n + F.j) → Normal d | ∀ i, v i ∈ B}
  exact isCompact_pi_infinite
    (s := fun F : Q.Face => {A : MultiIndex n (F.j - 1) → Fin (n + F.j) → Normal d |
      ∀ α, A α ∈ S F}) fun F =>
        isCompact_pi_infinite (s := fun _ => S F) fun _ => hB F

private theorem sequence_size {Y : Body d} {Z : ℕ → Body d}
    (ht : Tendsto Z atTop (𝓝 Y)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ l u, support (Z l) u ≤ ‖u‖ * R := by
  obtain ⟨r, hr⟩ := Y.isCompact.isBounded.exists_norm_le
  obtain ⟨a, ha⟩ := (tendsto_iff_dist_tendsto_zero.mp ht).bddAbove_range
  refine ⟨max (r + a) 0, le_max_right _ _, ?_⟩
  intro l u
  have hd : dist (Z l) Y ≤ a := ha (Set.mem_range_self l)
  calc
    _ ≤ support Y u + ‖u‖ * dist (Z l) Y := support_le_add_norm_mul_dist _ _ _
    _ ≤ ‖u‖ * r + ‖u‖ * a := add_le_add (support_le_norm_mul Y u hr)
      (mul_le_mul_of_nonneg_left hd (norm_nonneg u))
    _ ≤ _ := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg u)

/-- Comparison identities persist under simultaneous Hausdorff convergence
of all bodies and ordinary convergence of the coefficient vectors. -/
theorem HasComparison.limit
    {K : Fin n → Body d} {c : Coefficients n d}
    {L : ℕ → Fin n → Body d} {b : ℕ → Coefficients n d}
    (hK : Tendsto L atTop (𝓝 K)) (hc : Tendsto b atTop (𝓝 c))
    (hpos : ∀ l, 0 ≤ evaluate (b l) 1) (h : ∀ l, HasComparison Q (L l) (b l)) :
    HasComparison Q K c := by
  choose B hcone he using h
  obtain ⟨R, hR, hsup⟩ := sequence_size ((continuous_weightedSum 1).continuousAt.tendsto.comp hK)
  obtain ⟨C, _, hC⟩ := Q.uniform_bound R hR
  have hB (l : ℕ) : B l ∈ boundedAtoms Q n C := by
    intro F α i
    rw [mem_closedBall, dist_zero_right]
    exact hC (L l) (b l) (B l) (hsup l) (hpos l) (he l) F α i
  obtain ⟨A, _, φ, hφ, hA⟩ := (compact_boundedAtoms Q n C).tendsto_subseq hB
  exact hasComparison_of_tendsto (hK.comp hφ.tendsto_atTop) (hc.comp hφ.tendsto_atTop)
    hA (fun l => hcone (φ l)) (fun l => he (φ l))

/-- The nonnegative part of the relation defined by (5.4) is closed. -/
theorem isClosed_comparison (Q : Fan d) (n : ℕ) :
    IsClosed {z : (Fin n → Body d) × Coefficients n d |
      0 ≤ evaluate z.2 1 ∧ HasComparison Q z.1 z.2} := by
  apply IsSeqClosed.isClosed
  intro z a hm ht
  have hk := continuous_fst.continuousAt.tendsto.comp ht
  have hc := continuous_snd.continuousAt.tendsto.comp ht
  exact ⟨ge_of_tendsto ((continuous_evaluate 1).continuousAt.tendsto.comp hc)
    (Eventually.of_forall fun l => (hm l).1),
    HasComparison.limit hk hc (fun l => (hm l).1) (fun l => (hm l).2)⟩

end Papers.HeineShephard.Comparison

end
