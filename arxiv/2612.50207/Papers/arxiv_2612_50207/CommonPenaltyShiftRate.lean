/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.CommonPenaltyShift
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Tactic

/-! # Rate for removing a common ridge penalty shift along a sequence of fits -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Filter Matrix WithLp
open scoped Asymptotics Matrix.Norms.L2Operator Topology

/-- For a vanishing common shift and eventual uniform bounds on the Gram norm,
penalties and shifted spectral gap, the joint distance of the block-normalized
fits up to one common sign is big O of the shift. Both view dimensions may vary. -/
theorem commonShift_normalizedDirections_isBigO (p q : ℕ → ℕ)
    (S : (n : ℕ) → Matrix (Fin (p n) ⊕ Fin (q n)) (Fin (p n) ⊕ Fin (q n)) ℝ)
    (dim : ∀ n, 2 ≤ Fintype.card (Fin (p n) ⊕ Fin (q n)))
    (x y ε : ℕ → ℝ) {C ℓ d : ℝ} (hC : 0 < C) (hℓ : 0 < ℓ) (hd : 0 < d)
    (hε : Tendsto ε atTop (𝓝 0))
    (hb : ∀ᶠ n in atTop, (S n).PosSemidef ∧ ‖S n‖ ≤ C ∧
      ℓ ≤ x n - ε n ∧ ℓ ≤ y n - ε n ∧ ℓ ≤ x n ∧ ℓ ≤ y n ∧
      d ≤ leadingRidgeGap (dim n) (x n - ε n) (y n - ε n) (S n)) :
    let v := fun n ↦ normalizeBlocks
      (selectedRidgeDirection (x n) (y n) ((0 : Fin 2).castLE (dim n)) (S n))
    let w := fun n ↦ normalizeBlocks (selectedRidgeDirection (x n - ε n) (y n - ε n)
      ((0 : Fin 2).castLE (dim n)) (S n))
    (fun n ↦ min ‖toLp 2 (v n - w n)‖ ‖toLp 2 (v n + w n)‖) =O[atTop] ε := by
  intro v w
  obtain ⟨K, _, η, hη, hbound⟩ := exists_commonShift_normalizedDirections_bound C ℓ d hC hℓ hd
  apply Asymptotics.isBigO_iff.mpr
  refine ⟨K, ?_⟩
  filter_upwards [hb, Metric.tendsto_nhds.mp hε η hη] with n hn hs
  obtain ⟨hS, hnorm, hxs, hys, hx, hy, hgap⟩ := hn
  have h := hbound (S n) (dim n) (x n) (y n) (ε n) hS hnorm hxs hys hx hy hgap
    (by simpa only [Real.dist_eq, sub_zero] using hs)
  simpa only [Real.norm_eq_abs, abs_of_nonneg (le_min (norm_nonneg _) (norm_nonneg _))]
    using h.2.2

end Papers.arxiv_2612_50207
