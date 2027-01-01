module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.BallLimitThin

/-!
# Independent forward Poisson offspring in both marked models
-/

namespace Papers.arxiv_2611_05981.BallLimit

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary GraphLaw Augmentation Filter
open scoped Topology

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

variable {M : Type} [MeasurableSpace M] [MeasurableSingletonClass M]
  [Fintype M] [DecidableEq M] [Nonempty M] {d : ℕ}

/-- Cylinder specifying the number of retained clauses at each of a finite
set of potential variable addresses, including addresses not reached yet. -/
@[expose] def forwardEvent (u : M) (S : Finset (PoissonTree.Node d))
    (j : PoissonTree.Node d → ℕ) : Set (PoissonTree.Sample d M) :=
  Set.pi (↑S) (fun v ↦ {ω | retained u ω = j v})

theorem independent_thinning (u : M) (a : ℝ≥0) (S : Finset (PoissonTree.Node d))
    (j : PoissonTree.Node d → ℕ) :
    (PoissonTree.law d M (Fintype.card M * a)).real (forwardEvent u S j) =
      ∏ v ∈ S, pois a (j v) := by
  change (Measure.infinitePi (fun _ : PoissonTree.Node d ↦ rowLaw M (Fintype.card M * a))).real
    (forwardEvent u S j) = _
  rw [forwardEvent, Measure.real, Measure.infinitePi_pi _ (fun _ _ ↦ retained_meas _ _),
    ENNReal.toReal_prod]
  exact prod_congr rfl fun v _ ↦ retained_mass u a (j v)

/-- The unique parent-only truth pattern of the planted model. -/
@[expose] def parentOnly (d : ℕ) : PoissonTree.PlantedMark d := ⟨{0}, by simp⟩

theorem forward_bit (s : Signs d) : positions d s = {0} ↔ s = forward d :=
  (congrArg (fun t ↦ positions d s = t) (forward_positions d).symm).to_iff.trans
    (positions d).injective.eq_iff

theorem planted_rate (d : ℕ) (a : ℝ≥0) :
    acceptedRate d a = Fintype.card (PoissonTree.PlantedMark d) * a := by
  rw [PoissonTree.planted_card]
  ext
  simp only [acceptedRate, NNReal.coe_mul, NNReal.coe_natCast,
    Nat.cast_sub (show (1 : ℕ) ≤ 2 ^ (d + 1) from Nat.one_le_two_pow),
    Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  rfl

theorem forward_planted (a : ℝ≥0) (S : Finset (PoissonTree.Node d))
    (j : PoissonTree.Node d → ℕ) :
    (PoissonTree.planted d a).real
      (Set.univ ×ˢ forwardEvent (parentOnly d) S j) = ∏ v ∈ S, pois a (j v) := by
  let := PoissonTree.planted_nonempty d
  rw [PoissonTree.planted, Measure.real, Measure.prod_prod, measure_univ, one_mul,
    ← Measure.real, planted_rate]
  exact independent_thinning _ a S j

theorem forward_one (a : ℝ≥0) (S : Finset (PoissonTree.Node d))
    (j : PoissonTree.Node d → ℕ) :
    (PoissonTree.one d a).real (forwardEvent 0 S j) = ∏ v ∈ S, pois a (j v) := by
  have ht := independent_thinning (0 : Fin (d + 1)) a S j
  rw [Fintype.card_fin, Nat.cast_succ] at ht
  exact ht

end

end

end Papers.arxiv_2611_05981.BallLimit
