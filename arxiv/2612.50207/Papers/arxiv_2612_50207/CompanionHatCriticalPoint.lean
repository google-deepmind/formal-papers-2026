/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.CompanionHatEdgeMass
public import Papers.arxiv_2612_50207.RidgeHatLawSupport
public import Papers.arxiv_2612_50207.HatEquationPole
public import Papers.arxiv_2612_50207.HatEquationInteriorSolution
public import Papers.arxiv_2612_50207.HatLimitCurvature
import Mathlib.Tactic

/-! # The unique population critical point in Proposition C.2 -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open MeasureTheory Set Filter
open scoped Topology

/-- The population spectral law of the ridge hat matrix in observation coordinates. -/
noncomputable abbrev companionHatLaw (γy y : ℝ) : Measure ℝ :=
  (companionMarchenkoPastur γy).map (fun s : ℝ ↦ s/(s+y))

/-- The upper endpoint of the ridge-transformed companion law at positive parameters. -/
noncomputable abbrev companionHatEdge (γy y : ℝ) : ℝ :=
  let b := (1+Real.sqrt γy)^2
  b/(b+y)

private theorem companionHatLaw_ae_mem {γy y : ℝ} (hγy : 0 < γy) (hy : 0 < y) :
    ∀ᵐ s ∂(companionHatLaw γy y), s ∈ Icc 0 (companionHatEdge γy y) :=
  ridgeHatLaw_ae_mem (sq_nonneg _) hy (companionMarchenkoPastur_ae_mem γy hγy)

/-- At each positive level below the square root of the upper hat endpoint, the
population scalar equation tends to infinity as its first positive pole is approached
from the left. -/
theorem companionHatEquation_tendsto_atTop {γy y t : ℝ} (hγy : 0 < γy) (hy : 0 < y)
    (ht : 0 < t) (hH : t^2 < companionHatEdge γy y) :
    Tendsto (hatLimitEquation (companionHatLaw γy y) t)
      (𝓝[<] (t/(companionHatEdge γy y-t^2))) atTop :=
  hatLimitEquation_tendsto_atTop_of_edgeMass _ (companionHatLaw_ae_mem hγy hy) ht hH
    (companionRidgeHatLaw_edgeMass hγy hy)

/-- For each positive first-view aspect ratio there is exactly one solution before
the first pole of the limiting equation. -/
theorem companionHatEquation_existsUnique {γx γy y t : ℝ} (hγx : 0 < γx) (hγy : 0 < γy)
    (hy : 0 < y) (ht : 0 < t) (hH : t^2 < companionHatEdge γy y) :
    ∃! u : ℝ, u ∈ Ioo 0 (t/(companionHatEdge γy y-t^2)) ∧
      hatLimitEquation (companionHatLaw γy y) t u = γx :=
  hatLimitEquation_existsUnique_of_tendsto _ (companionHatLaw_ae_mem hγy hy) ht hH hγx
    (companionHatEquation_tendsto_atTop hγy hy ht hH)

/-- The selected population critical point, defined by the same interval and infimum
convention as the finite Schur critical point. -/
noncomputable def companionSchurCriticalPoint (γx γy y t : ℝ) : ℝ :=
  sInf {u : ℝ | u ∈ Ioo 0 (t/(companionHatEdge γy y-t^2)) ∧
    hatLimitEquation (companionHatLaw γy y) t u = γx}

/-- The selected solution lies strictly between zero and the pole. -/
theorem companionSchurCriticalPoint_spec {γx γy y t : ℝ} (hγx : 0 < γx) (hγy : 0 < γy)
    (hy : 0 < y) (ht : 0 < t) (hH : t^2 < companionHatEdge γy y) :
    let u := companionSchurCriticalPoint γx γy y t
    u ∈ Ioo 0 (t/(companionHatEdge γy y-t^2)) ∧
      hatLimitEquation (companionHatLaw γy y) t u = γx := by
  let D := {u : ℝ | u ∈ Ioo 0 (t/(companionHatEdge γy y-t^2)) ∧
    hatLimitEquation (companionHatLaw γy y) t u = γx}
  obtain ⟨u,hu,huniq⟩ := companionHatEquation_existsUnique hγx hγy hy ht hH
  have hleast : IsLeast D u := ⟨hu,fun v hv ↦ (huniq v hv).ge⟩
  change sInf D ∈ D
  rwa [hleast.csInf_eq]

/-- The selected solution is the only stationary point of the limiting inverse
Stieltjes map before its first pole. -/
theorem companionHatMap_deriv_eq_zero_iff {γx γy y t v : ℝ} (hγx : 0 < γx) (hγy : 0 < γy)
    (hy : 0 < y) (ht : 0 < t) (hH : t^2 < companionHatEdge γy y)
    (hv : v ∈ Ioo 0 (t/(companionHatEdge γy y-t^2))) :
    deriv (hatLimitMap (companionHatLaw γy y) γx t) v = 0 ↔
      v = companionSchurCriticalPoint γx γy y t := by
  have hu := companionSchurCriticalPoint_spec hγx hγy hy ht hH
  rw [(hatLimitMap_hasDerivAt _ γx (companionHatLaw_ae_mem hγy hy) ht hH hv).deriv,
    div_eq_zero_iff, or_iff_left (pow_ne_zero 2 hv.1.ne'), sub_eq_zero]
  constructor
  · intro heq
    exact (companionHatEquation_existsUnique hγx hγy hy ht hH).unique ⟨hv,heq.symm⟩ hu
  · rintro rfl
    exact hu.2.symm

/-- The stationary point is nondegenerate, with strictly negative second derivative. -/
theorem companionHatMap_curvature_neg {γx γy y t : ℝ} (hγx : 0 < γx) (hγy : 0 < γy)
    (hy : 0 < y) (ht : 0 < t) (hH : t^2 < companionHatEdge γy y) :
    deriv (deriv (hatLimitMap (companionHatLaw γy y) γx t))
      (companionSchurCriticalPoint γx γy y t) < 0 := by
  obtain ⟨hu,hroot⟩ := companionSchurCriticalPoint_spec hγx hγy hy ht hH
  exact hatLimitMap_curvature_neg _ (companionHatLaw_ae_mem hγy hy) ht hH hγx hu hroot

end Papers.arxiv_2612_50207
