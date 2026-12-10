/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.InteriorEquality

/-!
# Theorem 13: the optimal modulus of continuity

The spectral modulus and extremizers are after Hanson and Datta. The maximal-coupling
proof also identifies the common distinguished eigenvector. This file includes the zero
radius, dimension one, the distance on the plateau, and sharpness of the linear bound.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_30220.SpectralContinuity

open Matrix Set Filter Representations ClassicalCurve Pinching MixedQubit Continuity
open scoped MatrixOrder ComplexOrder Topology

variable {D : Type*} [Fintype D] [DecidableEq D]

omit [DecidableEq D] in
theorem distance_nonneg (R S : Matrix D D ℂ) : 0 ≤ traceDistance R S := by
  classical
  exact div_nonneg (RCLike.nonneg_iff.mp (Matrix.nonneg_iff_posSemidef.mp
    (CFC.abs_nonneg (R - S))).trace_nonneg).1 (by norm_num)

open scoped Matrix.Norms.L2Operator in
omit [DecidableEq D] in
theorem distance_zero_iff (R S : Matrix D D ℂ) : traceDistance R S = 0 ↔ R = S := by
  classical
  constructor
  · intro h
    have hps := Matrix.nonneg_iff_posSemidef.mp (CFC.abs_nonneg (R - S))
    have ht : (CFC.abs (R - S)).trace = 0 := by
      apply Complex.ext
      · change (CFC.abs (R - S)).trace.re = 0
        simpa [traceDistance] using h
      · exact (RCLike.nonneg_iff.mp hps.trace_nonneg).2
    exact sub_eq_zero.mp (CFC.abs_eq_zero_iff.mp (hps.trace_eq_zero_iff.mp ht))
  · rintro rfl
    simp [traceDistance]

/-- At radius zero precisely the identical pairs are feasible, and their difference is zero. -/
theorem quantum_zero_radius (R S : Matrix D D ℂ) :
    (traceDistance R S ≤ 0 ∧ |matrixSubentropy R - matrixSubentropy S| = 0) ↔ R = S := by
  constructor
  · intro h
    exact (distance_zero_iff R S).1 (le_antisymm h.1 (distance_nonneg R S))
  · rintro rfl
    exact ⟨((distance_zero_iff R R).2 rfl).le, by simp⟩

omit [DecidableEq D] in
/-- In dimension at most one any two matrices of unit trace coincide. -/
theorem unit_trace_unique (hd : Fintype.card D ≤ 1) {R S : Matrix D D ℂ}
    (hr : R.trace = 1) (hs : S.trace = 1) : R = S := by
  have : Subsingleton D := Fintype.card_le_one_iff_subsingleton.mp hd
  have entry (P : Matrix D D ℂ) (ht : P.trace = 1) (i : D) : P i i = 1 := by
    change ∑ j, P j j = 1 at ht
    rwa [Finset.sum_eq_single i (fun j _ hj ↦ (hj (Subsingleton.elim j i)).elim)
      (fun h ↦ (h (Finset.mem_univ i)).elim)] at ht
  ext i j
  rw [Subsingleton.elim j i, entry R hr, entry S hs]

/-- The modulus vanishes in dimension one at every admissible radius. -/
theorem one_dimensional_modulus (hn : Fintype.card D = 1) {δ : ℝ} (hδ : 0 ≤ δ) :
    IsGreatest (quantumDifferences D δ) 0 := by
  have ht : (1 : Matrix D D ℂ).trace = 1 := by simp [Matrix.trace_one, hn]
  refine ⟨⟨1, 1, Matrix.PosSemidef.one, ht, Matrix.PosSemidef.one, ht,
    ((distance_zero_iff _ _).2 rfl).le.trans hδ, by simp⟩, ?_⟩
  rintro _ ⟨R, S, _, hr, _, hs, _, rfl⟩
  simp [unit_trace_unique hn.le hr hs]

/-- The pure and maximally mixed plateau attainers have distance exactly the threshold. -/
theorem plateau_pair_distance (m : ℕ) (hn : Fintype.card D = m + 2) {R : Matrix D D ℂ}
    (hR : R.PosSemidef) (ht : R.trace = 1) (hr : R.rank = 1) :
    traceDistance R ((1 / (Fintype.card D : ℝ)) • 1) = uniformError m := by
  apply (aligned_pair_values hn (uniformError_mem m).1 hR ht hr ?_).1
  rw [extremalMatrix_affine, hn]
  have hc : uniformError m / (m + 1 : ℕ) = 1 / (m + 2 : ℕ) := by
    simp only [uniformError, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    field_simp
    ring
  rw [hc, uniformError, sub_sub_cancel, sub_self, Complex.ofReal_zero, zero_smul, add_zero]
  rfl

/-- The unit Lipschitz bound is strict for distinct density matrices. -/
theorem quantum_lipschitz {R S : Matrix D D ℂ} (hR : R.PosSemidef) (hr : R.trace = 1)
    (hS : S.PosSemidef) (hs : S.trace = 1) :
    |matrixSubentropy R - matrixSubentropy S| ≤ traceDistance R S ∧
      (R ≠ S → |matrixSubentropy R - matrixSubentropy S| < traceDistance R S) := by
  by_cases he : R = S
  · subst S
    simp [traceDistance]
  have hd : 2 ≤ Fintype.card D := by
    by_contra! h
    exact he (unit_trace_unique (by omega) hr hs)
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card D = m + 2 := ⟨_, Nat.sub_add_cancel hd |>.symm⟩
  have hpos := lt_of_le_of_ne (distance_nonneg R S) (fun h ↦ he ((distance_zero_iff R S).1 h.symm))
  have hlt := (quantum_continuity_upper m hm hR hr hS hs le_rfl).trans_lt (modulus_lt_radius m hpos)
  exact ⟨hlt.le, fun _ ↦ hlt⟩

/-- In each fixed dimension at least two, every smaller coefficient fails at arbitrarily
small positive trace distance. -/
theorem quantum_lipschitz_sharp (m : ℕ) (hn : Fintype.card D = m + 2) {c ε : ℝ}
    (hc : c < 1) (hε : 0 < ε) :
    ∃ R S : Matrix D D ℂ, R.PosSemidef ∧ R.trace = 1 ∧ S.PosSemidef ∧ S.trace = 1 ∧
      traceDistance R S ∈ Ioo 0 ε ∧
      c * traceDistance R S < |matrixSubentropy R - matrixSubentropy S| := by
  have hevent : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioo (0 : ℝ) (min ε (uniformError m)) :=
    Ioo_mem_nhdsGT_of_mem ⟨le_rfl, lt_min hε (uniform_endpoint_pos m)⟩
  obtain ⟨δ, hδ, hcδ⟩ := (hevent.and ((modulus_div_radius_tendsto_one m).eventually
    (Ioi_mem_nhds hc))).exists
  obtain ⟨p, q, hp, hq, hd, hv⟩ := classical_modulus_attained m hn hδ.1.le
  rw [min_eq_left (hδ.2.le.trans (min_le_right ..))] at hd
  refine ⟨_, _, (diagonal_density hp).1, (diagonal_density hp).2, (diagonal_density hq).1,
    (diagonal_density hq).2, ?_, ?_⟩
  · rw [diagonal_traceDistance, hd]
    exact ⟨hδ.1, hδ.2.trans_le (min_le_left ..)⟩
  · rw [diagonal_traceDistance, hd]
    change c * δ < |classicalSubentropy p - classicalSubentropy q|
    rw [hv]
    exact (lt_div_iff₀ hδ.1).mp hcδ

end Papers.arxiv_2611_30220.SpectralContinuity
