/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.KerrExperiment

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# An open interval of radial distances extending across the outer horizon
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow.Infall

open Set Filter Topology


/-- `length` is given by `R - horizon a`. -/
def length (a R : ℝ) := R - horizon a
/-- `pot` is given by `radial a e l q (R-x)`. -/
def pot (a R e l q x : ℝ) := radial a e l q (R-x)

/-- Fields of `Interval` for an open interval of radial distances extending across the outer
horizon: `last`, `positive`, `potential`. -/
structure Interval (a R e l q : ℝ) (s : Set ℝ) : Prop extends Domain s where
  /-- `Interval.last` has type `length a R ∈ s`. -/
  last : length a R ∈ s
  /-- `Interval.positive` has type `∀ x ∈ s, 0 < R-x`. -/
  positive : ∀ x ∈ s, 0 < R-x
  /-- `Interval.potential` has type `∀ x ∈ s, 0 < pot a R e l q x`. -/
  potential : ∀ x ∈ s, 0 < pot a R e l q x
variable {a R e l q x t : ℝ} {s : Set ℝ} {z : ℝ → ℝ}

theorem length_pos (p : Permit a R e l q) : 0 < length a R :=
  sub_pos.mpr ((horizon_bounds a).2.trans_lt p.start)

theorem covers (p : Permit a R e l q) : ∃ s, Interval a R e l q s := by
  let S := {y : ℝ | 0 < R-y ∧ 0 < pot a R e l q y}
  have h : IsOpen S :=
    (isOpen_lt (continuous_const (y:=(0:ℝ))) (show Continuous (fun y : ℝ => R-y) by fun_prop)).inter
      (isOpen_lt (continuous_const (y:=(0:ℝ))) (show Continuous (pot a R e l q) by
        unfold pot radial
        fun_prop))
  have safe : Icc 0 (length a R) ⊆ S := by
    rintro y ⟨h₁,h₂⟩
    have hr : R-y ∈ Icc (horizon a) R := ⟨by unfold length at h₂; linarith, sub_le_self _ h₁⟩
    exact ⟨lt_of_lt_of_le zero_lt_one ((horizon_bounds a).1.trans hr.1),no_zero p hr⟩
  have hl := length_pos p
  obtain ⟨u,v,hu,hv⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (h.mem_nhds (safe (left_mem_Icc.mpr hl.le)))
  obtain ⟨w,b,hw,hb⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (h.mem_nhds (safe (right_mem_Icc.mpr hl.le)))
  have both : Ioo u b ⊆ S := by
    rintro y ⟨hy,hy'⟩
    rcases lt_or_ge y 0 with n|n
    · exact hv ⟨hy,n.trans hu.2⟩
    rcases le_or_gt y (length a R) with g|g
    · exact safe ⟨n,g⟩
    · exact hb ⟨hw.1.trans g,hy'⟩
  exact ⟨Ioo u b,⟨⟨isOpen_Ioo,convex_Ioo _ _,hu.1,hl.trans hw.2⟩,
    ⟨hu.1.trans hl,hw.2⟩,fun _ ht => (both ht).1,fun _ ht => (both ht).2⟩⟩

end QuantumLearning.Tidal.Flow.Infall


end

end Papers.quantum_learning_and_measurement
