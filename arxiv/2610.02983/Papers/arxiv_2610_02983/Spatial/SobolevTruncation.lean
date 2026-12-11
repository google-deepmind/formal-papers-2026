module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Lü and Yu Wang, "From Continuous to
   Fully Discrete Carleman Estimates: A Transfer Principle for Parabolic Schemes",
   arXiv:2610.02983v2, https://arxiv.org/abs/2610.02983v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Copyright (c) 2026 Yu Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yu Wang
-/

public import Papers.arxiv_2610_02983.Continuous.SobolevGraph

/-! Restriction to lower Sobolev order preserves the actual scalar L² class.
Thus the original H^(2m) elliptic bound supplies the H^m bound used in transfer. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983
namespace WeakSobolevJet
variable {d m n : ℕ} {ν : Measure (SpatialCoordinates d)}
  [IsFiniteMeasureOnCompacts ν] {S : Set (SpatialCoordinates d)}

/-- The linear truncation of a weak jet to its derivative components of order at most m. -/
@[expose]
def truncate (h : m ≤ n) : WeakSobolevJet d n ν S →ₗ[ℝ] WeakSobolevJet d m ν S where
  toFun u := ⟨fun k => u.val ⟨k.val, lt_of_lt_of_le k.isLt (Nat.succ_le_succ h)⟩, by
    intro k α i
    exact u.property ⟨k.val, lt_of_lt_of_le k.isLt h⟩ α i⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem truncate_value (h : m ≤ n) (u : WeakSobolevJet d n ν S) :
    value (truncate h u) = value u := rfl

theorem norm_truncate_le (h : m ≤ n) (u : WeakSobolevJet d n ν S) :
    ‖truncate h u‖ ≤ ‖u‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr
  intro k
  exact norm_le_pi_norm u.val ⟨k.val, lt_of_lt_of_le k.isLt (Nat.succ_le_succ h)⟩

end WeakSobolevJet

variable {d m n : ℕ} {ν : Measure (SpatialCoordinates d)}
  [IsFiniteMeasureOnCompacts ν] [IsLocallyFiniteMeasure ν]
  {S : Set (SpatialCoordinates d)} (hS : IsOpen S) (hν : ∀ᵐ x ∂ν, x ∈ S)
  {D : Submodule ℝ (Lp ℝ 2 ν)}

omit [IsLocallyFiniteMeasure ν] in
theorem sobolevSubspace_mono (h : m ≤ n) :
    sobolevSubspace d n ν S ≤ sobolevSubspace d m ν S := by
  rintro v ⟨u, rfl⟩
  exact ⟨WeakSobolevJet.truncate h u, WeakSobolevJet.truncate_value h u⟩

theorem domainSobolevJet_norm_mono (h : m ≤ n)
    (hm : D ≤ sobolevSubspace d m ν S) (hn : D ≤ sobolevSubspace d n ν S) (v : D) :
    ‖domainSobolevJet hS hν hm v‖ ≤ ‖domainSobolevJet hS hν hn v‖ := by
  have he : domainSobolevJet hS hν hm v =
      WeakSobolevJet.truncate h (domainSobolevJet hS hν hn v) := by
    apply WeakSobolevJet.value_injective hS hν
    simp only [WeakSobolevJet.truncate_value, domainSobolevJet_value]
  rw [he]
  exact WeakSobolevJet.norm_truncate_le h _

/-- No extra H^m elliptic assumption is needed: A1 at order 2m implies it. -/
theorem elliptic_bound_lower_order (h : m ≤ n)
    (hm : D ≤ sobolevSubspace d m ν S) (hn : D ≤ sobolevSubspace d n ν S)
    (A : D →ₗ[ℝ] Lp ℝ 2 ν) (C : ℝ)
    (hell : ∀ v : D, ‖domainSobolevJet hS hν hn v‖ ≤ C * ‖A v‖) :
    ∀ v : D, ‖domainSobolevJet hS hν hm v‖ ≤ C*‖A v‖ :=
  fun v => (domainSobolevJet_norm_mono hS hν h hm hn v).trans (hell v)

end Papers.arxiv_2610_02983
