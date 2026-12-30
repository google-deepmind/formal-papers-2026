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

public import Papers.quantum_learning_and_measurement.LearnBridgeRelative

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A single finite list of directions covering every possible state

A coarse net of density matrices lets one preselect all quadrature
moments. For each true state the statistical union bound will use just
one small net from this list.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block.Learn

variable {D : Type*} [Fintype D] [DecidableEq D] {ρ X H : Mat D} {v : Vec D} {a δ : ℝ}

/-- `reference` is given by `ρ + a • (1 : Mat D)`. -/
def reference (ρ : Mat D) (a : ℝ) := ρ + a • (1 : Mat D)

omit [Fintype D] in
theorem reference_nonneg [Finite D] (hρ : 0 ≤ ρ) (ha : 0 ≤ a) : 0 ≤ reference ρ a := by
  let _ := Fintype.ofFinite D
  exact add_nonneg hρ (smul_nonneg ha zero_le_one)

theorem reference_unit (hρ : 0 ≤ ρ) (ha : 0 < a) : IsUnit (reference ρ a) := by
  apply CStarAlgebra.isUnit_of_le (a • (1 : Mat D)) (le_add_of_nonneg_left hρ)

omit [DecidableEq D] in
theorem mass_add (E F X : Mat D) : mass (E+F) X = mass E X + mass F X := by
  rw [mass, mass, mass, add_mul, trace_add, Complex.add_re]

theorem ray_reference (ρ : Mat D) (a : ℝ) (hv : ‖v‖ = 1) :
    mass (ray v) (reference ρ a) = mass (ray v) ρ + a := by
  rw [mass_comm, reference, mass_add, mass_smul, mass_comm ρ, mass_comm 1, ray_one, hv,
    one_pow, mul_one]

theorem ray_near (hx : 0 ≤ X) (h : ‖ρ - X‖ ≤ a) (hv : ‖v‖ = 1) :
    mass (ray v) (reference ρ a) ≤ 2 * mass (ray v) (reference X a) := by
  have hn := (ray_norm (ρ-X) hv).trans h
  rw [mass_comm, mass_sub, mass_comm ρ, mass_comm X] at hn
  rw [ray_reference _ _ hv, ray_reference _ _ hv]
  linarith [(abs_le.mp hn).2, mass_nonneg (ray_nonneg v) hx]

theorem nearby_tests (hρ : 0 ≤ ρ) (h : ‖ρ - X‖ ≤ a)
    (hh : IsSelfAdjoint H) (hd : 0 ≤ δ)
    (hp : ∀ x : Vec D, ‖x‖ = 1 →
      |mass (ray x) H| ≤ 2 * (2 * δ) * mass (ray x) (reference X a)) :
    -((8 * δ) • reference ρ a) ≤ H ∧ H ≤ (8 * δ) • reference ρ a := by
  have ha := (norm_nonneg _).trans h
  apply interval_rays hh (reference_nonneg hρ ha).isSelfAdjoint
  intro x hv
  refine (hp _ hv).trans ?_
  rw [norm_sub_rev] at h
  have hnear := ray_near hρ h hv
  calc
    _ ≤ 2 * (2 * δ) * (2 * mass (ray x) (reference ρ a)) := by gcongr
    _ = _ := by ring

theorem mixed_approx (D : Type*) [Fintype D] [DecidableEq D] (ha : 0 < a) :
    ∃ C : Set (Mat D), C.Finite ∧ (∀ X ∈ C, Mixed X) ∧
      ∀ ρ : Mat D, Mixed ρ → ∃ X ∈ C, ‖ρ - X‖ ≤ a := by
  have ht : TotallyBounded {X : Mat D | Mixed X} := by
    apply (isCompact_closedBall (0 : Mat D) 1).totallyBounded.subset
    intro X hx
    change Mixed X at hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_trace hx.1).trans (by rw [hx.2, Complex.one_re])
  obtain ⟨C, hC, hf, hc⟩ := Metric.finite_approx_of_totallyBounded ht a ha
  refine ⟨C, hf, fun _ h => hC h, ?_⟩
  intro ρ hρ
  obtain ⟨X, hX, hb⟩ := Set.mem_iUnion₂.mp (hc hρ)
  rw [Metric.mem_ball, dist_eq_norm] at hb
  exact ⟨X, hX, hb.le⟩

theorem uniform_tests (D : Type*) [Fintype D] [DecidableEq D] (ha : 0 < a) :
    ∃ F : Finset (Vec D), (∀ v ∈ F, ‖v‖ = 1) ∧
    ∀ ρ : Mat D, Mixed ρ → ∃ S ⊆ F, S.card ≤ 9 ^ (2 * Fintype.card D) ∧
      ∀ H : Mat D, IsSelfAdjoint H → ∀ δ : ℝ, 0 ≤ δ →
      (∀ x ∈ S, |mass (ray x) H| ≤ δ * (mass (ray x) ρ + a)) →
      -((8 * δ) • reference ρ a) ≤ H ∧ H ≤ (8 * δ) • reference ρ a := by
  classical
  obtain ⟨C, hf, hm, hc⟩ := mixed_approx D ha
  let := hf.fintype
  choose S hsize hv hp using fun X : C =>
    relative_net (reference_nonneg (hm X X.property).1 ha.le)
      (reference_unit (hm X X.property).1 ha)
  refine ⟨univ.biUnion S, ?_, ?_⟩
  · intro v h
    obtain ⟨X, _, hX⟩ := mem_biUnion.mp h
    exact hv X _ hX
  intro ρ hρ
  obtain ⟨Y, hy, hn⟩ := hc _ hρ
  let X : C := ⟨Y, hy⟩
  refine ⟨S X, fun _ h => mem_biUnion.mpr ⟨X, mem_univ _, h⟩, hsize _, ?_⟩
  intro H hh δ hd he
  apply nearby_tests (X := Y) hρ.1 hn hh hd
  have hh' := hp X H hh (2 * δ) (by positivity)
  suffices ∀ x ∈ S X, |mass (ray x) H| ≤ 2 * δ * mass (ray x) (reference Y a) from
    fun v _ => hh' this v
  intro x hx
  refine (he x hx).trans ?_
  have hv' := hv X x hx
  rw [← ray_reference _ _ hv', mul_comm 2 δ, mul_assoc]
  exact mul_le_mul_of_nonneg_left (ray_near (hm Y hy).1 hn hv') hd


end QuantumLearning.Block.Learn
end

end Papers.quantum_learning_and_measurement
