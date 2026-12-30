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

public import Papers.quantum_learning_and_measurement.LearnBridgeGaussian
public import Papers.quantum_learning_and_measurement.BlockNormBounds

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact nearest physical process in the tester norm

Compactness follows inductively by taking the image of the compact
set of earlier process matrices through the one-turn extension map.
The minimization applies to arbitrary raw reports.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block.Learn

open Last Lower
open scoped Kronecker

universe u

variable {T A B : Type u} [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B]
  {pre : Earlier T} {X Y H : Mat (B × T × A)}

theorem compact_cone_slice {D : Type*} [Fintype D] {S : Set (Mat D)}
    (hc : IsClosed S) (hp : ∀ X ∈ S, 0 ≤ X) (ht : ∀ X ∈ S, Matrix.trace X =
        (Fintype.card D : ℂ)) : IsCompact S := by
  classical
  apply (isCompact_closedBall (0 : Mat D) (Fintype.card D)).of_isClosed_subset hc
  intro X hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_le_trace (hp X hx)).trans (by rw [ht X hx, Complex.natCast_re])

omit [Fintype T] [DecidableEq T] [Nonempty T] [Nonempty A] [Nonempty B] [DecidableEq B] [Fintype A]
    in
theorem closed_extension {D : Type u} [Finite D]
    {S : Set (Mat T)} (hS : IsCompact S) (B : Type u) [Fintype B]
    {f : Mat D → Mat (T × A)} (hf : Continuous f) :
    IsClosed {X | 0 ≤ X ∧ ∃ W ∈ S, f X = (Fintype.card B : ℂ) • (W ⊗ₖ (1 : Mat A))} := by
  classical
  let _ := Fintype.ofFinite D
  let g := fun W : Mat T => (Fintype.card B : ℂ) • (W ⊗ₖ (1 : Mat A))
  have hg : Continuous g := by
    apply continuous_matrix
    intro i j
    change Continuous (fun W : Mat T => (Fintype.card B : ℂ) * (W i.1 j.1 * (1 : Mat A) i.2 j.2))
    fun_prop
  have he : {X | 0 ≤ X ∧ ∃ W ∈ S, f X = (Fintype.card B : ℂ) • (W ⊗ₖ (1 : Mat A))} =
      Set.Ici 0 ∩ f ⁻¹' (g '' S) := by
    ext X
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ici, Set.mem_preimage,
      Set.mem_image, g]
    simp only [eq_comm]
  rw [he]
  exact isClosed_Ici.inter ((hS.image hg).isClosed.preimage hf)

theorem compact_earlier (pre : Earlier T) : IsCompact {X | pre.Valid X} := by
  induction pre with
  | nil =>
    simp only [Earlier.Valid, Set.ofPred_eq_eq_singleton]
    exact isCompact_singleton
  | turn prev A B ih =>
    apply compact_cone_slice _ _ (fun _ h => Earlier.Valid.trace h)
    · simp only [Earlier.Valid]
      apply closed_extension ih B
      apply continuous_matrix
      intro i j
      simp only [Last.discard, of_apply]
      fun_prop
    · intro X hx
      change (prev.turn A B).Valid X at hx
      rw [Earlier.Valid] at hx
      exact hx.1

omit [Nonempty A] [Nonempty B] in
omit [DecidableEq B] [Fintype A] in
theorem compact_physical [Finite A] (pre : Earlier T) :
    IsCompact {X : Mat (B × T × A) | pre.Deterministic X} := by
  classical
  let _ := Fintype.ofFinite A
  apply compact_cone_slice (S := {X : Mat (B × T × A) | pre.Deterministic X})
    _ (fun _ h => h.1) (fun _ h => Earlier.Deterministic.trace h)
  apply closed_extension (compact_earlier pre) B
  apply continuous_matrix
  intro i j
  simp only [traceOut, of_apply]
  fun_prop

omit [Nonempty A] [Nonempty B] in
omit [Fintype A] in
theorem physical_one [Finite A] (pre : Earlier T) : pre.Deterministic (1 : Mat (B × T × A)) := by
  let _ := Fintype.ofFinite A
  exact pre.of_device ⟨zero_le_one, traceOut_one⟩

omit [DecidableEq B] in
theorem nearest_exists (pre : Earlier T) (H : Mat (B × T × A)) :
    ∃ Y, pre.Deterministic Y ∧
      ∀ X, pre.Deterministic X → pre.dist H Y ≤ pre.dist H X := by
  classical
  obtain ⟨Y, hy, hm⟩ := (compact_physical (A := A) (B := B) pre).exists_isMinOn
    ⟨1, physical_one pre⟩ (pre.dist_continuous H).continuousOn
  exact ⟨Y, hy, fun _ h => hm h⟩

/-- `nearest` is given by `Classical.choose (nearest_exists pre H)`. -/
def nearest (pre : Earlier T) (H : Mat (B × T × A)) :=
  Classical.choose (nearest_exists pre H)

omit [DecidableEq B] in
theorem nearest_physical (pre : Earlier T) (H : Mat (B × T × A)) :
    pre.Deterministic (nearest pre H) := by
  classical
  exact (Classical.choose_spec (nearest_exists pre H)).1

omit [DecidableEq B] in
theorem nearest_bound (hx : pre.Deterministic X) (H : Mat (B × T × A)) :
    pre.dist X (nearest pre H) ≤ 2 * pre.dist H X := by
  classical
  have h := (Classical.choose_spec (nearest_exists pre H)).2 X hx
  refine (pre.dist_triangle X H _).trans ?_
  rw [pre.dist_symm X, two_mul]
  exact add_le_add_right h _


end QuantumLearning.Block.Learn
end

end Papers.quantum_learning_and_measurement
