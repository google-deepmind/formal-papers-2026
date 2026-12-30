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

public import Papers.quantum_learning_and_measurement.BlockDynamics
public import Papers.quantum_learning_and_measurement.BlockPortAction

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Density-valued laboratory operations

An isometry is a one-outcome instrument. Tensoring any instrument with
a private identity register preserves completeness by continuity of the
amplification map. This gives all the physical port actions used below.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

universe u v w

open MeasureTheory
namespace Last

variable {B P M : Type u} [Fintype B] [DecidableEq B] [Fintype P] [DecidableEq P]
  [Fintype M] [DecidableEq M]
  {r k n : ℕ} {Ω : Type v} [MeasurableSpace Ω]
  {ρ : Mat (B × P) → Mat M} {p : Source B P → Set Ω → ℝ}
  {N G T C R A : Type u} [Fintype N] [DecidableEq N] [Fintype G]
  [Fintype T] [DecidableEq T] [Fintype C] [DecidableEq C] [Nonempty C]
  [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A]

namespace Dynamics

theorem weaken (h : Dynamics r k n ρ p) (m : ℕ) : Dynamics r k (n + m) ρ p := by
  induction h with
  | emit y => exact .emit y
  | @final R _ _ k n σ q room next ih =>
    rw [show n + 1 + m = n + m + 1 by omega]
    exact .final room ih
  | reset σ hs ht next ih => exact .reset σ hs ht ih
  | branch μ K hi ht hq next ih => exact .branch μ K hi ht hq ih

theorem isometry (V : Matrix N M ℂ) (hv : Vᴴ * V = 1)
    (next : Dynamics r k n (fun X => V * ρ X * Vᴴ) p) :
    Dynamics r k n ρ p := by
  let μ : Measure PUnit.{v+1} := Measure.dirac PUnit.unit
  have : IsProbabilityMeasure μ := by unfold μ; infer_instance
  have h : Dynamics r k n ρ (fun X s => ∫ _ : PUnit.{v+1}, p X s ∂μ) := by
    apply Dynamics.branch (q := fun _ => p) (G := PUnit.{u+1}) μ (fun _ _ => V)
    · exact integrable_const _
    · simp [hv]
    · exact fun _ _ _ => integrable_const _
    · intro i
      simpa [instrument] using next
  simpa using h

theorem routing (f : M ≃ N)
    (next : Dynamics r k n (fun X => route f (ρ X)) p) :
    Dynamics r k n ρ p := by
  apply isometry (perm f) (perm_iso f)
  simpa only [permute] using next

theorem local_branch {σ : Mat (B × P) → Mat (T × M)}
    {I : Type v} [MeasurableSpace I] (μ : Measure I) [IsProbabilityMeasure μ]
    (K : I → G → Matrix N M ℂ)
    (hi : Integrable (fun i => ∑ g, (K i g)ᴴ * K i g) μ)
    (ht : ∫ i, ∑ g, (K i g)ᴴ * K i g ∂μ = 1)
    {q : I → Source B P → Set Ω → ℝ}
    (hq : ∀ X s, MeasurableSet s → Integrable (fun i => q i X s) μ)
    (next : ∀ i, Dynamics r k n
      (fun X => instrument (fun g => onRight T (K i g)) (σ X)) (q i)) :
    Dynamics r k n σ (fun X s => ∫ i, q i X s ∂μ) := by
  let A : Mat M →ₗ[ℝ] Mat (T × M) :=
    { toFun := onRight T
      map_add' := fun X Y => by ext; simp [onRight, mul_add]
      map_smul' := fun c X => by ext; simp [onRight, mul_left_comm] }
  let L := A.toContinuousLinearMap
  have he (i : I) : (∑ g, (onRight T (K i g))ᴴ * onRight T (K i g)) =
      L (∑ g, (K i g)ᴴ * K i g) := by
    change _ = onRight T _
    rw [← onRight_sum]
    exact sum_congr rfl fun g _ => by
      rw [onRight, onRight, conjTranspose_kronecker, ← mul_kronecker_mul,
        conjTranspose_one, one_mul]
  refine .branch μ (fun i g => onRight T (K i g)) ?_ ?_ hq next
  · simp_rw [he]
    exact L.integrable_comp hi
  · simp_rw [he]
    rw [L.integral_comp_comm hi, ht]
    change (1 : Mat T) ⊗ₖ (1 : Mat M) = (1 : Mat (T × M))
    exact one_kronecker_one

variable {τ : Mat (B × P) → Mat ((T × M) × A × R)}

theorem port (next : Dynamics r k n (fun X => earlierAction C (τ X)) p) :
    Dynamics r k n τ p := by
  apply routing (Equiv.prodProdProdComm T M A R)
  apply isometry (addPair (T × A) (M × R) C) (addPair_iso _ _ _)
  exact routing (returnPair _ _ _ _) next

theorem last_port (pack : T × A ≃ P) (room : k < r)
    (next : Dynamics r (k + 1) n (fun X => finalAction pack X (τ X)) p) :
    Dynamics r k (n + 1) τ p := by
  apply routing ((Equiv.prodProdProdComm T M A R).trans
      (Equiv.prodCongr pack (Equiv.refl (M × R))))
  apply final room
  exact routing (swapHead B M R) next

end Dynamics
end Last


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
