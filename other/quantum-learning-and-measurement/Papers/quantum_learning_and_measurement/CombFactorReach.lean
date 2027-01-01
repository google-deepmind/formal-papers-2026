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

public import Papers.quantum_learning_and_measurement.CombFactorDevice

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Physical controls with references required only on reachable inputs

When an earlier exposure leaves its reference in a proper subspace,
the omitted-drive conditions need only hold for the inputs that can
actually occur there. The active evolution is still an ordinary linear
transfer on the ambient space.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Finset Band
open scoped Matrix Topology ComplexConjugate InnerProductSpace ComplexOrder
variable {P : List Port} {G R : Register} {κ : ℝ}

variable {A B C I O F : Register}

/-- Fields of `Controlled` for physical controls with references required only on reachable
inputs: `active`, `reference`. -/
structure Controlled (u : Update A B) (S : Set (Ket A)) {V : Type}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (D : Dynamics V)
    (enter : Ket A →ₗᵢ[ℂ] V) (emit : V →ₗᵢ[ℂ] Ket B) : Prop where
  /-- `Controlled.active` has type `∀ x, ∃ ψ, PathData D (enter x) ψ ∧ ∀ z, act (u.active z) x =
  emit (D.output ψ z)`. -/
  active : ∀ x, ∃ ψ, PathData D (enter x) ψ ∧ ∀ z, act (u.active z) x = emit (D.output ψ z)
  /-- `Controlled.reference` in physical controls with references required only on reachable
  inputs. -/
  reference : ∀ r ∈ S, ∃ e w, ReferenceData D (enter r) e w ∧
    act u.rest r = emit (e D.T) ∧ u.charge r = D.cost w

/-- The set of legal reference inputs is allowed to change between
stages. The predicate covers a serial composition inside each turn. -/
inductive Allowed : (A B : Register) → Update A B → Set (Ket A) → Prop where
  | free {A B : Register} {M : Matrix B A ℂ} (h : Isometric M) (S : Set (Ket A)) :
      Allowed A B (.free M) S
  | exposure {A B : Register} {u : Update A B} {S : Set (Ket A)}
      {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
      {D : Dynamics V} {enter : Ket A →ₗᵢ[ℂ] V} {emit : V →ₗᵢ[ℂ] Ket B}
      (h : Controlled u S D enter emit) : Allowed A B u S
  | seq {A B C : Register} {u : Update A B} {v : Update B C}
      {S : Set (Ket A)} {T : Set (Ket B)} (hu : Allowed A B u S)
      (hv : Allowed B C v T) (hr : Set.MapsTo (act u.rest) S T) :
      Allowed A C (u.thenDo v) S
  | idle {A B I O F : Register} {u : Update A B} {S : Set (Ket A)} {T : Set (Ket I)}
      (hu : Allowed A B u S) (i : I ≃ F × A) (o : O ≃ F × B)
      (hr : ∀ r ∈ T, ∀ f, columnSlice i r f ∈ S) : Allowed I O (u.idle i o) T

theorem Built.allowed {u : Update A B} (h : Built A B u) : Allowed A B u Set.univ := by
  induction h with
  | free h => exact .free h _
  | @exposure A B u V _ _ _ D enter emit h =>
    refine .exposure (D := D) (enter := enter) (emit := emit) ⟨?_,?_⟩
    · intro x
      obtain ⟨ψ,_,_,ha,_,he,_,_⟩ := h x
      exact ⟨ψ,ha,he⟩
    · intro r _
      obtain ⟨_,e,w,_,hr,_,he,hc⟩ := h r
      exact ⟨e,w,hr,he,hc⟩
  | seq _ _ hu hv => exact .seq hu hv (fun _ _ => trivial)
  | idle _ i o hu => exact .idle hu i o (fun _ _ _ => trivial)

/-- Fields of `ValidOn` for physical controls with references required only on reachable inputs:
`regular`, `isometry`, `reference`, `estimate`. -/
structure ValidOn (u : Update A B) (S : Set (Ket A)) : Prop where
  /-- `ValidOn.regular` has type `∀ i j, Regular (fun z => u.active z i j)`. -/
  regular : ∀ i j, Regular (fun z => u.active z i j)
  /-- `ValidOn.isometry` has type `∀ x, Isometric (u.active (edge x))`. -/
  isometry : ∀ x, Isometric (u.active (edge x))
  /-- `ValidOn.reference` has type `∀ r ∈ S, ‖act u.rest r‖^2 = ‖r‖^2`. -/
  reference : ∀ r ∈ S, ‖act u.rest r‖^2 = ‖r‖^2
  /-- `ValidOn.estimate` in physical controls with references required only on reachable inputs.
  -/
  estimate : ∀ x r, r ∈ S → ∀ y : ℝ, 0 < y →
    potential y (act (u.active y) x) (act u.rest r) ≤ potential y x r + u.charge r

variable {u : Update A B} {S : Set (Ket A)}
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {D : Dynamics V} {enter : Ket A →ₗᵢ[ℂ] V} {emit : V →ₗᵢ[ℂ] Ket B}

theorem Controlled.valid (h : Controlled u S D enter emit) : ValidOn u S := by
  constructor
  · intro i j
    obtain ⟨ψ,hs,he⟩ := h.active (basisKet j)
    have hx := hs.normalized ((enter.norm_map _).trans (basisKet_norm j))
    let L : V →L[ℂ] ℂ := (EuclideanSpace.proj i).comp emit.toContinuousLinearMap
    have heq (z : ℂ) : u.active z i j = L (D.output ψ z) := by
      rw [← act_basisKet (u.active z) j i, he]
      rfl
    simp_rw [heq]
    refine ⟨fun z hz => L.differentiableAt.comp z (hx.output_diff hz),
      fun z _ => L.continuous.continuousAt.comp hx.output_cont.continuousAt, 1, ?_⟩
    intro z hz
    rw [Dynamics.output_eq hz]
    exact (PiLp.norm_apply_le (emit (ψ z D.T)) i).trans
      ((emit.norm_map _).le.trans (hx.contract hz ⟨D.T0, le_rfl⟩))
  · intro x
    apply isometric_of_unit
    intro v hv
    obtain ⟨ψ,hs,he⟩ := h.active v
    rw [he, Dynamics.output_eq (edge_re x).ge, emit.norm_map]
    exact (hs.normalized ((enter.norm_map v).trans hv)).edge_norm x
  · intro r hr
    obtain ⟨e,_,hf,he,_⟩ := h.reference _ hr
    rw [he, emit.norm_map, hf.norm _ ⟨D.T0,le_rfl⟩, enter.norm_map]
  · intro x r hr y hy
    obtain ⟨ψ,hs,he⟩ := h.active x
    obtain ⟨e,w,hf,hr',hc⟩ := h.reference _ hr
    have hp := potential_step hs hf hy
    rw [potential_isometry] at hp
    rw [he, hr', Dynamics.output_eq (show 0 ≤ (y : ℂ).re from hy.le),
      potential_isometry, hc]
    exact hp

end QuantumLearning.CombFactor

end

end Papers.quantum_learning_and_measurement
