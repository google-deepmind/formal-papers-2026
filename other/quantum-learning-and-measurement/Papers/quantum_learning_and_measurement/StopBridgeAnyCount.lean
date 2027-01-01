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

public import Papers.quantum_learning_and_measurement.StopBridgeCountUpper

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Matrix QuantumLearning.CombFactor Finset Module
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Operations
open Phase.UnitaryMemory

variable {n a b e h k s d r : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
  [Fintype h] [DecidableEq h] [Fintype k] [DecidableEq k] [Fintype s] [DecidableEq s]
  [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r]
  {m p : ℕ} {f : (Fin p → ℝ) → Mat n} {A : Option (Fin p) → Mat n}
namespace Queries

variable {H : Fin p → Mat n} {Θ Ψ : Operation n n} {X R : Mat n}

omit [DecidableEq n] [DecidableEq a] [Fintype b] [DecidableEq b] [DecidableEq h] in
theorem no_query (K : Matrix (b × h) (Slots 0 n × a) ℂ) (U V : Mat n) :
    returned K U = returned K V := by
  have he : channelOutput K U = channelOutput K V := by
    ext i j
    simp [channelOutput,productKet]
  rw [returned,returned,he]

variable [Nonempty n]

theorem Full.required (hf : Full H) (hs : Sensor f (tangent H))
    (hp : Preserves Θ) (hr : Requests m f LinearMap.id (shifts (Θ ∘ H))) :
    Transforms m H (Θ ∘ H) := by
  by_cases hm : 0 < m
  · exact (unitary_iff hs hm hf.hermitian (fun i => hp _ (hf.hermitian i))).mp hr
  have he : m = 0 := by omega
  subst m
  obtain ⟨_,_,K,_,_,hd⟩ := hr
  refine ⟨LinearMap.id,⟨rfl,maximally_entangled⟩,fun i => ?_⟩
  rw [Nat.cast_zero,zero_smul]
  apply (commutator_iff Matrix.isHermitian_zero (hp _ (hf.hermitian i))).mp
  apply LinearMap.ext
  intro X
  have h : (shifts (Θ ∘ H) i) X = 0 := by
    have hd' := hd i X
    have he' : (fun t : ℝ => returned K (f (Pi.single i t)) X) =
        fun _ => returned K 1 X := funext fun _ => by rw [no_query K _ 1]
    rw [he'] at hd'
    exact hd'.unique (hasDerivAt_const (0:ℝ) _)
  change infinitesimal 0 X = shifts (Θ ∘ H) i X
  rw [h]
  simp [infinitesimal]

theorem Full.sufficient (hf : Full H) (hs : Sensor f (tangent H))
    (hp : Preserves Θ) (hm : 0 < m) {c : ℂ} (hu : UCP (proposal m c Θ)) :
    Requests m f LinearMap.id (shifts (Θ ∘ H)) :=
  (unitary_iff hs hm hf.hermitian (fun i => hp _ (hf.hermitian i))).mpr
    (hf.proposal_transforms hm hu)

end Queries
end Phase.Operations
end

end Papers.quantum_learning_and_measurement
