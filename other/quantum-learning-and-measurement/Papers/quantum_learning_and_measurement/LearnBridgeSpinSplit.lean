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

public import Papers.quantum_learning_and_measurement.LearnBridgeSpinSuffix

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Parseval identity after retaining a qubit register
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n m : ℕ} {T a δ : ℝ}

open LastTime
open scoped ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
namespace Spin
open Probe Volterra Joint

variable {l b r t : ℝ} {j : Fin 3} {g : Choice}

open Setting
namespace Register
open UniformSpace
open scoped TensorProduct

/-- `Splits` is given by `inner ℂ v w = inner ℂ (send first v) (send first w) + inner ℂ (send
second v) (send second w)`. -/
def Splits (v w : Joint E (Q H)) :=
  inner ℂ v w = inner ℂ (send first v) (send first w) +
    inner ℂ (send second v) (send second w)

theorem Splits.symm {v w : Joint E (Q H)} (h : Splits v w) : Splits w v := by
  unfold Splits at h ⊢
  have he := congrArg (starRingEnd ℂ) h
  rwa [map_add,inner_conj_symm,inner_conj_symm,inner_conj_symm] at he

theorem Splits.extend (v : Joint E (Q H)) (h : ∀ x y, Splits v (atom x y))
    (w : Joint E (Q H)) : Splits v w := by
  have hh : innerSL ℂ v =
      (innerSL ℂ (send first v)).comp (send first) +
      (innerSL ℂ (send second v)).comp (send second) := by
    apply Joint.ext
    intro x y
    exact h x y
  exact DFunLike.congr_fun hh w

theorem splits_pure (v w : E) (x y : Q H) : Splits (atom v x) (atom w y) := by
  simp only [Splits,send_atom,fst_apply,snd_apply]
  simp only [atom,Completion.inner_coe,TensorProduct.inner_tmul,
    inner_apply,mul_add]

theorem splits_all (v w : Joint E (Q H)) : Splits v w :=
  Splits.extend v (fun x y => (Splits.extend (atom x y)
    (fun z u => splits_pure x z y u) v).symm) w

theorem mass_split (v : Joint E (Q H)) :
    ‖v‖^2 = ‖send first v‖^2 + ‖send second v‖^2 := by
  have h := congrArg RCLike.re (show inner ℂ v v = _ from (splits_all v v))
  rw [map_add,inner_self_eq_norm_sq,inner_self_eq_norm_sq,inner_self_eq_norm_sq] at h
  exact h


end Register
end Spin
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
