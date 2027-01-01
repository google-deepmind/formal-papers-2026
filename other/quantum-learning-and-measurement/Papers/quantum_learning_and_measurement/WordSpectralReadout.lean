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

public import Papers.quantum_learning_and_measurement.WordSpectralBlockPhase

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Read a label and discard the private register after one isometry
-/

noncomputable section
namespace QuantumLearning.WordSpectral

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.GatePair
    QuantumLearning.CombFactor
open scoped Kronecker

variable {n q d : Type} [Fintype n] [Fintype q] [Fintype d] {x y : Ket n} {u v : Ket q}

variable {Ω : Type} {o : Ω → Type}

/-- `discard` is given by `Matrix.of fun i j => ∑ k, z (⟨w,i⟩,k) * conj (z (⟨w,j⟩,k))`. -/
def discard (z : Ket ((Σ w, o w) × d)) (w : Ω) : Mat (o w) :=
  Matrix.of fun i j => ∑ k, z (⟨w,i⟩,k) * conj (z (⟨w,j⟩,k))

lemma discard_product [Finite Ω] [∀ w, Finite (o w)] (z : Output o) (h : ‖x‖ = 1) (w : Ω) :
    discard (tensorKet z x) w = reduced z w := by
  let _ : ∀ w, Fintype (o w) := fun w => Fintype.ofFinite (o w)
  let _ := Fintype.ofFinite Ω
  have hh := of_norm h
  simp only [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Pi.star_apply,
    Complex.star_def] at hh
  ext i j
  simp only [discard,reduced,tensorKet,Matrix.of_apply,WithLp.ofLp_toLp,map_mul]
  calc
    _ = z ⟨w,i⟩ * conj (z ⟨w,j⟩) * ∑ k, x k * conj (x k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [hh,mul_one]

variable [DecidableEq n] [Fintype Ω] [∀ w, Fintype (o w)]

/-- `Reproduces` is given by `∃ R : Matrix ((Σ w, o w) × Bool × n) n ℂ, Rᴴ * R = 1 ∧ (∀ w, discard
(act R x) w = reduced u w) ∧ (∀ w, discard (act R y) w = reduced v w)`. -/
def Reproduces (x y : Ket n) (u v : Output o) :=
  ∃ R : Matrix ((Σ w, o w) × Bool × n) n ℂ, Rᴴ * R = 1 ∧
    (∀ w, discard (act R x) w = reduced u w) ∧ (∀ w, discard (act R y) w = reduced v w)

lemma readout {a b c : Output o} (h : Transforms x y a b) (he : ∀ w, reduced b w = reduced c w) :
    Reproduces x y a c := by
  obtain ⟨R,s,t,hr,hs,ht,hx,hy⟩ := h
  exact ⟨R,hr,fun w => by rw [hx,discard_product a hs],
    fun w => by rw [hy,discard_product b ht,he]⟩

end QuantumLearning.WordSpectral


end

end Papers.quantum_learning_and_measurement
