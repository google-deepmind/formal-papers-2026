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

public import Papers.quantum_learning_and_measurement.WordSpectralResidual

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A single isometry for either promise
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

lemma inhabits (h : ‖x‖ = 1) : Nonempty n := by
  by_contra! hn
  have he : x = 0 := by ext i; exact isEmptyElim i
  rw [he,norm_zero] at h
  exact zero_ne_one h

variable [DecidableEq n]

/-- `Transforms` is given by `∃ (R : Matrix (q × Bool × n) n ℂ) (s t : Ket (Bool × n)), Rᴴ * R = 1
∧ ‖s‖ = 1 ∧ ‖t‖ = 1 ∧ act R x = tensorKet u s ∧ act R y = tensorKet v t`. -/
def Transforms (x y : Ket n) (u v : Ket q) : Prop :=
  ∃ (R : Matrix (q × Bool × n) n ℂ) (s t : Ket (Bool × n)),
    Rᴴ * R = 1 ∧ ‖s‖ = 1 ∧ ‖t‖ = 1 ∧
      act R x = tensorKet u s ∧ act R y = tensorKet v t

theorem simulate (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (h : ‖⟪x, y⟫_ℂ‖ ≤ ‖⟪u, v⟫_ℂ‖) : Transforms x y u v := by
  classical
  obtain ⟨a,b,ha,hb,hz⟩ := residual h
  obtain ⟨j⟩ := inhabits hu
  let e : n ↪ q × Bool × n := ⟨fun i => (j,false,i),fun i k h => by simpa using h⟩
  let s := tensorKet a x
  let t := tensorKet b x
  have hs : ‖s‖ = 1 := unit_tensor ha hx
  have ht : ‖t‖ = 1 := unit_tensor hb hx
  have hp := unit_tensor hu hs
  have hq := unit_tensor hv ht
  have he : ⟪x,y⟫_ℂ = ⟪tensorKet u s,tensorKet v t⟫_ℂ := by
    unfold s t
    rw [tensor_inner,tensor_inner,of_norm hx,mul_one,hz]
  have he' : ⟪y,x⟫_ℂ = ⟪tensorKet v t,tensorKet u s⟫_ℂ := by
    rw [← inner_conj_symm,← inner_conj_symm (tensorKet v t) (tensorKet u s),he]
  obtain ⟨R,hr,hR⟩ := pure_align (labels x y) (labels (tensorKet u s) (tensorKet v t)) e
    (by intro i k; cases i <;> cases k <;>
        simp only [labels, Bool.false_eq_true,ite_false,ite_true,he,he',of_norm hx,of_norm hy,
            of_norm hp,of_norm hq])
  exact ⟨R,s,t,hr,hs,ht,hR false,hR true⟩

end QuantumLearning.WordSpectral


end

end Papers.quantum_learning_and_measurement
