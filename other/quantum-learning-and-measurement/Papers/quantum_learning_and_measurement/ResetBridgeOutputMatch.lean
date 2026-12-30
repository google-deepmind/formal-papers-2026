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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputRotate

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module MeasureTheory Filter
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Output
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory
    _root_.Papers.quantum_learning_and_measurement.Phase.Operations
  _root_.Papers.quantum_learning_and_measurement.Phase.EchoMemory

variable {n a b d h e r ω ι κ : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype d] [DecidableEq d] [Fintype h] [DecidableEq h] [Fintype e] [DecidableEq e]
  [Fintype r] [DecidableEq r] [Fintype ω] [Fintype ι] [Fintype κ]
  {m p budget : ℕ} {f : (Fin p → ℝ) → Mat n} {A : Axis p → Mat n}
  {N : Matrix (b × e) a ℂ} {D : Fin p → Operation a b} {Φ : Operation n a}
  {Y : Images p a (b × e)} {K : Matrix (b × h) (Slots m n × a) ℂ}
variable {R : Paths n a b ω m} {Q : Fin m → Mat n}
variable {cap : ℕ → ℕ}
variable {g : (Fin p → ℝ) → Mat a} {B : Axis p → Mat a}
  {H : Fin p → Mat n} {G : Fin p → Mat a} {U : Mat n} {V : Mat a}

/-- `Matches` in the companion construction. -/
def Matches (R : Paths n a a ω m) (f : (Fin p → ℝ) → Mat n) (g : (Fin p → ℝ) → Mat a) :=
  (∀ X, channelMap (R (fun _ => f 0)) X = g 0 * X * (g 0)ᴴ) ∧
    ∀ i X, HasDerivAt (fun t : ℝ => channelMap (R (fun _ => f (Pi.single i t))) X)
      (deriv (fun t : ℝ => g (Pi.single i t) * X * (g (Pi.single i t))ᴴ) 0) 0

/-- `Gate` is given by `∃ (ω : Type) (_ : Fintype ω) (R : Paths n a a ω m), Layout n a cap R ∧
Matches R f g`. -/
def Gate (cap : ℕ → ℕ) (m : ℕ) (f : (Fin p → ℝ) → Mat n) (g : (Fin p → ℝ) → Mat a) :=
  ∃ (ω : Type) (_ : Fintype ω) (R : Paths n a a ω m), Layout n a cap R ∧ Matches R f g

variable {f' : (Fin p → ℝ) → Mat n} {g' : (Fin p → ℝ) → Mat a}
  {R : Paths n a a ω m} {L : Paths n a a ι m}

omit [Fintype n] [DecidableEq n] [DecidableEq a] in
theorem Matches.translate (hr : Matches R f g)
    (he : ∀ θ X, channelMap (L (fun _ => f' θ)) X =
      channelMap (R (fun _ => f θ)) (V * X * Vᴴ))
    (hg : ∀ θ, g' θ = g θ * V) : Matches L f' g' := by
  have hz (θ : Fin p → ℝ) (X : Mat a) :
      g' θ * X * (g' θ)ᴴ = g θ * (V * X * Vᴴ) * (g θ)ᴴ := by
    simp only [hg,conjTranspose_mul,Matrix.mul_assoc]
  constructor
  · intro X
    rw [he,hz,hr.1]
  intro i X
  simp only [he,hz]
  exact hr.2 i _

theorem Gate.translate (hg : Gate cap m f g) (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1)
    (hf : ∀ θ, f' θ * U = f θ) (ht : ∀ θ, g' θ = g θ * V) :
    Gate cap m f' g' := by
  obtain ⟨ω,_,R,hr,hm⟩ := hg
  obtain ⟨ι,_,L,hl,he⟩ := (hr.shifted hu).prepared (T := fun _ : Unit => V) (by simp [hv])
  refine ⟨ι,inferInstance,L,hl,hm.translate ?_ ht⟩
  intro θ X
  have hx := he (fun _ => f' θ) X
  rw [decode_paths,decode_paths] at hx
  rw [hx,shifted]
  simp only [hf,channelMap,Fintype.sum_unique]

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
