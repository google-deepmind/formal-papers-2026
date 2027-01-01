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

public import Papers.quantum_learning_and_measurement.StopBridgeTreeLoss

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}


namespace Cuts

variable {B C E : Type} [Fintype B] [Fintype C] [Fintype E]
  [DecidableEq B] [DecidableEq C] [DecidableEq E]
  {q : X → ℝ} {v : X → Col D} {u : Col D} {W : Matrix (D × E) B ℂ}
  {c S R k ε η : ℝ}
open Transcript
variable {Z : Y → Type} [∀ y, Fintype (Z y)]
  {cap : ℕ} {F : Flow D B Y} {α : ℝ} {T : Y → ℝ}

/-- Fields of `Run` for the companion construction: `amplitude`, `output`, `length`. -/
structure Run (D Y : Type) where
  /-- `Run.amplitude` has type `Mat D → Y → ℂ`. -/
  amplitude : Mat D → Y → ℂ
  /-- `Run.output` has type `Mat (D × D) → Y → ℝ`. -/
  output : Mat (D × D) → Y → ℝ
  /-- `Run.length` has type `Y → ℕ`. -/
  length : Y → ℕ

namespace Run

/-- `start` is given by `⟨fun V => F.run V a,fun J => F.output J (project a),F.length⟩`. -/
def start (F : Flow D B Y) (a : Col B) : Run D Y :=
  ⟨fun V => F.run V a,fun J => F.output J (project a),F.length⟩

/-- `thenDo` in the companion construction. -/
def thenDo (L : Run D Y) (G : ∀ y, Run D (Z y)) : Run D (Σ y, Z y) where
  amplitude V y := L.amplitude V y.1 * (G y.1).amplitude V y.2
  output J := path (L.output J) (fun y => (G y).output J)
  length y := L.length y.1 + (G y.1).length y.2

/-- `cost` is given by `toll L.output L.length`. -/
def cost (L : Run D Y) := toll L.output L.length

/-- `target` is given by `L.output (choiOp 1)`. -/
def target (L : Run D Y) := L.output (choiOp 1)

/-- Fields of `Valid` for the companion construction: `words`, `law`, `pure`, `minor`. -/
structure Valid (L : Run D Y) : Prop where
  /-- `Valid.words` has type `Expansion L.amplitude L.length`. -/
  words : Expansion L.amplitude L.length
  /-- `Valid.law` has type `∀ J, Channel J → Law (L.output J)`. -/
  law : ∀ J, Channel J → Law (L.output J)
  /-- `Valid.pure` has type `∀ V, L.output (choiOp V) = squareLaw (L.amplitude V)`. -/
  pure : ∀ V, L.output (choiOp V) = squareLaw (L.amplitude V)
  /-- `Valid.minor` has type `∀ J, Channel J → ∀ V, choiOp V ≤ J → ∀ y, ‖L.amplitude V y‖^2 ≤
  L.output J y`. -/
  minor : ∀ J, Channel J → ∀ V, choiOp V ≤ J → ∀ y, ‖L.amplitude V y‖^2 ≤ L.output J y

variable {L : Run D Y} {G : ∀ y, Run D (Z y)}

theorem valid_start (h : Tree D cap true S F) {a : Col B} (ha : weight a = 1) :
    Valid (start F a) :=
  ⟨h.words a,fun _ hj => h.valid.law hj ha,fun V => h.valid.pure V a,
    fun _ _ _ hv => h.valid.minor hv a⟩

theorem Valid.thenDo (h : Valid L) (hg : ∀ y, Valid (G y)) :
    Valid (Run.thenDo L G) := by
  refine ⟨fun y => (h.words y.1).mul ((hg y.1).words y.2),
    fun J hj => (h.law J hj).compose (fun y => (hg y).law J hj),?_,?_⟩
  · intro V
    funext y
    simp only [Run.thenDo,path,h.pure,fun y => (hg y).pure,squareLaw,norm_mul,mul_pow]
  · intro J hj V hv y
    simp only [Run.thenDo,path,norm_mul,mul_pow]
    exact mul_le_mul (h.minor _ hj _ hv y.1) ((hg y.1).minor _ hj _ hv y.2)
      (sq_nonneg _) ((h.law _ hj).pos _)

theorem Valid.process (h : Valid L) (ht : ∀ y, T y ∈ Set.Icc (0 : ℝ) 1) :
    Noise.Process L.amplitude L.length L.output T :=
  ⟨h.words,h.law,fun V _ => h.pure V,h.minor,ht⟩

end Run
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
