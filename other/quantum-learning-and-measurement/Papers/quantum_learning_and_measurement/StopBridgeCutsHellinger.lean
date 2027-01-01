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

public import Papers.quantum_learning_and_measurement.StopBridgeTreeRelative
public import Papers.quantum_learning_and_measurement.LearnBridgeLawDefect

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
variable {L : I → Type} [∀ i, Fintype (L i)]
  {Y' : I → Type} [∀ i, Fintype (Y' i)]
  {R' : ∀ i, Matrix (L i) B ℂ}
variable {F : Flow D B Y} {S' : ℝ} {fresh : Bool} {cap : ℕ}
open Transcript
open QuantumLearning.ProductTest.Law (wedge)
variable {P Q : Y → ℝ} {T : Y → ℝ} {f g : Y → ℂ}

/-- `hell` is given by `∑ y, (√(P y) - √(Q y))^2`. -/
def hell (P Q : Y → ℝ) := ∑ y, (√(P y) - √(Q y))^2

/-- `defect` is given by `∑ y, wedge (P y) (Q y)`. -/
def defect (P Q : Y → ℝ) := ∑ y, wedge (P y) (Q y)

/-- `merged` is given by `∑ y with p y = i, P y`. -/
def merged [DecidableEq I] (p : Y → I) (P : Y → ℝ) (i : I) :=
  ∑ y with p y = i, P y

theorem merge_law [DecidableEq I] (p : Y → I) (hp : Law P) : Law (merged p P) :=
  ⟨fun _ => sum_nonneg fun y _ => hp.pos y,(Finset.sum_fiberwise univ p P).trans hp.total⟩

omit [Fintype Y] in
theorem merge_piece (s : Finset Y) (hp : ∀ y, 0 ≤ P y) (hq : ∀ y, 0 ≤ Q y) :
    (√(∑ y ∈ s, P y) - √(∑ y ∈ s, Q y))^2 ≤ ∑ y ∈ s, (√(P y) - √(Q y))^2 := by
  rw [sub_sq,sq_sqrt (sum_nonneg (fun _ _ => hp _)),sq_sqrt (sum_nonneg (fun _ _ => hq _))]
  simp only [sub_sq,sq_sqrt (hp _),sq_sqrt (hq _),sum_add_distrib,sum_sub_distrib,
    mul_assoc,← Finset.mul_sum]
  linarith only [sum_sqrt_mul_sqrt_le s hp hq]

theorem merge_hell [DecidableEq I] (p : Y → I) (hp : ∀ y, 0 ≤ P y) (hq : ∀ y, 0 ≤ Q y) :
    hell (merged p P) (merged p Q) ≤ hell P Q := by
  unfold hell merged
  rw [← Finset.sum_fiberwise univ p (fun y => (√(P y)-√(Q y))^2)]
  exact sum_le_sum fun _ _ => merge_piece _ hp hq

theorem hell_square (f g : Y → ℂ) :
    hell (squareLaw f) (squareLaw g) ≤ ∑ y, ‖f y - g y‖^2 := by
  refine sum_le_sum fun y _ => ?_
  rw [squareLaw,squareLaw,sqrt_sq (norm_nonneg _),sqrt_sq (norm_nonneg _),
    ← sq_abs (‖f y‖ - ‖g y‖)]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le _ _) 2

/-- `distribution` is given by `⟨P,hp.pos,hp.total⟩`. -/
def distribution (hp : Law P) : QuantumLearning.ProductTest.Law Y := ⟨P,hp.pos,hp.total⟩

theorem join (hp : Law P) (hq : Law Q) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∑ y, wedge (a * P y) (b * Q y) ≤ wedge a b + a * hell P Q :=
  (distribution hp).join (distribution hq) ha hb

theorem advantage (hp : Law P) (hq : Law Q) (ht : ∀ y, T y ∈ Set.Icc (0 : ℝ) 1) :
    accept P T - accept Q T ≤ 2 * √(defect P Q) :=
  (distribution hp).advantage (distribution hq) ht

end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
