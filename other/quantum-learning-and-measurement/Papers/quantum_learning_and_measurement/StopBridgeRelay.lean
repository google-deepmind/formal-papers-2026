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

public import Papers.quantum_learning_and_measurement.StopBridgeFinitary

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
variable {L : Run D Y} {G : ∀ y, Run D (Z y)}
open Sampling
variable {fresh : Bool} {s : ℝ} {J : Mat (D × D)} {P : Mat B}
  {A : Matrix C B ℂ} {M : I → Matrix C B ℂ} {L' : I → Type}
  [∀ i, Fintype (L' i)] [∀ i, DecidableEq (L' i)]

variable {R₁ R₂ : Reply D B n} {p : ℝ} {a : Col C}
  {K : Fin n → Mat (D × D)}
  {V : ∀ i, Matrix (L' i) B ℂ} {G' : ∀ i, Reply D (L' i) n}


/-- `Relay` in the companion construction. -/
def Relay (cap : ℕ) (S : ℝ) (fresh : Bool) (s : ℝ) (R : Reply D B n) :=
  ∃ (Y : Type) (_ : Fintype Y) (F : Flow D B Y)
      (Z : Y → Type) (_ : ∀ y, Fintype (Z y)) (G : ∀ y, Run D (Z y)) (T : ∀ y, Z y → ℝ),
    Tree D cap fresh s F ∧ (∀ y, Adaptive D cap S (G y)) ∧
    (∀ y i, T y i ∈ Set.Icc (0:ℝ) 1) ∧ (∀ y i, F.length y + (G y).length i ≤ n) ∧
      ∀ J, Channel J → ∀ P,
        (R P (fun _ => J)).1 = (∑ y, F.output J P y * accept ((G y).output J) (T y)) ∧
        (R P (fun _ => J)).2 = ∑ y, F.output J P y * ((F.length y:ℝ) + costOn (G y) J)

variable {T' : ∀ y, Z y → ℝ}

omit [Fintype D] [DecidableEq D] in
theorem accept_join (L : Run D Y) (G : ∀ y, Run D (Z y)) (T' : ∀ y, Z y → ℝ)
    (J : Mat (D × D)) :
    accept ((L.thenDo G).output J) (fun y => T' y.1 y.2) =
      ∑ y, L.output J y * accept ((G y).output J) (T' y) := by
  simp only [accept,Run.thenDo,path,Fintype.sum_sigma,mul_assoc,Finset.mul_sum]

theorem cost_join (L : Run D Y) (hg : ∀ y, Adaptive D cap S (G y)) (hj : Channel J) :
    costOn (L.thenDo G) J =
      ∑ y, L.output J y * ((L.length y:ℝ) + costOn (G y) J) := by
  unfold costOn
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun y _ => ?_
  simp only [Run.thenDo,path,Nat.cast_add,mul_add,sum_add_distrib,mul_assoc,
    ← Finset.mul_sum,← Finset.sum_mul,((hg y).valid.law _ hj).total,one_mul]

theorem Relay.realized (h : Relay cap S true S R₁) {a : Col B} (ha : weight a = 1) :
    Realized cap S n (fun J => (R₁ (project a) (fun _ => J)).1)
      (fun J => (R₁ (project a) (fun _ => J)).2) := by
  obtain ⟨Y,iY,F,Z,iZ,G,T,hf,hg,ht,hn,he⟩ := h
  refine ⟨Σ y, Z y,inferInstance,(Run.start F a).thenDo G,fun y => T y.1 y.2,
    .join (.start hf ha) hg,fun y => ht y.1 y.2,fun y => hn y.1 y.2,?_⟩
  intro J hj
  rw [accept_join,cost_join _ hg hj]
  exact ⟨(he _ hj _).1.symm,(he _ hj _).2.symm⟩

end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
