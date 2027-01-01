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

public import Papers.quantum_learning_and_measurement.StopBridgeBuildPlan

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

namespace Build
open Bits
variable {B₀ C₀ Z₀ : Type} [Fintype B₀] [DecidableEq B₀] [Fintype C₀] [DecidableEq C₀]
  {b k j t L : ℕ} {Q s d p : ℝ} {fresh : Bool}
  {P₁ P₂ : Mat (D × D) → Mat B → ℝ} {J : Mat (D × D)}
  {V : I → Matrix C B ℂ} {U : Run D Y}

variable {P R : Mat (D × D) → ℝ}


namespace Plan

theorem raise (h : Plan b k L S Q n P) (hb : b ≤ j) (hl : L ≤ t)
    (hs : S ≤ s) (hq : Q ≤ d) (hn : n ≤ m) : Plan j k t s d m P := by
  obtain ⟨Y,iy,U,T,hu,h₁,ht,ha⟩ := h
  exact ⟨Y,iy,U,T,hu.raise hb hl hs hq,fun y => (h₁ y).trans hn,ht,ha⟩

theorem independent (hp : Plan b k L S Q n P) (hr : Plan b k L S Q m R) :
    Plan b k L S Q (n+m) (fun J => P J * R J) := by
  obtain ⟨Y,iy,U,T,hu,hn,ht,he⟩ := hp
  obtain ⟨Z,iz,V,A,hv,hm,ha,hf⟩ := hr
  refine ⟨Σ _ : Y, Z,inferInstance,U.thenDo (fun _ => V),fun y => T y.1 * A y.2,
    .join hu (fun _ => hv),fun y => Nat.add_le_add (hn _) (hm _),?_,?_⟩
  · intro y
    exact ⟨mul_nonneg (ht _).1 (ha _).1,(mul_le_of_le_one_right (ht _).1 (ha _).2).trans
      (ht _).2⟩
  intro J hj
  dsimp only
  rw [← he J hj,← hf J hj,accept,accept,accept,Fintype.sum_sigma,Finset.sum_mul]
  refine sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun z _ => ?_
  change U.output J y * V.output J z * (T y * A z) = _
  ring

theorem idle (hs : 0 ≤ S) (hq : 0 ≤ Q) :
    Plan b k L S Q 0 (fun _ : Mat (D × D) => 1) := by
  have h : Trial b k S Q 0 (fun _ : Mat (D × D) => 1) :=
    ⟨_,Single.constant hs hq (Set.right_mem_Icc.mpr zero_le_one),fun _ _ =>
      by simp [project]⟩
  exact h.plan (Nat.zero_le _)

theorem power (hp : Plan b k L S Q n P) (hs : 0 ≤ S) (hq : 0 ≤ Q) (t : ℕ) :
    Plan b k L S Q (t*n) (fun J => P J ^ t) := by
  induction t with
  | zero => simp only [zero_mul,pow_zero];exact idle hs hq
  | succ t ih => simp only [Nat.succ_mul,pow_succ];exact ih.independent hp

end Plan
end Build
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
