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

public import Papers.quantum_learning_and_measurement.StopBridgeBuildTrial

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


/-- Schedule in the companion construction. -/
inductive Schedule (D : Type) [Fintype D] [DecidableEq D] (b k L : ℕ) (S Q : ℝ) :
    {Y : Type} → [Fintype Y] → Run D Y → Prop
  | start {B Y : Type} [Fintype B] [DecidableEq B] [Fintype Y]
      {F : Flow D B Y} {a : Col B} (hf : Tree D k true S F)
      (hw : Width D b true F) (hp : Paid D k true Q F)
      (hl : ∀ y, F.length y ≤ L) (ha : weight a = 1) :
      Schedule D b k L S Q (Run.start F a)
  | join {Y : Type} [Fintype Y] {Z : Y → Type} [∀ y, Fintype (Z y)]
      {U : Run D Y} {G : ∀ y, Run D (Z y)}
      (h : Schedule D b k L S Q U) (hg : ∀ y, Schedule D b k L S Q (G y)) :
      Schedule D b k L S Q (U.thenDo G)

theorem Schedule.adaptive (h : Schedule D b k L S Q U) : Adaptive D k S U := by
  induction h with
  | start hf _ _ _ ha => exact .start hf ha
  | join _ _ ih ig => exact .join ih ig

theorem Schedule.policy (h : Schedule D b k L S Q U) : Policy D k L Q U := by
  induction h with
  | start _ _ hp hl ha => exact .start hp hl ha
  | join _ _ ih ig => exact .join ih ig

theorem Schedule.raise (h : Schedule D b k L S Q U) (hb : b ≤ j) (hl : L ≤ t)
    (hs : S ≤ s) (hq : Q ≤ d) : Schedule D j k t s d U := by
  induction h with
  | start hf hw hp hn ha =>
    exact .start (hf.mono hs) (hw.mono hb) (raise_bits hp hq)
      (fun y => (hn y).trans hl) ha
  | join _ _ ih ig => exact .join ih ig

/-- `Plan` is given by `∃ (Y : Type) (_ : Fintype Y) (U : Run D Y) (T : Y → ℝ), Schedule D b k L S
Q U ∧ (∀ y, U.length y ≤ n) ∧ (∀ y, T y ∈ Set.Icc (0:ℝ) 1) ∧ ∀ J, Channel J → accept (U.output J)
T = P J`. -/
def Plan (b k L : ℕ) (S Q : ℝ) (n : ℕ) (P : Mat (D × D) → ℝ) :=
  ∃ (Y : Type) (_ : Fintype Y) (U : Run D Y) (T : Y → ℝ),
    Schedule D b k L S Q U ∧ (∀ y, U.length y ≤ n) ∧
    (∀ y, T y ∈ Set.Icc (0:ℝ) 1) ∧ ∀ J, Channel J → accept (U.output J) T = P J

theorem Trial.plan (h : Trial b k S Q n P) (hl : n ≤ L) : Plan b k L S Q n P := by
  obtain ⟨φ,⟨Y,iy,F,T,hf,hw,hp,hn,ht,he⟩,ha⟩ := h
  refine ⟨Y,iy,Run.start F 1,T,.start hf hw hp (fun y => (hn y).trans hl) ?_,hn,ht,
    fun J hj => (he _ hj _).trans (ha _ hj)⟩
  simp [weight,pair]

theorem Plan.realized (h : Plan b k L S Q n P) :
    ∃ C : Mat (D × D) → ℝ, Realized k S n P C := by
  obtain ⟨Y,iy,U,T,hu,hn,ht,he⟩ := h
  exact ⟨costOn U,Y,iy,U,T,hu.adaptive,ht,hn,fun J hj => ⟨he J hj,rfl⟩⟩

end Build
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
