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

public import Papers.quantum_learning_and_measurement.StopBridgeSliceSample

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

open Matrix UnitaryMemory
open QuantumLearning.CombFactor hiding Register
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

open Operation

open QuantumLearning.Reset.Reuse

namespace Sequential
namespace Instruments

variable {I : Type} {B : Register} {C : I → Register}

open Loop
namespace Slice

variable {H : Type} {M : Loop D H} {h : H} {x : (M.choice h).X}
  {P : M.State h} {Q : Mat (M.Output h x)} {b : Bool}
  {T : Mat D} {A : Mat (D × D) → Prop} {l : Limit} {perfect : Bool}
  {U : Known.Test T H} {R : Board.Trial T} {w₀ : Option ℕ}

/-- Fields of `Ready` for the companion construction: `core`, `measured`. -/
structure Ready (M : Loop D H) : Prop where
  /-- `Ready.core` has type `M.Core`. -/
  core : M.Core
  /-- `Ready.measured` has type `M.Measured`. -/
  measured : M.Measured

namespace Ready
variable (d₀ : Ready M)
include d₀

theorem universal (h : H) : M.Bound h (Fintype.card D) where
  core := d₀.core
  measured := d₀.measured
  fee _ _ _ _ _ := by
    unfold Loop.fee edge
    split
    · exact Nat.zero_le _
    exact min_le_right _ _

theorem conditional (b : Bool) (n : ℕ) (hx : (M.choice h).good x) :
    let k := Fintype.card D
    Reduced k (Bound.span k n) true (Bound.span k n) (M.action b n h x) := by
  let k := Fintype.card D
  have hs := Bound.span_nonneg k n
  cases n with
  | zero =>
    rw [Loop.action,Loop.initial]
    refine ⟨_,.finish hs ?_,fun _ _ _ _ => rfl⟩
    split
    · exact Set.left_mem_Icc.mpr zero_le_one
    exact reward_valid (d₀.core.reward _ _ hx (Bool.eq_false_iff.mpr (by assumption))) _
  | succ n =>
    rw [Loop.action,Loop.choose]
    split <;> rename_i hg
    · refine Reduced.call (d₀.core.ready _ _ hx hg).2 (.inl rfl) (by simp [edge]) (by simp) ?_
      have hf := Bound.previous (le_refl (Bound.span k (n+1)))
      have hu := d₀.universal h
      apply (hu.observes b (hu.depth b hf) hf .start hx hg).mono
      simp only [edge,ite_true,Nat.cast_zero,sub_zero]
      exact sub_le_self _ (Nat.cast_nonneg _)
    exact ⟨_,.finish hs (reward_valid (d₀.core.reward _ _ hx (Bool.eq_false_iff.mpr hg)) _),
      fun _ _ _ _ => rfl⟩

theorem first (b : Bool) (n : ℕ) (h : H) :
    Nonempty (Draw (M.before h) (M.action b n h)) :=
  select (d₀.core.before h) (d₀.measured.before b n h) (fun _ hx => d₀.conditional b n hx)

theorem second (b : Bool) (n : ℕ) (hx : (M.choice h).good x) (hg : M.go h x = true) :
    Nonempty (Draw (M.after h x) (fun y => M.truncated b n (M.step h x y))) := by
  have hu := d₀.universal h
  have hs := le_refl (Bound.span (Fintype.card D) n)
  exact select (d₀.core.after h x hx hg) (d₀.measured.after b n h x hx hg)
    (hu.propagate (hu.depth b hs) hs .start hx hg)

end Ready
end Slice
end Instruments
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
