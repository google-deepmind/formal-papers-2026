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

public import Papers.quantum_learning_and_measurement.LearnBridgeLeadMean

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Supremal one-bit advantage for isolated commuting-axis controls
-/

open Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Probe

open Series Volterra Mesh ProductTest

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {R S x a : ℝ} {m n k : ℕ}
variable {M : Bath E a} {f : ℝ → ℝ} {j : Fin 3} {l r T : ℝ}
variable {p q : ℕ} {J : Letters n} {s : Fin n → Bool}
  {g : Fin n → ℝ → ℝ}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {N : Bath F a} {δ : ℝ}

/-- Experiment in supremal one-bit advantage for isolated commuting-axis controls. -/
structure Experiment where
  /-- `Experiment.n` has type `ℕ`. -/
  n : ℕ
  /-- `Experiment.m` has type `ℕ`. -/
  m : ℕ
  /-- `Experiment.m_pos` has type `0 < m`. -/
  m_pos : 0 < m
  /-- `Experiment.labels` has type `Letters n`. -/
  labels : Letters n
  /-- `Experiment.placement` has type `Fin n → Bool`. -/
  placement : Fin n → Bool
  /-- `Experiment.whereCell` has type `Cells n m`. -/
  whereCell : Cells n m
  /-- `Experiment.separate` has type `Function.Injective whereCell`. -/
  separate : Function.Injective whereCell
  /-- `Experiment.signal` has type `Fin n → ℝ → ℝ`. -/
  signal : Fin n → ℝ → ℝ
  /-- `Experiment.legal` has type `Legal signal`. -/
  legal : Legal signal
  /-- `Experiment.imag` has type `Bool`. -/
  imag : Bool
  /-- `Experiment.strength` has type `ℝ`. -/
  strength : ℝ
  /-- `Experiment.small` has type `|strength| ≤ 1`. -/
  small : |strength| ≤ 1

/-- `Experiment.run` in supremal one-bit advantage for isolated commuting-axis controls. -/
def Experiment.run (P : Experiment) (hT : 0 < T) (M : Bath E a) :=
  probability (program M P.labels P.placement hT P.whereCell P.legal) M.e P.imag P.strength

theorem Experiment.bounds (P : Experiment) (hT : 0 < T) (M : Bath E a) :
    P.run hT M ∈ Set.Icc (0:ℝ) 1 := probability_bounds _ M.unit _ P.small

/-- `advantages` is given by `insert (0 : ℝ) (Set.range fun P : Experiment => |P.run hT M - P.run
hT N|)`. -/
def advantages (hT : 0 < T) (M : Bath E a) (N : Bath F a) :=
  insert (0 : ℝ) (Set.range fun P : Experiment => |P.run hT M - P.run hT N|)

/-- `distance` is given by `sSup (advantages hT M N)`. -/
def distance (hT : 0 < T) (M : Bath E a) (N : Bath F a) := sSup (advantages hT M N)

theorem advantage_le (hT : 0 < T) {y : ℝ} (hy : y ∈ advantages hT M N) : y ≤ 1 := by
  rcases hy with rfl | ⟨P,rfl⟩
  · exact zero_le_one
  obtain ⟨hm,hm'⟩ := P.bounds hT M
  obtain ⟨hn,hn'⟩ := P.bounds hT N
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

theorem distance_nonneg (hT : 0 < T) (M : Bath E a) (N : Bath F a) :
    0 ≤ distance hT M N :=
  le_csSup ⟨1, fun _ h => advantage_le hT h⟩ (Set.mem_insert _ _)

theorem distance_le (hT : 0 < T) (hδ : 0 ≤ δ)
    (h : ∀ P : Experiment, |P.run hT M - P.run hT N| ≤ δ) : distance hT M N ≤ δ := by
  refine csSup_le ⟨_, Set.mem_insert _ _⟩ ?_
  rintro y (rfl | ⟨P,rfl⟩)
  · exact hδ
  exact h P

theorem distance_le_one (hT : 0 < T) (M : Bath E a) (N : Bath F a) :
    distance hT M N ≤ 1 :=
  csSup_le ⟨_, Set.mem_insert _ _⟩ fun _ h => advantage_le hT h

theorem run_le_distance (hT : 0 < T) (M : Bath E a) (N : Bath F a) (P : Experiment) :
    |P.run hT M - P.run hT N| ≤ distance hT M N :=
  le_csSup ⟨1, fun _ h => advantage_le hT h⟩ (Or.inr ⟨P,rfl⟩)

theorem bit_control (hT : 0 < T) (h : distance hT M N ≤ δ) (J : Letters n)
    (s : Fin n → Bool) (hm : 0 < m) {r : Cells n m} (hr : Function.Injective r)
    (hg : Legal g) :
    BitGap (program M J s hT r hg) (program N J s hT r hg) M.e N.e δ := by
  intro imag x hx
  exact (run_le_distance hT M N ⟨n,m,hm,J,s,r,hr,g,hg,imag,x,hx⟩).trans h


end QuantumLearning.Control.Probe
end

end Papers.quantum_learning_and_measurement
