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

public import Papers.quantum_learning_and_measurement.ResetBridgeRenewStateRates

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Renewal
open QuantumLearning.StopBridge Precision Reuse

variable {A Ω α : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype Ω]
  [Fintype α] [DecidableEq α]
  {V : Submodule ℝ (Mat A)} {k n b m : ℕ}
  {P : Ω → Mat A → ℝ} {L : Set (List ℕ)} {X Y Z D : Mat A}
  {t w : ℝ} {d : Ω → ℝ}
open Reuse.Fit
variable {N R : ℕ} {ξ ε : ℝ}
open Reuse.Compete MeasureTheory
variable {M : ℝ → Mat A} {l : List ℕ} {r : Mat A → ℝ}

/-- `greatest` is given by `sSup (Compete.squares '' L)`. -/
def greatest (L : Set (List ℕ)) := sSup (Compete.squares '' L)

/-- `declaredPrice` is given by `(m:ℝ) + greatest L / R`. -/
def declaredPrice (m R : ℕ) (L : Set (List ℕ)) := (m:ℝ) + greatest L / R

theorem greatest_squares (hl : Schedules m L) :
    IsGreatest (Compete.squares '' L) (greatest L) := by
  classical
  obtain ⟨l,ha,hb⟩ := hl.finite.toFinset.exists_max_image Compete.squares
    (by simpa using hl.nonempty)
  have hg : IsGreatest (Compete.squares '' L) (Compete.squares l) := by
    refine ⟨⟨l,by simpa using ha,rfl⟩,?_⟩
    rintro _ ⟨u,hu,rfl⟩
    exact hb u (by simpa using hu)
  rwa [greatest,hg.csSup_eq]

lemma weight_sum (R : ℕ) (l : List ℕ) :
    weight R l ≤ (l.sum:ℝ) + Compete.squares l / R := by
  induction l with
  | nil => simp [weight,Compete.squares,Declared.cost]
  | cons i l ih =>
    have hh : Reuse.charge R i ≤ (i:ℝ) + (i:ℝ)^2/R := by
      rw [individual]
      exact max_le (le_add_of_nonneg_right (by positivity))
        (le_add_of_nonneg_left (by positivity))
    rw [weight_cons,List.sum_cons,Nat.cast_add]
    rw [show Compete.squares (i::l) = (i:ℝ)^2 + Compete.squares l from rfl,add_div]
    linarith only [hh,ih]

theorem declared_paths (hl : Schedules m L) (R : ℕ) : Paths R L (declaredPrice m R L) := by
  intro l he
  refine ⟨hl.positive l he,(weight_sum R l).trans ?_⟩
  rw [hl.total l he,declaredPrice]
  exact _root_.add_le_add le_rfl
    (div_le_div_of_nonneg_right ((greatest_squares hl).2 (Set.mem_image_of_mem _ he))
      (Nat.cast_nonneg R))

theorem declared_witness (hl : Schedules m L) (R : ℕ) :
    ∃ l ∈ L, declaredPrice m R L ≤ 2 * weight R l := by
  obtain ⟨l,he,hh⟩ := (greatest_squares hl).1
  refine ⟨l,he,?_⟩
  rw [declaredPrice,← hh,← hl.total l he,two_mul]
  have ht := (two_costs R l).1
  exact add_le_add ((le_max_left _ _).trans ht) ((le_max_right _ _).trans ht)

theorem declared_range (hl : Schedules m L) (R : ℕ) :
    declaredPrice m R L = 0 ∨ 1 ≤ declaredPrice m R L := by
  obtain ⟨l,he,h⟩ := declared_witness hl R
  have ht := (declared_paths hl R l he).2
  rcases small_weight (hl.positive l he) R with hz|hz
  · exact Or.inl (by linarith)
  exact Or.inr (hz.trans ht)

end QuantumLearning.Reset.Renewal

end

end Papers.quantum_learning_and_measurement
