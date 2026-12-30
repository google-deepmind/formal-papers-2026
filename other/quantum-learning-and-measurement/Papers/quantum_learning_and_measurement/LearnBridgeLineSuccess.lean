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

public import Papers.quantum_learning_and_measurement.LearnBridgePolicyEvents

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Simultaneous reporting accuracy on the line family
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Lines
open QuantumLearning.Control.Probe (Op)
open QuantumLearning.Control.Volterra
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G r a b : ℝ} {I : Type} [Fintype I] {u : I → ℤ}

open Info ProductTest
variable {N k batches : ℕ} {p q δ ε : ℝ} {O : Type}

variable {d : Option BinaryDevice} {B : BinaryDevice}
  {f : I → O → ℝ} {K : Line → I → ℝ}

open Bands Spectrum Wick

open Wick.Readout
variable {i : ι} {z z' : Line}

open scoped Classical in
/-- `Hit` is given by `if eventDistance G (spike i z.property) Q ≤ ε then 1 else 0`. -/
def Hit (G ε : ℝ) (i : ι) (z : {z // admissible M s z}) (Q : Spectrum ι M) : ℝ :=
  if eventDistance G (spike i z.property) Q ≤ ε then 1 else 0

open scoped Classical in
theorem Hit.valid (G ε : ℝ) (i : ι) (z : {z // admissible M s z}) (Q : Spectrum ι M) :
    Hit G ε i z Q ∈ Set.Icc (0:ℝ) 1 := by
  unfold Hit
  split <;> simp

open scoped Classical in
theorem Hit.exclusive {z z' : {z // admissible M s z}}
    (h : 2 * ε < eventDistance G (spike i z.property) (spike i z'.property))
    (Q : Spectrum ι M) :
    Hit G ε i z Q + Hit G ε i z' Q ≤ 1 := by
  unfold Hit
  split_ifs with h₁ h₂
  · rw [eventDistance_symm] at h₂
    linarith [eventDistance_triangle G (spike i z.property) Q (spike i z'.property)]
  all_goals norm_num

open scoped Classical in
theorem Hit.decoder (v : I → {z // admissible M s z}) (h : ∀ j l, j ≠ l →
    2 * ε < eventDistance G (spike i (v j).property) (spike i (v l).property)) :
    Decoding (fun j => Hit G ε i (v j)) := by
  refine ⟨fun j => Hit.valid _ _ _ _,fun Q => ?_⟩
  by_cases hn : ∃ j, Hit G ε i (v j) Q ≠ 0
  · obtain ⟨j,hj⟩ := hn
    have he : Hit G ε i (v j) Q = 1 := by
      unfold Hit at *
      split_ifs at * <;> grind
    rw [sum_eq_single j]
    · exact he.le
    · intro l _ hl
      have ht := exclusive (z := v l) (z' := v j) (h l j hl) Q
      linarith [show 0 ≤ Hit G ε i (v l) Q from (valid _ _ _ _ _).1]
    simp
  push Not at hn
  simp [hn]

open scoped Classical in
/-- `Fits` is given by `∃ W : Line → {z // admissible M s z} → ℝ, Policy (Physical G d) (Hit G ε
i) batches N W ∧ ∀ z, p ≤ W z.val z`. -/
def Fits (i : ι) (M s G : ℝ) (d : Option BinaryDevice) (ε p : ℝ) (batches N : ℕ) :=
  ∃ W : Line → {z // admissible M s z} → ℝ,
    Policy (Physical G d) (Hit G ε i) batches N W ∧ ∀ z, p ≤ W z.val z

omit [Fintype I] in
open scoped Classical in
theorem Fits.compare (hf : Fits i M s G d ε p batches N)
    (v w : I → {z // admissible M s z})
    (h : ∀ j, 2 * ε < eventDistance G (spike i (v j).property) (spike i (w j).property)) :
    ∃ K, Policy (Physical G d) (fun j => Hit G ε i (v j)) batches N K ∧
      ∀ j, 2*p-1 ≤ K (v j).val j - K (w j).val j := by
  obtain ⟨W,P,hp⟩ := hf
  refine ⟨_,P.observe v,fun j => ?_⟩
  have ht := P.disjoint (v j) (w j) (Hit.exclusive (h j)) (w j).val
  linarith [hp (v j),hp (w j)]


end Lines
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
