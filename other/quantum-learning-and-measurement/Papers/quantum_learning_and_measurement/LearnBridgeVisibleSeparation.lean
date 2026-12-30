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

public import Papers.quantum_learning_and_measurement.LearnBridgeFeedbackEscape

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Packing and fitting with the distance over actual realizable experiments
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

namespace Visible
variable (T : Tuning M G) (i : ι)

open scoped Classical in
theorem separation (h : admissible M s z) (h' : admissible M s z')
    (hn : 0 < z'.1) (hn' : 0 ≤ z.1)
    (he : 0 < ε) (hp : multiplier T * ε ≤ z'.2 - if z.1 = z'.1 then z.2 else 0) :
    2*ε < During.distance G (spike i h) (spike i h') := by
  have hh := During.setup_le (resonance T i z'.1) id (spike i h) (spike i h')
  simp only [id_eq] at hh
  rw [resonant_law T i h hn hn',resonant_law T i h' hn hn.le,ite_eq_left rfl,
    abs_sub_comm] at hh
  refine lt_of_lt_of_le ?_ ((le_abs_self _).trans hh)
  split_ifs at hp ⊢
  · have hq : z.2 ≤ z'.2 := sub_nonneg.mp
      ((mul_pos (multiplier_pos T) he).le.trans hp)
    exact (scale_gap T he hp).trans_le (responsive T h.1 hq h'.mass)
  have hv := responsive T le_rfl h'.1 h'.mass
  rw [response_zero] at hv
  exact (scale_gap T he hp).trans_le hv

open scoped Classical in
theorem separation_same (h : admissible M s (n, a)) (h' : admissible M s (n, b))
    (hn : 0 < n) (he : 0 < ε) (hp : multiplier T * ε ≤ b - a) :
    2*ε < During.distance G (spike i h) (spike i h') :=
  separation T i h h' hn hn.le he (by simpa using hp)

open scoped Classical in
theorem separation_distinct (h : admissible M s z) (h' : admissible M s z')
    (hn : 0 < z'.1) (hn' : 0 ≤ z.1) (hne : z.1 ≠ z'.1)
    (he : 0 < ε) (hp : multiplier T * ε ≤ z'.2) :
    2*ε < During.distance G (spike i h) (spike i h') :=
  separation T i h h' hn hn' he (by simpa [hne] using hp)

variable {i : ι}

open scoped Classical in
/-- `Hit` is given by `if During.distance G (spike i z.property) Q ≤ ε then 1 else 0`. -/
def Hit (G ε : ℝ) (i : ι) (z : {z // admissible M s z}) (Q : Spectrum ι M) : ℝ :=
  if During.distance G (spike i z.property) Q ≤ ε then 1 else 0

open scoped Classical in
theorem Hit.valid (G ε : ℝ) (i : ι) (z : {z // admissible M s z}) (Q : Spectrum ι M) :
    Hit G ε i z Q ∈ Set.Icc (0:ℝ) 1 := by
  unfold Hit
  split <;> simp

open scoped Classical in
theorem Hit.exclusive {z z' : {z // admissible M s z}}
    (h : 2 * ε < During.distance G (spike i z.property) (spike i z'.property))
    (Q : Spectrum ι M) :
    Hit G ε i z Q + Hit G ε i z' Q ≤ 1 := by
  unfold Hit
  split_ifs with h₁ h₂
  · rw [During.distance,During.operational_symm] at h₂
    change During.distance G Q (spike i z'.property) ≤ ε at h₂
    have ht : During.distance G (spike i z.property) (spike i z'.property) ≤
        During.distance G (spike i z.property) Q + During.distance G Q (spike i z'.property) :=
      During.operational_triangle G id _ _ _
    linarith
  all_goals norm_num

open scoped Classical in
theorem Hit.decoder (v : I → {z // admissible M s z}) (h : ∀ j l, j ≠ l →
    2 * ε < During.distance G (spike i (v j).property) (spike i (v l).property)) :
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


end Visible
end Lines
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
