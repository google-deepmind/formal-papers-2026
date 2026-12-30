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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkFirst

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Probability of a bad anchor under arbitrary detector contrast
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Dark
open Calibration ProductTest Samples

variable {I X : Type} [Fintype I] [Fintype X] {Y : I → Type} [∀ i, Fintype (Y i)]
  {L : Law X} {f : X → ℝ} {p : Set.Icc (0 : ℝ) 1} {k j r : ℕ}
  {B : BinaryDevice} {q a b c d h δ ε : ℝ}

variable {R u A : ℝ}

open Wick.Readout
variable {G D : ℝ} {T : Tuning M G} {P Q : Spectrum ι M}

open Bands Spectrum
variable {J ℓ l : ℕ} {S : Finset ℤ} {σ α β C : ℝ}

variable {K N p₀ : ℕ} {η : ℝ}

variable {F : ℤ → Feature ι}

variable {H : ℤ → Feature ι}

variable {a₀ m₀ i₀ : ℕ}

namespace Board
open Issue

variable (d₀ : Board ι M G s)
variable [Nonempty ι]

open scoped Classical in
/-- `inflate` is given by `3*C/β`. -/
def inflate (β C : ℝ) := 3*C/β

open scoped Classical in
theorem inflate_pos (hb : 0 < β) (hc : 0 < C) : 0 < inflate β C := by
  unfold inflate
  positivity

open scoped Classical in
theorem inflate_tail (hb : 0 < β) (hc : 0 < C) (ht : 0 < t) :
    C*t / (inflate β C*t) = β/3 := by
  unfold inflate
  field_simp

open scoped Classical in
theorem estimate_event (L : Law X) {E : X → Prop} (hb : 0 < β) (hc : 0 < C)
    (ht : 0 < t) (hf : ∀ y, 0 ≤ f y) (h : ∀ y, E y → inflate β C * t ≤ f y)
    (he : L.avg f ≤ C * t) :
    L.avg (fun y => mark (E y)) ≤ β/3 := by
  have ha := mul_pos (inflate_pos hb hc) ht
  have hh (y : X) : mark (E y) * (inflate β C * t) ≤ f y := by
    by_cases h' : E y
    · rw [mark_yes h',one_mul]
      exact h y h'
    rw [mark_no h',zero_mul]
    exact hf y
  rw [← inflate_tail hb hc ht,le_div_iff₀ ha,← Law.right]
  exact (L.mono hh).trans he

open scoped Classical in
/-- `shellMean` is given by `∑ n ∈ shell d₀.K, near (d₀.earlyTable x n) (target P n)`. -/
def shellMean (P : Spectrum ι M) (x : d₀.Early) :=
  ∑ n ∈ shell d₀.K, near (d₀.earlyTable x n) (target P n)

open scoped Classical in
theorem shell_mean (hp : Moment P s) (hs : 1 < s) :
    (d₀.survey P).avg (d₀.shellMean P) ≤ firstRisk d₀.tune ι *
      (size d₀.K * fine s d₀.δ d₀.K) := by
  let t := fine s d₀.δ d₀.K
  have ht := fine_pos s d₀.layout.frame.accuracy d₀.K
  have he (x : d₀.Early) : d₀.shellMean P x * t ≤
      ∑ n ∈ shell d₀.K, near (d₀.earlyTable x n) (target P n)^2 + 4*size d₀.K*t^2 := by
    rw [shellMean,sum_mul]
    refine le_trans (b := ∑ n ∈ shell d₀.K, (near (d₀.earlyTable x n) (target P n)^2 + t^2)) ?_ ?_
    · exact sum_le_sum fun n _ => by
        nlinarith only [sq_nonneg (near (d₀.earlyTable x n) (target P n) - t),
          sq_nonneg t,sq_nonneg (near (d₀.earlyTable x n) (target P n))]
    rw [sum_add_distrib,sum_const,nsmul_eq_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (shell_card _) (sq_nonneg _))
  apply le_of_mul_le_mul_right _ ht
  rw [← Law.right]
  refine ((d₀.survey P).mono he).trans ?_
  rw [Law.add,Law.const]
  refine (add_le_add (d₀.shell_square hp hs) le_rfl).trans_eq ?_
  unfold firstRisk t
  ring

open scoped Classical in
theorem anchor_event (hp : Moment P s) (hb : 0 < β)
    (hA : inflate β (firstRisk d₀.tune ι) ≤ d₀.A) :
    (d₀.survey P).avg (fun x => mark (¬ d₀.Good P x)) ≤ β/3 := by
  by_cases hs : 1 < s
  · have ht := mul_pos (size_pos d₀.K) (fine_pos s d₀.layout.frame.accuracy d₀.K)
    refine estimate_event _ hb (firstRisk_pos d₀.tune ι d₀.mass) ht
      (fun x => sum_nonneg fun _ _ => near_pos _ _) ?_ (d₀.shell_mean hp hs)
    intro x hx
    exact (mul_le_mul_of_nonneg_right hA ht.le).trans
      (le_of_not_ge fun h => hx (fun _ => h))
  exact Law.upper _ fun x => by
    have hg : d₀.Good P x := fun he => (hs he).elim
    rw [mark_no (not_not.mpr hg)]
    positivity


end Board
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
