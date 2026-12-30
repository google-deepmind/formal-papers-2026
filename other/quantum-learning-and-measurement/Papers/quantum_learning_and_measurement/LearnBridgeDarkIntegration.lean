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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkUnitLoss

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Conditional averaging over the two independent tables and the screening sheets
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
/-- Abbreviation for `d₀.Early × d₀.Tests × d₀.Late`. -/
abbrev Draw := d₀.Early × d₀.Tests × d₀.Late

open scoped Classical in
/-- `prob` in conditional averaging over the two independent tables and the screening sheets. -/
def prob (P : Spectrum ι M) : Law d₀.Draw where
  p w := (d₀.survey P).p w.1 * ((d₀.testing P).p w.2.1 * (d₀.last P).p w.2.2)
  pos w := mul_nonneg ((d₀.survey P).pos _) (mul_nonneg ((d₀.testing P).pos _)
    ((d₀.last P).pos _))
  total := by
    simp only [Fintype.sum_prod_type,← mul_sum,Law.total,mul_one]

open scoped Classical in
theorem prob_avg (P : Spectrum ι M) (f : d₀.Draw → ℝ) :
    (d₀.prob P).avg f = (d₀.survey P).avg fun x => (d₀.testing P).avg fun y =>
      (d₀.last P).avg fun z => f (x,y,z) := by
  simp only [prob,Law.avg,Fintype.sum_prod_type,mul_sum,mul_assoc]

open scoped Classical in
theorem last_avg (P : Spectrum ι M) (n : d₀.hi)
    (f : Sheet ι (d₀.stages n) → (d₀.slot n).Record ι → ℝ) :
    ((d₀.testing P).avg fun y => (d₀.last P).avg fun z => f (y n) (z n)) =
    (screen d₀.device d₀.tune P n (d₀.stages n)).avg fun y =>
      ((d₀.slot n).law d₀.device d₀.tune P n).avg (f y) := by
  have h (y : d₀.Tests) : ((d₀.last P).avg fun z => f (y n) (z n)) =
      ((d₀.slot n).law d₀.device d₀.tune P n).avg (f (y n)) :=
    independent_one (Y := fun i : d₀.hi => (d₀.slot i).Record ι)
      (fun i => (d₀.slot i).law d₀.device d₀.tune P i) n _
  refine ((d₀.testing P).avg_congr h).trans ?_
  exact independent_one (Y := fun i : d₀.hi => Sheet ι (d₀.stages i))
    (fun i => screen d₀.device d₀.tune P i (d₀.stages i)) n
    (fun w => ((d₀.slot n).law d₀.device d₀.tune P n).avg (f w))

open scoped Classical in
theorem aggregate (P : Spectrum ι M) (f : d₀.Draw → ℝ)
    (low : d₀.Early → d₀.lo → ℝ) (high : d₀.Early → ∀ n : d₀.hi,
      Sheet ι (d₀.stages n) → (d₀.slot n).Record ι → ℝ)
    (g : ℤ → ℝ)
    (hs : ∀ x y z, f (x,y,z) =
      (∑ n, low x n) + ∑ n, high x n (y n) (z n))
    (hl : ∀ x n, 0 ≤ low x n) (hg : ∀ n, 0 ≤ g n)
    (h₁ : ∀ n : d₀.lo, (d₀.survey P).avg (fun x => low x n) ≤ g n)
    (h₂ : ∀ x, d₀.Good P x → ∀ n : d₀.hi,
      (screen d₀.device d₀.tune P n (d₀.stages n)).avg (fun y =>
        ((d₀.slot n).law d₀.device d₀.tune P n).avg (high x n y)) ≤ g n) :
    (d₀.prob P).avg (fun w => mark (d₀.Good P w.1) * f w) ≤ ∑ n ∈ frame d₀.J, g n := by
  rw [prob_avg,split_frame]
  refine le_trans (b := (d₀.survey P).avg fun x =>
    (∑ n, low x n) + ∑ n : d₀.hi, g n) ?_ ?_
  · apply Law.mono
    intro x
    by_cases h : d₀.Good P x
    · simp only [mark_yes h,one_mul,hs,Law.add,Law.const,Law.sum_avg]
      refine add_le_add le_rfl (sum_le_sum fun n _ => ?_)
      exact (d₀.last_avg P n (high x n)).le.trans (h₂ x h n)
    simp only [mark_no h,zero_mul,Law.const]
    exact add_nonneg (sum_nonneg fun _ _ => hl _ _) (sum_nonneg fun _ _ => hg _)
  rw [Law.add,Law.const,Law.sum_avg]
  exact add_le_add (sum_le_sum fun n _ => h₁ n) le_rfl


end Board
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
