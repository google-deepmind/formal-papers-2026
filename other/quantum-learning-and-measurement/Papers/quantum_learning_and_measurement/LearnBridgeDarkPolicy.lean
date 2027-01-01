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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkExecute

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The uniform noisy upper bound as one physically implemented decision procedure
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
open Fleet

open scoped Classical in
/-- `visible` is given by `if h : n ∈ d₀.hi then if w.2.1 ⟨n,h⟩ then (d₀.slot n).guess d₀.device
d₀.tune (w.2.2 ⟨n,h⟩) else d₀.reference w.1 n else d₀.earlyTable w.1 n`. -/
def visible (w : d₀.Transcript) (n : ℤ) : Feature ι :=
  if h : n ∈ d₀.hi then
    if w.2.1 ⟨n,h⟩ then (d₀.slot n).guess d₀.device d₀.tune (w.2.2 ⟨n,h⟩)
    else d₀.reference w.1 n
  else d₀.earlyTable w.1 n

open scoped Classical in
/-- `estimate` is given by `matchModel d₀.mass s d₀.δ d₀.A (toleranceAt d₀.tune ι s β d₀.A d₀.j)
d₀.K d₀.J (2*d₀.j) (d₀.earlyTable w.1) (d₀.visible w)`. -/
def estimate (β : ℝ) (w : d₀.Transcript) : Model ι M s :=
  matchModel d₀.mass s d₀.δ d₀.A (toleranceAt d₀.tune ι s β d₀.A d₀.j)
    d₀.K d₀.J (2*d₀.j) (d₀.earlyTable w.1) (d₀.visible w)

omit [Nonempty ι] in
open scoped Classical in
theorem visible_table (w : d₀.Draw) :
    d₀.visible (d₀.recorded w) = d₀.table w.1 w.2.1 w.2.2 := by
  funext n
  by_cases h : n ∈ d₀.hi
  · rw [visible,table,dite_eq_left h,dite_eq_left h]
    by_cases hh : Passed d₀.device d₀.tune (d₀.thresholdAt n)
        (d₀.reference w.1 n) (w.2.1 ⟨n,h⟩) <;>
      simp only [recorded,verdict,selected,decideMode,hh,ite_true,ite_false]
  rw [visible,table,dite_eq_right h,dite_eq_right h]
  rfl

omit [Nonempty ι] in
open scoped Classical in
theorem estimated (β : ℝ) (w : d₀.Draw) :
    d₀.estimate β (d₀.recorded w) =
      d₀.fit (toleranceAt d₀.tune ι s β d₀.A d₀.j) w.1 w.2.1 w.2.2 := by
  rw [estimate,visible_table]
  rfl

open scoped Classical in
theorem policy {I : Type} (f : I → Model ι M s → ℝ) (β : ℝ) (N : ℕ) :
    Info.Policy (Hardware ι M G d₀.device) f (d₀.r+1) N (fun P i =>
      (d₀.prob P).avg fun w => f i (d₀.answer β N w)) := by
  have he := (d₀.executed.delay (Nat.succ_le_succ d₀.ladder.rounds)).truncate f
    (blank ι d₀.mass s) (fun w _ => d₀.estimate β w) N
  refine Eq.mp (congrArg (Info.Policy (Hardware ι M G d₀.device) f (d₀.r+1) N) ?_) he
  funext P i
  refine Law.avg_congr _ fun w => ?_
  by_cases h : N < d₀.total w.1 w.2.1 w.2.2 <;>
    simp only [answer,over,estimated,h,ite_true,ite_false]

open Lines.Visible (darkPrice)

open scoped Classical in
theorem noisy_upper (ι : Type) [Fintype ι] [Nonempty ι] (hm : 0 ≤ M)
    (hG : 0 < G) (hs : 0 < s) (hb : 0 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ (B : BinaryDevice) (r : ℕ),
      ∃ (N : ℕ) (K : Spectrum ι M → (Model ι M s → ℝ) → ℝ),
        B.κ * N ≤ C * darkPrice s ε B.ρ (r+1) ∧
        Info.Policy (Hardware ι M G B) (fun g : Model ι M s → ℝ => g) (r+1) N K ∧
        ∀ P : Spectrum ι M, Moment P s → K P
          (fun W => mark (ε < Wick.During.distance G P W.val)) ≤ β := by
  obtain ⟨C,hC,he⟩ := uniform ι (Tuning.fixed M hG) hm hs hb
  refine ⟨C,hC,?_⟩
  filter_upwards [he] with ε hε
  intro B r
  obtain ⟨d,rfl,_,rfl,hN,hK⟩ := hε B r
  exact ⟨d.limit β,_,hN,d.policy (fun g : Model ι M s → ℝ => g) β (d.limit β),hK⟩


end Board
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
