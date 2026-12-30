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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkStages

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Survival bound relative to a common prediction with deterministic uncertainty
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

variable {steps : Fin (m₀ + 1) → ℕ} {U : Feature ι}

open scoped Classical in
/-- Fields of `Forecast` for survival bound relative to a common prediction with deterministic
uncertainty: `bounded`, `trace`, `trueNonneg`, `errorNonneg`, `margin`, `low`, `high`. -/
structure Forecast (P : Spectrum ι M) (n : ℤ) (U : Feature ι) (h t u v e : ℝ) : Prop where
  /-- `Forecast.bounded` has type `radius U ≤ h`. -/
  bounded : radius U ≤ h
  /-- `Forecast.trace` has type `P.both n ≤ h+v`. -/
  trace : P.both n ≤ h+v
  /-- `Forecast.trueNonneg` has type `0 ≤ v`. -/
  trueNonneg : 0 ≤ v
  /-- `Forecast.errorNonneg` has type `0 ≤ e`. -/
  errorNonneg : 0 ≤ e
  /-- `Forecast.margin` has type `near (target P n) U ≤ v+e`. -/
  margin : near (target P n) U ≤ v+e
  /-- `Forecast.low` has type `0 < t`. -/
  low : 0 < t
  /-- `Forecast.high` has type `e+t ≤ u`. -/
  high : e+t ≤ u

variable {e : ℝ}

open scoped Classical in
theorem Forecast.below (hf : Forecast P n U h t u v e) : t ≤ u :=
  (le_add_of_nonneg_left hf.errorNonneg).trans hf.high

open scoped Classical in
theorem Forecast.positive (hf : Forecast P n U h t u v e) : 0 < u :=
  hf.low.trans_le hf.below

open scoped Classical in
/-- `keepFactor` is given by `2 * (width ι:ℝ)`. -/
def keepFactor (ι : Type) [Fintype ι] := 2 * (width ι:ℝ)

open scoped Classical in
theorem keepFactor_one (ι : Type) [Fintype ι] [Nonempty ι] : 1 ≤ keepFactor ι := by
  have hh : (1:ℝ) ≤ width ι := by exact_mod_cast width_pos ι
  unfold keepFactor
  linarith

variable [Nonempty ι]

open scoped Classical in
theorem Forecast.pass (T : Tuning M G) (hf : Forecast P n U h t u v e)
    (hb : Budget B h u R D k) :
    (observe B T P n k).avg (fun y => mark (Keep B T u U y)) ≤
      keepFactor ι * (Real.exp (-R) + fraction t v) := by
  have ht := hf.low
  have hu := hf.positive
  have hv := hf.trueNonneg
  rcases le_total v t with hvt | hvt
  · have hn := hf.margin.trans (show v+e ≤ u by linarith [hf.high])
    refine le_trans (Law.mono _ (fun y => mark_union (I := Menu ι)
      (fun hy => pass_witness (y' := y) hy hu hn))) ?_
    have hs (z : Menu ι) :
        (observe B T P n k).avg
          (fun y => mark (2*(4*level T*u) < discrepancy B T P n y z)) ≤
        2 * (Real.exp (-R) + v/u) := by
      exact (independent_one (Y := fun _ : Menu ι => Outcomes k)
        (fun i => shots B (ideal T P n i) k)
        z (fun y => mark (2*(4*level T*u) < weightAt T P n z *
          |reading B y - (ideal T P n z).val|))).trans_le
        ((proxy B T P n z).small hb hv (hvt.trans hf.below) hf.trace)
    rw [Law.sum_avg]
    refine (sum_le_sum fun z _ => hs z).trans ?_
    rw [sum_const,card_univ,nsmul_eq_mul,keepFactor,width,fraction_small ht hvt,
      mul_comm 2 (Fintype.card _ : ℝ),mul_assoc]
    gcongr
    exact hf.below
  rw [fraction_large ht hvt]
  refine (Law.upper _ fun _ => mark_le _).trans ?_
  exact one_le_mul_of_one_le_of_one_le (keepFactor_one ι)
    (le_add_of_nonneg_left (Real.exp_pos _).le)

open scoped Classical in
theorem pass_event (T : Tuning M G) (hf : Forecast P n U h t u v e)
    (hc : Certified B h t u x steps) (i : Fin (m₀ + 1))
    (E : Sheet ι steps → Prop) (he : ∀ w, E w → Keep B T u U (w i)) :
    (screen B T P n steps).avg (fun w => mark (E w)) ≤
      keepFactor ι * (Real.exp (-rung x m₀ i.val) + fraction t v) := by
  refine (Law.mono _ (fun w => mark_mono (he w))).trans ?_
  rw [screen_one _ _ _ _ _ i (fun y => mark (Keep B T u U y))]
  exact hf.pass T (hc i).1


end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
