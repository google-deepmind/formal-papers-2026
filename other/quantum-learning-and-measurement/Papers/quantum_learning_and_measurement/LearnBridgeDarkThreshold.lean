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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkPrecision

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The two dyadic threshold regimes and their summable charges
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

open scoped Classical in
/-- `screenLoss` in the two dyadic threshold regimes and their summable charges. -/
def screenLoss (P : Spectrum ι M) (s δ : ℝ) (K J p : ℕ) (n : ℤ) :=
  let ℓ := Bands.level n
  let t := pitch s δ J ℓ
  if Active s K ℓ then t^p * fraction t (residual P s n) else 0

open scoped Classical in
/-- `surplus` is given by `((p:ℝ)-1)/4-s`. -/
def surplus (s : ℝ) (p : ℕ) := ((p:ℝ)-1)/4-s

open scoped Classical in
theorem surplus_pos (he : Exponent s p₀) : 0 < surplus s p₀ := he.large

open scoped Classical in
theorem screenLoss_nonneg (P : Spectrum ι M) (s : ℝ) (hδ : 0 < δ) (K J p : ℕ) (n : ℤ) :
    0 ≤ screenLoss P s δ K J p n := by
  unfold screenLoss
  dsimp only
  split
  · exact mul_nonneg (pow_nonneg (pitch_pos s hδ J _).le _)
      (fraction_nonneg (pitch_pos s hδ J _) (residual_nonneg _ _ _))
  exact le_rfl

open scoped Classical in
theorem screen_band (hp : Moment P s) (hd : Layout s δ K J) (ℓ p : ℕ) :
    ∑ n ∈ shell ℓ, screenLoss P s δ K J (p+1) n ≤
      4 * (size ℓ * fine s δ ℓ ^ (p+1)) +
        bandFactor ι M s * δ^(p+1) * (dyad ℓ (p/4-s) / dyad J (p/4-s)) := by
  have hs := hd.frame.positive
  have hδ := hd.frame.accuracy
  have hf := fine_pos s hδ ℓ
  have hc := coarse_pos hδ J ℓ
  have hb := bandFactor_nonneg ι P.nonneg s
  have hx := dyad_pos ℓ (p/4-s)
  have hy := dyad_pos J (p/4-s)
  have hz := size_pos ℓ
  by_cases ha : Active s K ℓ
  · rcases le_total (coarse δ J ℓ) (fine s δ ℓ) with h | h
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      refine (sum_le_sum (g := fun _ => fine s δ ℓ ^ (p+1)) ?_).trans ?_
      · intro n hn
        simp only [screenLoss,shell_level hn,ite_eq_left ha,pitch,max_eq_left h]
        exact mul_le_of_le_one_right (by positivity) (fraction_le _ _)
      rw [sum_const,nsmul_eq_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (shell_card ℓ) (by positivity)
    refine le_add_of_nonneg_of_le (by positivity) ?_
    refine (sum_le_sum (g := fun n => coarse δ J ℓ ^ p * residual P s n) ?_).trans ?_
    · intro n hn
      simp only [screenLoss,shell_level hn,ite_eq_left ha,pitch,max_eq_right h]
      exact fraction_cost hc p
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (residual_band hp hs ha) (pow_nonneg hc.le p)).trans ?_
    rw [mul_assoc (bandFactor _ _ _),mul_div_assoc',mul_comm _ (bandFactor _ _ _),mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (coarse_cost hd.frame ℓ p) hb
  have hh (n : ℤ) (hn : n ∈ shell ℓ) : screenLoss P s δ K J (p+1) n = 0 := by
    simp [screenLoss,shell_level hn,ha]
  rw [sum_eq_zero hh]
  positivity


end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
