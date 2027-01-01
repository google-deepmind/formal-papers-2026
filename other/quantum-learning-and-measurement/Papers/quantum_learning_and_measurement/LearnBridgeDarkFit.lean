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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkMatch
public import Papers.quantum_learning_and_measurement.LearnBridgeOperationalSpectrum

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The noisy fit predicts all measurable record events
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
theorem inside (hP : loss P p₀ J H ≤ C * δ ^ p₀) (hQ : loss Q p₀ J H ≤ C * δ ^ p₀) :
    ∑ n ∈ frame J, near (target P n) (target Q n)^p₀ ≤
      2^p₀ * (2*C) * δ^p₀ := by
  have he (n : ℤ) := near_trans (target P n) (H n) (target Q n)
  simp_rw [near_symm (target P _) (H _)] at he
  refine (sum_le_sum fun n _ => power_pair (near_pos _ _) (near_pos _ _)
    (near_pos _ _) (he n) p₀).trans ?_
  rw [← mul_sum,sum_add_distrib]
  exact (mul_le_mul_of_nonneg_left (add_le_add hP hQ)
    (by positivity : 0 ≤ (2:ℝ)^p₀)).trans_eq (by ring)

open scoped Classical in
/-- `tolerance` is given by `1 + (2^p * (2*C) + tailPrice ι M s A p)`. -/
def tolerance (ι : Type) [Fintype ι] (M s A C : ℝ) (p : ℕ) :=
  1 + (2^p * (2*C) + tailPrice ι M s A p)

open scoped Classical in
theorem tolerance_ge (ι : Type) [Fintype ι] (hm : 0 ≤ M) (hs : 0 < s)
    (ha : 0 ≤ A) (hc : 0 ≤ C) (p : ℕ) : 1 ≤ tolerance ι M s A C p :=
  le_add_of_nonneg_right (add_nonneg (by positivity) (tailPrice_nonneg ι hm hs ha _))

open scoped Classical in
theorem full_loss (hp : Moment P s) (hq : Moment Q s) (hd : Layout s δ K J)
    (hP : Anchor P s δ A K F) (hQ : Anchor Q s δ A K F) (hA : 0 ≤ A)
    (he : Exponent s p₀) (hC : 0 ≤ C)
    (h₁ : loss P p₀ J H ≤ C * δ ^ p₀) (h₂ : loss Q p₀ J H ≤ C * δ ^ p₀)
    (S : Finset ℤ) :
    ∑ n ∈ S, near (target P n) (target Q n)^p₀ ≤
      (tolerance ι M s A C p₀ * δ)^p₀ := by
  rw [← sum_inter_add_sum_sdiff S (frame J)]
  refine (add_le_add ((sum_le_sum_of_subset_of_nonneg (inter_subset_right (s₁ := S))
    (fun n _ _ => pow_nonneg (near_pos _ _) _)).trans (inside h₁ h₂))
    (price_tail hp hq hd hP hQ hA he (fun _ hn => (mem_sdiff.mp hn).2))).trans ?_
  rw [← add_mul,mul_pow]
  have hp₀ : p₀ ≠ 0 := by have := he.four; omega
  exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left zero_le_one).trans
    (le_self_pow₀ (tolerance_ge ι P.nonneg hd.frame.positive hA hC p₀) hp₀))
    (pow_nonneg hd.frame.accuracy.le _)

variable [Nonempty ι]

open scoped Classical in
theorem matched (hm : 0 ≤ M) (hp : Moment P s) (hd : Layout s δ K J)
    (ha : Anchor P s δ A K F) (hc : loss P p₀ J H ≤ C * δ ^ p₀)
    (he : Exponent s p₀) (hA : 0 ≤ A) (hC : 0 ≤ C) :
    P.Close (matchModel hm s δ A C K J p₀ F H).val p₀ (tolerance ι M s A C p₀ * δ) := by
  let Q := matchModel hm s δ A C K J p₀ F H
  obtain ⟨h₁,h₂⟩ := matchModel_good hm hp hd ha hc
  intro i j S
  refine le_trans ?_ (full_loss hp Q.prop.1 hd ha h₁ hA he hC hc h₂ S)
  exact sum_le_sum fun n _ => pow_le_pow_left₀ (norm_nonneg _)
    ((norm_le_pi_norm (target P n - target Q.val n) (false,i,j)).trans (norm_le_radius _)) _

open scoped Classical in
/-- `amplification` is given by `1 + Wick.Receiver.scale p M G * tolerance ι M s A C p`. -/
def amplification (ι : Type) [Fintype ι] (M G s A C : ℝ) (p : ℕ) :=
  1 + Wick.Receiver.scale p M G * tolerance ι M s A C p

open scoped Classical in
theorem amplification_ge (ι : Type) [Fintype ι] (G : ℝ) (hm : 0 ≤ M) (ha : 0 ≤ A)
    (hc : 0 ≤ C) (he : Exponent s p₀) : 1 ≤ amplification ι M G s A C p₀ :=
  le_add_of_nonneg_right (mul_nonneg (Wick.Receiver.scale_nonneg _ _ (by have := he.four; omega))
    (zero_le_one.trans (tolerance_ge _ hm he.positive ha hc _)))

open scoped Classical in
theorem predict (G : ℝ) (hm : 0 ≤ M) (hp : Moment P s) (hd : Layout s δ K J)
    (ha : Anchor P s δ A K F) (hc : loss P p₀ J H ≤ C * δ ^ p₀)
    (he : Exponent s p₀) (hA : 0 ≤ A) (hC : 0 ≤ C) :
    Wick.During.distance G P (matchModel hm s δ A C K J p₀ F H).val ≤
      amplification ι M G s A C p₀ * δ := by
  have hl : 1 ≤ p₀ := by have := he.four; omega
  have hδ := hd.frame.accuracy
  have ht := zero_lt_one.trans_le (tolerance_ge ι hm he.positive hA hC p₀)
  refine (Wick.During.operational_four (D := id) G (matched hm hp hd ha hc he hA hC)
    hl (by positivity)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hδ.le


end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
