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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkIssue

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A common risk estimate for fixed and adaptive reporting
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

namespace Issue
variable [Nonempty ι]

open scoped Classical in
/-- `outputFactor` is given by `fixedFactor T ι p + reportFactor T ι p`. -/
def outputFactor (T : Tuning M G) (ι : Type) [Fintype ι] (p : ℕ) :=
  fixedFactor T ι p + reportFactor T ι p

open scoped Classical in
theorem output_pos (T : Tuning M G) (ι : Type) [Fintype ι] [Nonempty ι] (p : ℕ) :
    0 < outputFactor T ι p :=
  add_pos (fixedFactor_pos _ _ _) (reportFactor_pos _ _ _)

open scoped Classical in
theorem order_moment (B : BinaryDevice) (T : Tuning M G) (r j : ℕ)
    (hp : Moment P s) (hs : 0 < s) (hδ : 0 < δ) (ht : 0 < t) (hn : n ∈ shell ℓ) :
    let D := order B T ι s δ t r ℓ
    (D.law B T P n).avg (fun y => near (D.guess B T y) (target P n)^(2*j)) ≤
      outputFactor T ι (2*j) * (t^(2*j) + δ^(2*j)*reserve P s n^j) := by
  have hr := reserve_nonneg P s n
  have hf := fixedFactor_pos T ι (2*j)
  have ha := reportFactor_pos T ι (2*j)
  generalize hd : order B T ι s δ t r ℓ = D
  rw [order] at hd
  by_cases h : s = 1 ∧ r ≠ 0
  · rw [ite_eq_left h] at hd
    subst D
    dsimp only
    have hk := (div_le_iff₀ ht).mp (taps_ge B (1/t))
    exact (adaptive_moment B T P n (2*j) ht hk).trans
      (mul_le_mul (le_add_of_nonneg_left hf.le)
        (le_add_of_nonneg_right (by positivity : 0 ≤ δ^(2*j)*reserve P s n^j)) (by positivity)
            (output_pos _ _ _).le)
  · rw [ite_eq_right h] at hd
    subst D
    dsimp only
    obtain ⟨hk,h₀,h₁⟩ := fixed_bounds B P.nonneg ht hδ h ℓ
    let k := taps B (bill B M s δ t r ℓ)
    have he := fixed_avg B T P n k (fun y => near (recover B T y) (target P n)^(2*j))
    exact he.le.trans ((fixed_moment T j ht hδ hr hk (fixed_variance hp hs hn h₀ h₁)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right ha.le) (by positivity)))

open scoped Classical in
theorem fixed_used (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M) (n : ℤ) (k : ℕ) :
    ((fixed k).law B T P n).avg (fun y => B.κ * ((fixed k).price y:ℝ)) =
      width ι * (k*B.κ) := by
  simp only [price,fixed,zero_add,Nat.cast_mul]
  refine (Law.const ((fixed k).law B T P n) (B.κ * (↑(width ι) * ↑k))).trans ?_
  ring


end Issue
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
