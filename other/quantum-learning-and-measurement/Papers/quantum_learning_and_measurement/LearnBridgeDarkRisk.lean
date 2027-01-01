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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkSelect

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Per-frequency risk at arbitrary depth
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

variable {e : ℝ}

variable [Nonempty ι]

open scoped Classical in
theorem selected_risk (T : Tuning M G) (hc : Certified B h t u x steps)
    (hf : Forecast P n U h t u v e) (hl : Ladder x r m₀)
    (hC : 0 ≤ C) (ha : 0 ≤ a) (hp : 2 ≤ p₀) (hu : u = A * t)
    (L : Law X) (g : X → Feature ι)
    (hr : L.avg (fun y => near (g y) (target P n) ^ p₀) ≤ C * (t ^ p₀ + a)) :
    (screen B T P n steps).avg (fun w =>
      L.avg (fun y => near (decideMode B T u U w (g y)) (target P n)^p₀)) ≤
      riskFactor T ι p₀ C A * (t^p₀/x + t^p₀ * fraction t v + a + e^p₀) := by
  simp_rw [mode_loss,Law.add,Law.right]
  have ht := hf.low
  have he := hf.errorNonneg
  have hA : 0 < A := pos_of_mul_pos_left (hu ▸ hf.positive) ht.le
  have hm := zero_lt_one.trans hl.large
  have hv := fraction_nonneg ht hf.trueNonneg
  have h₁ := (mul_le_mul_of_nonneg_left hr (Law.nonneg (screen B T P n steps)
    (fun w => mark_pos (Passed B T u U w)))).trans (passed_loss T hc hf hl hC ha p₀)
  have h₂ := rejection_loss T hc hf hp hu
  refine (add_le_add h₁ h₂).trans ?_
  rw [riskFactor,add_mul (keepFactor ι * C)]
  have hk := zero_lt_one.trans_le (keepFactor_one ι)
  have hd := dropFactor_pos T ι p₀
  exact add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
    (by positivity)) (mul_le_mul_of_nonneg_left (by linarith [show 0 ≤ t^p₀/x by positivity])
      (by positivity))

open scoped Classical in
/-- `spread` is given by `1 + anchorFactor ι M s A`. -/
def spread (ι : Type) [Fintype ι] (M s A : ℝ) := 1 + anchorFactor ι M s A

omit [Nonempty ι] in
open scoped Classical in
theorem spread_ge (ι : Type) [Fintype ι] (hM : 0 ≤ M) (s : ℝ) (hA : 0 ≤ A) :
    1 ≤ spread ι M s A :=
  le_add_of_nonneg_right (anchorFactor_nonneg ι hM s hA)

omit [Nonempty ι] in
open scoped Classical in
theorem forecast (hp : Moment P s) (hq : Moment Q s) (hd : Layout s δ K J)
    (hP : Anchor P s δ A K F) (hQ : Anchor Q s δ A K F) (hA : 0 ≤ A)
    (ha : Active s K ℓ) (hn : n ∈ shell ℓ) :
    Forecast P n (base Q s n) (allowance ι M s ℓ) (pitch s δ J ℓ)
      (spread ι M s A * pitch s δ J ℓ) (residual P s n)
      (anchorFactor ι M s A * fine s δ ℓ) := by
  have hs := hd.frame.positive
  have hδ := hd.frame.accuracy
  have he := anchorFactor_nonneg ι P.nonneg s hA
  refine ⟨allowance_bound hq hs ha hn,baseline_power P n (allowance_bound hp hs ha hn),
    residual_nonneg _ _ _,mul_nonneg he (fine_pos _ hδ _).le,?_,pitch_pos _ hδ _ _,?_⟩
  · exact (near_trans _ (base P s n) _).trans
      (add_le_add le_rfl (extrapolated hp hq hd hP hQ hA ha hn))
  rw [spread,add_mul,one_mul,add_comm]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (fine_pitch _ _ _ _) he)


end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
