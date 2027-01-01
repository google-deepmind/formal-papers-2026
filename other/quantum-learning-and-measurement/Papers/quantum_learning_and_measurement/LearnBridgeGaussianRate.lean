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

public import Papers.quantum_learning_and_measurement.LearnBridgeSurveyReliability

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A deterministic two-batch upper rate with a finite physical output
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick
namespace Readout


open Calibration ProductTest Samples Bands Tuning

variable {G σ δ C r : ℝ} {J : ℕ} [Nonempty ι]
  (T : Tuning M G) (P : Spectrum ι M)

namespace Plan
variable (U : Plan)
variable {β ε : ℝ} {N : ℕ}

open scoped Classical in
theorem price_one (s : ℝ) (he : 0 < ε) (he' : ε ≤ 1) : 1 ≤ price s ε :=
  ((one_le_div (pow_pos he 2)).mpr (pow_le_one₀ he.le he')).trans (le_max_left _ _)

open scoped Classical in
/-- `rescale` is given by `max (C^2) (C^(1+1/s))`. -/
def rescale (s C : ℝ) := max (C^2) (C^(1+1/s))

open scoped Classical in
theorem price_scale (s : ℝ) (he : 0 < ε) (hc : 0 < C) :
    price s (ε/C) ≤ rescale s C * price s ε := by
  apply max_le
  · rw [show 1/(ε/C)^2 = C^2*(1/ε^2) by field_simp]
    exact mul_le_mul (le_max_left _ _) (le_max_left _ _) (by positivity)
      ((sq_nonneg _).trans (le_max_left _ _))
  rw [Real.div_rpow he.le hc.le,Real.rpow_neg hc.le,div_inv_eq_mul,mul_comm]
  exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (by positivity)
    ((sq_nonneg _).trans (le_max_left _ _))

open scoped Classical in
/-- `Achieves` has type `Prop` in A deterministic two-batch upper rate with a finite physical
output. -/
def Achieves (ι : Type) [Fintype ι] [Nonempty ι] (s ε β : ℝ) (N : ℕ) : Prop :=
  ∃ U : Plan, U.prepaid ≤ N ∧ (∀ w, U.spent ι N w ≤ N) ∧
    ∃ decode : U.Capped ι → Model ι M s, ∀ P : Spectrum ι M, Moment P s →
      (U.capped T P N).avg (fun w => failure (metric G P (decode w).val ≤ ε)) ≤ β

open scoped Classical in
/-- `constantCost` is given by `costFactor T ι β * rescale s (Table.charge M G s (lossFactor T ι s
β))`. -/
def constantCost (ι : Type) [Fintype ι] (s β : ℝ) :=
  costFactor T ι β * rescale s (Table.charge M G s (lossFactor T ι s β))

open scoped Classical in
theorem cost_positive (hM : 0 ≤ M) (hb : 0 < β) : 0 < constantCost T ι s β := by
  have hf := inflate_pos hb (errorConstant_nonneg T ι s hM)
  have hc := zero_lt_one.trans_le (Table.charge_one M G s hf.le)
  exact mul_pos (inflate_pos hb (costConstant_pos T ι hM).le)
    ((pow_pos hc 2).trans_le (le_max_left _ _))

open scoped Classical in
theorem upper (hM : 0 ≤ M) (hs : 0 < s) (hb : 0 < β)
    (he : 0 < ε) (he' : ε ≤ 1) (hn : constantCost T ι s β * price s ε ≤ N) :
    Achieves T ι s ε β N := by
  let A := Table.charge M G s (lossFactor T ι s β)
  have hA : 1 ≤ A := Table.charge_one _ _ _ (inflate_pos hb
    (errorConstant_nonneg T ι s hM)).le
  have ha := zero_lt_one.trans_le hA
  let δ := ε/A
  have hd : 0 < δ := div_pos he ha
  obtain ⟨J,hJ⟩ := design_exists (order_pos hs) (order_le _) hd
    ((div_le_one ha).mpr (he'.trans hA))
  have hn' : costFactor T ι β * price s δ ≤ N :=
    (mul_le_mul_of_nonneg_left (price_scale s he ha)
      (inflate_pos hb (costConstant_pos T ι hM).le).le).trans
      (by rw [← mul_assoc]; exact hn)
  let V := dyadic (order s) δ J
  have h₁ := enough T hM hs hb hJ hn'
  refine ⟨V,h₁,V.cap ι h₁,V.read T hM s (lossFactor T ι s β * δ^4),fun P h => ?_⟩
  have h₂ := reliable T P hM hs hb hJ hn' h
  dsimp only at h₂
  have heq : A * δ = ε := mul_div_cancel₀ _ ha.ne'
  rwa [heq] at h₂

open scoped Classical in
theorem gaussian_rate (ι : Type) [Fintype ι] [Nonempty ι]
    (hM : 0 ≤ M) (hG : 0 < G) (hs : 0 < s) (hb : 0 < β) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ N : ℕ, (N : ℝ) ≤ c * price s ε ∧ Achieves (fixed M hG) ι s ε β N := by
  let T := fixed M hG
  let C := constantCost T ι s β
  have hc : 0 < C := cost_positive T hM hb
  refine ⟨C+1,by positivity,fun ε he he' =>
    ⟨⌈C * price s ε⌉₊,?_,upper T hM hs hb he he' (Nat.le_ceil _)⟩⟩
  rw [add_mul,one_mul]
  exact (Nat.ceil_lt_add_one (mul_pos hc (price_pos s he)).le).le.trans
    (add_le_add le_rfl (price_one s he he'))


end Plan
end Readout
end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
