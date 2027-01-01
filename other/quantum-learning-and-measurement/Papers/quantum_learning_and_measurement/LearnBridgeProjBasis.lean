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

public import Papers.quantum_learning_and_measurement.LearnBridgeProjResidual

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Identification with the unscaled reciprocal-power span on both parities
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Project
open ProductTest Samples Wick.Readout Bands Spectrum

variable {s M G t u v A b : ℝ} {ℓ l d k j : ℕ} {n : ℤ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M} {B : BinaryDevice} {T : Tuning M G}

open scoped Classical in
/-- `basis` is given by `WithLp.toLp 2 fun i => if decide (Even i.val) = a.1 then
(1/(i.val:ℝ))^(2+a.2) else 0`. -/
def basis (ℓ : ℕ) (a : Bool × ℕ) : E ℓ :=
  WithLp.toLp 2 fun i => if decide (Even i.val) = a.1 then
    (1/(i.val:ℝ))^(2+a.2) else 0

open scoped Classical in
/-- `dictionary` is given by `basis ℓ '' {p | p.2 < l}`. -/
def dictionary (l ℓ : ℕ) := basis ℓ '' {p | p.2 < l}

open scoped Classical in
theorem parity {m n : ℤ} (h : Even (m - n)) : decide (Even m) = decide (Even n) := by
  rw [Int.even_iff] at h
  simp only [Int.even_iff]
  rw [show m % 2 = n % 2 by omega]

open scoped Classical in
theorem basis_mem (ℓ : ℕ) (e : Bool) (hk : k < l) : basis ℓ (e,k) ∈ power l ℓ := by
  refine ⟨fun m p => if k = p ∧ decide (Even m) = e then Real.pi^(2+k) else 0,
    fun m n h => by simp only [parity h],fun i => ?_⟩
  rw [term,sum_eq_single k]
  · simp only [basis,WithLp.ofLp_toLp,true_and]
    split
    · rw [mul_left_comm,← pow_add,← mul_pow,Leak.inverse]
      congr 1
      field_simp
    simp
  · intro p _ hp
    simp [Ne.symm hp]
  simp [hk]

open scoped Classical in
/-- `pair` is given by `(c 0 k * (1/Real.pi)^(2+k)) • basis ℓ (true,k) + (c 1 k *
(1/Real.pi)^(2+k)) • basis ℓ (false,k)`. -/
def pair (ℓ : ℕ) (c : ℤ → ℕ → ℝ) (k : ℕ) : E ℓ :=
  (c 0 k * (1/Real.pi)^(2+k)) • basis ℓ (true,k) +
  (c 1 k * (1/Real.pi)^(2+k)) • basis ℓ (false,k)

open scoped Classical in
theorem pair_eval {c : ℤ → ℕ → ℝ} (hc : ∀ m n, Even (m - n) → c m = c n) (k : ℕ)
    (i : Index ℓ) :
    pair ℓ c k i = Leak.inverse i.val ^ 2 * (c i.val k * Leak.inverse i.val ^ k) := by
  rw [mul_left_comm,← pow_add,Leak.inverse,← one_div_mul_one_div,mul_pow]
  by_cases h : Even i.val
  · have he : Even (0-i.val) := by rw [Int.even_iff] at h ⊢; omega
    simp [pair,basis,h,hc 0 _ he,mul_assoc]
  have he : Even (1-i.val) := by rw [Int.even_iff] at h ⊢; omega
  simp [pair,basis,h,hc 1 _ he,mul_assoc]

open scoped Classical in
theorem parity_space (l ℓ : ℕ) : power l ℓ = Submodule.span ℝ (dictionary l ℓ) := by
  apply le_antisymm
  · rintro x ⟨c,hc,hx⟩
    have he : x = ∑ k ∈ range l, pair ℓ c k := by
      ext i
      rw [hx,term,mul_sum,WithLp.ofLp_sum,Finset.sum_apply]
      exact sum_congr rfl fun k _ => (pair_eval hc k i).symm
    rw [he]
    exact Submodule.sum_mem _ fun k hk => Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(true,k),mem_range.mp hk,rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(false,k),mem_range.mp hk,rfl⟩))
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨e,k⟩,hk,rfl⟩
  exact basis_mem ℓ e hk

open scoped Classical in
theorem active_projection (h : Active s ℓ) :
    space s ℓ = Submodule.span ℝ (dictionary ⌊s⌋₊ ℓ) := by
  rw [space,ite_eq_left h,parity_space]


end Project
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
