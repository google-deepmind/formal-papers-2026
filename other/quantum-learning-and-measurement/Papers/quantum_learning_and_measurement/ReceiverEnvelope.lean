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

public import Papers.quantum_learning_and_measurement.ReceiverPeak

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# One certificate bounds every strength vector on the interval
-/

noncomputable section
namespace QuantumLearning.Receiver

open GuardedPhase

/-- `PriceBound` is given by `∀ {n : ℕ} (d : Fin n → ℕ), List.ofFn d = ds → ∀ b ∈ cube (Fin n),
response (fun i => (d i:ℝ)) (fun _ => costRatio) b ^ 2 ≤ q`. -/
def PriceBound (ds : List ℕ) (q : ℝ) : Prop :=
  ∀ {n : ℕ} (d : Fin n → ℕ), List.ofFn d = ds →
    ∀ b ∈ cube (Fin n), response (fun i => (d i:ℝ)) (fun _ => costRatio) b ^ 2 ≤ q

theorem PriceBound.mono {ds : List ℕ} {q t : ℝ} (h : PriceBound ds q) (ht : q ≤ t) :
    PriceBound ds t := fun d hd b hb => (h d hd b hb).trans ht

variable {n T J K : ℕ} {d w : Fin n → ℕ}

theorem product_charge (ht : 0 < T) (w : Fin n → ℕ) :
    (normalizer (fun _ => costRatio) (strengths (fun _ => costRatio) (fun i => mass T (w i))) ^
        2)⁻¹ =
    ((∏ i, charge T (w i):ℕ):ℝ) / (10000*(T:ℝ))^n := by
  rw [normalizer_sq (fun _ => costRatio_pos), ← Finset.prod_inv_distrib]
  simp only [strengths,tariff_eq ht,Finset.prod_div_distrib,Nat.cast_prod,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem quoted_bound (ht : 0 < T) (hs : ∑ i, w i = T)
    (hq : ∀ i, quote T J (d i) (w i) = true)
    (hp : J * ∏ i, charge T (w i) ≤ K * (10000 * T) ^ n) (b : Fin n → ℝ)
    (hb : b ∈ cube (Fin n)) :
    response (fun i => (d i:ℝ)) (fun _ => costRatio) b ^ 2 ≤ (K:ℝ) := by
  have hx : 0 < (T:ℝ) := Nat.cast_pos.mpr ht
  have hm : (fun i => mass T (w i)) ∈ simplex (Fin n) := by
    refine ⟨fun i => mass_pos ht (hq i),?_⟩
    rw [show (∑ i, mass T (w i)) = ∑ i, (w i:ℝ)/T from rfl,
      ← Finset.sum_div,← Nat.cast_sum,hs,div_self hx.ne']
  have h0 : 0 ≤ response (fun i => (d i:ℝ)) (fun _ => costRatio) b :=
    div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hb i).1)
      (normalizer_pos (fun _ => costRatio_pos) _).le
  have h1 := response_bound_of_le (d := fun i => (d i:ℝ)) hm (fun _ => costRatio_pos) hb
    (Real.sqrt_nonneg (J:ℝ)) (fun i => peak_local ht (hq i))
  apply le_trans (pow_le_pow_left₀ h0 h1 2)
  rw [div_pow,Real.sq_sqrt (Nat.cast_nonneg _),div_eq_mul_inv,product_charge ht,
    ← mul_div_assoc,div_le_iff₀ (by positivity)]
  exact_mod_cast hp

end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
