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

public import Papers.quantum_learning_and_measurement.LearnBridgeProjSpace
public import Papers.quantum_learning_and_measurement.LearnBridgeDarkTransfer

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Averaging reciprocal-frequency interpolation on disjoint grids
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

open Leak

open scoped Classical in
theorem term_transfer {z : Fin l → ℤ} (hz : Nodes z n b)
    {c : ℤ → ℕ → ℝ} (hc : ∀ m n, Even (m - n) → c m = c n) :
    term c l n = ∑ i, transfer z i n * term c l (z i) := by
  simp only [term,mul_sum]
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun k hk => ?_
  rw [monomial hz.injective (mem_range.mp hk),mul_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [hc _ _ (hz.parity i),transfer]
  have := hz.nonzero i
  field_simp

open scoped Classical in
/-- `point` has type `Index ℓ` in averaging reciprocal-frequency interpolation on disjoint grids.
-/
def point (ht : Tiling ℓ l d) (n : ℤ) (r : Fin d) (i : Fin l) : Index ℓ :=
  ⟨node n ℓ r i,mem_filter.mpr ⟨node_shell ht n r i,
    le_trans (by positivity) (node_range ht n r i).1⟩⟩

open scoped Classical in
theorem power_bound (ht : Tiling ℓ l d) (hℓ : ℓ ≠ 0)
    {x : E ℓ} (hx : x ∈ power l ℓ) (i : Index ℓ) (r : Fin d) :
    |x i| ≤ 4 * baseCost l * ∑ a, |x (point ht i.val r a)| := by
  obtain ⟨c,hc,ex⟩ := hx
  have hz := ht.nodes i.val r
  have hi := freq i hℓ
  have hb := size_pos ℓ
  have hi' := hb.trans_le hi
  rw [ex,term_transfer hz hc,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
  rw [abs_mul,ex]
  refine mul_le_mul_of_nonneg_right ((transfer_bound hz hi a).trans ?_) (abs_nonneg _)
  have := baseCost_pos l
  exact mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (by positivity) ((div_le_one hi').mpr hi))

open scoped Classical in
theorem total (ht : Tiling ℓ l d) (n : ℤ) (f : Index ℓ → ℝ) (hf : ∀ m, 0 ≤ f m) :
    ∑ r : Fin d, ∑ i : Fin l, f (point ht n r i) ≤ ∑ m, f m := by
  rw [sum_comm]
  have he : ∑ i : Fin l, ∑ r : Fin d, f (point ht n r i) =
      ∑ x : Fin l × Fin d, f (point ht n x.2 x.1) := by rw [Fintype.sum_prod_type]
  rw [he]
  refine sum_le_sum_of_injOn (fun x => point ht n x.2 x.1) ?_
    (subset_univ _) (fun _ _ => le_rfl) (fun m _ _ => hf m)
  exact fun _ _ _ _ h => node_injective n ℓ l d (congrArg Subtype.val h)

open scoped Classical in
theorem translate (ht : Tiling ℓ l d) (hℓ : ℓ ≠ 0)
    {x : E ℓ} (hx : x ∈ power l ℓ) (i : Index ℓ) :
    (d : ℝ) * |x i| ≤ 4 * baseCost l * ∑ a, |x a| := by
  have h := sum_le_sum (s := univ) (fun r _ => power_bound ht hℓ hx i r)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum] at h
  have := baseCost_pos l
  exact h.trans (mul_le_mul_of_nonneg_left (total ht i.val _ (fun _ => abs_nonneg _))
    (by positivity))


end Project
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
