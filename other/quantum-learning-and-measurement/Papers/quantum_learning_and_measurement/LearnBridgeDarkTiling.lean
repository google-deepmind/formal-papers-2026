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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkOffsets

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Separation and total charge of the interpolation grids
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

namespace Leak

variable {z : Fin l → ℤ} {H : ℝ}

variable {d : ℕ}

open scoped Classical in
theorem node_gap (n : ℤ) (ℓ : ℕ) (r : Fin d) (i j : Fin l) (h : i ≠ j) :
    (2:ℝ)*d ≤ |(node n ℓ r i:ℝ)-node n ℓ r j| := by
  have he (i : Fin l) : node n ℓ r i =
      ↑((2:ℕ)^ℓ) + (n-↑((2:ℕ)^ℓ))%2 + 2*↑(r.val + d*i.val) := rfl
  have hg : (2:ℤ)*d ≤ |node n ℓ r i-node n ℓ r j| := by
    rw [he,he,le_abs]
    have hi := Fin.val_ne_of_ne h
    rcases lt_or_gt_of_ne hi with hij | hij
    · have hh := Nat.mul_le_mul_left d (Nat.succ_le_of_lt hij)
      rw [Nat.mul_succ] at hh
      omega
    have hh := Nat.mul_le_mul_left d (Nat.succ_le_of_lt hij)
    rw [Nat.mul_succ] at hh
    omega
  exact_mod_cast hg

open scoped Classical in
theorem Tiling.nodes (ht : Tiling ℓ l d) (n : ℤ) (r : Fin d) :
    Nodes (node n ℓ r : Fin l → ℤ) n (size ℓ) := by
  refine ⟨size_one _,fun i => ?_,fun i => ?_,fun i => ?_,fun i j h => ?_⟩
  · unfold size
    exact_mod_cast (node_range ht n r i).1
  · unfold size
    exact_mod_cast (node_range ht n r i).2.le
  · rw [Int.even_iff]
    unfold node
    omega
  have hh : size ℓ ≤ 4*(l:ℝ)*d := by unfold size; exact_mod_cast ht.hi
  linarith [mul_le_mul_of_nonneg_left (node_gap n ℓ r i j h) (Nat.cast_nonneg (α := ℝ) l)]

open scoped Classical in
theorem Tiling.sum (ht : Tiling ℓ l d) (n : ℤ) (f : ℤ → ℝ) (hf : ∀ m, 0 ≤ f m) :
    ∑ r : Fin d, ∑ i : Fin l, f (node n ℓ r i) ≤ ∑ m ∈ shell ℓ, f m := by
  rw [sum_comm]
  have he : ∑ i : Fin l, ∑ r : Fin d, f (node n ℓ r i) =
      ∑ x : Fin l × Fin d, f (node n ℓ x.2 x.1) := by rw [Fintype.sum_prod_type]
  rw [he]
  refine sum_le_sum_of_injOn _ (node_injective n ℓ l d).injOn ?_
    (fun _ _ => le_rfl) (fun m _ _ => hf m)
  intro m hm
  obtain ⟨x,_,rfl⟩ := mem_image.mp hm
  exact node_shell ht n x.2 x.1


end Leak
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
