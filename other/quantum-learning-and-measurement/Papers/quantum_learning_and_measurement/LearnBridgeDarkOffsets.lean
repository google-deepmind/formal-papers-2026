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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkTransfer

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Disjoint, parity-matched interpolation grids in one dyadic band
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
/-- Fields of `Tiling` for disjoint, parity-matched interpolation grids in one dyadic band: `lo`,
`hi`, `pos`. -/
structure Tiling (ℓ l d : ℕ) : Prop where
  /-- `Tiling.lo` has type `2*l*d ≤ 2^ℓ`. -/
  lo : 2*l*d ≤ 2^ℓ
  /-- `Tiling.hi` has type `2^ℓ ≤ 4*l*d`. -/
  hi : 2^ℓ ≤ 4*l*d
  /-- `Tiling.pos` has type `0 < d`. -/
  pos : 0 < d

open scoped Classical in
theorem tiling (hl : 0 < l) (h : 2 * l ≤ 2 ^ ℓ) : ∃ d, Tiling ℓ l d := by
  let d := 2^ℓ/(2*l)
  have hd : 0 < d := Nat.div_pos h (by positivity)
  have he : 2^ℓ < 2*l*d + 2*l := by
    have hu : 2^ℓ % (2*l) < 2*l := Nat.mod_lt _ (by positivity)
    have := Nat.div_add_mod (2^ℓ) (2*l)
    unfold d
    omega
  refine ⟨d,Nat.mul_div_le _ _,?_,hd⟩
  linarith [Nat.mul_le_mul_left (2*l) hd]

open scoped Classical in
/-- `node` is given by `↑((2:ℕ)^ℓ) + (n-↑((2:ℕ)^ℓ))%2 + 2*↑(finProdFinEquiv (i,r)).val`. -/
def node (n : ℤ) (ℓ : ℕ) (r : Fin d) (i : Fin l) : ℤ :=
  ↑((2:ℕ)^ℓ) + (n-↑((2:ℕ)^ℓ))%2 + 2*↑(finProdFinEquiv (i,r)).val

open scoped Classical in
theorem node_range (ht : Tiling ℓ l d) (n : ℤ) (r : Fin d) (i : Fin l) :
    (↑((2:ℕ)^ℓ) : ℤ) ≤ node n ℓ r i ∧ node n ℓ r i < 2*↑((2:ℕ)^ℓ) := by
  have he := (finProdFinEquiv (i,r)).isLt
  have hh : 2*(l*d) ≤ 2^ℓ := by rw [← mul_assoc]; exact ht.lo
  unfold node
  omega

open scoped Classical in
theorem node_shell (ht : Tiling ℓ l d) (n : ℤ) (r : Fin d) (i : Fin l) :
    node n ℓ r i ∈ shell ℓ := by
  have hh := node_range ht n r i
  rw [shell_iff,pow_succ]
  omega

open scoped Classical in
theorem node_injective (n : ℤ) (ℓ l d : ℕ) :
    Function.Injective (fun x : Fin l × Fin d => node n ℓ x.2 x.1) := by
  rintro ⟨i,r⟩ ⟨j,u⟩ h
  change node n ℓ r i = node n ℓ u j at h
  unfold node at h
  apply finProdFinEquiv.injective
  ext
  omega


end Leak
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
