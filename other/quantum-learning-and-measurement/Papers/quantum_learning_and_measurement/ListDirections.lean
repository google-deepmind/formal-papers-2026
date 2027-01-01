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

public import Papers.quantum_learning_and_measurement.ListFee

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! # Simultaneous rounding and search slack

The analytic constant is 271/400. A coefficient of 369/250 pays
for the 32-point angular grid and a factor of 1025/1024 in the
search, leaving a certified price of 1467/1000 after both losses.
-/

noncomputable section
namespace QuantumLearning.FifthSearch

open Set Matrix _root_.Papers.quantum_learning_and_measurement.Phase WordBinary WordFamily
    WordSelection Fifth
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator


variable {ι Ω : Type} {n : ι → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    [∀ i, Nonempty (n i)] {slots : Ω → Finset ι} {S : Stream.Spaces n}
    {X Y : ∀ i, Mat (n i)} {α : ℝ} {k m l : ℕ}

variable (hv : ∀ i, traceless (S i)) (hx : ∀ i, proc (S i) (X i))
    (hy : ∀ i, proc (S i) (Y i))

variable [Fintype Ω] [DecidableEq ι] [Nonempty Ω]

theorem grid_witness (slots : Ω → Finset ι) (ht : 0 < familyT slots S X Y) :
    ∃ j : Fin 32, ∃ w : Ω, ∃ Z : ∀ i : slots w, Mat (n i),
      (∀ i : slots w, cross (S i) (Z i)) ∧
      price (familyT slots S X Y) ≤ 1024/1025 * value (menu hv hx hy j) 1 (slots w) Z := by
  obtain ⟨H,h,he⟩ := familyT_attained slots hv X Y
  have h1 := advantage_le_one h hx hy
  rw [he] at h1
  let T := familyT slots S X Y
  have hp : 0 < T * (1 - T^2/18) := mul_pos ht (by dsimp [T]; nlinarith)
  let κ := 369/250 * T * (1 - T^2/18)
  have hk : 0 < κ := by unfold κ; linarith only [hp]
  have hex : ∃ w : Ω, ∃ Z : ∀ i : slots w, Mat (n i),
      (∀ i : slots w, cross (S i) (Z i)) ∧
      κ * allowance (onWord (slots w) X) (onWord (slots w) Y) Z <
        ‖Stream.binaryContrast (onWord (slots w) X) (onWord (slots w) Y) Z‖ := by
    by_contra! hn
    have hs (w : Ω) : Within (onWord (slots w) S) (onWord (slots w) X)
        (onWord (slots w) Y) κ := hn w
    have hb := test_upper h hv hx hy hk hs
    rw [he] at hb
    unfold κ T at hb
    unfold T at hp
    linarith only [hb,hp]
  obtain ⟨w,Z,hz,hs⟩ := hex
  let z := Stream.binaryContrast (onWord (slots w) X) (onWord (slots w) Y) Z
  obtain ⟨j,hj⟩ := phase_rounding z
  refine ⟨j,w,Z,hz,?_⟩
  rw [ratio_eq,full,← mul_div_assoc]
  have h0 := allowance_pos (V:=onWord (slots w) S)
    (X:=onWord (slots w) X) (Y:=onWord (slots w) Y)
    (fun i => hx i) (fun i => hy i) hz
  apply (le_div_iff₀ h0).mpr
  have hc := mul_le_mul_of_nonneg_right Stream.cos_grid_199.le (norm_nonneg z)
  have hb := mul_pos hp h0
  change price T * _ ≤ 1024/1025 * (root32 j * z).re
  change κ * _ < ‖z‖ at hs
  unfold price
  unfold κ at hs
  linarith only [hs,hc,hj,hb]

end QuantumLearning.FifthSearch

end

end Papers.quantum_learning_and_measurement
