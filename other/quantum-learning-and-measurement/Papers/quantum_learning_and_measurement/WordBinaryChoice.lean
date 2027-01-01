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

public import Papers.quantum_learning_and_measurement.WordBinaryFamily

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Selecting a single word and direction

Each angle uses the same direction for the sum of all contrasts in its
word. Compare the recovered scores over all word-angle pairs. Every
maximizing pair works, independently of ties in the individual programs.
-/

open Matrix Phase
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section
namespace QuantumLearning.WordBinary
open WordFamily

variable {ι Ω : Type} {n : ι → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  {slots : Ω → Finset ι} {S : Stream.Spaces n} {X Y : ∀ i, Mat (n i)}
  {r : Ω → Fin 32 → ℝ} {W : ∀ w, Fin 32 → ∀ i : slots w, Mat (n i)}

/-- `Grid` is given by `∀ w, Stream.binaryGrid (onWord (slots w) S) (onWord (slots w) X) (onWord
(slots w) Y) (r w) (W w)`. -/
def Grid (slots : Ω → Finset ι) (S : Stream.Spaces n) (X Y : ∀ i, Mat (n i))
    (r : Ω → Fin 32 → ℝ) (W : ∀ w, Fin 32 → ∀ i : slots w, Mat (n i)) : Prop :=
  ∀ w, Stream.binaryGrid (onWord (slots w) S) (onWord (slots w) X) (onWord (slots w) Y) (r w) (W w)

/-- `merit` is given by `Stream.binaryScore (onWord (slots w) X) (onWord (slots w) Y) ((r w j)⁻¹ •
W w j)`. -/
def merit (slots : Ω → Finset ι) (X Y : ∀ i, Mat (n i))
    (r : Ω → Fin 32 → ℝ) (W : ∀ w, Fin 32 → ∀ i : slots w, Mat (n i))
    (w : Ω) (j : Fin 32) : ℝ :=
  Stream.binaryScore (onWord (slots w) X) (onWord (slots w) Y) ((r w j)⁻¹ • W w j)

variable [∀ i, Nonempty (n i)]

theorem grid_exists (slots : Ω → Finset ι) (hv : ∀ i, traceless (S i))
    (hx : ∀ i, proc (S i) (X i)) (hy : ∀ i, proc (S i) (Y i)) :
    ∃ r W, Grid slots S X Y r W := by
  choose r W h using fun w => Stream.binaryGrid.exists_solutions
    (V := onWord (slots w) S) (X := onWord (slots w) X) (Y := onWord (slots w) Y)
    (fun i => hv i) (fun i => hx i) (fun i => hy i)
  exact ⟨r, W, h⟩

variable [Fintype Ω] [Nonempty Ω]

theorem Grid.score (g : Grid slots S X Y r W) (hv : ∀ i, traceless (S i))
    (hx : ∀ i, proc (S i) (X i)) (hy : ∀ i, proc (S i) (Y i))
    {w : Ω} {j : Fin 32} (hb : ∀ v k, merit slots X Y r W v k ≤ merit slots X Y r W w j) :
    Real.cos (Real.pi / 32) * maxK slots S X Y ≤ merit slots X Y r W w j := by
  obtain ⟨v, he⟩ := maxK_eq slots S X Y
  obtain ⟨k, _, _, h⟩ := (g v).best (fun i => hv i) (fun i => hx i) (fun i => hy i)
  rw [he]
  exact h.trans (hb v k)

variable [DecidableEq ι]

/-- Any winning pair gives a concrete matrix design with the full constant. -/
theorem Grid.winner (g : Grid slots S X Y r W) (hv : ∀ i, traceless (S i))
    (hx : ∀ i, proc (S i) (X i)) (hy : ∀ i, proc (S i) (Y i))
    {w : Ω} {j : Fin 32} (hb : ∀ v k, merit slots X Y r W v k ≤ merit slots X Y r W w j)
    {F : ∀ i : slots w, Mat (n i)} (hf : ∀ i : slots w, tester (S i) (F i)) :
    ∃ u H K, Certificate (onWord (slots w) S) (onWord (slots w) X) (onWord (slots w) Y)
      (familyT slots S X Y)
      (design (onWord (slots w) X) (onWord (slots w) Y) ((r w j)⁻¹ • W w j) F) u H K := by
  have hs := (mul_le_mul_of_nonneg_right Phase.cos_grid.le (maxK_nonneg slots hv hx hy)).trans
    (g.score hv hx hy hb)
  exact from_score (fun i => hx i) (fun i => hy i) (g w j).1.recover.1 hf hs
    (familyT_upper slots hv hx hy)

theorem grid_family_sixth (g : Grid slots S X Y r W) (hv : ∀ i, traceless (S i))
    (hx : ∀ i, proc (S i) (X i)) (hy : ∀ i, proc (S i) (Y i)) :
    ∃ w j, (∀ v k, merit slots X Y r W v k ≤ merit slots X Y r W w j) ∧
      achievable (onWord (slots w) S) (onWord (slots w) X) (onWord (slots w) Y)
        (familyT slots S X Y) := by
  obtain ⟨⟨w, j⟩, _, h⟩ := Finset.univ.exists_max_image
    (fun p : Ω × Fin 32 => merit slots X Y r W p.1 p.2) Finset.univ_nonempty
  have hb (v k) : merit slots X Y r W v k ≤ merit slots X Y r W w j :=
    h (v, k) (Finset.mem_univ _)
  obtain ⟨u, H, K, hc⟩ := g.winner hv hx hy hb (fun i => uniform_tester (hv i))
  exact ⟨w, j, hb, _, u, H, K, hc⟩

/-- A single preselected word and phase readout suffice for the full benchmark. -/
theorem family_sixth (slots : Ω → Finset ι) (hv : ∀ i, traceless (S i))
    (hx : ∀ i, proc (S i) (X i)) (hy : ∀ i, proc (S i) (Y i)) :
    ∃ w, achievable (onWord (slots w) S) (onWord (slots w) X) (onWord (slots w) Y)
      (familyT slots S X Y) := by
  obtain ⟨_, _, g⟩ := grid_exists slots hv hx hy
  obtain ⟨w, _, _, h⟩ := grid_family_sixth g hv hx hy
  exact ⟨w, h⟩

theorem family_comparison (slots : Ω → Finset ι) (hv : ∀ i, traceless (S i))
    (hx : ∀ i, proc (S i) (X i)) (hy : ∀ i, proc (S i) (Y i)) :
    ∃ w, familyT slots S X Y / 6 ≤
        Stream.tAll (onWord (slots w) S) (onWord (slots w) X) (onWord (slots w) Y) ∧
      Stream.tAll (onWord (slots w) S) (onWord (slots w) X) (onWord (slots w) Y) ≤
        familyT slots S X Y := by
  obtain ⟨w, _, _, _, _, h⟩ := family_sixth slots hv hx hy
  refine ⟨w, (h.advantage (fun i => hx i) (fun i => hy i)).trans
    (h.valid.le_tAll (fun i => hv i) _ _), ?_⟩
  obtain ⟨A, B, hj, he⟩ := Stream.tAll_attained (V := onWord (slots w) S)
    (fun i => hv i) (onWord (slots w) X) (onWord (slots w) Y)
  obtain ⟨H, ht, ha⟩ := single_test slots w hj
  rw [← he, ← ha X, ← ha Y]
  exact le_familyT ht hx hy


end QuantumLearning.WordBinary
end

end Papers.quantum_learning_and_measurement
