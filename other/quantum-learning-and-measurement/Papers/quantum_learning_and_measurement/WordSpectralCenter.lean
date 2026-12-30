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

public import Papers.quantum_learning_and_measurement.WordSpectralTraverse

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The comparison on active slots is insensitive to unused calls
-/

noncomputable section
namespace QuantumLearning.WordSpectral

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory
open Real

variable {ι Ω : Type} {n : ι → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  {slots : Ω → Finset ι} {o : Ω → Type} [DecidableEq ι] [Fintype Ω] [∀ w, Fintype (o w)]

variable {U V : Gates n} (P : ∀ i, Pair (U i) (V i))

/-- `center` is given by `(P i).turn • V i`. -/
def center (i : ι) := (P i).turn • V i

omit [DecidableEq ι] in
lemma center_valid (hv : Valid V) : Valid (center P) := by
  intro i
  rw [center,conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,hv i,smul_smul,
    Complex.star_def,Complex.conj_mul',(P i).norm_turn]
  simp

omit [∀ i, DecidableEq (n i)] [Fintype Ω] [∀ w, Fintype (o w)] in
lemma response_congr (A : Blocks n slots o) (he : ∀ w, ∀ i ∈ slots w, U i = V i) :
    response A U = response A V := by
  have h (w : Ω) : input (slots w) U = input (slots w) V := by
    funext j
    exact Finset.prod_congr rfl fun i _ => by rw [he w i i.property]
  simp only [response,h]

theorem Normalized.compare {A : Blocks n slots o} {b : ℝ}
    (h : Normalized A) (hu : Valid U)
    (hc : Covered slots (fun i => (P i).b) b) (hb : b < π / 2) :
    cos b ≤ (⟪response A U,response A (center P)⟫_ℂ).re := by
  choose f hs he hv hx using fun i => (P i).traverse (hu i)
  have h₁ : (fun i => f i (-1/2)) = U := funext hs
  have h₂ : response A (fun i => f i (1/2)) = response A (center P) := by
    apply response_congr
    intro w i hi
    exact he i (lt_of_le_of_lt ((Finset.single_le_sum
      (f:=fun i => (P i).b) (fun j _ => (P j).pos) hi).trans (hc w)) hb)
  have hk := (h.upper (U:=fun t i => f i t) hc hx (fun t i => hv i t)).1 hb.le
  rwa [h₁,h₂] at hk

theorem Normalized.overlap {A : Blocks n slots o} {b : ℝ}
    (h : Normalized A) (hu : Valid U)
    (hc : Covered slots (fun i => (P i).b) b) :
    cos (min (π/2) b) ≤ ‖⟪response A U,response A (center P)⟫_ℂ‖ := by
  rcases lt_or_ge b (π/2) with hb|hb
  · rw [min_eq_right hb.le]
    exact (h.compare P hu hc hb).trans (Complex.re_le_norm _)
  rw [min_eq_left hb,Real.cos_pi_div_two]
  exact norm_nonneg _

end QuantumLearning.WordSpectral


end

end Papers.quantum_learning_and_measurement
