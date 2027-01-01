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

public import Papers.quantum_learning_and_measurement.BlockJacobian
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A divergence bound on a cube

Apply the divergence theorem on a cube to the estimation bias minus a small
multiple of the identity. A uniform lower bound on the divergence cannot
exceed the bound coming from the normal component on the faces.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

namespace Lower

open MeasureTheory

variable {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem continuous_divergence {f : κ → (κ → ℝ) → ℝ}
    (hf : ∀ i, ContDiff ℝ 1 (f i)) : Continuous (divergence f) :=
  continuous_finsetSum _ fun i _ =>
    ((hf i).continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem subtract_linear {f : κ → (κ → ℝ) → ℝ} (hf : ∀ i, ContDiff ℝ 1 (f i))
    (c : ℝ) (x : κ → ℝ) :
    divergence (fun i z => f i z - c * z i) x =
      divergence f x - Fintype.card κ * c := by
  have h (i : κ) : part (fun z => f i z - c * z i) x i = part (f i) x i - c := by
    have hd := (((hf i).differentiable one_ne_zero x).hasFDerivAt.sub
      ((hasFDerivAt_apply (𝕜 := ℝ) i x).const_mul c)).fderiv
    unfold part
    rw [show fderiv ℝ (fun z => f i z - c * z i) x = _ from hd]
    change _ - c * (Pi.single i 1 : κ → ℝ) i = _
    rw [Pi.single_eq_same, mul_one]
    rfl
  simp only [divergence, h, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]

private theorem inward {f : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ}
    (hf : ∀ i, ContDiff ℝ 1 (f i)) {a b : Fin (n + 1) → ℝ} (hab : ∀ i, a i < b i)
    (ha : ∀ i x, x i = a i → 0 ≤ f i x) (hb : ∀ i x, x i = b i → f i x ≤ 0)
    {l : ℝ} (hd : ∀ x ∈ Set.Icc a b, l ≤ divergence f x) :
    l ≤ 0 := by
  have hle : a ≤ b := fun i => (hab i).le
  have hi : IntegrableOn (divergence f) (Set.Icc a b) :=
    (continuous_divergence hf).continuousOn.integrableOn_Icc
  have hh := integral_divergence_of_hasFDerivAt_off_countable' a b hle f
    (fun i => fderiv ℝ (f i)) ∅ Set.countable_empty
    (fun i => (hf i).continuous.continuousOn)
    (fun x _ i => ((hf i).differentiable one_ne_zero x).hasFDerivAt) hi
  have hi₀ : (∫ x in Set.Icc a b, divergence f x) ≤ 0 := by
    refine hh.le.trans ?_
    refine sum_nonpos fun i _ => sub_nonpos.mpr (le_trans (integral_nonpos ?_) (integral_nonneg ?_))
    · intro x
      exact hb i _ (Fin.insertNth_apply_same _ _ _)
    · intro x
      exact ha i _ (Fin.insertNth_apply_same _ _ _)
  have h := (setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne) hi
    measurableSet_Icc hd).trans hi₀
  rw [setIntegral_const, Measure.real_def, Real.volume_Icc_pi_toReal hle, smul_eq_mul] at h
  exact nonpos_of_mul_nonpos_right h (prod_pos fun i _ => sub_pos.mpr (hab i))

/-- If |fᵢ| ≤ c r on the whole space then the divergence of f cannot stay
strictly above c times the dimension on the cube of radius r. -/
theorem cube_bound {f : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ}
    (hf : ∀ i, ContDiff ℝ 1 (f i)) {r c l : ℝ} (hr : 0 < r)
    (hbound : ∀ i x, |f i x| ≤ c * r)
    (hd : ∀ x, (∀ i, |x i| ≤ r) → l ≤ divergence f x) :
    l ≤ Fintype.card (Fin (n + 1)) * c := by
  apply sub_nonpos.mp
  let g := fun i x => f i x - c * x i
  have hg : ∀ i, ContDiff ℝ 1 (g i) := fun i => (hf i).sub (contDiff_const.mul
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i).contDiff)
  apply inward hg (a := fun _ => -r) (b := fun _ => r) (fun _ => neg_lt_self hr)
  · intro i x hx
    unfold g
    rw [hx, mul_neg]
    exact sub_nonneg.mpr (abs_le.mp (hbound i x)).1
  · intro i x hx
    unfold g
    rw [hx]
    exact sub_nonpos.mpr (abs_le.mp (hbound i x)).2
  · intro x hx
    rw [show divergence g x = _ from subtract_linear hf c x]
    exact sub_le_sub (hd x fun i => abs_le.mpr ⟨hx.1 i, hx.2 i⟩) le_rfl

end Lower


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
