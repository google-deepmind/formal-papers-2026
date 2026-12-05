/-
Copyright (c) 2026 Muhammad Nadir Shah Khan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Muhammad Nadir Shah Khan
-/
module

/- Source paper attribution (adapted work):
Adapted from Muhammad Nadir Shah Khan's “A Lean-verified norm limit for a random
principal Fourier submatrix” (CC BY 4.0). The proof code is licensed under Apache 2.0.
Source: https://claude.ai/artifact/CGCA72AQ9DErRmjm2F6Jqw
Source license: https://creativecommons.org/licenses/by/4.0/
-/

public import Papers.fourier_ten_percent.FourierFreeModelSeries
public import Papers.fourier_ten_percent.FourierDilutedGap
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The physical two-factor scalar resolvent for identical finite marginals.
The input slope inequality supplies absolute convergence in the word Hilbert
space. Ambient invertibility identifies the solution of the vacuum equation
with the actual ring inverse. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierFreeModel
open Monoid.CoprodI
open scoped InnerProductSpace ComplexConjugate

section Linear
variable {S : Type*} {G : S → Type*} [DecidableEq S] [∀ s, Monoid (G s)]
  [∀ s, DecidableEq (G s)] [∀ s, Fintype (G s)]

theorem colorOperator_add (p : ∀ s, Mass (G s)) (s : S) (f g : G s → ℂ) :
    colorOperator p s (f+g) = colorOperator p s f + colorOperator p s g := by
  have hd : Matrix.diagonal (f+g) = Matrix.diagonal f + Matrix.diagonal g := by
    ext i j
    by_cases h : i = j <;> simp [h]
  unfold colorOperator colorMatrix
  rw [hd,Matrix.mul_add,Matrix.add_mul]
  simp [block,add_smul,
    Finset.sum_add_distrib]

theorem colorOperator_smul (p : ∀ s, Mass (G s)) (s : S) (c : ℂ) (f : G s → ℂ) :
    colorOperator p s (c • f) = c • colorOperator p s f := by
  have hd : Matrix.diagonal (c • f) = c • Matrix.diagonal f := by
    ext i j
    by_cases h : i = j <;> simp [h]
  simp [colorOperator,colorMatrix,hd,block,smul_smul,
    Finset.smul_sum]

theorem colorOperator_const (p : ∀ s, Mass (G s)) (s : S) (c : ℂ) :
    colorOperator p s (fun _ => c) = c • 1 := by
  rw [← colorOperator_one p s,← colorOperator_smul]
  congr 1
  ext i
  simp

/-- Inverse-closedness applies to the actual norm-closed reduced algebra. -/
theorem inverse_mem_reduced (p : ∀ s, Mass (G s)) {A : Operator (Word G)}
    (hA : A ∈ reducedAlgebra p) (hu : IsUnit A) : Ring.inverse A ∈ reducedAlgebra p := by
  let B := reducedAlgebra p
  let : IsClosed (B : Set (Operator (Word G))) := StarSubalgebra.isClosed_topologicalClosure _
  let a : B := ⟨A,hA⟩
  have h : IsUnit a := B.coe_isUnit.mp hu
  have hInv := congrArg (fun z : B => (z : Operator (Word G))) (Ring.inverse_mul_cancel a h)
  have eq : (Ring.inverse a : B).val = Ring.inverse A := by
    apply left_inv_eq_right_inv _ (Ring.mul_inverse_cancel A hu)
    exact hInv
  rw [← eq]
  exact (Ring.inverse a : B).property

/-- Uniform approximation transfers to every color conditional value with
the same error, including for atoms of arbitrarily small positive mass. -/
theorem conditionalValue_sub_le (p : ∀ s, Mass (G s)) (s : S) (j : G s)
    (X Y : Operator (Word G)) : ‖conditionalValue p s j X - conditionalValue p s j Y‖ ≤ ‖X-Y‖ := by
  simpa using conditionalValue_norm_le p s j (X-Y)

end Linear

variable {I : Type*} [Monoid I] [Fintype I] [DecidableEq I]

/-- A scalar pencil acting in the actual two-factor reduced model. -/
def scalarPencil (p : Mass I) (D : I → ℝ) (z : ℝ) : Operator (BinaryWord I) :=
  algebraMap ℂ _ (z:ℂ) - (colorOperator (repeatedMass p) false (fun j => (D j:ℂ)) +
    colorOperator (repeatedMass p) true (fun j => (D j:ℂ)))

private theorem scalarPencil_mem (p : Mass I) (D : I → ℝ) (z : ℝ) :
    scalarPencil p D z ∈ reducedAlgebra (repeatedMass p) := by
  apply (reducedAlgebra _).sub_mem ((reducedAlgebra _).algebraMap_mem _)
  exact (reducedAlgebra _).add_mem (colorOperator_mem _ _ _) (colorOperator_mem _ _ _)

private def centeredInverse (D : I → ℝ) (V M : ℝ) (j : I) : ℂ :=
  ((V-D j)⁻¹/M-1 : ℝ)

private theorem inverse_variance (p : Mass I) (D : I → ℝ) (V M : ℝ) (hM : 0 < M)
    (hm : ∑ j, p.val j * (V - D j)⁻¹ = M)
    (slope : ∑ j, p.val j * ((V - D j)⁻¹) ^ 2 < 2 * M ^ 2) :
    colorMatrix p (centeredInverse D V M) 1 1 = 0 ∧
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
      colorMatrix p (star (centeredInverse D V M) * centeredInverse D V M) 1 1 = (q:ℂ)^2 := by
  let u := fun j => (V-D j)⁻¹
  let v := fun j => u j/M-1
  have mean : ∑ j, p.val j*v j = 0 := by
    simp only [v,mul_sub,mul_one,mul_div_assoc',← Finset.sum_div,Finset.sum_sub_distrib]
    change (∑ j, p.val j * (V-D j)⁻¹) / M - ∑ j, p.val j = 0
    rw [hm,p.property.2,div_self hM.ne',sub_self]
  have second : (∑ j, p.val j * (v j)^2) * M^2 = (∑ j, p.val j * (u j)^2) - M^2 := by
    calc
      _ = ∑ j, (p.val j * (u j)^2 - (2*M)*(p.val j*u j) + M^2*p.val j) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        dsimp [v]
        field_simp [hM.ne']
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,
          hm,p.property.2]
        ring
  let a := ∑ j, p.val j * (v j)^2
  have ha : 0 ≤ a := Finset.sum_nonneg fun j _ => mul_nonneg (p.property.1 j) (sq_nonneg _)
  have ha' : a < 1 := by
    apply lt_of_mul_lt_mul_right (a := M^2)
    · rw [one_mul,second]
      dsimp [u]
      linarith
    · positivity
  constructor
  · rw [colorMatrix_mean]
    change ∑ j, (p.val j:ℂ)*(v j:ℂ) = 0
    exact_mod_cast mean
  · refine ⟨Real.sqrt a,Real.sqrt_nonneg _,(Real.sqrt_lt' zero_lt_one).mpr (by simpa using ha'),?_⟩
    rw [colorMatrix_mean,← Complex.ofReal_pow,Real.sq_sqrt ha]
    change (∑ j, (p.val j:ℂ)*(star (v j:ℂ)*(v j:ℂ))) = (a:ℂ)
    simp only [Complex.star_def,Complex.conj_ofReal]
    dsimp [a]
    push_cast
    apply Finset.sum_congr rfl
    intro j _
    ring

private theorem inverse_local (p : Mass I) (D : I → ℝ) (V M : ℝ)
    (hM : 0 < M) (hV : ∀ j, D j < V) (s : Bool) :
    ((V:ℂ) • (1 : Operator (BinaryWord I)) -
        colorOperator (repeatedMass p) s (fun j => (D j:ℂ))) *
      (1 + colorOperator (repeatedMass p) s (centeredInverse D V M)) =
    (M:ℂ)⁻¹ • 1 := by
  let P := colorOperator (repeatedMass p) s
  have hsub : (V:ℂ) • (1 : Operator (BinaryWord I)) - P (fun j => (D j:ℂ)) =
      P (fun j => (V:ℂ)-(D j:ℂ)) := by
    calc
      _ = P (fun _ => (V:ℂ)) + (-1:ℂ) • P (fun j => (D j:ℂ)) := by
        dsimp [P]
        simp [colorOperator_const,sub_eq_add_neg]
      _ = _ := by
        unfold P
        rw [← colorOperator_smul, ← colorOperator_add]
        congr 1
        ext j
        simp [sub_eq_add_neg]
  rw [hsub]
  change colorOperator _ _ _ * (1 + colorOperator _ _ _) = _
  conv_lhs => rhs; lhs; rw [← colorOperator_one (repeatedMass p) s]
  rw [← colorOperator_add,← colorOperator_mul,← colorOperator_const (repeatedMass p) s]
  congr 1
  ext j
  simp [centeredInverse]
  have hv : (V:ℂ)-(D j:ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr (hV j)).ne'
  have hm : (M:ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  field_simp [hv,hm]


/-- On the scalar exterior branch, conditioning the actual free inverse on
an atom gives precisely its local inverse. The slope test is the strict
bound on the second moment of the marginal resolvent. -/
theorem scalar_resolvent_conditional (p : Mass I) (D : I → ℝ) (V M : ℝ)
    (hM : 0 < M) (hV : ∀ j, D j < V) (hm : ∑ j, p.val j * (V - D j)⁻¹ = M)
    (slope : ∑ j, p.val j * ((V - D j)⁻¹) ^ 2 < 2 * M ^ 2)
    (unit : IsUnit (scalarPencil p D (2 * V - M⁻¹)))
    (s : Bool) (j : I) (hj : 0 < p.val j) :
    conditionalValue (repeatedMass p) s j (Ring.inverse (scalarPencil p D (2*V-M⁻¹))) =
      ((V-D j)⁻¹ : ℝ) := by
  let f := centeredInverse D V M
  let A := scalarPencil p D (2*V-M⁻¹)
  let K := fun t => (V:ℂ) • (1 : Operator (BinaryWord I)) -
    colorOperator (repeatedMass p) t (fun j => (D j:ℂ))
  obtain ⟨hc,q,hq,hq',var⟩ := inverse_variance p D V M hM hm slope
  have he := series_equation p f hc q hq hq' var K (M:ℂ)⁻¹ (inverse_local p D V M hM hV)
  have hA : K false + K true - (M:ℂ)⁻¹ • 1 = A := by
    dsimp only [K, A, scalarPencil]
    rw [Algebra.algebraMap_eq_smul_one]
    simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_inv,
      sub_smul, two_mul, add_smul]
    abel
  rw [hA] at he
  have hM' : (M:ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have invVec : Ring.inverse A vacuum = (M:ℂ) • fullSeries p f := by
    calc
      _ = Ring.inverse A (A ((M:ℂ) • fullSeries p f)) := by
        rw [map_smul,he,smul_smul,mul_inv_cancel₀ hM',one_smul]
      _ = _ := by rw [← _root_.mul_apply_eq_comp,Ring.inverse_mul_cancel _ unit,
        _root_.one_apply_eq_self]
  change conditionalValue _ s j (Ring.inverse A) = _
  rw [← colorCoefficient_eq _ _ _ _ (inverse_mem_reduced _ (scalarPencil_mem _ _ _) unit),
    invVec,map_smul,colorCoefficient_full p f hc q hq hq' var s j hj]
  dsimp [f,centeredInverse]
  push_cast
  have hV' : (V:ℂ) - (D j:ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr (hV j)).ne'
  field_simp [hM',hV']
  ring

/-- The exterior slope and marginal equations alone identify every positive
color conditional value of the actual free resolvent. -/
theorem physical_scalar_conditional (p : Mass I) (D : I → ℝ) (V : ℝ)
    (hV : ∀ j, D j < V)
    (stable : ∑ j, p.val j / (V - D j) ^ 2 < 2 * (scalarCauchy p D V) ^ 2)
    (s : Bool) (j : I) (hj : 0 < p.val j) :
    conditionalValue (repeatedMass p) s j
      (Ring.inverse (algebraMap ℂ _ ((scalarShift p D V : ℝ):ℂ) - scalarFreeSum p D)) =
      ((V-D j)⁻¹ : ℝ) := by
  apply scalar_resolvent_conditional p D V (scalarCauchy p D V)
    (scalarCauchy_pos p D hV) hV _ _ (scalar_free_isUnit p D hV stable) s j hj
  · simp [scalarCauchy,div_eq_mul_inv]
  · simpa [div_eq_mul_inv,inv_pow] using stable

end FourierFreeModel

end

end Papers.fourier_ten_percent
