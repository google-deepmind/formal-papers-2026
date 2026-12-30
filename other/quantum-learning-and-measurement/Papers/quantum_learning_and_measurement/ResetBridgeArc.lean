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

public import Papers.quantum_learning_and_measurement.ResetBridgeInterpolation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Angular distance along a unit path

Contraction by an arbitrarily small amount allows the inverse cosine
argument to include coincident or antipodal vectors.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair

namespace Plane


variable {B : ℝ}

theorem angular {f v : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (v t) t)
    (hb : 0 ≤ B) (hs : ∀ t, (v t) ^ 2 ≤ B ^ 2 * (1 - (f t) ^ 2))
    (hu : ∀ t, (f t) ^ 2 ≤ 1) (h₀ : f 0 = 1) :
    Real.arccos (f 1) ≤ B := by
  have h (r : ℝ) (hr : r ∈ Set.Ico (0:ℝ) 1) :
      Real.arccos (r*f 1) - Real.arccos (r*f 0) ≤ B := by
    have hr' : r^2 < 1 := by nlinarith [hr.1,hr.2]
    have hm (t : ℝ) : (r*f t)^2 < 1 := by
      rw [mul_pow]
      exact (mul_le_of_le_one_right (sq_nonneg _) (hu t)).trans_lt hr'
    let g := fun t => Real.arccos (r*f t)
    let d := fun t => -(1/Real.sqrt (1-(r*f t)^2)) * (r*v t)
    have hd (t : ℝ) : HasDerivAt g (d t) t :=
      (Real.hasDerivAt_arccos (x := r*f t) (by nlinarith [hm t])
        (by nlinarith [hm t])).comp (h := fun s => r*f s) (h₂ := Real.arccos) t ((hf t).const_mul r)
    obtain ⟨t,_,he⟩ := exists_hasDerivAt_eq_slope g d zero_lt_one
      (continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)).continuousOn
      (fun t _ => hd t)
    simp only [sub_zero,div_one] at he
    change g 1 - g 0 ≤ B
    rw [← he]
    have hn : 0 < 1-(r*f t)^2 := sub_pos.mpr (hm _)
    have hh : (d t)^2 ≤ B^2 := by
      unfold d
      rw [mul_pow,neg_sq,div_pow,Real.sq_sqrt hn.le,div_mul_eq_mul_div,
        one_pow,one_mul,div_le_iff₀ hn,mul_pow,mul_pow]
      refine (mul_le_mul_of_nonneg_left (hs t) (sq_nonneg r)).trans ?_
      nlinarith only [mul_le_of_le_one_left (sq_nonneg B) hr'.le]
    nlinarith
  let S := {r : ℝ | Real.arccos (r*f 1) - Real.arccos (r*f 0) ≤ B}
  have hc : IsClosed S := isClosed_le
    ((Real.continuous_arccos.comp (continuous_id.mul continuous_const)).sub
      (Real.continuous_arccos.comp (continuous_id.mul continuous_const))) continuous_const
  have h1 : (1:ℝ) ∈ closure (Set.Ico (0:ℝ) 1) := by rw [closure_Ico zero_lt_one.ne];simp
  have h' : (1:ℝ) ∈ S := closure_minimal (fun r hr => h r hr) hc h1
  simpa [S,h₀] using h'

variable {ι : Type} [Fintype ι]


lemma orthogonal {x v : ι → ℝ → ℝ} (h : ∀ i t, HasDerivAt (x i) (v i t) t)
    (hu : ∀ t, ∑ i, (x i t) ^ 2 = 1) (t : ℝ) :
    ∑ i, x i t * v i t = 0 := by
  have ht : HasDerivAt (fun s => ∑ i, (x i s)^2) (∑ i, 2*(x i t * v i t)) t := by
    refine HasDerivAt.fun_sum (A := fun i s => (x i s)^2) (A' := fun i => 2*(x i t * v i t))
      (u := Finset.univ) fun i _ => ?_
    rw [show 2*(x i t * v i t) = v i t * x i t + x i t * v i t by ring]
    simp only [_root_.sq]
    exact (h i t).fun_mul (h i t)
  rw [show (fun s => ∑ i, (x i s)^2) = (fun _ => (1:ℝ)) from funext hu,← Finset.mul_sum] at ht
  linarith only [ht.unique (hasDerivAt_const t (1:ℝ))]

lemma project_speed {x v y : ι → ℝ} {f : ℝ}
    (hx : ∑ i, (x i) ^ 2 = 1) (hy : ∑ i, (y i) ^ 2 = 1) (hf : ∑ i, y i * x i = f)
    (hv : ∑ i, (v i) ^ 2 ≤ B ^ 2) (hz : ∑ i, x i * v i = 0) :
    (∑ i, y i*v i)^2 ≤ B^2*(1-f^2) := by
  let z := fun i => y i - f*x i
  have he : ∑ i, z i ^ 2 = 1 - f^2 := by
    have hr (i) : z i ^ 2 = (y i)^2 - (2*f)*(y i*x i) + f^2 * (x i)^2 := by
      unfold z
      ring
    simp only [hr,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,hx,hy,hf]
    ring
  have hh : ∑ i, z i * v i = ∑ i, y i * v i := by
    simp only [z,sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum,hz,mul_zero,sub_zero]
  rw [← hh,← he,mul_comm (B^2)]
  exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ z v).trans
    (mul_le_mul_of_nonneg_left hv (Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem unit_arc {x v : ι → ℝ → ℝ} (h : ∀ i t, HasDerivAt (x i) (v i t) t)
    (hu : ∀ t, ∑ i, (x i t) ^ 2 = 1) (hb : 0 ≤ B) (hv : ∀ t, ∑ i, (v i t) ^ 2 ≤ B ^ 2) :
    Real.arccos (∑ i, x i 0 * x i 1) ≤ B := by
  let f := fun t => ∑ i, x i 0 * x i t
  let d := fun t => ∑ i, x i 0 * v i t
  have hf (t) : HasDerivAt f (d t) t :=
    HasDerivAt.fun_sum (u := Finset.univ) (A := fun i t => x i 0 * x i t)
      (A' := fun i => x i 0 * v i t) fun i _ => (h i t).const_mul (x i 0)
  have hf' (t) : f t^2 ≤ 1 := by
    have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => x i 0) (fun i => x i t)
    rw [hu,hu,one_mul] at hh
    exact hh
  refine angular (f := f) (v := d) hf hb ?_ hf' ?_
  · intro t
    exact project_speed (x := fun i => x i t) (v := fun i => v i t)
      (y := fun i => x i 0) (hu t) (hu 0) rfl (hv t) (orthogonal h hu t)
  · unfold f
    simpa only [_root_.sq] using hu 0

end Plane
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
