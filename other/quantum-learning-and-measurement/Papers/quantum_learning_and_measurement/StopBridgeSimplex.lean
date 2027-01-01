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

public import Papers.quantum_learning_and_measurement.EchoMemoryBound

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Matrix Finset Module
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.EchoMemory.Probes

variable {n a b ι κ η ω ρ : Type} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]
  [Fintype b] [DecidableEq b] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ρ] [DecidableEq ρ]
  {s p t u v m : ℕ}

theorem flat_first (u : ι) :
    ∃ Q : Matrix ι ι ℝ, Qᵀ*Q = 1 ∧ Q*Qᵀ = 1 ∧
      ∀ i, Q i u = (Real.sqrt (Fintype.card ι))⁻¹ := by
  let c := Real.sqrt (Fintype.card ι)
  let e (i : ι) := EuclideanSpace.single i (1 : ℝ)
  let w : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun _ => c⁻¹)
  have hn : 0 < (Fintype.card ι : ℝ) := by
    have : Nonempty ι := ⟨u⟩
    exact_mod_cast Fintype.card_pos
  have h1 : ‖e u‖ = ‖w‖ := by
    have he : ‖e u‖ ^ 2 = 1 := by
      simp [e]
    have hw : ‖w‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [w,c,Real.norm_eq_abs,inv_pow,Real.sq_sqrt hn.le,mul_inv_cancel₀ hn.ne']
    nlinarith [norm_nonneg (e u),norm_nonneg w]
  let R := (ℝ ∙ (e u - w))ᗮ.reflection
  have hr : R (e u) = w := Submodule.reflection_sub h1
  let Q := Matrix.of fun i j => R (e j) i
  have ht : Qᵀ * Q = 1 := by
    ext i j
    change ∑ k, R (e i) k * R (e j) k = (1 : Matrix ι ι ℝ) i j
    have hs := R.inner_map_map (e j) (e i)
    rw [EuclideanSpace.inner_eq_star_dotProduct,EuclideanSpace.inner_eq_star_dotProduct] at hs
    simpa [dotProduct,e,Pi.single_apply,Matrix.one_apply,eq_comm] using hs
  exact ⟨Q,ht,mul_eq_one_comm.mp ht,fun i => by rw [show Q i u = R (e u) i from rfl,hr]⟩

/-- Fields of `Simplex` for the companion construction: `z`, `length`, `mean`, `second`. -/
structure Simplex (ι : Type) [Fintype ι] [DecidableEq ι] where
  /-- `Simplex.z` has type `Option ι → ι → ℝ`. -/
  z : Option ι → ι → ℝ
  /-- `Simplex.length` has type `∀ g, ∑ i, z g i * z g i = Fintype.card ι`. -/
  length : ∀ g, ∑ i, z g i * z g i = Fintype.card ι
  /-- `Simplex.mean` has type `∀ i, ∑ g, z g i = 0`. -/
  mean : ∀ i, ∑ g, z g i = 0
  /-- `Simplex.second` in the companion construction. -/
  second : ∀ i j, ∑ g, z g i * z g j =
    (Fintype.card (Option ι) : ℝ) * (1 : Matrix ι ι ℝ) i j

theorem simplex_exists (ι : Type) [Fintype ι] [DecidableEq ι] : Nonempty (Simplex ι) := by
  obtain ⟨Q,hc,hr,hz⟩ := flat_first (none : Option ι)
  let d := (Fintype.card (Option ι) : ℝ)
  let c := Real.sqrt d
  have hd : 0 < d := by unfold d; positivity
  have he : c*c = d := Real.mul_self_sqrt hd.le
  have hn : c ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
  refine ⟨⟨fun g i => c * Q g (some i),?_,?_,?_⟩⟩
  · intro g
    have h := Matrix.ext_iff.mpr hr g g
    rw [Matrix.mul_apply,Fintype.sum_option,Matrix.one_apply_eq] at h
    simp only [transpose_apply,hz] at h
    change c⁻¹ * c⁻¹ + ∑ i, Q g (some i) * Q g (some i) = 1 at h
    simp_rw [mul_mul_mul_comm c _ c,← Finset.mul_sum,he]
    rw [eq_sub_of_add_eq' h,← mul_inv,he,mul_sub,mul_one,mul_inv_cancel₀ hd.ne']
    simp [d]
  · intro i
    have h := Matrix.ext_iff.mpr hc none (some i)
    simp only [Matrix.mul_apply,transpose_apply,hz,Matrix.one_apply,reduceCtorEq,ite_false,
      ← Finset.mul_sum] at h
    rw [← Finset.mul_sum,(mul_eq_zero.mp h).resolve_left (inv_ne_zero hn),mul_zero]
  intro i j
  simp_rw [mul_mul_mul_comm c _ c,← Finset.mul_sum,he]
  have h := Matrix.ext_iff.mpr hc (some i) (some j)
  simp only [Matrix.mul_apply,transpose_apply,Matrix.one_apply,Option.some.injEq] at h
  rw [h,Matrix.one_apply]

end Phase.EchoMemory.Probes
end

end Papers.quantum_learning_and_measurement
