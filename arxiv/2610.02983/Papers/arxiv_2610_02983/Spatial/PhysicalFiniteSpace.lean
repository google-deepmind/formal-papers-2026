module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Lü and Yu Wang, "From Continuous to
   Fully Discrete Carleman Estimates: A Transfer Principle for Parabolic Schemes",
   arXiv:2610.02983v2, https://arxiv.org/abs/2610.02983v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Copyright (c) 2026 Yu Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yu Wang
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! A finite physical Hilbert space with its actual positive mass weight.
The separate type keeps its physical norm distinct from the function sup norm. -/
public noncomputable section

open scoped BigOperators
namespace Papers.arxiv_2610_02983

/-- Scalar nodal states with a common positive mass per index. -/
@[expose] def PhysicalFiniteSpace (ι : Type*) (mass : ℝ) (_hmass : 0 < mass) := ι → ℝ

namespace PhysicalFiniteSpace
variable {ι : Type*} {mass : ℝ} {hmass : 0 < mass}

instance : CoeFun (PhysicalFiniteSpace ι mass hmass) (fun _ => ι → ℝ) := ⟨fun f => f⟩
instance : AddCommGroup (PhysicalFiniteSpace ι mass hmass) := inferInstanceAs (AddCommGroup (ι → ℝ))
instance : Module ℝ (PhysicalFiniteSpace ι mass hmass) := inferInstanceAs (Module ℝ (ι → ℝ))

/-- The linear equivalence identifying a physical nodal state with its array of scalar values. -/
@[expose] def valuesEquiv : PhysicalFiniteSpace ι mass hmass ≃ₗ[ℝ] (ι → ℝ) := LinearEquiv.refl ℝ _

variable [Fintype ι]

/-- The inner product given by the common nodal mass times the sum of pointwise products. -/
@[expose, instance_reducible]
def core : InnerProductSpace.Core ℝ (PhysicalFiniteSpace ι mass hmass) where
  inner f g := mass*∑ i, f i*g i
  conj_inner_symm := by intro f g; simp only [conj_trivial,mul_comm]
  re_inner_nonneg f := mul_nonneg hmass.le (Finset.sum_nonneg (fun i _ => mul_self_nonneg (f i)))
  add_left := by
    intro f g z
    change mass*(∑ i, (f i+g i)*z i)=mass*(∑ i, f i*z i)+mass*(∑ i, g i*z i)
    simp only [add_mul,Finset.sum_add_distrib,mul_add]
  smul_left := by
    intro f g c
    change mass*(∑ i, (c*f i)*g i)=c*(mass*∑ i, f i*g i)
    simp only [mul_assoc,← Finset.mul_sum]
    ring
  definite := by
    intro f hf
    have hs : ∑ i, (f i)^2=0 := by
      have hz := (mul_eq_zero.mp hf).resolve_left hmass.ne'
      simpa only [pow_two] using hz
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (f i))).mp hs
    funext i
    exact sq_eq_zero_iff.mp (hi i (Finset.mem_univ i))

instance : NormedAddCommGroup (PhysicalFiniteSpace ι mass hmass) :=
  letI := core (ι := ι) (hmass := hmass)
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)

instance : InnerProductSpace ℝ (PhysicalFiniteSpace ι mass hmass) :=
  InnerProductSpace.ofCore (core (ι := ι) (hmass := hmass)).toCore

omit [Fintype ι] in
instance [Finite ι] : FiniteDimensional ℝ (PhysicalFiniteSpace ι mass hmass) := by
  let := Fintype.ofFinite ι
  exact FiniteDimensional.of_injective (valuesEquiv (ι := ι) (hmass := hmass)).toLinearMap
    (valuesEquiv (ι := ι) (hmass := hmass)).injective

instance : CompleteSpace (PhysicalFiniteSpace ι mass hmass) := FiniteDimensional.completeSpace ℝ _

theorem inner_eq (f g : PhysicalFiniteSpace ι mass hmass) :
    inner ℝ f g=mass*∑ i, f i*g i := rfl

theorem norm_sq (f : PhysicalFiniteSpace ι mass hmass) :
    ‖f‖^2=mass*∑ i, (f i)^2 := by
  rw [← real_inner_self_eq_norm_sq,inner_eq]
  simp only [pow_two]

theorem norm_eq (f : PhysicalFiniteSpace ι mass hmass) :
    ‖f‖=Real.sqrt (mass*∑ i, (f i)^2) := by
  rw [← norm_sq,Real.sqrt_sq (norm_nonneg f)]

/-- Pointwise multiplication by the given coefficient on the mass-weighted nodal space. -/
@[expose] def multiplier (b : ι →
    ℝ) : PhysicalFiniteSpace ι mass hmass →L[ℝ] PhysicalFiniteSpace ι mass hmass :=
  LinearMap.toContinuousLinearMap {
    toFun := fun f i => b i*f i
    map_add' := by intro f g; funext i; exact mul_add _ _ _
    map_smul' := by intro c f; funext i; change _*(c*_)=c*(_*_); ring }

theorem multiplier_apply (b : ι → ℝ) (f : PhysicalFiniteSpace ι mass hmass) (i : ι) :
    multiplier b f i=b i*f i := rfl

theorem multiplier_norm_sq (b : ι → ℝ) (f : PhysicalFiniteSpace ι mass hmass) :
    ‖multiplier b f‖^2=mass*∑ i, (b i*f i)^2 := norm_sq _

end PhysicalFiniteSpace
end Papers.arxiv_2610_02983
