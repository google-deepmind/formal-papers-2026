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

public import Papers.quantum_learning_and_measurement.FisherValues
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Interior derivatives of positive finite processes

The curve is differentiable in the matrix norm. Compressing it to the
kernel at the reference point gives a positive curve passing through zero.
Every positive scalar evaluation then has zero derivative. The resulting
zero compression gives an explicit lifted velocity for any factor of X.
-/

open Matrix Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Topology

noncomputable section
namespace Phase.Metrology

variable {n k : Type*} [Fintype n] [DecidableEq n] {V : Submodule ℝ (Mat n)}
  {X D R : Mat n} {f : ℝ → Mat n} {t a b : ℝ}

omit [DecidableEq n] in
open scoped Classical in
lemma hasDerivAt_rp (hf : HasDerivAt f D t) (E : Mat n) :
    HasDerivAt (fun x => rp E (f x)) (rp E D) t :=
  (LinearMap.toContinuousLinearMap (pairMap E)).hasFDerivAt.comp_hasDerivAt t hf

omit [DecidableEq n] [Fintype n] in
lemma derivative_hermitian [Finite n] (hp : ∀ᶠ x in 𝓝 t, (f x).PosSemidef)
    (hf : HasDerivAt f D t) : D.IsHermitian := by
  classical
  let _ := Fintype.ofFinite n
  have hd : HasDerivAt f (star D) t :=
    hf.star.congr_of_eventuallyEq (hp.mono fun _ h => h.isHermitian.star_eq.symm)
  exact hd.unique hf

omit [DecidableEq n] [Fintype n] in
/-- A two-sided derivative at the apex of the positive cone vanishes. -/
theorem derivative_zero [Finite n] (hp : ∀ᶠ x in 𝓝 t, (f x).PosSemidef)
    (hf : HasDerivAt f D t) (hz : f t = 0) : D = 0 := by
  classical
  let _ := Fintype.ofFinite n
  have hh := derivative_hermitian hp hf
  have h (E : Mat n) (he : E.PosSemidef) : rp E D = 0 := by
    have hm : IsLocalMin (fun x => rp E (f x)) t := by
      filter_upwards [hp] with x hx
      rw [hz, rp_zero]
      exact rp_nonneg he hx
    exact hm.hasDerivAt_eq_zero (hasDerivAt_rp hf E)
  have hd : D.PosSemidef := by
    apply posSemidef_iff_dotProduct_mulVec_of_complex.mpr
    intro v
    have he := posSemidef_vecMulVec_self_star v
    have hq : (vecMulVec v (star v) * D).trace = 0 := by
      rw [← trace_real he.isHermitian hh, h _ he, Complex.ofReal_zero]
    rw [trace_mul_comm, mul_vecMulVec, trace_vecMulVec, dotProduct_comm] at hq
    exact hq.ge
  exact trace_re_zero hd (by simpa using h 1 PosSemidef.one)

omit [DecidableEq n] in
/-- The derivative vanishes after compression into any part of the
current kernel. -/
theorem kernel_compression (hp : ∀ᶠ x in 𝓝 t, (f x).PosSemidef)
    (hf : HasDerivAt f D t) (hr : f t * R = 0) : Rᴴ * D * R = 0 := by
  classical
  have hc := (hf.const_mul Rᴴ).mul_const R
  exact derivative_zero (hp.mono fun _ h => h.conjTranspose_mul_mul_same R)
    hc (by rw [Matrix.mul_assoc, hr, mul_zero])

omit [DecidableEq n] in
/-- If a Hermitian perturbation has zero kernel compression, solve the
remaining blocks explicitly using a generalized inverse. -/
theorem lift_perturbation (hx : X.IsHermitian) (hd : D.IsHermitian)
    (hz : ∀ R : Mat n, X * R = 0 → Rᴴ * D * R = 0) :
    ∃ L : Mat n, D = L * X + X * Lᴴ := by
  classical
  obtain ⟨G,hg⟩ := inner_inverse hx
  let P := G * X
  have hh := hz (1-P) (by unfold P; rw [mul_sub, mul_one, ← Matrix.mul_assoc, hg, sub_self])
  rw [conjTranspose_sub, conjTranspose_one, sub_mul, one_mul, mul_sub, mul_one,
    sub_mul] at hh
  have he : D = D * P + Pᴴ * D - Pᴴ * D * P := by
    apply sub_eq_zero.mp
    convert hh using 1
    abel
  let L := (D - (1/2 : ℝ) • (Pᴴ * D)) * G
  have hl : L * X = D * P - (1/2 : ℝ) • (Pᴴ * D * P) := by
    unfold L P
    rw [Matrix.mul_assoc, sub_mul, Matrix.smul_mul]
  have hr : X * Lᴴ = Pᴴ * D - (1/2 : ℝ) • (Pᴴ * D * P) := by
    have h := congrArg Matrix.conjTranspose hl
    rw [conjTranspose_mul, hx.eq, conjTranspose_sub, conjTranspose_mul D P, hd.eq,
      conjTranspose_smul, star_trivial, conjTranspose_mul (Pᴴ * D) P,
      conjTranspose_mul Pᴴ D, hd.eq, conjTranspose_conjTranspose,
      ← Matrix.mul_assoc Pᴴ D P] at h
    exact h
  refine ⟨L,?_⟩
  rw [hl,hr]
  exact he.trans (by module)

variable [Fintype k] {U : Matrix n k ℂ}

omit [DecidableEq n] [Fintype n] in
theorem admissible_of_psd_curve [Finite n] (hp : ∀ᶠ x in 𝓝 t, (f x).PosSemidef)
    (hf : HasDerivAt f D t) (hX : f t = U * Uᴴ) :
    ∃ W : Matrix n k ℂ, D = W * Uᴴ + U * Wᴴ := by
  classical
  let _ := Fintype.ofFinite n
  obtain ⟨L,hL⟩ := lift_perturbation hp.self_of_nhds.isHermitian (derivative_hermitian hp hf)
    (fun _ h => kernel_compression hp hf h)
  exact ⟨L * U,by rw [hL, hX, conjTranspose_mul, ← Matrix.mul_assoc L,
    ← Matrix.mul_assoc U]⟩

omit [Fintype k] in
omit [Fintype n] in
lemma curve_mem [Finite n] (hp : ∀ᶠ x in 𝓝 t, proc V (f x)) (hf : HasDerivAt f D t) : D ∈ V := by
  let _ := Fintype.ofFinite n
  apply V.isClosed_of_finiteDimensional.mem_of_tendsto hf.tendsto_slope
  filter_upwards [hp.filter_mono nhdsWithin_le_nhds] with x hx
  rw [slope_def_module]
  have h := V.sub_mem hx.2 hp.self_of_nhds.2
  rw [sub_sub_sub_cancel_right] at h
  exact V.smul_mem _ h

omit [Fintype k] in
lemma curve_mass_zero (hp : ∀ᶠ x in 𝓝 t, proc V (f x)) (hf : HasDerivAt f D t)
    {F : Mat n} (ht : tester V F) : rp F D = 0 := by
  have h : HasDerivAt (fun x => rp F (f x)) 0 t := by
    apply (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
    filter_upwards [hp] with x hx
    rw [rp_comm, ht.rp_eq hx]
  exact (hasDerivAt_rp hf F).unique h

/-- All local inputs to the information bounds follow from an ordinary
norm derivative in the interior of a process interval. -/
theorem curve_data (ht : t ∈ Set.Ioo a b) (hp : ∀ x ∈ Set.Ioo a b, proc V (f x))
    (hf : HasDerivAt f D t) (hX : f t = U * Uᴴ) :
    ContinuousAt f t ∧ proc V (f t) ∧ D.IsHermitian ∧ D ∈ V ∧
      (∀ F, tester V F → rp F D = 0) ∧
      ∃ W : Matrix n k ℂ, D = W * Uᴴ + U * Wᴴ := by
  have he : ∀ᶠ x in 𝓝 t, proc V (f x) :=
    (eventually_mem_set.mpr (isOpen_Ioo.mem_nhds ht)).mono hp
  have hps := he.mono fun _ h => h.1
  exact ⟨hf.continuousAt,hp t ht,derivative_hermitian hps hf,curve_mem he hf,
    fun _ h => curve_mass_zero he hf h,admissible_of_psd_curve hps hf hX⟩


end Phase.Metrology
end

end Papers.quantum_learning_and_measurement
