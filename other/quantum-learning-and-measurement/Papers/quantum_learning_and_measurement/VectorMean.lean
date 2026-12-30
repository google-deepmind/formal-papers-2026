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

public import Papers.quantum_learning_and_measurement.VectorRegular

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Vector estimators at the origin

Local unbiasedness means zero nominal mean and the identity as the
Fréchet derivative of the mean. The variance of a scalar projection
is defined directly from the centered outcomes.
-/

noncomputable section
namespace Phase.VectorMemory
open Matrix

variable {p : ℕ} {H : Type*} [Fintype H] {P : H → Params p → ℝ} {T : H → Params p}

/-- `meanAt` is given by `fun i => ∑ h, P h θ * T h i`. -/
def meanAt (P : H → Params p → ℝ) (T : H → Params p) (θ : Params p) : Params p :=
  fun i => ∑ h, P h θ * T h i

/-- `LocallyUnbiased` is given by `meanAt P T 0 = 0 ∧ HasFDerivAt (meanAt P T)
(ContinuousLinearMap.id ℝ (Params p)) 0`. -/
def LocallyUnbiased (P : H → Params p → ℝ) (T : H → Params p) : Prop :=
  meanAt P T 0 = 0 ∧ HasFDerivAt (meanAt P T) (ContinuousLinearMap.id ℝ (Params p)) 0

/-- `covarianceAtZero` is given by `∑ h, P h 0 • vecMulVec (T h - meanAt P T 0) (T h - meanAt P T
0)`. -/
def covarianceAtZero (P : H → Params p → ℝ) (T : H → Params p) :
    Matrix (Fin p) (Fin p) ℝ :=
  ∑ h, P h 0 • vecMulVec (T h - meanAt P T 0) (T h - meanAt P T 0)

/-- `varianceAtZero` is given by `∑ h, P h 0 * (u ⬝ᵥ (T h - meanAt P T 0)) ^ 2`. -/
def varianceAtZero (P : H → Params p → ℝ) (T : H → Params p) (u : Params p) : ℝ :=
  ∑ h, P h 0 * (u ⬝ᵥ (T h - meanAt P T 0)) ^ 2

theorem variance_eq (P : H → Params p → ℝ) (T : H → Params p) (u : Params p) :
    varianceAtZero P T u = u ⬝ᵥ (covarianceAtZero P T *ᵥ u) := by
  rw [varianceAtZero, covarianceAtZero, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, dotProduct_smul, dotProduct_smul,
    dotProduct_comm _ u, smul_eq_mul, sq]
  rfl

lemma mean_diff (hr : RegularLaw P) (T : H → Params p) :
    DifferentiableAt ℝ (meanAt P T) 0 :=
  differentiableAt_pi.mpr fun i => DifferentiableAt.fun_sum fun h _ =>
    (hr.diff h).mul_const (T h i)

lemma mean_response (hr : RegularLaw P)
    {L : Params p →L[ℝ] Params p} (hL : HasFDerivAt (meanAt P T) L 0)
    (i j : Fin p) :
    L (Pi.single j 1) i = ∑ h, partialAtZero (P h) j * T h i := by
  let e := ContinuousLinearMap.single ℝ (fun _ : Fin p => ℝ) j
  let πi : Params p →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have he : HasFDerivAt (meanAt P T) L (e 0) := by rw [map_zero]; exact hL
  have ha := (πi.hasFDerivAt.comp (e 0) he).comp_hasDerivAt 0 e.hasFDerivAt.hasDerivAt
  have hb := HasDerivAt.fun_sum (u := Finset.univ)
    (fun h _ => (hr.partials h j).mul_const (T h i))
  exact ha.unique hb

private lemma map_eq_identity (L : Params p →L[ℝ] Params p)
    (h : ∀ i j, L (Pi.single j 1) i = if i = j then 1 else 0) :
    L = ContinuousLinearMap.id ℝ (Params p) := by
  have he (j : Fin p) : L (Pi.single j 1) = Pi.single j 1 := by
    funext i
    rw [h, Pi.single_apply]
  refine ContinuousLinearMap.ext fun x => ?_
  have hs (j : Fin p) : L (Pi.single j (x j)) = Pi.single j (x j) := by
    have hh := congrArg (fun v : Params p => x j • v) (he j)
    simpa only [← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one] using hh
  rw [ContinuousLinearMap.id_apply, ← Finset.univ_sum_single x, map_sum]
  exact Finset.sum_congr rfl fun j _ => hs j

theorem unbiased_iff (hr : RegularLaw P) :
    LocallyUnbiased P T ↔ meanAt P T 0 = 0 ∧
      ∀ i j, ∑ h, partialAtZero (P h) j * T h i = if i = j then 1 else 0 := by
  constructor
  · rintro ⟨h₀, h₁⟩
    refine ⟨h₀, fun i j => ?_⟩
    rw [← mean_response hr h₁ i j, ContinuousLinearMap.id_apply, Pi.single_apply]
  rintro ⟨h₀, h₁⟩
  have hd := (mean_diff hr T).hasFDerivAt
  have he := map_eq_identity _ (fun i j => (mean_response hr hd i j).trans (h₁ i j))
  exact ⟨h₀, he ▸ hd⟩

end Phase.VectorMemory
end

end Papers.quantum_learning_and_measurement
