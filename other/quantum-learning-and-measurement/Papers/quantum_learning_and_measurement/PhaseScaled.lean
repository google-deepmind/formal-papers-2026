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

public import Papers.quantum_learning_and_measurement.PhaseScore

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Linear-fractional phase programs

The single-copy equalities are precisely trace and orthogonality conditions
on Hermitian variations. Homogenization gives one linear-objective PSD
program per phase. Every feasible scaled block has strictly positive scale,
and rescaling in either direction preserves its objective exactly.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section
namespace Phase

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {V : Submodule ℝ (Mat n)} {M : ℕ} {X₀ X₁ Z W F G : Mat n} {u : ℝ}

/-- The variation condition also works when the ambient real subspace contains
non-Hermitian directions. Only Hermitian variations affect the positive slice. -/
def onSlice (V : Submodule ℝ (Mat n)) (u : ℝ) (F : Mat n) : Prop :=
  F.trace.re = u ∧ ∀ U ∈ V, U.IsHermitian → rp U F = 0

theorem onSlice_iff :
    onSlice V u F ↔ ∀ X, proc V X → rp X F = u := by
  constructor
  · rintro ⟨ht,ho⟩ X hx
    have h := ho _ hx.2 (hx.1.isHermitian.sub isHermitian_one)
    rw [rp, sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re, ht, sub_eq_zero] at h
    exact h
  · intro h
    have ht := h _ (proc_one V)
    rw [rp_one_left] at ht
    refine ⟨ht, ?_⟩
    intro U hu hh
    by_cases he : U = 0
    · rw [he, rp_zero_left]
    have hn := norm_pos_iff.mpr he
    have hp := IsSelfAdjoint.neg_algebraMap_norm_le_self U hh.isSelfAdjoint
    rw [Algebra.algebraMap_eq_smul_one, Matrix.le_iff, sub_neg_eq_add] at hp
    have hp' := hp.smul (inv_nonneg.mpr hn.le)
    rw [smul_add, inv_smul_smul₀ hn.ne'] at hp'
    have hd : proc V (‖U‖⁻¹ • U + 1) :=
      ⟨hp', by rw [add_sub_cancel_right]; exact V.smul_mem _ hu⟩
    have heq := h _ hd
    rw [rp_comm, rp_add, rp_smul, rp_one, ht, add_eq_right, rp_comm F] at heq
    exact (mul_eq_zero.mp heq).resolve_left (inv_ne_zero hn.ne')

theorem tester_affine : tester V F ↔ F.PosSemidef ∧ onSlice V 1 F :=
  ⟨fun h => ⟨h.1, onSlice_iff.mpr (fun _ hx => h.rp_eq hx)⟩,
    fun h => (tester_iff h.1).mpr (onSlice_iff.mp h.2)⟩

/-- The diagonal constraints, the PSD block, and one affine scaling equality. -/
def scaled (V : Submodule ℝ (Mat n)) (M : ℕ) (X₀ X₁ : Mat n) (u : ℝ) (W : Mat n) : Prop :=
  0 ≤ u ∧
  (∃ F G, onSlice V u F ∧ onSlice V u G ∧ (fromBlocks F W Wᴴ G).PosSemidef) ∧
  (11/32 + M) * u - M * (((X₀ * W).trace + (X₁ * W).trace) / 2).re = 1

/-- Real linear objective at a fixed complex multiplier. -/
def objective (M : ℕ) (X₀ X₁ : Mat n) (v : ℂ) (W : Mat n) : ℝ :=
  M * (v * ((X₁ * W).trace - (X₀ * W).trace)).re

/-- `directed` is given by `objective M X₀ X₁ v Z / charge M X₀ X₁ Z`. -/
def directed (M : ℕ) (X₀ X₁ : Mat n) (v : ℂ) (Z : Mat n) : ℝ :=
  objective M X₀ X₁ v Z / charge M X₀ X₁ Z

omit [DecidableEq n] in
lemma objective_smul (M : ℕ) (X₀ X₁ Z : Mat n) (v : ℂ) (u : ℝ) :
    objective M X₀ X₁ v (u • Z) = u * objective M X₀ X₁ v Z := by
  rw [objective, Matrix.mul_smul, Matrix.mul_smul, trace_smul, trace_smul,
    ← smul_sub, mul_smul_comm, Complex.smul_re, smul_eq_mul, objective, mul_left_comm]

omit [DecidableEq n] in
lemma charge_scaling (M : ℕ) (X₀ X₁ Z : Mat n) (u : ℝ) :
    (11/32 + M) * u - M * (((X₀ * (u • Z)).trace + (X₁ * (u • Z)).trace) / 2).re =
      u * charge M X₀ X₁ Z := by
  rw [Matrix.mul_smul, Matrix.mul_smul, trace_smul, trace_smul, ← smul_add,
    smul_div_assoc, Complex.smul_re, smul_eq_mul, charge]
  ring

omit [DecidableEq n] in
theorem scaled.positive (h : scaled V M X₀ X₁ u W) : 0 < u := by
  classical
  obtain ⟨hn, ⟨F,G,hf,hg,hb⟩, he⟩ := h
  apply lt_of_le_of_ne hn
  intro hz
  have htr : (fromBlocks F W Wᴴ G).trace.re = 0 := by
    rw [trace_fromBlocks, Complex.add_re, hf.1, hg.1, ← hz, zero_add]
  have hzero := trace_re_zero hb htr
  have hw : W = 0 := by
    rw [← fromBlocks_zero, fromBlocks_inj] at hzero
    exact hzero.2.1
  rw [← hz, hw] at he
  norm_num at he

theorem scaled.recover (h : scaled V M X₀ X₁ u W) :
    cross V (u⁻¹ • W) ∧ u = (charge M X₀ X₁ (u⁻¹ • W))⁻¹ := by
  have hp := h.positive
  obtain ⟨_, ⟨F,G,hf,hg,hb⟩, he⟩ := h
  have hc : fromBlocks F W Wᴴ G ∈ calibrated V := by
    rw [calibrated_iff]
    exact fun P hP Q hQ => (onSlice_iff.mp hf _ hP).trans (onSlice_iff.mp hg _ hQ).symm
  refine ⟨?_, eq_inv_of_mul_eq_one_left ?_⟩
  · have h := calibrated_testers hc hb (by rw [hf.1]; exact hp)
    rwa [hf.1] at h
  · rwa [← charge_scaling, smul_inv_smul₀ hp.ne']

lemma tester.onSlice_smul (hf : tester V F) (u : ℝ) : onSlice V u (u • F) := by
  apply onSlice_iff.mpr
  intro P hp
  rw [rp_smul, hf.rp_eq hp, mul_one]

theorem cross.scale (hz : cross V Z) (M : ℕ) (h₀ : proc V X₀) (h₁ : proc V X₁) :
    scaled V M X₀ X₁ (charge M X₀ X₁ Z)⁻¹ ((charge M X₀ X₁ Z)⁻¹ • Z) := by
  have hp := charge_pos M h₀ h₁ hz
  obtain ⟨F,G,hf,hg,hb⟩ := hz
  have hn := inv_nonneg.mpr hp.le
  refine ⟨hn, ⟨_,_,hf.onSlice_smul _,hg.onSlice_smul _,?_⟩, ?_⟩
  · simpa only [fromBlocks_smul, conjTranspose_smul, star_trivial] using hb.smul hn
  · rw [charge_scaling, inv_mul_cancel₀ hp.ne']

theorem scaled.parameterization (h₀ : proc V X₀) (h₁ : proc V X₁) :
    scaled V M X₀ X₁ u W ↔
      ∃ Z, cross V Z ∧ u = (charge M X₀ X₁ Z)⁻¹ ∧ W = u • Z := by
  constructor
  · intro h
    exact ⟨_,h.recover.1,h.recover.2,(smul_inv_smul₀ h.positive.ne' W).symm⟩
  · rintro ⟨Z,hz,rfl,rfl⟩
    exact hz.scale M h₀ h₁

omit [DecidableEq n] in
lemma objective_rescaled (M : ℕ) (X₀ X₁ Z : Mat n) (v : ℂ) :
    objective M X₀ X₁ v ((charge M X₀ X₁ Z)⁻¹ • Z) = directed M X₀ X₁ v Z := by
  rw [objective_smul, directed, div_eq_inv_mul]

/-- The fractional program and scaled linear program have identical objective sets. -/
theorem scaled_values (M : ℕ) (h₀ : proc V X₀) (h₁ : proc V X₁) (v : ℂ) :
    objective M X₀ X₁ v '' {W | ∃ u, scaled V M X₀ X₁ u W} =
      directed M X₀ X₁ v '' {Z | cross V Z} := by
  ext r
  constructor
  · rintro ⟨W,⟨u,h⟩,rfl⟩
    obtain ⟨Z,hz,rfl,rfl⟩ := (scaled.parameterization h₀ h₁).mp h
    exact ⟨Z,hz,(objective_rescaled M X₀ X₁ Z v).symm⟩
  · rintro ⟨Z,hz,rfl⟩
    exact ⟨_,⟨_,cross.scale hz M h₀ h₁⟩,objective_rescaled M X₀ X₁ Z v⟩

lemma directed_continuous (M : ℕ) (h₀ : proc V X₀) (h₁ : proc V X₁) (v : ℂ) :
    ContinuousOn (directed M X₀ X₁ v) {Z | cross V Z} := by
  have hc : Continuous (objective M X₀ X₁ v) :=
    continuous_const.mul (Complex.continuous_re.comp (continuous_const.mul
      ((continuous_trace_mul X₁).sub (continuous_trace_mul X₀))))
  exact hc.continuousOn.div₀ (continuous_charge M X₀ X₁).continuousOn
    (fun _ hz => (charge_pos M h₀ h₁ hz).ne')

theorem scaled_attained [Nonempty n] (M : ℕ) (hv : traceless V)
    (h₀ : proc V X₀) (h₁ : proc V X₁) (v : ℂ) :
    ∃ u W, scaled V M X₀ X₁ u W ∧
      ∀ r Y, scaled V M X₀ X₁ r Y → objective M X₀ X₁ v Y ≤ objective M X₀ X₁ v W := by
  have hg := cross_attains hv (directed_continuous M h₀ h₁ v)
  rw [← scaled_values M h₀ h₁ v] at hg
  obtain ⟨W,⟨u,hs⟩,he⟩ := hg.1
  refine ⟨u,W,hs,fun r Y hy => ?_⟩
  rw [he]
  exact hg.2 ⟨Y,⟨r,hy⟩,rfl⟩


end Phase
end

end Papers.quantum_learning_and_measurement
