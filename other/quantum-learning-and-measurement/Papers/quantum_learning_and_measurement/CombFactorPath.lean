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

public import Papers.quantum_learning_and_measurement.CombFactorGate
public import Papers.quantum_learning_and_measurement.PulseExperiment

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A single physical evolution acts on every input

Solutions in the basis directions superpose because the generator is
linear. In particular all matrix columns share one schedule.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Finset
open scoped Matrix Topology ComplexConjugate InnerProductSpace

variable {A B E : Type} [Fintype A] [Fintype B]

section Superposition
open Pulse
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {G : ℝ → V →L[ℂ] V} {a b : ℝ} {f g : ℝ → V}

theorem path_zero (G : ℝ → V →L[ℂ] V) (a b : ℝ) :
    PathOn G a b (fun _ => 0) := by
  refine ⟨⟨0, LipschitzOnWith.of_dist_le_mul (by intros; simp)⟩, ?_⟩
  filter_upwards with t _
  rw [map_zero]
  exact hasDerivAt_const _ _

theorem path_add (hf : PathOn G a b f) (hg : PathOn G a b g) :
    PathOn G a b (fun t => f t + g t) := by
  obtain ⟨_, hl⟩ := hf.lip
  obtain ⟨_, hk⟩ := hg.lip
  refine ⟨⟨_, hl.add hk⟩, ?_⟩
  filter_upwards [hf.ode, hg.ode] with t ht ht' h
  rw [map_add]
  exact (ht h).add (ht' h)

theorem path_scale (hf : PathOn G a b f) (c : ℂ) :
    PathOn G a b (fun t => c • f t) := by
  obtain ⟨_, hl⟩ := hf.lip
  let L : V →L[ℂ] V := ContinuousLinearMap.lsmul ℂ ℂ c
  refine ⟨⟨_, L.lipschitzWith.comp_lipschitzOnWith hl⟩, ?_⟩
  filter_upwards [hf.ode] with t ht h
  rw [map_smul]
  exact (ht h).const_smul c

theorem path_sum {I : Type} {f : I → ℝ → V}
    (h : ∀ i, PathOn G a b (f i)) (s : Finset I) (c : I → ℂ) :
    PathOn G a b (fun t => ∑ i ∈ s, c i • f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact path_zero _ _ _
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact path_add (path_scale (h i) (c i)) ih

end Superposition

/-- `columns` is given by `Matrix.of fun i j => v j i`. -/
def columns (v : A → Ket B) : Matrix B A ℂ := Matrix.of fun i j => v j i

omit [Fintype B] in
theorem act_columns (v : A → Ket B) (x : Ket A) :
    act (columns v) x = ∑ i, x i • v i := by
  apply PiLp.ext
  intro j
  simp only [act, WithLp.ofLp_toLp, columns, Matrix.mulVec, dotProduct, Matrix.of_apply,
    WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

variable [DecidableEq A]

/-- `basisKet` is given by `EuclideanSpace.single i 1`. -/
def basisKet (i : A) : Ket A := EuclideanSpace.single i 1

theorem basisKet_norm (i : A) : ‖basisKet i‖ = 1 := by
  rw [basisKet, EuclideanSpace.single, PiLp.norm_single, norm_one]

omit [Fintype A] in
theorem basisKet_apply (i j : A) : basisKet i j = if j = i then 1 else 0 :=
  PiLp.single_apply _ _ _ _ _

theorem basisKet_sum (x : Ket A) : ∑ i, x i • basisKet i = x := by
  apply PiLp.ext
  intro j
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, basisKet_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]

omit [Fintype B] in
theorem act_basisKet (U : Matrix B A ℂ) (i : A) (j : B) :
    act U (basisKet i) j = U j i := by
  change (U *ᵥ Pi.single i 1) j = U j i
  rw [Matrix.mulVec_single_one]
  rfl

theorem inner_basisKet (i : A) (v : Ket A) :
    ⟪basisKet i, v⟫_ℂ = v i := by rw [basisKet, EuclideanSpace.inner_single_left, map_one, one_mul]

theorem isometric_of_norm (U : Matrix B A ℂ) (h : ∀ v, ‖act U v‖ = ‖v‖) :
    Isometric U := by
  let L : Ket A →ₗᵢ[ℂ] Ket B :=
    { toFun := act U
      map_add' := by
        intro x y
        rw [act, WithLp.ofLp_add, Matrix.mulVec_add, WithLp.toLp_add]
        rfl
      map_smul' := by
        intro c x
        rw [act, WithLp.ofLp_smul, Matrix.mulVec_smul, WithLp.toLp_smul]
        rfl
      norm_map' := h }
  ext i j
  have he : ⟪act U (basisKet i), act U (basisKet j)⟫_ℂ =
      ⟪basisKet i, basisKet j⟫_ℂ := L.inner_map_map (basisKet i) (basisKet j)
  rw [act_inner, ← show ⟪basisKet i, act (Uᴴ * U) (basisKet j)⟫_ℂ =
    star (basisKet i).ofLp ⬝ᵥ (Uᴴ * U) *ᵥ (basisKet j).ofLp by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl] at he
  rw [inner_basisKet, inner_basisKet, act_basisKet, basisKet_apply] at he
  exact he.trans Matrix.one_apply.symm

end QuantumLearning.CombFactor


end

end Papers.quantum_learning_and_measurement
