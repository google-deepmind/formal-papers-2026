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

public import Papers.quantum_learning_and_measurement.CombFactorBell
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Uniformity on the whole set of testers

We bound the matrix entries directly by the trace, so the result is
independent of the dimension of a tester's private register. Pointwise
limits of linear costs on this bounded set extend linearly and are uniform.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Module Finset
open scoped Matrix Matrix.Norms.Elementwise Topology

section Uniform

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {L : ℕ → E →ₗ[ℝ] ℝ} {f : E → ℝ}

/-- Extend the limiting values linearly from their prescribed set, without
requiring the set itself to be a subspace or to span the ambient space. -/
theorem linear_limit (h : ∀ x ∈ S, Tendsto (fun n => L n x) atTop (𝓝 (f x))) :
    ∃ A : E →ₗ[ℝ] ℝ, Set.EqOn A f S ∧
      ∀ x ∈ Submodule.span ℝ S, Tendsto (fun n => L n x) atTop (𝓝 (A x)) := by
  let W := Submodule.span ℝ S
  have hspan : ∀ x ∈ W, ∃ y, Tendsto (fun n => L n x) atTop (𝓝 y) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact ⟨f x, h x hx⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨u, hu⟩ := hx
      obtain ⟨v, hv⟩ := hy
      exact ⟨u + v, by simpa only [map_add] using hu.add hv⟩
    | smul a x _ hx =>
      obtain ⟨u, hu⟩ := hx
      exact ⟨a • u, by simpa only [map_smul] using hu.const_smul a⟩
  choose g hg using fun x : W => hspan x x.property
  let A : W →ₗ[ℝ] ℝ :=
    { toFun := g
      map_add' := fun x y => tendsto_nhds_unique (hg (x + y))
        (by simpa only [Submodule.coe_add, map_add] using (hg x).add (hg y))
      map_smul' := fun a x => tendsto_nhds_unique (hg (a • x))
        (by simpa only [Submodule.coe_smul, map_smul, RingHom.id_apply] using
          (hg x).const_smul a) }
  obtain ⟨B, hB⟩ := A.exists_extend
  have hlim : ∀ x ∈ W, Tendsto (fun n => L n x) atTop (𝓝 (B x)) := by
    intro x hx
    have he : B x = g ⟨x, hx⟩ := DFunLike.congr_fun hB (⟨x, hx⟩ : W)
    rw [he]
    exact hg ⟨x, hx⟩
  exact ⟨B, fun x hx => tendsto_nhds_unique (hlim x (Submodule.subset_span hx)) (h x hx), hlim⟩

theorem uniform_linear_limit [FiniteDimensional ℝ E] {M : ℝ} (hb : ∀ x ∈ S, ‖x‖ ≤ M)
    (h : ∀ x ∈ S, Tendsto (fun n => L n x) atTop (𝓝 (f x))) :
    TendstoUniformlyOn (fun n x => L n x) f atTop S := by
  obtain ⟨A, he, ha⟩ := linear_limit h
  let W := Submodule.span ℝ S
  let b := Module.finBasis ℝ W
  let c := b.equivFunL.toContinuousLinearMap
  let C := ‖c‖ * M
  let error := fun n => ∑ i, C * ‖A (b i) - L n (b i)‖
  have ht : Tendsto error atTop (𝓝 0) := by
    have hi (i : Fin (finrank ℝ W)) :
        Tendsto (fun n => C * ‖A (b i) - L n (b i)‖) atTop (𝓝 0) := by
      simpa using ((ha (b i) (b i).property).const_sub (A (b i))).norm.const_mul C
    simpa only [sum_const_zero] using
      (tendsto_finsetSum univ (fun i _ => hi i))
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn
  intro x hx
  let u : W := ⟨x, Submodule.subset_span hx⟩
  let B := (A - L n).domRestrict W
  have hc (i : Fin (finrank ℝ W)) : ‖b.equivFun u i‖ ≤ C :=
    (norm_le_pi_norm (c u) i).trans ((c.le_opNorm u).trans
      (mul_le_mul_of_nonneg_left (hb x hx) (norm_nonneg _)))
  rw [dist_eq_norm, ← he hx]
  change ‖B u‖ < ε
  rw [← b.sum_equivFun u, map_sum]
  refine lt_of_le_of_lt ((norm_sum_le _ _).trans ?_) hn
  exact sum_le_sum (fun i _ => by
    rw [map_smul, norm_smul]
    exact mul_le_mul_of_nonneg_right (hc i) (norm_nonneg _))

end Uniform

variable {P : List Port} {G : Register}

/-- Tester normalization matrices, allowing all finite private memories. -/
def testers (P : List Port) : Set (Sq P ℂ) :=
  {F | ∃ (G : Register) (t : Tester P G), t.F = F}

theorem Tester.mem (t : Tester P G) : t.F ∈ testers P := ⟨G, t, rfl⟩

theorem diagonal_gram {I R : Type} [Fintype I] (C : Matrix I R ℂ) (j : R) :
    (Cᴴ * C) j j = ↑(∑ i, ‖C i j‖^2) := by
  rw [Matrix.mul_apply, Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  rw [conjTranspose_apply, mul_comm, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]

theorem Tester.column_bound (t : Tester P G) (j : history P) :
    (∑ i, ‖t.wires i j‖^2) ≤ outputDim P := by
  have he : (∑ r, ∑ i, ‖t.wires i r‖^2) = (outputDim P : ℝ) := by
    have h : trace t.F = (outputDim P : ℂ) := t.trace_F
    simp only [Tester.F, trace, diag_apply, diagonal_gram, ← Complex.ofReal_sum,
      ← Complex.ofReal_natCast] at h
    exact Complex.ofReal_injective h
  rw [← he]
  exact single_le_sum (f := fun r => ∑ i, ‖t.wires i r‖^2)
    (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _)) (mem_univ _)

theorem Tester.norm_bound (t : Tester P G) : ‖t.F‖ ≤ (outputDim P : ℝ) := by
  rw [Matrix.norm_le_iff (Nat.cast_nonneg _)]
  intro i j
  rw [F, Matrix.mul_apply]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ k, (‖t.wires k i‖^2 + ‖t.wires k j‖^2) * (1 / 2 : ℝ) := by
      apply sum_le_sum
      intro k _
      rw [norm_mul, conjTranspose_apply, norm_star]
      linarith only [sq_nonneg (‖t.wires k i‖ - ‖t.wires k j‖)]
    _ ≤ _ := by
      rw [← Finset.sum_mul, sum_add_distrib]
      linarith only [t.column_bound i, t.column_bound j]

theorem testers_bounded : ∀ F ∈ testers P, ‖F‖ ≤ (outputDim P : ℝ) := by
  rintro _ ⟨_, t, rfl⟩
  exact t.norm_bound

end QuantumLearning.CombFactor


end

end Papers.quantum_learning_and_measurement
