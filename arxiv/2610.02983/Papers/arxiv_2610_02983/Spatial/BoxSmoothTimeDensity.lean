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

public import Papers.arxiv_2610_02983.Spatial.DirichletSmoothTimeCore
public import Papers.arxiv_2610_02983.Spatial.BoxSmoothGraphDensity

/-! Smooth periodic zero-boundary functions are dense in the full weak box time graph. -/
public noncomputable section

open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace Papers.arxiv_2610_02983
variable {d : ℕ}

theorem box_smoothDirichletTimeCore_dense (hd : 0 < d) (a b : Fin d → ℝ)
    (hpos : ∀ i, a i < b i) (g : TimeGrid) :
    Dense (smoothDirichletTimeCore (openCoordinateBox_isOpen a b) hd
      (openCoordinateBox_isBounded a b) g : Set
        ((boundedDirichletOriginalForm (openCoordinateBox_isOpen a b) hd
          (openCoordinateBox_isBounded a b)).model.PeriodicGraph g)) := by
  let B := (boundedDirichletOriginalForm (openCoordinateBox_isOpen a b) hd
    (openCoordinateBox_isBounded a b)).model
  let S := smoothDirichletTimeCore (openCoordinateBox_isOpen a b) hd
    (openCoordinateBox_isBounded a b) g
  apply B.dense_of_harmonic_approximation g S
  intro n x y
  have approx (z : B.operatorGraph) := exists_box_smooth_operator_graph_approximation hd a b hpos z
  let F := fun z => (approx z).choose
  let Z := fun z => (approx z).choose_spec.choose
  have bounds (z : B.operatorGraph) := (approx z).choose_spec.choose_spec
  refine ⟨Z x, Z y, (bounds x).2.2.2, (bounds y).2.2.2, ?_⟩
  intro k
  exact harmonicGraph_mem_smoothDirichletTimeCore (openCoordinateBox_isOpen a b) hd
    (openCoordinateBox_isBounded a b) g n (Z x k) (Z y k) (F x k) (F y k)
    ((bounds x).2.1 k) ((bounds y).2.1 k) ((bounds x).1 k) ((bounds y).1 k)

/-- One sequence controls the continuous trace, time derivative and actual Dirichlet operator. -/
theorem exists_box_smooth_periodic_graph_approximation (hd : 0 < d) (a b : Fin d → ℝ)
    (hpos : ∀ i, a i < b i) (g : TimeGrid) :
    let B := (boundedDirichletOriginalForm (openCoordinateBox_isOpen a b) hd
      (openCoordinateBox_isBounded a b)).model
    ∀ p : B.PeriodicGraph g,
      ∃ F : ℕ → (ℝ × SpatialCoordinates d) → ℝ, ∃ P : ℕ → B.PeriodicGraph g,
        (∀ n, ContDiff ℝ ∞ (F n)) ∧
        (∀ n, Function.Periodic (F n) (g.period,0)) ∧
        (∀ n t, ∀ x ∈ frontier (openCoordinateBox a b), F n (t,x)=0) ∧
        (∀ n, ∀ t : Icc 0 g.period,
          (P n).val.1 t =ᵐ[volume.restrict (openCoordinateBox a b)] (fun x => F n (t,x))) ∧
        Tendsto P atTop (𝓝 p) := by
  intro B p
  let S := smoothDirichletTimeCore (openCoordinateBox_isOpen a b) hd
    (openCoordinateBox_isBounded a b) g
  have hp : p ∈ closure (S : Set (B.PeriodicGraph g)) :=
    box_smoothDirichletTimeCore_dense hd a b hpos g p
  have seq := mem_closure_iff_seq_limit.mp hp
  let P := seq.choose
  have hP := seq.choose_spec.1
  have hF (n : ℕ) : ∃ F : (ℝ × SpatialCoordinates d) → ℝ,
      ContDiff ℝ ∞ F ∧ Function.Periodic F (g.period, 0) ∧
      (∀ t x, x ∈ frontier (openCoordinateBox a b) → F (t, x) = 0) ∧
      ∀ t : Icc 0 g.period, (P n).val.1 t =ᵐ[volume.restrict (openCoordinateBox a b)]
        (fun x => F (t, x)) := hP n
  exact ⟨fun n => (hF n).choose, P, fun n => (hF n).choose_spec.1,
    fun n => (hF n).choose_spec.2.1, fun n => (hF n).choose_spec.2.2.1,
    fun n => (hF n).choose_spec.2.2.2, seq.choose_spec.2⟩

end Papers.arxiv_2610_02983
