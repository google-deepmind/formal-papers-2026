module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.WeakFinite
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Products of one-coordinate tests determine joint weak convergence
-/

namespace Papers.arxiv_2611_05981.Weak

public section

noncomputable section

open Real Filter MeasureTheory Pinning
open scoped Topology ENNReal

open Finset

section

variable {X B : Type} [TopologicalSpace X] [Fintype B]

/-- Finite linear combinations of products of single-coordinate functions. -/
inductive Tensor : ((B → X) → ℝ) → Prop where
  | prod (f : B → X → ℝ) (h : ∀ i, Continuous (f i)) :
      Tensor (fun x ↦ ∏ i, f i (x i))
  | const (c : ℝ) : Tensor (fun _ ↦ c)
  | add {f g} (hf : Tensor f) (hg : Tensor g) : Tensor (fun x ↦ f x + g x)
  | scale (c : ℝ) {f} (hf : Tensor f) : Tensor (fun x ↦ c * f x)

variable {f g : (B → X) → ℝ}

theorem Tensor.continuous (hf : Tensor f) : Continuous f := by
  induction hf with
  | const => exact continuous_const
  | add _ _ a b => exact a.add b
  | scale _ _ a => exact continuous_const.mul a
  | prod f h =>
    exact continuous_finsetProd univ fun i _ ↦ (h i).comp (continuous_apply i)

theorem Tensor.times_prod (hf : Tensor f) (u : B → X → ℝ) (hu : ∀ i, Continuous (u i)) :
    Tensor (fun x ↦ f x * ∏ i, u i (x i)) := by
  induction hf with
  | const c => exact (prod u hu).scale c
  | add _ _ a b => simp only [add_mul]; exact a.add b
  | scale c _ a => simp only [mul_assoc]; exact a.scale c
  | prod f h =>
    simp only [← prod_mul_distrib]
    exact prod (fun i x ↦ f i x * u i x) (fun i ↦ (h i).mul (hu i))

theorem Tensor.mul (hf : Tensor f) (hg : Tensor g) :
    Tensor (fun x ↦ f x * g x) := by
  induction hg with
  | const c => simp only [mul_comm _ c]; exact hf.scale c
  | add _ _ a b => simp only [mul_add]; exact a.add b
  | scale c _ a => simp only [mul_left_comm _ c]; exact a.scale c
  | prod u h => exact hf.times_prod u h

/-- The separating algebra on a finite product. -/
def tensorAlgebra (B X : Type) [Fintype B] [TopologicalSpace X] :
    Subalgebra ℝ C(B → X, ℝ) where
  carrier := {u | Tensor (fun x ↦ u x)}
  mul_mem' := fun {u v} (hu : Tensor u) (hv : Tensor v) ↦ hu.mul hv
  add_mem' := fun {u v} (hu : Tensor u) (hv : Tensor v) ↦ hu.add hv
  zero_mem' := Tensor.const 0
  one_mem' := Tensor.const 1
  algebraMap_mem' := fun c ↦ Tensor.const c

end

variable {B X : Type} [Fintype B] [MetricSpace X]

theorem tensor_separates (B X : Type) [Fintype B] [MetricSpace X] :
    (tensorAlgebra B X).SeparatesPoints := by
  classical
  intro x y h
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := not_forall.mp (mt funext h)
  let v (j : B) (z : X) := if j = i then dist z (x i) else 1
  have hv (j : B) : Continuous (v j) := by
    by_cases hj : j = i
    · simp only [v, hj, ↓reduceIte]
      exact continuous_id.dist continuous_const
    simp only [v, ite_eq_right hj]
    exact continuous_const
  let g : C(B → X, ℝ) := ⟨_, (Tensor.prod v hv).continuous⟩
  have hg (z : B → X) : g z = dist (z i) (x i) := by simp [g, v]
  refine ⟨g, ⟨g, Tensor.prod v hv, rfl⟩, ?_⟩
  rw [hg, hg, dist_self]
  exact (dist_pos.mpr hi.symm).ne

theorem tensor_approx [CompactSpace X] {f : (B → X) → ℝ} (hf : Continuous f)
    {ε : ℝ} (he : 0 < ε) : ∃ g, Tensor g ∧ ∀ x, |g x - f x| ≤ ε := by
  obtain ⟨g, hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    (tensorAlgebra B X) (tensor_separates B X) f hf ε he
  exact ⟨g.val, g.property, fun x ↦ by simpa only [Real.norm_eq_abs] using (hg x).le⟩

end

end

end Papers.arxiv_2611_05981.Weak
