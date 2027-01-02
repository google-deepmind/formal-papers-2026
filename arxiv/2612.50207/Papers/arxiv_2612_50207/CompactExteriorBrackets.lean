/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Constructions
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-! # Finite coordinatewise brackets inside an open set -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Set Filter
open scoped Topology
private abbrev Point := (ℝ × ℝ) × ℝ

private theorem local_order_bracket {E : Type*} [PseudoMetricSpace E] {U : Set Point}
    {z : Point} (hz : U ∈ 𝓝 z) {M : Point → E} (hM : ContinuousAt M z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∃ a ∈ U, ∃ b ∈ U, ∀ w : Point, dist w z < r →
      a ≤ w ∧ w ≤ b ∧ dist (M a) (M w) < ε ∧ dist (M b) (M w) < ε := by
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hz (hM.preimage_mem_nhds (Metric.ball_mem_nhds (M z) (half_pos hε))))
  let r := δ / 2
  have hr : 0 < r := half_pos hδ
  have hrδ : r < δ := half_lt_self hδ
  let a : Point := ((z.1.1-r,z.1.2-r),z.2-r)
  let b : Point := ((z.1.1+r,z.1.2+r),z.2+r)
  have ha : dist a z < δ := by
    simp only [a, Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt]
    exact ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, by linarith, by linarith⟩
  have hb : dist b z < δ := by
    simp only [b, Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt]
    exact ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, by linarith, by linarith⟩
  have err {v w : Point} (hv : dist v z < δ) (hw : dist w z < δ) : dist (M v) (M w) < ε :=
    (dist_triangle_right (M v) (M w) (M z)).trans_lt (by
      have h₁ : dist (M v) (M z) < ε/2 := (hball hv).2
      have h₂ : dist (M w) (M z) < ε/2 := (hball hw).2
      linarith only [h₁,h₂])
  refine ⟨r, hr, a, (hball ha).1, b, (hball hb).1, ?_⟩
  intro w hw
  have hxyz := hw
  simp only [Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt] at hxyz
  obtain ⟨⟨⟨hx₁,hx₂⟩,hy₁,hy₂⟩,ht₁,ht₂⟩ := hxyz
  refine ⟨⟨⟨?_,?_⟩,?_⟩,⟨⟨?_,?_⟩,?_⟩,err ha (hw.trans hrδ),err hb (hw.trans hrδ)⟩ <;>
    dsimp only [a,b] <;> linarith only [hx₁,hx₂,hy₁,hy₂,ht₁,ht₂]

/-- Every point in a compact set has upper and lower coordinatewise bounds
from one finite set in the open domain. The target at both bounds approximates
the target at the point to within the given tolerance. -/
theorem compact_order_brackets {E : Type*} [PseudoMetricSpace E]
    {K U : Set ((ℝ × ℝ) × ℝ)} {M : ((ℝ × ℝ) × ℝ) → E}
    (hK : IsCompact K) (hKU : K ⊆ U) (hU : IsOpen U) (hM : ContinuousOn M U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ D : Finset ((ℝ × ℝ) × ℝ), (∀ x ∈ D, x ∈ U) ∧
      ∀ z ∈ K, ∃ a ∈ D, ∃ b ∈ D,
        a ≤ z ∧ z ≤ b ∧ dist (M a) (M z) < ε ∧ dist (M b) (M z) < ε := by
  classical
  have localBox (z : K) := local_order_bracket (hU.mem_nhds (hKU z.2))
    ((hM z (hKU z.2)).continuousAt (hU.mem_nhds (hKU z.2))) hε
  choose r hr a ha b hb hbox using localBox
  obtain ⟨S,hS⟩ := hK.elim_nhds_subcover' (fun z hz ↦ Metric.ball z (r ⟨z,hz⟩))
    (fun z hz ↦ Metric.ball_mem_nhds z (hr ⟨z,hz⟩))
  refine ⟨S.image a ∪ S.image b, ?_, ?_⟩
  · intro v hv
    rcases Finset.mem_union.mp hv with hva | hvb
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hva
      exact ha i
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hvb
      exact hb i
  · intro z hz
    obtain ⟨i,hi,hzi⟩ := mem_iUnion₂.mp (hS hz)
    exact ⟨a i, Finset.mem_union_left _ (Finset.mem_image_of_mem a hi),
      b i, Finset.mem_union_right _ (Finset.mem_image_of_mem b hi), hbox i z hzi⟩

end Papers.arxiv_2612_50207.SphericalDesign
