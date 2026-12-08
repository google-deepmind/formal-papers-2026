/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.TargetDynamics
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic

public section

/-! # A continuous transfer from bounded forward sums

A compact minimal forward-invariant subset of the real skew product projects onto
the base. Any two heights above a point force a vertical translation to preserve
the subset in the forward direction. Its maximum height then forces that
translation to have nonpositive increment, in either order of the two heights.
Thus projection is a homeomorphism and the height of its inverse is the transfer.
-/

namespace Papers.pisot.Pisot.Native

open Set
open scoped BigOperators

private theorem compact_minimal_invariant {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (F : Y → Y) {K : Set Y} (hK : IsCompact K) (hne : K.Nonempty) (hinv : MapsTo F K K) :
    ∃ M : Set Y, IsCompact M ∧ M.Nonempty ∧ MapsTo F M M ∧
      ∀ S ⊆ M, IsClosed S → S.Nonempty → MapsTo F S S → S = M := by
  let family : Set (Set Y) := {S | IsCompact S ∧ S.Nonempty ∧ MapsTo F S S}
  suffices H : ∃ M, M ⊆ K ∧ Minimal (· ∈ family) M by
    obtain ⟨M, -, hm⟩ := H
    obtain ⟨hMc, hMn, hMi⟩ := hm.prop
    refine ⟨M, hMc, hMn, hMi, ?_⟩
    intro S hSM hSc hSn hSi
    exact hm.eq_of_subset ⟨hMc.of_isClosed_subset hSc hSM, hSn, hSi⟩ hSM
  apply zorn_superset_nonempty family _ K ⟨hK, hne, hinv⟩
  intro c hc hchain hcn
  let : Nonempty c := hcn.coe_sort
  have hcl (S) (hS : S ∈ c) : IsClosed S := (hc hS).1.isClosed
  have hchain' : IsChain (· ⊇ ·) c := hchain.symm
  have hne' := IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
    hchain'.directedOn (fun _ h ↦ (hc h).2.1) (fun _ h ↦ (hc h).1) hcl
  obtain ⟨S₀, h₀⟩ := hcn
  refine ⟨⋂₀ c, ⟨(hc h₀).1.of_isClosed_subset (isClosed_sInter hcl)
    (sInter_subset_of_mem h₀), hne', ?_⟩, fun _ h ↦ sInter_subset_of_mem h⟩
  exact fun _ hp S hS ↦ (hc hS).2.2 (mem_sInter.mp hp S hS)

private theorem skew_fiber_unique {X : Type*} [TopologicalSpace X] [T2Space X]
    (T : X → X) (φ : X → ℝ) (M : Set (X × ℝ)) (hMc : IsCompact M) (hMn : M.Nonempty)
    (hMi : MapsTo (fun p ↦ (T p.1, p.2 + φ p.1)) M M)
    (hmin : ∀ S ⊆ M, IsClosed S → S.Nonempty →
      MapsTo (fun p ↦ (T p.1, p.2 + φ p.1)) S S → S = M)
    (x : X) {a b : ℝ} (ha : (x, a) ∈ M) (hb : (x, b) ∈ M) : a = b := by
  obtain ⟨p, hp, hmax⟩ := hMc.exists_isMaxOn hMn (f := Prod.snd) continuous_snd.continuousOn
  have compare {t u : ℝ} (ht : (x, t) ∈ M) (hu : (x, u) ∈ M) : u ≤ t := by
    let V : X × ℝ → X × ℝ := fun q ↦ (q.1, q.2 + (u - t))
    have hV : Continuous V := continuous_fst.prodMk (continuous_snd.add continuous_const)
    have he : M ∩ V ⁻¹' M = M := by
      apply hmin _ inter_subset_left (hMc.isClosed.inter (hMc.isClosed.preimage hV))
      · exact ⟨(x, t), ht, by simpa [V] using hu⟩
      · intro q hq
        refine ⟨hMi hq.1, ?_⟩
        have hz := hMi hq.2
        simpa [V, add_right_comm] using hz
    have hVp : V p ∈ M := (show p ∈ M ∩ V ⁻¹' M from he.symm ▸ hp).2
    have hle : p.2 + (u - t) ≤ p.2 := (isMaxOn_iff.mp hmax) _ hVp
    linarith
  exact le_antisymm (compare hb ha) (compare ha hb)

/-- Gottschalk–Hedlund for a compact Hausdorff base with dense forward orbits.
Uniformly bounded forward Birkhoff sums give a continuous real-valued transfer. -/
theorem continuous_coboundary_of_bounded_sums {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] (T : X → X) (hT : Continuous T)
    (hmin : ∀ x : X, Dense (range (fun n : ℕ ↦ T^[n] x)))
    (φ : X → ℝ) (hφ : Continuous φ)
    (hbound : ∃ C : ℝ, ∀ (x : X) (n : ℕ), |∑ j ∈ Finset.range n, φ (T^[j] x)| ≤ C) :
    ∃ g : X → ℝ, Continuous g ∧ ∀ x, g (T x) - g x = φ x := by
  classical
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact ⟨fun _ ↦ 0, continuous_const, fun x ↦ (hX.false x).elim⟩
  obtain ⟨C, hC⟩ := hbound
  let F : X × ℝ → X × ℝ := fun p ↦ (T p.1, p.2 + φ p.1)
  have hF : Continuous F :=
    (hT.comp continuous_fst).prodMk (continuous_snd.add (hφ.comp continuous_fst))
  let q (n : ℕ) : X × ℝ := (T^[n] x₀, ∑ j ∈ Finset.range n, φ (T^[j] x₀))
  have qsucc (n : ℕ) : q (n+1) = F (q n) := by
    simp only [q, F, Finset.sum_range_succ, Function.iterate_succ_apply']
  have hq : MapsTo F (range q) (range q) := by
    rintro _ ⟨n, rfl⟩
    exact ⟨n+1, qsucc n⟩
  have hstrip : IsCompact ((univ : Set X) ×ˢ Icc (-C) C) := isCompact_univ.prod isCompact_Icc
  have hcompact : IsCompact (closure (range q)) := by
    apply hstrip.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hstrip.isClosed
    rintro _ ⟨n, rfl⟩
    exact ⟨mem_univ _, abs_le.mp (hC x₀ n)⟩
  obtain ⟨M, hMc, hMn, hMi, hMm⟩ := compact_minimal_invariant F hcompact
    (range_nonempty q).closure (hq.closure hF)
  let proj : M → X := fun p ↦ p.val.1
  have hproj : Continuous proj := continuous_fst.comp continuous_subtype_val
  let : CompactSpace M := isCompact_iff_compactSpace.mp hMc
  have hsur : Function.Surjective proj := by
    obtain ⟨p, hp⟩ := hMn
    have hmap : MapsTo T (range proj) (range proj) := by
      rintro _ ⟨u, rfl⟩
      exact ⟨⟨F u, hMi u.property⟩, rfl⟩
    have hr : range (fun n : ℕ ↦ T^[n] p.1) ⊆ range proj := by
      rintro _ ⟨n, rfl⟩
      exact hmap.iterate n (show p.1 ∈ range proj from ⟨⟨p, hp⟩, rfl⟩)
    intro x
    exact closure_minimal hr (isCompact_range hproj).isClosed (hmin p.1 x)
  have hinj : Function.Injective proj := by
    rintro ⟨⟨x, a⟩, ha⟩ ⟨⟨y, b⟩, hb⟩ (hxy : x = y)
    subst y
    exact Subtype.ext (Prod.ext rfl (skew_fiber_unique T φ M hMc hMn hMi hMm x ha hb))
  let e : M ≃ₜ X := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective proj ⟨hinj, hsur⟩) hproj
  let g : X → ℝ := fun x ↦ (e.symm x).val.2
  have hg : Continuous g := continuous_snd.comp (continuous_subtype_val.comp e.symm.continuous)
  have hgraph (x : X) : (x, g x) ∈ M := by
    have hfst : (e.symm x).val.1 = x := e.apply_symm_apply x
    have heq : (x, g x) = (e.symm x).val := Prod.ext hfst.symm rfl
    exact heq.symm ▸ (e.symm x).property
  refine ⟨g, hg, fun x ↦ ?_⟩
  have eq := skew_fiber_unique T φ M hMc hMn hMi hMm (T x) (hgraph (T x)) (hMi (hgraph x))
  change g (T x) = g x + φ x at eq
  linarith

end Papers.pisot.Pisot.Native
