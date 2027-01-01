/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.HeineShephard.Five.FiniteTests
public import Papers.HeineShephard.Five.Grid
public import Papers.HeineShephard.Five.RationalHull

/-!
# Rational choices for the finite test family

Write rQ = P + A. For each vertex q of Q choose a decomposition
rq = p(q) + a(q). It is enough to preserve these equations and the
inclusions p(q) + a(q') ∈ rQ. They involve only finitely many rational
linear relations and inequalities. Approximating all coordinates at once
therefore gives rational tests spanning all support data.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Comparison

open VolumePolynomials BodySupport Filter Set
open scoped Pointwise Topology

variable {d s : ℕ} {Q : Fan d}

theorem rational_gridFan (d : ℕ) {s : ℕ} (hs : 0 < s) :
    RationalHull ((gridFan d hs).body : Set (Space d)) := by
  change RationalHull ((∑ z, axis d s z : Body d) : Set (Space d))
  rw [coe_sum_body]
  refine RationalHull.sum _ _ fun z _ => ?_
  have hz : RationalVector (latticePoint z) :=
    fun i => ⟨(z i).val, by simp [latticePoint]⟩
  refine ⟨{-latticePoint z, latticePoint z}, (Set.finite_singleton _).insert _, ?_, ?_⟩
  · intro x hx
    rcases (show x = -latticePoint z ∨ x = latticePoint z from hx) with rfl | rfl
    · exact hz.neg
    · exact hz
  · rw [convexHull_pair]
    rfl

private theorem test_of_scaled {P A : Body d} {r : ℝ} (hr : 0 < r)
    (h : r • Q.body = P + A) (hp : RationalHull (P : Set (Space d))) : Q.IsTest P := by
  have he : Q.body = r⁻¹ • P + r⁻¹ • A := by
    rw [← smul_add, ← h, inv_smul_smul₀ hr.ne']
  simpa only [smul_inv_smul₀ hr.ne'] using
    (Q.test_of_summand (hp.finite.smul r⁻¹) he).smul hr.le

private theorem support_summand {P A : Body d} {r : ℝ} (hr : 0 < r)
    (h : r • Q.body = P + A) (u : Normal d) {q p a : Space d}
    (hq : u q = support Q.body u) (hp : p ∈ P) (ha : a ∈ A) (he : p + a = r • q) :
    u p = support P u := by
  have ht := congrArg u he
  rw [map_add, map_smul, smul_eq_mul, hq, ← support_smul _ _ hr.le, h, support_add] at ht
  linarith only [ht, le_support P u hp, le_support A u ha]

private theorem vertex_maximum {S : Set (Space d)} (hf : S.Finite)
    (he : (Q.body : Set (Space d)) = convexHull ℝ S) (u : Normal d) :
    ∃ q : S, u q = support Q.body u := by
  have hn : S.Nonempty := by
    by_contra! h
    have := Q.body.nonempty
    simp [he, h] at this
  obtain ⟨q, hq, hm⟩ := hf.toFinset.exists_max_image u
    (by simpa only [Set.Finite.toFinset_nonempty] using hn)
  have hq' := hf.mem_toFinset.mp hq
  have hh : q ∈ (Q.body : Set (Space d)) := he.symm ▸ subset_convexHull ℝ S hq'
  refine ⟨⟨q, hq'⟩, le_antisymm (le_support _ _ hh) (support_le _ _ fun x hx => ?_)⟩
  exact convexHull_min (fun y hy => hm y (hf.mem_toFinset.mpr hy))
    (convex_halfSpace_le u.toLinearMap.isLinear _) (he ▸ (show x ∈ (Q.body : Set _) from hx))

private def hullBody {ι : Type} [Finite ι] [Nonempty ι] (p : ι → Space d) : Body d where
  carrier := convexHull ℝ (Set.range p)
  convex' := convex_convexHull ℝ _
  isCompact' := (Set.finite_range p).isCompact_convexHull ℝ
  nonempty' := (Set.range_nonempty p).mono (subset_convexHull ℝ _)

private theorem mem_hullBody {ι : Type} [Finite ι] [Nonempty ι] (p : ι → Space d) (i : ι) :
    p i ∈ hullBody p := subset_convexHull ℝ _ (Set.mem_range_self i)

private theorem rational_span (D : Rays d) (hd : 0 < d)
    (hQ : RationalHull (Q.body : Set (Space d))) (P : Body d) (ht : Q.IsTest P) :
    D.values P ∈ Submodule.span ℝ (D.values ''
      {B : Body d | Q.IsTest B ∧ RationalHull (B : Set (Space d))}) := by
  obtain ⟨r, A, hr, hsum⟩ := ht.summand hd
  obtain ⟨S, hSf, hSr, he⟩ := id hQ
  let : Fintype S := hSf.fintype
  let : Nonempty S := by
    obtain ⟨q, _⟩ := vertex_maximum hSf he 0
    exact ⟨q⟩
  have decomp (q : S) : ∃ p ∈ P, ∃ a ∈ A, p + a = r • q.val := by
    have hq : q.val ∈ (Q.body : Set (Space d)) := he.symm ▸ subset_convexHull ℝ S q.property
    have hm : r • q.val ∈ r • Q.body := ⟨_, hq, rfl⟩
    rwa [hsum] at hm
  choose p hp a ha hadd using decomp
  choose q hq using fun i => vertex_maximum hSf he (D.u i)
  obtain ⟨f, hf⟩ := rational_approximations
  let p' (k : ℕ) (i) := specialize (f k) (p i)
  let a' (k : ℕ) (i) := specialize (f k) (a i)
  have hpair : ∀ᶠ k in atTop, ∀ i j : S,
      p' k i + a' k j ∈ (f k r : ℝ) • (Q.body : Set (Space d)) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have h : p i + a j ∈ r • (Q.body : Set (Space d)) := by
      change p i + a j ∈ r • Q.body
      rw [hsum]
      exact ⟨_, hp i, _, ha j, rfl⟩
    simpa only [p', a', map_add] using hQ.specialize_mem hf hr h
  have hs (k : ℕ) (i : S) : p' k i + a' k i = (f k r : ℝ) • i.val := by
    unfold p' a'
    rw [← map_add, hadd, specialize_smul _ (hSr _ i.property)]
  let v (k : ℕ) (i : Fin D.count) := D.u i (p' k (q i))
  have hv : Tendsto v atTop (𝓝 (D.values P)) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    have hu := support_summand hr hsum (D.u i) (hq i) (hp (q i)) (ha (q i)) (hadd (q i))
    change Tendsto _ _ (𝓝 (support P (D.u i)))
    rw [← hu]
    exact (D.u i).continuous.continuousAt.tendsto.comp (specialize_tendsto hf (p (q i)))
  refine (Submodule.isClosed_of_finiteDimensional _).mem_of_tendsto hv ?_
  filter_upwards [hpair, (hf r).eventually (lt_mem_nhds hr)] with k hpair hk
  let L := hullBody (p' k)
  let M := hullBody (a' k)
  have he' : (f k r : ℝ) • Q.body = L + M := by
    apply ConvexBody.ext
    rw [ConvexBody.coe_smul, ConvexBody.coe_add]
    change _ = convexHull ℝ (Set.range (p' k)) + convexHull ℝ (Set.range (a' k))
    rw [← convexHull_add]
    apply Set.Subset.antisymm
    · rw [he, ← convexHull_smul]
      apply convexHull_mono
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨_, Set.mem_range_self ⟨x, hx⟩, _, Set.mem_range_self ⟨x, hx⟩, hs k ⟨x, hx⟩⟩
    · apply convexHull_min _ ((f k r : ℝ) • Q.body).convex
      rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
      exact hpair i j
  have hL : RationalHull (L : Set (Space d)) := by
    refine ⟨_, Set.finite_range (p' k), ?_, rfl⟩
    rintro _ ⟨i, rfl⟩
    exact specialize_rational _ _
  refine Submodule.subset_span ⟨L, ⟨test_of_scaled hk he' hL, hL⟩, ?_⟩
  exact funext fun i => (support_summand hk he' (D.u i) (hq i)
    (mem_hullBody _ (q i)) (mem_hullBody _ (q i)) (hs k (q i))).symm

/-- Rational test polytopes suffice for the finite-difference criterion. -/
theorem rational_tests (hd : 0 < d) {D : Rays d} (hs : 0 < s)
    (h : Displays (gridFan d hs).body D.u) :
    ∃ (m : ℕ) (B : Fin m → Body d), m ≤ D.count ∧
      (∀ i, RationalHull (B i : Set (Space d))) ∧ Spanning (gridFan d hs) B := by
  obtain ⟨m, B, hm, hb, hB⟩ := exists_spanning h
    {P | (gridFan d hs).IsTest P ∧ RationalHull (P : Set (Space d))}
    (fun _ hp => hp.1) (rational_span D hd (rational_gridFan d hs))
  exact ⟨m, B, hm, fun i => (hb i).2, hB⟩

end Papers.HeineShephard.Comparison

end
