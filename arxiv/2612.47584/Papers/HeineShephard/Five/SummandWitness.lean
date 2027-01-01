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

public import Papers.HeineShephard.Five.SummandRows
public import Papers.HeineShephard.Five.RationalTests

/-!
# Equivalence between linear witnesses and tests

The slack constraints say that whenever a given vertex maximizes
a functional on Q, the corresponding unknown point maximizes the
same functional on its summand. This remains true at scale zero.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Module
open scoped Pointwise
namespace Papers.HeineShephard.Comparison

open VolumePolynomials PolytopeGeometry

variable {d n m s : ℕ} {S : Set (Space d)}

open Matrix BodySupport
namespace SummandRows

variable {ι : Type} [Fintype ι] [DecidableEq ι] {q : ι → Fin d → ℤ}
variable {Q : Fan d}

/-- A feasible array of summand coordinates, scale and slack variables. -/
def Feasible (q : ι → Fin d → ℤ) (x : Column ι d → ℝ) : Prop :=
  0 ≤ x ∧ IntegralCone.realMatrix (matrix q) *ᵥ x = 0

omit [DecidableEq ι] in
private theorem scaled_weights {v : ι → Space d} {r : ℝ} (hr : 0 ≤ r)
    {x : Space d} (hx : x ∈ r • convexHull ℝ (range v)) :
    ∃ a : ι → ℝ, (∀ i, 0 ≤ a i) ∧ (∑ i, a i) = r ∧ ∑ i, a i • v i = x := by
  classical
  obtain ⟨y, hy, rfl⟩ := hx
  rw [convexHull_range_eq_exists_affineCombination] at hy
  obtain ⟨s, w, hw₀, hw, he⟩ := hy
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw] at he
  refine ⟨fun i => if i ∈ s then r * w i else 0, fun i => ?_, ?_, ?_⟩
  · dsimp only
    split
    · exact mul_nonneg hr (hw₀ _ ‹_›)
    · exact le_rfl
  · rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum, hw, mul_one]
  · simp only [ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter, mul_smul,
      ← Finset.smul_sum, he]

theorem encode (hd : 0 < d)
    (hq : (Q.body : Set (Space d)) = convexHull ℝ (range (latticeCast d ∘ q)))
    {P : Body d} (hp : Q.IsTest P) :
    ∃ x, Feasible q x ∧ ∀ (u : Normal d) (i : ι),
      u (latticeCast d (q i)) = support Q.body u → u (point x i) = support P u := by
  obtain ⟨r, A, hr, hsum⟩ := hp.summand hd
  have h (i) : ∃ p ∈ P, ∃ a ∈ A, p + a = r • latticeCast d (q i) := by
    have hm : latticeCast d (q i) ∈ Q.body := by
      change _ ∈ (Q.body : Set (Space d))
      rw [hq]
      exact subset_convexHull ℝ _ (mem_range_self (f := latticeCast d ∘ q) i)
    have hm' : r • latticeCast d (q i) ∈ r • Q.body := ⟨_, hm, rfl⟩
    rwa [hsum] at hm'
  choose p hp' a ha he using h
  have hc (i j) : p i + a j ∈ r • convexHull ℝ (range (latticeCast d ∘ q)) := by
    rw [← hq, ← ConvexBody.coe_smul, hsum]
    exact ⟨_, hp' i, _, ha j, rfl⟩
  choose w hw₀ hw hv using fun i j => scaled_weights hr.le (hc i j)
  let x : Column ι d → ℝ := Sum.elim (Sum.elim (fun z => max (p z.1 z.2) 0)
    (fun z => max (-p z.1 z.2) 0)) (Sum.elim (fun _ => r) (fun z => w z.1 z.2.1 z.2.2))
  have hx (i : ι) : point x i = p i := by
    ext k
    simp only [x, point, Sum.elim_inl, Sum.elim_inr]
    rcases le_total (p i k) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
      ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  refine ⟨x, ⟨?_, (equations _ _).mpr ?_⟩, ?_⟩
  · rintro ((z | z) | (_ | z))
    · exact le_max_right _ _
    · exact le_max_right _ _
    · exact hr.le
    · exact hw₀ _ _ _
  · intro i j
    refine ⟨hw i j, (hv i j).trans ?_⟩
    rw [hx, hx, show scale x = r from rfl, ← he]
    abel
  · intro u i hq'
    have ht := congrArg u (he i)
    rw [map_add, map_smul, smul_eq_mul, hq', ← support_smul _ _ hr.le,
      hsum, support_add] at ht
    rw [hx]
    linarith only [ht, le_support P u (hp' i), le_support A u (ha i)]

variable [Nonempty ι]

/-- The polytope specified by one solution. -/
def hull (x : Column ι d → ℝ) : Body d where
  carrier := convexHull ℝ (range (point x))
  convex' := convex_convexHull ℝ _
  isCompact' := (finite_range _).isCompact_convexHull ℝ
  nonempty' := (range_nonempty _).mono (subset_convexHull ℝ _)

omit [Fintype ι] [DecidableEq ι] in
theorem maximum [Finite ι]
    (hq : (Q.body : Set (Space d)) = convexHull ℝ (range (latticeCast d ∘ q)))
    (u : Normal d) : ∃ i, u (latticeCast d (q i)) = support Q.body u := by
  let _ := Fintype.ofFinite ι
  obtain ⟨i, _, hm⟩ := Finset.univ.exists_max_image (fun i => u (latticeCast d (q i)))
    Finset.univ_nonempty
  have hi : latticeCast d (q i) ∈ Q.body := by
    change _ ∈ (Q.body : Set (Space d))
    rw [hq]
    exact subset_convexHull ℝ _ (mem_range_self (f := latticeCast d ∘ q) i)
  refine ⟨i, le_antisymm (le_support _ _ hi) (support_le _ _ fun y hy => ?_)⟩
  refine convexHull_min ?_ (convex_halfSpace_le u.toLinearMap.isLinear _) (hq ▸
    (show y ∈ (Q.body : Set _) from hy))
  rintro _ ⟨j, rfl⟩
  exact hm j (Finset.mem_univ _)

theorem Feasible.support_eq {x : Column ι d → ℝ} (h : Feasible q x)
    (hq : (Q.body : Set (Space d)) = convexHull ℝ (range (latticeCast d ∘ q)))
    (u : Normal d) (i : ι) (hi : u (latticeCast d (q i)) = support Q.body u) :
    u (point x i) = support (hull x) u := by
  have h₀ : point x i ∈ hull x := subset_convexHull ℝ _ (mem_range_self i)
  refine le_antisymm (le_support _ _ h₀) (support_le _ _ fun y hy => ?_)
  refine convexHull_min ?_ (convex_halfSpace_le u.toLinearMap.isLinear _) hy
  rintro _ ⟨j, rfl⟩
  obtain ⟨hw, hv⟩ := (equations q x).mp h.2 j i
  have hu : u (∑ k, slack x j i k • latticeCast d (q k)) ≤ scale x * support Q.body u := by
    rw [map_sum, ← hw, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    have hk : latticeCast d (q k) ∈ Q.body := by
      change _ ∈ (Q.body : Set (Space d))
      rw [hq]
      exact subset_convexHull ℝ _ (mem_range_self (f := latticeCast d ∘ q) k)
    rw [map_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (le_support _ _ hk) (h.1 _)
  rw [hv, map_sub, map_add, map_smul, smul_eq_mul, hi] at hu
  change u (point x j) ≤ u (point x i)
  linarith

theorem Feasible.test {x : Column ι d → ℝ} (h : Feasible q x)
    (hq : (Q.body : Set (Space d)) = convexHull ℝ (range (latticeCast d ∘ q))) :
    Q.IsTest (hull x) := by
  refine ⟨⟨_, finite_range _, rfl⟩, fun F => ?_⟩
  obtain ⟨i, hi⟩ := maximum hq F.normal
  have hm : latticeCast d (q i) ∈ F.val := by
    rw [← F.normal_exposes, mem_exposed]
    refine ⟨?_, hi⟩
    change _ ∈ (Q.body : Set (Space d))
    rw [hq]
    exact subset_convexHull ℝ _ (mem_range_self (f := latticeCast d ∘ q) i)
  exact ⟨point x i, fun u hu => (h.support_eq hq u i ((mem_exposed _ _ _).mp (hu hm)).2).symm⟩

end SummandRows

end Papers.HeineShephard.Comparison

end

end
