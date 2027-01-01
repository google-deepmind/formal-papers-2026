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

public import Papers.HeineShephard.Five.TestFaces
public import Papers.HeineShephard.Five.Support

/-!
# Shared facet normals for a normal fan

The finitely many inequalities defining Q suffice for every test of its fan.
The support numbers change, and an inequality may become redundant.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Comparison

open VolumePolynomials
open Set MeasureTheory Module
open scoped Pointwise Topology

variable {n d : ℕ} {Q : Fan d}

open BodySupport PolytopeGeometry Filter

theorem Fan.IsTest.trans {R : Fan d} (h : Q.IsTest R.body) {P : Body d}
    (hP : R.IsTest P) : Q.IsTest P := by
  refine ⟨hP.finite, fun F => ?_⟩
  let G := R.face F.normal F.normal_ne
  obtain ⟨p, hp⟩ := hP.linear G
  exact ⟨p, fun v hv => hp v (F.exposed_subset h F.normal_exposes hv)⟩

theorem Fan.test_of_summand (Q : Fan d) {P R : Body d}
    (hP : IsFiniteHull (P : Set (Space d))) (h : Q.body = P + R) : Q.IsTest P := by
  refine ⟨hP, fun F => ?_⟩
  obtain ⟨x, hx⟩ := F.nonempty
  have hxq := F.exposed.isExtreme.subset hx
  rw [h] at hxq
  obtain ⟨p, hp, y, hy, rfl⟩ := hxq
  refine ⟨p, fun u hu => ?_⟩
  have he := ((mem_exposed Q.body u _).mp (hu hx)).2
  rw [h, support_add, map_add] at he
  linarith only [he, le_support P u hp, le_support R u hy]

/-- At a point in the relative interior of a face, any active normal supports
that entire face. -/
theorem Fan.Face.active {F : Q.Face} {x : Space d}
    (hx : x ∈ intrinsicInterior ℝ F.val) {u : Normal d}
    (hu : u x = support Q.body u) : u ∈ F.cone := by
  obtain ⟨z, hz, rfl⟩ := mem_intrinsicInterior.mp hx
  intro y hy
  have hq := F.exposed.isExtreme.subset hy
  apply (mem_exposed _ _ _).mpr
  refine ⟨hq, le_antisymm (le_support _ _ hq) ?_⟩
  let w (t : ℝ) : affineSpan ℝ F.val := ⟨z.val + t • (z.val - y), by
    simpa only [vsub_eq_sub, vadd_eq_add, add_comm] using
      (affineSpan ℝ F.val).smul_vsub_vadd_mem t z.property
        (subset_affineSpan ℝ F.val hy) z.property⟩
  have hw : Continuous w := by unfold w; fun_prop
  have hzero : w 0 = z := Subtype.ext (by simp [w])
  have ht := hw.tendsto 0
  rw [hzero] at ht
  obtain ⟨t, ht0, hzt⟩ := (ht.eventually (mem_interior_iff_mem_nhds.mp hz)).exists_gt
  have hzq : (w t).val ∈ Q.body := F.exposed.isExtreme.subset hzt
  have he := le_support Q.body u hzq
  change u (z.val + t • (z.val - y)) ≤ _ at he
  rw [map_add, map_smul, map_sub, smul_eq_mul, hu] at he
  nlinarith only [ht0, he]

/-- The selected support halfspaces cut out the given body. -/
def Displays {ι : Type*} (P : Body d) (u : ι → Normal d) : Prop :=
  ∀ x : Space d, x ∈ P ↔ ∀ i, u i x ≤ support P (u i)

private theorem active_step {ι : Type*} [Finite ι] {u : ι → Normal d}
    (h : Displays Q.body u) {x z : Space d} (hx : x ∈ Q.body)
    (hz : ∀ i, u i x = support Q.body (u i) → u i z ≤ 0) :
    ∃ t : ℝ, 0 < t ∧ x + t • z ∈ Q.body := by
  have he : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 0 < t → u i (x + t • z) ≤ support Q.body (u i) := by
    apply eventually_all.mpr
    intro i
    rcases (le_support Q.body (u i) hx).eq_or_lt with he | hl
    · refine Eventually.of_forall fun t ht => ?_
      rw [map_add, map_smul, smul_eq_mul, he]
      exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.le (hz i he))
    · have hc : Continuous (fun t : ℝ => u i (x + t • z)) := by fun_prop
      have hh : u i (x + (0 : ℝ) • z) < support Q.body (u i) := by simpa using hl
      filter_upwards [(hc.tendsto 0).eventually (Iio_mem_nhds hh)] with t ht
      exact fun _ => le_of_lt ht
  obtain ⟨t, ht, hs⟩ := he.exists_gt
  exact ⟨t, ht, (h _).mpr fun i => hs i ht⟩

/-- A common normal list cuts out every body with coarser normal fan. -/
theorem Displays.of_test {ι : Type*} [Finite ι] {u : ι → Normal d}
    (h : Displays Q.body u) {P : Body d} (ht : Q.IsTest P) : Displays P u := by
  intro z
  refine ⟨fun hz i => le_support _ _ hz, fun hz => (mem_iff_le_support P).mpr fun v => ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  let F := Q.face v hv
  obtain ⟨x, hx⟩ := (intrinsicInterior_nonempty (F.exposed.convex Q.body.convex)).mpr F.nonempty
  have hfx := intrinsicInterior_subset hx
  obtain ⟨p, hp⟩ := ht.linear F
  have hz' : ∀ i, u i x = support Q.body (u i) → u i (z - p) ≤ 0 := by
    intro i hi
    rw [map_sub, sub_nonpos, ← hp _ (Fan.Face.active hx hi)]
    exact hz i
  obtain ⟨t, ht0, hy⟩ := active_step h (F.exposed.isExtreme.subset hfx) hz'
  have hh := ((mem_exposed Q.body v x).mp hfx).2
  have hineq := le_support Q.body v hy
  rw [map_add, map_smul, map_sub, smul_eq_mul, hh] at hineq
  rw [hp v (show v ∈ F.cone from fun _ hh => hh)]
  nlinarith only [hineq, ht0]

theorem full_add {P : Body d} (hp : (interior (P : Set (Space d))).Nonempty) (Y : Body d) :
    (interior ((Y + P : Body d) : Set (Space d))).Nonempty := by
  obtain ⟨x, hx⟩ := hp
  obtain ⟨y, hy⟩ := Y.nonempty
  have hc : Continuous (fun z : Space d => z - y) := by fun_prop
  have he : y + x - y = x := add_sub_cancel_left y x
  refine ⟨y + x, mem_interior_iff_mem_nhds.mpr ?_⟩
  have ht := hc.tendsto (y + x)
  simp only [he] at ht
  filter_upwards [ht.eventually (mem_interior_iff_mem_nhds.mp hx)] with z hz
  exact ⟨y, hy, z - y, hz, add_sub_cancel _ _⟩

theorem full_smul {P : Body d} (hp : (interior (P : Set (Space d))).Nonempty)
    {t : ℝ} (ht : 0 < t) : (interior ((t • P : Body d) : Set (Space d))).Nonempty := by
  obtain ⟨x, hx⟩ := hp
  have hc : Continuous (fun z : Space d => t⁻¹ • z) := by fun_prop
  refine ⟨t • x, mem_interior_iff_mem_nhds.mpr ?_⟩
  have hs := hc.tendsto (t • x)
  simp only [inv_smul_smul₀ ht.ne'] at hs
  filter_upwards [hs.eventually (mem_interior_iff_mem_nhds.mp hx)] with z hz
  exact ⟨t⁻¹ • z, hz, smul_inv_smul₀ ht.ne' z⟩

theorem Fan.IsTest.weighted {K : Fin n → Body d} (h : ∀ i, Q.IsTest (K i))
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) : Q.IsTest (weightedSum K x) := by
  have hz : Q.IsTest 0 := by
    refine ⟨IsFiniteHull.zero, fun F => ⟨0, fun u _ => ?_⟩⟩
    exact support_point u 0
  exact Finset.sum_induction (fun i => x i • K i) Q.IsTest
    (fun _ _ ha hb => ha.add hb) hz (fun i _ => (h i).smul (hx i))

/-- The common refinement needed in (5.3) comes from an unweighted sum. -/
theorem Fan.exists_common (Q : Fan d) (K : Fin n → Body d)
    (hK : ∀ i, IsFiniteHull (K i : Set (Space d))) :
    ∃ T : Fan d, T.IsTest Q.body ∧ ∀ i, T.IsTest (K i) := by
  have hf : IsFiniteHull ((∑ i, K i : Body d) : Set (Space d)) := by
    rw [coe_sum_body]
    exact IsFiniteHull.sum _ _ (fun i _ => hK i)
  let T : Fan d := ⟨(∑ i, K i) + Q.body, hf.add Q.finite, full_add Q.full _⟩
  refine ⟨T, T.test_of_summand (R := ∑ i, K i) Q.finite (add_comm _ _), fun i => ?_⟩
  refine T.test_of_summand (R := (∑ k ∈ Finset.univ.erase i, K k) + Q.body) (hK i) ?_
  rw [← add_assoc, Finset.add_sum_erase _ _ (Finset.mem_univ _)]

/-- Select one transverse vector for each ray of the list. -/
structure Rays (d : ℕ) where
  /-- Number of rays. -/
  count : ℕ
  /-- Outward normals. -/
  u : Fin count → Normal d
  /-- Distinct rays have distinct positive directions. -/
  unique : ∀ i j {c : ℝ}, 0 < c → u i = c • u j → i = j
  /-- An origin for the unit-height section of each ray. -/
  v : Fin count → Space d
  /-- The kernel coordinates use the normalization of the ray. -/
  unit : ∀ i, u i (v i) = 1

theorem Rays.ne (D : Rays d) (i : Fin D.count) : D.u i ≠ 0 := by
  intro h
  have hh := D.unit i
  simp [h] at hh

theorem Fan.exists_rays (Q : Fan d) : ∃ D : Rays d, Displays Q.body D.u := by
  let A : Fin 1 → Set (Space d) := fun _ => Q.body
  obtain ⟨B⟩ := exists_fixedFacets A (fun _ => Q.finite) (fun _ => Q.body.nonempty)
    (by simpa only [A, Fin.sum_univ_one] using Q.full)
  have he (i : Fin B.count) : ∃ v, B.normal i v = 1 :=
    LinearFrame.exists_unit_value _ (B.normal_ne_zero i)
  choose v hv using he
  refine ⟨⟨B.count, B.normal, B.positive_ray_injective, v, hv⟩, ?_⟩
  have h := B.body_eq (fun _ => 1) (fun _ => one_pos)
  simp only [Fin.sum_univ_one, one_smul, one_mul, A] at h
  exact fun x => Set.ext_iff.mp h x

end Papers.HeineShephard.Comparison

end
