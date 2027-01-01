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

public import Papers.HeineShephard.Four.SupportLoss

/-!
# Corner profiles and missing area

Multiplying two elementary profiles integrates to the minimum of the two
products of coordinate lengths. This identifies the profile integrals in
(4.3) with the inner products of the logarithmic slope measures.
-/

@[expose] public section

noncomputable section

open MeasureTheory Finset
open scoped Pointwise
namespace Papers.HeineShephard.VolumePolynomials.PlanarInteraction

open PlanarExtrusion PlanarMixedForm PlanarCorner PlanarEdges OAI.Paper092

variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
variable {A B C : ConvexBody Plane} {a : ι → Plane} {b : κ → Plane} {c : μ → Plane}

open scoped InnerProductSpace RealInnerProductSpace

/-- The contribution of a single edge to a corner profile, extended by
zero for nonpositive arguments. Both axial cases give the zero function. -/
def edgeProfile (e : Plane) (r : ℝ) : ℝ :=
  if 0 < r ∧ r * |e.1| ≤ |e.2| then |e.1| else 0

/-- Contribution of one directed edge to the specified pair of signs. -/
def profileAtom (e : Plane) (σ τ : Fin 2) (r : ℝ) : ℝ :=
  if signIndex e.1 = σ ∧ signIndex e.2 = τ then edgeProfile e r else 0

/-- The four functions of §4.1. As in `signIndex`, 0 denotes the positive
sign and 1 the negative sign. Axial edges can be included in any group. -/
def cornerProfile (a : ι → Plane) (σ τ : Fin 2) (r : ℝ) : ℝ :=
  ∑ i, profileAtom (a i) σ τ r

theorem edgeProfile_indicator (e : Plane) :
    edgeProfile e = (Set.Ioc 0 (|e.2| / |e.1|)).indicator (fun _ => |e.1|) := by
  funext r
  by_cases hx : e.1 = 0
  · simp [hx, edgeProfile, Set.indicator]
  simp only [edgeProfile, Set.indicator, Set.mem_Ioc, le_div_iff₀ (abs_pos.mpr hx)]

theorem profile_nonneg (a : ι → Plane) (σ τ : Fin 2) (r : ℝ) :
    0 ≤ cornerProfile a σ τ r := by
  refine sum_nonneg fun i _ => ?_
  unfold profileAtom edgeProfile
  split_ifs <;> first | exact abs_nonneg _ | exact le_rfl

theorem profile_nonpos_arg (a : ι → Plane) (σ τ : Fin 2) {r : ℝ} (hr : r ≤ 0) :
    cornerProfile a σ τ r = 0 := by
  simp [cornerProfile, profileAtom, edgeProfile, not_lt.mpr hr]

private theorem integrated_step {x y : ℝ} (hx : 0 ≤ x) :
    Integrable ((Set.Ioc 0 x).indicator (fun _ => y)) ∧
      (∫ r, (Set.Ioc 0 x).indicator (fun _ => y) r) = x * y := by
  refine ⟨(integrable_indicator_iff measurableSet_Ioc).mpr
    (integrableOn_const measure_Ioc_lt_top.ne), ?_⟩
  rw [integral_indicator measurableSet_Ioc, setIntegral_const, Real.volume_real_Ioc_of_le hx,
    sub_zero, smul_eq_mul]

theorem edgeProfile_product (e f : Plane) :
    Integrable (fun r => edgeProfile e r * edgeProfile f r) ∧
      (∫ r, edgeProfile e r * edgeProfile f r) =
        min (|e.1| * |f.2|) (|f.1| * |e.2|) := by
  by_cases he : e.1 = 0
  · simp [he, edgeProfile, mul_nonneg (abs_nonneg f.1) (abs_nonneg e.2)]
  by_cases hf : f.1 = 0
  · simp [hf, edgeProfile, mul_nonneg (abs_nonneg e.1) (abs_nonneg f.2)]
  let x := min (|e.2| / |e.1|) (|f.2| / |f.1|)
  have ht : (fun r => edgeProfile e r * edgeProfile f r) =
      (Set.Ioc 0 x).indicator (fun _ => |e.1| * |f.1|) := by
    funext r
    simp only [edgeProfile_indicator, Set.indicator, Set.mem_Ioc, x, le_min_iff]
    split_ifs <;> simp_all only [mul_zero, zero_mul] <;> tauto
  rw [ht]
  have hx : 0 ≤ x := by unfold x; positivity
  obtain ⟨hi, hv⟩ := integrated_step (y := |e.1| * |f.1|) hx
  refine ⟨hi, hv.trans ?_⟩
  rw [show x = _ from rfl, min_mul_of_nonneg _ _ (by positivity : 0 ≤ |e.1| * |f.1|),
    min_comm]
  congr 1 <;> field_simp

theorem profileAtom_product (e f : Plane) (σ τ : Fin 2) :
    Integrable (fun r => profileAtom e σ τ r * profileAtom f σ τ r) ∧
      (∫ r, profileAtom e σ τ r * profileAtom f σ τ r) =
        ⟪cornerMean (cornerAtom e σ τ), cornerMean (cornerAtom f σ τ)⟫_ℝ := by
  simp only [profileAtom, cornerMean_cornerAtom]
  by_cases he : signIndex e.1 = σ ∧ signIndex e.2 = τ
  · by_cases hf : signIndex f.1 = σ ∧ signIndex f.2 = τ
    · simp only [ite_eq_left he, ite_eq_left hf, inner_atomFeature]
      exact edgeProfile_product e f
    · simp [hf]
  · simp [he]

/-- The finite slope measure and the paper's profile have the same pairings.
The identity includes the integrability of each product. -/
theorem cornerProfile_product (a : ι → Plane) (b : κ → Plane) (σ τ : Fin 2) :
    Integrable (fun r => cornerProfile a σ τ r * cornerProfile b σ τ r) ∧
      (∫ r in Set.Ioi 0, cornerProfile a σ τ r * cornerProfile b σ τ r) =
        ⟪cornerMean (cornerMatrix a σ τ), cornerMean (cornerMatrix b σ τ)⟫_ℝ := by
  have he (r) : cornerProfile a σ τ r * cornerProfile b σ τ r =
      ∑ i, ∑ j, profileAtom (a i) σ τ r * profileAtom (b j) σ τ r := by
    rw [cornerProfile, cornerProfile, sum_mul]
    simp only [mul_sum]
  have h (i) := integrable_finsetSum univ fun j _ => (profileAtom_product (a i) (b j) σ τ).1
  constructor
  · simp_rw [he]
    exact integrable_finsetSum _ fun i _ => h i
  have hf : (Set.Ioi 0).indicator
      (fun r => cornerProfile a σ τ r * cornerProfile b σ τ r) =
      fun r => cornerProfile a σ τ r * cornerProfile b σ τ r := by
    funext r
    by_cases hr : 0 < r
    · exact Set.indicator_of_mem hr _
    · simp [Set.indicator, hr, profile_nonpos_arg _ _ _ (le_of_not_gt hr)]
  rw [← integral_indicator measurableSet_Ioi, hf]
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => h i)]
  simp_rw [cornerMean_cornerMatrix, sum_inner, inner_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (profileAtom_product (a i) (b j) σ τ).1]
  exact sum_congr rfl fun j _ => (profileAtom_product (a i) (b j) σ τ).2

/-- Polarized version of (4.3). -/
theorem pairing_profiles (a : ι → Plane) (b : κ → Plane) :
    cornerPairing a b = ∑ σ, ∑ τ, ∫ r in Set.Ioi 0,
      cornerProfile a σ τ r * cornerProfile b σ τ r := by
  simp only [cornerPairing_eq_matrix_inner, (cornerProfile_product _ _ _ _).2]

/-- The area identity (4.3) for arbitrary finite edge lists. -/
theorem deficit_profiles (ha : Represents A a) :
    2 * deficit A = ∑ σ, ∑ τ, ∫ r in Set.Ioi 0, cornerProfile a σ τ r ^ 2 := by
  simp only [deficit_eq ha, pairing_profiles, sq]

end Papers.HeineShephard.VolumePolynomials.PlanarInteraction

end

end
