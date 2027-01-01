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

public import Papers.HeineShephard.VolumePolynomial.AxisSimplexVolume
public import Papers.HeineShephard.VolumePolynomial.CoordinateMixedProjection
public import Papers.HeineShephard.VolumePolynomial.FiniteBodyApproximation
public import Papers.HeineShephard.VolumePolynomial.FiniteHullInvariantTransfer
public import Papers.HeineShephard.VolumePolynomial.Foundation
public import Papers.HeineShephard.VolumePolynomial.HigherLiftCoefficients
public import Papers.HeineShephard.VolumePolynomial.PlanarMixedForm
public import Papers.HeineShephard.VolumePolynomial.PolyhedralBasis

namespace Papers.HeineShephard

@[expose] public section AlexandrovFenchel

/-! # Alexandrov--Fenchel for actual compact convex bodies

The induction begins with the actual planar Brunn--Minkowski inequality.
The next dimension is proved on a constructed common simple support type
by the actual facet identities and the finite Bochner argument. Genuine
common-refinement approximants, independent translations, simplex
thickening, and finite-hull density remove every geometric restriction.

Mixed volume throughout is the normalized coefficient of the proved
Minkowski volume polynomial, with the specified actual Haar measure.
-/

noncomputable section
open Set Filter MeasureTheory Module Matrix LinearMap
open scoped Pointwise Topology BigOperators

namespace VolumePolynomials

open PolytopeGeometry PolyhedralSupport

universe u

/-- Repeat the first body in both leading positions, leaving the remaining positions fixed. -/
def firstRepeatIndex (n : ℕ) : Fin (n + 2) → Fin (n + 2) :=
  Fin.cons 0 (Fin.cons 0 (fun i : Fin n => i.succ.succ))

/-- Repeat the second body in both leading positions, leaving the remaining positions fixed. -/
def secondRepeatIndex (n : ℕ) : Fin (n + 2) → Fin (n + 2) :=
  Fin.cons 1 (Fin.cons 1 (fun i : Fin n => i.succ.succ))

section Tuple

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ] {n : ℕ}

/-- Alexandrov–Fenchel inequality for the first two slots of the body tuple. -/
def AFBodyTuple (K : Fin (n + 2) → ConvexBody E) : Prop :=
  mixedVolume μ (fun i => K (firstRepeatIndex n i)) *
      mixedVolume μ (fun i => K (secondRepeatIndex n i)) ≤ mixedVolume μ K ^ 2

theorem AFBodyTuple_cons (A B : ConvexBody E) (K : Fin n → ConvexBody E) :
    AFBodyTuple μ (Fin.cons A (Fin.cons B K)) ↔
      mixedVolume μ (Fin.cons A (Fin.cons A K)) *
        mixedVolume μ (Fin.cons B (Fin.cons B K)) ≤
      mixedVolume μ (Fin.cons A (Fin.cons B K)) ^ 2 := by
  have hfirst : (fun i : Fin (n + 2) =>
      (Fin.cons A (Fin.cons B K) : Fin (n + 2) → ConvexBody E) (firstRepeatIndex n i)) =
      (Fin.cons A (Fin.cons A K) : Fin (n + 2) → ConvexBody E) := by
    funext i
    exact Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i
  have hsecond : (fun i : Fin (n + 2) =>
      (Fin.cons A (Fin.cons B K) : Fin (n + 2) → ConvexBody E) (secondRepeatIndex n i)) =
      (Fin.cons B (Fin.cons B K) : Fin (n + 2) → ConvexBody E) := by
    funext i
    exact Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i
  simp only [AFBodyTuple, hfirst, hsecond]

theorem isClosed_afBodyTuples : IsClosed {K : Fin (n + 2) → ConvexBody E | AFBodyTuple μ K} := by
  apply isClosed_le
  · exact ((continuous_mixedVolume μ (n + 2)).comp
      (continuous_pi (fun i => continuous_apply (firstRepeatIndex n i)))).mul
      ((continuous_mixedVolume μ (n + 2)).comp
        (continuous_pi (fun i => continuous_apply (secondRepeatIndex n i))))
  · exact (continuous_mixedVolume μ (n + 2)).pow 2

theorem AFBodyTuple.translate {K : Fin (n + 2) → ConvexBody E}
    (hK : AFBodyTuple μ K) (v : Fin (n + 2) → E) :
    AFBodyTuple μ (fun i => translateBody (v i) (K i)) := by
  change mixedVolume μ (fun i => translateBody (v (firstRepeatIndex n i))
      (K (firstRepeatIndex n i))) *
    mixedVolume μ (fun i => translateBody (v (secondRepeatIndex n i))
      (K (secondRepeatIndex n i))) ≤
    mixedVolume μ (fun i => translateBody (v i) (K i)) ^ 2
  simpa only [AFBodyTuple, mixedVolume_translate] using hK

end Tuple

/-- The induction predicate has no restriction on the norm, Haar
normalization, or dimension of the individual convex bodies. -/
def AlexandrovFenchelDimension (n : ℕ) : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ],
    finrank ℝ E = n + 2 → ∀ K : Fin (n + 2) → ConvexBody E, AFBodyTuple μ K

theorem alexandrovFenchelDimension_zero : AlexandrovFenchelDimension.{u} 0 := by
  intro E _ _ _ _ _ μ _ hdim K
  have hK : K = ![K 0, K 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hK]
  apply (AFBodyTuple_cons μ (K 0) (K 1) (fun i : Fin 0 => Fin.elim0 i)).mpr
  have hdiag (A : ConvexBody E) :
      mixedVolume μ (Fin.cons A (Fin.cons A (fun i : Fin 0 => Fin.elim0 i))) =
        μ.real (A : Set E) := by
    have he : Fin.cons A (Fin.cons A (fun i : Fin 0 => Fin.elim0 i)) =
        (fun _ : Fin 2 => A) := by
      funext i
      fin_cases i <;> rfl
    rw [he, mixedVolume_diagonal μ hdim]
  rw [hdiag, hdiag]
  exact PlanarMixedForm.minkowski_squared μ hdim (K 0) (K 1)

section DimensionStep

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  {n : ℕ}

theorem AFBodyTuple_commonRefinement
    (hIH : AlexandrovFenchelDimension.{u} n) (hdim : finrank ℝ E = n + 3)
    (K : Fin (n + 3) → ConvexBody E) (D : CommonRefinement K)
    (h0 : ∀ i, (0 : E) ∈ K i) {r : ℝ} (hr : 0 < r) :
    AFBodyTuple volume (D.approximant r) := by
  let l := D.facets.normal
  let h₀ := D.height
  have hc : IsCompact (body l h₀) := D.reference_eq ▸ D.reference.isCompact
  let G := D.approximantHeight r
  have hG : ∀ j, G j ∈ typeCone l h₀ D.height_pos hc :=
    D.approximantHeight_mem_supportCone h0 hr
  have hbody (j : Fin (n + 3)) :
      bodyAtHeight l h₀ D.height_pos hc (G j) = D.approximant r j := by
    apply ConvexBody.ext
    rw [coe_bodyAtHeight l h₀ D.height_pos hc (hG j), D.approximant_eq_halfspaces hr j]
  have hw : ∀ i, ∃ v : E, l i v = 1 := by
    intro i
    have hnot : ¬ ∀ x : E, l i x = 0 := by
      intro hz
      apply D.facets.normal_ne_zero i
      ext x
      exact hz x
    obtain ⟨x, hx⟩ := not_forall.mp hnot
    refine ⟨(l i x)⁻¹ • x, ?_⟩
    simp only [map_smul, smul_eq_mul, inv_mul_cancel₀ hx]
  choose v hv using hw
  let x := G 0
  let y := G 1
  let h := G 2
  let H : Fin n → Fin D.facets.count → ℝ := fun j => G j.succ.succ.succ
  have hx : x ∈ typeCone l h₀ D.height_pos hc := hG 0
  have hy : y ∈ typeCone l h₀ D.height_pos hc := hG 1
  have hh : h ∈ typeCone l h₀ D.height_pos hc := hG 2
  have hH : ∀ j, H j ∈ typeCone l h₀ D.height_pos hc := fun j => hG _
  have hlow : ∀ i (J : Fin n → ConvexBody (LinearMap.ker (l i).toLinearMap))
      (A B : ConvexBody (LinearMap.ker (l i).toLinearMap)),
      mixedVolume (kernelMeasure (l i)) (Fin.cons A (Fin.cons A J)) *
        mixedVolume (kernelMeasure (l i)) (Fin.cons B (Fin.cons B J)) ≤
      mixedVolume (kernelMeasure (l i)) (Fin.cons A (Fin.cons B J)) ^ 2 := by
    intro i J A B
    have hkdim : finrank ℝ (LinearMap.ker (l i).toLinearMap) = n + 2 := by
      have he := LinearFrame.finrank_kernel_add_one (l i) (v i) (hv i)
      rw [hdim] at he
      omega
    exact (AFBodyTuple_cons (kernelMeasure (l i)) A B J).mp
      (hIH _ (kernelMeasure (l i)) hkdim (Fin.cons A (Fin.cons B J)))
  let B := mixedSupportForm volume l h₀ D.generic D.height_pos hc
    (coneTuple l h₀ D.height_pos hc (Fin.cons h H))
  have hBnonneg : 0 ≤ B y y := by
    rw [mixedSupportForm_eq_value volume l h₀ D.generic D.height_pos hc _ hy hy]
    exact mixedVolume_nonnegative volume _
  have hi := mixedSupportForm_reverse_cauchy_schwarz_of_lower_dimension
    l h₀ D.generic D.height_pos hc D.strict_facets D.facets.normal_ne_zero
    D.facets.positive_ray_injective hdim H hH hh v hv hlow x y hBnonneg
  rw [mixedSupportForm_eq_value volume l h₀ D.generic D.height_pos hc _ hx hx,
    mixedSupportForm_eq_value volume l h₀ D.generic D.height_pos hc _ hy hy,
    mixedSupportForm_eq_value volume l h₀ D.generic D.height_pos hc _ hx hy] at hi
  have htuple : D.approximant r =
      Fin.cons (bodyAtHeight l h₀ D.height_pos hc x)
        (Fin.cons (bodyAtHeight l h₀ D.height_pos hc y)
          (coneTuple l h₀ D.height_pos hc (Fin.cons h H))) := by
    funext j
    refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun q => Fin.cases ?_ (fun s => ?_) q) k) j
    · exact (hbody 0).symm
    · exact (hbody 1).symm
    · exact (hbody 2).symm
    · exact (hbody s.succ.succ.succ).symm
  rw [htuple, AFBodyTuple_cons]
  exact hi

theorem AFBodyTuple_centered_finiteHull
    (hIH : AlexandrovFenchelDimension.{u} n) (hdim : finrank ℝ E = n + 3)
    (K : Fin (n + 3) → ConvexBody E)
    (hK : ∀ i, IsFiniteHull (K i : Set E)) (h0 : ∀ i, (0 : E) ∈ K i)
    (hint : (0 : E) ∈ interior (↑(∑ i, K i) : Set E)) : AFBodyTuple volume K := by
  obtain ⟨D⟩ := exists_commonRefinement K hK h0 hint
  have hlim : Tendsto D.approximant (𝓝[>] (0 : ℝ)) (𝓝 K) :=
    D.tendsto_approximant_zero.mono_left nhdsWithin_le_nhds
  apply (isClosed_afBodyTuples volume).mem_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact AFBodyTuple_commonRefinement hIH hdim K D h0 hr

end DimensionStep

theorem alexandrovFenchelDimension_succ {n : ℕ}
    (hIH : AlexandrovFenchelDimension.{u} n) : AlexandrovFenchelDimension.{u} (n + 1) := by
  intro E _ _ _ _ _ μ _ hdim K
  let : Nontrivial E := Module.nontrivial_of_finrank_eq_succ hdim
  let : MeasureSpace E := ⟨μ⟩
  let : Measure.IsAddHaarMeasure (volume : Measure E) :=
    inferInstanceAs (Measure.IsAddHaarMeasure μ)
  exact all_bodyTuples_of_centered_finiteHull (by omega)
    {L : Fin (n + 3) → ConvexBody E | AFBodyTuple μ L}
    (isClosed_afBodyTuples μ)
    (fun L hL v => AFBodyTuple.translate μ hL v)
    (fun L hL h0 hint => AFBodyTuple_centered_finiteHull hIH hdim L hL h0 hint) K

theorem alexandrovFenchelDimension (n : ℕ) : AlexandrovFenchelDimension.{u} n := by
  induction n with
  | zero => exact alexandrovFenchelDimension_zero
  | succ n ih => exact alexandrovFenchelDimension_succ ih

/-- The full Alexandrov--Fenchel inequality for actual compact convex bodies,
in every ambient dimension at least two and for every actual Haar measure. -/
theorem mixedVolume_alexandrovFenchel
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ] {n : ℕ}
    (hdim : finrank ℝ E = n + 2) (K : Fin n → ConvexBody E) (A B : ConvexBody E) :
    mixedVolume μ (Fin.cons A (Fin.cons A K)) *
        mixedVolume μ (Fin.cons B (Fin.cons B K)) ≤
      mixedVolume μ (Fin.cons A (Fin.cons B K)) ^ 2 :=
  (AFBodyTuple_cons μ A B K).mp
    (alexandrovFenchelDimension n E μ hdim (Fin.cons A (Fin.cons B K)))

end VolumePolynomials

end
end AlexandrovFenchel

@[expose] public section BinaryMixedInequalities

noncomputable section

/-!
# Necessity of all binary coefficient inequalities

Alexandrov--Fenchel gives the adjacent inequalities for the exact repeated
mixed-volume coefficients. Adding a positive multiple of the unit cube
makes every coefficient positive, with positivity proved by inclusion and
actual diagonal volume. The separated-index inequalities pass to the
Hausdorff limit, so no internal-zero assumption is imposed on a realizing
tuple.
-/

open Set MeasureTheory Module Filter
open scoped Pointwise BigOperators Topology

namespace VolumePolynomials.BinaryMixed

open BinarySequences

section Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

theorem coefficient_adjacent {n i : ℕ} (hdim : finrank ℝ E = n + 2)
    (A B : ConvexBody E) (hi : i ≤ n) :
    coefficient μ (n + 2) A B i * coefficient μ (n + 2) A B (i + 2) ≤
      coefficient μ (n + 2) A B (i + 1) ^ 2 := by
  let p := firstPattern n i
  let K := patternBody A B p
  have hAA : Fin.cons A (Fin.cons A K) = patternBody A B (Fin.cons false (Fin.cons false p)) := by
    funext j
    cases j using Fin.cases with
    | zero => simp [patternBody]
    | succ j =>
        cases j using Fin.cases with
        | zero => simp [patternBody]
        | succ j => rfl
  have hBB : Fin.cons B (Fin.cons B K) = patternBody A B (Fin.cons true (Fin.cons true p)) := by
    funext j
    cases j using Fin.cases with
    | zero => simp [patternBody]
    | succ j =>
        cases j using Fin.cases with
        | zero => simp [patternBody]
        | succ j => rfl
  have hAB : Fin.cons A (Fin.cons B K) = patternBody A B (Fin.cons false (Fin.cons true p)) := by
    funext j
    cases j using Fin.cases with
    | zero => simp [patternBody]
    | succ j =>
        cases j using Fin.cases with
        | zero => simp [patternBody]
        | succ j => rfl
  have h := mixedVolume_alexandrovFenchel μ hdim K A B
  rw [hAA, hBB, hAB, mixedVolume_pattern, mixedVolume_pattern, mixedVolume_pattern] at h
  simpa only [patternCount_cons, Bool.false_eq_true, ite_false, ite_true, zero_add,
    p, patternCount_first hi, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h

theorem coefficient_logconcave {d : ℕ} (hdim : finrank ℝ E = d)
    (A B : ConvexBody E) {i : ℕ} (hi : 1 ≤ i) (hid : i < d) :
    coefficient μ d A B (i - 1) * coefficient μ d A B (i + 1) ≤
      coefficient μ d A B i ^ 2 := by
  cases d with
  | zero => omega
  | succ d =>
      cases d with
      | zero => omega
      | succ n =>
          have h := coefficient_adjacent μ hdim A B (i := i - 1) (by omega)
          have h1 : i - 1 + 1 = i := by omega
          have h2 : i - 1 + 2 = i + 1 := by omega
          simpa only [h1, h2] using h

end Measure

/-- Minkowski thickening by ε times the coordinate unit cube. -/
def thickened {d : ℕ} (eps : ℝ) (A : Body d) : Body d := A + eps • unitCube d

theorem coefficient_pos_thickened {d : ℕ} (hd : 0 < d)
    (A B : Body d) {eps : ℝ} (heps : 0 < eps) (i : ℕ) :
    0 < coefficient volume d (thickened eps A) (thickened eps B) i := by
  cases d with
  | zero => omega
  | succ n =>
      obtain ⟨a, ha⟩ := A.nonempty
      obtain ⟨b, hb⟩ := B.nonempty
      let S : Body (n + 1) := eps • unitCube (n + 1)
      have hS : 0 < volume.real (S : Set (Space (n + 1))) := by
        change 0 < bodyVolume (eps • unitCube (n + 1))
        rw [bodyVolume_smul _ heps.le, bodyVolume_unitCube, mul_one]
        exact pow_pos heps _
      let p : Fin (n + 1) → Space (n + 1) :=
        fun j => if firstPattern (n + 1) i j = true then b else a
      apply mixedVolume_pos_of_common_body volume (by simp [Space])
        (patternBody (thickened eps A) (thickened eps B) (firstPattern (n + 1) i)) S hS p
      intro j
      by_cases hj : firstPattern (n + 1) i j = true
      · change translateBody (if firstPattern (n + 1) i j = true then b else a) S ≤ _
        rw [ite_eq_left hj]
        simp only [patternBody, ite_eq_left hj, thickened]
        rintro x ⟨u, hu, v, hv, rfl⟩
        have hub : u = b := hu
        subst u
        exact ⟨b, hb, v, hv, rfl⟩
      · change translateBody (if firstPattern (n + 1) i j = true then b else a) S ≤ _
        rw [ite_eq_right hj]
        simp only [patternBody, ite_eq_right hj, thickened]
        rintro x ⟨u, hu, v, hv, rfl⟩
        have hua : u = a := hu
        subst u
        exact ⟨a, ha, v, hv, rfl⟩

theorem thickened_criterion {d : ℕ} (hd : 0 < d) (A B : Body d)
    {eps : ℝ} (heps : 0 < eps) :
    Criterion d (coefficient volume d (thickened eps A) (thickened eps B)) := by
  apply criterion_iff.mpr
  refine ⟨fun i _ => coefficient_nonnegative volume d _ _ i, ?_, ?_⟩
  · intro i hi hid
    exact coefficient_logconcave volume (by simp [Space]) _ _ hi hid
  · intro i j k hij hjk hkd hi hk
    exact coefficient_pos_thickened hd A B heps j

theorem coefficient_thickened_tendsto (d i : ℕ) (A B : Body d) :
    Tendsto (fun eps : ℝ => coefficient volume d (thickened eps A) (thickened eps B) i)
      (𝓝[>] (0 : ℝ)) (𝓝 (coefficient volume d A B i)) := by
  have hc : Continuous (fun eps : ℝ => (thickened eps A, thickened eps B)) := by
    unfold thickened
    fun_prop
  have h := (((continuous_coefficient (volume : Measure (Space d)) d i).comp' hc).continuousAt
    (x := (0 : ℝ))).tendsto
  simpa only [Function.comp_def, thickened, body_zero_smul,
    add_zero] using h.mono_left nhdsWithin_le_nhds

/-- Every binary mixed-volume sequence satisfies the inequalities of Theorem 2.3,
including the separated-index inequalities at degenerate limits. -/
theorem coefficient_criterion {d : ℕ} (hd : 0 < d) (A B : Body d) :
    Criterion d (coefficient volume d A B) := by
  refine ⟨fun i _ => coefficient_nonnegative volume d A B i, ?_⟩
  intro i j hi hij hjd
  have hleft := (coefficient_thickened_tendsto d (i - 1) A B).mul
    (coefficient_thickened_tendsto d (j + 1) A B)
  have hright := (coefficient_thickened_tendsto d i A B).mul
    (coefficient_thickened_tendsto d j A B)
  apply le_of_tendsto_of_tendsto hleft hright
  filter_upwards [self_mem_nhdsWithin] with eps heps
  exact (thickened_criterion hd A B heps).2 i j hi hij hjd

theorem criterion_of_realizes {d : ℕ} (hd : 0 < d) {a : ℕ → ℝ} {A B : Body d}
    (h : BinarySimplex.Realizes d a A B) : Criterion d a := by
  have heq := realizing_sequence_eq h
  have hc := coefficient_criterion hd A B
  constructor
  · intro i hid
    rw [heq i hid]
    exact hc.1 i hid
  · intro i j hi hij hjd
    rw [heq (i - 1) (by omega), heq (j + 1) (by omega),
      heq i (by omega), heq j (by omega)]
    exact hc.2 i j hi hij hjd

end VolumePolynomials.BinaryMixed

end
end BinaryMixedInequalities

@[expose] public section AxisSimplexPolynomial

noncomputable section

/-!
# The complete two-simplex volume formula

The axes are in increasing order. The coefficient of `t^(n-i) s^i` is the
product of the final `i` axis lengths divided by `i! (n-i)!`. This reverses
the coordinate order in the construction following Theorem 2.3.
-/

open Set MeasureTheory Filter
open scoped Pointwise BigOperators Topology

namespace VolumePolynomials.AxisSimplex

open SimplexCoordinates

/-- Product of the final i axis factors in the ordered list. -/
def upperProduct {n : ℕ} (lam : Fin n → ℝ) (i : ℕ) : ℝ :=
  ∏ j ∈ Finset.univ.filter (fun j : Fin n => n - i ≤ j.val), lam j

/-- Axis product divided by the two factorials of the binary exponents. -/
def orderedCoefficient {n : ℕ} (lam : Fin n → ℝ) (i : ℕ) : ℝ :=
  upperProduct lam i / ((n - i).factorial * i.factorial : ℕ)

/-- Binary polynomial evaluated with the ordered simplex coefficients. -/
def orderedValue {n : ℕ} (lam : Fin n → ℝ) (t s : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), orderedCoefficient lam i * t ^ (n - i) * s ^ i

theorem upperProduct_top {n : ℕ} (lam : Fin n → ℝ) :
    upperProduct lam n = ∏ j, lam j := by
  simp [upperProduct]

theorem upperProduct_zero {n : ℕ} (lam : Fin n → ℝ) : upperProduct lam 0 = 1 := by
  have hempty : Finset.univ.filter (fun j : Fin n => n - 0 ≤ j.val) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    have h := (Finset.mem_filter.mp hj).2
    omega
  simp only [upperProduct, hempty, Finset.prod_empty]

theorem upperProduct_tail {n i : ℕ} (lam : Fin (n + 1) → ℝ) (hi : i ≤ n) :
    upperProduct lam i = upperProduct (Fin.tail lam) i := by
  simp only [upperProduct, Finset.prod_filter, Fin.prod_univ_succ]
  have hzero : ¬n + 1 - i ≤ (0 : Fin (n + 1)).val := by simp only [Fin.val_zero]; omega
  rw [ite_eq_right hzero, one_mul]
  apply Finset.prod_congr rfl
  intro j _
  have htest : n + 1 - i ≤ j.succ.val ↔ n - i ≤ j.val := by
    simp only [Fin.val_succ]
    omega
  simp only [htest, Fin.tail_def]

theorem orderedCoefficient_succ {n i : ℕ} (lam : Fin (n + 1) → ℝ) (hi : i ≤ n) :
    orderedCoefficient lam i = orderedCoefficient (Fin.tail lam) i / (n - i + 1) := by
  have hsub : n + 1 - i = (n - i) + 1 := by omega
  simp only [orderedCoefficient, upperProduct_tail lam hi, hsub,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    Nat.cast_sub hi, div_eq_mul_inv, mul_inv_rev]
  ring

theorem orderedCoefficient_top {n : ℕ} {lam : Fin (n + 1) → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) :
    orderedCoefficient lam (n + 1) =
      lam 0 / (n + 1) * bodyVolume (axisBody (Fin.tail lam)) := by
  rw [orderedCoefficient, upperProduct_top, Fin.prod_univ_succ, axisBody_volume]
  rw [abs_of_nonneg (Finset.prod_nonneg (fun i _ => hlam i.succ))]
  simp only [Nat.sub_self, Nat.factorial_zero, Nat.one_mul, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, Fin.tail_def, div_eq_mul_inv, mul_inv_rev]
  ring

theorem orderedValue_zero (lam : Fin 0 → ℝ) (t s : ℝ) : orderedValue lam t s = 1 := by
  simp [orderedValue, orderedCoefficient, upperProduct_zero]

theorem integral_orderedValue_tail {n : ℕ} (lam : Fin (n + 1) → ℝ) (t s : ℝ) :
    (∫ u in 0..t, orderedValue (Fin.tail lam) u s) =
      ∑ i ∈ Finset.range (n + 1), orderedCoefficient lam i * t ^ (n + 1 - i) * s ^ i := by
  unfold orderedValue
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i hi
    have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
      integral_pow]
    have hsub : n + 1 - i = (n - i) + 1 := by omega
    rw [hsub, orderedCoefficient_succ lam hin]
    simp only [zero_pow (Nat.succ_ne_zero (n - i)), sub_zero, Nat.cast_sub hin]
    ring
  · intro i _
    exact ((continuous_const.mul (continuous_id.pow (n -
      i))).mul continuous_const).intervalIntegrable _ _

theorem orderedValue_recurrence {n : ℕ} {lam : Fin (n + 1) → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (t s : ℝ) :
    orderedValue lam t s =
      (∫ u in 0..t, orderedValue (Fin.tail lam) u s) +
        lam 0 * s ^ (n + 1) / (n + 1) * bodyVolume (axisBody (Fin.tail lam)) := by
  rw [integral_orderedValue_tail]
  unfold orderedValue
  rw [Finset.sum_range_succ]
  congr 1
  rw [orderedCoefficient_top hlam]
  simp only [Nat.sub_self, pow_zero, mul_one]
  ring

theorem volume_sum_positive {n : ℕ} {lam : Fin n → ℝ}
    (hlam : ∀ i, 0 < lam i) (hmono : Monotone lam)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    bodyVolume (t • body n + s • axisBody lam) = orderedValue lam t s := by
  induction n generalizing t s with
  | zero =>
      have hbody : t • body 0 + s • axisBody lam = body 0 := by
        apply ConvexBody.ext
        ext x
        constructor
        · intro _
          simp [SimplexCoordinates.body, simplex]
        · intro _
          obtain ⟨y, hy⟩ := (t • body 0 + s • axisBody lam).nonempty
          simpa only [Subsingleton.elim y x] using hy
      rw [hbody, simplex_volume_zero, orderedValue_zero]
  | succ n ih =>
      have hmin : ∀ i : Fin n, lam 0 ≤ lam i.succ := fun i => hmono (Fin.zero_le _)
      rw [volume_sum_recurrence hlam hmin ht hs, orderedValue_recurrence (fun i => (hlam i).le)]
      congr 1
      apply intervalIntegral.integral_congr_Ioo_of_le ht
      intro u hu
      exact ih (fun i => hlam i.succ) (fun i j hij => hmono (Fin.succ_le_succ_iff.mpr hij))
        hu.1.le hs

theorem continuous_upperProduct (n i : ℕ) : Continuous (fun lam : Fin n →
    ℝ => upperProduct lam i) := by
  unfold upperProduct
  fun_prop

theorem continuous_orderedValue (n : ℕ) (t s : ℝ) :
    Continuous (fun lam : Fin n → ℝ => orderedValue lam t s) := by
  unfold orderedValue orderedCoefficient
  apply continuous_finsetSum
  intro i _
  exact (((continuous_upperProduct n i).div_const _).mul continuous_const).mul continuous_const

/-- The volume of a sum of two coordinate simplices, allowing zero axis lengths. -/
theorem volume_sum {n : ℕ} {lam : Fin n → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hmono : Monotone lam)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    bodyVolume (t • body n + s • axisBody lam) = orderedValue lam t s := by
  let axes : ℝ → Fin n → ℝ := fun eps i => lam i + eps
  have hcaxes : Continuous axes := continuous_pi (fun i => continuous_const.add continuous_id)
  have hleft : Tendsto (fun eps : ℝ => bodyVolume (t • body n + s • axisBody (axes eps)))
      (𝓝[>] (0 : ℝ)) (𝓝 (bodyVolume (t • body n + s • axisBody lam))) := by
    have hK : Continuous (fun eps : ℝ => axisBody (axes eps)) :=
      (continuous_axisBody n).comp hcaxes
    have hsum : Continuous (fun eps : ℝ => t • body n + s • axisBody (axes eps)) :=
      continuous_const.fun_add (hK.fun_const_smul s)
    have hc : Continuous (fun eps : ℝ => bodyVolume (t • body n + s • axisBody (axes eps))) :=
      (continuous_bodyVolume n).comp hsum
    simpa only [axes, add_zero] using
      (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hright : Tendsto (fun eps : ℝ => orderedValue (axes eps) t s)
      (𝓝[>] (0 : ℝ)) (𝓝 (orderedValue lam t s)) := by
    simpa only [Function.comp_def, axes, add_zero] using
      (((continuous_orderedValue n t s).comp' hcaxes).continuousAt (x :=
        (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have heq : (fun eps : ℝ => bodyVolume (t • body n + s • axisBody (axes eps)))
      =ᶠ[𝓝[>] (0 : ℝ)] fun eps => orderedValue (axes eps) t s := by
    filter_upwards [self_mem_nhdsWithin] with eps heps
    exact volume_sum_positive (fun i => add_pos_of_nonneg_of_pos (hlam i) heps)
      (fun i j hij => by
        change lam i + eps ≤ lam j + eps
        linarith [hmono hij]) ht hs
  exact tendsto_nhds_unique hleft (hright.congr' heq.symm)

theorem orderedCoefficient_eq_choose {n i : ℕ} (lam : Fin n → ℝ) (hi : i ≤ n) :
    orderedCoefficient lam i =
      1 / (n.factorial : ℝ) * (n.choose i : ℝ) * upperProduct lam i := by
  have hchoose : (n.choose i : ℝ) * (i.factorial : ℝ) * ((n - i).factorial : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  have h0 : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have h1 : (i.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  have h2 : ((n - i).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n - i)
  unfold orderedCoefficient
  push_cast
  field_simp
  nlinarith [congrArg (fun q : ℝ => q * upperProduct lam i) hchoose]

theorem volume_sum_choose {n : ℕ} {lam : Fin n → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hmono : Monotone lam)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    bodyVolume (t • body n + s • axisBody lam) =
      1 / (n.factorial : ℝ) * ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * upperProduct lam i * t ^ (n - i) * s ^ i := by
  rw [volume_sum hlam hmono ht hs, orderedValue, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [orderedCoefficient_eq_choose lam (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  ring

end VolumePolynomials.AxisSimplex

end
end AxisSimplexPolynomial

@[expose] public section BinarySimplexRealization

noncomputable section

/-!
# Realization from ordered positive ratios

The volume identity retains the binomial normalization used in Theorem 2.3.
Both realizing bodies are literal diagonal images of the coordinate simplex.
The diagonal factors may differ by coordinate; this form also supports the
degenerate limiting construction without fractional powers of its parameter.
-/

open Set MeasureTheory
open scoped Pointwise BigOperators

namespace VolumePolynomials.BinarySimplex

open AxisSimplex SimplexCoordinates BinarySequences

/-- Successive ratios in the sequence are nonincreasing up to degree d. -/
def DecreasingRatios (d : ℕ) (a : ℕ → ℝ) : Prop :=
  ∀ i j : ℕ, i ≤ j → j < d → a (j + 1) / a j ≤ a (i + 1) / a i

/-- Axis factors from successive coefficient ratios taken in reverse order. -/
def ratioAxes (d : ℕ) (a : ℕ → ℝ) (j : Fin d) : ℝ :=
  a (d - j.val) / a (d - j.val - 1)

theorem decreasingRatios_of_criterion {d : ℕ} {a : ℕ → ℝ}
    (ha : ∀ i ≤ d, 0 < a i) (hc : Criterion d a) : DecreasingRatios d a := by
  intro i j hij hjd
  exact ratios_antitone_on_interval (l := 0) (r := d)
    (fun k _ hkd => ha k hkd)
    (fun k hk hkd => by simpa only [pow_two] using hc.adjacent hk hkd)
    i j (Nat.zero_le _) hij hjd

theorem ratioAxes_pos {d : ℕ} {a : ℕ → ℝ} (ha : ∀ i ≤ d, 0 < a i) :
    ∀ j : Fin d, 0 < ratioAxes d a j := by
  intro j
  exact div_pos (ha _ (Nat.sub_le _ _)) (ha _ (by omega))

theorem ratioAxes_monotone {d : ℕ} {a : ℕ → ℝ} (hr : DecreasingRatios d a) :
    Monotone (ratioAxes d a) := by
  intro i j hij
  have hi := i.isLt
  have hj := j.isLt
  have hval : i.val ≤ j.val := hij
  have h := hr (d - j.val - 1) (d - i.val - 1) (by omega) (by omega)
  have hei : d - i.val - 1 + 1 = d - i.val := by omega
  have hej : d - j.val - 1 + 1 = d - j.val := by omega
  simpa only [hei, hej, ratioAxes] using h

theorem upperProduct_succ {d i : ℕ} (lam : Fin d → ℝ) (hi : i < d) :
    upperProduct lam (i + 1) = lam ⟨d - i - 1, by omega⟩ * upperProduct lam i := by
  let j : Fin d := ⟨d - i - 1, by omega⟩
  have hset : Finset.univ.filter (fun k : Fin d => d - (i + 1) ≤ k.val) =
      insert j (Finset.univ.filter (fun k : Fin d => d - i ≤ k.val)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    have heq : k = j ↔ k.val = d - i - 1 := Fin.ext_iff
    rw [heq]
    omega
  have hj : j ∉ Finset.univ.filter (fun k : Fin d => d - i ≤ k.val) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp [j]
    omega
  simp only [upperProduct, hset, Finset.prod_insert hj, j]

theorem upperProduct_ratioAxes {d : ℕ} {a : ℕ → ℝ}
    (ha : ∀ i ≤ d, 0 < a i) :
    ∀ i : ℕ, i ≤ d → upperProduct (ratioAxes d a) i = a i / a 0 := by
  intro i
  induction i with
  | zero =>
      intro _
      rw [upperProduct_zero, div_self (ha 0 (Nat.zero_le _)).ne']
  | succ i ih =>
      intro hid
      rw [upperProduct_succ _ (by omega), ih (by omega)]
      have hnum : d - (d - i - 1) = i + 1 := by omega
      have hden : d - (d - i - 1) - 1 = i := by omega
      simp only [ratioAxes, hnum, Nat.add_sub_cancel]
      field_simp [(ha i (by omega)).ne', (ha 0 (Nat.zero_le _)).ne']

theorem map_axisBody {d : ℕ} (k lam : Fin d → ℝ) :
    mapBody (diagonalMap k) (axisBody lam) = axisBody (fun i => k i * lam i) := by
  apply ConvexBody.ext
  ext x
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨y, hy, ?_⟩
    ext i
    simp only [diagonalMap_apply]
    ring
  · rintro ⟨y, hy, rfl⟩
    refine ⟨diagonalMap lam y, ⟨y, hy, rfl⟩, ?_⟩
    ext i
    simp only [diagonalMap_apply]
    ring

theorem volume_sum_diagonal {d : ℕ} (k lam : Fin d → ℝ) (t s : ℝ) :
    bodyVolume (t • axisBody k + s • axisBody (fun i => k i * lam i)) =
      |∏ i, k i| * bodyVolume (t • body d + s • axisBody lam) := by
  have hmap : t • axisBody k + s • axisBody (fun i => k i * lam i) =
      mapBody (diagonalMap k) (t • body d + s • axisBody lam) := by
    rw [mapBody_add, mapBody_smul, mapBody_smul, map_axisBody]
    rfl
  rw [hmap, bodyVolume_map, det_diagonalMap]

theorem realizes_ratio_axes {d : ℕ} {a : ℕ → ℝ}
    (ha : ∀ i ≤ d, 0 < a i) (hr : DecreasingRatios d a)
    (k : Fin d → ℝ) (hk : ∀ i, 0 < k i)
    (hprod : ∏ i, k i = (d.factorial : ℝ) * a 0) :
    Realizes d a (axisBody k) (axisBody (fun i => k i * ratioAxes d a i)) := by
  intro t s ht hs
  rw [volume_sum_diagonal, abs_of_nonneg (Finset.prod_nonneg (fun i _ => (hk i).le)),
    hprod, volume_sum_choose (fun i => (ratioAxes_pos ha i).le) (ratioAxes_monotone hr) ht hs]
  unfold value
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [upperProduct_ratioAxes ha i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  have hfac : (d.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero d
  field_simp [hfac, (ha 0 (Nat.zero_le _)).ne']

/-- Common simplex dilation whose dth power is d! times the prescribed coefficient. -/
def commonScale (d : ℕ) (b : ℝ) : ℝ := ((d.factorial : ℝ) * b) ^ ((d : ℝ)⁻¹)

theorem commonScale_pos {d : ℕ} {b : ℝ} (hb : 0 < b) : 0 < commonScale d b := by
  apply Real.rpow_pos_of_pos
  exact mul_pos (by exact_mod_cast Nat.factorial_pos d) hb

theorem commonScale_pow {d : ℕ} (hd : 0 < d) {b : ℝ} (hb : 0 ≤ b) :
    commonScale d b ^ d = (d.factorial : ℝ) * b :=
  Real.rpow_inv_natCast_pow (mul_nonneg (Nat.cast_nonneg _) hb) hd.ne'

/-- The positive case of Theorem 2.3, using a common dilation of the
standard simplex and its diagonal image. -/
theorem exists_positive_axis_realization {d : ℕ} (hd : 0 < d) {a : ℕ → ℝ}
    (ha : ∀ i ≤ d, 0 < a i) (hc : Criterion d a) :
    ∃ k lam : Fin d → ℝ, (∀ i, 0 < k i) ∧ (∀ i, 0 < lam i) ∧
      Realizes d a (axisBody k) (axisBody lam) := by
  let C := commonScale d (a 0)
  have hC : 0 < C := commonScale_pos (ha 0 (Nat.zero_le _))
  refine ⟨fun _ => C, fun i => C * ratioAxes d a i,
    fun _ => hC, fun i => mul_pos hC (ratioAxes_pos ha i), ?_⟩
  apply realizes_ratio_axes ha (decreasingRatios_of_criterion ha hc) _ (fun _ => hC)
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    commonScale_pow hd (ha 0 (Nat.zero_le _)).le

theorem value_eq_zero {d : ℕ} {a : ℕ → ℝ} (ha : ∀ i ≤ d, a i = 0) (t s : ℝ) :
    value d a t s = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  rw [ha i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  ring

theorem zero_axis_realization {d : ℕ} (hd : 0 < d) {a : ℕ → ℝ}
    (ha : ∀ i ≤ d, a i = 0) :
    Realizes d a (axisBody (fun _ => 0)) (axisBody (fun _ => 0)) := by
  have hz : axisBody (fun _ : Fin d => (0 : ℝ)) = (0 : Body d) := by
    have h := axisBody_scalar (fun _ : Fin d => (1 : ℝ)) 0
    simpa only [zero_mul, body_zero_smul] using h
  have hs0 (r : ℝ) : r • (0 : Body d) = 0 := by
    calc
      r • (0 : Body d) = (r * 0) • body d := by rw [← smul_smul, body_zero_smul]
      _ = 0 := by rw [mul_zero, body_zero_smul]
  intro t s ht hs
  simp only [hz, hs0, add_zero, value_eq_zero ha]
  have h := bodyVolume_smul (body d) (r := 0) le_rfl
  simpa only [body_zero_smul, zero_pow hd.ne', zero_mul] using h

end VolumePolynomials.BinarySimplex

end
end BinarySimplexRealization

end Papers.HeineShephard
