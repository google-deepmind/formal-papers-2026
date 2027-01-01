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

public import Papers.HeineShephard.VolumePolynomial.Foundation
public import Papers.HeineShephard.VolumePolynomial.MixedSupportOperator
public import Papers.HeineShephard.VolumePolynomial.PlanarMixedForm
public import Papers.HeineShephard.VolumePolynomial.RootConcavitySecondDerivative

namespace Papers.HeineShephard

@[expose] public section DiagonalSupportHyperbolicity

/-! # Diagonal-background hyperbolicity from actual Brunn--Minkowski

The function along each real support direction is the diagonal of the
constructed multilinear volume extension. On an actual open interval it is
the genuine volume of the corresponding convex body. Brunn--Minkowski gives
root concavity, and the genuine first and second derivatives give the
reference reverse Cauchy--Schwarz inequality. No Alexandrov--Fenchel result
is used in this diagonal-background step.
-/

noncomputable section
open Set MeasureTheory Module Filter LinearMap
open scoped Pointwise Topology BigOperators

namespace VolumePolynomials.PolyhedralSupport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {ι : Type*} [Fintype ι]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

theorem rootVolume_concave_typeCone
    (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (hdim : finrank ℝ E ≠ 0) :
    ConcaveOn ℝ (typeCone l h₀ hp hc : Set (ι → ℝ))
      (fun h => μ.real (body l h) ^ ((finrank ℝ E : ℝ)⁻¹)) := by
  apply concaveOn_iff_forall_pos.mpr
  refine ⟨(typeCone l h₀ hp hc).convex, ?_⟩
  intro h hh k hk a b ha hb hab
  have hah : a • h ∈ typeCone l h₀ hp hc := (typeCone l h₀ hp hc).smul_mem ha hh
  have hbk : b • k ∈ typeCone l h₀ hp hc := (typeCone l h₀ hp hc).smul_mem hb hk
  have hsum : a • h + b • k ∈ typeCone l h₀ hp hc :=
    (typeCone l h₀ hp hc).add_mem hah hbk
  have h := haar_brunn_minkowski μ hdim
    (bodyAtHeight l h₀ hp hc h) (bodyAtHeight l h₀ hp hc k) ha.le hb.le
  rw [← bodyAtHeight_smul l h₀ hp hc hh ha,
    ← bodyAtHeight_smul l h₀ hp hc hk hb,
    ← bodyAtHeight_add l h₀ hp hc hah hbk] at h
  simpa only [coe_bodyAtHeight l h₀ hp hc hh,
    coe_bodyAtHeight l h₀ hp hc hk, coe_bodyAtHeight l h₀ hp hc hsum,
    smul_eq_mul] using h

omit [BorelSpace E] in
theorem realVolume_body_pos
    (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    {h : ι → ℝ} (hh : h ∈ typeCone l h₀ hp hc) : 0 < μ.real (body l h) := by
  have hpos := Measure.measure_pos_of_nonempty_interior μ
    ⟨0, zero_mem_interior_body l h hh.1⟩
  have hfin := (isCompact_body_of_positive_reference l h₀ hp hc h).measure_ne_top (μ := μ)
  exact ENNReal.toReal_pos hpos.ne' hfin

/-- The diagonal mixed-support form obeys the reference inequality on every
real direction, including directions which are not support functions. -/
theorem diagonal_mixedSupportForm_reference_inequality
    (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    {n : ℕ} (hdim : finrank ℝ E = n + 2) (x : ι → ℝ) :
    let B := mixedSupportForm μ l h₀ hg hp hc
      (fun _ : Fin n => bodyAtHeight l h₀ hp hc h₀)
    B x x * B h₀ h₀ ≤ B x h₀ ^ 2 := by
  let C := typeCone l h₀ hp hc
  let F := supportMultilinearVolume μ l h₀ hg hp hc (n + 2)
  let B := mixedSupportForm μ l h₀ hg hp hc
    (fun _ : Fin n => bodyAtHeight l h₀ hp hc h₀)
  have href : h₀ ∈ C := mem_typeRegion_self l h₀ hg hp
  have hsym : MultilinearDiagonal.PermutationSymmetric F :=
    fun H e => supportMultilinearVolume_reindex μ l h₀ hg hp hc H e
  have hform : firstTwoForm F (fun _ : Fin n => h₀) = B :=
    supportMultilinearVolume_firstTwoForm μ l h₀ hg hp hc _ (fun _ => href)
  have hpair (a b : ι → ℝ) :
      F (Fin.cons a (Fin.cons b (fun _ : Fin n => h₀))) = B a b :=
    congrArg (fun T : LinearMap.BilinForm ℝ (ι → ℝ) => T a b) hform
  let f : ℝ → ℝ := fun t => F (fun _ => h₀ + t • x)
  let f' : ℝ → ℝ := fun t => ((n + 2 : ℕ) : ℝ) * F (Fin.cons x (fun _ => h₀ + t • x))
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, h₀ + t • x ∈ C := by
    have ht : Tendsto (fun t : ℝ => h₀ + t • x) (𝓝 0) (𝓝 h₀) := by
      have hcurve : Continuous (fun t : ℝ => h₀ + t • x) :=
        continuous_const.add (continuous_id.smul continuous_const)
      simpa only [zero_smul, add_zero] using
        hcurve.tendsto (0 : ℝ)
    exact ht.eventually ((typeCone_isOpen l h₀ hp hc).mem_nhds href)
  obtain ⟨ε, hε, hs⟩ := Metric.eventually_nhds_iff.mp hnear
  have hmem (t : ℝ) (ht : t ∈ Ioo (-ε) ε) : h₀ + t • x ∈ C := by
    apply hs
    rw [Real.dist_eq, sub_zero]
    exact abs_lt.mpr ht
  have hvol (t : ℝ) (ht : t ∈ Ioo (-ε) ε) : f t = μ.real (body l (h₀ + t • x)) :=
    supportMultilinearVolume_diagonal μ l h₀ hg hp hc hdim (hmem t ht)
  have hpos (t : ℝ) (ht : t ∈ Ioo (-ε) ε) : 0 < f t := by
    rw [hvol t ht]
    exact realVolume_body_pos μ l h₀ hp hc (hmem t ht)
  have hd (t : ℝ) (_ht : t ∈ Ioo (-ε) ε) : HasDerivAt f (f' t) t :=
    MultilinearDiagonal.hasDerivAt_diagonal F hsym h₀ x t
  have hd' : HasDerivAt f'
      (((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) * B x x) 0 := by
    simpa only [zero_smul, add_zero, hpair] using
      MultilinearDiagonal.hasDerivAt_first_diagonal_derivative F hsym h₀ x 0
  have hcroot : ConcaveOn ℝ (Ioo (-ε) ε)
      (fun t => f t ^ (((n + 2 : ℕ) : ℝ)⁻¹)) := by
    have hroot := rootVolume_concave_typeCone μ l h₀ hp hc (by rw [hdim]; omega)
    refine ⟨convex_Ioo _ _, ?_⟩
    intro s hs t ht a b ha hb hab
    have hst : a * s + b * t ∈ Ioo (-ε) ε :=
      (convex_Ioo (-ε) ε) hs ht ha hb hab
    have he : a • (h₀ + s • x) + b • (h₀ + t • x) = h₀ + (a * s + b * t) • x := by
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc
        a * (h₀ i + s * x i) + b * (h₀ i + t * x i) =
            (a + b) * h₀ i + (a * s + b * t) * x i := by ring
        _ = _ := by rw [hab, one_mul]
    have hineq := hroot.2 (hmem s hs) (hmem t ht) ha hb hab
    rw [he, hdim] at hineq
    simpa only [smul_eq_mul, hvol s hs, hvol t ht, hvol _ hst] using hineq
  have hvalue : f 0 = B h₀ h₀ := by
    dsimp only [f]
    simp only [zero_smul, add_zero]
    simpa only [MultilinearDiagonal.cons_const] using hpair h₀ h₀
  have hfirst : f' 0 = ((n + 2 : ℕ) : ℝ) * B x h₀ := by
    dsimp only [f']
    simp only [zero_smul, add_zero]
    congr 1
    simpa only [MultilinearDiagonal.cons_const] using hpair x h₀
  have h := root_concavity_reference_inequality (d := n + 2) (by omega)
    hε hpos hd hd' hcroot hvalue hfirst
  simpa only [mul_comm] using h

theorem diagonal_mixedSupportForm_positive_reference
    (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    {n : ℕ} (hdim : finrank ℝ E = n + 2) :
    0 < mixedSupportForm μ l h₀ hg hp hc
      (fun _ : Fin n => bodyAtHeight l h₀ hp hc h₀) h₀ h₀ := by
  have href : h₀ ∈ typeCone l h₀ hp hc := mem_typeRegion_self l h₀ hg hp
  rw [mixedSupportForm_eq_value μ l h₀ hg hp hc _ href href]
  unfold mixedSupportValue
  rw [MultilinearDiagonal.cons_const, MultilinearDiagonal.cons_const,
    mixedVolume_diagonal μ hdim, coe_bodyAtHeight l h₀ hp hc href]
  exact realVolume_body_pos μ l h₀ hp hc href

theorem diagonal_mixedSupportForm_reverse_cauchy_schwarz
    (l : ι → E →L[ℝ] ℝ) (h₀ : ι → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    {n : ℕ} (hdim : finrank ℝ E = n + 2) (x y : ι → ℝ)
    (hy : 0 ≤ mixedSupportForm μ l h₀ hg hp hc
      (fun _ : Fin n => bodyAtHeight l h₀ hp hc h₀) y y) :
    let B := mixedSupportForm μ l h₀ hg hp hc
      (fun _ : Fin n => bodyAtHeight l h₀ hp hc h₀)
    B x x * B y y ≤ B x y ^ 2 := by
  let B := mixedSupportForm μ l h₀ hg hp hc
    (fun _ : Fin n => bodyAtHeight l h₀ hp hc h₀)
  have hs := mixedSupportForm_symmetric μ l h₀ hg hp hc
    (fun _ : Fin n => bodyAtHeight l h₀ hp hc h₀)
  have hpB : 0 < B h₀ h₀ := diagonal_mixedSupportForm_positive_reference μ l h₀ hg hp hc hdim
  have hperp : ∀ z, B z h₀ = 0 → B z z ≤ 0 :=
    (bilinear_hyperplane_iff_reference_inequality B hs h₀ hpB).mpr
      (diagonal_mixedSupportForm_reference_inequality μ l h₀ hg hp hc hdim)
  exact bilinear_reverse_cauchy_schwarz B hs h₀ hperp x y hy

end VolumePolynomials.PolyhedralSupport

end
end DiagonalSupportHyperbolicity

@[expose] public section MatrixMaximumPrinciple
noncomputable section

/-!
# The maximum principle for the finite Alexandrov operator

For a matrix with nonnegative off-diagonal entries and row sum one, every real
eigenvalue is at most one. Connectivity of its positive off-diagonal entries
makes the one-eigenspace consist precisely of constant vectors. This is the
part of Perron–Frobenius used by the finite Bochner argument; it is proved here
directly, including matrices with negative diagonal entries.
-/

namespace VolumePolynomials
open Finset Matrix
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem matrix_row_difference (A : Matrix ι ι ℝ) (hrow : ∀ i, ∑ j, A i j = 1)
    (x : ι → ℝ) (i : ι) :
    (A *ᵥ x) i - x i = ∑ j, A i j * (x j - x i) := by
  simp only [Matrix.mulVec, dotProduct, mul_sub, sum_sub_distrib,
    ← sum_mul, hrow, one_mul]

omit [DecidableEq ι] in
/-- No irreducibility hypothesis is required for the upper spectral bound. -/
theorem matrix_eigenvalue_le_one (A : Matrix ι ι ℝ)
    (hoff : ∀ i j, i ≠ j → 0 ≤ A i j) (hrow : ∀ i, ∑ j, A i j = 1)
    (r : ℝ) (x : ι → ℝ) (hx : x ≠ 0) (heig : A *ᵥ x = r • x) : r ≤ 1 := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
    by_contra h
    apply hx
    funext i
    exact not_not.mp (fun hi => h ⟨i, hi⟩)
  let : Nonempty ι := ⟨j⟩
  obtain ⟨k, hk⟩ := Finite.exists_max (fun i => |x i|)
  have hkpos : 0 < |x k| := (abs_pos.mpr hj).trans_le (hk j)
  have hkne : x k ≠ 0 := abs_pos.mp hkpos
  have hnonpos : ∑ i, A k i * ((x i - x k) * x k) ≤ 0 := by
    apply sum_nonpos
    intro i _
    by_cases hik : k = i
    · subst i
      simp
    · have hprod : x i * x k ≤ (x k) ^ 2 := by
        calc
          x i * x k ≤ |x i * x k| := le_abs_self _
          _ = |x i| * |x k| := abs_mul _ _
          _ ≤ |x k| * |x k| := mul_le_mul_of_nonneg_right (hk i) (abs_nonneg _)
          _ = (x k) ^ 2 := by rw [← pow_two, sq_abs]
      apply mul_nonpos_of_nonneg_of_nonpos (hoff k i hik)
      nlinarith
  have heq : ∑ i, A k i * ((x i - x k) * x k) = (r - 1) * (x k) ^ 2 := by
    calc
      _ = (∑ i, A k i * (x i - x k)) * x k := by
        rw [sum_mul]
        exact sum_congr rfl (fun i _ => (mul_assoc _ _ _).symm)
      _ = ((A *ᵥ x) k - x k) * x k := by rw [matrix_row_difference A hrow]
      _ = (r - 1) * (x k) ^ 2 := by
        rw [heig]
        change (r * x k - x k) * x k = _
        ring
  rw [heq] at hnonpos
  by_contra h
  exact (not_lt_of_ge hnonpos)
    (mul_pos (sub_pos.mpr (lt_of_not_ge h)) (sq_pos_of_ne_zero hkne))

/-- Distinct indices joined by a strictly positive matrix entry. -/
def MatrixPositiveEdge (A : Matrix ι ι ℝ) (i j : ι) : Prop := i ≠ j ∧ 0 < A i j

omit [DecidableEq ι] in
/-- At a maximal coordinate of a fixed vector, every positive edge leads to
another maximal coordinate. -/
theorem matrix_fixed_maximum_propagates (A : Matrix ι ι ℝ)
    (hoff : ∀ i j, i ≠ j → 0 ≤ A i j) (hrow : ∀ i, ∑ j, A i j = 1)
    (x : ι → ℝ) (hfix : A *ᵥ x = x) {i j : ι}
    (hmax : ∀ k, x k ≤ x i) (hij : MatrixPositiveEdge A i j) : x j = x i := by
  classical
  have hzero : ∑ k, A i k * (x k - x i) = 0 := by
    rw [← matrix_row_difference A hrow, hfix, sub_self]
  have hnonpos : ∀ k ∈ (univ : Finset ι), A i k * (x k - x i) ≤ 0 := by
    intro k _
    by_cases hik : i = k
    · subst k
      simp
    · exact mul_nonpos_of_nonneg_of_nonpos (hoff i k hik) (sub_nonpos.mpr (hmax k))
  have hjzero := (sum_eq_zero_iff_of_nonpos hnonpos).mp hzero j (mem_univ j)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hjzero).resolve_left hij.2.ne')

omit [DecidableEq ι] in
/-- Connectivity supplies the simplicity of the maximal eigenvalue. The
reachability predicate is an ordinary finite path in the positive-entry graph. -/
theorem matrix_fixed_eq_constant [Nonempty ι] (A : Matrix ι ι ℝ)
    (hoff : ∀ i j, i ≠ j → 0 ≤ A i j) (hrow : ∀ i, ∑ j, A i j = 1)
    (hconn : ∀ i j, Relation.ReflTransGen (MatrixPositiveEdge A) i j)
    (x : ι → ℝ) (hfix : A *ᵥ x = x) : ∃ c : ℝ, x = fun _ => c := by
  classical
  obtain ⟨k, hk⟩ := Finite.exists_max x
  refine ⟨x k, funext fun j => ?_⟩
  have hpath := hconn k j
  induction hpath with
  | refl => rfl
  | @tail a b hab hab' ih =>
      exact (matrix_fixed_maximum_propagates A hoff hrow x hfix
        (fun i => (hk i).trans_eq ih.symm) hab').trans ih

end VolumePolynomials

end
end MatrixMaximumPrinciple

@[expose] public section MatrixGraphFromHyperbolicity

/-!
# Connectivity from one positive direction

A symmetric matrix with nonnegative off-diagonal entries, a positive vector
whose image is positive, and the reverse Cauchy--Schwarz inequality has a
connected positive-entry graph. A disconnected component would give two
orthogonal vectors with strictly positive quadratic values. This permits the
diagonal Brunn--Minkowski case to supply connectivity without a separate
polytope face-graph theorem.
-/

noncomputable section
open Finset Matrix
open scoped BigOperators

namespace VolumePolynomials

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem matrix_positive_graph_connected_of_reverse_cauchy_schwarz
    (B : Matrix ι ι ℝ) (hsym : ∀ i j, B i j = B j i)
    (hoff : ∀ i j, i ≠ j → 0 ≤ B i j)
    (h : ι → ℝ) (hpos : ∀ i, 0 < h i) (himage : ∀ i, 0 < (B *ᵥ h) i)
    (hrev : ∀ x y : ι → ℝ, 0 ≤ dotProduct y (B *ᵥ y) →
      dotProduct x (B *ᵥ x) * dotProduct y (B *ᵥ y) ≤ dotProduct x (B *ᵥ y) ^ 2) :
    ∀ i j, Relation.ReflTransGen (MatrixPositiveEdge B) i j := by
  classical
  intro a b
  by_contra hab
  let S : Set ι := {i | Relation.ReflTransGen (MatrixPositiveEdge B) a i}
  have ha : a ∈ S := Relation.ReflTransGen.refl
  have hb : b ∉ S := hab
  have hcross : ∀ i ∈ S, ∀ j ∉ S, B i j = 0 := by
    intro i hi j hj
    have hij : i ≠ j := by rintro rfl; exact hj hi
    apply le_antisymm _ (hoff i j hij)
    by_contra hnot
    have hposij : 0 < B i j := lt_of_not_ge hnot
    exact hj (Relation.ReflTransGen.tail hi ⟨hij, hposij⟩)
  have hcross' : ∀ i ∉ S, ∀ j ∈ S, B i j = 0 := by
    intro i hi j hj
    rw [hsym i j]
    exact hcross j hj i hi
  let x : ι → ℝ := fun i => if i ∈ S then h i else 0
  let y : ι → ℝ := fun i => if i ∈ S then 0 else h i
  have hx : ∀ i, (B *ᵥ x) i = if i ∈ S then (B *ᵥ h) i else 0 := by
    intro i
    by_cases hi : i ∈ S
    · simp only [hi, ite_eq_left]
      apply sum_congr rfl
      intro j _
      by_cases hj : j ∈ S
      · simp only [x, hj, ite_eq_left]
      · simp only [x, hj, ite_false, mul_zero, hcross i hi j hj, zero_mul]
    · simp only [hi, ite_false]
      apply sum_eq_zero
      intro j _
      by_cases hj : j ∈ S
      · simp only [x, hj, ite_eq_left, hcross' i hi j hj, zero_mul]
      · simp only [x, hj, ite_false, mul_zero]
  have hy : ∀ i, (B *ᵥ y) i = if i ∈ S then 0 else (B *ᵥ h) i := by
    intro i
    by_cases hi : i ∈ S
    · simp only [hi, ite_eq_left]
      apply sum_eq_zero
      intro j _
      by_cases hj : j ∈ S
      · simp only [y, hj, ite_eq_left, mul_zero]
      · simp only [y, hj, ite_false, hcross i hi j hj, zero_mul]
    · simp only [hi, ite_false]
      apply sum_congr rfl
      intro j _
      by_cases hj : j ∈ S
      · simp only [y, hj, ite_eq_left, mul_zero, hcross' i hi j hj, zero_mul]
      · simp only [y, hj, ite_false]
  have hxx : 0 < dotProduct x (B *ᵥ x) := by
    have hn : ∀ i ∈ (univ : Finset ι), 0 ≤ x i * (B *ᵥ x) i := by
      intro i _
      rw [hx]
      by_cases hi : i ∈ S
      · simpa only [x, hi, ite_eq_left, ite_true] using (mul_pos (hpos i) (himage i)).le
      · simp only [x, hi, ite_false, mul_zero, le_refl]
    exact (sum_pos_iff_of_nonneg hn).mpr ⟨a, mem_univ a, by
      simpa only [x, ha, ite_eq_left, ite_true, hx] using mul_pos (hpos a) (himage a)⟩
  have hyy : 0 < dotProduct y (B *ᵥ y) := by
    have hn : ∀ i ∈ (univ : Finset ι), 0 ≤ y i * (B *ᵥ y) i := by
      intro i _
      rw [hy]
      by_cases hi : i ∈ S
      · simp only [y, hi, ite_eq_left, mul_zero, le_refl]
      · simpa only [y, hi, ite_eq_right, ite_false] using (mul_pos (hpos i) (himage i)).le
    exact (sum_pos_iff_of_nonneg hn).mpr ⟨b, mem_univ b, by
      simpa only [y, hb, ite_eq_right, ite_false, hy] using mul_pos (hpos b) (himage b)⟩
  have hxy : dotProduct x (B *ᵥ y) = 0 := by
    apply sum_eq_zero
    intro i _
    rw [hy]
    by_cases hi : i ∈ S <;> simp only [x, hi, ite_eq_left, ite_false, zero_mul, mul_zero]
  have he := hrev x y hyy.le
  rw [hxy, zero_pow (by decide : 2 ≠ 0)] at he
  exact (not_le_of_gt (mul_pos hxx hyy)) he

omit [Fintype ι] [DecidableEq ι] in
/-- A positive lower comparison on off-diagonal entries transfers every
positive path. Only this direction of comparison is required. -/
theorem matrix_positive_graph_connected_of_dominates
    (A B : Matrix ι ι ℝ) {c : ℝ} (hc : 0 < c)
    (hdom : ∀ i j, i ≠ j → c * B i j ≤ A i j)
    (hconn : ∀ i j, Relation.ReflTransGen (MatrixPositiveEdge B) i j) :
    ∀ i j, Relation.ReflTransGen (MatrixPositiveEdge A) i j := by
  intro i j
  exact Relation.ReflTransGen.mono
    (fun a b hab => ⟨hab.1, (mul_pos hc hab.2).trans_le (hdom a b hab.1)⟩) i j (hconn i j)

end VolumePolynomials

end
end MatrixGraphFromHyperbolicity

@[expose] public section MixedSupportConnectivity

/-! # Connectivity of the genuine mixed-support operator

Every cone background contains a positive scalar multiple of the reference
in the Minkowski sense. Expanding the actual multilinear extension gives a
positive lower comparison with the diagonal-background matrix. The latter
has positive image on the reference heights, and Brunn--Minkowski supplies
its one-positive-direction inequality. Thus the positive-entry graph is
connected without a separately assumed facet-adjacency theorem.
-/

noncomputable section
open Set MeasureTheory Module Matrix LinearMap
open scoped Pointwise BigOperators

namespace VolumePolynomials.PolyhedralSupport

open PolytopeGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  {m n : ℕ}

omit [Nontrivial E] in
theorem facetFrameFactor_pos (l : E →L[ℝ] ℝ) (v : E) (hv : l v = 1) :
    0 < facetFrameFactor l v hv := by
  let : MeasureSpace (LinearMap.ker l.toLinearMap) := ⟨kernelMeasure l⟩
  let : Measure.IsAddHaarMeasure (volume : Measure (LinearMap.ker l.toLinearMap)) :=
    kernelMeasure_isAddHaarMeasure l
  change 0 < (LinearFrame.volumeFactor (LinearFrame.continuousEquiv l v hv) : ℝ)
  exact_mod_cast LinearFrame.volumeFactor_pos (LinearFrame.continuousEquiv l v hv)

theorem diagonal_mixedSupportMatrix_image_pos
    (l : Fin m → E →L[ℝ] ℝ) (h₀ : Fin m → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (hf : StrictFacets l h₀) (hn : ∀ i, l i ≠ 0)
    (hray : ∀ i j {c : ℝ}, 0 < c → l i = c • l j → i = j)
    (hdim : finrank ℝ E = n + 2)
    (v : Fin m → E) (hv : ∀ i, l i (v i) = 1) (i : Fin m) :
    0 < (mixedSupportMatrix volume l h₀ hg hp hc
      (fun _ : Fin n => bodyAtHeight l h₀ hp hc h₀) *ᵥ h₀) i := by
  have href : h₀ ∈ typeCone l h₀ hp hc := mem_typeRegion_self l h₀ hg hp
  have hkdim : finrank ℝ (LinearMap.ker (l i).toLinearMap) = n + 1 := by
    have he := LinearFrame.finrank_kernel_add_one (l i) (v i) (hv i)
    rw [hdim] at he
    omega
  let Q := kernelBody (bodyAtHeight l h₀ hp hc h₀) (l i) (v i) (hv i)
  have hQint : (interior (Q : Set (LinearMap.ker (l i).toLinearMap))).Nonempty :=
    kernelBody_bodyAtHeight_interior_nonempty l h₀ hg hp hc hf href i (v i) (hv i)
  have hQpos : 0 < (kernelMeasure (l i)).real (Q : Set _) := by
    exact ENNReal.toReal_pos
      (Measure.measure_pos_of_nonempty_interior (kernelMeasure (l i)) hQint).ne'
      (Q.isCompact.measure_ne_top (μ := kernelMeasure (l i)))
  have hlow : 0 < facetMixedValue l h₀ hp hc (fun _ : Fin n => h₀) h₀ i (v i) (hv i) := by
    unfold facetMixedValue
    rw [MultilinearDiagonal.cons_const, mixedVolume_diagonal (kernelMeasure (l i)) hkdim]
    exact hQpos
  have he := mixedSupportForm_coordinate_facet l h₀ hg hp hc hf hn hray
    (fun _ : Fin n => h₀) (fun _ => href) v hv i href
  have hprod : 0 < facetFrameFactor (l i) (v i) (hv i) *
      facetMixedValue l h₀ hp hc (fun _ : Fin n => h₀) h₀ i (v i) (hv i) :=
    mul_pos (facetFrameFactor_pos (l i) (v i) (hv i)) hlow
  rw [← he, mixedSupportForm_eq_dotProduct, single_one_dotProduct] at hprod
  exact (mul_pos_iff_of_pos_left (by positivity : (0 : ℝ) < ((n + 2 : ℕ) : ℝ))).mp hprod

theorem exists_positive_mixedSupportMatrix_domination
    (l : Fin m → E →L[ℝ] ℝ) (h₀ : Fin m → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (hf : StrictFacets l h₀) (hn : ∀ i, l i ≠ 0)
    (hray : ∀ i j {c : ℝ}, 0 < c → l i = c • l j → i = j)
    (hdim : finrank ℝ E = n + 2)
    (H : Fin n → Fin m → ℝ) (hH : ∀ j, H j ∈ typeCone l h₀ hp hc)
    (v : Fin m → E) (hv : ∀ i, l i (v i) = 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ i j, i ≠ j →
      c * mixedSupportMatrix volume l h₀ hg hp hc
        (fun _ : Fin n => bodyAtHeight l h₀ hp hc h₀) i j ≤
      mixedSupportMatrix volume l h₀ hg hp hc (coneTuple l h₀ hp hc H) i j := by
  let C := typeCone l h₀ hp hc
  have href : h₀ ∈ C := mem_typeRegion_self l h₀ hg hp
  obtain ⟨ε, hε, hG⟩ := OpenConeExtension.exists_pos_sub_all C
    (typeCone_isOpen l h₀ hp hc) H hH h₀
  let G : Fin n → Fin m → ℝ := fun k => H k - ε • h₀
  have hscale : ε • h₀ ∈ C := C.smul_mem hε href
  refine ⟨ε ^ n, pow_pos hε n, ?_⟩
  intro i j hij
  let F := ((supportMultilinearVolume volume l h₀ hg hp hc (n + 2)).curryLeft
    (Pi.single i 1)).curryLeft (Pi.single j 1)
  have hF (L : Fin n → Fin m → ℝ) (hL : ∀ k, L k ∈ C) :
      F L = mixedSupportMatrix volume l h₀ hg hp hc (coneTuple l h₀ hp hc L) i j := by
    exact congrArg (fun B : LinearMap.BilinForm ℝ (Fin m → ℝ) => B (Pi.single i 1) (Pi.single j 1))
      (supportMultilinearVolume_firstTwoForm volume l h₀ hg hp hc L hL)
  have hFnonneg (L : Fin n → Fin m → ℝ) (hL : ∀ k, L k ∈ C) : 0 ≤ F L := by
    rw [hF L hL]
    exact mixedSupportMatrix_offdiag_nonnegative l h₀ hg hp hc hf hn hray
      L hL hdim v hv i j hij
  have hdecomp : H = (fun _ : Fin n => ε • h₀) + G := by
    funext k
    change H k = ε • h₀ + (H k - ε • h₀)
    abel
  have hterm (s : Finset (Fin n)) :
      0 ≤ F (s.piecewise (fun _ => ε • h₀) G) := by
    apply hFnonneg
    intro k
    by_cases hk : k ∈ s
    · simpa only [Finset.piecewise, hk, ite_true] using hscale
    · simpa only [Finset.piecewise, hk, ite_false, G] using hG k
  have hsingle : F (fun _ : Fin n => ε • h₀) ≤ F H := by
    rw [hdecomp, F.map_add_univ]
    have h := Finset.single_le_sum (s := Finset.univ)
      (f := fun s : Finset (Fin n) => F (s.piecewise (fun _ => ε • h₀) G))
      (fun s _ => hterm s) (Finset.mem_univ (Finset.univ : Finset (Fin n)))
    simpa only [Finset.piecewise_univ] using h
  have hhom : F (fun _ : Fin n => ε • h₀) = ε ^ n * F (fun _ => h₀) := by
    simpa only [RingHom.id_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] using
      F.map_smul_univ (fun _ : Fin n => ε) (fun _ => h₀)
  rw [hhom, hF H hH, hF (fun _ => h₀) (fun _ => href)] at hsingle
  exact hsingle

/-- Positive-entry connectivity for the actual mixed-support matrix, with
every geometric and Brunn--Minkowski input discharged. -/
theorem mixedSupportMatrix_positive_graph_connected
    (l : Fin m → E →L[ℝ] ℝ) (h₀ : Fin m → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (hf : StrictFacets l h₀) (hn : ∀ i, l i ≠ 0)
    (hray : ∀ i j {c : ℝ}, 0 < c → l i = c • l j → i = j)
    (hdim : finrank ℝ E = n + 2)
    (H : Fin n → Fin m → ℝ) (hH : ∀ j, H j ∈ typeCone l h₀ hp hc)
    (v : Fin m → E) (hv : ∀ i, l i (v i) = 1) :
    ∀ i j, Relation.ReflTransGen
      (MatrixPositiveEdge (mixedSupportMatrix volume l h₀ hg hp hc
        (coneTuple l h₀ hp hc H))) i j := by
  let B := mixedSupportMatrix volume l h₀ hg hp hc
    (fun _ : Fin n => bodyAtHeight l h₀ hp hc h₀)
  have href : h₀ ∈ typeCone l h₀ hp hc := mem_typeRegion_self l h₀ hg hp
  have hconn : ∀ i j, Relation.ReflTransGen (MatrixPositiveEdge B) i j := by
    apply matrix_positive_graph_connected_of_reverse_cauchy_schwarz B
      (mixedSupportMatrix_symmetric volume l h₀ hg hp hc _)
      (mixedSupportMatrix_offdiag_nonnegative l h₀ hg hp hc hf hn hray
        (fun _ : Fin n => h₀) (fun _ => href) hdim v hv) h₀ hp
      (diagonal_mixedSupportMatrix_image_pos l h₀ hg hp hc hf hn hray hdim v hv)
    intro x y hy
    have hy' : 0 ≤ mixedSupportForm volume l h₀ hg hp hc
        (fun _ : Fin n => bodyAtHeight l h₀ hp hc h₀) y y := by
      simpa only [mixedSupportForm_eq_dotProduct] using hy
    have he := diagonal_mixedSupportForm_reverse_cauchy_schwarz
      volume l h₀ hg hp hc hdim x y hy'
    simpa only [mixedSupportForm_eq_dotProduct] using he
  obtain ⟨c, hcpos, hdom⟩ := exists_positive_mixedSupportMatrix_domination
    l h₀ hg hp hc hf hn hray hdim H hH v hv
  exact matrix_positive_graph_connected_of_dominates _ B hcpos hdom hconn

end VolumePolynomials.PolyhedralSupport

end
end MixedSupportConnectivity

@[expose] public section FacetMixedForms

/-! # Actual lower-dimensional mixed forms in fixed facet coordinates

Each kernel facet map is Minkowski additive on the genuine upper support
cone. Its actual mixed volumes therefore have finite multilinear extensions
on the same real height space. Their positivity and symmetry are proved
from the genuine kernel bodies; no lower-dimensional inequality is assumed
in these constructions.
-/

noncomputable section
open Set MeasureTheory Module LinearMap
open scoped Pointwise BigOperators

namespace VolumePolynomials.PolyhedralSupport

open PolytopeGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  {m : ℕ}

/-- Mixed volume of the translated facet bodies in the kernel of their common normal. -/
def facetHeightValue
    (l : Fin m → E →L[ℝ] ℝ) (h₀ : Fin m → ℝ)
    (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (i : Fin m) (v : E) (hv : l i v = 1) {n : ℕ}
    (H : Fin n → Fin m → ℝ) : ℝ :=
  mixedVolume (kernelMeasure (l i))
    (fun j => kernelBody (bodyAtHeight l h₀ hp hc (H j)) (l i) v hv)

omit [Nontrivial E] [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure
  (volume : Measure E)] in
theorem facetBody_tuple_update
    (l : Fin m → E →L[ℝ] ℝ) (h₀ : Fin m → ℝ)
    (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (i : Fin m) (v : E) (hv : l i v = 1) {n : ℕ}
    (H : Fin n → Fin m → ℝ) (j : Fin n) (a : Fin m → ℝ) :
    (fun k => kernelBody (bodyAtHeight l h₀ hp hc (Function.update H j a k)) (l i) v hv) =
      Function.update (fun k => kernelBody (bodyAtHeight l h₀ hp hc (H k)) (l i) v hv) j
        (kernelBody (bodyAtHeight l h₀ hp hc a) (l i) v hv) := by
  funext k
  by_cases hkj : k = j <;> simp [hkj]

omit [Nontrivial E] [Measure.IsAddHaarMeasure (volume : Measure E)] in
theorem facetHeightValue_isMultilinearOnCone
    (l : Fin m → E →L[ℝ] ℝ) (h₀ : Fin m → ℝ)
    (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (i : Fin m) (v : E) (hv : l i v = 1) (n : ℕ) :
    OpenConeModuleExtension.IsMultilinearOnCone (typeCone l h₀ hp hc)
      (facetHeightValue l h₀ hp hc i v hv (n := n)) where
  add H hH j a ha b hb := by
    simp only [facetHeightValue, facetBody_tuple_update]
    rw [bodyAtHeight_add l h₀ hp hc ha hb, kernelBody_add, mixedVolume_add]
  smul H hH j r hr a ha := by
    simp only [facetHeightValue, facetBody_tuple_update]
    rw [bodyAtHeight_smul l h₀ hp hc ha hr, kernelBody_smul _ _ _ _ hr,
      mixedVolume_smul (kernelMeasure (l i)) _ _ _ hr.le]
    rfl

/-- Multilinear extension of the facet volume from the open type cone to all height vectors. -/
def facetMultilinearVolume
    (l : Fin m → E →L[ℝ] ℝ) (h₀ : Fin m → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (i : Fin m) (v : E) (hv : l i v = 1) (n : ℕ) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin n => Fin m → ℝ) ℝ :=
  OpenConeModuleExtension.multilinearExtension (typeCone l h₀ hp hc)
    (typeCone_isOpen l h₀ hp hc) (typeCone_nonempty l h₀ hg hp hc)
    (facetHeightValue l h₀ hp hc i v hv)
    (facetHeightValue_isMultilinearOnCone l h₀ hp hc i v hv n)

omit [Nontrivial E] [Measure.IsAddHaarMeasure (volume : Measure E)] in
theorem facetMultilinearVolume_eq
    (l : Fin m → E →L[ℝ] ℝ) (h₀ : Fin m → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (i : Fin m) (v : E) (hv : l i v = 1) {n : ℕ}
    (H : Fin n → Fin m → ℝ) (hH : ∀ j, H j ∈ typeCone l h₀ hp hc) :
    facetMultilinearVolume l h₀ hg hp hc i v hv n H =
      mixedVolume (kernelMeasure (l i))
        (fun j => kernelBody (bodyAtHeight l h₀ hp hc (H j)) (l i) v hv) :=
  OpenConeModuleExtension.multilinearExtension_eq _ _ _ _ _ H hH

omit [Nontrivial E] [Measure.IsAddHaarMeasure (volume : Measure E)] in
theorem facetMultilinearVolume_nonnegative
    (l : Fin m → E →L[ℝ] ℝ) (h₀ : Fin m → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (i : Fin m) (v : E) (hv : l i v = 1) {n : ℕ}
    (H : Fin n → Fin m → ℝ) (hH : ∀ j, H j ∈ typeCone l h₀ hp hc) :
    0 ≤ facetMultilinearVolume l h₀ hg hp hc i v hv n H := by
  rw [facetMultilinearVolume_eq l h₀ hg hp hc i v hv H hH]
  exact mixedVolume_nonnegative _ _

omit [Nontrivial E] [Measure.IsAddHaarMeasure (volume : Measure E)] in
theorem facetMultilinearVolume_positive
    (l : Fin m → E →L[ℝ] ℝ) (h₀ : Fin m → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (hf : StrictFacets l h₀)
    (i : Fin m) (v : E) (hv : l i v = 1) {n : ℕ}
    (hdim : finrank ℝ E = n + 1)
    (H : Fin n → Fin m → ℝ) (hH : ∀ j, H j ∈ typeCone l h₀ hp hc) :
    0 < facetMultilinearVolume l h₀ hg hp hc i v hv n H := by
  have href : h₀ ∈ typeCone l h₀ hp hc := mem_typeRegion_self l h₀ hg hp
  have hkdim : finrank ℝ (LinearMap.ker (l i).toLinearMap) = n := by
    have he := LinearFrame.finrank_kernel_add_one (l i) v hv
    rw [hdim] at he
    omega
  apply OpenConeModuleExtension.positive_of_nonnegative_on_cone
    (typeCone l h₀ hp hc) (typeCone_isOpen l h₀ hp hc)
    (facetMultilinearVolume l h₀ hg hp hc i v hv n)
    (facetMultilinearVolume_nonnegative l h₀ hg hp hc i v hv) href _ H hH
  rw [facetMultilinearVolume_eq l h₀ hg hp hc i v hv _ (fun _ => href),
    mixedVolume_diagonal (kernelMeasure (l i)) hkdim]
  let Q := kernelBody (bodyAtHeight l h₀ hp hc h₀) (l i) v hv
  have hQint : (interior (Q : Set (LinearMap.ker (l i).toLinearMap))).Nonempty :=
    kernelBody_bodyAtHeight_interior_nonempty l h₀ hg hp hc hf href i v hv
  exact ENNReal.toReal_pos
    (Measure.measure_pos_of_nonempty_interior (kernelMeasure (l i)) hQint).ne'
    (Q.isCompact.measure_ne_top (μ := kernelMeasure (l i)))

omit [Nontrivial E] [Measure.IsAddHaarMeasure (volume : Measure E)] in
theorem facetMultilinearVolume_reindex
    (l : Fin m → E →L[ℝ] ℝ) (h₀ : Fin m → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (i : Fin m) (v : E) (hv : l i v = 1) {n : ℕ}
    (H : Fin n → Fin m → ℝ) (e : Equiv.Perm (Fin n)) :
    facetMultilinearVolume l h₀ hg hp hc i v hv n (fun j => H (e j)) =
      facetMultilinearVolume l h₀ hg hp hc i v hv n H := by
  let F := facetMultilinearVolume l h₀ hg hp hc i v hv n
  have he : F.domDomCongr e = F := by
    apply OpenConeModuleExtension.multilinearMap_ext_of_eq_on_cone
      (typeCone l h₀ hp hc) (typeCone_isOpen l h₀ hp hc)
      (typeCone_nonempty l h₀ hg hp hc)
    intro x hx
    change facetMultilinearVolume l h₀ hg hp hc i v hv n (fun j => x (e j)) = _
    rw [facetMultilinearVolume_eq l h₀ hg hp hc i v hv _ (fun j => hx (e j)),
      facetMultilinearVolume_eq l h₀ hg hp hc i v hv _ hx]
    exact mixedVolume_reindex (kernelMeasure (l i))
      (fun j : Fin n => kernelBody (bodyAtHeight l h₀ hp hc (x j)) (l i) v hv) e
  exact congrArg (fun G : MultilinearMap (RingHom.id ℝ) (fun _ : Fin n => Fin m → ℝ) ℝ => G H) he

/-- Bilinear form obtained by varying two height arguments and fixing the others. -/
def facetMixedForm
    (l : Fin m → E →L[ℝ] ℝ) (h₀ : Fin m → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (i : Fin m) (v : E) (hv : l i v = 1) {n : ℕ}
    (H : Fin n → Fin m → ℝ) : LinearMap.BilinForm ℝ (Fin m → ℝ) :=
  firstTwoForm (facetMultilinearVolume l h₀ hg hp hc i v hv (n + 2)) H

omit [Nontrivial E] [Measure.IsAddHaarMeasure (volume : Measure E)] in
theorem facetMixedForm_eq
    (l : Fin m → E →L[ℝ] ℝ) (h₀ : Fin m → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (i : Fin m) (v : E) (hv : l i v = 1) {n : ℕ}
    (H : Fin n → Fin m → ℝ) (hH : ∀ j, H j ∈ typeCone l h₀ hp hc)
    {x y : Fin m → ℝ} (hx : x ∈ typeCone l h₀ hp hc) (hy : y ∈ typeCone l h₀ hp hc) :
    facetMixedForm l h₀ hg hp hc i v hv H x y =
      mixedVolume (kernelMeasure (l i))
        (Fin.cons (kernelBody (bodyAtHeight l h₀ hp hc x) (l i) v hv)
          (Fin.cons (kernelBody (bodyAtHeight l h₀ hp hc y) (l i) v hv)
            (fun j => kernelBody (bodyAtHeight l h₀ hp hc (H j)) (l i) v hv))) := by
  change facetMultilinearVolume l h₀ hg hp hc i v hv _ (Fin.cons x (Fin.cons y H)) = _
  rw [facetMultilinearVolume_eq l h₀ hg hp hc i v hv _
    (fun j => Fin.cases hx (fun k => Fin.cases hy hH k) j)]
  apply congrArg (mixedVolume (kernelMeasure (l i)))
  funext j
  exact Fin.cases rfl (fun k => Fin.cases rfl (fun _ => rfl) k) j

omit [Nontrivial E] [Measure.IsAddHaarMeasure (volume : Measure E)] in
theorem facetMixedForm_symmetric
    (l : Fin m → E →L[ℝ] ℝ) (h₀ : Fin m → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (i : Fin m) (v : E) (hv : l i v = 1) {n : ℕ}
    (H : Fin n → Fin m → ℝ) (x y : Fin m → ℝ) :
    facetMixedForm l h₀ hg hp hc i v hv H x y =
      facetMixedForm l h₀ hg hp hc i v hv H y x := by
  have he := facetMultilinearVolume_reindex l h₀ hg hp hc i v hv
    (Fin.cons x (Fin.cons y H)) (Equiv.swap (0 : Fin (n + 2)) 1)
  change facetMultilinearVolume l h₀ hg hp hc i v hv _
    ((Matrix.vecCons x (Matrix.vecCons y H)) ∘ Equiv.swap 0 1) = _ at he
  rw [Matrix.cons_cons_comp_swap_zero_one] at he
  exact he.symm

omit [Nontrivial E] [Measure.IsAddHaarMeasure (volume : Measure E)] in
theorem facetMixedForm_positive
    (l : Fin m → E →L[ℝ] ℝ) (h₀ : Fin m → ℝ)
    (hg : Generic l h₀) (hp : ∀ i, 0 < h₀ i) (hc : IsCompact (body l h₀))
    (hf : StrictFacets l h₀)
    (i : Fin m) (v : E) (hv : l i v = 1) {n : ℕ}
    (hdim : finrank ℝ E = n + 3)
    (H : Fin n → Fin m → ℝ) (hH : ∀ j, H j ∈ typeCone l h₀ hp hc)
    {x y : Fin m → ℝ} (hx : x ∈ typeCone l h₀ hp hc) (hy : y ∈ typeCone l h₀ hp hc) :
    0 < facetMixedForm l h₀ hg hp hc i v hv H x y :=
  facetMultilinearVolume_positive l h₀ hg hp hc hf i v hv hdim
    (Fin.cons x (Fin.cons y H)) (fun j => Fin.cases hx (fun k => Fin.cases hy hH k) j)

end VolumePolynomials.PolyhedralSupport

end
end FacetMixedForms

end Papers.HeineShephard
