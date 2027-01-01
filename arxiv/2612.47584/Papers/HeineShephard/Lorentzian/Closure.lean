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

public import PaperLib.Combinatorics.MatroidHodge.LorentzianLogConcave
public import Papers.HeineShephard.Lorentzian.Signature
public import Papers.HeineShephard.VolumePolynomial.MainSemialgebraicity

/-!
# Every volume polynomial is Lorentzian

Thickening by an arbitrarily small cube gives full support. To pass to the
limit we use the Brändén–Huh equivalence with strong log-concavity in
PaperLib. For each nonzero limiting derivative, its positive values on the
open orthant allow taking logarithms in the limit.
-/

@[expose] public section
noncomputable section

namespace Papers.HeineShephard.Lorentzian

open MeasureTheory MvPolynomial VolumePolynomials Filter Topology

variable {n d : ℕ}

/-- The degree-d Lorentzian cone in ordinary coefficient coordinates. -/
def locus (n d : ℕ) : Set (Coefficients n d) :=
  {c | (coefficientPolynomial c).IsLorentzian d}

private theorem derivative_nonneg {c : Coefficients n d} (hc : ∀ a, 0 ≤ c a)
    (α m : Fin n →₀ ℕ) : 0 ≤ (iterPDeriv α (coefficientPolynomial c)).coeff m := by
  simp only [coefficientPolynomial, map_sum, coeff_sum, iterPDeriv_monomial, coeff_monomial]
  refine Finset.sum_nonneg fun i _ => ?_
  split
  · exact mul_nonneg (hc i) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
  · exact le_rfl

private theorem continuous_derivative_eval (α : Fin n →₀ ℕ) (x : Fin n → ℝ) :
    Continuous fun c : Coefficients n d => eval x (iterPDeriv α (coefficientPolynomial c)) := by
  simp only [coefficientPolynomial, map_sum, iterPDeriv_monomial, eval_monomial]
  fun_prop

theorem limit {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → Coefficients n d}
    {c : Coefficients n d} (hc : Tendsto f l (𝓝 c)) (hf : ∀ᶠ i in l, f i ∈ locus n d) :
    c ∈ locus n d := by
  have hn (a) : 0 ≤ c a := by
    refine ge_of_tendsto ((continuous_apply a).continuousAt.tendsto.comp hc) ?_
    filter_upwards [hf] with i hi
    have hu : (coefficientPolynomial (f i)).IsLorentzian d := hi
    exact (hu.coeff_nonneg (exponent a)).trans_eq (coefficientPolynomial_coeff _ _)
  apply (isLorentzian_iff_isStronglyLogConcave (coefficientPolynomial_homogeneous c)).mpr
  refine ⟨polynomialNonnegativeCoefficients_coefficientPolynomial hn, fun α => ?_⟩
  by_cases hz : iterPDeriv α (coefficientPolynomial c) = 0
  · exact Or.inl hz
  let S := Set.pi Set.univ fun _ : Fin n => Set.Ioi (0 : ℝ)
  let g (v : Coefficients n d) (x : Fin n → ℝ) :=
    Real.log (eval x (iterPDeriv α (coefficientPolynomial v)))
  have ht (x) (hx : x ∈ S) : Tendsto (fun i => g (f i) x) l (𝓝 (g c x)) :=
    (((continuous_derivative_eval α x).continuousAt.tendsto.comp hc)).log
      (eval_pos_of_ne_zero (derivative_nonneg hn α) hz (fun i => hx i (Set.mem_univ _))).ne'
  have hs : Convex ℝ S := convex_pi fun _ _ => convex_Ioi 0
  refine Or.inr ⟨hs, fun x hx y hy a b ha hb hab => ?_⟩
  refine le_of_tendsto_of_tendsto (((ht x hx).const_smul a).add ((ht y hy).const_smul b))
    (ht _ (hs hx hy ha hb hab)) ?_
  filter_upwards [hf] with i hi
  have hu : (coefficientPolynomial (f i)).IsLorentzian d := hi
  rcases hu.isStronglyLogConcave.2 α with h | h
  · simp [g, h]
  · exact h.2 hx hy ha hb hab

theorem closed (n d : ℕ) : IsClosed (locus n d) := by
  rw [isClosed_iff_clusterPt]
  intro c hc
  have : NeBot (𝓝[locus n d] c) := hc
  exact limit (f := id) (l := 𝓝[locus n d] c) nhdsWithin_le_nhds self_mem_nhdsWithin

private theorem thickened_mem (K : Fin n → Body (d + 1)) {r : ℝ} (hr : 0 < r) :
    coefficientMap (fun i => BinaryMixed.thickened r (K i)) ∈ locus n (d + 1) := by
  let L := fun i => BinaryMixed.thickened r (K i)
  have hc := coefficientMap_realizes L
  have hp (a : MultiIndex n (d + 1)) : 0 < coefficientMap L a := by
    have hw : CoeffSpace.repetitions a ∈ CoeffSpace.words a :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, CoeffSpace.multiplicity_repetitions a⟩
    rw [realizes_word (by omega) hc a hw]
    apply mul_pos (by positivity)
    choose p h using fun i => (K (CoeffSpace.repetitions a i)).nonempty
    let B : Body (d + 1) := r • unitCube (d + 1)
    have hB : 0 < volume.real (B : Set (Space (d + 1))) := by
      change 0 < bodyVolume (r • unitCube (d + 1))
      rw [bodyVolume_smul _ hr.le, bodyVolume_unitCube, mul_one]
      exact pow_pos hr _
    apply mixedVolume_pos_of_common_body volume (by simp [Space]) _ B hB p
    rintro i x ⟨u, hu, v, hv, rfl⟩
    exact ⟨u, (show u = p i from hu).symm ▸ h i, v, hv, rfl⟩
  refine ⟨quadratic_derivatives hc, ?_⟩
  have hs : ((coefficientPolynomial (coefficientMap L)).support : Set (Fin n →₀ ℕ)) =
      {a | a.degree = d + 1} := by
    ext a
    rw [Finset.mem_coe, mem_support_iff, Set.mem_ofPred_eq]
    constructor
    · exact fun h => of_not_not fun hne =>
        h ((coefficientPolynomial_homogeneous _).coeff_eq_zero hne)
    · intro he
      rw [← exponent_multiIndexOfDegree a he, coefficientPolynomial_coeff]
      exact (hp _).ne'
  rw [hs]
  exact isMConvex_degree_eq _

/-- Brändén and Huh, Theorem 4.1, for the arrays in (1.1), including zero
polynomials and lower-dimensional summands. -/
theorem volume_subset (n d : ℕ) (hd : 0 < d) : VolumeLocus n d ⊆ locus n d := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rintro c ⟨K, hc⟩
  rw [hc.eq_coefficientMap]
  let f (r : ℝ) := coefficientMap (fun i => BinaryMixed.thickened r (K i))
  have hf : Continuous f := by
    apply (continuous_coefficientMap _ _).comp'
    unfold BinaryMixed.thickened
    fun_prop
  have he : f 0 = coefficientMap K := by simp [f, BinaryMixed.thickened]
  exact limit ((hf.tendsto' 0 _ he).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    (eventually_mem_nhdsWithin.mono fun _ hr => thickened_mem K hr)

end Papers.HeineShephard.Lorentzian

end
end
