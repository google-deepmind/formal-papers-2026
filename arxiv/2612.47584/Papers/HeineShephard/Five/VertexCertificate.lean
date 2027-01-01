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

public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.Topology.MetricSpace.Thickening
public import Papers.HeineShephard.Five.MatrixBound

/-!
# Finite positivity certificates from §5.4

For each monomial take one projection for each occurrence of a variable,
and enough copies of the coordinate sum to fill out the degree. Average
the resulting multilinear form over permutations of its arguments.
Rational inputs give rational answers. The vertex test allows repeated
vertices, even when all its arguments coincide.
-/

@[expose] public section
noncomputable section

namespace Papers.HeineShephard.Comparison

open Set Finset Filter MvPolynomial Approximation VolumePolynomials
open scoped Topology

variable {ι : Type} [Fintype ι] {k : ℕ}

/-- A real multilinear form of degree `k` on coefficient vectors. -/
abbrev PolarForm (ι : Type) (k : ℕ) := (Fin k → ι → ℝ) →ₘₗ[ℝ] ℝ

/-- Symmetric homogeneous polarization of a polynomial on the simplex. -/
structure Polarizes (p : MvPolynomial ι ℚ) (F : PolarForm ι k) : Prop where
  continuous : Continuous F
  symmetric : ∀ (σ : Equiv.Perm (Fin k)) x, F (x ∘ σ) = F x
  diagonal : ∀ x : ι → ℝ, (∑ i, x i) = 1 →
    F (fun _ => x) = eval₂ (algebraMap ℚ ℝ) x p
  rational : ∀ x : Fin k → ι → ℝ, (∀ j i, x j i ∈ rationalScalars) → F x ∈ rationalScalars

private theorem product_form (m : ι →₀ ℕ) (hm : (∑ i, m i) ≤ k) :
    ∃ F : PolarForm ι k, Continuous F ∧
      (∀ x : ι → ℝ, (∑ i, x i) = 1 → F (fun _ => x) = ∏ i, x i ^ m i) ∧
      ∀ x, (∀ j i, x j i ∈ rationalScalars) → F x ∈ rationalScalars := by
  let J := (Σ i, Fin (m i)) ⊕ Fin (k - ∑ i, m i)
  let e : J ≃ Fin k := Fintype.equivFinOfCardEq
    (by simp [J, Fintype.card_sigma, Nat.add_sub_of_le hm])
  let L : J → (ι → ℝ) →ₗ[ℝ] ℝ := Sum.elim (fun a => LinearMap.proj a.1)
    (fun _ => ∑ i, LinearMap.proj i)
  let F : PolarForm ι k :=
    (MultilinearMap.mkPiAlgebra ℝ (Fin k) ℝ).compLinearMap (fun j => L (e.symm j))
  have he (x : Fin k → ι → ℝ) : F x = ∏ j : J, L j (x (e j)) := by
    change (∏ j : Fin k, L (e.symm j) (x j)) = _
    rw [← Equiv.prod_comp e]
    simp
  refine ⟨F, ?_, ?_, ?_⟩
  · simp_rw [show (F : (Fin k → ι → ℝ) → ℝ) =
      fun x => ∏ j : J, L j (x (e j)) from funext he]
    exact continuous_finsetProd _ fun j _ =>
      (L j).continuous_of_finiteDimensional.comp (continuous_apply _)
  · intro x hx
    rw [he, Fintype.prod_sum_type, Fintype.prod_sigma]
    simp [L, hx]
  · intro x hx
    rw [he]
    apply rationalScalars.prod_mem
    intro j _
    cases j with
    | inl a => exact hx _ _
    | inr b =>
      change (∑ i, LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ) (x (e (.inr b))) ∈ rationalScalars
      rw [LinearMap.sum_apply]
      exact rationalScalars.sum_mem fun i _ => hx _ i

/-- Every polynomial over ℚ admits a polarization of any sufficiently high
degree. A positive degree can be used also for constant polynomials. -/
theorem exists_polarization (p : MvPolynomial ι ℚ) (hk : p.totalDegree ≤ k) :
    ∃ F : PolarForm ι k, Polarizes p F := by
  classical
  have hdeg (m : p.support) : (∑ i, m.val i) ≤ k := by
    have hh := (le_totalDegree m.property).trans hk
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hh
  choose L hL hdiag hrat using fun m : p.support => product_form m.val (hdeg m)
  let a (m : p.support) := algebraMap ℚ ℝ (p.coeff m.val)
  let G : PolarForm ι k := ∑ m : p.support, a m • L m
  have hg (x) : G x = ∑ m : p.support, a m * L m x := by
    simp only [G, _root_.sum_apply, _root_.smul_apply, smul_eq_mul]
  have hgdiag (x : ι → ℝ) (hx : (∑ i, x i) = 1) :
      G (fun _ => x) = eval₂ (algebraMap ℚ ℝ) x p := by
    rw [hg]
    conv_rhs => rw [p.as_sum, eval₂_sum, ← Finset.sum_attach]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), hdiag m x hx]
  have hgcont : Continuous G := by
    rw [show (G : (Fin k → ι → ℝ) → ℝ) = _ from funext hg]
    exact continuous_finsetSum _ fun m _ => continuous_const.mul (hL m)
  have hgrat (x : Fin k → ι → ℝ) (hx : ∀ j i, x j i ∈ rationalScalars) :
      G x ∈ rationalScalars := by
    rw [hg]
    exact rationalScalars.sum_mem fun m _ => rationalScalars.mul_mem ⟨_, rfl⟩ (hrat m x hx)
  let N := Fintype.card (Equiv.Perm (Fin k))
  let F : PolarForm ι k := (N : ℝ)⁻¹ • ∑ σ : Equiv.Perm (Fin k), G.domDomCongr σ
  have hf (x : Fin k → ι → ℝ) :
      F x = (N : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin k), G (x ∘ σ) := by
    simp only [F, _root_.sum_apply, _root_.smul_apply, smul_eq_mul]
    rfl
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · rw [show (F : (Fin k → ι → ℝ) → ℝ) = _ from funext hf]
    exact continuous_const.mul (continuous_finsetSum _ fun σ _ => hgcont.comp
      (continuous_pi fun i => continuous_apply (σ i)))
  · intro σ x
    rw [hf, hf]
    exact congrArg ((N : ℝ)⁻¹ * ·) (Equiv.sum_comp (Equiv.mulLeft σ)
      (fun τ => G (x ∘ τ)))
  · intro x hx
    have hn : (N : ℝ) ≠ 0 := by unfold N; positivity
    rw [hf]
    simp only [Function.comp_def, hgdiag x hx, sum_const, card_univ, nsmul_eq_mul]
    exact inv_mul_cancel_left₀ hn _
  · intro x hx
    rw [hf]
    apply rationalScalars.mul_mem
    · exact ⟨(N : ℚ)⁻¹, by simp⟩
    exact rationalScalars.sum_mem fun σ _ => hgrat _ (fun j i => hx (σ j) i)

/-- The finite list of tests for a level. -/
def VertexPositive (P : Set (Set (ι → ℝ))) (F : PolarForm ι k) : Prop :=
  ∀ S ∈ P, ∀ x : Fin k → ι → ℝ, (∀ i, x i ∈ S) → 0 < F x

omit [Fintype ι] in
theorem VertexPositive.on_hull {P : Set (Set (ι → ℝ))} {F : PolarForm ι k}
    (h : VertexPositive P F) {S : Set (ι → ℝ)} (hS : S ∈ P)
    {x : Fin k → ι → ℝ} (hx : ∀ j, x j ∈ convexHull ℝ S) : 0 < F x := by
  classical
  have ht (T : Finset (Fin k)) (y : Fin k → ι → ℝ)
      (hy : ∀ j ∈ T, y j ∈ convexHull ℝ S) (hz : ∀ j ∉ T, y j ∈ S) : 0 < F y := by
    induction T using Finset.induction_on generalizing y with
    | empty => exact h S hS y (fun j => hz j (notMem_empty _))
    | @insert i T hi ih =>
      let L := F.toLinearMap y i
      have hs : S ⊆ L ⁻¹' Ioi (0 : ℝ) := by
        intro z hZ
        apply ih (Function.update y i z)
        · intro j hj
          have hji : j ≠ i := ne_of_mem_of_not_mem hj hi
          rw [Function.update_of_ne hji]
          exact hy j (mem_insert_of_mem hj)
        · intro j hj
          by_cases hji : j = i
          · subst j; simpa using hZ
          rw [Function.update_of_ne hji]
          exact hz j (by simp [hji, hj])
      have h' := convexHull_min hs ((convex_Ioi (0 : ℝ)).linear_preimage L)
        (hy i (mem_insert_self _ _))
      change 0 < F (Function.update y i (y i)) at h'
      rwa [Function.update_eq_self] at h'
  exact ht univ x (fun j _ => hx j) (by simp)

variable {n d : ℕ} [Nonempty (MultiIndex n d)]

/-- The polar form is positive on all tuples from each piece at every sufficiently
fine level. The order can exceed the degree, including for constant polynomials. -/
theorem Polarizes.eventually_positive (hd : 0 < d) {p : MvPolynomial (MultiIndex n d) ℚ}
    {F : PolarForm (MultiIndex n d) (k + 1)} (hf : Polarizes p F)
    (G : ℕ → Set (Coefficients n d))
    (hnear : ∀ s, 0 < s → ∀ c : Coefficients n d, CoeffSpace.InSimplex c →
      (∃ g ∈ G s, ∀ i, c i ≤ g i) → Near c (16 * (d : ℝ) ^ 3 / s))
    (hp : ∀ c ∈ Normalized n d, 0 < eval₂ (algebraMap ℚ ℝ) c p) :
    ∀ᶠ s in atTop, VertexPositive (pieces (G s) s) F := by
  let diag (c : Coefficients n d) := fun _ : Fin (k + 1) => c
  have hcomp := (normalized_compact n hd).image
    (show Continuous diag from continuous_pi fun _ => continuous_id)
  have hsub : diag '' Normalized n d ⊆ {x | 0 < F x} := by
    rintro _ ⟨c, hc, rfl⟩
    change 0 < F (fun _ => c)
    rw [hf.diagonal c hc.2]
    exact hp c hc
  obtain ⟨δ, hδ, hinc⟩ := hcomp.exists_thickening_subset_open
    (isOpen_lt continuous_const hf.continuous) hsub
  have hlim : Tendsto (fun s : ℕ => (16 * (d : ℝ) ^ 3 + 1) / s) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, hlim.eventually (gt_mem_nhds hδ)]
    with s hs hsmall
  intro S hS x hx
  obtain ⟨hx₁, hx₂, hx₃⟩ := piece_data hS (hx 0)
  obtain ⟨c, hc, hgap⟩ := hnear s hs (x 0) ⟨hx₁, hx₂⟩ hx₃
  apply hinc
  refine Metric.mem_thickening_iff.mpr ⟨_, ⟨c, hc, rfl⟩, ?_⟩
  refine (dist_pi_lt_iff hδ).mpr fun j => (dist_pi_lt_iff hδ).mpr fun i => ?_
  rw [Real.dist_eq]
  have hsize : 1 / ((Fintype.card (MultiIndex n d) : ℝ) * s) ≤ 1 / (s : ℝ) :=
    one_div_le_one_div_of_le (by positivity)
      (le_mul_of_one_le_left (by positivity) (by exact_mod_cast Fintype.card_pos))
  have h₁ := (piece_width hS (hx j) (hx 0) i).trans hsize
  have h₂ := (coordinate_le_gap (x 0) c i).trans hgap
  change |x j i - c i| < _
  rw [add_div] at hsmall
  linarith [abs_sub_le (x j i) (x 0 i) (c i)]

/-- Strict positivity on the compact normalized locus is equivalent to a
finite vertex certificate. -/
theorem Polarizes.certificate (hd : 0 < d) {p : MvPolynomial (MultiIndex n d) ℚ}
    {F : PolarForm (MultiIndex n d) (k + 1)} (hf : Polarizes p F)
    (G : ℕ → Set (Coefficients n d))
    (hcover : ∀ s, 0 < s → ∀ c ∈ Normalized n d, ∃ g ∈ G s, ∀ i, c i ≤ g i)
    (hnear : ∀ s, 0 < s → ∀ c : Coefficients n d, CoeffSpace.InSimplex c →
      (∃ g ∈ G s, ∀ i, c i ≤ g i) → Near c (16 * (d : ℝ) ^ 3 / s)) :
    (∀ c ∈ Normalized n d, 0 < eval₂ (algebraMap ℚ ℝ) c p) ↔
      ∃ s : ℕ, 0 < s ∧ VertexPositive (pieces (G s) s) F := by
  constructor
  · intro hp
    exact ((eventually_gt_atTop 0).and (hf.eventually_positive hd G hnear hp)).exists
  · rintro ⟨s, hs, h⟩ c hc
    obtain ⟨S, hS, hmem⟩ := piece_cover hs (mem_normalized.mp hc).1.1 hc.2 (hcover s hs c hc)
    rw [← hf.diagonal _ hc.2]
    exact h.on_hull hS (fun _ => hmem)

end Papers.HeineShephard.Comparison
end
