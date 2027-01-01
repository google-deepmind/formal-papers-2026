module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/


public import Papers.arxiv_2611_05981.TreeGibbsLaw
public import Papers.arxiv_2611_05981.TreeGibbsProduct
public import Papers.arxiv_2611_05981.TreeGibbsBayes
public import Papers.arxiv_2611_05981.WeakStar

/-!
# Averaging over the root star

The degree of the root, the signs of its clauses and the weighted subtrees are independent.
Consequently an average over the tree of depth `r + 1` is a Poisson mixture of averages over
independent weighted trees of depth `r` attached to a signed star.
-/

namespace Papers.arxiv_2611_05981.TreeGibbs

public section

noncomputable section

open Finset PoissonTree TreeUpdate Weak MeasureTheory Measure ProbabilityTheory Ordinary Pinning
open scoped NNReal ENNReal

variable {d : ℕ} {D : ℝ≥0} {P : ProbabilityMeasure BitProb} {r N : ℕ}

theorem uniform_singleton {A : Type} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (a : A) :
    uniformOn (Set.univ : Set A) {a} = ENNReal.ofReal ((Fintype.card A : ℝ)⁻¹) := by
  have : Nonempty A := ⟨a⟩
  rw [uniformOn_univ, count_singleton, ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_natCast, one_div]

theorem literal_wt (s : Signs d) : (literals d).wt s = ((2 : ℝ) ^ (d + 1))⁻¹ := by
  have hf (b : Bool) : fair.wt b = (2 : ℝ)⁻¹ := by cases b <;> norm_num [fair, bern, signed]
  simp [literals, pair, iid, CoreLaw.draw, hf, pow_succ]

/-- The signs of the first `N` clauses are independent fair literals. -/
theorem signs_law (d N : ℕ) :
    (infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set (Fin (d + 1) → Bool))).map (rootSigns N) =
      (pack (iid (literals d) N) id : Measure (Fin N → Signs d)) := by
  classical
  have hm : Measurable (rootSigns (d := d) N) := by
    refine .of_eval fun j ↦ ?_
    exact (measurable_of_finite fun m : Fin (d + 1) → Bool ↦
      ((!m 0, fun i ↦ !m i.succ) : Signs d)).comp (measurable_pi_apply _)
  refine ext_of_singleton fun s ↦ ?_
  let e : ℕ → Fin (d + 1) → Bool := fun j ↦
    if h : j < N then Fin.cons (!(s ⟨j, h⟩).1) fun i ↦ !(s ⟨j, h⟩).2 i else fun _ ↦ false
  have he : rootSigns (d := d) N ⁻¹' {s} = Set.pi (range N) fun j ↦ {e j} := by
    ext m
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, SetLike.mem_coe, mem_range]
    constructor
    · rintro rfl j hj
      funext i
      cases i using Fin.cases <;> simp [e, hj, rootSigns]
    · intro h
      funext j
      simp [rootSigns, h j j.isLt, e]
  rw [map_apply hm (measurableSet_singleton _), he,
    infinitePi_pi _ fun _ _ ↦ measurableSet_singleton _]
  simp only [uniform_singleton, prod_const, card_range]
  change _ = (∑ a, ENNReal.ofReal ((iid (literals d) N).wt a) • dirac (id a)) {s}
  rw [sum_apply, sum_eq_single s]
  · simp only [smul_apply, id_eq, dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_mem (Set.mem_singleton s), Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_pow (by positivity)]
    congr 1
    simp [iid, CoreLaw.draw, literal_wt]
  · intro a _ ha
    simp [ha]
  · simp

/-- Joint law of the observations of independent subtrees with the given data. -/
@[expose] def kids {n : ℕ} (r : ℕ) (t : Fin n → Weighted d) : Measure (Fin n → Observation) :=
  Measure.pi fun i ↦ (pairGiven (t i).1 (t i).2 r : Measure Observation)

theorem kids_measurable (n r : ℕ) : Measurable (kids (d := d) (n := n) r) :=
  measurable_product (fun s : Weighted d ↦ (pairGiven s.1 s.2 r : Measure Observation))
    (given_measurable d r)

theorem kids_law (n : ℕ) : (Measure.pi fun _ : Fin n ↦ experiment d D P).bind (kids r) =
    Measure.pi fun _ : Fin n ↦ (gibbsPair d D P r : Measure Observation) :=
  product_bind (fun s : Weighted d ↦ (pairGiven s.1 s.2 r : Measure Observation))
    (given_measurable d r) (experiment d D P)

/-- Averages over a star of independent samples from the pair law. -/
theorem star_tonelli {F : Star Observation d N → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F z ∂(starLaw (gibbsPair d D P r) d N : Measure (Star Observation d N)) =
      ∫⁻ s, ∫⁻ t, ∫⁻ o, F (o, s) ∂kids r t ∂(Measure.pi fun _ ↦ experiment d D P)
        ∂(pack (iid (literals d) N) id : Measure (Fin N → Signs d)) := by
  have hk : (replicas (Fin (N * d)) (gibbsPair d D P r) : Measure (Fin (N * d) → Observation)) =
      (Measure.pi fun _ : Fin (N * d) ↦ experiment d D P).bind (kids r) :=
    (kids_law (N * d)).symm
  refine (lintegral_prod_symm' (μ := (replicas (Fin (N * d)) (gibbsPair d D P r) :
    Measure (Fin (N * d) → Observation)))
    (ν := (pack (iid (literals d) N) id : Measure (Fin N → Signs d))) F hF).trans ?_
  refine lintegral_congr fun s ↦ ?_
  rw [hk, lintegral_bind (kids_measurable _ _).aemeasurable]
  exact (hF.comp (measurable_id.prodMk measurable_const)).aemeasurable

/-- Decomposition of the tree at the root. -/
theorem root_tonelli (L : ∀ N, (Fin N → Signs d) → (Fin (N * d) → Weighted d) → ℝ≥0∞)
    (hL : ∀ N s, Measurable (L N s)) :
    ∫⁻ s, L (s.1 []).1 (signsAt s.1) (fun i ↦ (below s.1 i, below s.2 i))
        ∂experiment d D P =
      ∑' N, poissonMeasure D {N} * ∫⁻ s, ∫⁻ t, L N s t ∂(Measure.pi fun _ ↦ experiment d D P)
        ∂(pack (iid (literals d) N) id : Measure (Fin N → Signs d)) := by
  classical
  let marks := infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set (Fin (d + 1) → Bool))
  let cut (N : ℕ) (s : Weighted d) := (s.1 [], fun i : Fin (N * d) ↦
    (shift (slot i) s.1, shift (slot i) s.2))
  let Φ (N : ℕ) (x : (ℕ × (ℕ → Fin (d + 1) → Bool)) × (Fin (N * d) → Weighted d)) : ℝ≥0∞ :=
    (if x.1.1 = N then 1 else 0) * L N (rootSigns N x.1.2) x.2
  have hs (N : ℕ) : Measurable (rootSigns (d := d) N) := by
    refine .of_eval fun j ↦ ?_
    exact (measurable_of_finite fun m : Fin (d + 1) → Bool ↦
      ((!m 0, fun i ↦ !m i.succ) : Signs d)).comp (measurable_pi_apply _)
  have hc (N : ℕ) : Measurable (cut N) := by unfold cut shift; fun_prop
  have hj (N : ℕ) : Measurable fun x : (Fin N → Signs d) × (Fin (N * d) → Weighted d) ↦
      L N x.1 x.2 := measurable_from_prod_countable_right (hL N)
  have hi (N : ℕ) : Measurable fun n : ℕ ↦ (if n = N then 1 else 0 : ℝ≥0∞) := .of_discrete
  have hΦ (N : ℕ) : Measurable (Φ N) :=
    ((hi N).comp (measurable_fst.comp measurable_fst)).mul ((hj N).comp
      (((hs N).comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd))
  have he (s : Weighted d) : L (s.1 []).1 (signsAt s.1) (fun i ↦ (below s.1 i, below s.2 i)) =
      ∑' N, Φ N (cut N s) := by
    rw [tsum_eq_single (s.1 []).1 fun N hN ↦ by simp [Φ, cut, hN.symm]]
    simp [Φ, cut]
  simp only [he]
  have hm (N : ℕ) : AEMeasurable (fun s ↦ Φ N (cut N s)) (experiment d D P) :=
    ((hΦ N).comp (hc N)).aemeasurable
  rw [lintegral_tsum hm]
  refine tsum_congr fun N ↦ ?_
  have hg : Measurable fun s ↦ ∫⁻ t, L N s t ∂(Measure.pi fun _ ↦ experiment d D P) :=
    .of_discrete
  have hl : (experiment d D P).map (cut N) =
      ((poissonMeasure D).prod marks).prod (Measure.pi fun _ ↦ experiment d D P) :=
    joint_split ((poissonMeasure D).prod marks) (P : Measure BitProb)
  rw [← lintegral_map (hΦ N) (hc N), hl, lintegral_prod _ (hΦ N).aemeasurable]
  have h1 (x : ℕ × (ℕ → Fin (d + 1) → Bool)) :
      ∫⁻ t, Φ N (x, t) ∂(Measure.pi fun _ ↦ experiment d D P) =
        (if x.1 = N then 1 else 0) *
          ∫⁻ t, L N (rootSigns N x.2) t ∂(Measure.pi fun _ ↦ experiment d D P) := by
    rw [← lintegral_const_mul _ (hL N (rootSigns N x.2))]
  simp only [h1]
  have hr : Measurable fun m ↦
      ∫⁻ t, L N (rootSigns N m) t ∂(Measure.pi fun _ ↦ experiment d D P) := hg.comp (hs N)
  rw [lintegral_prod_mul (hi N).aemeasurable hr.aemeasurable, ← signs_law,
    lintegral_map hg (hs N)]
  congr 1
  have h2 : (fun n : ℕ ↦ (if n = N then 1 else 0 : ℝ≥0∞)) = Set.indicator {N} 1 := by
    funext n
    simp [Set.indicator_apply]
  rw [h2, lintegral_indicator_one (measurableSet_singleton _)]

end

end

end Papers.arxiv_2611_05981.TreeGibbs
