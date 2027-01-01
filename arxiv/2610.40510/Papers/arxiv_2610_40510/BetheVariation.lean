module

/-
Formalization of Section 4.5 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.RevealedEntropyVar
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Ring

/-!
# First variation of the Bethe functional

The directional derivative of an integral of a symmetric function against a product of
identical laws is the number of coordinates times the variation in one coordinate.
The perturbations used here stay in the set of laws with the prescribed barycenter.
-/

public section
namespace Papers.arxiv_2610_40510.BetheVariation

open MeasureTheory Set Filter Topology
open scoped ENNReal

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

lemma int_cts {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
    {f : Y → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [SecondCountableTopology X] in
lemma cts_mean {Y : Type*} [TopologicalSpace Y] [LocallyCompactSpace Y] [FirstCountableTopology Y]
    {μ : Measure X} [IsFiniteMeasure μ] {f : Y → X → ℝ} (hf : Continuous f.uncurry) :
    Continuous (fun y => ∫ x, f y x ∂μ) := by
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ := μ) hf isCompact_univ)

lemma cts_cons {X : Type*} [TopologicalSpace X] {n : ℕ} : Continuous (fun p : X × (Fin n → X) =>
    (Fin.cons p.1 p.2 : Fin (n + 1) → X)) := by
  refine continuous_pi fun i => Fin.cases ?_ ?_ i
  · exact continuous_fst
  · intro j
    simpa only [Fin.cons_succ, Function.comp_def] using
      ((continuous_apply j : Continuous fun z : Fin n → X => z j).comp
        (continuous_snd (X := X)))

/-- Product-measure integration in the order tail, head. -/
lemma iid_succ {n : ℕ} (μ : Measure X) [IsProbabilityMeasure μ]
    {f : (Fin (n + 1) → X) → ℝ} (hf : Continuous f) :
    (∫ z, f z ∂Measure.pi fun _ => μ) =
      ∫ r : Fin n → X, (∫ x, f (Fin.cons x r) ∂μ) ∂Measure.pi fun _ => μ := by
  have hp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0
  have he := hp.integral_comp' (g := fun p : X × (Fin n → X) => f (Fin.cons p.1 p.2))
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun z => ?_))
    (he.trans (integral_prod_symm _ (int_cts (hf.comp cts_cons))))
  congr 1
  funext i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro j
    simp [MeasurableEquiv.piFinSuccAbove, Fin.tail]

lemma iid_zero {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (f : (Fin 0 → X) → ℝ) :
    (∫ z, f z ∂Measure.pi fun _ => μ) = f Fin.elim0 := by
  have h : f = fun _ => f Fin.elim0 := funext fun x => congrArg f (Subsingleton.elim _ _)
  conv_lhs => rw [h]
  rw [integral_const, probReal_univ, one_smul]

/-- Linear interpolation of probability measures on the unit interval. -/
noncomputable def mix (μ ν : ProbabilityMeasure X) (t : ℝ) : ProbabilityMeasure X :=
  if ht : t ∈ Icc (0 : ℝ) 1 then
    show ProbabilityMeasure X from
    ⟨ENNReal.ofReal (1 - t) • (μ : Measure X) + ENNReal.ofReal t • (ν : Measure X),
      ⟨by
        simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one,
          ← ENNReal.ofReal_add (sub_nonneg.mpr ht.2) ht.1, sub_add_cancel, ENNReal.ofReal_one]⟩⟩
  else μ

@[simp] lemma mix_zero {X : Type*} [MeasurableSpace X] (μ ν : ProbabilityMeasure X) :
    mix μ ν 0 = μ := by
  apply Subtype.ext
  simp [mix]

omit [SecondCountableTopology X] in
lemma mean_mix (μ ν : ProbabilityMeasure X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {f : X → ℝ} (hf : Continuous f) :
    (∫ x, f x ∂(mix μ ν t : Measure X)) =
      (1 - t) * (∫ x, f x ∂(μ : Measure X)) + t * (∫ x, f x ∂(ν : Measure X)) := by
  rw [mix, dite_eq_left ht]
  change (∫ x, f x ∂(ENNReal.ofReal (1 - t) • (μ : Measure X) +
    ENNReal.ofReal t • (ν : Measure X))) = _
  rw [integral_add_measure ((int_cts hf).smul_measure ENNReal.ofReal_ne_top)
      ((int_cts hf).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal ht.1,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2), smul_eq_mul, smul_eq_mul]

lemma mix_mem {Ω : Type*} [Fintype Ω] {π : Ω → ℝ}
    {μ ν : ProbabilityMeasure (Simplex Ω)}
    (hμ : μ ∈ CavityMessageDist π) (hν : ν ∈ CavityMessageDist π)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : mix μ ν t ∈ CavityMessageDist π := by
  intro a
  rw [mean_mix _ _ ht ((continuous_apply a).comp continuous_subtype_val), hμ a, hν a]
  ring

lemma nonpos_at_max {f : ℝ → ℝ} {d : ℝ}
    (hf : HasDerivWithinAt f d (Icc 0 1) 0) (h : ∀ t ∈ Icc (0 : ℝ) 1, f t ≤ f 0) :
    d ≤ 0 := by
  have hm : IsMaxOn f (Icc 0 1) 0 := fun t ht => h t ht
  have h1 : (1 : ℝ) ∈ posTangentConeAt (Icc 0 1) (0 : ℝ) :=
    mem_posTangentConeAt_of_segment_subset (by
      rw [zero_add, segment_eq_Icc (by norm_num : (0 : ℝ) ≤ 1)])
  simpa using hm.isLocalMaxOn.hasFDerivWithinAt_nonpos hf.hasFDerivWithinAt h1

/-- Average a function of a tuple against independent copies of the same law. -/
@[expose] noncomputable def iid {n : ℕ} (μ : ProbabilityMeasure X)
    (f : (Fin n → X) → ℝ) : ℝ :=
  ∫ z, f z ∂Measure.pi fun _ => (μ : Measure X)

/-- Integrate the first coordinate of a function with respect to a fixed law. -/
@[expose] noncomputable def oneCoord {n : ℕ} (μ : ProbabilityMeasure X)
    (f : (Fin (n + 1) → X) → ℝ) (z : Fin n → X) : ℝ :=
  ∫ x, f (Fin.cons x z) ∂(μ : Measure X)

variable [T2Space X]

lemma cts_oneCoord {n : ℕ} (μ : ProbabilityMeasure X)
    {f : (Fin (n + 1) → X) → ℝ} (hf : Continuous f) : Continuous (oneCoord μ f) :=
  cts_mean (f := fun z x => f (Fin.cons x z)) (hf.comp (cts_cons.comp continuous_swap))

omit [T2Space X] in
lemma iid_eq {n : ℕ} (μ : ProbabilityMeasure X) {f : (Fin (n + 1) → X) → ℝ}
    (hf : Continuous f) : iid μ f = iid μ (oneCoord μ f) :=
  iid_succ _ hf

private lemma iid_mix {n : ℕ} (μ ν : ProbabilityMeasure X)
    {f : (Fin (n + 1) → X) → ℝ} (hf : Continuous f)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    iid (mix μ ν t) f = (1 - t) * iid (mix μ ν t) (oneCoord μ f) +
      t * iid (mix μ ν t) (oneCoord ν f) := by
  rw [iid_eq _ hf]
  have he : oneCoord (mix μ ν t) f = fun z =>
      (1 - t) * oneCoord μ f z + t * oneCoord ν f z :=
    funext fun z => mean_mix μ ν ht (f := fun x => f (Fin.cons x z))
      (hf.comp (cts_cons.comp (continuous_id.prodMk continuous_const)))
  rw [he]
  unfold iid
  rw [integral_add ((int_cts (cts_oneCoord μ hf)).const_mul _)
    ((int_cts (cts_oneCoord ν hf)).const_mul _), integral_const_mul, integral_const_mul]

/-- Invariance under changes preserving every product of one-coordinate factors. -/
@[expose] def ProdSymm {n : ℕ} (f : (Fin n → X) → ℝ) : Prop :=
  ∀ x y, (∀ g : X → ℝ, ∏ i, g (x i) = ∏ i, g (y i)) → f x = f y

private lemma symm_oneCoord {X : Type*} [MeasurableSpace X] {n : ℕ} (μ : ProbabilityMeasure X)
    {f : (Fin (n + 1) → X) → ℝ} (hs : ProdSymm f) : ProdSymm (oneCoord μ f) := by
  intro x y h
  exact integral_congr_ae (ae_of_all _ fun a => hs _ _ fun g => by
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, h g])

omit [T2Space X] in
private lemma oneCoord_comm {n : ℕ} (μ ν : ProbabilityMeasure X)
    {f : (Fin (n + 2) → X) → ℝ} (hf : Continuous f) (hs : ProdSymm f) :
    oneCoord ν (oneCoord μ f) = oneCoord μ (oneCoord ν f) := by
  funext z
  unfold oneCoord
  have hc : Continuous (fun p : X × X => f (Fin.cons p.2 (Fin.cons p.1 z))) :=
    hf.comp (cts_cons.comp (continuous_snd.prodMk
      (cts_cons.comp (continuous_fst.prodMk continuous_const))))
  refine (integral_integral_swap (f := fun x y => f (Fin.cons y (Fin.cons x z)))
    (int_cts hc)).trans ?_
  refine integral_congr_ae (ae_of_all _ fun a =>
    integral_congr_ae (ae_of_all _ fun b => hs _ _ fun g => ?_))
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

private lemma deriv_step {u v f : ℝ → ℝ} {a b : ℝ}
    (hu : HasDerivWithinAt u a (Icc 0 1) 0) (hv : HasDerivWithinAt v b (Icc 0 1) 0)
    (he : ∀ t ∈ Icc (0 : ℝ) 1, f t = (1 - t) * u t + t * v t) :
    HasDerivWithinAt f (a + (v 0 - u 0)) (Icc 0 1) 0 := by
  have hid := hasDerivWithinAt_id (𝕜 := ℝ) 0 (Icc 0 1)
  have hs := ((hid.const_sub 1).mul hu).add (hid.mul hv)
  rw [show -1 * u 0 + (1 - id 0) * a + (1 * v 0 + id 0 * b) = a + (v 0 - u 0) by
    simp only [id_eq]; ring] at hs
  exact hs.congr he (he 0 (by simp))

private lemma deriv_zero {X : Type*} [MeasurableSpace X] (μ ν : ProbabilityMeasure X)
    (f : (Fin 0 → X) → ℝ) :
    HasDerivWithinAt (fun t => iid (mix μ ν t) f) 0 (Icc 0 1) 0 := by
  simp only [iid, iid_zero]
  exact hasDerivWithinAt_const _ _ _

/-- The directional derivative of a symmetric product-law average. -/
theorem deriv_iid (μ ν : ProbabilityMeasure X) {n : ℕ} {f : (Fin (n + 1) → X) → ℝ}
    (hf : Continuous f) (hs : ProdSymm f) :
    HasDerivWithinAt (fun t => iid (mix μ ν t) f)
      (((n : ℝ) + 1) * (iid μ (oneCoord ν f) - iid μ f)) (Icc 0 1) 0 := by
  induction n with
  | zero =>
    have h := deriv_step (deriv_zero μ ν (oneCoord μ f)) (deriv_zero μ ν (oneCoord ν f))
      (f := fun t => iid (mix μ ν t) f) (fun _ ht => iid_mix μ ν hf ht)
    simp only [mix_zero, zero_add, ← iid_eq μ hf] at h
    simpa using h
  | succ n ih =>
    have h := deriv_step
      (ih (cts_oneCoord μ hf) (symm_oneCoord μ hs))
      (ih (cts_oneCoord ν hf) (symm_oneCoord ν hs))
      (f := fun t => iid (mix μ ν t) f) (fun _ ht => iid_mix μ ν hf ht)
    rw [mix_zero, oneCoord_comm μ ν hf hs, ← iid_eq μ (cts_oneCoord ν hf), ← iid_eq μ hf] at h
    convert h using 1
    push_cast
    ring

/-- Average of a two-message interaction with independent inputs. -/
@[expose] noncomputable def pair (μ ν : ProbabilityMeasure X) (g : X × X → ℝ) : ℝ :=
  ∫ p, g p ∂(μ : Measure X).prod (ν : Measure X)

omit [T2Space X] in
lemma pair_comm (μ ν : ProbabilityMeasure X) {g : X × X → ℝ}
    (hg : Continuous g) (hs : ∀ x y, g (x, y) = g (y, x)) : pair μ ν g = pair ν μ g := by
  unfold pair
  rw [integral_prod_symm _ (int_cts hg), integral_prod _ (int_cts hg)]
  exact integral_congr_ae (ae_of_all _ fun y =>
    integral_congr_ae (ae_of_all _ fun x => hs x y))

private lemma pair_mix (μ ν ρ : ProbabilityMeasure X) {g : X × X → ℝ} (hg : Continuous g)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    pair (mix μ ν t) ρ g = (1 - t) * pair μ ρ g + t * pair ν ρ g := by
  unfold pair
  simp only [integral_prod _ (int_cts hg)]
  exact mean_mix μ ν ht (cts_mean (f := fun x y => g (x, y)) hg)

private lemma deriv_pair_left (μ ν ρ : ProbabilityMeasure X)
    {g : X × X → ℝ} (hg : Continuous g) (hs : ∀ x y, g (x, y) = g (y, x)) :
    HasDerivWithinAt (fun t => pair ρ (mix μ ν t) g) (pair ν ρ g - pair μ ρ g)
      (Icc 0 1) 0 := by
  have hd := deriv_step
    (hasDerivWithinAt_const (0 : ℝ) (Icc 0 1) (pair μ ρ g))
    (hasDerivWithinAt_const (0 : ℝ) (Icc 0 1) (pair ν ρ g))
    (f := fun t => pair ρ (mix μ ν t) g) (fun t ht =>
      (pair_comm _ _ hg hs).trans (pair_mix _ _ _ hg ht))
  simpa only [zero_add] using hd

lemma deriv_pair (μ ν : ProbabilityMeasure X)
    {g : X × X → ℝ} (hg : Continuous g) (hs : ∀ x y, g (x, y) = g (y, x)) :
    HasDerivWithinAt (fun t => pair (mix μ ν t) (mix μ ν t) g)
      (2 * (pair ν μ g - pair μ μ g)) (Icc 0 1) 0 := by
  have hd := deriv_step (deriv_pair_left μ ν μ hg hs) (deriv_pair_left μ ν ν hg hs)
    (f := fun t => pair (mix μ ν t) (mix μ ν t) g)
    (fun _ ht => pair_mix _ _ _ hg ht)
  simpa only [mix_zero, two_mul] using hd

/-- First-order optimality for the difference of a vertex and an edge average. -/
theorem first_variation {n : ℕ} (μ ν : ProbabilityMeasure X)
    {f : (Fin (n + 1) → X) → ℝ} (hf : Continuous f) (hfs : ProdSymm f)
    {g : X × X → ℝ} (hg : Continuous g) (hgs : ∀ x y, g (x, y) = g (y, x))
    (hm : ∀ t ∈ Icc (0 : ℝ) 1,
      iid (mix μ ν t) f - (((n : ℝ) + 1) / 2) * pair (mix μ ν t) (mix μ ν t) g ≤
      iid μ f - (((n : ℝ) + 1) / 2) * pair μ μ g) :
    iid μ (oneCoord ν f) - iid μ f ≤ pair ν μ g - pair μ μ g := by
  have h := nonpos_at_max ((deriv_iid μ ν hf hfs).sub
    ((deriv_pair μ ν hg hgs).const_mul (((n : ℝ) + 1) / 2))) (fun t ht => by
      simpa only [Pi.sub_apply, mix_zero] using hm t ht)
  apply le_of_mul_le_mul_left _ (show 0 < (n : ℝ) + 1 by positivity)
  linarith

end Papers.arxiv_2610_40510.BetheVariation
