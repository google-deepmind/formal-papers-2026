module

/-
Source paper: Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold",
arXiv:2610.40510v2 (2026), Appendix E.4 (Proof of Lemma 4.21, Steps 1–2 core machinery).
-/

public import Papers.arxiv_2610_40510.RSMeasureProperties
public import Papers.arxiv_2610_40510.PlantedPinning
public import Papers.arxiv_2610_40510.RevealedEntropyCore
public import Papers.arxiv_2610_40510.ProfileMoments

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Paired Local Second-Moment Core, Step 1 Paley–Zygmund, and Edit-Lipschitz Bridges (Lemma 4.21)

Core machinery for Appendix E.4 (Lemma 4.21, `lem:graph-truncation`, Steps 1–2) of Zejia Chen,
Chunyang Wang, and Xinyuan Zhang, *Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold* (arXiv:2610.40510v2).

## Main declarations

* `pairedBetheKernel`, `localSecondMomentPairing`, `partialLocalSecondMoment`,
  `cmLocalSecondMoment`, `partialLocalSecondMomentMean`, `pairedLocalMeasure`,
  `pairedProfileCenter`: paired second-moment definitions, profile uniformity of `ℚ_B` on `Ω × Ω`,
  and exact real/complex identities.
* `paley_zygmund_cutoff_mass`: Step 1 of Lemma 4.21 (Eq. `eq:central-pair-cutoff-mass`),
  `ℙ_{ℚ_B}(log (𝒵 / a_n) ≤ log (4 C_*)) ≥ 1 / (16 C_*)` with explicit `x`-uniform constants.
* `safeBetheKernel_log_partialPartitionFn_edgeLip`, `potts_log_partialPartitionFn_edgeLip`,
  `isEditLipschitz_graph_lift`: graph edit-Lipschitz bounds for `log (partialPartitionFn)`,
  including the explicit `L_x = 1 + log (1 / x)` bound for Potts (`q ≥ 2`, `x ∈ (0, 1]`).
-/

public section

open Complex Filter Matrix MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Finset

namespace Papers.arxiv_2610_40510

/-! ### 1. Paired Local Second Moment, `ℚ_B`, Step 1 Paley–Zygmund, and Edit-Lipschitz Bridges -/

section PairedLocalSecondMoment

private lemma SafeBetheKernel.π_im {Ω : Type*} [Fintype Ω] {bk : BetheKernel Ω} {t : ℝ}
    (hk : SafeBetheKernel bk t) (a : Ω) : (bk.π (t : ℂ) a).im = 0 := by
  simp [BetheKernel.π, hk.P_real]

private lemma SafeBetheKernel.M_im {Ω : Type*} [Fintype Ω] {bk : BetheKernel Ω} {t : ℝ}
    (hk : SafeBetheKernel bk t) (a b : Ω) : (bk.M (t : ℂ) a b).im = 0 := by
  have hR : ∀ z : ℂ, z.im = 0 → z = (z.re : ℂ) := fun z hz => Complex.ext rfl hz
  rw [BetheKernel.M, hR _ (hk.P_real a b), hR _ (hk.π_im a), hR _ (hk.π_im b),
    ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_im]

private lemma SafeBetheKernel.partialFirstMoment_pos {d n : ℕ} (heven : Even (d * n))
    {Ω : Type*} [Fintype Ω] {bk : BetheKernel Ω} {t : ℝ} (hk : SafeBetheKernel bk t) :
    0 < partialFirstMoment d n (d * n / 2) bk t := by
  have hj : 2 * (d * n / 2) ≤ d * n := by rcases heven with ⟨k, hk'⟩; omega
  have hprob : IsProbabilityMeasure (cmPartialMeasure d n (d * n / 2)) :=
    isProbabilityMeasure_cmPartialMeasure hj
  rw [partialFirstMoment, integral_fintype Integrable.of_finite]
  have hsum1 : ∑ g : RegPairing d n, (cmPartialMeasure d n (d * n / 2)).real {g} = 1 := by simp
  have hex : ∃ g₀ : RegPairing d n, 0 < (cmPartialMeasure d n (d * n / 2)).real {g₀} := by
    by_contra hall; push Not at hall
    have h0 : ∑ g : RegPairing d n, (cmPartialMeasure d n (d * n / 2)).real {g} = 0 :=
      Finset.sum_eq_zero fun g _ => le_antisymm (hall g) measureReal_nonneg
    linarith
  rcases hex with ⟨g₀, hg₀⟩
  have hterm : 0 < (cmPartialMeasure d n (d * n / 2)).real {g₀} *
      partialPartitionFn bk g₀ t := mul_pos hg₀ (hk.partialPartitionFn_pos g₀)
  exact hterm.trans_le (Finset.single_le_sum (fun g _ =>
    mul_nonneg measureReal_nonneg (hk.partialPartitionFn_pos g).le) (Finset.mem_univ g₀))

/-- Product Bethe kernel `bk ⊗ bk` on the paired alphabet `Ω × Ω`. -/
@[expose] noncomputable def pairedBetheKernel {Ω : Type*} (bk : BetheKernel Ω) :
    BetheKernel (Ω × Ω) where
  P z p q := bk.P z p.1 q.1 * bk.P z p.2 q.2
  P_symm z p q := by rw [bk.P_symm z p.1 q.1, bk.P_symm z p.2 q.2]
  φ z := 2 * bk.φ z

theorem pairedBetheKernel_π {Ω : Type*} [Fintype Ω] (bk : BetheKernel Ω) (z : ℂ) (p : Ω × Ω) :
    (pairedBetheKernel bk).π z p = bk.π z p.1 * bk.π z p.2 := by
  simp only [BetheKernel.π, pairedBetheKernel, Fintype.sum_prod_type, Finset.sum_mul,
    Finset.mul_sum]
  exact Finset.sum_comm

theorem pairedBetheKernel_M {Ω : Type*} [Fintype Ω] (bk : BetheKernel Ω) (z : ℂ) (p q : Ω × Ω) :
    (pairedBetheKernel bk).M z p q = bk.M z p.1 q.1 * bk.M z p.2 q.2 := by
  rw [BetheKernel.M, pairedBetheKernel_π, pairedBetheKernel_π]
  simp only [pairedBetheKernel, BetheKernel.M]
  ring

theorem partialConfigWeight_pairedBetheKernel_eq_mul {d n : ℕ} {Ω : Type*} [Fintype Ω]
    {bk : BetheKernel Ω} {t : ℝ} (hk : SafeBetheKernel bk t) (g : RegPairing d n)
    (τ : Fin n → Ω × Ω) :
    partialConfigWeight (pairedBetheKernel bk) g t τ =
      partialConfigWeight bk g t (Prod.fst ∘ τ) * partialConfigWeight bk g t (Prod.snd ∘ τ) := by
  have hπ : ∀ p : Ω × Ω, ((pairedBetheKernel bk).π (t : ℂ) p).re =
      (bk.π (t : ℂ) p.1).re * (bk.π (t : ℂ) p.2).re := fun p => by
    rw [pairedBetheKernel_π, Complex.mul_re, hk.π_im p.1, hk.π_im p.2, mul_zero, sub_zero]
  have hM : ∀ p q : Ω × Ω, ((pairedBetheKernel bk).M (t : ℂ) p q).re =
      (bk.M (t : ℂ) p.1 q.1).re * (bk.M (t : ℂ) p.2 q.2).re := fun p q => by
    rw [pairedBetheKernel_M, Complex.mul_re, hk.M_im p.1 q.1, hk.M_im p.2 q.2, mul_zero, sub_zero]
  simp only [partialConfigWeight, partialEdgeWeight, hπ, Finset.prod_mul_distrib,
    Function.comp_apply]
  have hE : (∏ e ∈ partialPairingEdges g,
        Sym2.lift ⟨fun x y : RegHalfEdge d n =>
            ((pairedBetheKernel bk).M (t : ℂ) (τ x.1) (τ y.1)).re,
          fun _ _ => congrArg Complex.re ((pairedBetheKernel bk).M_symm (t : ℂ) _ _)⟩ e) =
      (∏ e ∈ partialPairingEdges g,
        Sym2.lift ⟨fun x y : RegHalfEdge d n => (bk.M (t : ℂ) (τ x.1).1 (τ y.1).1).re,
          fun _ _ => hk.M_symm _ _⟩ e) *
      (∏ e ∈ partialPairingEdges g,
        Sym2.lift ⟨fun x y : RegHalfEdge d n => (bk.M (t : ℂ) (τ x.1).2 (τ y.1).2).re,
          fun _ _ => hk.M_symm _ _⟩ e) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun e _ => by
      induction e using Sym2.ind with | _ x y => exact hM (τ x.1) (τ y.1)
  rw [hE]; ring

/-- Complex local second-moment sum `𝒵_{g,B}^{(2)}(z, w)` on a pairing `g` (Lemma 4.21). -/
@[expose] noncomputable def localSecondMomentPairing {d n : ℕ} {Ω : Type*}
    [Fintype Ω] [DecidableEq Ω] (bk : BetheKernel Ω) (B : Set (Ω → Ω → ℝ))
    (g : RegPairing d n) (z w : ℂ) : ℂ :=
  open scoped Classical in
  ∑ p ∈ Finset.univ.filter (fun p : (Fin n → Ω) × (Fin n → Ω) =>
      empiricalOverlap p.1 p.2 ∈ B),
    normConfigWeightPairing bk g z p.1 * normConfigWeightPairing bk g w p.2

/-- Real partial-pairing local second-moment sum `𝒵_{g,B}^{(2)}(t, t)` at real `t`. -/
@[expose] noncomputable def partialLocalSecondMoment {d n : ℕ} {Ω : Type*}
    [Fintype Ω] [DecidableEq Ω] (bk : BetheKernel Ω) (B : Set (Ω → Ω → ℝ))
    (g : RegPairing d n) (t : ℝ) : ℝ :=
  open scoped Classical in
  ∑ p ∈ Finset.univ.filter (fun p : (Fin n → Ω) × (Fin n → Ω) =>
      empiricalOverlap p.1 p.2 ∈ B),
    partialConfigWeight bk g t p.1 * partialConfigWeight bk g t p.2

/-- Expected complex local second moment `𝔼_{CM_{n,d}}[𝒵_{G,B}^{(2)}(z, w)]`. -/
@[expose] noncomputable def cmLocalSecondMoment (d n : ℕ) {Ω : Type*}
    [Fintype Ω] [DecidableEq Ω] (bk : BetheKernel Ω) (B : Set (Ω → Ω → ℝ))
    (z w : ℂ) : ℂ :=
  ∫ g, localSecondMomentPairing bk B g z w ∂cmMeasure d n

/-- Expected real local second moment `𝔼_{CM_{n,d}}[𝒵_{G,B}^{(2)}(t, t)]`. -/
@[expose] noncomputable def partialLocalSecondMomentMean (d n : ℕ) {Ω : Type*}
    [Fintype Ω] [DecidableEq Ω] (bk : BetheKernel Ω) (B : Set (Ω → Ω → ℝ))
    (t : ℝ) : ℝ :=
  ∫ g, partialLocalSecondMoment bk B g t ∂cmMeasure d n

theorem partialLocalSecondMoment_eq_re {d n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {bk : BetheKernel Ω} {t : ℝ} (hk : SafeBetheKernel bk t) (B : Set (Ω → Ω → ℝ))
    {g : RegPairing d n} (hg : SimpleGraph.IsPairing g) :
    partialLocalSecondMoment bk B g t = (localSecondMomentPairing bk B g (t : ℂ) (t : ℂ)).re := by
  classical
  simp only [partialLocalSecondMoment, localSecondMomentPairing, Complex.re_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have him : ∀ σ : Fin n → Ω, (normConfigWeightPairing bk g (t : ℂ) σ).im = 0 := fun σ => by
    have hR : ∀ z : ℂ, z.im = 0 → z = (z.re : ℂ) := fun z hz => Complex.ext rfl hz
    have h1 : (∏ v : Fin n, bk.π (t : ℂ) (σ v)) =
        ((∏ v : Fin n, (bk.π (t : ℂ) (σ v)).re : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]; exact Finset.prod_congr rfl fun v _ => hR _ (hk.π_im (σ v))
    have h2 : (∏ e ∈ pairingEdges g,
          Sym2.lift ⟨fun x y : RegHalfEdge d n => bk.M (t : ℂ) (σ x.1) (σ y.1),
            fun _ _ => bk.M_symm (t : ℂ) _ _⟩ e) =
        ((partialEdgeWeight bk g t σ : ℝ) : ℂ) := by
      rw [partialEdgeWeight, partialPairingEdges_eq_pairingEdges hg, Complex.ofReal_prod]
      exact Finset.prod_congr rfl fun e _ => by
        induction e using Sym2.ind with | _ x y => exact hR _ (hk.M_im (σ x.1) (σ y.1))
    rw [normConfigWeightPairing, h1, h2, ← Complex.ofReal_mul, Complex.ofReal_im]
  rw [Complex.mul_re, him p.1, him p.2, mul_zero, sub_zero,
    partialConfigWeight_eq_normConfigWeightPairing_re bk hg hk.P_real p.1,
    partialConfigWeight_eq_normConfigWeightPairing_re bk hg hk.P_real p.2]

theorem partialLocalSecondMoment_nonneg {d n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {bk : BetheKernel Ω} {t : ℝ} (hk : SafeBetheKernel bk t) (B : Set (Ω → Ω → ℝ))
    (g : RegPairing d n) : 0 ≤ partialLocalSecondMoment bk B g t := by
  classical
  exact Finset.sum_nonneg fun p _ =>
    mul_nonneg (hk.partialConfigWeight_nonneg g p.1) (hk.partialConfigWeight_nonneg g p.2)

theorem partialLocalSecondMoment_le_sq {d n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {bk : BetheKernel Ω} {t : ℝ} (hk : SafeBetheKernel bk t) (B : Set (Ω → Ω → ℝ))
    (g : RegPairing d n) :
    partialLocalSecondMoment bk B g t ≤ (partialPartitionFn bk g t) ^ 2 := by
  classical
  have hsq : (partialPartitionFn bk g t) ^ 2 =
      ∑ p : (Fin n → Ω) × (Fin n → Ω),
        partialConfigWeight bk g t p.1 * partialConfigWeight bk g t p.2 := by
    rw [sq, partialPartitionFn, Finset.sum_mul_sum, Fintype.sum_prod_type]
  rw [hsq, partialLocalSecondMoment]
  exact Finset.sum_le_univ_sum_of_nonneg fun p =>
    mul_nonneg (hk.partialConfigWeight_nonneg g p.1) (hk.partialConfigWeight_nonneg g p.2)

theorem partialLocalSecondMoment_eq_sum_pairs {d n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (bk : BetheKernel Ω) (B : Set (Ω → Ω → ℝ)) (g : RegPairing d n) (t : ℝ) :
    open scoped Classical in
    partialLocalSecondMoment bk B g t =
      ∑ τ : Fin n → Ω × Ω,
        if empiricalOverlap (Prod.fst ∘ τ) (Prod.snd ∘ τ) ∈ B then
          partialConfigWeight bk g t (Prod.fst ∘ τ) * partialConfigWeight bk g t (Prod.snd ∘ τ)
        else 0 := by
  classical
  rw [partialLocalSecondMoment, Finset.sum_filter]
  let e : (Fin n → Ω × Ω) ≃ (Fin n → Ω) × (Fin n → Ω) :=
    ⟨fun τ => (Prod.fst ∘ τ, Prod.snd ∘ τ), fun p v => (p.1 v, p.2 v),
      fun _ => rfl, fun _ => rfl⟩
  exact (Fintype.sum_equiv e _ _ fun _ => rfl).symm

theorem partialLocalSecondMomentMean_eq_re {d n : ℕ} (heven : Even (d * n))
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {bk : BetheKernel Ω} {t : ℝ}
    (hk : SafeBetheKernel bk t) (B : Set (Ω → Ω → ℝ)) :
    partialLocalSecondMomentMean d n bk B t =
      (cmLocalSecondMoment d n bk B (t : ℂ) (t : ℂ)).re := by
  have hj : 2 * (d * n / 2) ≤ d * n := by rcases heven with ⟨k, hk'⟩; omega
  have hcm_eq : cmPartialMeasure d n (d * n / 2) = cmMeasure d n :=
    cmPartialMeasure_max_eq_cmMeasure heven
  have hprob : IsProbabilityMeasure (cmMeasure d n) := by
    rw [← hcm_eq]; exact isProbabilityMeasure_cmPartialMeasure hj
  rw [partialLocalSecondMomentMean, cmLocalSecondMoment,
    integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite, Complex.re_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases hg : SimpleGraph.IsPairing g
  · rw [smul_eq_mul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, partialLocalSecondMoment_eq_re hk B hg]
  · have h0 : (cmMeasure d n).real {g} = 0 := by
      rw [cmMeasure, SimpleGraph.configPairingMeasure_def, Measure.real,
        Finset.uniformOn_coe_finset_apply_singleton]
      simp [SimpleGraph.mem_pairingFinset, hg]
    simp [h0]

/-- Paired tilted law `ℚ_B` on `RegPairing d n × (Fin n → Ω × Ω)` (Appendix E.4, Step 1–2):
point weight proportional to `(cmMeasure d n).real {g} * w_g(σ, t) * w_g(σ', t) * 1_{ρ(σ, σ') ∈ B}`.
-/
@[expose] noncomputable def pairedLocalMeasure (d n : ℕ) {Ω : Type*}
    [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω]
    (bk : BetheKernel Ω) (B : Set (Ω → Ω → ℝ)) (t : ℝ) :
    Measure (RegPairing d n × (Fin n → Ω × Ω)) :=
  open scoped Classical in
  Measure.sum fun x : RegPairing d n × (Fin n → Ω × Ω) =>
    ENNReal.ofReal
      (if empiricalOverlap (Prod.fst ∘ x.2) (Prod.snd ∘ x.2) ∈ B then
        (cmMeasure d n).real {x.1} *
          (partialConfigWeight bk x.1 t (Prod.fst ∘ x.2) *
            partialConfigWeight bk x.1 t (Prod.snd ∘ x.2)) /
          partialLocalSecondMomentMean d n bk B t
      else 0) • Measure.dirac x

/-- Paired profile center `p* = (π(t) ⊗ π(t), d (P(t) ⊗ P(t)), 0)` on `Ω × Ω`. -/
@[expose] noncomputable def pairedProfileCenter (d : ℕ) {Ω : Type*} [Fintype Ω]
    (bk : BetheKernel Ω) (t : ℝ) : PairingProfile (Ω × Ω) where
  ρ p := (bk.π (t : ℂ) p.1).re * (bk.π (t : ℂ) p.2).re
  W p q := (d : ℝ) * ((bk.P (t : ℂ) p.1 q.1).re * (bk.P (t : ℂ) p.2 q.2).re)
  u _ := 0

theorem pairedLocalMeasure_real_singleton {d n : ℕ} {Ω : Type*}
    [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {bk : BetheKernel Ω} {t : ℝ} (hk : SafeBetheKernel bk t) {B : Set (Ω → Ω → ℝ)}
    (hS_pos : 0 < partialLocalSecondMomentMean d n bk B t)
    (x : RegPairing d n × (Fin n → Ω × Ω)) :
    open scoped Classical in
    (pairedLocalMeasure d n bk B t).real {x} =
      if empiricalOverlap (Prod.fst ∘ x.2) (Prod.snd ∘ x.2) ∈ B then
        (cmMeasure d n).real {x.1} *
          (partialConfigWeight bk x.1 t (Prod.fst ∘ x.2) *
            partialConfigWeight bk x.1 t (Prod.snd ∘ x.2)) /
          partialLocalSecondMomentMean d n bk B t
      else 0 := by
  classical
  rw [Measure.real, pairedLocalMeasure, Measure.sum_apply _ (MeasurableSet.singleton _),
    tsum_fintype, Finset.sum_eq_single x]
  · simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (MeasurableSet.singleton _),
      Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply, mul_one]
    exact ENNReal.toReal_ofReal (by
      split_ifs
      · exact div_nonneg (mul_nonneg measureReal_nonneg
          (mul_nonneg (hk.partialConfigWeight_nonneg _ _) (hk.partialConfigWeight_nonneg _ _)))
          hS_pos.le
      · exact le_rfl)
  · intro y _ hy
    simp [Measure.dirac_apply' _ (MeasurableSet.singleton _), hy]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem isProbabilityMeasure_pairedLocalMeasure {d n : ℕ} (heven : Even (d * n))
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω]
    {bk : BetheKernel Ω} {t : ℝ} (hk : SafeBetheKernel bk t) {B : Set (Ω → Ω → ℝ)}
    (hS_pos : 0 < partialLocalSecondMomentMean d n bk B t) :
    IsProbabilityMeasure (pairedLocalMeasure d n bk B t) := by
  classical
  have hj : 2 * (d * n / 2) ≤ d * n := by rcases heven with ⟨k, hk'⟩; omega
  have hcm_eq : cmPartialMeasure d n (d * n / 2) = cmMeasure d n :=
    cmPartialMeasure_max_eq_cmMeasure heven
  have hprob_cm : IsProbabilityMeasure (cmMeasure d n) := by
    rw [← hcm_eq]; exact isProbabilityMeasure_cmPartialMeasure hj
  constructor
  rw [pairedLocalMeasure, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => by
    split_ifs
    · exact div_nonneg (mul_nonneg measureReal_nonneg
        (mul_nonneg (hk.partialConfigWeight_nonneg _ _) (hk.partialConfigWeight_nonneg _ _)))
        hS_pos.le
    · exact le_rfl)]
  have hsum1 : (∑ x : RegPairing d n × (Fin n → Ω × Ω),
      if empiricalOverlap (Prod.fst ∘ x.2) (Prod.snd ∘ x.2) ∈ B then
        (cmMeasure d n).real {x.1} *
          (partialConfigWeight bk x.1 t (Prod.fst ∘ x.2) *
            partialConfigWeight bk x.1 t (Prod.snd ∘ x.2)) /
          partialLocalSecondMomentMean d n bk B t
      else 0) = 1 := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ g : RegPairing d n,
        (∑ τ : Fin n → Ω × Ω,
          if empiricalOverlap (Prod.fst ∘ τ) (Prod.snd ∘ τ) ∈ B then
            (cmMeasure d n).real {g} *
              (partialConfigWeight bk g t (Prod.fst ∘ τ) *
                partialConfigWeight bk g t (Prod.snd ∘ τ)) /
              partialLocalSecondMomentMean d n bk B t
          else 0) =
        (cmMeasure d n).real {g} * partialLocalSecondMoment bk B g t /
          partialLocalSecondMomentMean d n bk B t := fun g => by
      rw [partialLocalSecondMoment_eq_sum_pairs, Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun τ _ => by split_ifs <;> simp
    simp_rw [hinner, ← Finset.sum_div]
    have hnum : ∑ g : RegPairing d n, (cmMeasure d n).real {g} *
        partialLocalSecondMoment bk B g t = partialLocalSecondMomentMean d n bk B t := by
      rw [partialLocalSecondMomentMean, integral_fintype Integrable.of_finite]
      rfl
    rw [hnum, div_self hS_pos.ne']
  rw [hsum1, ENNReal.ofReal_one]

theorem pairedLocalMeasure_supp_isPartialPairing {d n : ℕ} {Ω : Type*}
    [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {bk : BetheKernel Ω} {t : ℝ} (hk : SafeBetheKernel bk t) {B : Set (Ω → Ω → ℝ)}
    (hS_pos : 0 < partialLocalSecondMomentMean d n bk B t)
    (y : RegPairing d n × (Fin n → Ω × Ω))
    (hy : 0 < (pairedLocalMeasure d n bk B t).real {y}) :
    IsPartialPairing y.1 := by
  classical
  rw [pairedLocalMeasure_real_singleton hk hS_pos] at hy
  split_ifs at hy with hB
  · have hcm_ne : (cmMeasure d n).real {y.1} ≠ 0 := fun h0 => by simp [h0] at hy
    have hgP : SimpleGraph.IsPairing y.1 := by
      by_contra hnot
      apply hcm_ne
      rw [cmMeasure, SimpleGraph.configPairingMeasure_def, Measure.real,
        Finset.uniformOn_coe_finset_apply_singleton]
      simp [SimpleGraph.mem_pairingFinset, hnot]
    exact IsPartialPairing.of_isPairing hgP
  · linarith

/-- Under `ℚ_B`, the point mass of `(g, τ)` depends only on its paired integer profile
`intProfileOf g τ` on `Ω × Ω`. -/
theorem pairedLocalMeasure_profile_uniform {d n : ℕ} (heven : Even (d * n))
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {bk : BetheKernel Ω} {t : ℝ} (hk : SafeBetheKernel bk t) {B : Set (Ω → Ω → ℝ)}
    (hS_pos : 0 < partialLocalSecondMomentMean d n bk B t)
    {y₁ y₂ : RegPairing d n × (Fin n → Ω × Ω)}
    (hg₁ : IsPartialPairing y₁.1) (hg₂ : IsPartialPairing y₂.1)
    (hp : intProfileOf y₁.1 y₁.2 = intProfileOf y₂.1 y₂.2) :
    (pairedLocalMeasure d n bk B t).real {y₁} =
      (pairedLocalMeasure d n bk B t).real {y₂} := by
  classical
  rw [pairedLocalMeasure_real_singleton hk hS_pos, pairedLocalMeasure_real_singleton hk hS_pos]
  have hov : empiricalOverlap (Prod.fst ∘ y₁.2) (Prod.snd ∘ y₁.2) =
      empiricalOverlap (Prod.fst ∘ y₂.2) (Prod.snd ∘ y₂.2) := by
    ext a b
    have hcard : ∀ τ : Fin n → Ω × Ω,
        (∑ v : Fin n, if (Prod.fst ∘ τ) v = a ∧ (Prod.snd ∘ τ) v = b then (1 : ℝ) else 0) =
          (#(Finset.univ.filter fun v : Fin n => τ v = (a, b)) : ℝ) := fun τ => by
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun v _ => by
        simp [Function.comp_apply, Prod.ext_iff]
    simp only [empiricalOverlap, hcard]
    have hv : (intProfileOf y₁.1 y₁.2).vCount (a, b) = (intProfileOf y₂.1 y₂.2).vCount (a, b) :=
      congrFun (congrArg IntProfile.vCount hp) (a, b)
    exact congrArg (fun k : ℕ => (1 / (Fintype.card (Fin n) : ℝ)) * (k : ℝ)) hv
  have hcm_eq : (cmMeasure d n).real {y₁.1} = (cmMeasure d n).real {y₂.1} := by
    have hj : 2 * (d * n / 2) = Fintype.card (RegHalfEdge d n) := by
      simp only [RegHalfEdge, SimpleGraph.card_halfEdge, Finset.sum_const, Finset.card_fin,
        smul_eq_mul, mul_comm n d]; rcases heven with ⟨k, hk'⟩; omega
    have htot : ∀ (g : RegPairing d n) (τ : Fin n → Ω × Ω),
        #(Finset.univ.filter fun x : RegHalfEdge d n => g x ≠ x) =
          ∑ p : Ω × Ω, ∑ q : Ω × Ω, (intProfileOf g τ).eCount p q := fun g τ => by
      rw [Finset.card_eq_sum_card_fiberwise
        (f := fun x : RegHalfEdge d n => (τ x.1, τ (g x).1)) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _), Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
        congrArg Finset.card (by ext x; simp)
    rw [← cmPartialMeasure_max_eq_cmMeasure heven]
    simp only [cmPartialMeasure, Measure.real, Finset.uniformOn_coe_finset_apply_singleton,
      mem_partialPairingFinset, IsPartialPairingJ, hg₁, hg₂, true_and, htot y₁.1 y₁.2,
      htot y₂.1 y₂.2, hp]
  have hwt_eq : partialConfigWeight bk y₁.1 t (Prod.fst ∘ y₁.2) *
        partialConfigWeight bk y₁.1 t (Prod.snd ∘ y₁.2) =
      partialConfigWeight bk y₂.1 t (Prod.fst ∘ y₂.2) *
        partialConfigWeight bk y₂.1 t (Prod.snd ∘ y₂.2) := by
    rw [← partialConfigWeight_pairedBetheKernel_eq_mul hk,
      ← partialConfigWeight_pairedBetheKernel_eq_mul hk]
    have hM_nn : ∀ p q : Ω × Ω, 0 ≤ ((pairedBetheKernel bk).M (t : ℂ) p q).re := fun p q => by
      rw [pairedBetheKernel_M, Complex.mul_re, hk.M_im p.1 q.1, hk.M_im p.2 q.2, mul_zero, sub_zero]
      exact mul_nonneg (hk.M_nonneg p.1 q.1) (hk.M_nonneg p.2 q.2)
    have hπprod : (∏ v : Fin n, ((pairedBetheKernel bk).π (t : ℂ) (y₁.2 v)).re) =
        ∏ v : Fin n, ((pairedBetheKernel bk).π (t : ℂ) (y₂.2 v)).re := by
      have hfib : ∀ τ : Fin n → Ω × Ω,
          (∏ v : Fin n, ((pairedBetheKernel bk).π (t : ℂ) (τ v)).re) =
            ∏ p : Ω × Ω, ((pairedBetheKernel bk).π (t : ℂ) p).re ^
              #(Finset.univ.filter fun v : Fin n => τ v = p) := fun τ => by
        rw [← Finset.prod_fiberwise_of_maps_to (t := Finset.univ) (g := τ)
          (fun _ _ => Finset.mem_univ _)]
        exact Finset.prod_congr rfl fun p _ => by
          rw [Finset.prod_congr rfl fun v hv => by rw [(Finset.mem_filter.mp hv).2],
            Finset.prod_const]
      rw [hfib y₁.2, hfib y₂.2]
      exact Finset.prod_congr rfl fun p _ =>
        congrArg (_ ^ ·) (congrFun (congrArg IntProfile.vCount hp) p)
    have hMprod : partialEdgeWeight (pairedBetheKernel bk) y₁.1 t y₁.2 =
        partialEdgeWeight (pairedBetheKernel bk) y₂.1 t y₂.2 := by
      have hsq : ∀ (g : RegPairing d n) (τ : Fin n → Ω × Ω), IsPartialPairing g →
          (partialEdgeWeight (pairedBetheKernel bk) g t τ) ^ 2 =
            ∏ p : Ω × Ω, ∏ q : Ω × Ω,
              ((pairedBetheKernel bk).M (t : ℂ) p q).re ^ (intProfileOf g τ).eCount p q :=
        fun g τ hg => by
          have hfib : (∏ x ∈ Finset.univ.filter (fun x : RegHalfEdge d n => g x ≠ x),
                ((pairedBetheKernel bk).M (t : ℂ) (τ x.1) (τ (g x).1)).re) =
              (partialEdgeWeight (pairedBetheKernel bk) g t τ) ^ 2 := by
            rw [partialEdgeWeight, sq, ← Finset.prod_mul_distrib,
              ← Finset.prod_fiberwise_of_maps_to
                (s := Finset.univ.filter fun x : RegHalfEdge d n => g x ≠ x)
                (g := fun x => s(x, g x)) (t := partialPairingEdges g)
                (fun x hx => Finset.mem_image_of_mem _ hx)]
            refine Finset.prod_congr rfl fun e he => ?_
            rcases mem_partialPairingEdges_iff.mp he with ⟨a, ha, rfl⟩
            have hset : (Finset.univ.filter fun x : RegHalfEdge d n => g x ≠ x).filter
                (fun x => s(x, g x) = s(a, g a)) = {a, g a} := by
              ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Finset.mem_singleton, Sym2.eq_iff]
              exact ⟨fun ⟨_, h⟩ => h.elim (fun ⟨h, _⟩ => .inl h) (fun ⟨h, _⟩ => .inr h),
                fun h => h.elim (fun h => ⟨h ▸ ha, .inl ⟨h, by rw [h]⟩⟩)
                  (fun h => ⟨by rw [h, hg a]; exact ha.symm, .inr ⟨h, by rw [h, hg a]⟩⟩)⟩
            rw [hset, Finset.prod_pair ha.symm, Sym2.lift_mk, hg a,
              congrArg Complex.re ((pairedBetheKernel bk).M_symm (t : ℂ) (τ (g a).1) (τ a.1))]
          rw [← hfib, ← Finset.prod_fiberwise_of_maps_to (t := Finset.univ)
            (g := fun x : RegHalfEdge d n => (τ x.1, τ (g x).1)) (fun _ _ => Finset.mem_univ _),
            Fintype.prod_prod_type]
          refine Finset.prod_congr rfl fun p _ => Finset.prod_congr rfl fun q _ => ?_
          rw [Finset.prod_congr rfl fun x hx => by
            have := Prod.mk.inj (Finset.mem_filter.mp hx).2; rw [this.1, this.2], Finset.prod_const]
          exact congrArg (_ ^ ·) (congrArg Finset.card (by ext x; simp))
      have hnn : ∀ (g : RegPairing d n) (τ : Fin n → Ω × Ω),
          0 ≤ partialEdgeWeight (pairedBetheKernel bk) g t τ := fun g τ =>
        Finset.prod_nonneg fun e _ => by induction e using Sym2.ind with | _ _ _ => exact hM_nn _ _
      have heq2 : (partialEdgeWeight (pairedBetheKernel bk) y₁.1 t y₁.2) ^ 2 =
          (partialEdgeWeight (pairedBetheKernel bk) y₂.1 t y₂.2) ^ 2 := by
        rw [hsq y₁.1 y₁.2 hg₁, hsq y₂.1 y₂.2 hg₂, hp]
      nlinarith [sq_abs (partialEdgeWeight (pairedBetheKernel bk) y₁.1 t y₁.2),
        sq_abs (partialEdgeWeight (pairedBetheKernel bk) y₂.1 t y₂.2),
        hnn y₁.1 y₁.2, hnn y₂.1 y₂.2]
    simp only [partialConfigWeight, hπprod, hMprod]
  rw [hov, hcm_eq, hwt_eq]

theorem pairedLocalMeasure_integral_fst {d n : ℕ} (heven : Even (d * n))
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {bk : BetheKernel Ω} {t : ℝ} (hk : SafeBetheKernel bk t) {B : Set (Ω → Ω → ℝ)}
    (hS_pos : 0 < partialLocalSecondMomentMean d n bk B t) (f : RegPairing d n → ℝ) :
    ∫ y, f y.1 ∂pairedLocalMeasure d n bk B t =
      (∫ g, partialLocalSecondMoment bk B g t * f g ∂cmMeasure d n) /
        partialLocalSecondMomentMean d n bk B t := by
  classical
  have hprob_q := isProbabilityMeasure_pairedLocalMeasure heven hk hS_pos
  have hj : 2 * (d * n / 2) ≤ d * n := by rcases heven with ⟨k, hk'⟩; omega
  have hprob_cm : IsProbabilityMeasure (cmMeasure d n) := by
    rw [← cmPartialMeasure_max_eq_cmMeasure heven]; exact isProbabilityMeasure_cmPartialMeasure hj
  rw [integral_fintype Integrable.of_finite, Fintype.sum_prod_type,
    integral_fintype Integrable.of_finite, Finset.sum_div]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp_rw [smul_eq_mul, pairedLocalMeasure_real_singleton hk hS_pos]
  rw [partialLocalSecondMoment_eq_sum_pairs, Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun τ _ => ?_
  split_ifs <;> ring

theorem pairedLocalMeasure_real_fst {d n : ℕ} (heven : Even (d * n))
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {bk : BetheKernel Ω} {t : ℝ} (hk : SafeBetheKernel bk t) {B : Set (Ω → Ω → ℝ)}
    (hS_pos : 0 < partialLocalSecondMomentMean d n bk B t) (E : Set (RegPairing d n)) :
    open scoped Classical in
    (pairedLocalMeasure d n bk B t).real {y | y.1 ∈ E} =
      (∫ g, (if g ∈ E then partialLocalSecondMoment bk B g t else 0) ∂cmMeasure d n) /
        partialLocalSecondMomentMean d n bk B t := by
  classical
  have hprob_q := isProbabilityMeasure_pairedLocalMeasure heven hk hS_pos
  have h1 : (pairedLocalMeasure d n bk B t).real {y | y.1 ∈ E} =
      ∫ y, (if y.1 ∈ E then (1 : ℝ) else 0) ∂pairedLocalMeasure d n bk B t := by
    rw [← integral_indicator_one (μ := pairedLocalMeasure d n bk B t)
      (s := {y | y.1 ∈ E}) MeasurableSet.of_discrete]
    exact integral_congr_ae (Eventually.of_forall fun y => by
      by_cases h : y.1 ∈ E <;> simp [Set.indicator, h])
  rw [h1, pairedLocalMeasure_integral_fst heven hk hS_pos (fun g => if g ∈ E then (1 : ℝ) else 0)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun g => by dsimp only; split_ifs <;> simp)

private lemma measureReal_finset_eq_sum {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsFiniteMeasure μ] (s : Finset α) :
    μ.real (s : Set α) = ∑ x ∈ s, μ.real {x} := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      rw [Finset.coe_insert, Set.insert_eq, measureReal_union
        (Set.disjoint_singleton_left.mpr (by simpa using ha))
        (Finset.finite_toSet t).measurableSet, Finset.sum_insert ha, ih]

/-- **Step 1 of Appendix E.4 (Eq. `eq:central-pair-cutoff-mass`, Paley–Zygmund)**:
under `ℚ_B`, whenever `C_n = 𝔼[𝒵_B^{(2)}] / a_n^2 ≤ C_*` and
`η_n = 𝔼_{ℚ_n}[μ_G^{⊗2}(ρ ∉ B)] ≤ 1 / 2`, we have
`ℙ_{ℚ_B}(log (𝒵_G(x) / a_n(x)) ≤ log (4 C_*)) ≥ 1 / (16 C_*)`
with explicit `x`-uniform constants `M = 4 C_*` and `c = 1 / (16 C_*)`. -/
theorem paley_zygmund_cutoff_mass {d n : ℕ} (heven : Even (d * n))
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {bk : BetheKernel Ω} {x : ℝ} (hk : SafeBetheKernel bk x) (B : Set (Ω → Ω → ℝ))
    {C_star : ℝ} (hC_pos : 0 < C_star)
    (hS_pos : 0 < partialLocalSecondMomentMean d n bk B x)
    (hCn_le : partialLocalSecondMomentMean d n bk B x /
        (partialFirstMoment d n (d * n / 2) bk x) ^ 2 ≤ C_star)
    (hη_le : open scoped Classical in
      (∫ y, (∑ τ : Fin n → Ω,
        if empiricalOverlap y.2 τ ∉ B then partialGibbsProb bk y.1 x τ else 0)
        ∂plantedMeasure d n bk x) ≤ 1 / 2) :
    1 / (16 * C_star) ≤
      (pairedLocalMeasure d n bk B x).real
        {y | Real.log (partialPartitionFn bk y.1 x /
            partialFirstMoment d n (d * n / 2) bk x) ≤ Real.log (4 * C_star)} := by
  classical
  have hj : 2 * (d * n / 2) ≤ d * n := by rcases heven with ⟨k, hk'⟩; omega
  have hcm_eq : cmPartialMeasure d n (d * n / 2) = cmMeasure d n :=
    cmPartialMeasure_max_eq_cmMeasure heven
  have hprob_cm : IsProbabilityMeasure (cmMeasure d n) := by
    rw [← hcm_eq]; exact isProbabilityMeasure_cmPartialMeasure hj
  have ha_pos : 0 < partialFirstMoment d n (d * n / 2) bk x := hk.partialFirstMoment_pos heven
  have hprob_q : IsProbabilityMeasure (plantedMeasure d n bk x) :=
    isProbabilityMeasure_plantedPartialMeasure hk.π_nonneg hk.M_nonneg ha_pos
  have hprob_qB : IsProbabilityMeasure (pairedLocalMeasure d n bk B x) :=
    isProbabilityMeasure_pairedLocalMeasure heven hk hS_pos
  let a := partialFirstMoment d n (d * n / 2) bk x
  let S := partialLocalSecondMomentMean d n bk B x
  let Cn := S / a ^ 2
  have hCn_pos : 0 < Cn := div_pos hS_pos (pow_pos ha_pos 2)
  let V : RegPairing d n → ℝ := fun g => a / partialPartitionFn bk g x
  -- Express `η_n` in terms of `(Z^2 - Z_B^{(2)}) / Z`.
  have hη_eq : (∫ y, (∑ τ : Fin n → Ω,
        if empiricalOverlap y.2 τ ∉ B then partialGibbsProb bk y.1 x τ else 0)
        ∂plantedMeasure d n bk x) =
      1 - (∫ g, partialLocalSecondMoment bk B g x / partialPartitionFn bk g x ∂cmMeasure d n) /
        a := by
    have h1 : (∫ y, (∑ τ : Fin n → Ω,
          if empiricalOverlap y.2 τ ∉ B then partialGibbsProb bk y.1 x τ else 0)
          ∂plantedMeasure d n bk x) =
        (∫ g, ((partialPartitionFn bk g x) ^ 2 - partialLocalSecondMoment bk B g x) /
          partialPartitionFn bk g x ∂cmMeasure d n) / a := by
      rw [integral_fintype Integrable.of_finite, Fintype.sum_prod_type,
        integral_fintype Integrable.of_finite, Finset.sum_div]
      refine Finset.sum_congr rfl fun g _ => ?_
      have hZ_ne : partialPartitionFn bk g x ≠ 0 := (hk.partialPartitionFn_pos g).ne'
      simp_rw [smul_eq_mul, plantedMeasure,
        plantedPartialMeasure_real_singleton hk.π_nonneg hk.M_nonneg ha_pos, hcm_eq]
      have hcompl : (∑ σ : Fin n → Ω, ∑ τ : Fin n → Ω,
            if empiricalOverlap σ τ ∉ B then
              partialConfigWeight bk g x σ * partialConfigWeight bk g x τ
            else 0) =
          (partialPartitionFn bk g x) ^ 2 - partialLocalSecondMoment bk B g x := by
        have hsq : (partialPartitionFn bk g x) ^ 2 =
            ∑ p : (Fin n → Ω) × (Fin n → Ω),
              partialConfigWeight bk g x p.1 * partialConfigWeight bk g x p.2 := by
          rw [sq, partialPartitionFn, Finset.sum_mul_sum, Fintype.sum_prod_type]
        rw [hsq, partialLocalSecondMoment, ← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun p : (Fin n → Ω) × (Fin n → Ω) => empiricalOverlap p.1 p.2 ∈ B)]
        have hcomp : ∑ p ∈ Finset.univ.filter (fun p : (Fin n → Ω) × (Fin n → Ω) =>
              ¬ empiricalOverlap p.1 p.2 ∈ B),
              partialConfigWeight bk g x p.1 * partialConfigWeight bk g x p.2 =
            ∑ σ : Fin n → Ω, ∑ τ : Fin n → Ω,
              if empiricalOverlap σ τ ∉ B then
                partialConfigWeight bk g x σ * partialConfigWeight bk g x τ
              else 0 := by
          rw [Finset.sum_filter, Fintype.sum_prod_type]
        linarith
      have hlhs : (∑ σ : Fin n → Ω, (cmMeasure d n).real {g} *
            partialConfigWeight bk g x σ / a *
            ∑ τ : Fin n → Ω, if empiricalOverlap σ τ ∉ B then
              partialGibbsProb bk g x τ else 0) =
          (cmMeasure d n).real {g} / (a * partialPartitionFn bk g x) *
            ∑ σ : Fin n → Ω, ∑ τ : Fin n → Ω,
              if empiricalOverlap σ τ ∉ B then
                partialConfigWeight bk g x σ * partialConfigWeight bk g x τ
              else 0 := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
        simp only [partialGibbsProb, hZ_ne, ↓reduceIte]
        split_ifs <;> ring
      rw [hlhs, hcompl]; field_simp [ha_pos.ne', hZ_ne]
    rw [h1]
    have hsplit : (∫ g, ((partialPartitionFn bk g x) ^ 2 - partialLocalSecondMoment bk B g x) /
          partialPartitionFn bk g x ∂cmMeasure d n) =
        a - ∫ g, partialLocalSecondMoment bk B g x / partialPartitionFn bk g x ∂cmMeasure d n := by
      have ha_eq : ∫ g, partialPartitionFn bk g x ∂cmMeasure d n = a := by
        dsimp only [a]; rw [partialFirstMoment, hcm_eq]
      rw [← ha_eq, ← integral_sub Integrable.of_finite Integrable.of_finite]
      refine integral_congr_ae (Eventually.of_forall fun g => ?_)
      have hZ_ne : partialPartitionFn bk g x ≠ 0 := (hk.partialPartitionFn_pos g).ne'
      field_simp [hZ_ne]
    rw [hsplit, sub_div, div_self ha_pos.ne']
  -- Compute `𝔼_{ℚ_B}[V]` and bound `𝔼_{ℚ_B}[V^2]`.
  have hEV : (1 / 2) / Cn ≤ ∫ y, V y.1 ∂pairedLocalMeasure d n bk B x := by
    rw [pairedLocalMeasure_integral_fst heven hk hS_pos]
    have hrew : (∫ g, partialLocalSecondMoment bk B g x * V g ∂cmMeasure d n) / S =
        ((∫ g, partialLocalSecondMoment bk B g x / partialPartitionFn bk g x ∂cmMeasure d n) / a) /
          Cn := by
      have h1 : (∫ g, partialLocalSecondMoment bk B g x * V g ∂cmMeasure d n) =
          a * ∫ g, partialLocalSecondMoment bk B g x / partialPartitionFn bk g x
            ∂cmMeasure d n := by
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun g => by dsimp only [V]; ring)
      rw [h1]; dsimp only [Cn]; field_simp [ha_pos.ne', hS_pos.ne']
    rw [hrew]
    exact div_le_div_of_nonneg_right (by linarith) hCn_pos.le
  have hEV2 : ∫ y, (V y.1) ^ 2 ∂pairedLocalMeasure d n bk B x ≤ 1 / Cn := by
    rw [pairedLocalMeasure_integral_fst heven hk hS_pos (fun g => (V g) ^ 2)]
    have hle : ∫ g, partialLocalSecondMoment bk B g x * (V g) ^ 2 ∂cmMeasure d n ≤ a ^ 2 := by
      have hpt : ∀ g, partialLocalSecondMoment bk B g x * (V g) ^ 2 ≤ a ^ 2 := fun g => by
        dsimp only [V]
        rw [div_pow, mul_div_assoc', mul_comm (partialLocalSecondMoment bk B g x), mul_div_assoc]
        have hrat : partialLocalSecondMoment bk B g x / (partialPartitionFn bk g x) ^ 2 ≤ 1 :=
          (div_le_one (pow_pos (hk.partialPartitionFn_pos g) 2)).mpr
            (partialLocalSecondMoment_le_sq hk B g)
        simpa using mul_le_mul_of_nonneg_left hrat (sq_nonneg a)
      calc ∫ g, partialLocalSecondMoment bk B g x * (V g) ^ 2 ∂cmMeasure d n
          ≤ ∫ _g, a ^ 2 ∂cmMeasure d n :=
            integral_mono Integrable.of_finite Integrable.of_finite hpt
        _ = a ^ 2 := by rw [integral_const, probReal_univ, one_smul]
    calc (∫ g, partialLocalSecondMoment bk B g x * (V g) ^ 2 ∂cmMeasure d n) / S
        ≤ a ^ 2 / S := div_le_div_of_nonneg_right hle hS_pos.le
      _ = 1 / Cn := by dsimp only [Cn]; field_simp [ha_pos.ne', hS_pos.ne']
  -- Paley–Zygmund via Cauchy–Schwarz on `A₀ = {y | 1 / (4 * Cn) ≤ V y.1} ⊆ A`.
  let A₀ : Set (RegPairing d n × (Fin n → Ω × Ω)) := {y | 1 / (4 * Cn) ≤ V y.1}
  let A : Set (RegPairing d n × (Fin n → Ω × Ω)) := {y | 1 / (4 * C_star) ≤ V y.1}
  have hA₀_sub : A₀ ⊆ A := fun y hy => by
    have hle : 1 / (4 * C_star) ≤ 1 / (4 * Cn) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    exact hle.trans hy
  have hA_eq : A = {y | Real.log (partialPartitionFn bk y.1 x / a) ≤ Real.log (4 * C_star)} := by
    ext y
    have hZ_pos : 0 < partialPartitionFn bk y.1 x := hk.partialPartitionFn_pos y.1
    simp only [A, Set.mem_ofPred_eq, V]
    rw [Real.log_le_log_iff (div_pos hZ_pos ha_pos) (by positivity),
      div_le_iff₀ ha_pos, div_le_div_iff₀ (by positivity) hZ_pos, one_mul]
    constructor <;> intro h <;> linarith
  rw [← hA_eq]
  have hsplit_EV : ∫ y, V y.1 ∂pairedLocalMeasure d n bk B x ≤
      1 / (4 * Cn) +
        Real.sqrt ((∫ y, (V y.1) ^ 2 ∂pairedLocalMeasure d n bk B x) *
          (pairedLocalMeasure d n bk B x).real A₀) := by
    let p (y : RegPairing d n × (Fin n → Ω × Ω)) : ℝ := (pairedLocalMeasure d n bk B x).real {y}
    have hp_nn : ∀ y, 0 ≤ p y := fun _ => measureReal_nonneg
    have hp_sum : ∑ y, p y = 1 := by simp [p]
    have h1 : ∫ y, V y.1 ∂pairedLocalMeasure d n bk B x =
        (∑ y ∈ Finset.univ.filter (fun y => y ∉ A₀), p y * V y.1) +
        (∑ y ∈ Finset.univ.filter (fun y => y ∈ A₀), p y * V y.1) := by
      rw [integral_fintype Integrable.of_finite]
      simpa only [smul_eq_mul, add_comm] using
        (Finset.sum_filter_add_sum_filter_not Finset.univ (fun y => y ∈ A₀)
          (fun y => p y * V y.1)).symm
    have hAc : ∑ y ∈ Finset.univ.filter (fun y => y ∉ A₀), p y * V y.1 ≤ 1 / (4 * Cn) := by
      calc ∑ y ∈ Finset.univ.filter (fun y => y ∉ A₀), p y * V y.1
          ≤ ∑ y ∈ Finset.univ.filter (fun y => y ∉ A₀), p y * (1 / (4 * Cn)) :=
            Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left
              (not_le.mp (Finset.mem_filter.mp hy).2).le (hp_nn y)
        _ = (∑ y ∈ Finset.univ.filter (fun y => y ∉ A₀), p y) * (1 / (4 * Cn)) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * (1 / (4 * Cn)) := mul_le_mul_of_nonneg_right
            ((Finset.sum_le_univ_sum_of_nonneg hp_nn).trans_eq hp_sum) (by positivity)
        _ = 1 / (4 * Cn) := one_mul _
    have hCS : (∑ y ∈ Finset.univ.filter (fun y => y ∈ A₀), p y * V y.1) ^ 2 ≤
        (∫ y, (V y.1) ^ 2 ∂pairedLocalMeasure d n bk B x) *
          (pairedLocalMeasure d n bk B x).real A₀ := by
      let S_A := Finset.univ.filter fun y : RegPairing d n × (Fin n → Ω × Ω) => y ∈ A₀
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq S_A
        (fun y => Real.sqrt (p y) * V y.1) (fun y => Real.sqrt (p y))
      have hlhs : ∑ y ∈ S_A, (Real.sqrt (p y) * V y.1) * Real.sqrt (p y) =
          ∑ y ∈ S_A, p y * V y.1 := Finset.sum_congr rfl fun y _ => by
        rw [mul_right_comm, Real.mul_self_sqrt (hp_nn y)]
      have hr1 : ∑ y ∈ S_A, (Real.sqrt (p y) * V y.1) ^ 2 ≤
          ∫ y, (V y.1) ^ 2 ∂pairedLocalMeasure d n bk B x := by
        rw [integral_fintype Integrable.of_finite]
        calc ∑ y ∈ S_A, (Real.sqrt (p y) * V y.1) ^ 2
            = ∑ y ∈ S_A, p y * (V y.1) ^ 2 := Finset.sum_congr rfl fun y _ => by
                rw [mul_pow, Real.sq_sqrt (hp_nn y)]
          _ ≤ ∑ y, p y * (V y.1) ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun y =>
                mul_nonneg (hp_nn y) (sq_nonneg _)
      have hr2 : ∑ y ∈ S_A, (Real.sqrt (p y)) ^ 2 = (pairedLocalMeasure d n bk B x).real A₀ := by
        have hset : A₀ = (S_A : Set (RegPairing d n × (Fin n → Ω × Ω))) := by
          ext y; simp [S_A]
        rw [hset, measureReal_finset_eq_sum]
        exact Finset.sum_congr rfl fun y _ => Real.sq_sqrt (hp_nn y)
      rw [hlhs, hr2] at hcs
      exact hcs.trans (mul_le_mul_of_nonneg_right hr1 measureReal_nonneg)
    have hA_le : ∑ y ∈ Finset.univ.filter (fun y => y ∈ A₀), p y * V y.1 ≤
        Real.sqrt ((∫ y, (V y.1) ^ 2 ∂pairedLocalMeasure d n bk B x) *
          (pairedLocalMeasure d n bk B x).real A₀) :=
      Real.le_sqrt_of_sq_le hCS
    linarith
  have hsqrt_ge : 1 / (4 * Cn) ≤
      Real.sqrt ((∫ y, (V y.1) ^ 2 ∂pairedLocalMeasure d n bk B x) *
        (pairedLocalMeasure d n bk B x).real A₀) := by
    have h12 : (1 / 2) / Cn - 1 / (4 * Cn) = 1 / (4 * Cn) := by
      field_simp [hCn_pos.ne']; ring
    linarith
  have hsq_ge : (1 / (4 * Cn)) ^ 2 ≤
      (∫ y, (V y.1) ^ 2 ∂pairedLocalMeasure d n bk B x) *
        (pairedLocalMeasure d n bk B x).real A₀ := by
    calc (1 / (4 * Cn)) ^ 2
        ≤ (Real.sqrt ((∫ y, (V y.1) ^ 2 ∂pairedLocalMeasure d n bk B x) *
            (pairedLocalMeasure d n bk B x).real A₀)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hsqrt_ge 2
      _ = (∫ y, (V y.1) ^ 2 ∂pairedLocalMeasure d n bk B x) *
            (pairedLocalMeasure d n bk B x).real A₀ :=
          Real.sq_sqrt (mul_nonneg (integral_nonneg fun _ => sq_nonneg _) measureReal_nonneg)
  have hfinal : (1 / (4 * Cn)) ^ 2 ≤ (1 / Cn) * (pairedLocalMeasure d n bk B x).real A₀ :=
    hsq_ge.trans (mul_le_mul_of_nonneg_right hEV2 measureReal_nonneg)
  have hmul_Cn := mul_le_mul_of_nonneg_left hfinal hCn_pos.le
  rw [← mul_assoc, mul_one_div_cancel hCn_pos.ne', one_mul] at hmul_Cn
  have hCn_lhs : 1 / (16 * Cn) = Cn * (1 / (4 * Cn)) ^ 2 := by
    field_simp [hCn_pos.ne']; ring
  have h16_le : 1 / (16 * C_star) ≤ 1 / (16 * Cn) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  exact h16_le.trans ((hCn_lhs ▸ hmul_Cn).trans (measureReal_mono hA₀_sub))

/-- Graph edit-Lipschitz bound for `log (partialPartitionFn bk g t)` for any `SafeBetheKernel`. -/
theorem safeBetheKernel_log_partialPartitionFn_edgeLip {d : ℕ} {Ω : Type*} [Fintype Ω]
    {bk : BetheKernel Ω} {t : ℝ} (hk : SafeBetheKernel bk t) :
    ∃ L : ℝ, 0 < L ∧ ∀ n : ℕ, ∀ g g' : RegPairing d n,
      IsPartialPairing g → IsPartialPairing g' →
      |Real.log (partialPartitionFn bk g t) - Real.log (partialPartitionFn bk g' t)| ≤
        L * (edgeSymDiff g g' : ℝ) := by
  classical
  obtain ⟨L, hL, hlip⟩ := pinned_observables_isEditLipschitz (d := d) hk
  obtain ⟨a₀, ha₀⟩ := hk.exists_safe_spin
  refine ⟨L, hL, fun n g g' hg hg' => ?_⟩
  have hcw : ∀ (h : RegPairing d n), 0 < partialConfigWeight bk h t (fun _ => a₀) := fun h =>
    mul_pos (Finset.prod_pos fun _ _ => hk.π_pos a₀)
      (Finset.prod_pos fun e _ => by induction e using Sym2.ind with | _ _ _ => exact ha₀ a₀)
  have h := (hlip n).2.1 (g, fun _ => a₀, fun _ => false) ⟨hg, hcw g⟩
    (g', fun _ => a₀, fun _ => false) ⟨hg', hcw g'⟩
  simpa [editDist, hammingDist] using h

/-- Explicit `x`-uniform graph edit-Lipschitz bound for Potts `log (partialPartitionFn)` at
`β = x ∈ (0, 1]` (`q ≥ 2`), with Lipschitz constant `L_x = 1 + Real.log (1 / x)` independent of
`d`, `q`, and `n`. -/
theorem potts_log_partialPartitionFn_edgeLip {d q : ℕ} (hq : 2 ≤ q) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x ≤ 1) (n : ℕ) (g g' : RegPairing d n) :
    |Real.log (partialPartitionFn (pottsKernel d q) g x) -
        Real.log (partialPartitionFn (pottsKernel d q) g' x)| ≤
      (1 + Real.log (1 / x)) * (edgeSymDiff g g' : ℝ) := by
  have hk := safeBetheKernel_potts d hq hx0 hx1
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hdenR : (0 : ℝ) < (q : ℝ) - 1 + x := by linarith
  have hdenC : (q : ℂ) - 1 + (x : ℂ) ≠ 0 := by exact_mod_cast hdenR.ne'
  have hL_nn : 0 ≤ 1 + Real.log (1 / x) := by
    have h1x : 1 ≤ 1 / x := (one_le_div hx0).mpr hx1
    linarith [Real.log_nonneg h1x]
  have hM_bounds : ∀ a b : Fin q,
      x ≤ ((pottsKernel d q).M (x : ℂ) a b).re ∧
      ((pottsKernel d q).M (x : ℂ) a b).re ≤ 2 := fun a b => by
    have hM_eq : ((pottsKernel d q).M (x : ℂ) a b).re =
        (q : ℝ) * (if a = b then x else 1) / ((q : ℝ) - 1 + x) := by
      rw [pottsKernel_M d (by omega) hdenC a b,
        show (q : ℂ) * (if a = b then (x : ℂ) else 1) / ((q : ℂ) - 1 + (x : ℂ)) =
          (((q : ℝ) * (if a = b then x else 1) / ((q : ℝ) - 1 + x) : ℝ) : ℂ) by
          split_ifs <;> push_cast <;> rfl, Complex.ofReal_re]
    rw [hM_eq]
    constructor
    · rw [le_div_iff₀ hdenR]
      split_ifs <;> nlinarith
    · rw [div_le_iff₀ hdenR]
      split_ifs <;> nlinarith
  have habs_log_M : ∀ a b : Fin q,
      |Real.log ((pottsKernel d q).M (x : ℂ) a b).re| ≤ 1 + Real.log (1 / x) := fun a b => by
    obtain ⟨hlo, hhi⟩ := hM_bounds a b
    have hpos : 0 < ((pottsKernel d q).M (x : ℂ) a b).re := hx0.trans_le hlo
    rw [abs_le]
    constructor
    · have h1 : Real.log x ≤ Real.log ((pottsKernel d q).M (x : ℂ) a b).re :=
        Real.log_le_log hx0 hlo
      rw [one_div, Real.log_inv]
      linarith
    · have h2 : Real.log ((pottsKernel d q).M (x : ℂ) a b).re ≤ Real.log 2 :=
        Real.log_le_log hpos hhi
      have hlog2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith
      have h1x : 0 ≤ Real.log (1 / x) := Real.log_nonneg ((one_le_div hx0).mpr hx1)
      linarith
  have hone_dir : ∀ h₁ h₂ : RegPairing d n,
      Real.log (partialPartitionFn (pottsKernel d q) h₁ x) -
        Real.log (partialPartitionFn (pottsKernel d q) h₂ x) ≤
      (1 + Real.log (1 / x)) * (edgeSymDiff h₁ h₂ : ℝ) := fun h₁ h₂ => by
    have hZ_le : partialPartitionFn (pottsKernel d q) h₁ x ≤
        Real.exp ((1 + Real.log (1 / x)) * (edgeSymDiff h₁ h₂ : ℝ)) *
          partialPartitionFn (pottsKernel d q) h₂ x := by
      rw [partialPartitionFn, partialPartitionFn, Finset.mul_sum]
      refine Finset.sum_le_sum fun σ _ => ?_
      rw [partialConfigWeight, partialConfigWeight, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun v _ => hk.π_nonneg (σ v))
      rw [partialEdgeWeight_eq_prod_edgeMult, partialEdgeWeight_eq_prod_edgeMult, edgeSymDiff,
        Nat.cast_sum, Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun e _ => by
        refine pow_nonneg ?_ _
        induction e using Sym2.ind with | _ u v => exact hk.M_nonneg _ _) fun e _ => ?_
      induction e using Sym2.ind with | _ u v =>
        let w := ((pottsKernel d q).M (x : ℂ) (σ u) (σ v)).re
        have hw_pos : 0 < w := hx0.trans_le (hM_bounds (σ u) (σ v)).1
        change w ^ edgeMult h₁ s(u, v) ≤
          Real.exp ((1 + Real.log (1 / x)) *
            (Int.natAbs ((edgeMult h₁ s(u, v) : ℤ) - (edgeMult h₂ s(u, v) : ℤ)) : ℝ)) *
          w ^ edgeMult h₂ s(u, v)
        rw [show w ^ edgeMult h₁ s(u, v) = Real.exp (Real.log (w ^ edgeMult h₁ s(u, v))) from
              (Real.exp_log (pow_pos hw_pos _)).symm,
            show w ^ edgeMult h₂ s(u, v) = Real.exp (Real.log (w ^ edgeMult h₂ s(u, v))) from
              (Real.exp_log (pow_pos hw_pos _)).symm,
            ← Real.exp_add, Real.log_pow, Real.log_pow]
        refine Real.exp_le_exp.mpr ?_
        have hdiff : ((edgeMult h₁ s(u, v) : ℝ) - (edgeMult h₂ s(u, v) : ℝ)) * Real.log w ≤
            (1 + Real.log (1 / x)) *
              (Int.natAbs ((edgeMult h₁ s(u, v) : ℤ) - (edgeMult h₂ s(u, v) : ℤ)) : ℝ) := by
          have habs_cast : |(edgeMult h₁ s(u, v) : ℝ) - (edgeMult h₂ s(u, v) : ℝ)| =
              (Int.natAbs ((edgeMult h₁ s(u, v) : ℤ) - (edgeMult h₂ s(u, v) : ℤ)) : ℝ) := by
            rw [show ((edgeMult h₁ s(u, v) : ℝ) - (edgeMult h₂ s(u, v) : ℝ)) =
                ((((edgeMult h₁ s(u, v) : ℤ) - (edgeMult h₂ s(u, v) : ℤ)) : ℤ) : ℝ) by
                  push_cast; rfl,
              ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
          calc ((edgeMult h₁ s(u, v) : ℝ) - (edgeMult h₂ s(u, v) : ℝ)) * Real.log w
              ≤ |((edgeMult h₁ s(u, v) : ℝ) - (edgeMult h₂ s(u, v) : ℝ)) * Real.log w| :=
                le_abs_self _
            _ = |(edgeMult h₁ s(u, v) : ℝ) - (edgeMult h₂ s(u, v) : ℝ)| * |Real.log w| :=
                abs_mul _ _
            _ ≤ |(edgeMult h₁ s(u, v) : ℝ) - (edgeMult h₂ s(u, v) : ℝ)| *
                  (1 + Real.log (1 / x)) :=
                mul_le_mul_of_nonneg_left (habs_log_M (σ u) (σ v)) (abs_nonneg _)
            _ = (1 + Real.log (1 / x)) *
                  (Int.natAbs ((edgeMult h₁ s(u, v) : ℤ) - (edgeMult h₂ s(u, v) : ℤ)) : ℝ) := by
                rw [habs_cast, mul_comm]
        linarith
    have hlog := Real.log_le_log (hk.partialPartitionFn_pos h₁) hZ_le
    rw [Real.log_mul (Real.exp_pos _).ne' (hk.partialPartitionFn_pos h₂).ne', Real.log_exp] at hlog
    linarith
  have hsymm : edgeSymDiff g' g = edgeSymDiff g g' := by
    simp only [edgeSymDiff]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Int.natAbs_neg, neg_sub]
  have hrev := hone_dir g' g
  rw [hsymm] at hrev
  exact abs_le.mpr ⟨by linarith, hone_dir g g'⟩

/-- Any graph-only observable `f` that is `L`-Lipschitz with respect to `edgeSymDiff` lifts to an
`L`-edit-Lipschitz observable on `RegPairing d n × (Fin n → Ω') × (Fin n → Bool)` for any finite
alphabet `Ω'` (in particular `Ω' = Ω × Ω` in Step 2 of Lemma 4.21). -/
theorem isEditLipschitz_graph_lift {d n : ℕ} {Ω' : Type*} [DecidableEq Ω']
    {S : Set (RegPairing d n × (Fin n → Ω') × (Fin n → Bool))} {L : ℝ} (hL : 0 ≤ L)
    {f : RegPairing d n → ℝ}
    (hf : ∀ x ∈ S, ∀ x' ∈ S, |f x.1 - f x'.1| ≤ L * (edgeSymDiff x.1 x'.1 : ℝ)) :
    IsEditLipschitz S L (fun x => f x.1) := fun x hx x' hx' => by
  refine (hf x hx x' hx').trans (mul_le_mul_of_nonneg_left ?_ hL)
  exact_mod_cast (by unfold editDist; omega : edgeSymDiff x.1 x'.1 ≤ editDist x x')

end PairedLocalSecondMoment

end Papers.arxiv_2610_40510
