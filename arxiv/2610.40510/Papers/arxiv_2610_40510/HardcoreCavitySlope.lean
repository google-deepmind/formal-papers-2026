module
/- Source paper attribution: Formalization of: Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold",
arXiv:2610.40510v2, https://arxiv.org/abs/2610.40510 (author-contributed under the Google CLA and
Apache-2.0). -/

public import Papers.arxiv_2610_40510.SpinModels
public import Papers.arxiv_2610_40510.HardcoreFiniteGraph
public import Papers.arxiv_2610_40510.VariationalBridges
public import Papers.arxiv_2610_40510.HardcoreCavityBP
public import Papers.arxiv_2610_40510.HardcoreCavityHoeffding

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# BP Fixed-Point Slope Identity (Eq. 22) and Non-Dirac Strict Slope

Formalizes the second half of the analytical core of Lemma 4.11
(`lem:hc-pointwise-rs-free-energy`) in Section 4.1 of Chen–Wang–Zhang,
*Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold*
(arXiv:2610.40510v2):
- Eq. (22) (`hcHoeffding_slope_eq`): for every BP fixed point `η = T η`,
  `(1 / 2) * (Var(log V^BP) - (d / 2) * Var(log E^BP)) =`
  `-(1 / 4) * ∑_{|S| ≥ 3} (|S| - 2) * 𝔼[A_S²]`;
- Strict negative `0⁺` slope for every non-Dirac BP fixed point (`hc_nonDirac_exists_frac_lt`).
-/

public section

namespace Papers.arxiv_2610_40510

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators ENNReal Finset ProbabilityTheory

/-! ### 1. BP Fixed-Point Slope Identity (Eq. 22) -/

section SlopeIdentity

/-- **Eq. (22) (`eq:local-hc-fixed-point-slope`)**: for every BP fixed point `η = T η`,
`(1 / 2) * (Var(log V^BP) - (d / 2) * Var(log E^BP))` equals
`-(1 / 4) * ∑_{|S| ≥ 3} (|S| - 2) * 𝔼[A_S²]`. -/
theorem hcHoeffding_slope_eq {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2)
    {η : ProbabilityMeasure (hcMsgInterval d (hardcoreFugacity d (α : ℂ)).re)}
    (hfp : η ∈ hcBPFixedPoints d α hd hα hα2) :
    let I := hcMsgInterval d (hardcoreFugacity d (α : ℂ)).re
    let μd := Measure.pi (fun _ : Fin d => (η : Measure I))
    let μ2 := (η : Measure I).prod (η : Measure I)
    let fV (q : Fin d → I) := Real.log (hardcoreBPVertex d α (fun i => (q i).1))
    let fE (p : I × I) := Real.log (hardcoreBPEdge p.1.1 p.2.1)
    let varV := ∫ q, (fV q - ∫ r, fV r ∂μd) ^ 2 ∂μd
    let varE := ∫ p, (fE p - ∫ r, fE r ∂μ2) ^ 2 ∂μ2
    (1 / 2) * (varV - ((d : ℝ) / 2) * varE) =
      -(1 / 4) * ∑ S ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun S => 3 ≤ S.card),
        ((S.card : ℝ) - 2) * ∫ q, (hcHoeffdingA (η : Measure I) fV S q) ^ 2 ∂μd := by
  cases d with
  | zero => omega
  | succ d' =>
    intro I μd μ2 fV fE varV varE
    let lam := (hardcoreFugacity (d' + 1) (α : ℂ)).re
    have hlam : 0 < lam := (hcFug_re_eq hα hα2).2
    have : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
    have hfV_cont : Continuous fV := (hcLogBPVertexCM (d' + 1) α hα hα2).continuous
    have hfE_cont : Continuous fE := (hcLogBPEdgeCM (d' + 1) lam hlam).continuous
    have hfV_sym : ∀ (σ : Equiv.Perm (Fin (d' + 1))) (q : Fin (d' + 1) → I),
        fV (q ∘ σ) = fV q := by
      intro σ q; dsimp only [fV, hardcoreBPVertex]; congr 3
      exact Fintype.prod_equiv σ (fun i => 1 - (q (σ i)).1) (fun i => 1 - (q i).1) fun _ => rfl
    let A := hcHoeffdingA (η : Measure I) fV
    let eS (S : Finset (Fin (d' + 1))) : ℝ := ∫ q, (A S q) ^ 2 ∂μd
    -- Step 1: `varV = ∑_{S ≠ ∅} eS S`.
    have hvarV : varV = ∑ S ∈ (Finset.univ : Finset (Finset (Fin (d' + 1)))).erase ∅, eS S := by
      have hdiff : ∀ q : Fin (d' + 1) → I,
          fV q - ∫ r, fV r ∂μd =
            ∑ S ∈ (Finset.univ : Finset (Finset (Fin (d' + 1)))).erase ∅, A S q := fun q => by
        have htot := sum_hcHoeffdingA_eq_hcCondAvg (η : Measure I) fV Finset.univ q
        have huniv : hcCondAvg (η : Measure I) fV Finset.univ q = fV q := by
          dsimp only [hcCondAvg]
          simp only [Finset.mem_univ, ↓reduceIte, integral_const, probReal_univ, one_smul]
        have hempty : hcHoeffdingA (η : Measure I) fV ∅ q = ∫ r, fV r ∂μd := by
          dsimp only [hcHoeffdingA, hcCondAvg]
          simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, Nat.sub_self,
            pow_zero, one_mul, Finset.notMem_empty, ↓reduceIte]
          rfl
        rw [huniv, Finset.powerset_univ, ← Finset.add_sum_erase _ _ (Finset.mem_univ ∅),
          hempty] at htot
        dsimp only [A]
        linarith
      dsimp only [varV]; simp_rw [hdiff]
      exact integral_sq_sum_hcHoeffdingA (η : Measure I) hfV_cont _
    -- Step 2: `varE = Var(g_{0}) + 𝔼[(fV - g_{univ.erase 0})²]` via Eq. (17) and `T η = η`.
    let R_map : (Fin d' → I) → I := hcBPSub (d' + 1) lam hd hlam
    have hR_cont : Continuous R_map := continuous_hcBPSub hd hlam
    have hmap_R : ((Measure.pi fun _ : Fin d' => (η : Measure I)).map R_map) = (η : Measure I) :=
      congrArg Subtype.val hfp
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (d' + 1) => (η : Measure I)) 0
    have hsplit_eq : ∀ r : Fin (d' + 1) → I,
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d' + 1) => I) 0 r =
        (r 0, fun j => r j.succ) := fun r =>
      Prod.ext rfl (funext fun j => by simp [MeasurableEquiv.piFinSuccAbove, Fin.tail])
    have hsplit_int : ∀ (g : I × (Fin d' → I) → ℝ),
        ∫ r : Fin (d' + 1) → I, g (r 0, fun j => r j.succ) ∂μd =
        ∫ p : I × (Fin d' → I), g p
          ∂((η : Measure I).prod (Measure.pi fun _ : Fin d' => (η : Measure I))) := fun g =>
      (integral_congr_ae (ae_of_all _ fun r => congrArg g (hsplit_eq r).symm)).trans
        (hmp.integral_comp' (g := g))
    let H (x : I) : ℝ := ∫ y : I, fE (x, y) ∂(η : Measure I)
    have hH_cont : Continuous H := by
      obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hfE_cont.continuousOn
      refine continuous_of_dominated (bound := fun _ => C)
        (fun x => (hfE_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (fun x => ae_of_all _ fun y => hC (x, y) (Set.mem_univ _))
        (integrable_const C)
        (ae_of_all _ fun y => hfE_cont.comp (continuous_id.prodMk continuous_const))
    have hE_mean : ∫ p, fE p ∂μ2 = ∫ x, H x ∂(η : Measure I) :=
      integral_prod fE
        (hfE_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    -- Law of total variance on `(I × I, μ2)`:
    have hvarE_ltv : varE =
        (∫ p, (fE p - H p.1) ^ 2 ∂μ2) +
          ∫ x, (H x - ∫ z, H z ∂(η : Measure I)) ^ 2 ∂(η : Measure I) := by
      have hInt_p : ∀ (G : I × I → ℝ), Continuous G → Integrable G μ2 := fun G hG =>
        hG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hsplit_sq : ∀ p : I × I, (fE p - ∫ r, fE r ∂μ2) ^ 2 =
          (fE p - H p.1) ^ 2 + (H p.1 - ∫ z, H z ∂(η : Measure I)) ^ 2 +
          2 * (H p.1 - ∫ z, H z ∂(η : Measure I)) * (fE p - H p.1) := fun p => by
        rw [hE_mean]; ring
      dsimp only [varE]; simp_rw [hsplit_sq]
      have hc1 : Continuous (fun p : I × I => (fE p - H p.1) ^ 2) := by fun_prop
      have hc2 : Continuous (fun p : I × I =>
          (H p.1 - ∫ z, H z ∂(η : Measure I)) ^ 2) := by fun_prop
      have hc12 : Continuous (fun p : I × I =>
          (fE p - H p.1) ^ 2 + (H p.1 - ∫ z, H z ∂(η : Measure I)) ^ 2) := by fun_prop
      have hc3 : Continuous (fun p : I × I =>
          2 * (H p.1 - ∫ z, H z ∂(η : Measure I)) * (fE p - H p.1)) := by fun_prop
      rw [integral_add (hInt_p _ hc12) (hInt_p _ hc3),
        integral_add (hInt_p _ hc1) (hInt_p _ hc2)]
      have hcross : ∫ p, 2 * (H p.1 - ∫ z, H z ∂(η : Measure I)) * (fE p - H p.1) ∂μ2 = 0 := by
        rw [integral_prod _ (hInt_p _ hc3)]
        refine integral_eq_zero_of_ae (ae_of_all _ fun x => ?_)
        dsimp only
        have hfx : Integrable (fun y : I => fE (x, y)) (η : Measure I) :=
          (hfE_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        rw [integral_const_mul, integral_sub hfx (integrable_const _),
          integral_const, probReal_univ, one_smul]
        change 2 * (H x - ∫ z, H z ∂(η : Measure I)) * (H x - H x) = 0; ring
      have hterm2 : ∫ p, (H p.1 - ∫ z, H z ∂(η : Measure I)) ^ 2 ∂μ2 =
          ∫ x, (H x - ∫ z, H z ∂(η : Measure I)) ^ 2 ∂(η : Measure I) := by
        rw [integral_prod _ (hInt_p _ hc2)]; dsimp only
        simp only [integral_const, probReal_univ, one_smul]
        rfl
      rw [hcross, add_zero, hterm2]
    -- Pointwise Eq. (17): `fV q = -log(1 - R) + fE (q 0, R)`.
    have hpt17 : ∀ q : Fin (d' + 1) → I,
        fV q = -Real.log (1 - (R_map (fun j => q j.succ)).1) +
          fE (q 0, R_map (fun j => q j.succ)) := fun q => by
      let P' := ∏ j : Fin d', (1 - (q j.succ).1)
      have hP'_nn : 0 ≤ P' := Finset.prod_nonneg fun j _ =>
        le_trans (by positivity) (hcMsgInterval_bounds hlam (q j.succ).2).2.2.1
      have hden_pos : 0 < 1 + lam * P' := by positivity
      have hR_val : (R_map (fun j => q j.succ)).1 = lam * P' / (1 + lam * P') := rfl
      have h1R : 1 - (R_map (fun j => q j.succ)).1 = 1 / (1 + lam * P') := by
        rw [hR_val]; field_simp [hden_pos.ne']; ring
      have hV_val : hardcoreBPVertex (d' + 1) α (fun i => (q i).1) =
          1 + lam * ((1 - (q 0).1) * P') := by
        dsimp only [hardcoreBPVertex, P', lam]; rw [Fin.prod_univ_succ]
      have hE_eq : hardcoreBPEdge (q 0).1 (R_map (fun j => q j.succ)).1 =
          (1 - (R_map (fun j => q j.succ)).1) *
            hardcoreBPVertex (d' + 1) α (fun i => (q i).1) := by
        dsimp only [hardcoreBPEdge]; rw [h1R, hR_val, hV_val]; field_simp [hden_pos.ne']; ring
      have h1R_pos : 0 < 1 - (R_map (fun j => q j.succ)).1 := by rw [h1R]; positivity
      have hV_pos : 0 < hardcoreBPVertex (d' + 1) α (fun i => (q i).1) :=
        lt_of_lt_of_le zero_lt_one (hardcoreBPVertex_bounds hα hα2 (fun i => (q i).2)).1
      dsimp only [fV, fE]; rw [hE_eq, Real.log_mul h1R_pos.ne' hV_pos.ne']; ring
    -- Identify the two terms of `hvarE_ltv` with Hoeffding norms `eS {0}` and `∑_{0 ∈ S} eS S`.
    have hg0_eq : ∀ q : Fin (d' + 1) → I,
        hcCondAvg (η : Measure I) fV {0} q =
        -(∫ x : I, Real.log (1 - x.1) ∂(η : Measure I)) + H (q 0) := fun q => by
      dsimp only [hcCondAvg]
      have hrew : ∀ r : Fin (d' + 1) → I,
          fV (fun i => if i ∈ ({0} : Finset (Fin (d' + 1))) then q i else r i) =
          -Real.log (1 - (R_map (fun j => r j.succ)).1) +
            fE (q 0, R_map (fun j => r j.succ)) := fun r => by
        rw [hpt17]
        have h0 : (if (0 : Fin (d' + 1)) ∈ ({0} : Finset (Fin (d' + 1))) then q 0 else r 0) =
            q 0 := by simp
        have hsucc : (fun j : Fin d' =>
            if j.succ ∈ ({0} : Finset (Fin (d' + 1))) then q j.succ else r j.succ) =
            fun j => r j.succ := funext fun j => by simp [Fin.succ_ne_zero]
        rw [h0, hsucc]
      simp_rw [hrew]
      have hI1 : Integrable (fun r : Fin (d' + 1) → I =>
          -Real.log (1 - (R_map (fun j => r j.succ)).1)) μd :=
        (((hcLogOneSubCM (d' + 1) lam hlam).continuous.comp
          (hR_cont.comp
            (continuous_pi fun j => continuous_apply j.succ))).neg).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hI2 : Integrable (fun r : Fin (d' + 1) → I =>
          fE (q 0, R_map (fun j => r j.succ))) μd :=
        (hfE_cont.comp (continuous_const.prodMk
          (hR_cont.comp
            (continuous_pi fun j => continuous_apply j.succ)))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [integral_add hI1 hI2, integral_neg]
      have hproj : ∀ (φ : I → ℝ), Continuous φ →
          ∫ r : Fin (d' + 1) → I, φ (R_map (fun j => r j.succ)) ∂μd =
          ∫ x : I, φ x ∂(η : Measure I) := fun φ hφ => by
        have h1 := hsplit_int (fun p : I × (Fin d' → I) => φ (R_map p.2))
        dsimp only at h1
        have hIp : Integrable (fun p : I × (Fin d' → I) => φ (R_map p.2))
            ((η : Measure I).prod (Measure.pi fun _ : Fin d' => (η : Measure I))) :=
          (hφ.comp (hR_cont.comp continuous_snd)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        rw [h1, integral_prod _ hIp]; dsimp only
        rw [integral_const, probReal_univ, one_smul]
        conv_rhs => rw [← hmap_R]
        exact (integral_map hR_cont.measurable.aemeasurable hφ.aestronglyMeasurable).symm
      rw [hproj (fun x => Real.log (1 - x.1)) (hcLogOneSubCM (d' + 1) lam hlam).continuous,
        hproj (fun y => fE (q 0, y)) (hfE_cont.comp (continuous_const.prodMk continuous_id))]
    have hterm2_eq : ∫ x, (H x - ∫ z, H z ∂(η : Measure I)) ^ 2 ∂(η : Measure I) = eS {0} := by
      have hA0_eq : ∀ q : Fin (d' + 1) → I,
          A {0} q = H (q 0) - ∫ z, H z ∂(η : Measure I) := fun q => by
        have hmob := sum_hcHoeffdingA_eq_hcCondAvg (η : Measure I) fV {0} q
        have hpow : ({0} : Finset (Fin (d' + 1))).powerset = {∅, {0}} := by
          ext S; simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
          exact Finset.subset_singleton_iff
        have hne0 : (∅ : Finset (Fin (d' + 1))) ≠ {0} := (Finset.singleton_ne_empty 0).symm
        rw [hpow, Finset.sum_pair hne0] at hmob
        have hempty : hcHoeffdingA (η : Measure I) fV ∅ q =
            -(∫ x : I, Real.log (1 - x.1) ∂(η : Measure I)) +
            ∫ z, H z ∂(η : Measure I) := by
          have h17_int := (hcIncrementFunc_eq_two_mul_hcBPEnergy hd hα hα2 hfp).1
          dsimp only [hcHoeffdingA, hcCondAvg]
          simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, Nat.sub_self,
            pow_zero, one_mul, Finset.notMem_empty, ↓reduceIte]
          change ∫ r, fV r ∂μd = _
          have : ∫ p, fE p ∂μ2 =
              (∫ x, Real.log (1 - x.1) ∂(η : Measure I)) + ∫ r, fV r ∂μd := h17_int
          linarith [hE_mean]
        dsimp only [A]
        linarith [hg0_eq q]
      dsimp only [eS]; simp_rw [hA0_eq]
      have h1 := hsplit_int (fun p : I × (Fin d' → I) =>
        (H p.1 - ∫ z, H z ∂(η : Measure I)) ^ 2)
      dsimp only at h1
      have hIp : Integrable (fun p : I × (Fin d' → I) =>
          (H p.1 - ∫ z, H z ∂(η : Measure I)) ^ 2)
          ((η : Measure I).prod (Measure.pi fun _ : Fin d' => (η : Measure I))) :=
        (((hH_cont.comp continuous_fst).sub continuous_const).pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [h1, integral_prod _ hIp]; dsimp only
      simp only [integral_const, probReal_univ, one_smul]
      rfl
    have hterm1_eq : ∫ p, (fE p - H p.1) ^ 2 ∂μ2 =
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin (d' + 1)))).filter
          (fun S => (0 : Fin (d' + 1)) ∈ S), eS S := by
      let K0 : Finset (Fin (d' + 1)) := Finset.univ.erase 0
      have hgK0_eq : ∀ q : Fin (d' + 1) → I,
          hcCondAvg (η : Measure I) fV K0 q =
          -Real.log (1 - (R_map (fun j => q j.succ)).1) +
            H (R_map (fun j => q j.succ)) := fun q => by
        dsimp only [hcCondAvg]
        have hrew : ∀ r : Fin (d' + 1) → I,
            fV (fun i => if i ∈ K0 then q i else r i) =
            -Real.log (1 - (R_map (fun j => q j.succ)).1) +
              fE (R_map (fun j => q j.succ), r 0) := fun r => by
          rw [hpt17]
          have h0 : (if (0 : Fin (d' + 1)) ∈ K0 then q 0 else r 0) = r 0 := by simp [K0]
          have hsucc : (fun j : Fin d' => if j.succ ∈ K0 then q j.succ else r j.succ) =
              fun j => q j.succ := funext fun j => by simp [K0, Fin.succ_ne_zero]
          have hsymE : fE (r 0, R_map (fun j => q j.succ)) =
              fE (R_map (fun j => q j.succ), r 0) := by
            dsimp only [fE, hardcoreBPEdge]; rw [mul_comm]
          rw [h0, hsucc, hsymE]
        simp_rw [hrew]
        have hI2 : Integrable (fun r : Fin (d' + 1) → I =>
            fE (R_map (fun j => q j.succ), r 0)) μd :=
          (hfE_cont.comp
            (continuous_const.prodMk (continuous_apply 0))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        rw [integral_add (integrable_const _) hI2, integral_const, probReal_univ, one_smul]
        congr 1
        have h1 := hsplit_int (fun p : I × (Fin d' → I) =>
          fE (R_map (fun j => q j.succ), p.1))
        dsimp only at h1
        have hIp : Integrable (fun p : I × (Fin d' → I) =>
            fE (R_map (fun j => q j.succ), p.1))
            ((η : Measure I).prod (Measure.pi fun _ : Fin d' => (η : Measure I))) :=
          (hfE_cont.comp (continuous_const.prodMk continuous_fst)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        rw [h1, integral_prod _ hIp]; dsimp only
        simp only [integral_const, probReal_univ, one_smul]
        rfl
      have hdiffK0 : ∀ q : Fin (d' + 1) → I,
          fV q - hcCondAvg (η : Measure I) fV K0 q =
          fE (R_map (fun j => q j.succ), q 0) - H (R_map (fun j => q j.succ)) := fun q => by
        rw [hpt17 q, hgK0_eq q]
        have hsymE : fE (q 0, R_map (fun j => q j.succ)) =
            fE (R_map (fun j => q j.succ), q 0) := by
          dsimp only [fE, hardcoreBPEdge]; rw [mul_comm]
        rw [hsymE]; ring
      have hsumK0 : ∀ q : Fin (d' + 1) → I,
          fV q - hcCondAvg (η : Measure I) fV K0 q =
          ∑ S ∈ (Finset.univ : Finset (Finset (Fin (d' + 1)))).filter
            (fun S => (0 : Fin (d' + 1)) ∈ S), A S q := fun q => by
        have htot := sum_hcHoeffdingA_eq_hcCondAvg (η : Measure I) fV Finset.univ q
        have hK0 := sum_hcHoeffdingA_eq_hcCondAvg (η : Measure I) fV K0 q
        have huniv : hcCondAvg (η : Measure I) fV Finset.univ q = fV q := by
          dsimp only [hcCondAvg]
          simp only [Finset.mem_univ, ↓reduceIte, integral_const, probReal_univ, one_smul]
        rw [huniv, Finset.powerset_univ] at htot
        have hpart : (Finset.univ : Finset (Finset (Fin (d' + 1)))) =
            K0.powerset ∪ Finset.univ.filter (fun S => (0 : Fin (d' + 1)) ∈ S) := by
          ext S; simp only [K0, Finset.mem_univ, Finset.mem_union, Finset.mem_powerset,
            Finset.mem_filter, true_and, true_iff, Finset.subset_erase]
          by_cases h0 : (0 : Fin (d' + 1)) ∈ S
          · exact Or.inr h0
          · exact Or.inl ⟨Finset.subset_univ S, h0⟩
        have hdisj : Disjoint K0.powerset
            (Finset.univ.filter (fun S : Finset (Fin (d' + 1)) => (0 : Fin (d' + 1)) ∈ S)) := by
          rw [Finset.disjoint_left]; intro S h1 h2
          exact (Finset.mem_erase.mp
            ((Finset.mem_powerset.mp h1) (Finset.mem_filter.mp h2).2)).1 rfl
        rw [hpart, Finset.sum_union hdisj, hK0] at htot; dsimp only [A]; linarith
      have hL : ∫ p, (fE p - H p.1) ^ 2 ∂μ2 =
          ∫ q : Fin (d' + 1) → I, (fV q - hcCondAvg (η : Measure I) fV K0 q) ^ 2 ∂μd := by
        simp_rw [hdiffK0]
        have h1 := hsplit_int (fun p : I × (Fin d' → I) =>
          (fE (R_map p.2, p.1) - H (R_map p.2)) ^ 2)
        dsimp only at h1
        rw [h1]
        have hprod_map :
            ((η : Measure I).prod (Measure.pi fun _ : Fin d' => (η : Measure I))).map
              (fun p : I × (Fin d' → I) => (R_map p.2, p.1)) = μ2 := by
          have hfact : (fun p : I × (Fin d' → I) => (R_map p.2, p.1)) =
              Prod.swap ∘ (Prod.map id R_map) := rfl
          rw [hfact, ← Measure.map_map measurable_swap (measurable_id.prodMap hR_cont.measurable),
            ← Measure.map_prod_map _ _ measurable_id hR_cont.measurable, Measure.map_id, hmap_R,
            Measure.prod_swap]
        rw [← hprod_map]
        exact integral_map (f := fun p : I × I => (fE p - H p.1) ^ 2)
          ((hR_cont.measurable.comp measurable_snd).prodMk measurable_fst).aemeasurable
          (by fun_prop : Continuous fun p : I × I => (fE p - H p.1) ^ 2).aestronglyMeasurable
      rw [hL]; simp_rw [hsumK0]
      exact integral_sq_sum_hcHoeffdingA (η : Measure I) hfV_cont _
    -- Step 3: Use permutation symmetry to relate coordinate-0 sums to `a_k`.
    have hsym_card : ∀ (k : ℕ),
        ((d' + 1 : ℕ) : ℝ) * ∑ S ∈ (Finset.univ : Finset (Finset (Fin (d' + 1)))).filter
            (fun S => (0 : Fin (d' + 1)) ∈ S ∧ S.card = k), eS S =
        (k : ℝ) * ∑ S ∈ (Finset.univ : Finset (Finset (Fin (d' + 1)))).filter
            (fun S => S.card = k), eS S := fun k => by
      have hcoord_eq : ∀ i : Fin (d' + 1),
          ∑ S ∈ (Finset.univ : Finset (Finset (Fin (d' + 1)))).filter
              (fun S => i ∈ S ∧ S.card = k), eS S =
          ∑ S ∈ (Finset.univ : Finset (Finset (Fin (d' + 1)))).filter
              (fun S => (0 : Fin (d' + 1)) ∈ S ∧ S.card = k), eS S := fun i => by
        let σ := Equiv.swap i (0 : Fin (d' + 1))
        refine Finset.sum_nbij (fun S => S.map σ.toEmbedding)
          (fun S hS => by
            rcases Finset.mem_filter.mp hS with ⟨_, hiS, hcard⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, by rw [Finset.card_map, hcard]⟩
            exact Finset.mem_map.mpr ⟨i, hiS, by simp [σ]⟩)
          (fun S₁ _ S₂ _ h => by
            ext x; have := Finset.ext_iff.mp h (σ x); simpa using this)
          (fun S' hS' => by
            rcases Finset.mem_filter.mp hS' with ⟨_, h0S', hcard⟩
            refine ⟨S'.map σ.toEmbedding, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Finset.mem_map.mpr ⟨0, h0S', by simp [σ]⟩, by rw [Finset.card_map, hcard]⟩, ?_⟩
            ext x; simp [σ])
          (fun S _ => (integral_sq_hcHoeffdingA_perm (η : Measure I) hfV_sym σ S).symm)
      calc ((d' + 1 : ℕ) : ℝ) *
            ∑ S ∈ Finset.univ.filter (fun S => (0 : Fin (d' + 1)) ∈ S ∧ S.card = k), eS S
          = ∑ i : Fin (d' + 1),
              ∑ S ∈ Finset.univ.filter (fun S => i ∈ S ∧ S.card = k), eS S := by
              simp_rw [hcoord_eq]
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (d' + 1)) => S.card = k),
              ∑ i ∈ S, eS S := by
              simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun S _ => ?_
              by_cases hc : S.card = k
              · simp only [hc, and_true, ↓reduceIte, ← Finset.sum_filter]
                exact Finset.sum_congr (by ext i; simp) fun _ _ => rfl
              · simp only [hc, and_false, ↓reduceIte, Finset.sum_const_zero]
        _ = (k : ℝ) *
              ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (d' + 1)) => S.card = k), eS S := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun S hS => ?_
              rw [Finset.sum_const, (Finset.mem_filter.mp hS).2, nsmul_eq_mul]
    have hsum_0 : ((d' + 1 : ℕ) : ℝ) *
          ∑ S ∈ (Finset.univ : Finset (Finset (Fin (d' + 1)))).filter
            (fun S => (0 : Fin (d' + 1)) ∈ S), eS S =
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin (d' + 1)))).erase ∅, (S.card : ℝ) * eS S := by
      have hfib1 : ∑ S ∈ (Finset.univ : Finset (Finset (Fin (d' + 1)))).filter
            (fun S => (0 : Fin (d' + 1)) ∈ S), eS S =
          ∑ k ∈ Finset.range (d' + 2), ∑ S ∈ Finset.univ.filter
            (fun S : Finset (Fin (d' + 1)) => (0 : Fin (d' + 1)) ∈ S ∧ S.card = k), eS S := by
        rw [← Finset.sum_fiberwise_of_maps_to
          (s := (Finset.univ : Finset (Finset (Fin (d' + 1)))).filter
            (fun S => (0 : Fin (d' + 1)) ∈ S))
          (g := Finset.card) (t := Finset.range (d' + 2))
          (fun S _ => Finset.mem_range.mpr
            (Nat.lt_succ_of_le ((Finset.card_le_univ S).trans_eq (Fintype.card_fin (d' + 1)))))]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr ?_ fun _ _ => rfl
        ext S; simp [and_comm]
      have hfib2 : ∑ S ∈ (Finset.univ : Finset (Finset (Fin (d' + 1)))).erase ∅,
            (S.card : ℝ) * eS S =
          ∑ k ∈ Finset.range (d' + 2), (k : ℝ) * ∑ S ∈ Finset.univ.filter
            (fun S : Finset (Fin (d' + 1)) => S.card = k), eS S := by
        have h0 : ∑ S ∈ (Finset.univ : Finset (Finset (Fin (d' + 1)))).erase ∅,
              (S.card : ℝ) * eS S =
            ∑ S : Finset (Fin (d' + 1)), (S.card : ℝ) * eS S := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ∅)]; simp
        rw [h0, ← Finset.sum_fiberwise_of_maps_to
          (s := (Finset.univ : Finset (Finset (Fin (d' + 1)))))
          (g := Finset.card) (t := Finset.range (d' + 2))
          (fun S _ => Finset.mem_range.mpr
            (Nat.lt_succ_of_le ((Finset.card_le_univ S).trans_eq (Fintype.card_fin (d' + 1)))))]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_filter.mp hS).2]
      rw [hfib1, Finset.mul_sum, hfib2]
      exact Finset.sum_congr rfl fun k _ => hsym_card k
    have he0_sym : ((d' + 1 : ℕ) : ℝ) * eS {0} =
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin (d' + 1)))).filter
          (fun S => S.card = 1), eS S := by
      have h1 := hsym_card 1
      have hsing : Finset.univ.filter (fun S : Finset (Fin (d' + 1)) =>
          (0 : Fin (d' + 1)) ∈ S ∧ S.card = 1) = {{0}} := by
        ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨h0, hcard⟩
          rcases Finset.card_eq_one.mp hcard with ⟨a, rfl⟩
          rw [Finset.mem_singleton.mp h0]
        · rintro rfl; exact ⟨Finset.mem_singleton_self _, Finset.card_singleton _⟩
      rw [hsing, Finset.sum_singleton, Nat.cast_one, one_mul] at h1
      exact h1
    -- Step 4: Combine everything algebraically.
    have hvarE_mul : ((d' + 1 : ℕ) : ℝ) * varE =
        (∑ S ∈ (Finset.univ : Finset (Finset (Fin (d' + 1)))).erase ∅, (S.card : ℝ) * eS S) +
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin (d' + 1)))).filter
          (fun S => S.card = 1), eS S := by
      rw [hvarE_ltv, hterm1_eq, hterm2_eq, mul_add, hsum_0, he0_sym]
    have hcoeff_comb : (∑ S ∈ (Finset.univ : Finset (Finset (Fin (d' + 1)))).erase ∅, eS S) -
        (1 / 2) *
          ((∑ S ∈ (Finset.univ : Finset (Finset (Fin (d' + 1)))).erase ∅, (S.card : ℝ) * eS S) +
          ∑ S ∈ (Finset.univ : Finset (Finset (Fin (d' + 1)))).filter
            (fun S => S.card = 1), eS S) =
        -(1 / 2) * ∑ S ∈ (Finset.univ : Finset (Finset (Fin (d' + 1)))).filter
          (fun S => 3 ≤ S.card), ((S.card : ℝ) - 2) * eS S := by
      have h1_sub : Finset.univ.filter (fun S : Finset (Fin (d' + 1)) => S.card = 1) =
          ((Finset.univ : Finset (Finset (Fin (d' + 1)))).erase ∅).filter
            (fun S => S.card = 1) := by
        ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase]
        exact ⟨fun h => ⟨Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (by omega)), h⟩,
          fun h => h.2⟩
      have h3_sub : Finset.univ.filter (fun S : Finset (Fin (d' + 1)) => 3 ≤ S.card) =
          ((Finset.univ : Finset (Finset (Fin (d' + 1)))).erase ∅).filter
            (fun S => 3 ≤ S.card) := by
        ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase]
        exact ⟨fun h => ⟨Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (by omega)), h⟩,
          fun h => h.2⟩
      rw [h1_sub, h3_sub, Finset.sum_filter, Finset.sum_filter, Finset.mul_sum,
        ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hne0 : S ≠ ∅ := (Finset.mem_erase.mp hS).1
      have hc1 : 1 ≤ S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne0)
      by_cases h1 : S.card = 1
      · rw [h1]; norm_num; ring
      · by_cases h2 : S.card = 2
        · rw [h2]; norm_num; ring
        · have h3 : 3 ≤ S.card := by omega
          simp only [h1, h3, ↓reduceIte]; ring
    have hdiv_eq : ((d' + 1 : ℕ) : ℝ) / 2 * varE =
        (1 / 2) * (((d' + 1 : ℕ) : ℝ) * varE) := by ring
    rw [hvarV, hdiv_eq, hvarE_mul]
    calc (1 / 2) * ((∑ S ∈ Finset.univ.erase ∅, eS S) - (1 / 2) * _)
        = (1 / 2) * (-(1 / 2) * _) := by rw [hcoeff_comb]
      _ = -(1 / 4) * _ := by ring

end SlopeIdentity

/-! ### 2. Topological Support & Strict Negative Slope for Non-Dirac BP Fixed Points -/

section NonDiracStrictSlope

/-- Finite sums of continuous real-valued functions are continuous. -/
private lemma continuous_sum_finset_slope {α β : Type*} [TopologicalSpace α] {s : Finset β}
    {f : β → α → ℝ} (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous (fun a => ∑ b ∈ s, f b a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : α => (0 : ℝ))
  | insert b s hbs ih =>
      simp_rw [Finset.sum_insert hbs]
      exact (hf b (Finset.mem_insert_self b s)).add
        (ih fun b' hb' => hf b' (Finset.mem_insert_of_mem hb'))

/-- Topological support of a probability measure on `hcMsgInterval d lam`. -/
private def hcSupp {d : ℕ} {lam : ℝ} (η : ProbabilityMeasure (hcMsgInterval d lam)) :
    Set (hcMsgInterval d lam) :=
  {x | ∀ U : Set (hcMsgInterval d lam), IsOpen U → x ∈ U → 0 < (η : Measure _) U}

/-- Every non-Dirac probability measure on `hcMsgInterval d lam` has at least two strictly distinct
points in its topological support. -/
private lemma two_mem_hcSupp_of_nonDirac {d : ℕ} {lam : ℝ}
    {η : ProbabilityMeasure (hcMsgInterval d lam)}
    (hnd : ¬ ∃ q : hcMsgInterval d lam, η = hcDiracMsg q) :
    ∃ q₁ q₂ : hcMsgInterval d lam, q₁ ∈ hcSupp η ∧ q₂ ∈ hcSupp η ∧ q₁.1 < q₂.1 := by
  have : CompactSpace (hcMsgInterval d lam) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hne : (hcSupp η).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ x : hcMsgInterval d lam,
        ∃ U : Set (hcMsgInterval d lam), IsOpen U ∧ x ∈ U ∧ (η : Measure _) U = 0 := fun x => by
      have hnot : x ∉ hcSupp η := by rw [hemp]; exact Set.notMem_empty x
      simp only [hcSupp, Set.mem_ofPred_eq, not_forall, not_lt, nonpos_iff_eq_zero] at hnot
      rcases hnot with ⟨U, hUo, hxU, h0⟩; exact ⟨U, hUo, hxU, h0⟩
    choose U hUo hxU hU0 using hall
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUo
      (fun x _ => Set.mem_iUnion.mpr ⟨x, hxU x⟩)
    have h1 : (η : Measure _) Set.univ ≤ ∑ x ∈ t, (η : Measure _) (U x) :=
      (measure_mono ht).trans (measure_biUnion_finset_le t U)
    simp only [measure_univ, hU0, Finset.sum_const_zero, nonpos_iff_eq_zero] at h1
    exact one_ne_zero h1
  rcases hne with ⟨q₁, hq₁⟩
  have hex2 : ∃ q₂ ∈ hcSupp η, q₂ ≠ q₁ := by
    by_contra hno
    push Not at hno
    have hcompl_zero : (η : Measure _) ({q₁}ᶜ : Set (hcMsgInterval d lam)) = 0 := by
      let K (m : ℕ) : Set (hcMsgInterval d lam) := {x | 1 / ((m : ℝ) + 1) ≤ |x.1 - q₁.1|}
      have hcov : ({q₁}ᶜ : Set (hcMsgInterval d lam)) ⊆ ⋃ m : ℕ, K m := fun x hx => by
        have hpos : 0 < |x.1 - q₁.1| := abs_pos.mpr (sub_ne_zero.mpr fun h =>
          hx (Set.mem_singleton_iff.mpr (Subtype.ext h)))
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
        exact Set.mem_iUnion.mpr ⟨m, hm.le⟩
      have hKm0 : ∀ m : ℕ, (η : Measure _) (K m) = 0 := fun m => by
        have hK_cl : IsClosed (K m) :=
          isClosed_le continuous_const ((continuous_subtype_val.sub continuous_const).abs)
        have hK_cp : IsCompact (K m) := hK_cl.isCompact
        have hall : ∀ x ∈ K m, ∃ U, IsOpen U ∧ x ∈ U ∧ (η : Measure _) U = 0 := fun x hx => by
          have hne_x : x ≠ q₁ := fun heq => by
            have h1 : 1 / ((m : ℝ) + 1) ≤ 0 := by simpa [K, heq] using hx
            linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity]
          have hnot : x ∉ hcSupp η := fun hs => hne_x (hno x hs)
          simp only [hcSupp, Set.mem_ofPred_eq, not_forall, not_lt, nonpos_iff_eq_zero] at hnot
          rcases hnot with ⟨U, hUo, hxU, h0⟩; exact ⟨U, hUo, hxU, h0⟩
        choose U hUo hxU hU0 using fun x : K m => hall x.1 x.2
        obtain ⟨t, ht⟩ := hK_cp.elim_finite_subcover (fun x : K m => U x) (fun x => hUo x)
          (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩)
        have hle : (η : Measure _) (K m) ≤ ∑ x ∈ t, (η : Measure _) (U x) :=
          (measure_mono ht).trans (measure_biUnion_finset_le t U)
        simp only [hU0, Finset.sum_const_zero, nonpos_iff_eq_zero] at hle
        exact hle
      exact measure_mono_null hcov (measure_iUnion_null hKm0)
    apply hnd
    refine ⟨q₁, Subtype.ext (Measure.ext fun s hs => ?_)⟩
    change (η : Measure _) s = (Measure.dirac q₁) s
    rw [Measure.dirac_apply' _ hs]
    by_cases hq : q₁ ∈ s
    · rw [Set.indicator_of_mem hq, Pi.one_apply]
      have h1 : (η : Measure _) s + (η : Measure _) sᶜ = 1 := by
        rw [← measure_union disjoint_compl_right hs.compl, Set.union_compl_self, measure_univ]
      have hsub : sᶜ ⊆ ({q₁}ᶜ : Set _) := fun x hx hmem =>
        hx ((Set.mem_singleton_iff.mp hmem) ▸ hq)
      have hsc : (η : Measure _) sᶜ = 0 := measure_mono_null hsub hcompl_zero
      rw [hsc, add_zero] at h1; exact h1
    · rw [Set.indicator_of_notMem hq]
      have hsub : s ⊆ ({q₁}ᶜ : Set _) := fun x hx hmem =>
        hq ((Set.mem_singleton_iff.mp hmem) ▸ hx)
      exact measure_mono_null hsub hcompl_zero
  rcases hex2 with ⟨q₂, hq₂, hne12⟩
  rcases lt_or_gt_of_ne (fun h => hne12 (Subtype.ext h)) with hlt | hgt
  · exact ⟨q₂, q₁, hq₂, hq₁, hlt⟩
  · exact ⟨q₁, q₂, hq₁, hq₂, hgt⟩

/-- Pushing forward a support tuple through `hcBPSub` lands in the support of `hcBPTransform η`. -/
private lemma hcBPSub_mem_hcSupp {d : ℕ} (hd : 1 ≤ d) {lam : ℝ} (hlam : 0 < lam)
    {η : ProbabilityMeasure (hcMsgInterval d lam)}
    {v : Fin (d - 1) → hcMsgInterval d lam} (hv : ∀ j, v j ∈ hcSupp η) :
    hcBPSub d lam hd hlam v ∈ hcSupp (hcBPTransform d lam hd hlam η) := by
  intro U hUo hU
  have hpre_open : IsOpen (hcBPSub d lam hd hlam ⁻¹' U) :=
    hUo.preimage (continuous_hcBPSub hd hlam)
  have hv_mem : v ∈ hcBPSub d lam hd hlam ⁻¹' U := hU
  rw [isOpen_pi_iff] at hpre_open
  rcases hpre_open v hv_mem with ⟨s, W, hWo, hWsub⟩
  let W' (j : Fin (d - 1)) : Set (hcMsgInterval d lam) := if j ∈ s then W j else Set.univ
  have hW'_open : ∀ j, IsOpen (W' j) := fun j => by
    dsimp only [W']; split_ifs with hj
    · exact (hWo j hj).1
    · exact isOpen_univ
  have hW'_mem : ∀ j, v j ∈ W' j := fun j => by
    dsimp only [W']; split_ifs with hj
    · exact (hWo j hj).2
    · trivial
  have hbox_sub : Set.univ.pi W' ⊆ hcBPSub d lam hd hlam ⁻¹' U := fun w hw =>
    hWsub fun j hj => by
      have hj' : j ∈ s := hj
      have h : w j ∈ (if j ∈ s then W j else Set.univ) := hw j (Set.mem_univ j)
      simp only [hj', ↓reduceIte] at h
      exact h
  rw [hcBPTransform, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (continuous_hcBPSub hd hlam).measurable hUo.measurableSet]
  have hpos : 0 < (Measure.pi fun _ : Fin (d - 1) => (η : Measure _)) (Set.univ.pi W') := by
    rw [Measure.pi_pi]
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ =>
      (hv j (W' j) (hW'_open j) (hW'_mem j)).ne')
  exact lt_of_lt_of_le hpos (measure_mono hbox_sub)

/-- For `d ≥ 3`, any non-Dirac BP fixed point has at least three strictly ordered points in its
support. -/
private lemma three_mem_hcSupp_of_fixedPoint {d : ℕ} (hd : 3 ≤ d) {α : ℝ} (hα : 0 < α)
    (hα2 : α < 1 / 2)
    {η : ProbabilityMeasure (hcMsgInterval d (hardcoreFugacity d (α : ℂ)).re)}
    (hfp : η ∈ hcBPFixedPoints d α (by omega) hα hα2)
    (hnd : ¬ ∃ q, η = hcDiracMsg q) :
    ∃ r₀ r₁ r₂ : hcMsgInterval d (hardcoreFugacity d (α : ℂ)).re,
      r₀ ∈ hcSupp η ∧ r₁ ∈ hcSupp η ∧ r₂ ∈ hcSupp η ∧ r₀.1 < r₁.1 ∧ r₁.1 < r₂.1 := by
  let lam := (hardcoreFugacity d (α : ℂ)).re
  have hlam : 0 < lam := (hcFug_re_eq hα hα2).2
  obtain ⟨q₁, q₂, hq₁, hq₂, hlt12⟩ := two_mem_hcSupp_of_nonDirac hnd
  let v2 : Fin (d - 1) → hcMsgInterval d lam := fun j => if j.1 ≤ 1 then q₂ else q₁
  let v1 : Fin (d - 1) → hcMsgInterval d lam := fun j => if j.1 = 0 then q₂ else q₁
  let v0 : Fin (d - 1) → hcMsgInterval d lam := fun _ => q₁
  let r0 := hcBPSub d lam (by omega) hlam v2
  let r1 := hcBPSub d lam (by omega) hlam v1
  let r2 := hcBPSub d lam (by omega) hlam v0
  have hr0_s : r0 ∈ hcSupp η := hfp ▸ hcBPSub_mem_hcSupp (by omega) hlam fun j => by
    dsimp only [v2]; split_ifs <;> assumption
  have hr1_s : r1 ∈ hcSupp η := hfp ▸ hcBPSub_mem_hcSupp (by omega) hlam fun j => by
    dsimp only [v1]; split_ifs <;> assumption
  have hr2_s : r2 ∈ hcSupp η := hfp ▸ hcBPSub_mem_hcSupp (by omega) hlam fun _ => hq₁
  have h1q1 : 0 < 1 - q₁.1 :=
    lt_of_lt_of_le (by positivity) (hcMsgInterval_bounds hlam q₁.2).2.2.1
  have h1q2 : 0 < 1 - q₂.1 :=
    lt_of_lt_of_le (by positivity) (hcMsgInterval_bounds hlam q₂.2).2.2.1
  have h1lt : 1 - q₂.1 < 1 - q₁.1 := by linarith
  have hmap_mono : ∀ {a b : ℝ}, 0 < a → a < b →
      lam * a / (1 + lam * a) < lam * b / (1 + lam * b) := by
    intro a b ha hab
    have hb : 0 < b := ha.trans hab
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hP2_pos : 0 < ∏ j : Fin (d - 1), (1 - (v2 j).1) := Finset.prod_pos fun j _ => by
    dsimp only [v2]; split_ifs <;> assumption
  have hP1_pos : 0 < ∏ j : Fin (d - 1), (1 - (v1 j).1) := Finset.prod_pos fun j _ => by
    dsimp only [v1]; split_ifs <;> assumption
  have hP21 : ∏ j : Fin (d - 1), (1 - (v2 j).1) < ∏ j : Fin (d - 1), (1 - (v1 j).1) := by
    let j1 : Fin (d - 1) := ⟨1, by omega⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j1),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j1)]
    have hrest : ∏ j ∈ Finset.univ.erase j1, (1 - (v2 j).1) =
        ∏ j ∈ Finset.univ.erase j1, (1 - (v1 j).1) :=
      Finset.prod_congr rfl fun j hj => by
        have hne : j.1 ≠ 1 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
        dsimp only [v2, v1]; by_cases h0 : j.1 = 0
        · simp [h0]
        · have hnotle : ¬ j.1 ≤ 1 := by omega
          simp [h0, hnotle]
    have hrest_pos : 0 < ∏ j ∈ Finset.univ.erase j1, (1 - (v1 j).1) :=
      Finset.prod_pos fun j _ => by dsimp only [v1]; split_ifs <;> assumption
    rw [hrest]
    refine mul_lt_mul_of_pos_right ?_ hrest_pos
    simpa [v2, v1, j1] using h1lt
  have hP10 : ∏ j : Fin (d - 1), (1 - (v1 j).1) < ∏ j : Fin (d - 1), (1 - (v0 j).1) := by
    let j0 : Fin (d - 1) := ⟨0, by omega⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0)]
    have hrest : ∏ j ∈ Finset.univ.erase j0, (1 - (v1 j).1) =
        ∏ j ∈ Finset.univ.erase j0, (1 - (v0 j).1) :=
      Finset.prod_congr rfl fun j hj => by
        have hne : j.1 ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
        simp [v1, v0, hne]
    have hrest_pos : 0 < ∏ j ∈ Finset.univ.erase j0, (1 - (v0 j).1) :=
      Finset.prod_pos fun _ _ => h1q1
    rw [hrest]
    refine mul_lt_mul_of_pos_right ?_ hrest_pos
    simpa [v1, v0, j0] using h1lt
  exact ⟨r0, r1, r2, hr0_s, hr1_s, hr2_s, hmap_mono hP2_pos hP21, hmap_mono hP1_pos hP10⟩

/-- **Strict negative `0⁺` slope for every non-Dirac BP fixed point**: if `d ≥ 3` and `η = T η`
is not a Dirac mass, then there exists `m ∈ (0, 1)` such that
`hardcoreFracFunctional d α m (hcMsgToReal η) < hcBPEnergy d α η`. -/
theorem hc_nonDirac_exists_frac_lt {d : ℕ} (hd : 3 ≤ d) {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2)
    {η : ProbabilityMeasure (hcMsgInterval d (hardcoreFugacity d (α : ℂ)).re)}
    (hfp : η ∈ hcBPFixedPoints d α (by omega) hα hα2)
    (hnd : ¬ ∃ q, η = hcDiracMsg q) :
    ∃ m : ℝ, 0 < m ∧ m < 1 ∧
      hardcoreFracFunctional d α m (hcMsgToReal η) < hcBPEnergy d α η := by
  let lam := (hardcoreFugacity d (α : ℂ)).re
  have hlam : 0 < lam := (hcFug_re_eq hα hα2).2
  let I := hcMsgInterval d lam
  have : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let μd := Measure.pi (fun _ : Fin d => (η : Measure I))
  let fV (q : Fin d → I) := Real.log (hardcoreBPVertex d α (fun i => (q i).1))
  have hfV_cont : Continuous fV := (hcLogBPVertexCM d α hα hα2).continuous
  let A := hcHoeffdingA (η : Measure I) fV
  -- Step 1: Show `∑_{|S| ≥ 3} (|S| - 2) * ∫ A_S² > 0`.
  have hpos_sum : 0 < ∑ S ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun S => 3 ≤ S.card),
      ((S.card : ℝ) - 2) * ∫ q, (A S q) ^ 2 ∂μd := by
    have hnn : 0 ≤ ∑ S ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun S => 3 ≤ S.card),
        ((S.card : ℝ) - 2) * ∫ q, (A S q) ^ 2 ∂μd :=
      Finset.sum_nonneg fun S hS => mul_nonneg (by
        have h3 : (3 : ℝ) ≤ (S.card : ℝ) := Nat.cast_le.mpr (Finset.mem_filter.mp hS).2
        linarith) (integral_nonneg fun _ => sq_nonneg _)
    rcases eq_or_lt_of_le hnn with hzero | hpos
    · exfalso
      have hA0 : ∀ S : Finset (Fin d), 3 ≤ S.card → ∫ q, (A S q) ^ 2 ∂μd = 0 := fun S hS => by
        have hterm0 : ((S.card : ℝ) - 2) * ∫ q, (A S q) ^ 2 ∂μd = 0 := by
          have hle := Finset.single_le_sum
            (f := fun S' : Finset (Fin d) => ((S'.card : ℝ) - 2) * ∫ q, (A S' q) ^ 2 ∂μd)
            (fun S' hS' => mul_nonneg (by
              have h3 : (3 : ℝ) ≤ (S'.card : ℝ) := Nat.cast_le.mpr (Finset.mem_filter.mp hS').2
              linarith) (integral_nonneg fun _ => sq_nonneg _))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩)
          have hnnS : 0 ≤ ((S.card : ℝ) - 2) * ∫ q, (A S q) ^ 2 ∂μd :=
            mul_nonneg (by have : (3 : ℝ) ≤ (S.card : ℝ) := Nat.cast_le.mpr hS; linarith)
              (integral_nonneg fun _ => sq_nonneg _)
          linarith
        have hc_pos : (0 : ℝ) < (S.card : ℝ) - 2 := by
          have : (3 : ℝ) ≤ (S.card : ℝ) := Nat.cast_le.mpr hS; linarith
        exact (mul_eq_zero.mp hterm0).resolve_left hc_pos.ne'
      -- Deduce `fV q = ∑_{|S| ≤ 2} A_S q` on `(hcSupp η)^d` by continuity.
      let g2 (q : Fin d → I) : ℝ :=
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun S => S.card ≤ 2), A S q
      have hdiff_zero : ∫ q, (fV q - g2 q) ^ 2 ∂μd = 0 := by
        have hrew : ∀ q : Fin d → I, fV q - g2 q =
            ∑ S ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun S => 3 ≤ S.card), A S q :=
          fun q => by
            have htot := sum_hcHoeffdingA_eq_hcCondAvg (η : Measure I) fV Finset.univ q
            have huniv : hcCondAvg (η : Measure I) fV Finset.univ q = fV q := by
              dsimp only [hcCondAvg]
              simp only [Finset.mem_univ, ↓reduceIte, integral_const, probReal_univ, one_smul]
            rw [huniv, Finset.powerset_univ] at htot
            have hpart : (Finset.univ : Finset (Finset (Fin d))) =
                Finset.univ.filter (fun S => S.card ≤ 2) ∪
                Finset.univ.filter (fun S => 3 ≤ S.card) := by
              ext S; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
                true_iff]; omega
            have hdisj : Disjoint (Finset.univ.filter (fun S : Finset (Fin d) => S.card ≤ 2))
                (Finset.univ.filter (fun S : Finset (Fin d) => 3 ≤ S.card)) := by
              rw [Finset.disjoint_left]; intro S h1 h2
              have := (Finset.mem_filter.mp h1).2
              have := (Finset.mem_filter.mp h2).2
              omega
            rw [hpart, Finset.sum_union hdisj] at htot
            dsimp only [g2, A]; linarith
        simp_rw [hrew]
        rw [integral_sq_sum_hcHoeffdingA (η : Measure I) hfV_cont]
        exact Finset.sum_eq_zero fun S hS => hA0 S (Finset.mem_filter.mp hS).2
      have hfV_eq_g2 : ∀ q : Fin d → I, (∀ i, q i ∈ hcSupp η) → fV q = g2 q := by
        intro q hq
        by_contra hne_q
        have hpos_q : 0 < (fV q - g2 q) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne_q)
        have hcont_sq : Continuous (fun r : Fin d → I => (fV r - g2 r) ^ 2) := by
          have hg2_cont : Continuous g2 :=
            continuous_sum_finset_slope fun S _ =>
              continuous_hcHoeffdingA (η : Measure I) hfV_cont S
          exact (hfV_cont.sub hg2_cont).pow 2
        let U : Set (Fin d → I) := {r | (fV q - g2 q) ^ 2 / 2 < (fV r - g2 r) ^ 2}
        have hUo : IsOpen U := isOpen_lt continuous_const hcont_sq
        have hqU : q ∈ U := by dsimp only [U, Set.mem_ofPred_eq]; linarith
        rw [isOpen_pi_iff] at hUo
        rcases hUo q hqU with ⟨s, W, hWo, hWsub⟩
        let W' (i : Fin d) : Set I := if i ∈ s then W i else Set.univ
        have hW'_open : ∀ i, IsOpen (W' i) := fun i => by
          dsimp only [W']; split_ifs with hi
          · exact (hWo i hi).1
          · exact isOpen_univ
        have hW'_mem : ∀ i, q i ∈ W' i := fun i => by
          dsimp only [W']; split_ifs with hi
          · exact (hWo i hi).2
          · trivial
        have hbox_pos : 0 < μd (Set.univ.pi W') := by
          dsimp only [μd]; rw [Measure.pi_pi]
          exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ =>
            (hq i (W' i) (hW'_open i) (hW'_mem i)).ne')
        have hbox_meas : MeasurableSet (Set.univ.pi W') :=
          MeasurableSet.univ_pi fun i => (hW'_open i).measurableSet
        have hbox_sub : Set.univ.pi W' ⊆ U := fun r hr =>
          hWsub fun i hi => by
            have hi' : i ∈ s := hi
            have h : r i ∈ (if i ∈ s then W i else Set.univ) := hr i (Set.mem_univ i)
            simp only [hi', ↓reduceIte] at h
            exact h
        have hInt_sq : Integrable (fun r : Fin d → I => (fV r - g2 r) ^ 2) μd :=
          hcont_sq.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hind_le : ∀ r : Fin d → I,
            (Set.univ.pi W').indicator (fun _ => (fV q - g2 q) ^ 2 / 2) r ≤
              (fV r - g2 r) ^ 2 := by
          intro r; by_cases hr : r ∈ Set.univ.pi W'
          · rw [Set.indicator_of_mem hr]; exact (hbox_sub hr).le
          · rw [Set.indicator_of_notMem hr]; exact sq_nonneg _
        have hgt0 : 0 < ∫ r, (fV r - g2 r) ^ 2 ∂μd := by
          calc 0 < ((fV q - g2 q) ^ 2 / 2) * (μd (Set.univ.pi W')).toReal :=
                mul_pos (by linarith) (ENNReal.toReal_pos hbox_pos.ne' (measure_ne_top _ _))
            _ = ∫ r, (Set.univ.pi W').indicator (fun _ => (fV q - g2 q) ^ 2 / 2) r ∂μd := by
                rw [integral_indicator_const _ hbox_meas, smul_eq_mul, mul_comm, Measure.real]
            _ ≤ ∫ r, (fV r - g2 r) ^ 2 ∂μd :=
                integral_mono ((integrable_const _).indicator hbox_meas) hInt_sq hind_le
        linarith
      -- Evaluate alternating 4-point difference on 3 distinct support points `r₀ < r₁ < r₂`.
      obtain ⟨r0, r1, r2, hr0, hr1, hr2, hlt01, hlt12⟩ :=
        three_mem_hcSupp_of_fixedPoint hd hα hα2 hfp hnd
      let i0 : Fin d := ⟨0, by omega⟩
      let i1 : Fin d := ⟨1, by omega⟩
      let i2 : Fin d := ⟨2, by omega⟩
      let mkTuple (x y z : I) : Fin d → I := fun i =>
        if i = i0 then x else if i = i1 then y else if i = i2 then z else r0
      have hmk_supp : ∀ x y z : I, x ∈ hcSupp η → y ∈ hcSupp η → z ∈ hcSupp η →
          ∀ i : Fin d, mkTuple x y z i ∈ hcSupp η := fun x y z hx hy hz i => by
        dsimp only [mkTuple]; split_ifs <;> assumption
      -- Every `A_S` with `S.card ≤ 2` has alternating 4-point difference independent of `z`.
      have hA_const : ∀ (S : Finset (Fin d)), S.card ≤ 2 → ∀ z₁ z₂ : I,
          (A S (mkTuple r1 r1 z₁) - A S (mkTuple r1 r0 z₁) -
            A S (mkTuple r0 r1 z₁) + A S (mkTuple r0 r0 z₁)) =
          (A S (mkTuple r1 r1 z₂) - A S (mkTuple r1 r0 z₂) -
            A S (mkTuple r0 r1 z₂) + A S (mkTuple r0 r0 z₂)) := by
        intro S hS z₁ z₂
        have hdep : ∀ q₁ q₂ : Fin d → I, (∀ i ∈ S, q₁ i = q₂ i) → A S q₁ = A S q₂ := by
          intro q₁ q₂ hq; dsimp only [A, hcHoeffdingA]
          refine Finset.sum_congr rfl fun J hJ => congrArg _ ?_
          dsimp only [hcCondAvg]
          exact integral_congr_ae (ae_of_all _ fun t => congrArg fV (funext fun i => by
            by_cases hi : i ∈ J
            · simp only [hi, ↓reduceIte]; exact hq i (Finset.mem_powerset.mp hJ hi)
            · simp only [hi, ↓reduceIte]))
        have hnot_all : ¬ (i0 ∈ S ∧ i1 ∈ S ∧ i2 ∈ S) := by
          rintro ⟨h0, h1, h2⟩
          have hsub : ({i0, i1, i2} : Finset (Fin d)) ⊆ S := by
            intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl | rfl <;> assumption
          have hcard3 : ({i0, i1, i2} : Finset (Fin d)).card = 3 := by
            have h01 : i0 ≠ i1 := fun h => by
              have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
            have h02 : i0 ≠ i2 := fun h => by
              have := congrArg Fin.val h; dsimp [i0, i2] at this; omega
            have h12 : i1 ≠ i2 := fun h => by
              have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
            rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
              Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
          have := Finset.card_le_card hsub; omega
        by_cases h0 : i0 ∈ S
        · by_cases h1 : i1 ∈ S
          · have h2 : i2 ∉ S := fun h2 => hnot_all ⟨h0, h1, h2⟩
            have heq : ∀ x y : I, A S (mkTuple x y z₁) = A S (mkTuple x y z₂) := fun x y =>
              hdep _ _ fun i hi => by
                dsimp only [mkTuple]
                have hi2 : i ≠ i2 := fun h => h2 (h ▸ hi)
                simp [hi2]
            rw [heq r1 r1, heq r1 r0, heq r0 r1, heq r0 r0]
          · have heq : ∀ x z : I, A S (mkTuple x r1 z) = A S (mkTuple x r0 z) := fun x z =>
              hdep _ _ fun i hi => by
                dsimp only [mkTuple]
                have hi1 : i ≠ i1 := fun h => h1 (h ▸ hi)
                simp [hi1]
            rw [heq r1 z₁, heq r0 z₁, heq r1 z₂, heq r0 z₂]; ring
        · have heq : ∀ y z : I, A S (mkTuple r1 y z) = A S (mkTuple r0 y z) := fun y z =>
            hdep _ _ fun i hi => by
              dsimp only [mkTuple]
              have hi0 : i ≠ i0 := fun h => h0 (h ▸ hi)
              simp [hi0]
          rw [heq r1 z₁, heq r0 z₁, heq r1 z₂, heq r0 z₂]; ring
      let Dfn (z : I) : ℝ :=
        fV (mkTuple r1 r1 z) - fV (mkTuple r1 r0 z) - fV (mkTuple r0 r1 z) + fV (mkTuple r0 r0 z)
      have hD_const : ∀ z₁ z₂ : I, z₁ ∈ hcSupp η → z₂ ∈ hcSupp η → Dfn z₁ = Dfn z₂ := by
        intro z₁ z₂ hz₁ hz₂
        dsimp only [Dfn]
        rw [hfV_eq_g2 _ (hmk_supp r1 r1 z₁ hr1 hr1 hz₁),
          hfV_eq_g2 _ (hmk_supp r1 r0 z₁ hr1 hr0 hz₁),
          hfV_eq_g2 _ (hmk_supp r0 r1 z₁ hr0 hr1 hz₁),
          hfV_eq_g2 _ (hmk_supp r0 r0 z₁ hr0 hr0 hz₁),
          hfV_eq_g2 _ (hmk_supp r1 r1 z₂ hr1 hr1 hz₂),
          hfV_eq_g2 _ (hmk_supp r1 r0 z₂ hr1 hr0 hz₂),
          hfV_eq_g2 _ (hmk_supp r0 r1 z₂ hr0 hr1 hz₂),
          hfV_eq_g2 _ (hmk_supp r0 r0 z₂ hr0 hr0 hz₂)]
        dsimp only [g2]
        simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun S hS => hA_const S (Finset.mem_filter.mp hS).2 z₁ z₂
      -- Compute `exp (Dfn z) = 1 + c * (b - a)^2 * w / (1 + c * a * b * w)^2`.
      let a : ℝ := 1 - r0.1
      let b : ℝ := 1 - r1.1
      have ha_pos : 0 < a :=
        lt_of_lt_of_le (by positivity) (hcMsgInterval_bounds hlam r0.2).2.2.1
      have hb_pos : 0 < b :=
        lt_of_lt_of_le (by positivity) (hcMsgInterval_bounds hlam r1.2).2.2.1
      have hab_ne : b - a ≠ 0 := by dsimp only [a, b]; linarith
      let c : ℝ := lam * a ^ (d - 3)
      have hc_pos : 0 < c := by positivity
      have hV_mk : ∀ x y z : I,
          hardcoreBPVertex d α (fun i => (mkTuple x y z i).1) =
          1 + c * ((1 - x.1) * (1 - y.1) * (1 - z.1)) := fun x y z => by
        dsimp only [hardcoreBPVertex]
        have h01 : i0 ≠ i1 := fun h => by
          have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
        have h02 : i0 ≠ i2 := fun h => by
          have := congrArg Fin.val h; dsimp [i0, i2] at this; omega
        have h12 : i1 ≠ i2 := fun h => by
          have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
        let S3 : Finset (Fin d) := {i0, i1, i2}
        have hprod : ∏ i : Fin d, (1 - (mkTuple x y z i).1) =
            (∏ i ∈ S3, (1 - (mkTuple x y z i).1)) *
            ∏ i ∈ Finset.univ \ S3, (1 - (mkTuple x y z i).1) := by
          rw [← Finset.prod_union disjoint_sdiff_self_right,
            Finset.union_sdiff_of_subset (Finset.subset_univ S3)]
        have hS3_eq : ∏ i ∈ S3, (1 - (mkTuple x y z i).1) =
            (1 - x.1) * (1 - y.1) * (1 - z.1) := by
          dsimp only [S3]
          rw [Finset.prod_insert (by simp [h01, h02]),
            Finset.prod_insert (by simp [h12]), Finset.prod_singleton]
          simp [mkTuple, h01.symm, h02.symm, h12.symm]; ring
        have hrest_eq : ∏ i ∈ Finset.univ \ S3, (1 - (mkTuple x y z i).1) = a ^ (d - 3) := by
          have hcard : (Finset.univ \ S3).card = d - 3 := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ S3), Finset.card_univ,
              Fintype.card_fin]
            have hcard3 : S3.card = 3 := by
              dsimp only [S3]
              rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
                Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
            rw [hcard3]
          have hconst : ∀ i ∈ Finset.univ \ S3, 1 - (mkTuple x y z i).1 = a := fun i hi => by
            have hnot := (Finset.mem_sdiff.mp hi).2
            simp only [S3, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            simp [mkTuple, hnot.1, hnot.2.1, hnot.2.2, a]
          rw [Finset.prod_congr rfl hconst, Finset.prod_const, hcard]
        rw [hprod, hS3_eq, hrest_eq]; dsimp only [c, lam]; ring
      have hexpD : ∀ z : I, Real.exp (Dfn z) =
          1 + c * (b - a) ^ 2 * (1 - z.1) / (1 + c * a * b * (1 - z.1)) ^ 2 := fun z => by
        let w := 1 - z.1
        have hw_pos : 0 < w :=
          lt_of_lt_of_le (by positivity) (hcMsgInterval_bounds hlam z.2).2.2.1
        have hp1 : 0 < 1 + c * (b * b * w) := by positivity
        have hp2 : 0 < 1 + c * (b * a * w) := by positivity
        have hp3 : 0 < 1 + c * (a * b * w) := by positivity
        have hp4 : 0 < 1 + c * (a * a * w) := by positivity
        dsimp only [Dfn, fV]
        rw [hV_mk, hV_mk, hV_mk, hV_mk]
        change Real.exp (Real.log (1 + c * (b * b * w)) - Real.log (1 + c * (b * a * w)) -
          Real.log (1 + c * (a * b * w)) + Real.log (1 + c * (a * a * w))) = _
        rw [Real.exp_add, Real.exp_sub, Real.exp_sub, Real.exp_log hp1, Real.exp_log hp2,
          Real.exp_log hp3, Real.exp_log hp4]
        have hden : 0 < 1 + c * a * b * w := by positivity
        have hden2 : 1 + c * (b * a * w) = 1 + c * a * b * w := by ring
        have hden3 : 1 + c * (a * b * w) = 1 + c * a * b * w := by ring
        change ((1 + c * (b * b * w)) / (1 + c * (b * a * w))) /
            (1 + c * (a * b * w)) * (1 + c * (a * a * w)) =
          1 + c * (b - a) ^ 2 * w / (1 + c * a * b * w) ^ 2
        rw [hden2, hden3]
        field_simp [hden.ne']
        ring
      -- Level equation `(C - 1) * (1 + c a b w)^2 = c (b - a)^2 w` has at most 2 roots.
      let C := Real.exp (Dfn r0)
      have hC_gt1 : 1 < C := by
        dsimp only [C]; rw [hexpD r0]
        have hw0 : 0 < 1 - r0.1 := ha_pos
        have hnum : 0 < c * (b - a) ^ 2 * (1 - r0.1) := by positivity
        have hden : 0 < (1 + c * a * b * (1 - r0.1)) ^ 2 := by positivity
        linarith [div_pos hnum hden]
      have hquad : ∀ z : I, z ∈ hcSupp η →
          (C - 1) * (1 + c * a * b * (1 - z.1)) ^ 2 = c * (b - a) ^ 2 * (1 - z.1) := fun z hz => by
        have hCz : C = 1 + c * (b - a) ^ 2 * (1 - z.1) / (1 + c * a * b * (1 - z.1)) ^ 2 := by
          dsimp only [C]; rw [hD_const r0 z hr0 hz, hexpD z]
        have hw_pos : 0 < 1 - z.1 :=
          lt_of_lt_of_le (by positivity) (hcMsgInterval_bounds hlam z.2).2.2.1
        have hden : 0 < (1 + c * a * b * (1 - z.1)) ^ 2 := by positivity
        have hsub : C - 1 = c * (b - a) ^ 2 * (1 - z.1) / (1 + c * a * b * (1 - z.1)) ^ 2 := by
          linarith
        rw [hsub, div_mul_cancel₀ _ hden.ne']
      let w0 := 1 - r0.1; let w1 := 1 - r1.1; let w2 := 1 - r2.1
      have hq0 := hquad r0 hr0; have hq1 := hquad r1 hr1; have hq2 := hquad r2 hr2
      let A_q := (C - 1) * (c * a * b) ^ 2
      let B_q := 2 * (C - 1) * (c * a * b) - c * (b - a) ^ 2
      have hAq_pos : 0 < A_q := by
        have hC1 : 0 < C - 1 := by linarith
        positivity
      have hpoly : ∀ w : ℝ, (C - 1) * (1 + c * a * b * w) ^ 2 = c * (b - a) ^ 2 * w →
          A_q * w ^ 2 + B_q * w + (C - 1) = 0 := fun w h => by
        dsimp only [A_q, B_q]
        linarith [show (C - 1) * (1 + c * a * b * w) ^ 2 =
          (C - 1) * (c * a * b) ^ 2 * w ^ 2 + 2 * (C - 1) * (c * a * b) * w + (C - 1) by ring]
      have hp0 := hpoly w0 hq0; have hp1 := hpoly w1 hq1; have hp2 := hpoly w2 hq2
      have hd01 : w0 - w1 ≠ 0 := by dsimp only [w0, w1]; linarith
      have hd02 : w0 - w2 ≠ 0 := by dsimp only [w0, w2]; linarith
      have hd12 : w1 - w2 ≠ 0 := by dsimp only [w1, w2]; linarith
      have hsum01 : A_q * (w0 + w1) + B_q = 0 := by
        have h := show (w0 - w1) * (A_q * (w0 + w1) + B_q) = 0 by linarith
        exact (mul_eq_zero.mp h).resolve_left hd01
      have hsum02 : A_q * (w0 + w2) + B_q = 0 := by
        have h := show (w0 - w2) * (A_q * (w0 + w2) + B_q) = 0 by linarith
        exact (mul_eq_zero.mp h).resolve_left hd02
      have hcontr : A_q * (w1 - w2) = 0 := by linarith
      exact (mul_eq_zero.mp hcontr).elim hAq_pos.ne' hd12
    · exact hpos
  -- Step 2: Combine `hardcoreFracFunctional_zero_right` with `hcHoeffding_slope_eq`.
  have hslope := (hardcoreFracFunctional_zero_right hα hα2 η).2
  rw [hcHoeffding_slope_eq (by omega) hα hα2 hfp] at hslope
  let L := -(1 / 4) * ∑ S ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun S => 3 ≤ S.card),
      ((S.card : ℝ) - 2) * ∫ q, (A S q) ^ 2 ∂μd
  have hL_neg : L < 0 := by dsimp only [L]; linarith
  have hev : ∀ᶠ m : ℝ in 𝓝[>] 0,
      (hardcoreFracFunctional d α m (hcMsgToReal η) - hcBPEnergy d α η) / m < 0 :=
    hslope.eventually (gt_mem_nhds hL_neg)
  have hev2 : ∀ᶠ m : ℝ in 𝓝[>] 0, m ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨m, hm_lt, hm_Ioo⟩ := (hev.and hev2).exists
  have hlt : hardcoreFracFunctional d α m (hcMsgToReal η) - hcBPEnergy d α η < 0 := by
    have := mul_neg_of_neg_of_pos hm_lt hm_Ioo.1
    rwa [div_mul_cancel₀ _ hm_Ioo.1.ne'] at this
  exact ⟨m, hm_Ioo.1, hm_Ioo.2, by linarith⟩

end NonDiracStrictSlope

end Papers.arxiv_2610_40510
