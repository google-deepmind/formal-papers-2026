module
/- Source paper attribution: Formalization of: Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold",
arXiv:2610.40510v2, https://arxiv.org/abs/2610.40510 (author-contributed under the Google CLA and
Apache-2.0). -/

public import Papers.arxiv_2610_40510.SpinModels
public import Papers.arxiv_2610_40510.HardcoreFiniteGraph
public import Papers.arxiv_2610_40510.VariationalBridges

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Topology.Algebra.Monoid
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hardcore Belief Propagation Operator, Compactness, and Bethe Energy

Formalizes the BP operator `T` on the compact space `ProbabilityMeasure (hcMsgInterval d lam)`,
the Bethe energy `ℱ_0` (`hcBPEnergy`), the cavity increment functional `Φ` (`hcIncrementFunc`),
the variational value `b_*` (`hcBStar`), the BP vertex–edge identity **Eq. (17)**
(`hcIncrementFunc_eq_two_mul_hcBPEnergy`), the moment-discrepancy compactness bound for Lemma 4.6
(`hcIncrementFunc_ge_bStar_sub_moments`), and uniqueness of Dirac BP fixed points
(`hcDirac_fixed_point_unique`) from Section 4.1 of Chen–Wang–Zhang,
*Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold*
(arXiv:2610.40510v2).
-/

public section

namespace Papers.arxiv_2610_40510

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators ENNReal Finset ProbabilityTheory

section HardcoreBPOperator

/-! ### 1. Basic Bounds on `hcMsgInterval` and `hcBPMap` -/

/-- Every `x ∈ hcMsgInterval d lam` satisfies `0 < x`, `x ≤ lam / (1 + lam) < 1`, and
`1 / (1 + lam) ≤ 1 - x ≤ 1`. -/
lemma hcMsgInterval_bounds {d : ℕ} {lam x : ℝ} (hlam : 0 < lam)
    (hx : x ∈ hcMsgInterval d lam) :
    0 < x ∧ x ≤ lam / (1 + lam) ∧ 1 / (1 + lam) ≤ 1 - x ∧ 1 - x ≤ 1 := by
  have h1lam : 0 < 1 + lam := by linarith
  have hxpos : 0 < x := lt_of_lt_of_le (by positivity) hx.1
  have h1 : 1 - lam / (1 + lam) = 1 / (1 + lam) := by field_simp [h1lam.ne']; ring
  exact ⟨hxpos, hx.2, by linarith [hx.2], by linarith⟩

/-- `hcBPMap d lam` maps `(hcMsgInterval d lam)^{d - 1}` into `hcMsgInterval d lam`. -/
lemma hcBPMap_mem_interval {d : ℕ} (hd : 1 ≤ d) {lam : ℝ} (hlam : 0 < lam)
    {q : Fin (d - 1) → ℝ} (hq : ∀ j, q j ∈ hcMsgInterval d lam) :
    hcBPMap d lam q ∈ hcMsgInterval d lam := by
  have h1lam : 0 < 1 + lam := by linarith
  set P := ∏ j : Fin (d - 1), (1 - q j)
  have h1q : ∀ j, 1 / (1 + lam) ≤ 1 - q j ∧ 1 - q j ≤ 1 := fun j =>
    ⟨(hcMsgInterval_bounds hlam (hq j)).2.2.1, (hcMsgInterval_bounds hlam (hq j)).2.2.2⟩
  have hP_lo : 1 / (1 + lam) ^ (d - 1) ≤ P := by
    calc 1 / (1 + lam) ^ (d - 1) = ∏ _j : Fin (d - 1), (1 / (1 + lam)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div_pow]
      _ ≤ P := Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => (h1q j).1
  have hP_hi : P ≤ 1 := (Finset.prod_le_prod₀ (fun j _ => le_trans (by positivity) (h1q j).1)
    fun j _ => (h1q j).2).trans_eq Finset.prod_const_one
  have hP_pos : 0 < P := lt_of_lt_of_le (by positivity) hP_lo
  constructor
  · dsimp only [hcBPMap]
    rw [div_le_div_iff₀ (pow_pos h1lam d) (by positivity)]
    have hpow : (1 + lam) ^ d = (1 + lam) * (1 + lam) ^ (d - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hd]
    have h3 : 1 ≤ (1 + lam) ^ (d - 1) * P := by
      have := mul_le_mul_of_nonneg_left hP_lo (pow_pos h1lam (d - 1)).le
      rwa [mul_one_div_cancel (pow_pos h1lam (d - 1)).ne'] at this
    have h1 : lam * (1 + lam * P) ≤ lam * (1 + lam) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hlam.le
    calc lam * (1 + lam * P) ≤ lam * (1 + lam) := h1
      _ = lam * (1 + lam) * 1 := (mul_one _).symm
      _ ≤ lam * (1 + lam) * ((1 + lam) ^ (d - 1) * P) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = lam * P * (1 + lam) ^ d := by rw [hpow]; ring
  · dsimp only [hcBPMap]
    rw [div_le_div_iff₀ (by positivity) h1lam]; nlinarith

/-- Positive lower and upper bounds on `hardcoreBPVertex d α q` on `hcMsgInterval`. -/
lemma hardcoreBPVertex_bounds {d : ℕ} {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2)
    {q : Fin d → ℝ} (hq : ∀ i, q i ∈ hcMsgInterval d (hardcoreFugacity d (α : ℂ)).re) :
    1 ≤ hardcoreBPVertex d α q ∧
      hardcoreBPVertex d α q ≤ 1 + (hardcoreFugacity d (α : ℂ)).re := by
  have hlam : 0 < (hardcoreFugacity d (α : ℂ)).re := (hcFug_re_eq hα hα2).2
  have h1lam : 0 < 1 + (hardcoreFugacity d (α : ℂ)).re := by linarith
  have hP_nn : 0 ≤ ∏ i : Fin d, (1 - q i) := Finset.prod_nonneg fun i _ =>
    le_trans (by positivity) (hcMsgInterval_bounds hlam (hq i)).2.2.1
  have hP_le1 : ∏ i : Fin d, (1 - q i) ≤ 1 :=
    (Finset.prod_le_prod₀ (fun i _ =>
        le_trans (by positivity) (hcMsgInterval_bounds hlam (hq i)).2.2.1)
      fun i _ => (hcMsgInterval_bounds hlam (hq i)).2.2.2).trans_eq Finset.prod_const_one
  exact ⟨by dsimp only [hardcoreBPVertex]; nlinarith,
    by dsimp only [hardcoreBPVertex]; nlinarith⟩

/-- Positive lower and upper bounds on `hardcoreBPEdge q₁ q₂` on `hcMsgInterval`. -/
lemma hardcoreBPEdge_bounds {d : ℕ} {lam q₁ q₂ : ℝ} (hlam : 0 < lam)
    (hq₁ : q₁ ∈ hcMsgInterval d lam) (hq₂ : q₂ ∈ hcMsgInterval d lam) :
    1 / (1 + lam) ≤ hardcoreBPEdge q₁ q₂ ∧ hardcoreBPEdge q₁ q₂ ≤ 1 := by
  have h1lam : 0 < 1 + lam := by linarith
  rcases hcMsgInterval_bounds hlam hq₁ with ⟨hq1p, hq1u, h1q1, _⟩
  rcases hcMsgInterval_bounds hlam hq₂ with ⟨hq2p, hq2u, _, _⟩
  have hq2_le1 : q₂ ≤ 1 := hq2u.trans ((div_le_one h1lam).mpr (by linarith))
  exact ⟨by dsimp only [hardcoreBPEdge]; nlinarith,
    by dsimp only [hardcoreBPEdge]; nlinarith⟩

/-- Tree fixed point `θ_α = α / (1 - α)` lies in `hcMsgInterval d (λ(α))` and satisfies
`θ_α / (1 - θ_α)^d = λ(α)`. -/
lemma hcTheta_mem_interval {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2) :
    let lam := (hardcoreFugacity d (α : ℂ)).re
    let θ := α / (1 - α)
    θ / (1 - θ) ^ d = lam ∧
      hcBPMap d lam (fun _ => θ) = θ ∧
      θ ∈ hcMsgInterval d lam := by
  intro lam θ
  have h1α : 0 < 1 - α := by linarith
  have h2α : 0 < 1 - 2 * α := by linarith
  have hlam_eq : lam = α * (1 - α) ^ (d - 1) / (1 - 2 * α) ^ d := (hcFug_re_eq hα hα2).1
  have hlam : 0 < lam := (hcFug_re_eq hα hα2).2
  have h1lam : 0 < 1 + lam := by linarith
  have hθ_pos : 0 < θ := div_pos hα h1α
  have h1θ : 1 - θ = (1 - 2 * α) / (1 - α) := by dsimp only [θ]; field_simp [h1α.ne']; ring
  have h1θ_pos : 0 < 1 - θ := by rw [h1θ]; positivity
  have hrec : θ / (1 - θ) ^ d = lam := by
    rw [hlam_eq, h1θ, div_pow]
    have hpow : (1 - α) ^ d = (1 - α) ^ (d - 1) * (1 - α) := by
      rw [← pow_succ, Nat.sub_add_cancel hd]
    dsimp only [θ]; rw [hpow]; field_simp [h1α.ne', h2α.ne']
  have hbp : hcBPMap d lam (fun _ => θ) = θ := by
    dsimp only [hcBPMap]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hprod : lam * (1 - θ) ^ (d - 1) = θ / (1 - θ) := by
      rw [← hrec]
      have hpow : (1 - θ) ^ d = (1 - θ) ^ (d - 1) * (1 - θ) := by
        rw [← pow_succ, Nat.sub_add_cancel hd]
      rw [hpow]; field_simp [h1θ_pos.ne']
    rw [hprod]
    field_simp [h1θ_pos.ne']; ring
  have hmem : θ ∈ hcMsgInterval d lam := by
    have hθ_le : θ ≤ lam / (1 + lam) := by
      rw [le_div_iff₀ h1lam, ← hrec]
      have h1d : (1 - θ) ^ d ≤ 1 - θ := by
        have : (1 - θ) ^ d = (1 - θ) ^ (d - 1) * (1 - θ) := by
          rw [← pow_succ, Nat.sub_add_cancel hd]
        rw [this]
        exact (mul_le_mul_of_nonneg_right
          (pow_le_one₀ h1θ_pos.le (by linarith)) h1θ_pos.le).trans_eq (one_mul _)
      have hle : θ * (1 + θ / (1 - θ) ^ d) ≤ θ / (1 - θ) ^ d := by
        have hpos : 0 < (1 - θ) ^ d := pow_pos h1θ_pos d
        rw [mul_add, mul_one, mul_div_assoc']
        have : θ + θ * θ / (1 - θ) ^ d = (θ * (1 - θ) ^ d + θ * θ) / (1 - θ) ^ d := by
          field_simp [hpos.ne']
        rw [this]
        exact div_le_div_of_nonneg_right (by nlinarith) hpos.le
      exact hle
    have hθ_ge : lam / (1 + lam) ^ d ≤ θ := by
      have h1θ_ge : 1 / (1 + lam) ≤ 1 - θ := by
        have h' : 1 - lam / (1 + lam) = 1 / (1 + lam) := by field_simp [h1lam.ne']; ring
        linarith
      have hpow_ge : 1 / (1 + lam) ^ d ≤ (1 - θ) ^ d := by
        rw [← one_div_pow]
        exact pow_le_pow_left₀ (by positivity) h1θ_ge d
      have h1 : lam / (1 + lam) ^ d = lam * (1 / (1 + lam) ^ d) := by ring
      have h2 : θ = lam * (1 - θ) ^ d := by
        rw [← hrec]; field_simp [(pow_pos h1θ_pos d).ne']
      rw [h1]
      calc lam * (1 / (1 + lam) ^ d) ≤ lam * (1 - θ) ^ d :=
            mul_le_mul_of_nonneg_left hpow_ge hlam.le
        _ = θ := h2.symm
    exact ⟨hθ_ge, hθ_le⟩
  exact ⟨hrec, hbp, hmem⟩

/-! ### 2. BP Operator, Functionals, Compactness, and Variational Value `b_*` -/

/-- Subtype-valued BP map `𝒯 : I_λ^{d-1} → I_λ`. -/
@[expose] noncomputable def hcBPSub (d : ℕ) (lam : ℝ) (hd : 1 ≤ d) (hlam : 0 < lam)
    (q : Fin (d - 1) → hcMsgInterval d lam) : hcMsgInterval d lam :=
  ⟨hcBPMap d lam (fun j => (q j).1), hcBPMap_mem_interval hd hlam (fun j => (q j).2)⟩

lemma continuous_hcBPSub {d : ℕ} (hd : 1 ≤ d) {lam : ℝ} (hlam : 0 < lam) :
    Continuous (hcBPSub d lam hd hlam) := by
  refine Continuous.subtype_mk ?_ _
  have hP_cont : Continuous (fun q : Fin (d - 1) → hcMsgInterval d lam =>
      ∏ j : Fin (d - 1), (1 - (q j).1)) := by fun_prop
  refine (continuous_const.mul hP_cont).div (continuous_const.add (continuous_const.mul hP_cont))
    fun q => ?_
  have hP_nn : 0 ≤ ∏ j : Fin (d - 1), (1 - (q j).1) := Finset.prod_nonneg fun j _ =>
    le_trans (by positivity : (0 : ℝ) ≤ 1 / (1 + lam)) (hcMsgInterval_bounds hlam (q j).2).2.2.1
  linarith [mul_nonneg hlam.le hP_nn]

/-- Hardcore BP operator `T : 𝒫(I_λ) → 𝒫(I_λ)`. -/
@[expose] noncomputable def hcBPTransform (d : ℕ) (lam : ℝ) (hd : 1 ≤ d) (hlam : 0 < lam)
    (η : ProbabilityMeasure (hcMsgInterval d lam)) : ProbabilityMeasure (hcMsgInterval d lam) :=
  (ProbabilityMeasure.pi (fun _ : Fin (d - 1) => η)).map (hcBPSub d lam hd hlam)

lemma continuous_hcBPTransform {d : ℕ} (hd : 1 ≤ d) {lam : ℝ} (hlam : 0 < lam) :
    Continuous (hcBPTransform d lam hd hlam) :=
  (ProbabilityMeasure.continuous_map (continuous_hcBPSub hd hlam)).comp
    (ProbabilityMeasure.continuous_pi.comp (continuous_pi fun _ => continuous_id))

/-- Pushforward of `η ∈ 𝒫(I_λ)` to `ProbabilityMeasure ℝ` via subtype inclusion. -/
@[expose] noncomputable def hcMsgToReal {d : ℕ} {lam : ℝ}
    (η : ProbabilityMeasure (hcMsgInterval d lam)) : ProbabilityMeasure ℝ :=
  η.map (Subtype.val : hcMsgInterval d lam → ℝ)

lemma hcMsgToReal_isCompactlySupportedInUnitHalfOpen {d : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (η : ProbabilityMeasure (hcMsgInterval d lam)) :
    IsCompactlySupportedInUnitHalfOpen (hcMsgToReal η) := by
  have h1lam : 0 < 1 + lam := by linarith
  refine ⟨1 / (1 + lam), by positivity, ?_⟩
  have h1 : 1 - 1 / (1 + lam) = lam / (1 + lam) := by field_simp [h1lam.ne']; ring
  rw [hcMsgToReal, ProbabilityMeasure.toMeasure_map,
    ae_map_iff continuous_subtype_val.measurable.aemeasurable
      (measurableSet_Icc.congr (by ext x; rfl))]
  exact ae_of_all _ fun x =>
    ⟨(hcMsgInterval_bounds hlam x.2).1.le, by rw [h1]; exact (hcMsgInterval_bounds hlam x.2).2.1⟩

/-- Continuous map `log V^BP` on `I_λ^d`. -/
@[expose] noncomputable def hcLogBPVertexCM (d : ℕ) (α : ℝ) (hα : 0 < α) (hα2 : α < 1 / 2) :
    C(Fin d → hcMsgInterval d (hardcoreFugacity d (α : ℂ)).re, ℝ) :=
  ⟨fun q => Real.log (hardcoreBPVertex d α (fun i => (q i).1)), by
    have hV_cont : Continuous (fun q : Fin d → hcMsgInterval d (hardcoreFugacity d (α : ℂ)).re =>
        hardcoreBPVertex d α (fun i => (q i).1)) := by
      unfold hardcoreBPVertex; fun_prop
    exact hV_cont.log fun q =>
      (lt_of_lt_of_le zero_lt_one (hardcoreBPVertex_bounds hα hα2 (fun i => (q i).2)).1).ne'⟩

/-- Continuous map `log E^BP` on `I_λ × I_λ`. -/
@[expose] noncomputable def hcLogBPEdgeCM (d : ℕ) (lam : ℝ) (hlam : 0 < lam) :
    C(hcMsgInterval d lam × hcMsgInterval d lam, ℝ) :=
  ⟨fun p => Real.log (hardcoreBPEdge p.1.1 p.2.1), by
    have hE_cont : Continuous (fun p : hcMsgInterval d lam × hcMsgInterval d lam =>
        hardcoreBPEdge p.1.1 p.2.1) :=
      continuous_const.sub
        ((continuous_subtype_val.comp continuous_fst).mul
          (continuous_subtype_val.comp continuous_snd))
    exact hE_cont.log fun p =>
      (lt_of_lt_of_le (by positivity) (hardcoreBPEdge_bounds hlam p.1.2 p.2.2).1).ne'⟩

/-- Continuous map `log(1 - q)` on `I_λ`. -/
@[expose] noncomputable def hcLogOneSubCM (d : ℕ) (lam : ℝ) (hlam : 0 < lam) :
    C(hcMsgInterval d lam, ℝ) :=
  ⟨fun x => Real.log (1 - x.1), by
    refine (continuous_const.sub continuous_subtype_val).log fun x => ?_
    exact (lt_of_lt_of_le (by positivity) (hcMsgInterval_bounds hlam x.2).2.2.1).ne'⟩

/-- Bethe free-energy functional `ℱ_0(η) = ∫ log V^BP dη^d - (d/2) ∫ log E^BP dη²`. -/
@[expose] noncomputable def hcBPEnergy (d : ℕ) (α : ℝ)
    (η : ProbabilityMeasure (hcMsgInterval d (hardcoreFugacity d (α : ℂ)).re)) : ℝ :=
  (∫ q : Fin d → hcMsgInterval d (hardcoreFugacity d (α : ℂ)).re,
      Real.log (hardcoreBPVertex d α (fun i => (q i).1))
      ∂(ProbabilityMeasure.pi (fun _ : Fin d => η))) -
    ((d : ℝ) / 2) * ∫ p : hcMsgInterval d (hardcoreFugacity d (α : ℂ)).re ×
        hcMsgInterval d (hardcoreFugacity d (α : ℂ)).re,
      Real.log (hardcoreBPEdge p.1.1 p.2.1) ∂(η.prod η)

/-- Cavity increment functional `Φ(η) = (2 - d) ∫ log V^BP dη^d - d ∫ log(1 - q) dη`. -/
@[expose] noncomputable def hcIncrementFunc (d : ℕ) (α : ℝ)
    (η : ProbabilityMeasure (hcMsgInterval d (hardcoreFugacity d (α : ℂ)).re)) : ℝ :=
  (2 - (d : ℝ)) * (∫ q : Fin d → hcMsgInterval d (hardcoreFugacity d (α : ℂ)).re,
      Real.log (hardcoreBPVertex d α (fun i => (q i).1))
      ∂(ProbabilityMeasure.pi (fun _ : Fin d => η))) -
    (d : ℝ) * ∫ x : hcMsgInterval d (hardcoreFugacity d (α : ℂ)).re,
      Real.log (1 - x.1) ∂η

lemma continuous_hcBPEnergy {d : ℕ} {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2) :
    Continuous (hcBPEnergy d α) := by
  have : CompactSpace (hcMsgInterval d (hardcoreFugacity d (α : ℂ)).re) :=
    isCompact_iff_compactSpace.mp isCompact_Icc
  have hlam : 0 < (hardcoreFugacity d (α : ℂ)).re := (hcFug_re_eq hα hα2).2
  have h1 : Continuous (fun η : ProbabilityMeasure
      (hcMsgInterval d (hardcoreFugacity d (α : ℂ)).re) =>
      ∫ q, (hcLogBPVertexCM d α hα hα2) q ∂(ProbabilityMeasure.pi (fun _ : Fin d => η))) :=
    (ProbabilityMeasure.continuous_integral_continuousMap (hcLogBPVertexCM d α hα hα2)).comp
      (ProbabilityMeasure.continuous_pi.comp (continuous_pi fun _ => continuous_id))
  have h2 : Continuous (fun η : ProbabilityMeasure
      (hcMsgInterval d (hardcoreFugacity d (α : ℂ)).re) =>
      ∫ p, (hcLogBPEdgeCM d _ hlam) p ∂(η.prod η)) :=
    (ProbabilityMeasure.continuous_integral_continuousMap (hcLogBPEdgeCM d _ hlam)).comp
      (ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_id))
  exact h1.sub (continuous_const.mul h2)

lemma continuous_hcIncrementFunc {d : ℕ} {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2) :
    Continuous (hcIncrementFunc d α) := by
  have : CompactSpace (hcMsgInterval d (hardcoreFugacity d (α : ℂ)).re) :=
    isCompact_iff_compactSpace.mp isCompact_Icc
  have hlam : 0 < (hardcoreFugacity d (α : ℂ)).re := (hcFug_re_eq hα hα2).2
  have h1 : Continuous (fun η : ProbabilityMeasure
      (hcMsgInterval d (hardcoreFugacity d (α : ℂ)).re) =>
      ∫ q, (hcLogBPVertexCM d α hα hα2) q ∂(ProbabilityMeasure.pi (fun _ : Fin d => η))) :=
    (ProbabilityMeasure.continuous_integral_continuousMap (hcLogBPVertexCM d α hα hα2)).comp
      (ProbabilityMeasure.continuous_pi.comp (continuous_pi fun _ => continuous_id))
  have h2 : Continuous (fun η : ProbabilityMeasure
      (hcMsgInterval d (hardcoreFugacity d (α : ℂ)).re) =>
      ∫ x, (hcLogOneSubCM d _ hlam) x ∂η) :=
    ProbabilityMeasure.continuous_integral_continuousMap (hcLogOneSubCM d _ hlam)
  exact (continuous_const.mul h1).sub (continuous_const.mul h2)

/-- Set of BP fixed points `{η ∈ 𝒫(I_λ) | T η = η}`. -/
@[expose] def hcBPFixedPoints (d : ℕ) (α : ℝ) (hd : 1 ≤ d) (hα : 0 < α) (hα2 : α < 1 / 2) :
    Set (ProbabilityMeasure (hcMsgInterval d (hardcoreFugacity d (α : ℂ)).re)) :=
  {η | hcBPTransform d (hardcoreFugacity d (α : ℂ)).re hd (hcFug_re_eq hα hα2).2 η = η}

/-- Dirac probability measure at a point `x : hcMsgInterval d lam`. -/
@[expose] noncomputable def hcDiracMsg {d : ℕ} {lam : ℝ} (x : hcMsgInterval d lam) :
    ProbabilityMeasure (hcMsgInterval d lam) :=
  ⟨Measure.dirac x, Measure.dirac.isProbabilityMeasure⟩

private lemma measure_pi_dirac {ι α : Type*} [Fintype ι] [MeasurableSpace α] (f : ι → α) :
    Measure.pi (fun i : ι => Measure.dirac (f i)) = Measure.dirac f := by
  classical
  refine Measure.pi_eq (μ := fun i : ι => Measure.dirac (f i)) fun s hs => ?_
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
  by_cases hf : ∀ i, f i ∈ s i
  · have hmem : f ∈ Set.univ.pi s := fun i _ => hf i
    rw [Set.indicator_of_mem hmem, Pi.one_apply]
    exact (Finset.prod_eq_one fun i _ => by
      rw [Measure.dirac_apply' _ (hs i), Set.indicator_of_mem (hf i), Pi.one_apply]).symm
  · push Not at hf; rcases hf with ⟨i, hi⟩
    have hnot : f ∉ Set.univ.pi s := fun hm => hi (hm i (Set.mem_univ i))
    rw [Set.indicator_of_notMem hnot]
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by
      rw [Measure.dirac_apply' _ (hs i), Set.indicator_of_notMem hi])).symm

lemma hcBPTransform_dirac {d : ℕ} (hd : 1 ≤ d) {lam : ℝ} (hlam : 0 < lam)
    (x : hcMsgInterval d lam) :
    hcBPTransform d lam hd hlam (hcDiracMsg x) =
      hcDiracMsg (hcBPSub d lam hd hlam (fun _ => x)) := by
  apply Subtype.ext
  change (Measure.pi fun _ : Fin (d - 1) => Measure.dirac x).map (hcBPSub d lam hd hlam) =
    Measure.dirac (hcBPSub d lam hd hlam (fun _ => x))
  rw [measure_pi_dirac, Measure.map_dirac' (continuous_hcBPSub hd hlam).measurable]

lemma hcDiracTheta_mem_fixedPoints {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2) :
    hcDiracMsg ⟨α / (1 - α), (hcTheta_mem_interval hd hα hα2).2.2⟩ ∈
      hcBPFixedPoints d α hd hα hα2 := by
  dsimp only [hcBPFixedPoints, Set.mem_ofPred_eq]
  rw [hcBPTransform_dirac]
  congr 1
  exact Subtype.ext (hcTheta_mem_interval hd hα hα2).2.1

lemma isCompact_hcBPFixedPoints {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2) :
    IsCompact (hcBPFixedPoints d α hd hα hα2) := by
  have : CompactSpace (hcMsgInterval d (hardcoreFugacity d (α : ℂ)).re) :=
    isCompact_iff_compactSpace.mp isCompact_Icc
  have hcl : IsClosed (hcBPFixedPoints d α hd hα hα2) :=
    isClosed_eq (continuous_hcBPTransform hd (hcFug_re_eq hα hα2).2) continuous_id
  exact hcl.isCompact

/-- BP Bethe variational infimum `b_* = inf_{η = T η} ℱ_0(η)`. -/
@[expose] noncomputable def hcBStar (d : ℕ) (α : ℝ) (hd : 1 ≤ d) (hα : 0 < α) (hα2 : α < 1 / 2) :
    ℝ :=
  sInf (hcBPEnergy d α '' hcBPFixedPoints d α hd hα hα2)

/-- `b_*` is attained by a BP fixed point `η_* ∈ hcBPFixedPoints`, and `b_* ≤ ℱ_0(η)` for every
BP fixed point `η`. -/
theorem hcBStar_attained {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2) :
    (∃ η ∈ hcBPFixedPoints d α hd hα hα2, hcBPEnergy d α η = hcBStar d α hd hα hα2) ∧
      (∀ η ∈ hcBPFixedPoints d α hd hα hα2, hcBStar d α hd hα hα2 ≤ hcBPEnergy d α η) := by
  have hne : (hcBPFixedPoints d α hd hα hα2).Nonempty :=
    ⟨_, hcDiracTheta_mem_fixedPoints hd hα hα2⟩
  obtain ⟨η, hη, hmin⟩ := (isCompact_hcBPFixedPoints hd hα hα2).exists_isMinOn hne
    (continuous_hcBPEnergy hα hα2).continuousOn
  have hle : ∀ μ ∈ hcBPFixedPoints d α hd hα hα2, hcBPEnergy d α η ≤ hcBPEnergy d α μ :=
    fun μ hμ => hmin hμ
  have hbdd : BddBelow (hcBPEnergy d α '' hcBPFixedPoints d α hd hα hα2) :=
    ⟨hcBPEnergy d α η, by rintro _ ⟨μ, hμ, rfl⟩; exact hle μ hμ⟩
  have heq : hcBPEnergy d α η = hcBStar d α hd hα hα2 := by
    apply le_antisymm
    · exact le_csInf (hne.image _) (by rintro _ ⟨μ, hμ, rfl⟩; exact hle μ hμ)
    · exact csInf_le hbdd ⟨η, hη, rfl⟩
  exact ⟨⟨η, hη, heq⟩, fun μ hμ => heq ▸ hle μ hμ⟩

/-! ### 3. Algebraic BP Vertex–Edge Identity (Eq. 17) -/

/-- **Eq. (17) (`eq:bp-vertex-edge-relation`)**: for every BP fixed point `η = T η`,
`∫ log E^BP dη² = ∫ log(1 - q) dη + ∫ log V^BP dη^d`, and hence
`Φ(η) = 2 · ℱ_0(η) ≥ 2 · b_*`. -/
theorem hcIncrementFunc_eq_two_mul_hcBPEnergy {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α)
    (hα2 : α < 1 / 2)
    {η : ProbabilityMeasure (hcMsgInterval d (hardcoreFugacity d (α : ℂ)).re)}
    (hfp : η ∈ hcBPFixedPoints d α hd hα hα2) :
    (∫ p : hcMsgInterval d (hardcoreFugacity d (α : ℂ)).re ×
        hcMsgInterval d (hardcoreFugacity d (α : ℂ)).re,
        Real.log (hardcoreBPEdge p.1.1 p.2.1) ∂(η.prod η) =
      (∫ x : hcMsgInterval d (hardcoreFugacity d (α : ℂ)).re, Real.log (1 - x.1) ∂η) +
      ∫ q : Fin d → hcMsgInterval d (hardcoreFugacity d (α : ℂ)).re,
        Real.log (hardcoreBPVertex d α (fun i => (q i).1))
        ∂(ProbabilityMeasure.pi (fun _ : Fin d => η))) ∧
    hcIncrementFunc d α η = 2 * hcBPEnergy d α η := by
  cases d with
  | zero => omega
  | succ d' =>
    let lam := (hardcoreFugacity (d' + 1) (α : ℂ)).re
    have hlam : 0 < lam := (hcFug_re_eq hα hα2).2
    have : CompactSpace (hcMsgInterval (d' + 1) lam) :=
      isCompact_iff_compactSpace.mp isCompact_Icc
    let I := hcMsgInterval (d' + 1) lam
    let R_map : (Fin d' → I) → I := hcBPSub (d' + 1) lam hd hlam
    have hR_cont : Continuous R_map := continuous_hcBPSub hd hlam
    let split := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d' + 1) => I) 0
    have hmp : MeasurePreserving split (Measure.pi fun _ : Fin (d' + 1) => (η : Measure I))
        ((η : Measure I).prod (Measure.pi fun _ : Fin d' => (η : Measure I))) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (d' + 1) => (η : Measure I)) 0
    -- Pointwise Eq. (17): `1 - q₀ * R(q') = (1 - R(q')) * V^BP(q₀, q')`.
    have hpt_eq : ∀ q : Fin (d' + 1) → I,
        Real.log (hardcoreBPEdge (q 0).1 (R_map (fun j => q j.succ)).1) =
        Real.log (1 - (R_map (fun j => q j.succ)).1) +
        Real.log (hardcoreBPVertex (d' + 1) α (fun i => (q i).1)) := fun q => by
      set P' := ∏ j : Fin d', (1 - (q j.succ).1)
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
          (1 - (R_map (fun j => q j.succ)).1) * hardcoreBPVertex (d' + 1) α (fun i => (q i).1) := by
        dsimp only [hardcoreBPEdge]; rw [h1R, hR_val, hV_val]; field_simp [hden_pos.ne']; ring
      have h1R_pos : 0 < 1 - (R_map (fun j => q j.succ)).1 := by rw [h1R]; positivity
      have hV_pos : 0 < hardcoreBPVertex (d' + 1) α (fun i => (q i).1) :=
        lt_of_lt_of_le zero_lt_one (hardcoreBPVertex_bounds hα hα2 (fun i => (q i).2)).1
      rw [hE_eq, Real.log_mul h1R_pos.ne' hV_pos.ne']
    -- Identify the three integrals via `hmp` and `T η = η`.
    have hmap_R : ((Measure.pi fun _ : Fin d' => (η : Measure I)).map R_map) = (η : Measure I) :=
      congrArg Subtype.val hfp
    have hI_E : ∫ q : Fin (d' + 1) → I,
        Real.log (hardcoreBPEdge (q 0).1 (R_map (fun j => q j.succ)).1)
          ∂(Measure.pi fun _ : Fin (d' + 1) => (η : Measure I)) =
        ∫ p : I × I, Real.log (hardcoreBPEdge p.1.1 p.2.1) ∂(η.prod η) := by
      have h1 : ∫ q : Fin (d' + 1) → I,
          Real.log (hardcoreBPEdge (q 0).1 (R_map (fun j => q j.succ)).1)
            ∂(Measure.pi fun _ : Fin (d' + 1) => (η : Measure I)) =
          ∫ p : I × (Fin d' → I), Real.log (hardcoreBPEdge p.1.1 (R_map p.2).1)
            ∂((η : Measure I).prod (Measure.pi fun _ : Fin d' => (η : Measure I))) :=
        hmp.integral_comp' (g := fun p : I × (Fin d' → I) =>
          Real.log (hardcoreBPEdge p.1.1 (R_map p.2).1))
      rw [h1]
      have hprod_map : ((η : Measure I).prod (Measure.pi fun _ : Fin d' => (η : Measure I))).map
          (Prod.map id R_map) = (η : Measure I).prod (η : Measure I) := by
        rw [← Measure.map_prod_map _ _ measurable_id hR_cont.measurable, Measure.map_id, hmap_R]
      symm
      rw [ProbabilityMeasure.toMeasure_prod, ← hprod_map,
        integral_map (f := fun p : I × I => Real.log (hardcoreBPEdge p.1.1 p.2.1))
          (measurable_id.prodMap hR_cont.measurable).aemeasurable
          (hcLogBPEdgeCM (d' + 1) lam hlam).continuous.aestronglyMeasurable]
      rfl
    have hI_R : ∫ q : Fin (d' + 1) → I,
        Real.log (1 - (R_map (fun j => q j.succ)).1)
          ∂(Measure.pi fun _ : Fin (d' + 1) => (η : Measure I)) =
        ∫ x : I, Real.log (1 - x.1) ∂η := by
      have h1 : ∫ q : Fin (d' + 1) → I, Real.log (1 - (R_map (fun j => q j.succ)).1)
            ∂(Measure.pi fun _ : Fin (d' + 1) => (η : Measure I)) =
          ∫ p : I × (Fin d' → I), Real.log (1 - (R_map p.2).1)
            ∂((η : Measure I).prod (Measure.pi fun _ : Fin d' => (η : Measure I))) :=
        hmp.integral_comp' (g := fun p : I × (Fin d' → I) =>
          Real.log (1 - (R_map p.2).1))
      have hInt_p : Integrable (fun p : I × (Fin d' → I) => Real.log (1 - (R_map p.2).1))
          ((η : Measure I).prod (Measure.pi fun _ : Fin d' => (η : Measure I))) :=
        ((hcLogOneSubCM (d' + 1) lam hlam).continuous.comp
          (hR_cont.comp continuous_snd)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [h1, integral_prod _ hInt_p]; dsimp only
      rw [integral_const, probReal_univ, one_smul]
      conv_rhs => rw [← hmap_R]
      exact (integral_map (f := fun x : I => Real.log (1 - x.1)) hR_cont.measurable.aemeasurable
        (hcLogOneSubCM (d' + 1) lam hlam).continuous.aestronglyMeasurable).symm
    have hInt1 : Integrable (fun q : Fin (d' + 1) → I =>
        Real.log (1 - (R_map (fun j => q j.succ)).1))
        (Measure.pi fun _ : Fin (d' + 1) => (η : Measure I)) :=
      ((hcLogOneSubCM (d' + 1) lam hlam).continuous.comp
        (hR_cont.comp (continuous_pi fun j =>
          continuous_apply j.succ))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hInt2 : Integrable (fun q : Fin (d' + 1) → I =>
        Real.log (hardcoreBPVertex (d' + 1) α (fun i => (q i).1)))
        (Measure.pi fun _ : Fin (d' + 1) => (η : Measure I)) :=
      (hcLogBPVertexCM (d' + 1) α hα hα2).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hkey : ∫ p : I × I, Real.log (hardcoreBPEdge p.1.1 p.2.1) ∂(η.prod η) =
        (∫ x : I, Real.log (1 - x.1) ∂η) +
        ∫ q : Fin (d' + 1) → I, Real.log (hardcoreBPVertex (d' + 1) α (fun i => (q i).1))
          ∂(ProbabilityMeasure.pi (fun _ : Fin (d' + 1) => η)) := by
      rw [← hI_E, ← hI_R, ProbabilityMeasure.toMeasure_pi, ← integral_add hInt1 hInt2]
      exact integral_congr_ae (ae_of_all _ hpt_eq)
    refine ⟨hkey, ?_⟩
    dsimp only [I, lam] at hkey
    dsimp only [hcIncrementFunc, hcBPEnergy]
    rw [hkey]; ring

/-! ### 4. Moment-Discrepancy Compactness Bound for Lemma 4.6 -/

/-- Two probability measures on the compact interval `hcMsgInterval d lam` with identical moments
`∫ x^k dμ = ∫ x^k dν` for all `k : ℕ` are equal (by Stone–Weierstrass). -/
lemma hcMsg_eq_of_moments_eq {d : ℕ} {lam : ℝ}
    {μ ν : ProbabilityMeasure (hcMsgInterval d lam)}
    (hmom : ∀ k : ℕ, ∫ x : hcMsgInterval d lam, (x : ℝ) ^ k ∂μ =
      ∫ x : hcMsgInterval d lam, (x : ℝ) ^ k ∂ν) : μ = ν := by
  have : CompactSpace (hcMsgInterval d lam) := isCompact_iff_compactSpace.mp isCompact_Icc
  apply Subtype.ext
  have : IsProbabilityMeasure μ.1 := μ.2
  have : IsProbabilityMeasure ν.1 := ν.2
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let fc : C(hcMsgInterval d lam, ℝ) := ⟨f, f.continuous⟩
  have hpoly : ∀ p ∈ polynomialFunctions (hcMsgInterval d lam),
      ∫ x, p x ∂(μ : Measure _) = ∫ x, p x ∂(ν : Measure _) := by
    rintro _ ⟨P, _, rfl⟩
    have hP_eq : ∀ x : hcMsgInterval d lam,
        ((Polynomial.toContinuousMapOnAlgHom (hcMsgInterval d lam)) P) x =
        ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * x.1 ^ k := fun x => by
      change Polynomial.eval x.1 P = _
      rw [Polynomial.eval_eq_sum_range]
    change ∫ x : hcMsgInterval d lam,
        ((Polynomial.toContinuousMapOnAlgHom (hcMsgInterval d lam)) P) x ∂(μ : Measure _) =
      ∫ x : hcMsgInterval d lam,
        ((Polynomial.toContinuousMapOnAlgHom (hcMsgInterval d lam)) P) x ∂(ν : Measure _)
    rw [integral_congr_ae (ae_of_all _ hP_eq), integral_congr_ae (ae_of_all _ hP_eq)]
    have hInt : ∀ (ρ : ProbabilityMeasure (hcMsgInterval d lam)) (k : ℕ),
        Integrable (fun x : hcMsgInterval d lam => P.coeff k * (x : ℝ) ^ k) (ρ : Measure _) :=
      fun ρ k => (continuous_const.mul
        (continuous_subtype_val.pow k)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hsum : ∀ s : Finset ℕ,
        ∫ x : hcMsgInterval d lam, (∑ k ∈ s, P.coeff k * x.1 ^ k) ∂(μ : Measure _) =
        ∫ x : hcMsgInterval d lam, (∑ k ∈ s, P.coeff k * x.1 ^ k) ∂(ν : Measure _) := by
      intro s
      refine Finset.induction_on s (by simp) fun k s hk ih => ?_
      simp_rw [Finset.sum_insert hk]
      have hIs : ∀ ρ : ProbabilityMeasure (hcMsgInterval d lam),
          Integrable (fun x : hcMsgInterval d lam => ∑ j ∈ s, P.coeff j * x.1 ^ j)
            (ρ : Measure _) := fun ρ =>
        (by fun_prop : Continuous fun x : hcMsgInterval d lam =>
          ∑ j ∈ s, P.coeff j * x.1 ^ j).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [integral_add (hInt μ k) (hIs μ), integral_add (hInt ν k) (hIs ν),
        integral_const_mul, integral_const_mul, hmom k, ih]
    exact hsum (Finset.range (P.natDegree + 1))
  -- Extend from `polynomialFunctions` to `C(I_λ, ℝ)` by uniform approximation.
  have hdense : fc ∈ (polynomialFunctions (hcMsgInterval d lam)).topologicalClosure := by
    rw [polynomialFunctions.topologicalClosure (hcMsgInterval d lam)]; trivial
  refine eq_of_forall_dist_le fun ε hε => ?_
  change fc ∈ closure (polynomialFunctions (hcMsgInterval d lam) :
    Set C(hcMsgInterval d lam, ℝ)) at hdense
  rw [Metric.mem_closure_iff] at hdense
  obtain ⟨p, hp_mem, hp_dist⟩ := hdense (ε / 2) (by positivity)
  have hp_bd : ∀ x : hcMsgInterval d lam, |f x - p x| ≤ ε / 2 := fun x => by
    have h1 := ContinuousMap.dist_apply_le_dist (f := fc) (g := p) x
    rw [Real.dist_eq] at h1
    exact h1.trans hp_dist.le
  have hInt_f : ∀ ρ : ProbabilityMeasure (hcMsgInterval d lam),
      Integrable (fun x => f x) (ρ : Measure _) := fun ρ =>
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hInt_p : ∀ ρ : ProbabilityMeasure (hcMsgInterval d lam),
      Integrable (fun x => p x) (ρ : Measure _) := fun ρ =>
    p.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdiff : ∀ ρ : ProbabilityMeasure (hcMsgInterval d lam),
      |∫ x, f x ∂(ρ : Measure _) - ∫ x, p x ∂(ρ : Measure _)| ≤ ε / 2 := fun ρ => by
    rw [← integral_sub (hInt_f ρ) (hInt_p ρ)]
    calc |∫ x, (f x - p x) ∂(ρ : Measure _)|
        ≤ ∫ x, |f x - p x| ∂(ρ : Measure _) := abs_integral_le_integral_abs
      _ ≤ ∫ _x : hcMsgInterval d lam, (ε / 2) ∂(ρ : Measure _) :=
          integral_mono (hInt_f ρ |>.sub (hInt_p ρ) |>.abs) (integrable_const _) hp_bd
      _ = ε / 2 := by rw [integral_const, probReal_univ, one_smul]
  rw [Real.dist_eq]
  have htri := abs_sub_le (∫ x, f x ∂(μ : Measure _)) (∫ x, p x ∂(μ : Measure _))
    (∫ x, f x ∂(ν : Measure _))
  have h2 := hdiff ν; rw [abs_sub_comm, ← hpoly p hp_mem] at h2
  exact htri.trans ((add_le_add (hdiff μ) h2).trans_eq (add_halves ε))

/-- **Moment-discrepancy compactness bound for Lemma 4.6**: for every `ε > 0`, there exist `N : ℕ`
and `C > 0` such that every `η ∈ 𝒫(I_λ)` satisfies
`2 b_* - ε - C ∑_{k < N} (∫ x^k dη - ∫ x^k d(T η))² ≤ Φ(η)`. -/
theorem hcIncrementFunc_ge_bStar_sub_moments {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α)
    (hα2 : α < 1 / 2) {ε : ℝ} (hε : 0 < ε) :
    let lam := (hardcoreFugacity d (α : ℂ)).re
    ∃ (N : ℕ) (C : ℝ), 0 < C ∧
      ∀ η : ProbabilityMeasure (hcMsgInterval d lam),
        2 * hcBStar d α hd hα hα2 - ε -
          C * ∑ k ∈ Finset.range N,
            (∫ x : hcMsgInterval d lam, (x : ℝ) ^ k ∂η -
              ∫ x : hcMsgInterval d lam, (x : ℝ) ^ k
                ∂(hcBPTransform d lam hd (hcFug_re_eq hα hα2).2 η)) ^ 2 ≤
          hcIncrementFunc d α η := by
  intro lam
  have hlam : 0 < lam := (hcFug_re_eq hα hα2).2
  have h1lam : 0 < 1 + lam := by linarith
  have : CompactSpace (hcMsgInterval d lam) := isCompact_iff_compactSpace.mp isCompact_Icc
  let T := hcBPTransform d lam hd hlam
  let K : Set (ProbabilityMeasure (hcMsgInterval d lam)) :=
    {η | hcIncrementFunc d α η ≤ 2 * hcBStar d α hd hα hα2 - ε}
  have hK_closed : IsClosed K :=
    isClosed_le (continuous_hcIncrementFunc hα hα2) continuous_const
  have hK_compact : IsCompact K := hK_closed.isCompact
  by_cases hKne : K.Nonempty
  · -- Define continuous nonnegative moment discrepancy `D(η) = ∑' k, 2⁻ᵏ (m_k(η) - m_k(Tη))²`.
    let momCM (k : ℕ) : C(hcMsgInterval d lam, ℝ) :=
      ⟨fun x => (x : ℝ) ^ k, continuous_subtype_val.pow k⟩
    let term (k : ℕ) (η : ProbabilityMeasure (hcMsgInterval d lam)) : ℝ :=
      (1 / (2 : ℝ) ^ k) * (∫ x, (momCM k) x ∂η - ∫ x, (momCM k) x ∂(T η)) ^ 2
    have hterm_cont : ∀ k, Continuous (term k) := fun k =>
      continuous_const.mul (((ProbabilityMeasure.continuous_integral_continuousMap (momCM k)).sub
        ((ProbabilityMeasure.continuous_integral_continuousMap (momCM k)).comp
          (continuous_hcBPTransform hd hlam))).pow 2)
    have hterm_bd : ∀ k η, ‖term k η‖ ≤ 4 * ((1 / 2 : ℝ) ^ k) := fun k η => by
      have hx_le1 : ∀ x : hcMsgInterval d lam, |(x : ℝ) ^ k| ≤ 1 := fun x => by
        have h0 := (hcMsgInterval_bounds hlam x.2).1.le
        have h1 : (x : ℝ) ≤ 1 := (hcMsgInterval_bounds hlam x.2).2.1.trans
          ((div_le_one h1lam).mpr (by linarith))
        rw [abs_of_nonneg (pow_nonneg h0 k)]
        exact pow_le_one₀ h0 h1
      have hI_bd : ∀ ρ : ProbabilityMeasure (hcMsgInterval d lam),
          |∫ x, (momCM k) x ∂ρ| ≤ 1 := fun ρ => by
        dsimp only [momCM]
        calc |∫ x : hcMsgInterval d lam, x.1 ^ k ∂(ρ : Measure _)|
            ≤ ∫ x : hcMsgInterval d lam, |x.1 ^ k| ∂(ρ : Measure _) := abs_integral_le_integral_abs
          _ ≤ ∫ _x : hcMsgInterval d lam, (1 : ℝ) ∂(ρ : Measure _) :=
              integral_mono ((momCM k).continuous.integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _) |>.abs) (integrable_const _) hx_le1
          _ = 1 := by rw [integral_const, probReal_univ, one_smul]
      have hdiff_le2 : |∫ x, (momCM k) x ∂η - ∫ x, (momCM k) x ∂(T η)| ≤ 2 :=
        (abs_sub _ _).trans (by linarith [hI_bd η, hI_bd (T η)])
      have hsq_le4 : (∫ x, (momCM k) x ∂η - ∫ x, (momCM k) x ∂(T η)) ^ 2 ≤ 4 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (∫ x, (momCM k) x ∂η - ∫ x, (momCM k) x ∂(T η))]
      dsimp only [term]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _)),
        one_div_pow, mul_comm (4 : ℝ)]
      exact mul_le_mul_of_nonneg_left hsq_le4 (by positivity)
    have hsumm_bd : Summable (fun k : ℕ => (4 : ℝ) * ((1 / 2 : ℝ) ^ k)) :=
      (summable_geometric_two).mul_left 4
    let D (η : ProbabilityMeasure (hcMsgInterval d lam)) : ℝ := ∑' k : ℕ, term k η
    have hD_cont : Continuous D := continuous_tsum hterm_cont hsumm_bd hterm_bd
    obtain ⟨η0, hη0_K, hη0_min⟩ := hK_compact.exists_isMinOn hKne hD_cont.continuousOn
    have hD_pos : 0 < D η0 := by
      have hD_nn : 0 ≤ D η0 := tsum_nonneg fun k => mul_nonneg (by positivity) (sq_nonneg _)
      rcases eq_or_lt_of_le hD_nn with hzero | hpos
      · exfalso
        have hsumm_η0 : Summable (fun k => term k η0) :=
          Summable.of_norm_bounded hsumm_bd (fun k => hterm_bd k η0)
        have hall0 : ∀ k, term k η0 = 0 := fun k => by
          have hle : term k η0 ≤ D η0 :=
            hsumm_η0.le_tsum k (fun j _ => mul_nonneg (by positivity) (sq_nonneg _))
          have hnn : 0 ≤ term k η0 := mul_nonneg (by positivity) (sq_nonneg _)
          linarith
        have hmom_eq : ∀ k : ℕ, ∫ x : hcMsgInterval d lam, (x : ℝ) ^ k ∂η0 =
            ∫ x : hcMsgInterval d lam, (x : ℝ) ^ k ∂(T η0) := fun k => by
          have hk := hall0 k; dsimp only [term, momCM] at hk
          rcases mul_eq_zero.mp hk with h1 | h2
          · exact False.elim ((by positivity : (0 : ℝ) < 1 / (2 : ℝ) ^ k).ne' h1)
          · exact sub_eq_zero.mp (sq_eq_zero_iff.mp h2)
        have hfp0 : η0 ∈ hcBPFixedPoints d α hd hα hα2 := (hcMsg_eq_of_moments_eq hmom_eq).symm
        have hinc_eq := (hcIncrementFunc_eq_two_mul_hcBPEnergy hd hα hα2 hfp0).2
        have hge_b := (hcBStar_attained hd hα hα2).2 η0 hfp0
        have hle_K : hcIncrementFunc d α η0 ≤ 2 * hcBStar d α hd hα hα2 - ε := hη0_K
        linarith
      · exact hpos
    -- Choose `N` so tail `∑_{k ≥ N} 4 * (1/2)^k = 8 * (1/2)^N ≤ D η0 / 2`.
    have htend_tail : Tendsto (fun N : ℕ => (8 : ℝ) * ((1 / 2 : ℝ) ^ N)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ N) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa only [mul_zero] using h0.const_mul 8
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend_tail (D η0 / 2) (by positivity))
    have htail_le : (8 : ℝ) * ((1 / 2 : ℝ) ^ N) ≤ D η0 / 2 := by
      have h1 := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h1
      exact h1.le
    -- Obtain a global lower bound `m₀ ≤ hcIncrementFunc d α η` on compact `𝒫(I_λ)`.
    have hne_all : (Set.univ : Set (ProbabilityMeasure (hcMsgInterval d lam))).Nonempty :=
      ⟨_, Set.mem_univ (hcDiracMsg ⟨α / (1 - α), (hcTheta_mem_interval hd hα hα2).2.2⟩)⟩
    obtain ⟨η_min, _, hmin_all⟩ :=
      isCompact_univ.exists_isMinOn hne_all (continuous_hcIncrementFunc hα hα2).continuousOn
    set m₀ := hcIncrementFunc d α η_min
    let C : ℝ := max 1 ((2 * hcBStar d α hd hα hα2 - ε - m₀) / (D η0 / 2))
    have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨N, C, hC_pos, fun η => ?_⟩
    by_cases hηK : η ∈ K
    · have hD_ge : D η0 ≤ D η := hη0_min hηK
      have hsumm_η : Summable (fun k => term k η) :=
        Summable.of_norm_bounded hsumm_bd (fun k => hterm_bd k η)
      have hsplit : D η = (∑ k ∈ Finset.range N, term k η) + ∑' k, term (k + N) η :=
        (hsumm_η.sum_add_tsum_nat_add N).symm
      have htail_η : ∑' k, term (k + N) η ≤ (8 : ℝ) * ((1 / 2 : ℝ) ^ N) := by
        have hsumm_shift : Summable (fun k : ℕ => (4 : ℝ) * ((1 / 2 : ℝ) ^ (k + N))) := by
          have : (fun k : ℕ => (4 : ℝ) * ((1 / 2 : ℝ) ^ (k + N))) =
              fun k => (4 * (1 / 2 : ℝ) ^ N) * ((1 / 2 : ℝ) ^ k) := by
            ext k; rw [pow_add]; ring
          rw [this]; exact summable_geometric_two.mul_left _
        have hle_t : ∑' k, term (k + N) η ≤ ∑' k, (4 : ℝ) * ((1 / 2 : ℝ) ^ (k + N)) :=
          (hsumm_η.comp_injective (add_left_injective N)).tsum_le_tsum
            (fun k => (le_abs_self _).trans (hterm_bd (k + N) η)) hsumm_shift
        have heval : ∑' k : ℕ, (4 : ℝ) * ((1 / 2 : ℝ) ^ (k + N)) = (8 : ℝ) * ((1 / 2 : ℝ) ^ N) := by
          have h1 : (fun k : ℕ => (4 : ℝ) * ((1 / 2 : ℝ) ^ (k + N))) =
              fun k => (4 * (1 / 2 : ℝ) ^ N) * ((1 / 2 : ℝ) ^ k) := by
            ext k; rw [pow_add]; ring
          rw [h1, tsum_mul_left, tsum_geometric_two]; ring
        exact hle_t.trans_eq heval
      have hpart_ge : D η0 / 2 ≤ ∑ k ∈ Finset.range N, term k η := by linarith
      have hsum_ge : ∑ k ∈ Finset.range N, term k η ≤
          ∑ k ∈ Finset.range N, (∫ x : hcMsgInterval d lam, (x : ℝ) ^ k ∂η -
            ∫ x : hcMsgInterval d lam, (x : ℝ) ^ k ∂(T η)) ^ 2 :=
        Finset.sum_le_sum fun k _ => by
          dsimp only [term, momCM]
          have hinv_le1 : 1 / (2 : ℝ) ^ k ≤ 1 :=
            (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
          exact (mul_le_mul_of_nonneg_right hinv_le1 (sq_nonneg _)).trans_eq (one_mul _)
      have hC_ge : (2 * hcBStar d α hd hα hα2 - ε - m₀) / (D η0 / 2) ≤ C := le_max_right _ _
      have hCmul : 2 * hcBStar d α hd hα hα2 - ε - m₀ ≤ C * (D η0 / 2) :=
        (div_le_iff₀ (by positivity)).mp hC_ge
      have hmin_η : m₀ ≤ hcIncrementFunc d α η := hmin_all (Set.mem_univ η)
      have hprod_ge : C * (D η0 / 2) ≤ C * ∑ k ∈ Finset.range N,
          (∫ x : hcMsgInterval d lam, (x : ℝ) ^ k ∂η -
            ∫ x : hcMsgInterval d lam, (x : ℝ) ^ k ∂(T η)) ^ 2 :=
        mul_le_mul_of_nonneg_left (hpart_ge.trans hsum_ge) hC_pos.le
      linarith
    · have hgt : 2 * hcBStar d α hd hα hα2 - ε < hcIncrementFunc d α η := not_le.mp hηK
      have hsum_nn : 0 ≤ C * ∑ k ∈ Finset.range N,
          (∫ x : hcMsgInterval d lam, (x : ℝ) ^ k ∂η -
            ∫ x : hcMsgInterval d lam, (x : ℝ) ^ k ∂(T η)) ^ 2 :=
        mul_nonneg hC_pos.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      linarith
  · refine ⟨0, 1, zero_lt_one, fun η => ?_⟩
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, sub_zero]
    by_contra hlt
    exact hKne ⟨η, (not_le.mp hlt).le⟩

/-! ### 5. Uniqueness of Dirac BP Fixed Points & Evaluation at `δ_{θ_α}` -/

/-- Any Dirac BP fixed point `δ_m ∈ hcBPFixedPoints` satisfies `m = θ_α = α / (1 - α)`,
and its Bethe energy equals `φ_d(α) = (hardcorePhi d (α : ℂ)).re`. -/
theorem hcDirac_fixed_point_unique {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2)
    {q : hcMsgInterval d (hardcoreFugacity d (α : ℂ)).re}
    (hfp : hcDiracMsg q ∈ hcBPFixedPoints d α hd hα hα2) :
    q.1 = α / (1 - α) ∧ hcBPEnergy d α (hcDiracMsg q) = (hardcorePhi d (α : ℂ)).re := by
  let lam := (hardcoreFugacity d (α : ℂ)).re
  have hlam : 0 < lam := (hcFug_re_eq hα hα2).2
  have h1α : 0 < 1 - α := by linarith
  have h2α : 0 < 1 - 2 * α := by linarith
  -- Extract `hcBPMap d lam (fun _ => q.1) = q.1` from `T (δ_q) = δ_q`.
  have hdirac_eq : hcDiracMsg (hcBPSub d lam hd hlam (fun _ => q)) = hcDiracMsg q := by
    rw [← hcBPTransform_dirac hd hlam q]; exact hfp
  have hq_sub : hcBPSub d lam hd hlam (fun _ => q) = q := by
    by_contra hne
    have hmeas : (Measure.dirac (hcBPSub d lam hd hlam (fun _ => q))) ({q} : Set _) =
        (Measure.dirac q) ({q} : Set _) :=
      congrArg (fun (μ : ProbabilityMeasure (hcMsgInterval d lam)) =>
        (μ : Measure _) ({q} : Set _)) hdirac_eq
    rw [Measure.dirac_apply' _ (measurableSet_singleton q),
      Measure.dirac_apply' _ (measurableSet_singleton q),
      Set.indicator_of_mem (Set.mem_singleton q),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne), Pi.one_apply] at hmeas
    exact zero_ne_one hmeas
  have hbp : hcBPMap d lam (fun _ => q.1) = q.1 := congrArg Subtype.val hq_sub
  have hq_pos : 0 < q.1 := (hcMsgInterval_bounds hlam q.2).1
  have h1q_pos : 0 < 1 - q.1 :=
    lt_of_lt_of_le (by positivity) (hcMsgInterval_bounds hlam q.2).2.2.1
  -- Show `q.1 / (1 - q.1)^d = lam`.
  have hq_rec : q.1 / (1 - q.1) ^ d = lam := by
    dsimp only [hcBPMap] at hbp
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hbp
    have hden_pos : 0 < 1 + lam * (1 - q.1) ^ (d - 1) := by positivity
    have hmul : lam * (1 - q.1) ^ (d - 1) = q.1 * (1 + lam * (1 - q.1) ^ (d - 1)) :=
      (div_eq_iff hden_pos.ne').mp hbp
    have hpow : (1 - q.1) ^ d = (1 - q.1) ^ (d - 1) * (1 - q.1) := by
      rw [← pow_succ, Nat.sub_add_cancel hd]
    rw [hpow, div_eq_iff (mul_pos (pow_pos h1q_pos _) h1q_pos).ne']
    nlinarith
  -- Strict monotonicity of `x ↦ x / (1 - x)^d` on `(0, 1)` forces `q.1 = α / (1 - α)`.
  set θ := α / (1 - α)
  have hθ_rec : θ / (1 - θ) ^ d = lam := (hcTheta_mem_interval hd hα hα2).1
  have hθ_pos : 0 < θ := div_pos hα h1α
  have h1θ : 1 - θ = (1 - 2 * α) / (1 - α) := by dsimp only [θ]; field_simp [h1α.ne']; ring
  have h1θ_pos : 0 < 1 - θ := by rw [h1θ]; positivity
  have hq_eq : q.1 = θ := by
    rcases lt_trichotomy q.1 θ with hlt | heq | hgt
    · exfalso
      have h1 : (1 - θ) ^ d < (1 - q.1) ^ d := pow_lt_pow_left₀ (by linarith) h1θ_pos.le (by omega)
      have h2 : q.1 / (1 - q.1) ^ d < θ / (1 - θ) ^ d := by
        rw [div_lt_div_iff₀ (pow_pos h1q_pos d) (pow_pos h1θ_pos d)]
        calc q.1 * (1 - θ) ^ d < θ * (1 - θ) ^ d :=
              mul_lt_mul_of_pos_right hlt (pow_pos h1θ_pos d)
          _ < θ * (1 - q.1) ^ d := mul_lt_mul_of_pos_left h1 hθ_pos
      linarith
    · exact heq
    · exfalso
      have h1 : (1 - q.1) ^ d < (1 - θ) ^ d := pow_lt_pow_left₀ (by linarith) h1q_pos.le (by omega)
      have h2 : θ / (1 - θ) ^ d < q.1 / (1 - q.1) ^ d := by
        rw [div_lt_div_iff₀ (pow_pos h1θ_pos d) (pow_pos h1q_pos d)]
        calc θ * (1 - q.1) ^ d < q.1 * (1 - q.1) ^ d :=
              mul_lt_mul_of_pos_right hgt (pow_pos h1q_pos d)
          _ < q.1 * (1 - θ) ^ d := mul_lt_mul_of_pos_left h1 hq_pos
      linarith
  refine ⟨hq_eq, ?_⟩
  -- Evaluate `hcBPEnergy d α (hcDiracMsg q)` and match with `(hardcorePhi d (α : ℂ)).re`.
  have hV_int : ∫ x : Fin d → hcMsgInterval d lam,
      Real.log (hardcoreBPVertex d α (fun i => (x i).1))
      ∂(ProbabilityMeasure.pi (fun _ : Fin d => hcDiracMsg q)) =
      Real.log (1 + lam * (1 - θ) ^ d) := by
    rw [ProbabilityMeasure.toMeasure_pi]
    change ∫ x, Real.log (hardcoreBPVertex d α (fun i => (x i).1))
      ∂(Measure.pi fun _ : Fin d => Measure.dirac q) = _
    rw [measure_pi_dirac, integral_dirac]
    dsimp only [hardcoreBPVertex]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hq_eq]
  have hE_int : ∫ p : hcMsgInterval d lam × hcMsgInterval d lam,
      Real.log (hardcoreBPEdge p.1.1 p.2.1) ∂((hcDiracMsg q).prod (hcDiracMsg q)) =
      Real.log (1 - θ ^ 2) := by
    rw [ProbabilityMeasure.toMeasure_prod]
    change ∫ p, Real.log (hardcoreBPEdge p.1.1 p.2.1)
      ∂((Measure.dirac q).prod (Measure.dirac q)) = _
    rw [Measure.prod_dirac,
      Measure.map_dirac' (f := fun x => (x, q))
        (continuous_id.prodMk continuous_const).measurable, integral_dirac]
    dsimp only [hardcoreBPEdge]; rw [hq_eq, sq]
  have hphi_re : (hardcorePhi d (α : ℂ)).re =
      ((d : ℝ) - 1) * Real.log (1 - α) - (d : ℝ) / 2 * Real.log (1 - 2 * α) := by
    have hC : hardcorePhi d (α : ℂ) =
        ((((d : ℝ) - 1) * Real.log (1 - α) - (d : ℝ) / 2 * Real.log (1 - 2 * α) : ℝ) : ℂ) := by
      simp only [hardcorePhi, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_natCast, Complex.ofReal_one, Complex.ofReal_ofNat]
      rw [show (1 : ℂ) - (α : ℂ) = ((1 - α : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_log h1α.le,
        show (1 : ℂ) - 2 * (α : ℂ) = ((1 - 2 * α : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_log h2α.le]
    rw [hC, Complex.ofReal_re]
  have h1V : 1 + lam * (1 - θ) ^ d = 1 / (1 - α) := by
    have hmul : lam * (1 - θ) ^ d = θ := by
      rw [← hθ_rec]; field_simp [(pow_pos h1θ_pos d).ne']
    rw [hmul]; dsimp only [θ]; field_simp [h1α.ne']; ring
  have h1E : 1 - θ ^ 2 = (1 - 2 * α) / (1 - α) ^ 2 := by
    dsimp only [θ]; field_simp [h1α.ne']; ring
  dsimp only [hcBPEnergy]
  rw [hV_int, hE_int, h1V, h1E, hphi_re, one_div, Real.log_inv,
    Real.log_div h2α.ne' (pow_pos h1α 2).ne', Real.log_pow]
  push_cast; ring

end HardcoreBPOperator

end Papers.arxiv_2610_40510
