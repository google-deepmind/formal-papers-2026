module
/- Source paper attribution: Formalization of: Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold",
arXiv:2610.40510v2, https://arxiv.org/abs/2610.40510 (author-contributed under the Google CLA and
Apache-2.0). -/

public import Papers.arxiv_2610_40510.VariationalBridges

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.Monoid

/-!
# Variational Bridges for Antiferromagnetic Potts and Proper Coloring

Companion to `VariationalBridges.lean`, formalizing:
1. **Potts Bipartite Factor-Graph Bridge** (Section 4.2 & Appendix A.4: Lemma A.3, Lemma A.4,
   Lemma 4.13(ii), endpoint `ℬ_{r,1} ≡ 0`, and Corollary 4.14 for Potts at `β ∈ (0, 1]`);
2. **Proper-Coloring Fractional-Moment Gap** (Section 4.4: Lemma 4.25, Lemma 4.24, and
   Corollary 4.23 for proper `q`-colorings at `d, q ≥ 3`).

External literature results encapsulated as explicit `: Prop` hypotheses:
* `CojaOghlanBipartitePottsHyp` (Lemma A.4, citing Coja-Oghlan, Hahn-Klimroth, Loick, Müller,
  Panagiotou, and Pasch, arXiv:2007.07494, conference version STACS 2021);
* `AyreCojaOghlanGreenhill2022Hyp` (Lemma 4.25, citing Ayre–Coja-Oghlan–Greenhill 2022).
-/

public section

namespace Papers.arxiv_2610_40510

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Finset ProbabilityTheory Papers.arxiv_2610_40510

/-! ### 1. Shared Potts Kernel Real-Part, Bound, and Continuity Helpers -/

section PottsHelpers

private lemma simplex_coord_cont {Ω : Type*} [Fintype Ω] (a : Ω) :
    Continuous (fun μ : Simplex Ω => μ.1 a) :=
  (continuous_apply a).comp continuous_subtype_val

private lemma simplex_coord_le_one_potts {Ω : Type*} [Fintype Ω] (μ : Simplex Ω) (a : Ω) :
    μ.1 a ≤ 1 :=
  (Finset.single_le_sum (fun b _ => μ.2.1 b) (Finset.mem_univ a)).trans_eq μ.2.2

private lemma pottsPhi_re (d : ℕ) {q : ℕ} (hq : 2 ≤ q) {β : ℝ} (hβ0 : 0 ≤ β) :
    (pottsPhi d q (β : ℂ)).re =
      Real.log (q : ℝ) + ((d : ℝ) / 2) * Real.log (((q : ℝ) - 1 + β) / (q : ℝ)) := by
  have hq0 : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden : 0 < (q : ℝ) - 1 + β := by have : (2 : ℝ) ≤ q := Nat.cast_le.mpr hq; linarith
  have hC : pottsPhi d q (β : ℂ) =
      ((Real.log (q : ℝ) + ((d : ℝ) / 2) * Real.log (((q : ℝ) - 1 + β) / (q : ℝ)) : ℝ) : ℂ) := by
    simp only [pottsPhi, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_natCast, Complex.ofReal_ofNat]
    rw [show (q : ℂ) = ((q : ℝ) : ℂ) by simp, ← Complex.ofReal_log hq0.le,
      show (((q : ℝ) : ℂ) - 1 + (β : ℂ)) / ((q : ℝ) : ℂ) =
        ((((q : ℝ) - 1 + β) / (q : ℝ) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_log (div_nonneg hden.le hq0.le)]
  rw [hC, Complex.ofReal_re]

private lemma pottsKernel_real_props (d : ℕ) {q : ℕ} (hq : 2 ≤ q) {β : ℝ} (hβ0 : 0 ≤ β) :
    (∀ a b : Fin q, ((pottsKernel d q).P (β : ℂ) a b).im = 0) ∧
    (∀ a : Fin q, ((pottsKernel d q).π (β : ℂ) a).re = 1 / (q : ℝ)) ∧
    (∀ a : Fin q, 0 < ((pottsKernel d q).π (β : ℂ) a).re) ∧
    (∑ a : Fin q, ((pottsKernel d q).π (β : ℂ) a).re = 1) ∧
    (∀ a b : Fin q, ((pottsKernel d q).M (β : ℂ) a b).re =
      (q : ℝ) * (if a = b then β else 1) / ((q : ℝ) - 1 + β)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdenR : 0 < (q : ℝ) - 1 + β := by have : (2 : ℝ) ≤ q := Nat.cast_le.mpr hq; linarith
  have hdenC : (q : ℂ) - 1 + (β : ℂ) ≠ 0 := by exact_mod_cast hdenR.ne'
  have hπ : ∀ a : Fin q, ((pottsKernel d q).π (β : ℂ) a).re = 1 / (q : ℝ) := fun a => by
    rw [pottsKernel_π d (by omega) hdenC a,
      show (1 : ℂ) / (q : ℂ) = ((1 / (q : ℝ) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  refine ⟨fun a b => ?_, hπ, fun a => by rw [hπ a]; positivity, ?_, fun a b => ?_⟩
  · have hC : (pottsKernel d q).P (β : ℂ) a b =
        (((if a = b then β else 1) / ((q : ℝ) * ((q : ℝ) - 1 + β)) : ℝ) : ℂ) := by
      simp only [pottsKernel]; split_ifs <;> push_cast <;> rfl
    rw [hC, Complex.ofReal_im]
  · simp_rw [hπ]; simp [hq_pos.ne']
  · rw [pottsKernel_M d (by omega) hdenC a b]
    have hC : (q : ℂ) * (if a = b then (β : ℂ) else 1) / ((q : ℂ) - 1 + (β : ℂ)) =
        (((q : ℝ) * (if a = b then β else 1) / ((q : ℝ) - 1 + β) : ℝ) : ℂ) := by
      split_ifs <;> push_cast <;> rfl
    rw [hC, Complex.ofReal_re]

private lemma potts_cavity_bounds (d : ℕ) {q : ℕ} (hq : 2 ≤ q) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    (∀ μ : Fin d → Simplex (Fin q),
      0 ≤ cavityVertexFactor (pottsKernel d q) d β μ ∧
      cavityVertexFactor (pottsKernel d q) d β μ ≤ ((q : ℝ) / ((q : ℝ) - 1)) ^ d) ∧
    (∀ μ₁ μ₂ : Simplex (Fin q),
      0 ≤ cavityEdgeFactor (pottsKernel d q) β μ₁ μ₂ ∧
      cavityEdgeFactor (pottsKernel d q) β μ₁ μ₂ ≤ (q : ℝ) / ((q : ℝ) - 1)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqm1 : 0 < (q : ℝ) - 1 := by have : (2 : ℝ) ≤ q := Nat.cast_le.mpr hq; linarith
  have hden : 0 < (q : ℝ) - 1 + β := by linarith
  obtain ⟨_, hπ, _, hπsum, hM⟩ := pottsKernel_real_props d hq hβ0
  have hM_nn : ∀ a b : Fin q, 0 ≤ ((pottsKernel d q).M (β : ℂ) a b).re := fun a b => by
    rw [hM a b]; split_ifs <;> positivity
  have hM_le : ∀ a b : Fin q, ((pottsKernel d q).M (β : ℂ) a b).re ≤ (q : ℝ) / ((q : ℝ) - 1) :=
    fun a b => by
      rw [hM a b]
      have hite : (if a = b then β else (1 : ℝ)) ≤ 1 := by split_ifs <;> linarith
      calc (q : ℝ) * (if a = b then β else 1) / ((q : ℝ) - 1 + β)
          ≤ (q : ℝ) * 1 / ((q : ℝ) - 1 + β) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hite hq_pos.le) hden.le
        _ ≤ (q : ℝ) / ((q : ℝ) - 1) := by
            rw [mul_one]; exact div_le_div_of_nonneg_left hq_pos.le hqm1 (by linarith)
  have hrow_nn : ∀ (a : Fin q) (μ : Simplex (Fin q)),
      0 ≤ ∑ b : Fin q, ((pottsKernel d q).M (β : ℂ) a b).re * μ.1 b := fun a μ =>
    Finset.sum_nonneg fun b _ => mul_nonneg (hM_nn a b) (μ.2.1 b)
  have hrow_le : ∀ (a : Fin q) (μ : Simplex (Fin q)),
      ∑ b : Fin q, ((pottsKernel d q).M (β : ℂ) a b).re * μ.1 b ≤ (q : ℝ) / ((q : ℝ) - 1) :=
    fun a μ => by
      calc ∑ b : Fin q, ((pottsKernel d q).M (β : ℂ) a b).re * μ.1 b
          ≤ ∑ b : Fin q, ((q : ℝ) / ((q : ℝ) - 1)) * μ.1 b :=
            Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (hM_le a b) (μ.2.1 b)
        _ = (q : ℝ) / ((q : ℝ) - 1) := by rw [← Finset.mul_sum, μ.2.2, mul_one]
  refine ⟨fun μ => ⟨?_, ?_⟩, fun μ₁ μ₂ => ⟨?_, ?_⟩⟩
  · exact Finset.sum_nonneg fun a _ => mul_nonneg (by rw [hπ a]; positivity)
      (Finset.prod_nonneg fun i _ => hrow_nn a (μ i))
  · calc cavityVertexFactor (pottsKernel d q) d β μ
        ≤ ∑ a : Fin q, ((pottsKernel d q).π (β : ℂ) a).re *
            ∏ _ : Fin d, ((q : ℝ) / ((q : ℝ) - 1)) :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
            (Finset.prod_le_prod₀ (fun i _ => hrow_nn a (μ i)) (fun i _ => hrow_le a (μ i)))
            (by rw [hπ a]; positivity)
      _ = ((q : ℝ) / ((q : ℝ) - 1)) ^ d := by
          simp_rw [Finset.prod_const, Finset.card_fin, ← Finset.sum_mul, hπsum, one_mul]
  · exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      mul_nonneg (mul_nonneg (μ₁.2.1 a) (hM_nn a b)) (μ₂.2.1 b)
  · calc cavityEdgeFactor (pottsKernel d q) β μ₁ μ₂
        = ∑ a : Fin q, μ₁.1 a * ∑ b : Fin q, ((pottsKernel d q).M (β : ℂ) a b).re * μ₂.1 b := by
          simp_rw [cavityEdgeFactor, mul_assoc, ← Finset.mul_sum]
      _ ≤ ∑ a : Fin q, μ₁.1 a * ((q : ℝ) / ((q : ℝ) - 1)) :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hrow_le a μ₂) (μ₁.2.1 a)
      _ = (q : ℝ) / ((q : ℝ) - 1) := by rw [← Finset.sum_mul, μ₁.2.2, one_mul]

private lemma continuous_pottsVertex (d q : ℕ) (β : ℝ) :
    Continuous (cavityVertexFactor (pottsKernel d q) d β) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_finsetProd _ fun i _ =>
    continuous_finsetSum _ fun b _ =>
      continuous_const.mul ((simplex_coord_cont b).comp (continuous_apply i)))

private lemma continuous_pottsEdge (d q : ℕ) (β : ℝ) :
    Continuous (fun p : Simplex (Fin q) × Simplex (Fin q) =>
      cavityEdgeFactor (pottsKernel d q) β p.1 p.2) :=
  continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
    (((simplex_coord_cont a).comp continuous_fst).mul continuous_const).mul
      ((simplex_coord_cont b).comp continuous_snd)

end PottsHelpers

/-! ### 2. Potts Bipartite Factor-Graph Bridge (Appendix A.4, Lemma 4.13(ii), Cor. 4.14) -/

section PottsBridge

/-- A `d`-regular pairing `σ` is loop-free if it is a pairing with no self-loops
`(σ x).1 ≠ x.1` (Appendix A.4). -/
@[expose] def IsLoopFreePairing {d n : ℕ} (σ : RegPairing d n) : Prop :=
  SimpleGraph.IsPairing σ ∧ ∀ x : RegHalfEdge d n, (σ x).1 ≠ x.1

/-- Uniform loop-free `d`-regular configuration-model measure: `CM_{n,d}` conditioned on
having no self-loops (the projection of the bipartite factor-graph law `𝒢_bip(n, d)` in
Appendix A.4). -/
@[expose] noncomputable def cmLoopFreeMeasure (d n : ℕ) : Measure (RegPairing d n) :=
  (cmMeasure d n)[|{σ : RegPairing d n | IsLoopFreePairing σ}]

/-- Bipartite factor-graph Potts Bethe functional `ℬ_bip(ν)` (Appendix A.4, Eq. (44)). -/
@[expose] noncomputable def pottsBipBetheFunctional (d q : ℕ) (β : ℝ)
    (ν : ProbabilityMeasure (Simplex (Fin q))) : ℝ :=
  let ζ : ℝ := ((q : ℝ) - 1 + β) / (q : ℝ)
  (1 / (q : ℝ)) * (∫ μ : Fin d → Simplex (Fin q),
      (ζ ^ d)⁻¹ * (((q : ℝ) * ζ ^ d * cavityVertexFactor (pottsKernel d q) d β μ) *
        Real.log ((q : ℝ) * ζ ^ d * cavityVertexFactor (pottsKernel d q) d β μ))
      ∂Measure.pi (fun _ : Fin d => (ν : Measure (Simplex (Fin q))))) -
    ((d : ℝ) / (2 * ζ)) * (∫ p : Simplex (Fin q) × Simplex (Fin q),
      (ζ * cavityEdgeFactor (pottsKernel d q) β p.1 p.2) *
        Real.log (ζ * cavityEdgeFactor (pottsKernel d q) β p.1 p.2)
      ∂((ν : Measure (Simplex (Fin q))).prod (ν : Measure (Simplex (Fin q)))))

/-- **External literature hypothesis (Lemma A.4, citing Lemma 16.1 and Theorem 17.2 of
A. Coja-Oghlan, M. Hahn-Klimroth, P. Loick, N. Müller, K. Panagiotou, and M. Pasch, *Inference and
mutual information on random factor graphs*, arXiv:2007.07494; conference version STACS 2021)**:
for `d ≥ 3`, `q ≥ 2`, and `β ∈ (0, 1)`, if there exists `ν ∈ 𝒫_{U_q}` with
`ℬ_bip(ν) > φ_{d,q}(β)`, then the quenched Potts free energy under the loop-free
configuration-model law `cmLoopFreeMeasure d n` stays strictly below `φ_{d,q}(β)`. -/
@[expose] def CojaOghlanBipartitePottsHyp : Prop :=
  ∀ (d q : ℕ), 3 ≤ d → 2 ≤ q → ∀ (β : ℝ), 0 < β → β < 1 →
    (∃ ν ∈ CavityMessageDist (fun a => ((pottsKernel d q).π (β : ℂ) a).re),
      (pottsPhi d q (β : ℂ)).re < pottsBipBetheFunctional d q β ν) →
    ∃ δ > 0, ∀ᶠ (n : ℕ) in admissibleFilter d,
      (1 / (n : ℝ)) * ∫ g, Real.log (pottsPartitionFnPairing g q (β : ℂ)).re
        ∂cmLoopFreeMeasure d n ≤ (pottsPhi d q (β : ℂ)).re - δ

/-- **Bipartite-to-marked Potts Bethe identity (Appendix A.4, proof of Lemma A.3)**:
for `q ≥ 2`, `β ∈ [0, 1]`, and `ν ∈ 𝒫_{U_q}`, `ℬ_bip(ν) = φ_{d,q}(β) + ℬ_{d,β}(ν)`. -/
theorem pottsBipBetheFunctional_eq {d q : ℕ} (hq : 2 ≤ q) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {ν : ProbabilityMeasure (Simplex (Fin q))}
    (hν : ν ∈ CavityMessageDist (fun a => ((pottsKernel d q).π (β : ℂ) a).re)) :
    pottsBipBetheFunctional d q β ν =
      (pottsPhi d q (β : ℂ)).re + betheFunctionalInt (pottsKernel d q) d β ν := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden : 0 < (q : ℝ) - 1 + β := by have : (2 : ℝ) ≤ q := Nat.cast_le.mpr hq; linarith
  let ζ : ℝ := ((q : ℝ) - 1 + β) / (q : ℝ)
  have hζ : 0 < ζ := div_pos hden hq_pos
  obtain ⟨hPreal, _, hπpos, hπsum, _⟩ := pottsKernel_real_props d hq hβ0
  obtain ⟨hVbd, hEbd⟩ := potts_cavity_bounds d hq hβ0 hβ1
  have hV1 := integral_cavityVertexFactor_eq_one (pottsKernel d q) d hPreal hπpos hπsum hν
  have hE1 := integral_cavityEdgeFactor_eq_one (pottsKernel d q) hPreal hπpos hπsum hν
  have hscale_log : ∀ {c x : ℝ}, 0 < c → 0 ≤ x →
      x * Real.log (c * x) = Real.log c * x + x * Real.log x := fun {c x} hc hx => by
    rcases eq_or_lt_of_le hx with rfl | hx'
    · simp
    · rw [Real.log_mul hc.ne' hx'.ne']; ring
  let BV : ℝ := max (((q : ℝ) / ((q : ℝ) - 1)) ^ d) 1
  let BE : ℝ := max ((q : ℝ) / ((q : ℝ) - 1)) 1
  have hKV : IsCompact (Set.Icc (0 : ℝ) BV) := isCompact_Icc
  have hKE : IsCompact (Set.Icc (0 : ℝ) BE) := isCompact_Icc
  obtain ⟨CV, hCV⟩ := hKV.exists_bound_of_continuousOn Real.continuous_mul_log.continuousOn
  obtain ⟨CE, hCE⟩ := hKE.exists_bound_of_continuousOn Real.continuous_mul_log.continuousOn
  have hV_int : Integrable (cavityVertexFactor (pottsKernel d q) d β)
      (Measure.pi (fun _ : Fin d => (ν : Measure (Simplex (Fin q))))) :=
    Integrable.of_bound (continuous_pottsVertex d q β).aestronglyMeasurable BV
      (ae_of_all _ fun μ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hVbd μ).1]; exact (hVbd μ).2.trans (le_max_left _ _))
  have hVlog_int : Integrable (fun μ : Fin d → Simplex (Fin q) =>
      cavityVertexFactor (pottsKernel d q) d β μ *
        Real.log (cavityVertexFactor (pottsKernel d q) d β μ))
      (Measure.pi (fun _ : Fin d => (ν : Measure (Simplex (Fin q))))) :=
    Integrable.of_bound
      (Real.continuous_mul_log.comp (continuous_pottsVertex d q β)).aestronglyMeasurable CV
      (ae_of_all _ fun μ => hCV _ ⟨(hVbd μ).1, (hVbd μ).2.trans (le_max_left _ _)⟩)
  have hE_int : Integrable (fun p : Simplex (Fin q) × Simplex (Fin q) =>
      cavityEdgeFactor (pottsKernel d q) β p.1 p.2)
      ((ν : Measure (Simplex (Fin q))).prod (ν : Measure (Simplex (Fin q)))) :=
    Integrable.of_bound (continuous_pottsEdge d q β).aestronglyMeasurable BE
      (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hEbd p.1 p.2).1]
        exact (hEbd p.1 p.2).2.trans (le_max_left _ _))
  have hElog_int : Integrable (fun p : Simplex (Fin q) × Simplex (Fin q) =>
      cavityEdgeFactor (pottsKernel d q) β p.1 p.2 *
        Real.log (cavityEdgeFactor (pottsKernel d q) β p.1 p.2))
      ((ν : Measure (Simplex (Fin q))).prod (ν : Measure (Simplex (Fin q)))) :=
    Integrable.of_bound
      (Real.continuous_mul_log.comp (continuous_pottsEdge d q β)).aestronglyMeasurable CE
      (ae_of_all _ fun p => hCE _ ⟨(hEbd p.1 p.2).1, (hEbd p.1 p.2).2.trans (le_max_left _ _)⟩)
  have hV_term : (1 / (q : ℝ)) * (∫ μ : Fin d → Simplex (Fin q),
        (ζ ^ d)⁻¹ * (((q : ℝ) * ζ ^ d * cavityVertexFactor (pottsKernel d q) d β μ) *
          Real.log ((q : ℝ) * ζ ^ d * cavityVertexFactor (pottsKernel d q) d β μ))
        ∂Measure.pi (fun _ : Fin d => (ν : Measure (Simplex (Fin q))))) =
      Real.log (q : ℝ) + (d : ℝ) * Real.log ζ +
        ∫ μ : Fin d → Simplex (Fin q), cavityVertexFactor (pottsKernel d q) d β μ *
          Real.log (cavityVertexFactor (pottsKernel d q) d β μ)
          ∂Measure.pi (fun _ : Fin d => (ν : Measure (Simplex (Fin q)))) := by
    have hpt : ∀ μ : Fin d → Simplex (Fin q),
        (ζ ^ d)⁻¹ * (((q : ℝ) * ζ ^ d * cavityVertexFactor (pottsKernel d q) d β μ) *
          Real.log ((q : ℝ) * ζ ^ d * cavityVertexFactor (pottsKernel d q) d β μ)) =
        (q : ℝ) * (Real.log ((q : ℝ) * ζ ^ d) * cavityVertexFactor (pottsKernel d q) d β μ +
          cavityVertexFactor (pottsKernel d q) d β μ *
            Real.log (cavityVertexFactor (pottsKernel d q) d β μ)) := fun μ => by
      have h1 : (ζ ^ d)⁻¹ * ((q : ℝ) * ζ ^ d * cavityVertexFactor (pottsKernel d q) d β μ) =
          (q : ℝ) * cavityVertexFactor (pottsKernel d q) d β μ := by
        field_simp [(pow_pos hζ d).ne']
      rw [← mul_assoc, h1, mul_assoc, hscale_log (mul_pos hq_pos (pow_pos hζ d)) (hVbd μ).1]
    simp_rw [hpt]
    rw [integral_const_mul, integral_add (hV_int.const_mul _) hVlog_int, integral_const_mul, hV1,
      mul_one, ← mul_assoc, one_div, inv_mul_cancel₀ hq_pos.ne', one_mul,
      Real.log_mul hq_pos.ne' (pow_pos hζ d).ne', Real.log_pow]
  have hE_term : ((d : ℝ) / (2 * ζ)) * (∫ p : Simplex (Fin q) × Simplex (Fin q),
        (ζ * cavityEdgeFactor (pottsKernel d q) β p.1 p.2) *
          Real.log (ζ * cavityEdgeFactor (pottsKernel d q) β p.1 p.2)
        ∂((ν : Measure (Simplex (Fin q))).prod (ν : Measure (Simplex (Fin q))))) =
      ((d : ℝ) / 2) * Real.log ζ +
        ((d : ℝ) / 2) * ∫ p : Simplex (Fin q) × Simplex (Fin q),
          cavityEdgeFactor (pottsKernel d q) β p.1 p.2 *
            Real.log (cavityEdgeFactor (pottsKernel d q) β p.1 p.2)
          ∂((ν : Measure (Simplex (Fin q))).prod (ν : Measure (Simplex (Fin q)))) := by
    have hpt : ∀ p : Simplex (Fin q) × Simplex (Fin q),
        (ζ * cavityEdgeFactor (pottsKernel d q) β p.1 p.2) *
          Real.log (ζ * cavityEdgeFactor (pottsKernel d q) β p.1 p.2) =
        ζ * (Real.log ζ * cavityEdgeFactor (pottsKernel d q) β p.1 p.2 +
          cavityEdgeFactor (pottsKernel d q) β p.1 p.2 *
            Real.log (cavityEdgeFactor (pottsKernel d q) β p.1 p.2)) := fun p => by
      rw [mul_assoc, hscale_log hζ (hEbd p.1 p.2).1]
    simp_rw [hpt]
    rw [integral_const_mul, integral_add (hE_int.const_mul _) hElog_int, integral_const_mul, hE1,
      mul_one, ← mul_assoc, show ((d : ℝ) / (2 * ζ)) * ζ = (d : ℝ) / 2 by field_simp [hζ.ne']]
    ring
  rw [pottsBipBetheFunctional, hV_term, hE_term, pottsPhi_re d hq hβ0, betheFunctionalInt]
  ring

/-- **Lemma A.3 (Potts free-energy criterion)**: if `ℬ_{d,β}(ν) > 0` for some `ν ∈ 𝒫_{U_q}`
at `β ∈ (0, 1)`, then under `CojaOghlanBipartitePottsHyp` the quenched Potts free energy under
`𝒢_{n,d}` stays strictly below `φ_{d,q}(β)`. -/
theorem local_potts_free_energy_criterion (hCKPZ : CojaOghlanBipartitePottsHyp)
    {d q : ℕ} (hd : 3 ≤ d) (hq : 2 ≤ q) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {ν : ProbabilityMeasure (Simplex (Fin q))}
    (hν : ν ∈ CavityMessageDist (fun a => ((pottsKernel d q).π (β : ℂ) a).re))
    (hpos : 0 < betheFunctionalInt (pottsKernel d q) d β ν) :
    ∃ δ > 0, ∀ᶠ (n : ℕ) in admissibleFilter d,
      (1 / (n : ℝ)) * ∫ G, Real.log (pottsPartitionFn G q (β : ℂ)).re ∂rrgMeasure d n ≤
        (pottsPhi d q (β : ℂ)).re - δ := by
  have hbip_gt : (pottsPhi d q (β : ℂ)).re < pottsBipBetheFunctional d q β ν := by
    rw [pottsBipBetheFunctional_eq hq hβ0.le hβ1.le hν]; linarith
  obtain ⟨δ, hδ, hbip_ev⟩ := hCKPZ d q hd hq β hβ0 hβ1 ⟨ν, hν, hbip_gt⟩
  obtain ⟨p₀, hp₀, hsimp⟩ := simplicity_prob_lower hd
  obtain ⟨c, hc, htail⟩ :=
    (regular_logz_concentration (d := d) (by omega) (q := q) (by omega) one_pos hβ0 hβ1.ne).2
  have hsqrt0 : Tendsto (fun n : ℕ => (2 * gaussianL1Const c / p₀) / Real.sqrt (n : ℝ))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _),
    Filter.mem_inf_of_left hsimp,
    Filter.mem_inf_of_left (hsqrt0.eventually (gt_mem_nhds (half_pos hδ))),
    hbip_ev] with n hadm hsp hsq hbip_n
  have hn1 : 1 ≤ n := by have := hadm.1; have := hadm.2.1; omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have : IsProbabilityMeasure (cmMeasure d n) := isProbabilityMeasure_cmMeasure hadm
  let A₁ : Set (RegPairing d n) := {σ | SimpleGraph.IsSimplePairing σ}
  let A₂ : Set (RegPairing d n) := {σ | IsLoopFreePairing σ}
  have hA₁ : p₀ ≤ (cmMeasure d n).real A₁ := hsp hadm
  have hA₂ : p₀ ≤ (cmMeasure d n).real A₂ :=
    hA₁.trans (measureReal_mono fun _ h => ⟨h.1, h.2.1⟩)
  let X : RegPairing d n → ℝ := fun g => Real.log (pottsPartitionFnPairing g q (β : ℂ)).re
  have hd₁ := abs_integral_cond_sub_le_of_gaussian_tail hc hn1 (htail n hn1)
    (lt_of_lt_of_le hp₀ hA₁)
  have hd₂ := abs_integral_cond_sub_le_of_gaussian_tail hc hn1 (htail n hn1)
    (lt_of_lt_of_le hp₀ hA₂)
  rw [← integral_rrg_eq_integral_cond_simple (Y := fun G =>
      Real.log (pottsPartitionFn G q (β : ℂ)).re)
    (fun g hg => by rw [pottsPartitionFnPairing_eq_of_isSimplePairing hg])] at hd₁
  have h1 : (gaussianL1Const c / (cmMeasure d n).real A₁) * Real.sqrt (n : ℝ) ≤
      (gaussianL1Const c / p₀) * Real.sqrt (n : ℝ) :=
    mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (gaussianL1Const_nonneg c) hp₀ hA₁) hs_pos.le
  have h2 : (gaussianL1Const c / (cmMeasure d n).real A₂) * Real.sqrt (n : ℝ) ≤
      (gaussianL1Const c / p₀) * Real.sqrt (n : ℝ) :=
    mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (gaussianL1Const_nonneg c) hp₀ hA₂) hs_pos.le
  have hdiff : ∫ G, Real.log (pottsPartitionFn G q (β : ℂ)).re ∂rrgMeasure d n -
      ∫ g, X g ∂cmLoopFreeMeasure d n ≤ (2 * gaussianL1Const c / p₀) * Real.sqrt (n : ℝ) := by
    have htri : ∫ G, Real.log (pottsPartitionFn G q (β : ℂ)).re ∂rrgMeasure d n -
        ∫ g, X g ∂cmLoopFreeMeasure d n ≤
        |∫ G, Real.log (pottsPartitionFn G q (β : ℂ)).re ∂rrgMeasure d n -
          ∫ τ, X τ ∂cmMeasure d n| +
        |∫ g, X g ∂cmLoopFreeMeasure d n - ∫ τ, X τ ∂cmMeasure d n| := by
      have := (abs_le.mp (le_refl |∫ G, Real.log (pottsPartitionFn G q (β : ℂ)).re ∂rrgMeasure d n -
        ∫ τ, X τ ∂cmMeasure d n|)).2
      have := (abs_le.mp (le_refl |∫ g, X g ∂cmLoopFreeMeasure d n - ∫ τ, X τ ∂cmMeasure d n|)).1
      linarith
    have hd₂' : |∫ g, X g ∂cmLoopFreeMeasure d n - ∫ τ, X τ ∂cmMeasure d n| ≤
        (gaussianL1Const c / p₀) * Real.sqrt (n : ℝ) := hd₂.trans h2
    calc ∫ G, Real.log (pottsPartitionFn G q (β : ℂ)).re ∂rrgMeasure d n -
          ∫ g, X g ∂cmLoopFreeMeasure d n
        ≤ (gaussianL1Const c / p₀) * Real.sqrt (n : ℝ) +
            (gaussianL1Const c / p₀) * Real.sqrt (n : ℝ) :=
          htri.trans (add_le_add (hd₁.trans h1) hd₂')
      _ = (2 * gaussianL1Const c / p₀) * Real.sqrt (n : ℝ) := by ring
  have hdiv_le : (1 / (n : ℝ)) *
      (∫ G, Real.log (pottsPartitionFn G q (β : ℂ)).re ∂rrgMeasure d n -
        ∫ g, X g ∂cmLoopFreeMeasure d n) ≤ δ / 2 := by
    have hmul : (2 * gaussianL1Const c / p₀) * Real.sqrt (n : ℝ) ≤ (δ / 2) * (n : ℝ) := by
      have h3 := (div_lt_iff₀ hs_pos).mp hsq
      have h4 : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      nlinarith
    rw [one_div, inv_mul_eq_div, div_le_iff₀ hn_pos]; exact hdiff.trans hmul
  rw [mul_sub] at hdiv_le
  linarith

/-- **Lemma 4.13(ii) (Strict free-energy gap, antiferromagnetic Potts)**: if `ℬ_{d,β}(ν) > 0`
for some `ν ∈ 𝒫_{U_q}` at `β ∈ (0, 1)`, then under `CojaOghlanBipartitePottsHyp` there exists
`ε > 0` such that both `ℙ_{𝒢_{n,d}}(n⁻¹ log Z_{G,q}(β) ≤ φ_{d,q}(β) - ε) → 1` and
`n⁻¹ 𝔼[log Z_{G,q}(β)] ≤ φ_{d,q}(β) - ε` eventually. -/
theorem strict_free_energy_gap_potts (hCKPZ : CojaOghlanBipartitePottsHyp)
    {d q : ℕ} (hd : 3 ≤ d) (hq : 2 ≤ q) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {ν : ProbabilityMeasure (Simplex (Fin q))}
    (hν : ν ∈ CavityMessageDist (fun a => ((pottsKernel d q).π (β : ℂ) a).re))
    (hpos : 0 < betheFunctionalInt (pottsKernel d q) d β ν) :
    ∃ ε > 0,
      Tendsto (fun n => (rrgMeasure d n).real {G : SimpleGraph (Fin n) |
        Real.log (pottsPartitionFn G q (β : ℂ)).re / (n : ℝ) ≤ (pottsPhi d q (β : ℂ)).re - ε})
        (admissibleFilter d) (𝓝 1) ∧
      ∀ᶠ (n : ℕ) in admissibleFilter d,
        (1 / (n : ℝ)) * ∫ G, Real.log (pottsPartitionFn G q (β : ℂ)).re ∂rrgMeasure d n ≤
          (pottsPhi d q (β : ℂ)).re - ε := by
  obtain ⟨δ, hδ, hexp⟩ := local_potts_free_energy_criterion hCKPZ hd hq hβ0 hβ1 hν hpos
  obtain ⟨c, hc, htail⟩ :=
    (regular_logz_concentration (d := d) (by omega) (q := q) (by omega) one_pos hβ0 hβ1.ne).2
  have hexp2 : ∀ᶠ (n : ℕ) in admissibleFilter d,
      (1 / (n : ℝ)) * ∫ G, Real.log (pottsPartitionFn G q (β : ℂ)).re ∂rrgMeasure d n ≤
        (pottsPhi d q (β : ℂ)).re - 2 * (δ / 2) :=
    hexp.mono fun _ hn => by linarith
  refine ⟨δ / 2, half_pos hδ,
    tendsto_rrg_le_of_expected_gap hd
      (fun _ g hg => by rw [pottsPartitionFnPairing_eq_of_isSimplePairing hg])
      hc htail (half_pos hδ) hexp2,
    hexp.mono fun _ hn => by linarith⟩

/-- At the Potts trivial endpoint `β = 1`, `ℬ_{r,1}(ν) = 0` unconditionally for every `r` and
`ν`. -/
theorem betheFunctional_potts_one (d : ℕ) {q : ℕ} (hq : 2 ≤ q) (r : ℝ)
    (ν : ProbabilityMeasure (Simplex (Fin q))) :
    betheFunctional (pottsKernel d q) r 1 ν = 0 := by
  obtain ⟨_, _, _, hπsum, hM⟩ := pottsKernel_real_props d hq zero_le_one
  have hM1 : ∀ a b : Fin q, ((pottsKernel d q).M ((1 : ℝ) : ℂ) a b).re = 1 := fun a b => by
    rw [hM a b]; have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    split_ifs <;> field_simp [hq0] <;> ring
  have hInt : ∀ k : ℕ, betheFunctionalInt (pottsKernel d q) k 1 ν = 0 := fun k => by
    have hV : ∀ μ : Fin k → Simplex (Fin q), cavityVertexFactor (pottsKernel d q) k 1 μ = 1 :=
      fun μ => by
        simp_rw [cavityVertexFactor, hM1, one_mul, fun i => (μ i).2.2]
        simpa using hπsum
    have hE : ∀ μ₁ μ₂ : Simplex (Fin q), cavityEdgeFactor (pottsKernel d q) 1 μ₁ μ₂ = 1 :=
      fun μ₁ μ₂ => by
        simp_rw [cavityEdgeFactor, hM1, mul_one, ← Finset.mul_sum, μ₂.2.2, mul_one]
        exact μ₁.2.2
    simp [betheFunctionalInt, hV, hE]
  simp [betheFunctional, hInt]

/-- **Corollary 4.14 (Antiferromagnetic Potts)**: thermodynamic replica symmetry implies
variational replica symmetry at every `β ∈ (0, 1]` (assuming `CojaOghlanBipartitePottsHyp`). -/
theorem thermodynamic_implies_variational_potts (hCKPZ : CojaOghlanBipartitePottsHyp)
    {d q : ℕ} (hd : 3 ≤ d) (hq : 2 ≤ q) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hTRS : IsThermoRS (pottsKernel d q) d β) :
    IsVariationalRS (pottsKernel d q) (d : ℝ) β := by
  intro ν hν
  rcases eq_or_lt_of_le hβ1 with rfl | hβlt
  · rw [betheFunctional_potts_one d hq (d : ℝ) ν]
  · rw [betheFunctional_natCast]
    by_contra hlt
    push Not at hlt
    obtain ⟨ε, hε, hgap, _⟩ := strict_free_energy_gap_potts hCKPZ hd hq hβ0 hβlt hν hlt
    have hgap' := tendsto_rrg_of_subset hd
      (B := fun n => {G : SimpleGraph (Fin n) | (pottsPartitionFn G q (β : ℂ)).re = 0 ∨
        Real.log (pottsPartitionFn G q (β : ℂ)).re / (n : ℝ) ≤ (pottsPhi d q (β : ℂ)).re - ε})
      (fun _ _ hG => Or.inr hG) hgap
    have hdenC : (q : ℂ) - 1 + (β : ℂ) ≠ 0 := by
      have : (0 : ℝ) < (q : ℝ) - 1 + β := by have : (2 : ℝ) ≤ q := Nat.cast_le.mpr hq; linarith
      exact_mod_cast this.ne'
    have hcanon : ∀ n, AdmissibleN d n →
        ∀ G ∈ SimpleGraph.prescribedDegreeSet (fun _ : Fin n => d),
          pottsPartitionFn G q (β : ℂ) = canonicalPartitionFn (pottsKernel d q) G (β : ℂ) :=
      fun _ _ _ hG => pottsPartitionFn_eq_canonical (by omega) hG hdenC
    exact not_isThermoRS_of_rrg_gap (pottsKernel d q) hd hcanon hε hgap' hTRS

end PottsBridge

/-! ### 3. Proper-Coloring Fractional-Moment Gap (Section 4.4: Lemmas 4.24–4.25, Cor. 4.23) -/

section ColoringBridge

/-- Fractional-moment Potts upper-bound functional `H_m(β)` (Section 4.4, Eq. 33). -/
@[expose] noncomputable def pottsFracUpper (d q : ℕ) (β m : ℝ)
    (ν : ProbabilityMeasure (Simplex (Fin q))) : ℝ :=
  (pottsPhi d q (β : ℂ)).re +
    (1 / m) * Real.log (∫ μ : Fin d → Simplex (Fin q),
      (cavityVertexFactor (pottsKernel d q) d β μ) ^ m
      ∂Measure.pi (fun _ : Fin d => (ν : Measure (Simplex (Fin q))))) -
    ((d : ℝ) / (2 * m)) * Real.log (∫ p : Simplex (Fin q) × Simplex (Fin q),
      (cavityEdgeFactor (pottsKernel d q) β p.1 p.2) ^ m
      ∂((ν : Measure (Simplex (Fin q))).prod (ν : Measure (Simplex (Fin q)))))

/-- **External literature hypothesis (Lemma 4.25, citing Ayre–Coja-Oghlan–Greenhill 2022)**:
for `d, q ≥ 3`, `β ∈ (0, 1)`, `m ∈ (0, 1)`, and `ν ∈ 𝒫_{U_q}`,
`limsup_{n → ∞} n⁻¹ 𝔼_{𝒢_{n,d}}[log Z_{G,q}(β)] ≤ H_m(β)`. -/
@[expose] def AyreCojaOghlanGreenhill2022Hyp : Prop :=
  ∀ (d q : ℕ), 3 ≤ d → 3 ≤ q → ∀ (β : ℝ), 0 < β → β < 1 →
    ∀ (ν : ProbabilityMeasure (Simplex (Fin q))),
      ν ∈ CavityMessageDist (fun a => ((pottsKernel d q).π (β : ℂ) a).re) →
    ∀ (m : ℝ), 0 < m → m < 1 →
    ∀ ε > 0, ∀ᶠ (n : ℕ) in admissibleFilter d,
      (1 / (n : ℝ)) * ∫ G, Real.log (pottsPartitionFn G q (β : ℂ)).re ∂rrgMeasure d n ≤
        pottsFracUpper d q β m ν + ε

private lemma tendsto_pottsFracUpper_right (d : ℕ) {q : ℕ} (hq : 2 ≤ q) {m : ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1) {ν : ProbabilityMeasure (Simplex (Fin q))}
    (hν : ν ∈ CavityMessageDist (fun a => ((pottsKernel d q).π (0 : ℂ) a).re)) :
    Tendsto (fun β : ℝ => pottsFracUpper d q β m ν) (𝓝[>] (0 : ℝ))
      (𝓝 (pottsFracUpper d q 0 m ν)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqm1 : 0 < (q : ℝ) - 1 := by have : (2 : ℝ) ≤ q := Nat.cast_le.mpr hq; linarith
  obtain ⟨hPreal0, _, hπpos0, hπsum0, _⟩ := pottsKernel_real_props d hq le_rfl
  obtain ⟨hVbd0, hEbd0⟩ := potts_cavity_bounds d hq le_rfl zero_le_one
  have hV_pos : 0 < ∫ μ : Fin d → Simplex (Fin q),
      (cavityVertexFactor (pottsKernel d q) d 0 μ) ^ m
      ∂Measure.pi (fun _ : Fin d => (ν : Measure (Simplex (Fin q)))) :=
    integral_rpow_pos_of_integral_eq_one (continuous_pottsVertex d q 0).measurable
      (fun μ => (hVbd0 μ).1) (fun μ => (hVbd0 μ).2)
      (integral_cavityVertexFactor_eq_one (pottsKernel d q) d hPreal0 hπpos0 hπsum0 hν) hm0 hm1
  have hE_pos : 0 < ∫ p : Simplex (Fin q) × Simplex (Fin q),
      (cavityEdgeFactor (pottsKernel d q) 0 p.1 p.2) ^ m
      ∂((ν : Measure (Simplex (Fin q))).prod (ν : Measure (Simplex (Fin q)))) :=
    integral_rpow_pos_of_integral_eq_one (continuous_pottsEdge d q 0).measurable
      (fun p => (hEbd0 p.1 p.2).1) (fun p => (hEbd0 p.1 p.2).2)
      (integral_cavityEdgeFactor_eq_one (pottsKernel d q) hPreal0 hπpos0 hπsum0 hν) hm0 hm1
  have hM_tendsto : ∀ a b : Fin q,
      Tendsto (fun β : ℝ => ((pottsKernel d q).M (β : ℂ) a b).re) (𝓝[>] (0 : ℝ))
        (𝓝 ((pottsKernel d q).M ((0 : ℝ) : ℂ) a b).re) := fun a b => by
    have hcont : ContinuousAt (fun β : ℝ => (q : ℝ) * (if a = b then β else 1) / ((q : ℝ) - 1 + β))
        0 := by
      have hnum : ContinuousAt (fun β : ℝ => (q : ℝ) * (if a = b then β else (1 : ℝ))) 0 := by
        split_ifs
        · exact continuousAt_const.mul continuousAt_id
        · exact continuousAt_const
      exact hnum.div (continuousAt_const.add continuousAt_id) (by linarith)
    have ht : Tendsto (fun β : ℝ => (q : ℝ) * (if a = b then β else 1) / ((q : ℝ) - 1 + β))
        (𝓝[>] (0 : ℝ)) (𝓝 ((q : ℝ) * (if a = b then (0 : ℝ) else 1) / ((q : ℝ) - 1 + 0))) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    rw [← (pottsKernel_real_props d hq le_rfl).2.2.2.2 a b] at ht
    refine ht.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with β hβ
    exact ((pottsKernel_real_props d hq hβ.1.le).2.2.2.2 a b).symm
  have hphi_t : Tendsto (fun β : ℝ => (pottsPhi d q (β : ℂ)).re) (𝓝[>] (0 : ℝ))
      (𝓝 (pottsPhi d q ((0 : ℝ) : ℂ)).re) := by
    have harg : ContinuousAt (fun β : ℝ => ((q : ℝ) - 1 + β) / (q : ℝ)) 0 :=
      (continuousAt_const.add continuousAt_id).div_const (q : ℝ)
    have harg0 : ((q : ℝ) - 1 + 0) / (q : ℝ) ≠ 0 := (div_pos (by linarith) hq_pos).ne'
    have hcont : ContinuousAt (fun β : ℝ =>
        Real.log (q : ℝ) + ((d : ℝ) / 2) * Real.log (((q : ℝ) - 1 + β) / (q : ℝ))) 0 :=
      continuousAt_const.add (continuousAt_const.mul
        (ContinuousAt.comp (g := Real.log) (f := fun β : ℝ => ((q : ℝ) - 1 + β) / (q : ℝ))
          (Real.continuousAt_log harg0) harg))
    have ht : Tendsto (fun β : ℝ =>
        Real.log (q : ℝ) + ((d : ℝ) / 2) * Real.log (((q : ℝ) - 1 + β) / (q : ℝ)))
        (𝓝[>] (0 : ℝ))
        (𝓝 (Real.log (q : ℝ) + ((d : ℝ) / 2) * Real.log (((q : ℝ) - 1 + 0) / (q : ℝ)))) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    rw [← pottsPhi_re d hq le_rfl] at ht
    refine ht.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with β hβ
    exact (pottsPhi_re d hq hβ.1.le).symm
  let BV : ℝ := (((q : ℝ) / ((q : ℝ) - 1)) ^ d) ^ m
  let BE : ℝ := ((q : ℝ) / ((q : ℝ) - 1)) ^ m
  have hV_t : Tendsto (fun β : ℝ => ∫ μ : Fin d → Simplex (Fin q),
        (cavityVertexFactor (pottsKernel d q) d β μ) ^ m
        ∂Measure.pi (fun _ : Fin d => (ν : Measure (Simplex (Fin q)))))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ μ : Fin d → Simplex (Fin q),
        (cavityVertexFactor (pottsKernel d q) d 0 μ) ^ m
        ∂Measure.pi (fun _ : Fin d => (ν : Measure (Simplex (Fin q)))))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => BV)
      (Eventually.of_forall fun β =>
        ((continuous_pottsVertex d q β).rpow_const fun _ => Or.inr hm0.le).aestronglyMeasurable)
      ?_ (integrable_const BV) (ae_of_all _ fun μ => ?_)
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with β hβ
      refine ae_of_all _ fun μ => ?_
      have hb := (potts_cavity_bounds d hq hβ.1.le hβ.2.le).1 μ
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hb.1 m)]
      exact Real.rpow_le_rpow hb.1 hb.2 hm0.le
    · have hVpt : Tendsto (fun β : ℝ => cavityVertexFactor (pottsKernel d q) d β μ)
          (𝓝[>] (0 : ℝ)) (𝓝 (cavityVertexFactor (pottsKernel d q) d 0 μ)) := by
        have hπ_t : ∀ a : Fin q, Tendsto (fun β : ℝ => ((pottsKernel d q).π (β : ℂ) a).re)
            (𝓝[>] (0 : ℝ)) (𝓝 ((pottsKernel d q).π ((0 : ℝ) : ℂ) a).re) := fun a => by
          rw [(pottsKernel_real_props d hq le_rfl).2.1 a]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with β hβ
          exact ((pottsKernel_real_props d hq hβ.1.le).2.1 a).symm
        exact tendsto_finsetSum _ fun a _ => (hπ_t a).mul (tendsto_finsetProd _ fun i _ =>
          tendsto_finsetSum _ fun b _ => (hM_tendsto a b).mul tendsto_const_nhds)
      exact ((continuous_id.rpow_const fun _ => Or.inr hm0.le).continuousAt).tendsto.comp hVpt
  have hE_t : Tendsto (fun β : ℝ => ∫ p : Simplex (Fin q) × Simplex (Fin q),
        (cavityEdgeFactor (pottsKernel d q) β p.1 p.2) ^ m
        ∂((ν : Measure (Simplex (Fin q))).prod (ν : Measure (Simplex (Fin q)))))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ p : Simplex (Fin q) × Simplex (Fin q),
        (cavityEdgeFactor (pottsKernel d q) 0 p.1 p.2) ^ m
        ∂((ν : Measure (Simplex (Fin q))).prod (ν : Measure (Simplex (Fin q)))))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => BE)
      (Eventually.of_forall fun β =>
        ((continuous_pottsEdge d q β).rpow_const fun _ => Or.inr hm0.le).aestronglyMeasurable)
      ?_ (integrable_const BE) (ae_of_all _ fun p => ?_)
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with β hβ
      refine ae_of_all _ fun p => ?_
      have hb := (potts_cavity_bounds d hq hβ.1.le hβ.2.le).2 p.1 p.2
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hb.1 m)]
      exact Real.rpow_le_rpow hb.1 hb.2 hm0.le
    · have hEpt : Tendsto (fun β : ℝ => cavityEdgeFactor (pottsKernel d q) β p.1 p.2)
          (𝓝[>] (0 : ℝ)) (𝓝 (cavityEdgeFactor (pottsKernel d q) 0 p.1 p.2)) :=
        tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ =>
          (tendsto_const_nhds.mul (hM_tendsto a b)).mul tendsto_const_nhds
      exact ((continuous_id.rpow_const fun _ => Or.inr hm0.le).continuousAt).tendsto.comp hEpt
  exact (hphi_t.add (((Real.continuousAt_log hV_pos.ne').tendsto.comp hV_t).const_mul (1 / m))).sub
    (((Real.continuousAt_log hE_pos.ne').tendsto.comp hE_t).const_mul ((d : ℝ) / (2 * m)))

private lemma pottsPartitionFn_zero_le_re {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (q : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ (pottsPartitionFn G q (0 : ℂ)).re ∧
      (pottsPartitionFn G q (0 : ℂ)).re ≤ (pottsPartitionFn G q (β : ℂ)).re := by
  have hre : ∀ r : ℝ, (pottsPartitionFn G q (r : ℂ)).re =
      ∑ σ : V → Fin q, r ^ pottsMonoCount G σ := fun r => by
    simp only [pottsPartitionFn, Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, hre 0, hre β]
  refine ⟨Finset.sum_nonneg fun σ _ => pow_nonneg le_rfl _, Finset.sum_le_sum fun σ _ => ?_⟩
  cases pottsMonoCount G σ with
  | zero => simp
  | succ k => simp [zero_pow (Nat.succ_ne_zero k), pow_nonneg hβ]

/-- **Lemma 4.24 (Proper-coloring strict free-energy gap)**: if `ℬ_{d,0}(ν) > 0` for some
`ν ∈ 𝒫_{U_q}` (`d, q ≥ 3`), then under `AyreCojaOghlanGreenhill2022Hyp` there exists `ε > 0`
such that `ℙ_{𝒢_{n,d}}(Z_{G,q}(0) = 0 ∨ n⁻¹ log Z_{G,q}(0) ≤ φ_{d,q}(0) - ε) → 1`. -/
theorem coloring_free_energy_gap (hACG : AyreCojaOghlanGreenhill2022Hyp)
    {d q : ℕ} (hd : 3 ≤ d) (hq : 3 ≤ q) {ν : ProbabilityMeasure (Simplex (Fin q))}
    (hν : ν ∈ CavityMessageDist (fun a => ((pottsKernel d q).π (0 : ℂ) a).re))
    (hpos : 0 < betheFunctionalInt (pottsKernel d q) d 0 ν) :
    ∃ ε > 0,
      Tendsto (fun n => (rrgMeasure d n).real {G : SimpleGraph (Fin n) |
        (pottsPartitionFn G q (0 : ℂ)).re = 0 ∨
          Real.log (pottsPartitionFn G q (0 : ℂ)).re / (n : ℝ) ≤ (pottsPhi d q (0 : ℂ)).re - ε})
        (admissibleFilter d) (𝓝 1) := by
  have hq2 : 2 ≤ q := by omega
  obtain ⟨hPreal0, _, hπpos0, hπsum0, _⟩ := pottsKernel_real_props d hq2 le_rfl
  obtain ⟨hVbd0, hEbd0⟩ := potts_cavity_bounds d hq2 le_rfl zero_le_one
  have hV1 := integral_cavityVertexFactor_eq_one (pottsKernel d q) d hPreal0 hπpos0 hπsum0 hν
  have hE1 := integral_cavityEdgeFactor_eq_one (pottsKernel d q) hPreal0 hπpos0 hπsum0 hν
  have hdV := hasDerivWithinAt_inv_mul_log_integral_rpow (continuous_pottsVertex d q 0).measurable
    (fun μ => (hVbd0 μ).1) (fun μ => (hVbd0 μ).2) hV1
  have hdE := hasDerivWithinAt_inv_mul_log_integral_rpow (continuous_pottsEdge d q 0).measurable
    (fun p => (hEbd0 p.1 p.2).1) (fun p => (hEbd0 p.1 p.2).2) hE1
  have hdH : HasDerivWithinAt (fun m : ℝ => pottsFracUpper d q 0 m ν)
      (betheFunctionalInt (pottsKernel d q) d 0 ν) (Set.Iio 1) 1 := by
    have hcomb := ((hasDerivWithinAt_const (1 : ℝ) (Set.Iio 1)
      (pottsPhi d q ((0 : ℝ) : ℂ)).re).add hdV).sub (hdE.const_mul ((d : ℝ) / 2))
    rw [zero_add] at hcomb
    exact hcomb.congr
      (fun m _ => by dsimp only [pottsFracUpper, Pi.add_apply, Pi.sub_apply]; ring)
      (by dsimp only [pottsFracUpper, Pi.add_apply, Pi.sub_apply]; ring)
  obtain ⟨m, hm_Ioo, hHm_lt⟩ := exists_lt_of_hasDerivWithinAt_Iio_pos hdH hpos
  have hH1 : pottsFracUpper d q 0 1 ν = (pottsPhi d q (0 : ℂ)).re := by
    simp [pottsFracUpper, hV1, hE1]
  rw [hH1] at hHm_lt
  let ε : ℝ := ((pottsPhi d q (0 : ℂ)).re - pottsFracUpper d q 0 m ν) / 4
  have hε : 0 < ε := by dsimp [ε]; linarith
  have ht := tendsto_pottsFracUpper_right d hq2 hm_Ioo.1 hm_Ioo.2.le hν
  have hIoo : ∀ᶠ β in 𝓝[>] (0 : ℝ), β ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  have hlt_ev : ∀ᶠ β in 𝓝[>] (0 : ℝ),
      pottsFracUpper d q β m ν < (pottsPhi d q (0 : ℂ)).re - 3 * ε :=
    ht.eventually (gt_mem_nhds (by dsimp [ε]; linarith))
  obtain ⟨β₀, hβ₀_Ioo, hHβ₀_lt⟩ := (hIoo.and hlt_ev).exists
  have hν_β₀ : ν ∈ CavityMessageDist (fun a => ((pottsKernel d q).π (β₀ : ℂ) a).re) := fun a => by
    rw [hν a, show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp]
    dsimp only
    rw [(pottsKernel_real_props d hq2 le_rfl).2.1 a,
      (pottsKernel_real_props d hq2 hβ₀_Ioo.1.le).2.1 a]
  have hexp2 : ∀ᶠ (n : ℕ) in admissibleFilter d,
      (1 / (n : ℝ)) * ∫ G, Real.log (pottsPartitionFn G q (β₀ : ℂ)).re ∂rrgMeasure d n ≤
        (pottsPhi d q (0 : ℂ)).re - 2 * ε := by
    filter_upwards [hACG d q hd hq β₀ hβ₀_Ioo.1 hβ₀_Ioo.2 ν hν_β₀ m hm_Ioo.1 hm_Ioo.2 ε hε] with
      n hn
    linarith
  obtain ⟨c, hc, htail⟩ :=
    (regular_logz_concentration (d := d) (by omega) (q := q) (by omega) one_pos
      hβ₀_Ioo.1 hβ₀_Ioo.2.ne).2
  have hgap_β₀ := tendsto_rrg_le_of_expected_gap hd
    (fun _ g hg => by rw [pottsPartitionFnPairing_eq_of_isSimplePairing hg])
    hc htail hε hexp2
  refine ⟨ε, hε, tendsto_rrg_of_subset hd (fun n G hG => ?_) hgap_β₀⟩
  by_cases h0 : (pottsPartitionFn G q (0 : ℂ)).re = 0
  · exact Or.inl h0
  · right
    obtain ⟨hnn, hle⟩ := pottsPartitionFn_zero_le_re G q hβ₀_Ioo.1.le
    have hpos0 : 0 < (pottsPartitionFn G q (0 : ℂ)).re := lt_of_le_of_ne hnn (Ne.symm h0)
    have hlog : Real.log (pottsPartitionFn G q (0 : ℂ)).re ≤
        Real.log (pottsPartitionFn G q (β₀ : ℂ)).re := Real.log_le_log hpos0 hle
    exact (div_le_div_of_nonneg_right hlog (Nat.cast_nonneg n)).trans hG

/-- **Corollary 4.23 (Proper coloring)**: thermodynamic replica symmetry implies variational
replica symmetry for proper `q`-colorings (`d, q ≥ 3`, assuming
`AyreCojaOghlanGreenhill2022Hyp`). -/
theorem thermodynamic_implies_variational_coloring (hACG : AyreCojaOghlanGreenhill2022Hyp)
    {d q : ℕ} (hd : 3 ≤ d) (hq : 3 ≤ q)
    (hTRS : IsThermoRS (pottsKernel d q) d 0) :
    IsVariationalRS (pottsKernel d q) (d : ℝ) 0 := by
  intro ν hν
  rw [betheFunctional_natCast]
  by_contra hlt
  push Not at hlt
  obtain ⟨ε, hε, hgap⟩ := coloring_free_energy_gap hACG hd hq hν hlt
  have hdenC : (q : ℂ) - 1 + (0 : ℂ) ≠ 0 := by
    have : (0 : ℝ) < (q : ℝ) - 1 + 0 := by have : (3 : ℝ) ≤ q := Nat.cast_le.mpr hq; linarith
    exact_mod_cast this.ne'
  have hcanon : ∀ n, AdmissibleN d n →
      ∀ G ∈ SimpleGraph.prescribedDegreeSet (fun _ : Fin n => d),
        pottsPartitionFn G q (0 : ℂ) = canonicalPartitionFn (pottsKernel d q) G (0 : ℂ) :=
    fun _ _ _ hG => pottsPartitionFn_eq_canonical (by omega) hG hdenC
  exact not_isThermoRS_of_rrg_gap (pottsKernel d q) hd hcanon hε hgap hTRS

end ColoringBridge

end Papers.arxiv_2610_40510
