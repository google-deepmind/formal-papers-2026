module
/- Source paper attribution: Formalization of: Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold",
arXiv:2610.40510v2, https://arxiv.org/abs/2610.40510 (author-contributed under the Google CLA and
Apache-2.0). -/

public import Papers.arxiv_2610_40510.SpinModels
public import Papers.arxiv_2610_40510.HardcoreFiniteGraph
public import Papers.arxiv_2610_40510.VariationalBridges
public import Papers.arxiv_2610_40510.HardcoreCavitySurgery
public import Papers.arxiv_2610_40510.HardcoreCavityCoupling
public import Papers.arxiv_2610_40510.HardcoreCavitySwitch
public import Papers.arxiv_2610_40510.HardcoreCavityMarginals
public import Papers.arxiv_2610_40510.HardcoreCavityFactorization
public import Papers.arxiv_2610_40510.HardcoreCavityRoot
public import Papers.arxiv_2610_40510.HardcoreCavityFacts
public import Papers.arxiv_2610_40510.HardcoreCavityBP
public import Papers.arxiv_2610_40510.HardcoreCavityHoeffding
public import Papers.arxiv_2610_40510.HardcoreCavitySlope

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pointwise Replica-Symmetric Hardcore Free Energy via Cavity Interpolation

Completes the formalization of Section 4.1 and Appendix A.2 of Chen–Wang–Zhang,
*Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold*
(arXiv:2610.40510v2), assembling the cavity surgery, marginal estimates, BP fixed-point
compactness, and Hoeffding `0⁺` slope analysis into:
- `hcEmpiricalMsgMeasure`: empirical directed-edge BP message distribution `η_G` on `ℐ_λ`;
- **Lemma 4.6 (`hc_rs_cavity_lower`)**: asymptotic lower bound `liminf n⁻¹ 𝔼[log Z_G] ≥ b_*`
  under `IsReplicaSymmetric (hardcoreKernel d) d α`;
- **Lemma 4.5 (`hc_fractional_upper_bStar`)**: asymptotic upper bound `limsup n⁻¹ 𝔼[log Z_G] ≤ b_*`
  under `LelargeOulamara2018Hyp`;
- **Lemma 4.11 (`hardcore_pointwise_rs_free_energy`)**: under `LelargeOulamara2018Hyp`,
  `IsReplicaSymmetric (hardcoreKernel d) d α → IsThermoRS (hardcoreKernel d) d α`.
-/

public section

namespace Papers.arxiv_2610_40510

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators ENNReal Finset ProbabilityTheory

/-! ### 1. Empirical BP Message Measure `η_G` on `ℐ_λ` -/

section EmpiricalMsgMeasure

/-- Total mass of a finite sum of Dirac measures equals the cardinality of the index finset. -/
private lemma sum_dirac_univ {α β : Type*} [MeasurableSpace α]
    (s : Finset β) (f : β → α) :
    (∑ b ∈ s, Measure.dirac (f b)) Set.univ = (s.card : ℝ≥0∞) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hbs ih =>
      rw [Finset.sum_insert hbs, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
        Set.indicator_of_mem (Set.mem_univ _), Pi.one_apply, ih, Finset.card_insert_of_notMem hbs,
        Nat.cast_add, Nat.cast_one, add_comm]

/-- Integrability and evaluation of a continuous function against a finite sum of Dirac measures
on a compact T1 Borel space. -/
private lemma integrable_and_integral_sum_dirac {α β : Type*} [TopologicalSpace α] [CompactSpace α]
    [T1Space α] [MeasurableSpace α] [BorelSpace α] (s : Finset β) (f : β → α)
    {φ : α → ℝ} (hφ : Continuous φ) :
    Integrable φ (∑ b ∈ s, Measure.dirac (f b)) ∧
    ∫ x, φ x ∂(∑ b ∈ s, Measure.dirac (f b)) = ∑ b ∈ s, φ (f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨integrable_zero_measure, by simp⟩
  | insert b s hbs ih =>
      have hb : Integrable φ (Measure.dirac (f b)) :=
        hφ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [Finset.sum_insert hbs, Finset.sum_insert hbs]
      refine ⟨hb.add_measure ih.1, ?_⟩
      rw [integral_add_measure hb ih.1, integral_dirac, ih.2]

/-- Map a directed edge `p` of a `d`-regular graph `G` to its BP cavity message in `ℐ_λ`
(with right endpoint fallback off `dirEdges G`). -/
@[expose] noncomputable def hcDirEdgeMsg {d n : ℕ} (hd : 1 ≤ d) {lam : ℝ} (hlam : 0 < lam)
    {G : SimpleGraph (Fin n)} (hG : G ∈ regGraphs d n) (p : Fin n × Fin n) :
    hcMsgInterval d lam :=
  open scoped Classical in
  if hp : p ∈ dirEdges G then
    ⟨hcMsg G lam p.1 p.2, hcMsg_mem_interval G (fun w => (mem_regGraphs_iff_card.mp hG w).le)
      hlam (Finset.mem_filter.mp hp).2⟩
  else
    ⟨lam / (1 + lam), ⟨div_le_div_of_nonneg_left hlam.le (by positivity)
      (le_self_pow₀ (by linarith) (by omega)), le_rfl⟩⟩

private lemma hcDirEdgeMsg_val_of_mem {d n : ℕ} (hd : 1 ≤ d) {lam : ℝ} (hlam : 0 < lam)
    {G : SimpleGraph (Fin n)} (hG : G ∈ regGraphs d n) {p : Fin n × Fin n}
    (hp : p ∈ dirEdges G) :
    (hcDirEdgeMsg hd hlam hG p).1 = hcMsg G lam p.1 p.2 := by
  classical
  simp [hcDirEdgeMsg, hp]

/-- Empirical directed-edge BP message distribution `η_G` on `hcMsgInterval d lam` for a
`d`-regular graph `G ∈ regGraphs d n`. -/
@[expose] noncomputable def hcEmpiricalMsgMeasure {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {lam : ℝ} (hlam : 0 < lam) {G : SimpleGraph (Fin n)} (hG : G ∈ regGraphs d n) :
    ProbabilityMeasure (hcMsgInterval d lam) :=
  ⟨(((dirEdges G).card : ℝ≥0∞)⁻¹) •
      ∑ p ∈ dirEdges G, Measure.dirac (hcDirEdgeMsg hd hlam hG p), by
    refine ⟨?_⟩
    have hcard : (dirEdges G).card = d * n := card_dirEdges_eq hG
    have hpos : 0 < (dirEdges G).card := by rw [hcard]; positivity
    rw [smul_apply, smul_eq_mul, sum_dirac_univ]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hpos.ne') (ENNReal.natCast_ne_top _)⟩

/-- Integrating a continuous function against `hcEmpiricalMsgMeasure` equals `hcMsgAvg`. -/
private lemma integral_hcEmpiricalMsgMeasure {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {lam : ℝ} (hlam : 0 < lam) {G : SimpleGraph (Fin n)} (hG : G ∈ regGraphs d n)
    {φ : hcMsgInterval d lam → ℝ} (hφ : Continuous φ) {h : ℝ → ℝ} (hφ_eq : ∀ x, φ x = h x.1) :
    ∫ x, φ x ∂(hcEmpiricalMsgMeasure hd hn hlam hG : Measure (hcMsgInterval d lam)) =
      hcMsgAvg d G lam h := by
  have : CompactSpace (hcMsgInterval d lam) := isCompact_iff_compactSpace.mp isCompact_Icc
  change ∫ x, φ x ∂((((dirEdges G).card : ℝ≥0∞)⁻¹) •
      ∑ p ∈ dirEdges G, Measure.dirac (hcDirEdgeMsg hd hlam hG p)) = _
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
    (integrable_and_integral_sum_dirac (dirEdges G) (hcDirEdgeMsg hd hlam hG) hφ).2,
    card_dirEdges_eq hG, Nat.cast_mul, ← one_div]
  dsimp only [hcMsgAvg]
  refine congrArg _ (Finset.sum_congr rfl fun p hp => ?_)
  rw [hφ_eq, hcDirEdgeMsg_val_of_mem hd hlam hG hp]

/-- Integrating a continuous `k`-ary function against the `k`-fold product of
`hcEmpiricalMsgMeasure` equals `hcMsgProdAvg k`. -/
private lemma integral_pi_hcEmpiricalMsgMeasure {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {lam : ℝ} (hlam : 0 < lam) {G : SimpleGraph (Fin n)} (hG : G ∈ regGraphs d n) :
    ∀ (k : ℕ) {F : (Fin k → hcMsgInterval d lam) → ℝ} (_hF : Continuous F)
      {Gfn : (Fin k → ℝ) → ℝ} (_hF_eq : ∀ q, F q = Gfn (fun i => (q i).1)),
      ∫ q : Fin k → hcMsgInterval d lam, F q
          ∂(Measure.pi fun _ : Fin k =>
            (hcEmpiricalMsgMeasure hd hn hlam hG : Measure (hcMsgInterval d lam))) =
        hcMsgProdAvg k d G lam Gfn := by
  let I := hcMsgInterval d lam
  have : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let ηG := hcEmpiricalMsgMeasure hd hn hlam hG
  intro k
  induction k with
  | zero =>
      intro F _ Gfn hF_eq
      have hconst : ∀ q : Fin 0 → I, F q = F Fin.elim0 := fun q =>
        congrArg F (Subsingleton.elim q Fin.elim0)
      simp_rw [hconst]
      rw [integral_const, probReal_univ, one_smul]
      dsimp only [hcMsgProdAvg]
      have hsing : Fintype.piFinset (fun _ : Fin 0 => dirEdges G) = {Fin.elim0} := by
        ext e; simp only [Fintype.mem_piFinset, Finset.mem_singleton]
        exact ⟨fun _ => Subsingleton.elim e Fin.elim0, fun _ i => Fin.elim0 i⟩
      rw [hsing, Finset.sum_singleton, pow_zero, div_one, one_mul, hF_eq]
      exact congrArg Gfn (Subsingleton.elim _ _)
  | succ k ih =>
      intro F hF Gfn hF_eq
      have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => (ηG : Measure I)) 0
      have hcons_cont : Continuous (fun p : I × (Fin k → I) =>
          (Fin.cons p.1 p.2 : Fin (k + 1) → I)) := by
        refine continuous_pi fun i => ?_
        refine Fin.cases ?_ ?_ i
        · exact continuous_fst
        · intro j
          have h : (fun p : I × (Fin k → I) => (Fin.cons p.1 p.2 : Fin (k + 1) → I) j.succ) =
              fun p => p.2 j := funext fun _ => Fin.cons_succ _ _ _
          rw [h]
          exact (continuous_apply j).comp continuous_snd
      have hcomp_eq : ∀ q : Fin (k + 1) → I,
          F (Fin.cons ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => I) 0 q).1)
            ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => I) 0 q).2)) =
          F q := fun q => by
        congr 1; funext i
        refine Fin.cases ?_ ?_ i
        · rfl
        · intro j; simp [MeasurableEquiv.piFinSuccAbove, Fin.tail]
      have hFprod_int : Integrable (fun p : I × (Fin k → I) => F (Fin.cons p.1 p.2))
          ((ηG : Measure I).prod (Measure.pi fun _ : Fin k => (ηG : Measure I))) :=
        (hF.comp hcons_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hsplit :
          ∫ q : Fin (k + 1) → I, F q ∂(Measure.pi fun _ : Fin (k + 1) => (ηG : Measure I)) =
          ∫ x : I, (∫ r : Fin k → I, F (Fin.cons x r)
            ∂(Measure.pi fun _ : Fin k => (ηG : Measure I))) ∂(ηG : Measure I) := by
        have h1 := hmp.integral_comp' (g := fun p : I × (Fin k → I) => F (Fin.cons p.1 p.2))
        exact (integral_congr_ae (ae_of_all _ fun q => (hcomp_eq q).symm)).trans
          (h1.trans (integral_prod _ hFprod_int))
      rw [hsplit]
      -- Evaluate inner `k`-fold integral by induction hypothesis.
      have hinner : ∀ x : I,
          (∫ r : Fin k → I, F (Fin.cons x r) ∂(Measure.pi fun _ : Fin k => (ηG : Measure I))) =
          hcMsgProdAvg k d G lam (fun r => Gfn (Fin.cons x.1 r)) := fun x => by
        refine ih (F := fun r : Fin k → I => F (Fin.cons x r))
          (hF.comp (hcons_cont.comp (continuous_const.prodMk continuous_id)))
          (Gfn := fun r : Fin k → ℝ => Gfn (Fin.cons x.1 r)) fun r => ?_
        rw [hF_eq]; congr 1; funext i
        refine Fin.cases rfl (fun _ => rfl) i
      simp_rw [hinner]
      -- Evaluate outer `1`-fold integral using `integral_hcEmpiricalMsgMeasure`.
      have houter_cont : Continuous (fun x : I =>
          hcMsgProdAvg k d G lam (fun r => Gfn (Fin.cons x.1 r))) := by
        have heq_f : ∀ x : I, hcMsgProdAvg k d G lam (fun r => Gfn (Fin.cons x.1 r)) =
            (1 / (((d : ℝ) * (n : ℝ)) ^ k)) *
              ∑ e ∈ Fintype.piFinset (fun _ : Fin k => dirEdges G),
                F (Fin.cons x (fun j => hcDirEdgeMsg hd hlam hG (e j))) := fun x => by
          dsimp only [hcMsgProdAvg]
          refine congrArg _ (Finset.sum_congr rfl fun e he => ?_)
          rw [hF_eq]; congr 1; funext i
          refine Fin.cases rfl (fun j => ?_) i
          exact (hcDirEdgeMsg_val_of_mem hd hlam hG (Fintype.mem_piFinset.mp he j)).symm
        simp_rw [heq_f]
        refine continuous_const.mul ?_
        have hsum_cont : ∀ (s : Finset (Fin k → Fin n × Fin n)),
            Continuous (fun x : I => ∑ e ∈ s,
              F (Fin.cons x (fun j => hcDirEdgeMsg hd hlam hG (e j)))) := fun s => by
          classical
          induction s using Finset.induction_on with
          | empty => simpa using (continuous_const : Continuous fun _ : I => (0 : ℝ))
          | insert e s hes ihs =>
              simp_rw [Finset.sum_insert hes]
              exact (hF.comp (hcons_cont.comp (continuous_id.prodMk continuous_const))).add ihs
        exact hsum_cont _
      rw [integral_hcEmpiricalMsgMeasure hd hn hlam hG houter_cont
        (h := fun x : ℝ => hcMsgProdAvg k d G lam (fun r => Gfn (Fin.cons x r))) (fun _ => rfl)]
      -- Combine the nested sums over `dirEdges G × piFinset k` into `piFinset (k + 1)`.
      dsimp only [hcMsgAvg, hcMsgProdAvg]
      rw [← Finset.mul_sum, ← mul_assoc, one_div_mul_one_div, ← pow_succ']
      refine congrArg _ ?_
      rw [← Finset.sum_product']
      refine Finset.sum_nbij (fun pe => Fin.cons pe.1 pe.2)
        (fun pe hpe => by
          rcases Finset.mem_product.mp hpe with ⟨hp, he⟩
          exact Fintype.mem_piFinset.mpr fun i =>
            Fin.cases hp (fun j => Fintype.mem_piFinset.mp he j) i)
        (fun pe₁ _ pe₂ _ h => Prod.ext (by simpa using congrFun h 0)
          (funext fun j => by simpa using congrFun h j.succ))
        (fun e he => ⟨(e 0, fun j => e j.succ),
          Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mp he 0,
            Fintype.mem_piFinset.mpr fun j => Fintype.mem_piFinset.mp he j.succ⟩,
          funext fun i => Fin.cases rfl (fun _ => rfl) i⟩)
        (fun pe _ => congrArg Gfn (funext fun i => Fin.cases rfl (fun _ => rfl) i))

/-- Identification of `hcIncrementFunc d α η_G` with the empirical cavity increment expression
appearing in `hc_cavity_increment_empirical`. -/
private lemma hcIncrementFunc_empirical_eq {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2) {G : SimpleGraph (Fin n)} (hG : G ∈ regGraphs d n) :
    let lam := (hardcoreFugacity d (α : ℂ)).re
    hcIncrementFunc d α (hcEmpiricalMsgMeasure hd hn (hcFug_re_eq hα hα2).2 hG) =
      (2 - (d : ℝ)) *
          hcMsgProdAvg d d G lam (fun q => Real.log (1 + lam * ∏ i : Fin d, (1 - q i))) -
        (d : ℝ) * hcMsgAvg d G lam (fun q => Real.log (1 - q)) := by
  intro lam
  have hlam : 0 < lam := (hcFug_re_eq hα hα2).2
  dsimp only [hcIncrementFunc, ProbabilityMeasure.toMeasure_pi]
  rw [integral_pi_hcEmpiricalMsgMeasure hd hn hlam hG d
      (F := fun q : Fin d → hcMsgInterval d lam =>
        Real.log (hardcoreBPVertex d α (fun i => (q i).1)))
      (hcLogBPVertexCM d α hα hα2).continuous
      (Gfn := fun q => Real.log (1 + lam * ∏ i : Fin d, (1 - q i))) (fun _ => rfl),
    integral_hcEmpiricalMsgMeasure hd hn hlam hG
      (φ := fun x : hcMsgInterval d lam => Real.log (1 - x.1))
      (hcLogOneSubCM d lam hlam).continuous
      (h := fun q => Real.log (1 - q)) (fun _ => rfl)]

/-- Identification of the `k`-th moment difference of `η_G` vs `T η_G` with the empirical BP
fixed-point residual in `hc_cavity_bp_fixed_point_L2`. -/
private lemma hcMomentDiff_empirical_eq {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {lam : ℝ} (hlam : 0 < lam) {G : SimpleGraph (Fin n)} (hG : G ∈ regGraphs d n) (k : ℕ) :
    let ηG := hcEmpiricalMsgMeasure hd hn hlam hG
    (∫ x : hcMsgInterval d lam, (x : ℝ) ^ k ∂(ηG : Measure _) -
      ∫ x : hcMsgInterval d lam, (x : ℝ) ^ k
        ∂(hcBPTransform d lam hd hlam ηG : Measure _)) =
    hcMsgAvg d G lam (fun x => x ^ k) -
      hcMsgProdAvg (d - 1) d G lam (fun q => (hcBPMap d lam q) ^ k) := by
  intro ηG
  have h1 : ∫ x : hcMsgInterval d lam, (x : ℝ) ^ k ∂(ηG : Measure _) =
      hcMsgAvg d G lam (fun x => x ^ k) :=
    integral_hcEmpiricalMsgMeasure hd hn hlam hG
      (φ := fun x : hcMsgInterval d lam => (x : ℝ) ^ k) (by fun_prop) (fun _ => rfl)
  have h2 : ∫ x : hcMsgInterval d lam, (x : ℝ) ^ k
        ∂(hcBPTransform d lam hd hlam ηG : Measure _) =
      hcMsgProdAvg (d - 1) d G lam (fun q => (hcBPMap d lam q) ^ k) := by
    rw [hcBPTransform, ProbabilityMeasure.toMeasure_map,
      integral_map (f := fun x : hcMsgInterval d lam => (x : ℝ) ^ k)
        (continuous_hcBPSub hd hlam).measurable.aemeasurable
        (by fun_prop : Continuous fun x : hcMsgInterval d lam => (x : ℝ) ^ k).aestronglyMeasurable,
      ProbabilityMeasure.toMeasure_pi]
    exact integral_pi_hcEmpiricalMsgMeasure hd hn hlam hG (d - 1)
      (F := fun q : Fin (d - 1) → hcMsgInterval d lam => (hcBPSub d lam hd hlam q).1 ^ k)
      (by exact (continuous_subtype_val.comp (continuous_hcBPSub hd hlam)).pow k)
      (Gfn := fun q => (hcBPMap d lam q) ^ k) (fun _ => rfl)
  rw [h1, h2]

end EmpiricalMsgMeasure

/-! ### 2. Lemma 4.6 (RS Cavity Lower Bound) and Lemma 4.5 (Fractional Upper Bound) -/

section MainBounds

/-- Elementary `k`-Lipschitz bound for `x ↦ x ^ k` on `[0, 1]`. -/
private lemma abs_pow_sub_pow_le {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : ∀ k : ℕ, |x ^ k - y ^ k| ≤ (k : ℝ) * |x - y| := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      have hrew : x ^ (k + 1) - y ^ (k + 1) = x ^ k * (x - y) + (x ^ k - y ^ k) * y := by ring
      have hxk : |x ^ k| ≤ 1 := by
        rw [abs_of_nonneg (pow_nonneg hx0 k)]
        exact pow_le_one₀ hx0 hx1
      have hy_abs : |y| ≤ 1 := by rw [abs_of_nonneg hy0]; exact hy1
      calc |x ^ (k + 1) - y ^ (k + 1)|
          = |x ^ k * (x - y) + (x ^ k - y ^ k) * y| := by rw [hrew]
        _ ≤ |x ^ k * (x - y)| + |(x ^ k - y ^ k) * y| := abs_add_le _ _
        _ = |x ^ k| * |x - y| + |x ^ k - y ^ k| * |y| := by rw [abs_mul, abs_mul]
        _ ≤ 1 * |x - y| + ((k : ℝ) * |x - y|) * 1 :=
            add_le_add (mul_le_mul_of_nonneg_right hxk (abs_nonneg _))
              (mul_le_mul ih hy_abs (abs_nonneg _) (by positivity))
        _ = ((k + 1 : ℕ) : ℝ) * |x - y| := by push_cast; ring

/-- Finite sum of sequences tending to `0` tends to `0`. -/
private lemma tendsto_finset_sum_zero {α : Type*} {l : Filter α} {N : ℕ}
    {f : ℕ → α → ℝ} (hf : ∀ k ∈ Finset.range N, Tendsto (f k) l (𝓝 0)) :
    Tendsto (fun n => ∑ k ∈ Finset.range N, f k n) l (𝓝 0) := by
  induction N with
  | zero => simp [tendsto_const_nhds]
  | succ N ih =>
      have h1 : Tendsto (fun n => ∑ k ∈ Finset.range N, f k n) l (𝓝 0) :=
        ih fun k hk => hf k (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))
      have h2 : Tendsto (f N) l (𝓝 0) := hf N (Finset.self_mem_range_succ N)
      simpa [Finset.sum_range_succ] using h1.add h2

/-- **Lemma 4.6 (`lem:hc-rs-cavity-lower`)**: under replica symmetry at `(d, α)`, the expected
free energy density is asymptotically bounded below by the BP fixed-point infimum `b_*`:
`∀ ε > 0, ∀ᶠ n in admissibleFilter d, b_* - ε ≤ (1 / n) * 𝔼[log Z_G(α)]`. -/
theorem hc_rs_cavity_lower {d : ℕ} (hd : 3 ≤ d) {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2)
    (hrs : IsReplicaSymmetric (hardcoreKernel d) d α) :
    ∀ ε > 0, ∀ᶠ (n : ℕ) in admissibleFilter d,
      hcBStar d α (by omega) hα hα2 - ε ≤
        (1 / (n : ℝ)) * ∫ G, Real.log (hardcoreZ d G (α : ℂ)).re ∂rrgMeasure d n := by
  let lam := (hardcoreFugacity d (α : ℂ)).re
  have hlam : 0 < lam := (hcFug_re_eq hα hα2).2
  let bStar := hcBStar d α (by omega) hα hα2
  let Fbar (n : ℕ) : ℝ := ∫ G, Real.log (hcZ G lam) ∂rrgMeasure d n
  -- Step 1: Two-vertex increment lower bound `2 * b_* - δ ≤ Fbar n - Fbar (n - 2)` eventually.
  have hinc_lower : ∀ δ > 0, ∀ᶠ (n : ℕ) in admissibleFilter d,
      2 * bStar - δ ≤ Fbar n - Fbar (n - 2) := by
    intro δ hδ
    obtain ⟨N, C, hC_pos, hcomp⟩ :=
      hcIncrementFunc_ge_bStar_sub_moments (d := d) (by omega) hα hα2 (ε := δ / 3) (by positivity)
    -- Each moment residual `∫ (m_k(η_G) - m_k(T η_G))² → 0` by Fact 4.10.
    have hmom_lim : ∀ k ∈ Finset.range N,
        Tendsto (fun n : ℕ => ∫ G, (hcMsgAvg d G lam (fun x => x ^ k) -
          hcMsgProdAvg (d - 1) d G lam (fun q => (hcBPMap d lam q) ^ k)) ^ 2 ∂rrgMeasure d n)
          (admissibleFilter d) (𝓝 0) := fun k _ => by
      refine hc_cavity_bp_fixed_point_L2 hd hα hα2 hrs (M := 1) (L := (k : ℝ))
        zero_le_one (Nat.cast_nonneg k) ?_ ?_
      · intro x hx
        have hb := hcMsgInterval_bounds hlam hx
        have hx1 : x ≤ 1 := hb.2.1.trans ((div_le_one (by linarith)).mpr (by linarith))
        rw [abs_of_nonneg (pow_nonneg hb.1.le k)]
        exact pow_le_one₀ hb.1.le hx1
      · intro x hx y hy
        have hbx := hcMsgInterval_bounds hlam hx
        have hby := hcMsgInterval_bounds hlam hy
        have hx1 : x ≤ 1 := hbx.2.1.trans ((div_le_one (by linarith)).mpr (by linarith))
        have hy1 : y ≤ 1 := hby.2.1.trans ((div_le_one (by linarith)).mpr (by linarith))
        exact abs_pow_sub_pow_le hbx.1.le hx1 hby.1.le hy1 k
    have hpen_lim : Tendsto (fun n : ℕ =>
        C * ∑ k ∈ Finset.range N, ∫ G, (hcMsgAvg d G lam (fun x => x ^ k) -
          hcMsgProdAvg (d - 1) d G lam (fun q => (hcBPMap d lam q) ^ k)) ^ 2 ∂rrgMeasure d n)
        (admissibleFilter d) (𝓝 0) := by
      simpa using (tendsto_finset_sum_zero hmom_lim).const_mul C
    have hpen_ev : ∀ᶠ n : ℕ in admissibleFilter d,
        C * ∑ k ∈ Finset.range N, ∫ G, (hcMsgAvg d G lam (fun x => x ^ k) -
          hcMsgProdAvg (d - 1) d G lam (fun q => (hcBPMap d lam q) ^ k)) ^ 2 ∂rrgMeasure d n ≤
          δ / 3 := by
      filter_upwards [(Metric.tendsto_nhds.mp hpen_lim) (δ / 3) (by positivity)] with n hn
      rw [Real.dist_eq, sub_zero] at hn
      exact (le_abs_self _).trans hn.le
    have hemp_ev : ∀ᶠ n : ℕ in admissibleFilter d,
        |(Fbar n - Fbar (n - 2)) - ∫ G, ((2 - (d : ℝ)) *
            hcMsgProdAvg d d G lam (fun q => Real.log (1 + lam * ∏ i : Fin d, (1 - q i))) -
          (d : ℝ) * hcMsgAvg d G lam (fun q => Real.log (1 - q))) ∂rrgMeasure d n| ≤ δ / 3 := by
      filter_upwards [(Metric.tendsto_nhds.mp (hc_cavity_increment_empirical hd hα hα2 hrs))
        (δ / 3) (by positivity)] with n hn
      rw [Real.dist_eq, sub_zero] at hn
      exact hn.le
    have hge1_ev : ∀ᶠ n : ℕ in admissibleFilter d, 1 ≤ n :=
      Filter.Eventually.filter_mono inf_le_left (Filter.eventually_ge_atTop 1)
    filter_upwards [eventually_regGraphs_nonempty hd, hge1_ev, hpen_ev, hemp_ev]
      with n hne hn1 hpen hemp
    -- Integrate the pointwise compactness bound over `regGraphs d n`.
    have hcard_pos : (0 : ℝ) < ((regGraphs d n).card : ℝ) := Nat.cast_pos.mpr hne.card_pos
    have hpt_avg : 2 * bStar - δ / 3 -
        C * ∑ k ∈ Finset.range N, ∫ G, (hcMsgAvg d G lam (fun x => x ^ k) -
          hcMsgProdAvg (d - 1) d G lam (fun q => (hcBPMap d lam q) ^ k)) ^ 2 ∂rrgMeasure d n ≤
        ∫ G, ((2 - (d : ℝ)) *
            hcMsgProdAvg d d G lam (fun q => Real.log (1 + lam * ∏ i : Fin d, (1 - q i))) -
          (d : ℝ) * hcMsgAvg d G lam (fun q => Real.log (1 - q))) ∂rrgMeasure d n := by
      simp_rw [integral_rrgMeasure_eq_avg hne]
      have hconst_avg : 2 * bStar - δ / 3 =
          (1 / ((regGraphs d n).card : ℝ)) * ∑ _G ∈ regGraphs d n, (2 * bStar - δ / 3) := by
        rw [Finset.sum_const, nsmul_eq_mul, one_div, inv_mul_cancel_left₀ hcard_pos.ne']
      have hpen_avg : C * ∑ k ∈ Finset.range N, (1 / ((regGraphs d n).card : ℝ)) *
            ∑ G ∈ regGraphs d n, (hcMsgAvg d G lam (fun x => x ^ k) -
              hcMsgProdAvg (d - 1) d G lam (fun q => (hcBPMap d lam q) ^ k)) ^ 2 =
          (1 / ((regGraphs d n).card : ℝ)) * ∑ G ∈ regGraphs d n,
            C * ∑ k ∈ Finset.range N, (hcMsgAvg d G lam (fun x => x ^ k) -
              hcMsgProdAvg (d - 1) d G lam (fun q => (hcBPMap d lam q) ^ k)) ^ 2 := by
        rw [Finset.mul_sum]
        simp_rw [mul_left_comm C (1 / ((regGraphs d n).card : ℝ))]
        rw [← Finset.mul_sum]
        refine congrArg _ ?_
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
      rw [hconst_avg, hpen_avg, ← mul_sub, ← Finset.sum_sub_distrib]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun G hG => ?_) (by positivity)
      have hG_bd := hcomp (hcEmpiricalMsgMeasure (by omega) hn1 hlam hG)
      rw [hcIncrementFunc_empirical_eq (by omega) hn1 hα hα2 hG] at hG_bd
      have hmom_eq : ∀ k ∈ Finset.range N,
          (∫ x : hcMsgInterval d lam, (x : ℝ) ^ k
              ∂(hcEmpiricalMsgMeasure (by omega) hn1 hlam hG : Measure _) -
            ∫ x : hcMsgInterval d lam, (x : ℝ) ^ k
              ∂(hcBPTransform d lam (by omega) hlam
                (hcEmpiricalMsgMeasure (by omega) hn1 hlam hG) : Measure _)) ^ 2 =
          (hcMsgAvg d G lam (fun x => x ^ k) -
            hcMsgProdAvg (d - 1) d G lam (fun q => (hcBPMap d lam q) ^ k)) ^ 2 := fun k _ => by
        rw [hcMomentDiff_empirical_eq (by omega) hn1 hlam hG k]
      rwa [Finset.sum_congr rfl hmom_eq] at hG_bd
    have hemp_lo := (abs_le.mp hemp).1
    linarith
  -- Step 2: Telescope `Fbar n - Fbar (n - 2) ≥ 2 * b_* - ε` in steps of 2.
  intro ε hε
  have hinc_ev := hinc_lower ε hε
  rw [admissibleFilter, Filter.eventually_inf_principal] at hinc_ev
  rcases Filter.eventually_atTop.mp hinc_ev with ⟨N₁, hN₁⟩
  let N₀ : ℕ := max N₁ (d + 3)
  have hstep : ∀ m : ℕ, N₀ ≤ m → AdmissibleN d m → 2 * bStar - ε ≤ Fbar m - Fbar (m - 2) :=
    fun m hm hadm => hN₁ m (le_trans (le_max_left _ _) hm) hadm
  -- Find threshold `N₂` so boundary error `((N₀ + 1) * |b_* - ε / 2|) / n ≤ ε / 2`.
  obtain ⟨M, hM⟩ := exists_nat_gt (((N₀ : ℝ) + 1) * |bStar - ε / 2| / (ε / 2))
  let N₂ : ℕ := max (N₀ + 2) (max M 1)
  rw [admissibleFilter, Filter.eventually_inf_principal, Filter.eventually_atTop]
  refine ⟨N₂, fun n hn hadm => ?_⟩
  have hZ_eq : ∫ G, Real.log (hardcoreZ d G (α : ℂ)).re ∂rrgMeasure d n = Fbar n := by
    dsimp only [Fbar]
    refine integral_congr_ae (ae_of_all _ fun G => ?_)
    dsimp only [lam]
    rw [hcZ_eq_hardcoreZ_re G hα hα2]
  rw [hZ_eq]
  -- Write `n = n₀ + 2 * k` with `n₀ ∈ {N₀, N₀ + 1}` matching the parity of `n`.
  let n₀ : ℕ := if (n - N₀) % 2 = 0 then N₀ else N₀ + 1
  let k : ℕ := (n - n₀) / 2
  have hn_ge : N₀ + 2 ≤ n := le_trans (le_max_left _ _) hn
  have hn0_bounds : N₀ ≤ n₀ ∧ n₀ ≤ N₀ + 1 := by
    dsimp only [n₀]; split_ifs <;> omega
  have hn_decomp : n = n₀ + 2 * k := by
    dsimp only [n₀, k]; split_ifs <;> omega
  have hadm_base : AdmissibleN d n₀ := by
    refine ⟨hd, by have : d + 3 ≤ N₀ := le_max_right _ _; omega, ?_⟩
    rcases hadm.2.2 with ⟨r, hr⟩
    have hmul : d * n = d * n₀ + 2 * (d * k) := by rw [hn_decomp]; ring
    refine ⟨r - d * k, ?_⟩
    omega
  have htele : ∀ j : ℕ, (j : ℝ) * (2 * bStar - ε) ≤ Fbar (n₀ + 2 * j) - Fbar n₀ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
        have hm_ge : N₀ ≤ n₀ + 2 * (j + 1) := by omega
        have hm_adm : AdmissibleN d (n₀ + 2 * (j + 1)) := by
          refine ⟨hd, by have : d + 3 ≤ N₀ := le_max_right _ _; omega, ?_⟩
          rcases hadm_base.2.2 with ⟨r, hr⟩
          refine ⟨r + d * (j + 1), ?_⟩
          linarith
        have hs := hstep (n₀ + 2 * (j + 1)) hm_ge hm_adm
        have hsub : n₀ + 2 * (j + 1) - 2 = n₀ + 2 * j := by omega
        rw [hsub] at hs
        push_cast
        linarith
  have hF0_nn : 0 ≤ Fbar n₀ :=
    integral_nonneg fun G => Real.log_nonneg (hcZ_ge_one G hlam.le)
  have hFn_lo : (k : ℝ) * (2 * bStar - ε) ≤ Fbar n := by
    have ht := htele k
    rw [← hn_decomp] at ht
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    exact Nat.cast_pos.mpr this
  have hk_real : (k : ℝ) * (2 * bStar - ε) =
      (n : ℝ) * (bStar - ε / 2) - (n₀ : ℝ) * (bStar - ε / 2) := by
    have hkn : (n : ℝ) = (n₀ : ℝ) + 2 * (k : ℝ) := by exact_mod_cast hn_decomp
    rw [hkn]; ring
  have hbd_err : (n₀ : ℝ) * |bStar - ε / 2| / (n : ℝ) ≤ ε / 2 := by
    have hM_le : (M : ℝ) ≤ (n : ℝ) :=
      Nat.cast_le.mpr (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
    have hn0_le : (n₀ : ℝ) ≤ (N₀ : ℝ) + 1 := by exact_mod_cast hn0_bounds.2
    rw [div_le_iff₀ hn_pos]
    have hM' : ((N₀ : ℝ) + 1) * |bStar - ε / 2| < (ε / 2) * (M : ℝ) := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < ε / 2)).mp hM
      linarith
    have hle1 : (n₀ : ℝ) * |bStar - ε / 2| ≤ ((N₀ : ℝ) + 1) * |bStar - ε / 2| :=
      mul_le_mul_of_nonneg_right hn0_le (abs_nonneg _)
    have hle2 : (ε / 2) * (M : ℝ) ≤ (ε / 2) * (n : ℝ) :=
      mul_le_mul_of_nonneg_left hM_le (by positivity)
    linarith
  have hdiv : ((n : ℝ) * (bStar - ε / 2) - (n₀ : ℝ) * (bStar - ε / 2)) / (n : ℝ) =
      bStar - ε / 2 - (n₀ : ℝ) * (bStar - ε / 2) / (n : ℝ) := by
    field_simp [hn_pos.ne']
  have hdiv_le : bStar - ε ≤ (1 / (n : ℝ)) * ((k : ℝ) * (2 * bStar - ε)) := by
    rw [one_div_mul_eq_div, hk_real, hdiv]
    have hle_abs : (n₀ : ℝ) * (bStar - ε / 2) / (n : ℝ) ≤
        (n₀ : ℝ) * |bStar - ε / 2| / (n : ℝ) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg n₀)) hn_pos.le
    linarith
  exact hdiv_le.trans (mul_le_mul_of_nonneg_left hFn_lo (by positivity))

/-- **Lemma 4.5 (`lem:hc-fractional-upper-bstar`)**: under the Lelarge–Oulamara fractional-moment
upper bound `LelargeOulamara2018Hyp`, the expected free energy density is asymptotically bounded
above by the BP fixed-point infimum `b_*`:
`∀ ε > 0, ∀ᶠ n in admissibleFilter d, (1 / n) * 𝔼[log Z_G(α)] ≤ b_* + ε`. -/
theorem hc_fractional_upper_bStar (hLO : LelargeOulamara2018Hyp)
    {d : ℕ} (hd : 3 ≤ d) {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2) :
    ∀ ε > 0, ∀ᶠ (n : ℕ) in admissibleFilter d,
      (1 / (n : ℝ)) * ∫ G, Real.log (hardcoreZ d G (α : ℂ)).re ∂rrgMeasure d n ≤
        hcBStar d α (by omega) hα hα2 + ε := by
  have hlam : 0 < (hardcoreFugacity d (α : ℂ)).re := (hcFug_re_eq hα hα2).2
  obtain ⟨⟨η, _, hη_eq⟩, _⟩ := hcBStar_attained (d := d) (by omega) hα hα2
  intro ε hε
  have hlim := (hardcoreFracFunctional_zero_right hα hα2 η).1
  rw [hη_eq] at hlim
  have hlt_eps : hcBStar d α (by omega) hα hα2 < hcBStar d α (by omega) hα hα2 + ε / 2 := by
    linarith
  have hev1 : ∀ᶠ m : ℝ in 𝓝[>] 0,
      hardcoreFracFunctional d α m (hcMsgToReal η) <
        hcBStar d α (by omega) hα hα2 + ε / 2 :=
    hlim.eventually (gt_mem_nhds hlt_eps)
  have hev2 : ∀ᶠ m : ℝ in 𝓝[>] 0, m ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨m, hm_lt, hm_Ioo⟩ := (hev1.and hev2).exists
  have hup := hLO d hd α hα hα2 (hcMsgToReal η)
    (hcMsgToReal_isCompactlySupportedInUnitHalfOpen hlam η) m hm_Ioo.1 hm_Ioo.2 (ε / 2)
    (by positivity)
  filter_upwards [hup] with n hn
  linarith

end MainBounds

/-! ### 3. Lemma 4.11: Pointwise Replica Symmetry Implies Thermodynamic RS -/

section PointwiseRSFreeEnergy

/-- Under `LelargeOulamara2018Hyp` and `IsReplicaSymmetric (hardcoreKernel d) d α`, the BP
fixed-point infimum `b_*` equals the Bethe free energy `(hardcorePhi d α).re`. -/
theorem hcBStar_eq_hardcorePhi_re (hLO : LelargeOulamara2018Hyp)
    {d : ℕ} (hd : 3 ≤ d) {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2)
    (hrs : IsReplicaSymmetric (hardcoreKernel d) d α) :
    hcBStar d α (by omega) hα hα2 = (hardcorePhi d (α : ℂ)).re := by
  have hlam : 0 < (hardcoreFugacity d (α : ℂ)).re := (hcFug_re_eq hα hα2).2
  obtain ⟨⟨η, hη_fp, hη_eq⟩, _⟩ := hcBStar_attained (d := d) (by omega) hα hα2
  have hdirac : ∃ q, η = hcDiracMsg q := by
    by_contra hnd
    obtain ⟨m, hm0, hm1, hm_lt⟩ := hc_nonDirac_exists_frac_lt hd hα hα2 hη_fp hnd
    rw [hη_eq] at hm_lt
    let δ : ℝ := (hcBStar d α (by omega) hα hα2 -
      hardcoreFracFunctional d α m (hcMsgToReal η)) / 3
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    have hlo := hc_rs_cavity_lower hd hα hα2 hrs δ hδ
    have hhi := hLO d hd α hα hα2 (hcMsgToReal η)
      (hcMsgToReal_isCompactlySupportedInUnitHalfOpen hlam η) m hm0 hm1 δ hδ
    have : (admissibleFilter d).NeBot := neBot_admissibleFilter hd
    obtain ⟨n, hlo_n, hhi_n⟩ := (hlo.and hhi).exists
    dsimp only [δ] at hlo_n hhi_n
    linarith
  rcases hdirac with ⟨q, rfl⟩
  rw [← hη_eq]
  exact (hcDirac_fixed_point_unique (by omega) hα hα2 hη_fp).2

/-- **Lemma 4.11 (`lem:hc-pointwise-rs-free-energy`)**: under the Lelarge–Oulamara fractional
upper bound `LelargeOulamara2018Hyp`, pointwise replica symmetry at `(d, α)` implies
thermodynamic replica symmetry (`n⁻¹ log Z_G(α) →_p φ_hc(α)` in probability). -/
theorem hardcore_pointwise_rs_free_energy (hLO : LelargeOulamara2018Hyp)
    {d : ℕ} (hd : 3 ≤ d) {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2)
    (hrs : IsReplicaSymmetric (hardcoreKernel d) d α) :
    IsThermoRS (hardcoreKernel d) d α := by
  have hbStar_eq := hcBStar_eq_hardcorePhi_re hLO hd hα hα2 hrs
  refine isThermoRS_of_mean_log_hcZ_tendsto hd hα hα2 ?_
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlo := hc_rs_cavity_lower hd hα hα2 hrs (ε / 2) (by positivity)
  have hhi := hc_fractional_upper_bStar hLO hd hα hα2 (ε / 2) (by positivity)
  filter_upwards [hlo, hhi] with n hlo_n hhi_n
  rw [hbStar_eq] at hlo_n hhi_n
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

end PointwiseRSFreeEnergy

end Papers.arxiv_2610_40510
