module
/- Source paper attribution: Formalization of: Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold",
arXiv:2610.40510v2, https://arxiv.org/abs/2610.40510 (author-contributed under the Google CLA and
Apache-2.0). -/

public import Papers.arxiv_2610_40510.SpinModels
public import Papers.arxiv_2610_40510.HardcoreFiniteGraph
public import Papers.arxiv_2610_40510.PottsColoringVariational
public import Papers.arxiv_2610_40510.VariationalConditions
public import Papers.arxiv_2610_40510.ThresholdAsymptotics
public import Papers.arxiv_2610_40510.VariationalBridges
public import Papers.arxiv_2610_40510.PottsVariationalBridges
public import Papers.arxiv_2610_40510.HardcoreCavity
public import Papers.arxiv_2610_40510.PottsCavity
public import Papers.arxiv_2610_40510.SharpnessZeroFree
public import Papers.arxiv_2610_40510.HardColoringSwitch

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Cyclic Phase-Transition Assembly for Hardcore, Potts, Ising, and Proper Colorings

Prepares the complete phase-transition assembly for **Theorems 4.1, 4.2, 4.3**, **Theorem 1.8**,
and **Remark 4.4** of Chen–Wang–Zhang,
*Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold*
(arXiv:2610.40510v2), parameterized solely by the variational-to-geometric converse arrows (and the
hard-coloring geometric-to-thermodynamic arrow) so that the top-level `PhaseTransitions.lean`
discharges them in a short final glue step:

1. Unconditional verification of all three replica-symmetry notions (and the quenched free-energy
   limit) at the trivial Potts endpoint `β = 1`, together with the `IsColorableWHP` bridge;
2. **Theorem 4.1 & Remark 4.4** (`hardcore_three_characterizations_of_converse`,
   `hardcore_three_characterizations_with_asymptotic_of_converse`);
3. **Theorem 4.2 & Remark 4.4** (`potts_three_characterizations_of_converse`,
   `ising_three_characterizations_of_converse`);
4. **Theorem 4.3** (`coloring_three_characterizations_of_arrows`,
   `coloring_three_characterizations_with_asymptotic_of_arrows`);
5. **Theorem 1.8** (`charting_replica_symmetric_phase_of_arrows`).
-/

public section

namespace Papers.arxiv_2610_40510

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators Finset

/-! ### 1. Trivial Potts Endpoint `β = 1` & Colorability Measure Bridge -/

section PottsEndpointAndColorability

/-- At `β = 1`, the Potts partition function on any graph `G` equals `q^|V|`. -/
theorem pottsPartitionFn_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (q : ℕ) :
    pottsPartitionFn G q 1 = (q : ℂ) ^ Fintype.card V := by
  simp [pottsPartitionFn]

/-- At `β = 1` (`q ≥ 1`), the Potts Bethe free energy equals `log q`. -/
theorem pottsPhi_one (d : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    pottsPhi d q 1 = Complex.log (q : ℂ) ∧ (pottsPhi d q 1).re = Real.log (q : ℝ) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hphi : pottsPhi d q 1 = Complex.log (q : ℂ) := by
    simp [pottsPhi]
  refine ⟨hphi, ?_⟩
  rw [hphi, ← Complex.ofReal_natCast, ← Complex.ofReal_log hq_pos.le, Complex.ofReal_re]

/-- At `β = 1` (`q ≥ 1`), the normalized Potts kernel entry `M(1)` is identically `1`. -/
private lemma pottsKernel_M_one (d : ℕ) {q : ℕ} (hq : 1 ≤ q) (a b : Fin q) :
    (pottsKernel d q).M 1 a b = 1 := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hβ : (q : ℂ) - 1 + 1 ≠ 0 := by rw [sub_add_cancel]; exact hq0
  rw [pottsKernel_M d hq hβ a b, sub_add_cancel]
  split_ifs <;> simp [div_self hq0]

/-- At `β = 1` (`q ≥ 1`), the normalized Potts configuration weight is `(1 / q)^|V|` and
`normPartitionFn = 1` on every graph `G`. -/
private lemma normConfigWeight_and_normPartitionFn_potts_one {V : Type*} [Fintype V]
    [DecidableEq V] (d : ℕ) {q : ℕ} (hq : 1 ≤ q) (G : SimpleGraph V) :
    (∀ σ : V → Fin q, normConfigWeight (pottsKernel d q) G 1 σ = (1 / (q : ℂ)) ^ Fintype.card V) ∧
      normPartitionFn (pottsKernel d q) G 1 = 1 := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hβ : (q : ℂ) - 1 + 1 ≠ 0 := by rw [sub_add_cancel]; exact hq0
  have hw : ∀ σ : V → Fin q,
      normConfigWeight (pottsKernel d q) G 1 σ = (1 / (q : ℂ)) ^ Fintype.card V := fun σ => by
    classical
    unfold normConfigWeight
    have hprod1 : (∏ v : V, (pottsKernel d q).π 1 (σ v)) = (1 / (q : ℂ)) ^ Fintype.card V := by
      simp [pottsKernel_π d hq hβ]
    have hprod2 : (∏ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v => (pottsKernel d q).M 1 (σ u) (σ v),
          fun _ _ => (pottsKernel d q).M_symm 1 _ _⟩ e) = 1 :=
      Finset.prod_eq_one fun e _ => by
        induction e using Sym2.ind with
        | _ u v => exact pottsKernel_M_one d hq (σ u) (σ v)
    rw [hprod1, hprod2, mul_one]
  refine ⟨hw, ?_⟩
  unfold normPartitionFn
  simp_rw [hw]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, one_div, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hq0)]

/-- At `β = 1` (`q ≥ 1`), the Potts Gibbs distribution on any graph `G` is the uniform product
measure `σ ↦ 1 / q^|V|`. -/
theorem gibbsProb_potts_one {V : Type*} [Fintype V] [DecidableEq V] (d : ℕ) {q : ℕ} (hq : 1 ≤ q)
    (G : SimpleGraph V) (σ : V → Fin q) :
    gibbsProb (pottsKernel d q) G 1 σ = 1 / ((q : ℝ) ^ Fintype.card V) := by
  obtain ⟨hw, hZ⟩ := normConfigWeight_and_normPartitionFn_potts_one d hq G
  unfold gibbsProb
  have hZ1 : (normPartitionFn (pottsKernel d q) G ((1 : ℝ) : ℂ)).re = 1 := by
    rw [Complex.ofReal_one, hZ, Complex.one_re]
  have hw1 : (normConfigWeight (pottsKernel d q) G ((1 : ℝ) : ℂ) σ).re =
      1 / ((q : ℝ) ^ Fintype.card V) := by
    rw [Complex.ofReal_one, hw σ]
    have hC : (1 / (q : ℂ)) ^ Fintype.card V = (((1 / ((q : ℝ) ^ Fintype.card V) : ℝ)) : ℂ) := by
      push_cast; rw [one_div, one_div, inv_pow]
    rw [hC, Complex.ofReal_re]
  rw [hZ1]
  simp only [one_ne_zero, ↓reduceIte, hw1, div_one]

/-- Single-vertex marginal of the uniform product measure on `Fin n → Fin q` is `1 / q`. -/
private lemma marginal1_uniform {n q : ℕ} (hq : 1 ≤ q) (u : Fin n) (a : Fin q) :
    marginal1 (fun _ : Fin n → Fin q => 1 / ((q : ℝ) ^ n)) u a = 1 / (q : ℝ) := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : 1 ≤ n := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) u.isLt)
  let e : {σ : Fin n → Fin q // σ u = a} ≃ ({w : Fin n // w ≠ u} → Fin q) :=
    { toFun := fun σ w => σ.1 w.1
      invFun := fun τ => ⟨fun x => if hx : x = u then a else τ ⟨x, hx⟩, by simp⟩
      left_inv := fun ⟨σ, hσ⟩ => Subtype.ext (funext fun x => by
        by_cases hx : x = u
        · subst hx; simp [hσ]
        · simp [hx])
      right_inv := fun τ => funext fun ⟨x, hx⟩ => by simp [hx] }
  have hcard_sub : Fintype.card {w : Fin n // w ≠ u} = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  have hcard : #(Finset.univ.filter fun σ : Fin n → Fin q => σ u = a) = q ^ (n - 1) := by
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin,
      hcard_sub]
  unfold marginal1
  rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow]
  have hpow : (q : ℝ) ^ n = (q : ℝ) ^ (n - 1) * (q : ℝ) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
  rw [hpow]; field_simp [hq0, pow_ne_zero (n - 1) hq0]

/-- Two-vertex marginal of the uniform product measure on `Fin n → Fin q` at distinct vertices
`u ≠ v` is `1 / q²`. -/
private lemma marginal2_uniform {n q : ℕ} (hq : 1 ≤ q) {u v : Fin n} (huv : u ≠ v)
    (a b : Fin q) :
    marginal2 (fun _ : Fin n → Fin q => 1 / ((q : ℝ) ^ n)) u v a b = 1 / ((q : ℝ) ^ 2) := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn2 : 2 ≤ n := by
    have hcard_pair : ({u, v} : Finset (Fin n)).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp [huv]), Finset.card_singleton]
    exact hcard_pair ▸ (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  let e : {σ : Fin n → Fin q // σ u = a ∧ σ v = b} ≃ ({w : Fin n // w ≠ u ∧ w ≠ v} → Fin q) :=
    { toFun := fun σ w => σ.1 w.1
      invFun := fun τ => ⟨fun x => if h1 : x = u then a else if h2 : x = v then b else
          τ ⟨x, h1, h2⟩, ⟨by simp, by simp [huv.symm]⟩⟩
      left_inv := fun ⟨σ, h1, h2⟩ => Subtype.ext (funext fun x => by
        by_cases hx1 : x = u
        · subst hx1; simp [h1]
        · by_cases hx2 : x = v
          · subst hx2; simp [hx1, h2]
          · simp [hx1, hx2])
      right_inv := fun τ => funext fun ⟨x, hx1, hx2⟩ => by simp [hx1, hx2] }
  have hcard_sub : Fintype.card {w : Fin n // w ≠ u ∧ w ≠ v} = n - 2 := by
    have hset : Finset.univ.filter (fun w : Fin n => w ≠ u ∧ w ≠ v) =
        (Finset.univ.erase u).erase v := by
      ext w; simp [and_comm]
    rw [Fintype.card_subtype, hset, Finset.card_erase_of_mem (Finset.mem_erase.mpr
        ⟨huv.symm, Finset.mem_univ v⟩), Finset.card_erase_of_mem (Finset.mem_univ u),
      Finset.card_univ, Fintype.card_fin, Nat.sub_sub]
  have hcard : #(Finset.univ.filter fun σ : Fin n → Fin q => σ u = a ∧ σ v = b) = q ^ (n - 2) := by
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin,
      hcard_sub]
  unfold marginal2
  rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow]
  have hpow : (q : ℝ) ^ n = (q : ℝ) ^ (n - 2) * (q : ℝ) ^ 2 := by
    conv_lhs => rw [show n = (n - 2) + 2 by omega, pow_add]
  rw [hpow]; field_simp [hq0, pow_ne_zero (n - 2) hq0]

/-- **Trivial Potts endpoint `β = 1` (geometric RS)**: for all `d ≥ 3, q ≥ 2`, the Potts model at
`β = 1` has `𝒵_G(1) = 1` and identically zero pairwise TV correlation, so it is geometrically
replica symmetric. -/
theorem potts_isReplicaSymmetric_one {d q : ℕ} (hq : 2 ≤ q) :
    IsReplicaSymmetric (pottsKernel d q) d 1 := by
  have hzero : ∀ n : ℕ, avgPairTV (pottsKernel d q) d n 1 = 0 := fun n => by
    unfold avgPairTV
    have htv : ∀ (u v : Fin n), u < v → ∀ G : SimpleGraph (Fin n),
        pairCorrelationTV (gibbsProb (pottsKernel d q) G 1) u v = 0 := fun u v huv G => by
      have hgibbs : gibbsProb (pottsKernel d q) G 1 =
          fun _ : Fin n → Fin q => 1 / ((q : ℝ) ^ n) := funext fun σ => by
        simpa [Fintype.card_fin] using gibbsProb_potts_one d (by omega) G σ
      rw [hgibbs, pairCorrelationTV, tvDist]
      have hterm : ∀ p : Fin q × Fin q,
          |marginal2 (fun _ : Fin n → Fin q => 1 / ((q : ℝ) ^ n)) u v p.1 p.2 -
            marginal1 (fun _ : Fin n → Fin q => 1 / ((q : ℝ) ^ n)) u p.1 *
            marginal1 (fun _ : Fin n → Fin q => 1 / ((q : ℝ) ^ n)) v p.2| = 0 := fun p => by
        rw [marginal2_uniform (by omega) huv.ne, marginal1_uniform (by omega),
          marginal1_uniform (by omega)]
        rw [one_div_mul_one_div, ← sq, sub_self, abs_zero]
      simp_rw [hterm]
      simp
    have hsum : ∑ u : Fin n, ∑ v ∈ Finset.univ.filter (fun v : Fin n => u < v),
        ∫ G, pairCorrelationTV (gibbsProb (pottsKernel d q) G 1) u v ∂rrgMeasure d n = 0 :=
      Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v hv => by
        simp [htv u v (Finset.mem_filter.mp hv).2]
    rw [hsum, mul_zero]
  refine ⟨partitionFnPosWHP_of_eventually_forall _ 1 (Filter.Eventually.of_forall fun _ G => ?_),
    by simp_rw [hzero]; exact tendsto_const_nhds⟩
  rw [Complex.ofReal_one, (normConfigWeight_and_normPartitionFn_potts_one d (by omega) G).2,
    Complex.one_re]
  exact one_pos

/-- **Trivial Potts endpoint `β = 1` (thermodynamic RS)**: for all `d, q ≥ 2`, the canonical
Potts partition function at `β = 1` is identically `q^n`, giving `IsThermoRS` unconditionally. -/
theorem potts_isThermoRS_one {d q : ℕ} (hq : 2 ≤ q) :
    IsThermoRS (pottsKernel d q) d 1 := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hC1 : (pottsKernel d q).C 1 = (q : ℂ) := by
    simp only [BetheKernel.C, pottsKernel, (pottsPhi_one d (q := q) (by omega)).1]
    exact Complex.exp_log hq0
  have hcan : ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      (canonicalPartitionFn (pottsKernel d q) G ((1 : ℝ) : ℂ)).re = (q : ℝ) ^ n := fun n G => by
    rw [Complex.ofReal_one, canonicalPartitionFn, hC1,
      (normConfigWeight_and_normPartitionFn_potts_one d (by omega) G).2, mul_one, Fintype.card_fin]
    norm_cast
  intro ε hε
  refine tendsto_const_nhds.congr' ?_
  have hge1 : ∀ᶠ n : ℕ in admissibleFilter d, 1 ≤ n :=
    Filter.Eventually.filter_mono inf_le_left (Filter.eventually_ge_atTop 1)
  filter_upwards [hge1] with n hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hemp : {G : SimpleGraph (Fin n) |
      ¬ (0 < (canonicalPartitionFn (pottsKernel d q) G ((1 : ℝ) : ℂ)).re ∧
        |Real.log (canonicalPartitionFn (pottsKernel d q) G ((1 : ℝ) : ℂ)).re / (n : ℝ) -
          ((pottsKernel d q).φ ((1 : ℝ) : ℂ)).re| < ε)} = ∅ := by
    ext G; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
    rw [hcan n G]
    have hphi : ((pottsKernel d q).φ ((1 : ℝ) : ℂ)).re = Real.log (q : ℝ) := by
      simpa [pottsKernel] using (pottsPhi_one d (q := q) (by omega)).2
    rw [hphi, Real.log_pow, mul_div_cancel_left₀ _ hn_pos.ne', sub_self, abs_zero]
    exact ⟨pow_pos hq_pos n, hε⟩
  rw [hemp, measureReal_empty]

/-- **Trivial Potts endpoint `β = 1` (quenched free energy)**: for all `d ≥ 3, q ≥ 2`,
`n⁻¹ 𝔼[log Z_{G,q}(1)] → log q = φ_{d,q}(1)`. -/
theorem potts_quenched_free_energy_one {d q : ℕ} (hd : 3 ≤ d) (hq : 2 ≤ q) :
    Tendsto (fun n : ℕ => (1 / (n : ℝ)) *
        ∫ G, Real.log (pottsPartitionFn G q ((1 : ℝ) : ℂ)).re ∂rrgMeasure d n)
      (admissibleFilter d) (𝓝 (pottsPhi d q ((1 : ℝ) : ℂ)).re) := by
  have hphi : (pottsPhi d q ((1 : ℝ) : ℂ)).re = Real.log (q : ℝ) := by
    rw [Complex.ofReal_one]; exact (pottsPhi_one d (q := q) (by omega)).2
  rw [hphi]
  refine tendsto_const_nhds.congr' ?_
  have hge1 : ∀ᶠ n : ℕ in admissibleFilter d, 1 ≤ n :=
    Filter.Eventually.filter_mono inf_le_left (Filter.eventually_ge_atTop 1)
  filter_upwards [eventually_regGraphs_nonempty hd, hge1] with n hne hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hcard_pos : (0 : ℝ) < (#(regGraphs d n) : ℝ) := Nat.cast_pos.mpr hne.card_pos
  have hZ1 : ∀ G : SimpleGraph (Fin n),
      (pottsPartitionFn G q ((1 : ℝ) : ℂ)).re = (q : ℝ) ^ n := fun G => by
    rw [Complex.ofReal_one, pottsPartitionFn_one, Fintype.card_fin]; norm_cast
  simp_rw [hZ1, Real.log_pow]
  rw [integral_rrgMeasure_eq_avg hne, Finset.sum_const, nsmul_eq_mul]
  field_simp [hn_pos.ne', hcard_pos.ne']

/-- Bundle of all replica-symmetry characterizations at the trivial Potts endpoint `β = 1`. -/
theorem potts_all_rs_at_one {d q : ℕ} (hd : 3 ≤ d) (hq : 2 ≤ q) :
    IsReplicaSymmetric (pottsKernel d q) d 1 ∧
      IsVariationalRS (pottsKernel d q) (d : ℝ) 1 ∧
      IsThermoRS (pottsKernel d q) d 1 ∧
      Tendsto (fun n : ℕ => (1 / (n : ℝ)) *
          ∫ G, Real.log (pottsPartitionFn G q ((1 : ℝ) : ℂ)).re ∂rrgMeasure d n)
        (admissibleFilter d) (𝓝 (pottsPhi d q ((1 : ℝ) : ℂ)).re) :=
  ⟨potts_isReplicaSymmetric_one hq, potts_isVariationalRS_one d hq (d : ℝ),
    potts_isThermoRS_one hq, potts_quenched_free_energy_one hd hq⟩

/-- `IsColorableWHP d q` (defined via `canonicalPartitionFn`) is equivalent to
high-probability positivity of `pottsPartitionFn G q 0`. -/
theorem isColorableWHP_iff_pottsPartitionFn {d q : ℕ} (hd : 3 ≤ d) (hq : 2 ≤ q) :
    IsColorableWHP d q ↔
      Tendsto (fun n ↦ (rrgMeasure d n).real
          {G : SimpleGraph (Fin n) | 0 < (pottsPartitionFn G q 0).re})
        (admissibleFilter d) (𝓝 1) := by
  have hq_sub : (q : ℂ) - 1 + 0 ≠ 0 := by
    rw [add_zero]
    have h1 : (0 : ℝ) < (q : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq
      linarith
    exact_mod_cast h1.ne'
  have hev : ∀ᶠ n : ℕ in admissibleFilter d,
      (rrgMeasure d n).real
          {G : SimpleGraph (Fin n) | 0 < (canonicalPartitionFn (pottsKernel d q) G 0).re} =
      (rrgMeasure d n).real
          {G : SimpleGraph (Fin n) | 0 < (pottsPartitionFn G q 0).re} := by
    filter_upwards [eventually_regGraphs_nonempty hd] with n hne
    rw [← integral_indicator_one (Set.toFinite _).measurableSet,
      ← integral_indicator_one (Set.toFinite _).measurableSet,
      integral_rrgMeasure_eq_avg hne, integral_rrgMeasure_eq_avg hne]
    refine congrArg _ (Finset.sum_congr rfl fun G hG => ?_)
    have heq := pottsPartitionFn_eq_canonical (d := d) (by omega) (mem_regGraphs.mp hG) hq_sub
    by_cases hpos : 0 < (pottsPartitionFn G q 0).re
    · simp [Set.indicator_of_mem, hpos, ← heq]
    · simp [Set.indicator_of_notMem, hpos, ← heq]
  exact Filter.tendsto_congr' hev

end PottsEndpointAndColorability

/-! ### 2. Hardcore Phase Transition Assembly (Theorem 4.1 & Remark 4.4) -/

section HardcorePhaseTransition

/-- Under `LelargeOulamara2018Hyp`, geometric replica symmetry in the hardcore model implies
convergence of the expected quenched free-energy density to `(hardcorePhi d α).re`. -/
theorem hardcore_quenched_free_energy_of_rs (hLO : LelargeOulamara2018Hyp)
    {d : ℕ} (hd : 3 ≤ d) {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2)
    (hrs : IsReplicaSymmetric (hardcoreKernel d) d α) :
    Tendsto (fun n : ℕ => (1 / (n : ℝ)) *
        ∫ G, Real.log (hardcoreZ d G (α : ℂ)).re ∂rrgMeasure d n)
      (admissibleFilter d) (𝓝 (hardcorePhi d (α : ℂ)).re) := by
  have hbStar_eq := hcBStar_eq_hardcorePhi_re hLO hd hα hα2 hrs
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlo := hc_rs_cavity_lower hd hα hα2 hrs (ε / 2) (by positivity)
  have hhi := hc_fractional_upper_bStar hLO hd hα hα2 (ε / 2) (by positivity)
  filter_upwards [hlo, hhi] with n hlo_n hhi_n
  rw [hbStar_eq] at hlo_n hhi_n
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Helper: an eventually strictly bounded sequence along a `NeBot` filter cannot tend to the
strictly larger value. -/
private lemma not_tendsto_of_eventually_le_sub {α : Type*} {l : Filter α} [l.NeBot]
    {f : α → ℝ} {L ε : ℝ} (hε : 0 < ε) (hle : ∀ᶠ x in l, f x ≤ L - ε) :
    ¬ Tendsto f l (𝓝 L) := by
  intro ht
  have hnear : ∀ᶠ x in l, L - ε / 2 < f x := by
    filter_upwards [(Metric.tendsto_nhds.mp ht) (ε / 2) (by positivity)] with x hx
    rw [Real.dist_eq, abs_lt] at hx
    linarith
  obtain ⟨x, hx1, hx2⟩ := (hle.and hnear).exists
  linarith

/-- On the hardcore RSB side `α ∈ (α_RSB(d), 1/2)`, all three notions of replica symmetry (and the
quenched free-energy identity) fail and a strict free-energy gap holds. -/
theorem hardcore_rsb_side_failure (hLO : LelargeOulamara2018Hyp)
    {d : ℕ} (hd : 3 ≤ d) {α : ℝ} (hα_gt : alphaRSB d < α) (hα2 : α < 1 / 2) :
    ¬ IsReplicaSymmetric (hardcoreKernel d) d α ∧
      ¬ IsVariationalRS (hardcoreKernel d) (d : ℝ) α ∧
      ¬ IsThermoRS (hardcoreKernel d) d α ∧
      ¬ Tendsto (fun n : ℕ => (1 / (n : ℝ)) *
          ∫ G, Real.log (hardcoreZ d G (α : ℂ)).re ∂rrgMeasure d n)
        (admissibleFilter d) (𝓝 (hardcorePhi d (α : ℂ)).re) ∧
      (∃ ε > 0,
        Tendsto (fun n => (rrgMeasure d n).real {G : SimpleGraph (Fin n) |
          Real.log (hardcoreZ d G (α : ℂ)).re / (n : ℝ) ≤ (hardcorePhi d (α : ℂ)).re - ε})
          (admissibleFilter d) (𝓝 1) ∧
        ∀ᶠ (n : ℕ) in admissibleFilter d,
          (1 / (n : ℝ)) * ∫ G, Real.log (hardcoreZ d G (α : ℂ)).re ∂rrgMeasure d n ≤
            (hardcorePhi d (α : ℂ)).re - ε) := by
  have hα0 : 0 < α := lt_trans (alphaRSB_pos hd) hα_gt
  have hmem := hardcore_mem_witnessSet_of_alphaRSB_lt hd hα_gt hα2
  rcases hmem with ⟨_, _, ν, hν, hpos⟩
  have hnotVar : ¬ IsVariationalRS (hardcoreKernel d) (d : ℝ) α := fun hV => by
    have hle := hV ν hν
    rw [betheFunctional_natCast] at hle
    linarith
  have hnotTRS : ¬ IsThermoRS (hardcoreKernel d) d α := fun hT =>
    hnotVar (thermodynamic_implies_variational_hardcore hLO hd hα0 hα2 hT)
  have hnotRS : ¬ IsReplicaSymmetric (hardcoreKernel d) d α := fun hR =>
    hnotTRS (hardcore_pointwise_rs_free_energy hLO hd hα0 hα2 hR)
  have hgap := strict_free_energy_gap_hardcore hLO hd hα0 hα2 hν hpos
  rcases hgap with ⟨ε, hε, hgap_prob, hgap_mean⟩
  have : (admissibleFilter d).NeBot := neBot_admissibleFilter hd
  have hnotMean : ¬ Tendsto (fun n : ℕ => (1 / (n : ℝ)) *
      ∫ G, Real.log (hardcoreZ d G (α : ℂ)).re ∂rrgMeasure d n)
      (admissibleFilter d) (𝓝 (hardcorePhi d (α : ℂ)).re) :=
    not_tendsto_of_eventually_le_sub hε hgap_mean
  exact ⟨hnotRS, hnotVar, hnotTRS, hnotMean, ⟨ε, hε, hgap_prob, hgap_mean⟩⟩

/-- **Theorem 4.1 & Remark 4.4 (Hardcore phase transition, parameterized by converse arrow)**:
for fixed `d ≥ 3`, given `LelargeOulamara2018Hyp` and the variational-to-geometric converse arrow
on `(0, α_RSB(d))`, all three forms of replica symmetry and the quenched free-energy identity hold
on `(0, α_RSB(d))`, fail (with strict gap) on `(α_RSB(d), 1/2)`, are pairwise equivalent away from
`α_RSB(d)`, and no zero-free disk extends across `α_RSB(d)`. -/
theorem hardcore_three_characterizations_of_converse (hLO : LelargeOulamara2018Hyp)
    {d : ℕ} (hd : 3 ≤ d)
    (hConv : ∀ α : ℝ, 0 < α → α < alphaRSB d → IsReplicaSymmetric (hardcoreKernel d) d α) :
    (0 < alphaRSB d ∧ alphaRSB d < 1 / 2) ∧
      (∀ α : ℝ, 0 < α → α < alphaRSB d →
        IsReplicaSymmetric (hardcoreKernel d) d α ∧
        IsVariationalRS (hardcoreKernel d) (d : ℝ) α ∧
        IsThermoRS (hardcoreKernel d) d α ∧
        Tendsto (fun n : ℕ => (1 / (n : ℝ)) *
            ∫ G, Real.log (hardcoreZ d G (α : ℂ)).re ∂rrgMeasure d n)
          (admissibleFilter d) (𝓝 (hardcorePhi d (α : ℂ)).re)) ∧
      (∀ α : ℝ, alphaRSB d < α → α < 1 / 2 →
        ¬ IsReplicaSymmetric (hardcoreKernel d) d α ∧
        ¬ IsVariationalRS (hardcoreKernel d) (d : ℝ) α ∧
        ¬ IsThermoRS (hardcoreKernel d) d α ∧
        ¬ Tendsto (fun n : ℕ => (1 / (n : ℝ)) *
            ∫ G, Real.log (hardcoreZ d G (α : ℂ)).re ∂rrgMeasure d n)
          (admissibleFilter d) (𝓝 (hardcorePhi d (α : ℂ)).re) ∧
        (∃ ε > 0,
          Tendsto (fun n => (rrgMeasure d n).real {G : SimpleGraph (Fin n) |
            Real.log (hardcoreZ d G (α : ℂ)).re / (n : ℝ) ≤ (hardcorePhi d (α : ℂ)).re - ε})
            (admissibleFilter d) (𝓝 1) ∧
          ∀ᶠ (n : ℕ) in admissibleFilter d,
            (1 / (n : ℝ)) * ∫ G, Real.log (hardcoreZ d G (α : ℂ)).re ∂rrgMeasure d n ≤
              (hardcorePhi d (α : ℂ)).re - ε)) ∧
      (∀ α : ℝ, 0 < α → α < 1 / 2 → α ≠ alphaRSB d →
        (IsReplicaSymmetric (hardcoreKernel d) d α ↔
          IsVariationalRS (hardcoreKernel d) (d : ℝ) α) ∧
        (IsVariationalRS (hardcoreKernel d) (d : ℝ) α ↔
          IsThermoRS (hardcoreKernel d) d α) ∧
        (IsThermoRS (hardcoreKernel d) d α ↔
          Tendsto (fun n : ℕ => (1 / (n : ℝ)) *
              ∫ G, Real.log (hardcoreZ d G (α : ℂ)).re ∂rrgMeasure d n)
            (admissibleFilter d) (𝓝 (hardcorePhi d (α : ℂ)).re))) ∧
      (∀ r : ℝ, 0 < r →
        Tendsto (fun n => (rrgMeasure d n).real
            {G : SimpleGraph (Fin n) | ∀ z ∈ Metric.ball (alphaRSB d : ℂ) r, hardcoreZ d G z ≠ 0})
          (admissibleFilter d) (𝓝 0)) := by
  have hRS : ∀ α : ℝ, 0 < α → α < alphaRSB d →
      IsReplicaSymmetric (hardcoreKernel d) d α ∧
      IsVariationalRS (hardcoreKernel d) (d : ℝ) α ∧
      IsThermoRS (hardcoreKernel d) d α ∧
      Tendsto (fun n : ℕ => (1 / (n : ℝ)) *
          ∫ G, Real.log (hardcoreZ d G (α : ℂ)).re ∂rrgMeasure d n)
        (admissibleFilter d) (𝓝 (hardcorePhi d (α : ℂ)).re) := fun α hα0 hα => by
    have hα2 : α < 1 / 2 := lt_trans hα (alphaRSB_lt_half hd)
    have hrs := hConv α hα0 hα
    exact ⟨hrs, hardcore_isVariationalRS_of_lt_alphaRSB hd hα0 hα,
      hardcore_pointwise_rs_free_energy hLO hd hα0 hα2 hrs,
      hardcore_quenched_free_energy_of_rs hLO hd hα0 hα2 hrs⟩
  have hRSB : ∀ α : ℝ, alphaRSB d < α → α < 1 / 2 → _ :=
    fun α hα_gt hα2 => hardcore_rsb_side_failure hLO hd hα_gt hα2
  have hIff : ∀ α : ℝ, 0 < α → α < 1 / 2 → α ≠ alphaRSB d →
      (IsReplicaSymmetric (hardcoreKernel d) d α ↔
        IsVariationalRS (hardcoreKernel d) (d : ℝ) α) ∧
      (IsVariationalRS (hardcoreKernel d) (d : ℝ) α ↔
        IsThermoRS (hardcoreKernel d) d α) ∧
      (IsThermoRS (hardcoreKernel d) d α ↔
        Tendsto (fun n : ℕ => (1 / (n : ℝ)) *
            ∫ G, Real.log (hardcoreZ d G (α : ℂ)).re ∂rrgMeasure d n)
          (admissibleFilter d) (𝓝 (hardcorePhi d (α : ℂ)).re)) := fun α hα0 hα2 hne => by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨h1, h2, h3, h4⟩ := hRS α hα0 hlt
      exact ⟨iff_of_true h1 h2, iff_of_true h2 h3, iff_of_true h3 h4⟩
    · obtain ⟨h1, h2, h3, h4, _⟩ := hRSB α hgt hα2
      exact ⟨iff_of_false h1 h2, iff_of_false h2 h3, iff_of_false h3 h4⟩
  have hSharp : ∀ r : ℝ, 0 < r →
      Tendsto (fun n => (rrgMeasure d n).real
          {G : SimpleGraph (Fin n) | ∀ z ∈ Metric.ball (alphaRSB d : ℂ) r, hardcoreZ d G z ≠ 0})
        (admissibleFilter d) (𝓝 0) := fun r hr =>
    hardcore_zero_free_sharpness hLO hd (fun α hα0 hα => (hRS α hα0 hα).2.2.1) hr
  exact ⟨⟨alphaRSB_pos hd, alphaRSB_lt_half hd⟩, hRS, hRSB, hIff, hSharp⟩

/-- Full **Theorem 4.1** across all `d ≥ 3` including the Eq. (2) threshold asymptotic. -/
theorem hardcore_three_characterizations_with_asymptotic_of_converse
    (hLO : LelargeOulamara2018Hyp) (hGH : GerencserHarangi2025Hyp)
    (hConv : ∀ d : ℕ, 3 ≤ d → ∀ α : ℝ, 0 < α → α < alphaRSB d →
      IsReplicaSymmetric (hardcoreKernel d) d α) :
    (∀ d : ℕ, 3 ≤ d →
      (0 < alphaRSB d ∧ alphaRSB d < 1 / 2) ∧
      (∀ α : ℝ, 0 < α → α < alphaRSB d →
        IsReplicaSymmetric (hardcoreKernel d) d α ∧
        IsVariationalRS (hardcoreKernel d) (d : ℝ) α ∧
        IsThermoRS (hardcoreKernel d) d α ∧
        Tendsto (fun n : ℕ => (1 / (n : ℝ)) *
            ∫ G, Real.log (hardcoreZ d G (α : ℂ)).re ∂rrgMeasure d n)
          (admissibleFilter d) (𝓝 (hardcorePhi d (α : ℂ)).re)) ∧
      (∀ α : ℝ, alphaRSB d < α → α < 1 / 2 →
        ¬ IsReplicaSymmetric (hardcoreKernel d) d α ∧
        ¬ IsVariationalRS (hardcoreKernel d) (d : ℝ) α ∧
        ¬ IsThermoRS (hardcoreKernel d) d α ∧
        ¬ Tendsto (fun n : ℕ => (1 / (n : ℝ)) *
            ∫ G, Real.log (hardcoreZ d G (α : ℂ)).re ∂rrgMeasure d n)
          (admissibleFilter d) (𝓝 (hardcorePhi d (α : ℂ)).re)) ∧
      (∀ r : ℝ, 0 < r →
        Tendsto (fun n => (rrgMeasure d n).real
            {G : SimpleGraph (Fin n) | ∀ z ∈ Metric.ball (alphaRSB d : ℂ) r, hardcoreZ d G z ≠ 0})
          (admissibleFilter d) (𝓝 0))) ∧
    Tendsto (fun d : ℕ => (d : ℝ) * alphaRSB d -
      (2 * Real.log (d : ℝ) - 2 * Real.log (Real.log (d : ℝ)) + 2 - 2 * Real.log 2))
      atTop (𝓝 0) := by
  refine ⟨fun d hd => ?_, alphaRSB_asymptotic hGH hLO⟩
  obtain ⟨hbd, hRS, hRSB, _, hSharp⟩ :=
    hardcore_three_characterizations_of_converse hLO hd (hConv d hd)
  exact ⟨hbd, hRS, fun α hα hα2 => by
    obtain ⟨h1, h2, h3, h4, _⟩ := hRSB α hα hα2; exact ⟨h1, h2, h3, h4⟩, hSharp⟩

end HardcorePhaseTransition

/-! ### 3. Antiferromagnetic Potts & Ising Phase Transition Assembly (Theorem 4.2 & Remark 4.4) -/

section PottsPhaseTransition

/-- On the Potts RSB side `β ∈ (0, β_RSB(d, q))`, all three notions of replica symmetry (and the
quenched free-energy identity) fail and a strict free-energy gap holds. -/
theorem potts_rsb_side_failure (hCP : CojaOghlanPerkins2019Hyp)
    (hCKPZ : CojaOghlanBipartitePottsHyp) {d q : ℕ} (hd : 3 ≤ d) (hq : 2 ≤ q)
    {β : ℝ} (hβ0 : 0 < β) (hβ_lt : β < betaRSB d q) :
    ¬ IsReplicaSymmetric (pottsKernel d q) d β ∧
      ¬ IsVariationalRS (pottsKernel d q) (d : ℝ) β ∧
      ¬ IsThermoRS (pottsKernel d q) d β ∧
      ¬ Tendsto (fun n : ℕ => (1 / (n : ℝ)) *
          ∫ G, Real.log (pottsPartitionFn G q (β : ℂ)).re ∂rrgMeasure d n)
        (admissibleFilter d) (𝓝 (pottsPhi d q (β : ℂ)).re) ∧
      (∃ ε > 0,
        Tendsto (fun n => (rrgMeasure d n).real {G : SimpleGraph (Fin n) |
          Real.log (pottsPartitionFn G q (β : ℂ)).re / (n : ℝ) ≤
            (pottsPhi d q (β : ℂ)).re - ε})
          (admissibleFilter d) (𝓝 1) ∧
        ∀ᶠ (n : ℕ) in admissibleFilter d,
          (1 / (n : ℝ)) * ∫ G, Real.log (pottsPartitionFn G q (β : ℂ)).re ∂rrgMeasure d n ≤
            (pottsPhi d q (β : ℂ)).re - ε) := by
  have hβ1 : β < 1 := lt_trans hβ_lt (betaRSB_lt_one hd hq)
  have hmem := potts_mem_witnessSet_of_lt_betaRSB hd hq hβ0 hβ_lt
  rcases hmem with ⟨_, _, ν, hν, hpos⟩
  have hnotVar : ¬ IsVariationalRS (pottsKernel d q) (d : ℝ) β := fun hV => by
    have hle := hV ν hν
    rw [betheFunctional_natCast] at hle
    linarith
  have hnotTRS : ¬ IsThermoRS (pottsKernel d q) d β := fun hT =>
    hnotVar (thermodynamic_implies_variational_potts hCKPZ hd hq hβ0 hβ1.le hT)
  have hnotRS : ¬ IsReplicaSymmetric (pottsKernel d q) d β := fun hR =>
    hnotTRS (potts_pointwise_rs_free_energy hCP hd hq hβ0 hβ1.le hR).1
  have hgap := strict_free_energy_gap_potts hCKPZ hd hq hβ0 hβ1 hν hpos
  rcases hgap with ⟨ε, hε, hgap_prob, hgap_mean⟩
  have : (admissibleFilter d).NeBot := neBot_admissibleFilter hd
  have hnotMean : ¬ Tendsto (fun n : ℕ => (1 / (n : ℝ)) *
      ∫ G, Real.log (pottsPartitionFn G q (β : ℂ)).re ∂rrgMeasure d n)
      (admissibleFilter d) (𝓝 (pottsPhi d q (β : ℂ)).re) :=
    not_tendsto_of_eventually_le_sub hε hgap_mean
  exact ⟨hnotRS, hnotVar, hnotTRS, hnotMean, ⟨ε, hε, hgap_prob, hgap_mean⟩⟩

/-- **Theorem 4.2 & Remark 4.4 (Antiferromagnetic Potts phase transition, parameterized by converse
arrow)**: for fixed `d ≥ 3, q ≥ 2`, given `CojaOghlanPerkins2019Hyp`,
`CojaOghlanBipartitePottsHyp`, and the variational-to-geometric converse arrow on
`(β_RSB(d, q), 1)`, all three forms of replica symmetry and the quenched free-energy identity hold
on `(β_RSB(d, q), 1]` (including `β = 1`), fail (with strict gap) on `(0, β_RSB(d, q))`, are
pairwise equivalent away from `β_RSB(d, q)`, and whenever `β_RSB(d, q) > 0` no zero-free disk
extends across `β_RSB(d, q)`. -/
theorem potts_three_characterizations_of_converse (hCP : CojaOghlanPerkins2019Hyp)
    (hCKPZ : CojaOghlanBipartitePottsHyp) {d q : ℕ} (hd : 3 ≤ d) (hq : 2 ≤ q)
    (hConv : ∀ β : ℝ, betaRSB d q < β → β < 1 → IsReplicaSymmetric (pottsKernel d q) d β) :
    (0 ≤ betaRSB d q ∧ betaRSB d q < 1) ∧
      (∀ β : ℝ, betaRSB d q < β → β ≤ 1 →
        IsReplicaSymmetric (pottsKernel d q) d β ∧
        IsVariationalRS (pottsKernel d q) (d : ℝ) β ∧
        IsThermoRS (pottsKernel d q) d β ∧
        Tendsto (fun n : ℕ => (1 / (n : ℝ)) *
            ∫ G, Real.log (pottsPartitionFn G q (β : ℂ)).re ∂rrgMeasure d n)
          (admissibleFilter d) (𝓝 (pottsPhi d q (β : ℂ)).re)) ∧
      (∀ β : ℝ, 0 < β → β < betaRSB d q →
        ¬ IsReplicaSymmetric (pottsKernel d q) d β ∧
        ¬ IsVariationalRS (pottsKernel d q) (d : ℝ) β ∧
        ¬ IsThermoRS (pottsKernel d q) d β ∧
        ¬ Tendsto (fun n : ℕ => (1 / (n : ℝ)) *
            ∫ G, Real.log (pottsPartitionFn G q (β : ℂ)).re ∂rrgMeasure d n)
          (admissibleFilter d) (𝓝 (pottsPhi d q (β : ℂ)).re) ∧
        (∃ ε > 0,
          Tendsto (fun n => (rrgMeasure d n).real {G : SimpleGraph (Fin n) |
            Real.log (pottsPartitionFn G q (β : ℂ)).re / (n : ℝ) ≤
              (pottsPhi d q (β : ℂ)).re - ε})
            (admissibleFilter d) (𝓝 1) ∧
          ∀ᶠ (n : ℕ) in admissibleFilter d,
            (1 / (n : ℝ)) * ∫ G, Real.log (pottsPartitionFn G q (β : ℂ)).re ∂rrgMeasure d n ≤
              (pottsPhi d q (β : ℂ)).re - ε)) ∧
      (∀ β : ℝ, 0 < β → β ≤ 1 → β ≠ betaRSB d q →
        (IsReplicaSymmetric (pottsKernel d q) d β ↔
          IsVariationalRS (pottsKernel d q) (d : ℝ) β) ∧
        (IsVariationalRS (pottsKernel d q) (d : ℝ) β ↔
          IsThermoRS (pottsKernel d q) d β) ∧
        (IsThermoRS (pottsKernel d q) d β ↔
          Tendsto (fun n : ℕ => (1 / (n : ℝ)) *
              ∫ G, Real.log (pottsPartitionFn G q (β : ℂ)).re ∂rrgMeasure d n)
            (admissibleFilter d) (𝓝 (pottsPhi d q (β : ℂ)).re))) ∧
      (0 < betaRSB d q → ∀ r : ℝ, 0 < r →
        Tendsto (fun n => (rrgMeasure d n).real
            {G : SimpleGraph (Fin n) |
              ∀ z ∈ Metric.ball (betaRSB d q : ℂ) r, pottsPartitionFn G q z ≠ 0})
          (admissibleFilter d) (𝓝 0)) := by
  have hRS : ∀ β : ℝ, betaRSB d q < β → β ≤ 1 →
      IsReplicaSymmetric (pottsKernel d q) d β ∧
      IsVariationalRS (pottsKernel d q) (d : ℝ) β ∧
      IsThermoRS (pottsKernel d q) d β ∧
      Tendsto (fun n : ℕ => (1 / (n : ℝ)) *
          ∫ G, Real.log (pottsPartitionFn G q (β : ℂ)).re ∂rrgMeasure d n)
        (admissibleFilter d) (𝓝 (pottsPhi d q (β : ℂ)).re) := fun β hβ hβ1 => by
    rcases lt_or_eq_of_le hβ1 with hlt1 | rfl
    · have hβ0 : 0 < β := lt_of_le_of_lt (betaRSB_nonneg d q) hβ
      have hrs := hConv β hβ hlt1
      have hT := potts_pointwise_rs_free_energy hCP hd hq hβ0 hβ1 hrs
      exact ⟨hrs, potts_isVariationalRS_of_betaRSB_lt hq hβ hβ1, hT.1, hT.2⟩
    · exact potts_all_rs_at_one hd hq
  have hRSB : ∀ β : ℝ, 0 < β → β < betaRSB d q → _ :=
    fun β hβ0 hβ_lt => potts_rsb_side_failure hCP hCKPZ hd hq hβ0 hβ_lt
  have hIff : ∀ β : ℝ, 0 < β → β ≤ 1 → β ≠ betaRSB d q →
      (IsReplicaSymmetric (pottsKernel d q) d β ↔
        IsVariationalRS (pottsKernel d q) (d : ℝ) β) ∧
      (IsVariationalRS (pottsKernel d q) (d : ℝ) β ↔
        IsThermoRS (pottsKernel d q) d β) ∧
      (IsThermoRS (pottsKernel d q) d β ↔
        Tendsto (fun n : ℕ => (1 / (n : ℝ)) *
            ∫ G, Real.log (pottsPartitionFn G q (β : ℂ)).re ∂rrgMeasure d n)
          (admissibleFilter d) (𝓝 (pottsPhi d q (β : ℂ)).re)) := fun β hβ0 hβ1 hne => by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨h1, h2, h3, h4, _⟩ := hRSB β hβ0 hlt
      exact ⟨iff_of_false h1 h2, iff_of_false h2 h3, iff_of_false h3 h4⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hRS β hgt hβ1
      exact ⟨iff_of_true h1 h2, iff_of_true h2 h3, iff_of_true h3 h4⟩
  have hSharp : 0 < betaRSB d q → ∀ r : ℝ, 0 < r →
      Tendsto (fun n => (rrgMeasure d n).real
          {G : SimpleGraph (Fin n) |
            ∀ z ∈ Metric.ball (betaRSB d q : ℂ) r, pottsPartitionFn G q z ≠ 0})
        (admissibleFilter d) (𝓝 0) := fun hpos r hr =>
    potts_zero_free_sharpness hCKPZ hd hq hpos
      (fun β hβ hβ1 => (hRS β hβ hβ1.le).2.2.1) hr
  exact ⟨⟨betaRSB_nonneg d q, betaRSB_lt_one hd hq⟩, hRS, hRSB, hIff, hSharp⟩

/-- **Antiferromagnetic Ising (`q = 2`) specialization of Theorem 4.2 & Remark 4.4**:
identifies `β_RSB(d, 2) = (√(d - 1) - 1) / (√(d - 1) + 1) > 0` and gives the sharp three-way
phase transition and zero-free disk sharpness at the Kesten–Stigum threshold. -/
theorem ising_three_characterizations_of_converse (hCP : CojaOghlanPerkins2019Hyp)
    (hCKPZ : CojaOghlanBipartitePottsHyp) (hIsing : CojaOghlanLoickMezeiSorkin2022IsingHyp)
    {d : ℕ} (hd : 3 ≤ d)
    (hConv : ∀ β : ℝ, (Real.sqrt ((d : ℝ) - 1) - 1) / (Real.sqrt ((d : ℝ) - 1) + 1) < β →
      β < 1 → IsReplicaSymmetric (pottsKernel d 2) d β) :
    let β_KS := (Real.sqrt ((d : ℝ) - 1) - 1) / (Real.sqrt ((d : ℝ) - 1) + 1)
    (betaRSB d 2 = β_KS ∧ 0 < β_KS ∧ β_KS < 1) ∧
      (∀ β : ℝ, β_KS < β → β ≤ 1 →
        IsReplicaSymmetric (pottsKernel d 2) d β ∧
        IsVariationalRS (pottsKernel d 2) (d : ℝ) β ∧
        IsThermoRS (pottsKernel d 2) d β ∧
        Tendsto (fun n : ℕ => (1 / (n : ℝ)) *
            ∫ G, Real.log (isingPartitionFn G (β : ℂ)).re ∂rrgMeasure d n)
          (admissibleFilter d) (𝓝 (pottsPhi d 2 (β : ℂ)).re)) ∧
      (∀ β : ℝ, 0 < β → β < β_KS →
        ¬ IsReplicaSymmetric (pottsKernel d 2) d β ∧
        ¬ IsVariationalRS (pottsKernel d 2) (d : ℝ) β ∧
        ¬ IsThermoRS (pottsKernel d 2) d β ∧
        ¬ Tendsto (fun n : ℕ => (1 / (n : ℝ)) *
            ∫ G, Real.log (isingPartitionFn G (β : ℂ)).re ∂rrgMeasure d n)
          (admissibleFilter d) (𝓝 (pottsPhi d 2 (β : ℂ)).re)) ∧
      (∀ r : ℝ, 0 < r →
        Tendsto (fun n => (rrgMeasure d n).real
            {G : SimpleGraph (Fin n) | ∀ z ∈ Metric.ball (β_KS : ℂ) r, isingPartitionFn G z ≠ 0})
          (admissibleFilter d) (𝓝 0)) := by
  intro β_KS
  have hβeq : betaRSB d 2 = β_KS := ising_betaRSB_eq hd hIsing
  have hd1 : (1 : ℝ) < (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd; linarith
  have hsqrt_gt1 : 1 < Real.sqrt ((d : ℝ) - 1) :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt ((d : ℝ) - 1) := Real.sqrt_lt_sqrt zero_le_one hd1
  have hβ_pos : 0 < β_KS := div_pos (by linarith) (by linarith)
  have hβ_lt1 : β_KS < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  have hConv' : ∀ β : ℝ, betaRSB d 2 < β → β < 1 → IsReplicaSymmetric (pottsKernel d 2) d β :=
    fun β hβ hβ1 => hConv β (by rw [hβeq] at hβ; exact hβ) hβ1
  obtain ⟨_, hRS, hRSB, _, _⟩ :=
    potts_three_characterizations_of_converse hCP hCKPZ hd (by omega) hConv'
  have hTRS : ∀ β : ℝ, β_KS < β → β < 1 → IsThermoRS (pottsKernel d 2) d β :=
    fun β hβ hβ1 => (hRS β (by rwa [hβeq]) hβ1.le).2.2.1
  refine ⟨⟨hβeq, hβ_pos, hβ_lt1⟩,
    fun β hβ hβ1 => hRS β (by rwa [hβeq]) hβ1,
    fun β hβ0 hβ => ?_,
    fun r hr => ising_zero_free_sharpness hCKPZ hIsing hd hTRS hr⟩
  obtain ⟨h1, h2, h3, h4, _⟩ := hRSB β hβ0 (by rwa [hβeq])
  exact ⟨h1, h2, h3, h4⟩

end PottsPhaseTransition

/-! ### 4. Proper `q`-Colorings Phase Transition Assembly (Theorem 4.3) -/

section ColoringPhaseTransition

/-- On the coloring RSB side `d > d_RSB(q)`, variational RS, thermodynamic RS, and the joint
geometric property (`IsColorableWHP ∧ IsReplicaSymmetric`) all fail, and a strict coloring
free-energy gap holds. -/
theorem coloring_rsb_side_failure (hACG : AyreCojaOghlanGreenhill2022Hyp)
    {d q : ℕ} (hd : 3 ≤ d) (hq : 3 ≤ q) (hd_gt : dRSB q < ((d : ℝ) : EReal))
    (hGeoThermo : IsColorableWHP d q → IsReplicaSymmetric (pottsKernel d q) d 0 →
      IsThermoRS (pottsKernel d q) d 0) :
    ¬ (IsColorableWHP d q ∧ IsReplicaSymmetric (pottsKernel d q) d 0) ∧
      ¬ IsVariationalRS (pottsKernel d q) (d : ℝ) 0 ∧
      ¬ IsThermoRS (pottsKernel d q) d 0 ∧
      (∃ ε > 0,
        Tendsto (fun n => (rrgMeasure d n).real {G : SimpleGraph (Fin n) |
          (pottsPartitionFn G q (0 : ℂ)).re = 0 ∨
            Real.log (pottsPartitionFn G q (0 : ℂ)).re / (n : ℝ) ≤
              (pottsPhi d q (0 : ℂ)).re - ε})
          (admissibleFilter d) (𝓝 1)) := by
  have hmem := coloring_mem_witnessSet_of_dRSB_lt hq hd_gt
  rcases hmem with ⟨_, ν, hν, hpos⟩
  have hpos_int : 0 < betheFunctionalInt (pottsKernel d q) d 0 ν := by
    rw [← betheFunctional_natCast, pottsKernel_betheFunctional_eq d 3 q (d : ℝ) 0 ν]
    exact hpos
  have hν_d : ν ∈ CavityMessageDist (fun a => ((pottsKernel d q).π (0 : ℂ) a).re) := hν
  have hnotVar : ¬ IsVariationalRS (pottsKernel d q) (d : ℝ) 0 := fun hV => by
    have hle := hV ν hν_d
    rw [betheFunctional_natCast] at hle
    linarith
  have hnotTRS : ¬ IsThermoRS (pottsKernel d q) d 0 := fun hT =>
    hnotVar (thermodynamic_implies_variational_coloring hACG hd hq hT)
  have hnotGeo : ¬ (IsColorableWHP d q ∧ IsReplicaSymmetric (pottsKernel d q) d 0) :=
    fun ⟨hcol, hrs⟩ => hnotTRS (hGeoThermo hcol hrs)
  exact ⟨hnotGeo, hnotVar, hnotTRS, coloring_free_energy_gap hACG hd hq hν_d hpos_int⟩

/-- **Theorem 4.3 (Proper `q`-colorings phase transition, parameterized by arrows)**:
for fixed `q ≥ 3`, given `AyreCojaOghlanGreenhill2022Hyp`, the geometric-to-thermodynamic arrow
(Lemma 4.22), and the variational-to-geometric arrow for `d < d_RSB(q)` (Lemma 4.26):
- `3 ≤ d_RSB(q) < ⊤`;
- for every integer `d ≥ 3` with `d < d_RSB(q)`, `G ~ 𝒢_{n,d}` is whp `q`-colorable and all three
  forms of replica symmetry hold at `β = 0`;
- for every integer `d ≥ 3` with `d > d_RSB(q)`, all three fail (with strict coloring gap);
- away from `d_RSB(q)`, all three forms are pairwise equivalent. -/
theorem coloring_three_characterizations_of_arrows (hACG : AyreCojaOghlanGreenhill2022Hyp)
    {q : ℕ} (hq : 3 ≤ q)
    (hGeoThermo : ∀ d : ℕ, 3 ≤ d → IsColorableWHP d q →
      IsReplicaSymmetric (pottsKernel d q) d 0 → IsThermoRS (pottsKernel d q) d 0)
    (hVarGeo : ∀ d : ℕ, 3 ≤ d → ((d : ℝ) : EReal) < dRSB q →
      IsColorableWHP d q ∧ IsReplicaSymmetric (pottsKernel d q) d 0) :
    ((3 : EReal) ≤ dRSB q ∧ dRSB q < ⊤) ∧
      (∀ d : ℕ, 3 ≤ d → ((d : ℝ) : EReal) < dRSB q →
        IsColorableWHP d q ∧
        IsReplicaSymmetric (pottsKernel d q) d 0 ∧
        IsVariationalRS (pottsKernel d q) (d : ℝ) 0 ∧
        IsThermoRS (pottsKernel d q) d 0) ∧
      (∀ d : ℕ, 3 ≤ d → dRSB q < ((d : ℝ) : EReal) →
        ¬ (IsColorableWHP d q ∧ IsReplicaSymmetric (pottsKernel d q) d 0) ∧
        ¬ IsVariationalRS (pottsKernel d q) (d : ℝ) 0 ∧
        ¬ IsThermoRS (pottsKernel d q) d 0 ∧
        (∃ ε > 0,
          Tendsto (fun n => (rrgMeasure d n).real {G : SimpleGraph (Fin n) |
            (pottsPartitionFn G q (0 : ℂ)).re = 0 ∨
              Real.log (pottsPartitionFn G q (0 : ℂ)).re / (n : ℝ) ≤
                (pottsPhi d q (0 : ℂ)).re - ε})
            (admissibleFilter d) (𝓝 1))) ∧
      (∀ d : ℕ, 3 ≤ d → ((d : ℝ) : EReal) ≠ dRSB q →
        ((IsColorableWHP d q ∧ IsReplicaSymmetric (pottsKernel d q) d 0) ↔
          IsVariationalRS (pottsKernel d q) (d : ℝ) 0) ∧
        (IsVariationalRS (pottsKernel d q) (d : ℝ) 0 ↔
          IsThermoRS (pottsKernel d q) d 0)) := by
  have hRS : ∀ d : ℕ, 3 ≤ d → ((d : ℝ) : EReal) < dRSB q →
      IsColorableWHP d q ∧
      IsReplicaSymmetric (pottsKernel d q) d 0 ∧
      IsVariationalRS (pottsKernel d q) (d : ℝ) 0 ∧
      IsThermoRS (pottsKernel d q) d 0 := fun d hd hd_lt => by
    obtain ⟨hcol, hrs⟩ := hVarGeo d hd hd_lt
    have hvar := (coloring_variational_conditions_of_lt_dRSB hq hd hd_lt).2.1
    exact ⟨hcol, hrs, hvar, hGeoThermo d hd hcol hrs⟩
  have hRSB : ∀ d : ℕ, 3 ≤ d → dRSB q < ((d : ℝ) : EReal) → _ :=
    fun d hd hd_gt => coloring_rsb_side_failure hACG hd hq hd_gt (hGeoThermo d hd)
  have hIff : ∀ d : ℕ, 3 ≤ d → ((d : ℝ) : EReal) ≠ dRSB q →
      ((IsColorableWHP d q ∧ IsReplicaSymmetric (pottsKernel d q) d 0) ↔
        IsVariationalRS (pottsKernel d q) (d : ℝ) 0) ∧
      (IsVariationalRS (pottsKernel d q) (d : ℝ) 0 ↔
        IsThermoRS (pottsKernel d q) d 0) := fun d hd hne => by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨hcol, hrs, hvar, htrs⟩ := hRS d hd hlt
      exact ⟨iff_of_true ⟨hcol, hrs⟩ hvar, iff_of_true hvar htrs⟩
    · obtain ⟨hnotGeo, hnotVar, hnotTrs, _⟩ := hRSB d hd hgt
      exact ⟨iff_of_false hnotGeo hnotVar, iff_of_false hnotVar hnotTrs⟩
  exact ⟨⟨three_le_dRSB q, dRSB_lt_top hq⟩, hRS, hRSB, hIff⟩

/-- Full **Theorem 4.3** across all `q ≥ 3` including the Eq. (3) threshold asymptotic. -/
theorem coloring_three_characterizations_with_asymptotic_of_arrows
    (hACG : AyreCojaOghlanGreenhill2022Hyp) (hCKPZ : CojaOghlanKrzakalaPerkinsZdeborova2018Hyp)
    (hGeoThermo : ∀ q : ℕ, 3 ≤ q → ∀ d : ℕ, 3 ≤ d → IsColorableWHP d q →
      IsReplicaSymmetric (pottsKernel d q) d 0 → IsThermoRS (pottsKernel d q) d 0)
    (hVarGeo : ∀ q : ℕ, 3 ≤ q → ∀ d : ℕ, 3 ≤ d → ((d : ℝ) : EReal) < dRSB q →
      IsColorableWHP d q ∧ IsReplicaSymmetric (pottsKernel d q) d 0) :
    (∀ q : ℕ, 3 ≤ q →
      ((3 : EReal) ≤ dRSB q ∧ dRSB q < ⊤) ∧
      (∀ d : ℕ, 3 ≤ d → ((d : ℝ) : EReal) < dRSB q →
        IsColorableWHP d q ∧
        IsReplicaSymmetric (pottsKernel d q) d 0 ∧
        IsVariationalRS (pottsKernel d q) (d : ℝ) 0 ∧
        IsThermoRS (pottsKernel d q) d 0) ∧
      (∀ d : ℕ, 3 ≤ d → dRSB q < ((d : ℝ) : EReal) →
        ¬ (IsColorableWHP d q ∧ IsReplicaSymmetric (pottsKernel d q) d 0) ∧
        ¬ IsVariationalRS (pottsKernel d q) (d : ℝ) 0 ∧
        ¬ IsThermoRS (pottsKernel d q) d 0)) ∧
    Tendsto (fun q : ℕ =>
      dRSB q - (((2 * (q : ℝ) - 1) * Real.log (q : ℝ) - 2 * Real.log 2 : ℝ) : EReal))
      atTop (𝓝 0) := by
  refine ⟨fun q hq => ?_, dRSB_asymptotic hCKPZ⟩
  obtain ⟨hbd, hRS, hRSB, _⟩ :=
    coloring_three_characterizations_of_arrows hACG hq (hGeoThermo q hq) (hVarGeo q hq)
  exact ⟨hbd, hRS, fun d hd hd_gt => by
    obtain ⟨h1, h2, h3, _⟩ := hRSB d hd hd_gt; exact ⟨h1, h2, h3⟩⟩

end ColoringPhaseTransition

/-! ### 5. Joint Theorem 1.8 Bundle -/

section JointBundle

/-- **Theorem 1.8 (`thm:hardcore-rs-transition` / `thm:potts-rs-transition` /
`thm:coloring-rs-transition`, parameterized by arrows)**: unified charting of the
replica-symmetric phase across all three models (hardcore, antiferromagnetic Potts, and proper
`q`-colorings) together with threshold bounds, Remark 4.4 zero-free sharpness, and Eq. (2)–(3)
threshold asymptotics. -/
theorem charting_replica_symmetric_phase_of_arrows
    (hLO : LelargeOulamara2018Hyp)
    (hGH : GerencserHarangi2025Hyp)
    (hCP : CojaOghlanPerkins2019Hyp)
    (hBip : CojaOghlanBipartitePottsHyp)
    (hACG : AyreCojaOghlanGreenhill2022Hyp)
    (hCKPZ : CojaOghlanKrzakalaPerkinsZdeborova2018Hyp)
    (hHCConv : ∀ d : ℕ, 3 ≤ d → ∀ α : ℝ, 0 < α → α < alphaRSB d →
      IsReplicaSymmetric (hardcoreKernel d) d α)
    (hPottsConv : ∀ d q : ℕ, 3 ≤ d → 2 ≤ q → ∀ β : ℝ, betaRSB d q < β → β < 1 →
      IsReplicaSymmetric (pottsKernel d q) d β)
    (hColGeoThermo : ∀ q : ℕ, 3 ≤ q → ∀ d : ℕ, 3 ≤ d → IsColorableWHP d q →
      IsReplicaSymmetric (pottsKernel d q) d 0 → IsThermoRS (pottsKernel d q) d 0)
    (hColVarGeo : ∀ q : ℕ, 3 ≤ q → ∀ d : ℕ, 3 ≤ d → ((d : ℝ) : EReal) < dRSB q →
      IsColorableWHP d q ∧ IsReplicaSymmetric (pottsKernel d q) d 0) :
    -- (1) Hardcore model (Theorem 4.1 + Eq. 2 + Remark 4.4)
    ((∀ d : ℕ, 3 ≤ d →
        (0 < alphaRSB d ∧ alphaRSB d < 1 / 2) ∧
        (∀ α : ℝ, 0 < α → α < alphaRSB d →
          IsReplicaSymmetric (hardcoreKernel d) d α ∧
          IsVariationalRS (hardcoreKernel d) (d : ℝ) α ∧
          IsThermoRS (hardcoreKernel d) d α ∧
          Tendsto (fun n : ℕ => (1 / (n : ℝ)) *
              ∫ G, Real.log (hardcoreZ d G (α : ℂ)).re ∂rrgMeasure d n)
            (admissibleFilter d) (𝓝 (hardcorePhi d (α : ℂ)).re)) ∧
        (∀ α : ℝ, alphaRSB d < α → α < 1 / 2 →
          ¬ IsReplicaSymmetric (hardcoreKernel d) d α ∧
          ¬ IsVariationalRS (hardcoreKernel d) (d : ℝ) α ∧
          ¬ IsThermoRS (hardcoreKernel d) d α ∧
          ¬ Tendsto (fun n : ℕ => (1 / (n : ℝ)) *
              ∫ G, Real.log (hardcoreZ d G (α : ℂ)).re ∂rrgMeasure d n)
            (admissibleFilter d) (𝓝 (hardcorePhi d (α : ℂ)).re)) ∧
        (∀ r : ℝ, 0 < r →
          Tendsto (fun n => (rrgMeasure d n).real
              {G : SimpleGraph (Fin n) |
                ∀ z ∈ Metric.ball (alphaRSB d : ℂ) r, hardcoreZ d G z ≠ 0})
            (admissibleFilter d) (𝓝 0))) ∧
      Tendsto (fun d : ℕ => (d : ℝ) * alphaRSB d -
        (2 * Real.log (d : ℝ) - 2 * Real.log (Real.log (d : ℝ)) + 2 - 2 * Real.log 2))
        atTop (𝓝 0)) ∧
    -- (2) Antiferromagnetic Potts model (Theorem 4.2 + Remark 4.4)
    (∀ d q : ℕ, 3 ≤ d → 2 ≤ q →
      (0 ≤ betaRSB d q ∧ betaRSB d q < 1) ∧
      (∀ β : ℝ, betaRSB d q < β → β ≤ 1 →
        IsReplicaSymmetric (pottsKernel d q) d β ∧
        IsVariationalRS (pottsKernel d q) (d : ℝ) β ∧
        IsThermoRS (pottsKernel d q) d β ∧
        Tendsto (fun n : ℕ => (1 / (n : ℝ)) *
            ∫ G, Real.log (pottsPartitionFn G q (β : ℂ)).re ∂rrgMeasure d n)
          (admissibleFilter d) (𝓝 (pottsPhi d q (β : ℂ)).re)) ∧
      (∀ β : ℝ, 0 < β → β < betaRSB d q →
        ¬ IsReplicaSymmetric (pottsKernel d q) d β ∧
        ¬ IsVariationalRS (pottsKernel d q) (d : ℝ) β ∧
        ¬ IsThermoRS (pottsKernel d q) d β ∧
        ¬ Tendsto (fun n : ℕ => (1 / (n : ℝ)) *
            ∫ G, Real.log (pottsPartitionFn G q (β : ℂ)).re ∂rrgMeasure d n)
          (admissibleFilter d) (𝓝 (pottsPhi d q (β : ℂ)).re)) ∧
      (0 < betaRSB d q → ∀ r : ℝ, 0 < r →
        Tendsto (fun n => (rrgMeasure d n).real
            {G : SimpleGraph (Fin n) |
              ∀ z ∈ Metric.ball (betaRSB d q : ℂ) r, pottsPartitionFn G q z ≠ 0})
          (admissibleFilter d) (𝓝 0))) ∧
    -- (3) Proper `q`-colorings (Theorem 4.3 + Eq. 3)
    ((∀ q : ℕ, 3 ≤ q →
        ((3 : EReal) ≤ dRSB q ∧ dRSB q < ⊤) ∧
        (∀ d : ℕ, 3 ≤ d → ((d : ℝ) : EReal) < dRSB q →
          IsColorableWHP d q ∧
          IsReplicaSymmetric (pottsKernel d q) d 0 ∧
          IsVariationalRS (pottsKernel d q) (d : ℝ) 0 ∧
          IsThermoRS (pottsKernel d q) d 0) ∧
        (∀ d : ℕ, 3 ≤ d → dRSB q < ((d : ℝ) : EReal) →
          ¬ (IsColorableWHP d q ∧ IsReplicaSymmetric (pottsKernel d q) d 0) ∧
          ¬ IsVariationalRS (pottsKernel d q) (d : ℝ) 0 ∧
          ¬ IsThermoRS (pottsKernel d q) d 0)) ∧
      Tendsto (fun q : ℕ =>
        dRSB q - (((2 * (q : ℝ) - 1) * Real.log (q : ℝ) - 2 * Real.log 2 : ℝ) : EReal))
        atTop (𝓝 0)) := by
  refine ⟨hardcore_three_characterizations_with_asymptotic_of_converse hLO hGH hHCConv,
    fun d q hd hq => ?_,
    coloring_three_characterizations_with_asymptotic_of_arrows hACG hCKPZ
      hColGeoThermo hColVarGeo⟩
  obtain ⟨hbd, hRS, hRSB, _, hSharp⟩ :=
    potts_three_characterizations_of_converse hCP hBip hd hq (hPottsConv d q hd hq)
  exact ⟨hbd, hRS, fun β hβ0 hβ => by
    obtain ⟨h1, h2, h3, h4, _⟩ := hRSB β hβ0 hβ; exact ⟨h1, h2, h3, h4⟩, hSharp⟩

end JointBundle

end Papers.arxiv_2610_40510
