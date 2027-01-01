module

/-
Formalization of:
  Zejia Chen, Chunyang Wang, Xinyuan Zhang,
  "Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold"
  (arXiv:2610.40510v2, 2026), https://arxiv.org/abs/2610.40510.
Source sections: Appendix B (setup, `eq:hard-coloring-likelihood`,
`eq:hard-coloring-hellinger-switch`, `eq:hard-coloring-ibp`, Step 1 of
`lem:hard-coloring-edge-type`).
-/

public import Papers.arxiv_2610_40510.PairingCombinatorics
public import Papers.arxiv_2610_40510.SpinModels

import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Proper Coloring Laws, Half-Edge Switches, and Vanishing Dirichlet Energy

Foundational switch and measure-theoretic layer for Appendix B of Chen–Wang–Zhang
(arXiv:2610.40510v2):
1. Quenched proper-coloring law `ℙ_col` (`quenchedColoringMeasure`), planted coloring pairing law
   `ℚ̂_n` (`plantedColoringPairingMeasure`), likelihood ratio `f = dℙ_col / dℚ̂_n`
   (`coloringLikelihoodRatio`), and color symmetry (`marginal1_gibbsProb_potts_zero`).
2. Uncolored and color-preserving half-edge switches (`switchPairing`, `colorSwitchStep`), exact
   switch Hellinger identity (`hard_coloring_hellinger_switch`,
   `eq:hard-coloring-hellinger-switch`), reversibility, integration-by-parts bound
   (`hard_coloring_ibp`, `eq:hard-coloring-ibp`), and vanishing Dirichlet energy
   (`plantedDirichletForm_tendsto_zero`).
-/

public section

namespace Papers.arxiv_2610_40510

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators ENNReal Finset Nat ProbabilityTheory

/-! ### 1. Proper Coloring Counts, Quenched and Planted Pairing Laws -/

section ColoringLaws

/-- Discrete measurable space on spin colorings `Fin n → Fin q`. -/
scoped instance instMeasurableSpaceColoring (n q : ℕ) : MeasurableSpace (Fin n → Fin q) := ⊤

/-- Singletons are measurable under the discrete `σ`-algebra on colorings `Fin n → Fin q`. -/
@[expose] scoped instance instDiscreteMeasurableSpaceColoring (n q : ℕ) :
    DiscreteMeasurableSpace (Fin n → Fin q) := ⟨fun _ ↦ trivial⟩

/-- A coloring `σ : Fin n → Fin q` is proper for a half-edge pairing `m : RegPairing d n` if every
half-edge `h` and its partner `m h` have differently colored tail vertices. -/
@[expose] def IsProperPairingColoring {d n q : ℕ} (m : RegPairing d n) (σ : Fin n → Fin q) : Prop :=
  ∀ h : RegHalfEdge d n, σ h.1 ≠ σ (m h).1

/-- Decidability of `IsProperPairingColoring`. -/
instance instDecidableIsProperPairingColoring {d n q : ℕ} (m : RegPairing d n) (σ : Fin n → Fin q) :
    Decidable (IsProperPairingColoring m σ) :=
  inferInstanceAs (Decidable (∀ h : RegHalfEdge d n, σ h.1 ≠ σ (m h).1))

/-- The number `Z(m)` of proper `q`-colorings of a pairing `m : RegPairing d n`. -/
@[expose] def coloringCountPairing {d n q : ℕ} (m : RegPairing d n) : ℕ :=
  #(Finset.univ.filter fun σ : Fin n → Fin q ↦ IsProperPairingColoring m σ)

/-- The finite set of simple pairings on `RegHalfEdge d n`. -/
@[expose] def simplePairingsFinset (d n : ℕ) : Finset (RegPairing d n) :=
  (SimpleGraph.pairingFinset (RegHalfEdge d n)).filter SimpleGraph.IsSimplePairing

/-- The finite set of simple `q`-colorable pairings on `RegHalfEdge d n`. -/
@[expose] def simpleColorablePairingsFinset (d n q : ℕ) : Finset (RegPairing d n) :=
  (simplePairingsFinset d n).filter fun m ↦ 0 < coloringCountPairing (q := q) m

/-- The finite set of proper pairing--coloring pairs `(m, σ)` with `m ∈ pairingFinset`. -/
@[expose] def properPairingColoringsFinset (d n q : ℕ) :
    Finset (RegPairing d n × (Fin n → Fin q)) :=
  (SimpleGraph.pairingFinset (RegHalfEdge d n) ×ˢ Finset.univ).filter
    fun p ↦ IsProperPairingColoring p.1 p.2

/-- Real Bethe free-energy density `φ_{d,q}(0) = log q + (d/2) log(1 - 1/q)` for `q`-colorings. -/
@[expose] noncomputable def coloringBethePhi (d q : ℕ) : ℝ :=
  Real.log (q : ℝ) + (d : ℝ) / 2 * Real.log (1 - 1 / (q : ℝ))

/-- High-probability `q`-colorability of `G ~ 𝒢_{n,d}` along admissible `n`. -/
@[expose] def IsColorableWHP (d q : ℕ) : Prop :=
  Tendsto (fun n ↦ (rrgMeasure d n).real
      {G : SimpleGraph (Fin n) | 0 < (canonicalPartitionFn (pottsKernel d q) G 0).re})
    (admissibleFilter d) (𝓝 1)

/-- The joint simplicity-and-colorability probability `c = ℙ_{CM}(m simple ∧ Z(m) > 0)`. -/
@[expose] noncomputable def simpleColorableProb (d n q : ℕ) : ℝ :=
  (cmMeasure d n).real {m | SimpleGraph.IsSimplePairing m ∧ 0 < coloringCountPairing (q := q) m}

/-- Point mass function of the quenched proper-coloring law `ℙ_col` on `(m, σ)`. -/
@[expose] noncomputable def quenchedColoringPMF (d n q : ℕ)
    (p : RegPairing d n × (Fin n → Fin q)) : ℝ :=
  if p.1 ∈ simpleColorablePairingsFinset d n q ∧ IsProperPairingColoring p.1 p.2 then
    1 / ((#(simpleColorablePairingsFinset d n q) : ℝ) * (coloringCountPairing (q := q) p.1 : ℝ))
  else 0

/-- The quenched proper-coloring measure `ℙ_col` on `RegPairing d n × (Fin n → Fin q)`. -/
@[expose] noncomputable def quenchedColoringMeasure (d n q : ℕ) :
    Measure (RegPairing d n × (Fin n → Fin q)) :=
  Measure.sum fun p ↦ ENNReal.ofReal (quenchedColoringPMF d n q p) • Measure.dirac p

/-- Point mass function of the planted coloring pairing law `ℚ̂_n` on `(m, σ)`. -/
@[expose] noncomputable def plantedColoringPairingPMF (d n q : ℕ)
    (p : RegPairing d n × (Fin n → Fin q)) : ℝ :=
  if p ∈ properPairingColoringsFinset d n q then
    1 / (#(properPairingColoringsFinset d n q) : ℝ)
  else 0

/-- The planted coloring pairing measure `ℚ̂_n` on `RegPairing d n × (Fin n → Fin q)`. -/
@[expose] noncomputable def plantedColoringPairingMeasure (d n q : ℕ) :
    Measure (RegPairing d n × (Fin n → Fin q)) :=
  Measure.sum fun p ↦ ENNReal.ofReal (plantedColoringPairingPMF d n q p) • Measure.dirac p

/-- The likelihood ratio `f = dℙ_col / dℚ̂_n` on `(m, σ)` (Eq. `eq:hard-coloring-likelihood`). -/
@[expose] noncomputable def coloringLikelihoodRatio (d n q : ℕ)
    (p : RegPairing d n × (Fin n → Fin q)) : ℝ :=
  if p.1 ∈ simpleColorablePairingsFinset d n q then
    (#(properPairingColoringsFinset d n q) : ℝ) /
      ((#(simpleColorablePairingsFinset d n q) : ℝ) * (coloringCountPairing (q := q) p.1 : ℝ))
  else 0

/-- On any pairing `m`, `IsProperPairingColoring m σ` holds iff `pottsMonoCountPairing m σ = 0`. -/
theorem isProperPairingColoring_iff_pottsMonoCountPairing_eq_zero {d n q : ℕ}
    {m : RegPairing d n} (σ : Fin n → Fin q) :
    IsProperPairingColoring m σ ↔ pottsMonoCountPairing m σ = 0 := by
  rw [pottsMonoCountPairing, Finset.sum_eq_zero_iff]
  exact ⟨fun h e he ↦ by rcases mem_pairingEdges_iff.mp he with ⟨x, rfl⟩; simp [h x],
    fun h x heq ↦ by simpa [heq] using h s(x, m x) (mem_pairingEdges_iff.mpr ⟨x, rfl⟩)⟩

/-- On a simple pairing `m`, `IsProperPairingColoring m σ` agrees with proper coloring of
`pairingToSimpleGraph m`. -/
theorem isProperPairingColoring_iff_simpleGraph {d n q : ℕ} {m : RegPairing d n}
    (hm : SimpleGraph.IsSimplePairing m) (σ : Fin n → Fin q) :
    IsProperPairingColoring m σ ↔
      ∀ u v : Fin n, (SimpleGraph.pairingToSimpleGraph m).Adj u v → σ u ≠ σ v :=
  ⟨fun h u v huv ↦ by
      rcases hm.pairingToSimpleGraph_adj.mp huv with ⟨j, hj⟩; simpa [hj] using h ⟨u, j⟩,
   fun h x ↦ h x.1 (m x).1 (hm.pairingToSimpleGraph_adj.mpr ⟨x.2, rfl⟩)⟩

/-- `(coloringCountPairing m : ℂ)` equals `pottsPartitionFnPairing m q 0`. -/
theorem coloringCountPairing_eq_pottsPartitionFnPairing {d n q : ℕ} (m : RegPairing d n) :
    (coloringCountPairing (q := q) m : ℂ) = pottsPartitionFnPairing m q 0 := by
  rw [coloringCountPairing, Finset.card_filter, Nat.cast_sum, pottsPartitionFnPairing]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  by_cases h : IsProperPairingColoring m σ
  · simp [h, (isProperPairingColoring_iff_pottsMonoCountPairing_eq_zero σ).mp h]
  · simp [h, zero_pow (mt (isProperPairingColoring_iff_pottsMonoCountPairing_eq_zero σ).mpr h)]

/-- On a simple pairing `m` (`q ≥ 2`), `(coloringCountPairing m : ℝ)` equals
`(canonicalPartitionFn (pottsKernel d q) (pairingToSimpleGraph m) 0).re`. -/
theorem coloringCountPairing_eq_canonical_re {d n q : ℕ} (hq : 2 ≤ q) {m : RegPairing d n}
    (hm : SimpleGraph.IsSimplePairing m) :
    (coloringCountPairing (q := q) m : ℝ) =
      (canonicalPartitionFn (pottsKernel d q) (SimpleGraph.pairingToSimpleGraph m) 0).re := by
  have hβ : (q : ℂ) - 1 + (0 : ℂ) ≠ 0 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    exact_mod_cast (show (q : ℝ) - 1 + 0 ≠ 0 by linarith)
  have hC : (coloringCountPairing (q := q) m : ℂ) =
      canonicalPartitionFn (pottsKernel d q) (SimpleGraph.pairingToSimpleGraph m) 0 := by
    rw [coloringCountPairing_eq_pottsPartitionFnPairing,
      pottsPartitionFnPairing_eq_of_isSimplePairing hm q 0,
      pottsPartitionFn_eq_canonical (by omega) hm.pairingToSimpleGraph_mem_prescribedDegreeSet hβ]
  simpa using congrArg Complex.re hC

/-- For `q ≥ 2`, `((pottsKernel d q).φ 0).re = coloringBethePhi d q`. -/
theorem pottsPhi_zero_re (d : ℕ) {q : ℕ} (hq : 2 ≤ q) :
    ((pottsKernel d q).φ 0).re = coloringBethePhi d q := by
  have hq0 : (0 : ℝ) < (q : ℝ) := by positivity
  have h1 : (0 : ℝ) < 1 - 1 / (q : ℝ) := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    rw [sub_pos, div_lt_one hq0]; linarith
  have hrew : (((q : ℂ) - 1 + 0) / (q : ℂ)) = ((1 - 1 / (q : ℝ) : ℝ) : ℂ) := by
    have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hqC]; ring
  dsimp only [pottsKernel, pottsPhi]; rw [coloringBethePhi, hrew, ← Complex.ofReal_log h1.le]
  simp [Complex.log_re]

/-- Expected number of proper colorings under `cmMeasure d n` equals
`#(properPairingColoringsFinset d n q) / #(pairingFinset (RegHalfEdge d n))`. -/
theorem integral_coloringCountPairing_cmMeasure {d n q : ℕ} :
    ∫ m, (coloringCountPairing (q := q) m : ℝ) ∂cmMeasure d n =
      (#(properPairingColoringsFinset d n q) : ℝ) /
        (#(SimpleGraph.pairingFinset (RegHalfEdge d n)) : ℝ) := by
  rw [cmMeasure, SimpleGraph.configPairingMeasure_def, Finset.integral_uniformOn_finset,
    smul_eq_mul, inv_mul_eq_div]
  congr 1
  rw [show #(properPairingColoringsFinset d n q) =
      ∑ m ∈ SimpleGraph.pairingFinset (RegHalfEdge d n), coloringCountPairing (q := q) m by
    rw [properPairingColoringsFinset, Finset.card_filter, Finset.sum_product]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [coloringCountPairing, Finset.card_filter],
    Nat.cast_sum]

/-- Integral under `rrgMeasure d n` equals the uniform average over `simplePairingsFinset d n`. -/
theorem integral_rrgMeasure_eq_avg_simplePairings {d n : ℕ} (F : SimpleGraph (Fin n) → ℝ) :
    ∫ G, F G ∂rrgMeasure d n = (#(simplePairingsFinset d n) : ℝ)⁻¹ *
      ∑ m ∈ simplePairingsFinset d n, F (SimpleGraph.pairingToSimpleGraph m) := by
  classical
  let D : Finset (SimpleGraph (Fin n)) :=
    (Set.toFinite (SimpleGraph.prescribedDegreeSet (fun _ : Fin n ↦ d))).toFinset
  have hDcoe : (D : Set (SimpleGraph (Fin n))) = SimpleGraph.prescribedDegreeSet (fun _ ↦ d) :=
    (Set.toFinite _).coe_toFinset
  have hmaps : Set.MapsTo (SimpleGraph.pairingToSimpleGraph (V := Fin n) (d := fun _ ↦ d))
      (simplePairingsFinset d n : Set (RegPairing d n)) (D : Set (SimpleGraph (Fin n))) :=
    fun _ hm ↦ hDcoe ▸
      (Finset.mem_filter.mp (Finset.mem_coe.mp hm)).2.pairingToSimpleGraph_mem_prescribedDegreeSet
  have hfib (G : SimpleGraph (Fin n)) (hG : G ∈ D) :
      #((simplePairingsFinset d n).filter fun m ↦ SimpleGraph.pairingToSimpleGraph m = G) =
        (d ! : ℕ) ^ n := by
    have heq : (simplePairingsFinset d n).filter (fun m ↦ SimpleGraph.pairingToSimpleGraph m = G) =
        SimpleGraph.simplePairingFiber (fun _ : Fin n ↦ d) G := by
      ext m; simp only [simplePairingsFinset, Finset.mem_filter, SimpleGraph.mem_pairingFinset,
        SimpleGraph.mem_simplePairingFiber]
      exact ⟨fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1.isPairing, h1⟩, h2⟩⟩
    rw [heq, SimpleGraph.card_simplePairingFiber (hDcoe ▸ Finset.mem_coe.mp hG)]
    simp [Finset.prod_const]
  have hScard : #(simplePairingsFinset d n) = #D * (d ! : ℕ) ^ n := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfib,
      Finset.sum_const, smul_eq_mul]
  have hsum : ∑ m ∈ simplePairingsFinset d n, F (SimpleGraph.pairingToSimpleGraph m) =
      (((d ! : ℕ) ^ n : ℕ) : ℝ) * ∑ G ∈ D, F G := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := SimpleGraph.pairingToSimpleGraph) hmaps,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun G hG ↦ by
      rw [Finset.sum_congr rfl fun m hm ↦ by rw [(Finset.mem_filter.mp hm).2],
        Finset.sum_const, nsmul_eq_mul, hfib G hG]
  rw [rrgMeasure, SimpleGraph.uniformPrescribedDegreeMeasure_def, ← hDcoe,
    Finset.integral_uniformOn_finset, smul_eq_mul, hScard, hsum, Nat.cast_mul, mul_inv,
    mul_comm ((#D : ℝ)⁻¹), mul_assoc,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (pow_ne_zero n (Nat.factorial_ne_zero d))), mul_comm]

/-- Probability under `rrgMeasure d n` equals the fraction of `simplePairingsFinset d n`. -/
theorem rrgMeasure_real_eq_card_simplePairings {d n : ℕ} (A : Set (SimpleGraph (Fin n)))
    [DecidablePred (· ∈ A)] :
    (rrgMeasure d n).real A =
      (#((simplePairingsFinset d n).filter fun m ↦ SimpleGraph.pairingToSimpleGraph m ∈ A) : ℝ) /
        (#(simplePairingsFinset d n) : ℝ) := by
  have h := integral_rrgMeasure_eq_avg_simplePairings (d := d) (n := n)
    (A.indicator (1 : SimpleGraph (Fin n) → ℝ))
  rw [integral_indicator_one (Set.toFinite A).measurableSet] at h
  rw [h, inv_mul_eq_div]; congr 1; rw [Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by
    by_cases hm : SimpleGraph.pairingToSimpleGraph m ∈ A <;> simp [Set.indicator, hm]

/-- `simpleColorableProb d n q` equals `#(simpleColorablePairingsFinset) / #(pairingFinset)`. -/
theorem simpleColorableProb_eq_div (d n q : ℕ) :
    simpleColorableProb d n q = (#(simpleColorablePairingsFinset d n q) : ℝ) /
      (#(SimpleGraph.pairingFinset (RegHalfEdge d n)) : ℝ) := by
  rw [simpleColorableProb, cmMeasure, SimpleGraph.configPairingMeasure_def, measureReal_def,
    show ({m : RegPairing d n | SimpleGraph.IsSimplePairing m ∧
        0 < coloringCountPairing (q := q) m} : Set _) = ((Finset.univ.filter fun m : RegPairing d n
        ↦ SimpleGraph.IsSimplePairing m ∧ 0 < coloringCountPairing (q := q) m) : Set _) by
      ext; simp, ProbabilityTheory.uniformOn_apply_finset, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  congr 1; exact congrArg (Nat.cast (R := ℝ)) (congrArg Finset.card (by
    ext m; simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      simpleColorablePairingsFinset, simplePairingsFinset, SimpleGraph.mem_pairingFinset]; tauto))

/-- Simplicity probability in terms of the sizes of the two pairing spaces. -/
theorem simplicity_prob_eq_card_ratio (d n : ℕ) :
    (cmMeasure d n).real {m | SimpleGraph.IsSimplePairing m} =
    (#(simplePairingsFinset d n) : ℝ) / (#(SimpleGraph.pairingFinset (RegHalfEdge d n)) : ℝ) := by
  classical
  rw [cmMeasure, SimpleGraph.configPairingMeasure_def, measureReal_def,
    show ({m : RegPairing d n | SimpleGraph.IsSimplePairing m} : Set _) =
      ((Finset.univ.filter fun m : RegPairing d n ↦ SimpleGraph.IsSimplePairing m) : Set _) by
      ext; simp, ProbabilityTheory.uniformOn_apply_finset, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  congr 1; exact congrArg (Nat.cast (R := ℝ)) (congrArg Finset.card (by
    ext m; simp [simplePairingsFinset]))

/-- Factorization `simpleColorableProb = ℙ_{CM}(simple) * ℙ_{𝒢_{n,d}}(colorable)`. -/
theorem simpleColorableProb_eq_mul {d n q : ℕ} (hq : 2 ≤ q) :
    simpleColorableProb d n q = (cmMeasure d n).real {m | SimpleGraph.IsSimplePairing m} *
      (rrgMeasure d n).real
        {G : SimpleGraph (Fin n) | 0 < (canonicalPartitionFn (pottsKernel d q) G 0).re} := by
  classical
  rw [simpleColorableProb_eq_div, rrgMeasure_real_eq_card_simplePairings]
  have hfilt : (simplePairingsFinset d n).filter (fun m ↦ SimpleGraph.pairingToSimpleGraph m ∈
      {G : SimpleGraph (Fin n) | 0 < (canonicalPartitionFn (pottsKernel d q) G 0).re}) =
      simpleColorablePairingsFinset d n q := by
    ext m; simp only [Finset.mem_filter, Set.mem_ofPred_eq, simpleColorablePairingsFinset]
    exact and_congr_right fun hm ↦ by
      rw [← coloringCountPairing_eq_canonical_re hq (Finset.mem_filter.mp hm).2]; exact Nat.cast_pos
  rw [simplicity_prob_eq_card_ratio, hfilt]
  by_cases h0 : #(simplePairingsFinset d n) = 0
  · have hsc0 : #(simpleColorablePairingsFinset d n q) = 0 :=
      Nat.eq_zero_of_le_zero (h0 ▸ Finset.card_le_card (Finset.filter_subset _ _))
    simp [h0, hsc0]
  · field_simp [Nat.cast_ne_zero.mpr h0]

/-- Combining `simplicity_prob_lower` and `IsColorableWHP`, `simpleColorableProb d n q` is
bounded below by a positive constant eventually along `admissibleFilter d`. -/
theorem exists_simpleColorableProb_lower {d q : ℕ} (hd : 3 ≤ d) (hq : 2 ≤ q)
    (hcol : IsColorableWHP d q) :
    ∃ cstar > 0, ∀ᶠ n in admissibleFilter d, cstar ≤ simpleColorableProb d n q := by
  obtain ⟨c₁, hc₁, hsimp⟩ := simplicity_prob_lower hd
  refine ⟨c₁ / 2, half_pos hc₁, ?_⟩
  filter_upwards [(Filter.eventually_inf_principal.mpr hsimp : ∀ᶠ n in admissibleFilter d, _),
      hcol.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n h1 h2
  rw [simpleColorableProb_eq_mul hq]; nlinarith

/-- Nonnegativity of `quenchedColoringPMF`. -/
theorem quenchedColoringPMF_nonneg (d n q : ℕ) (p : RegPairing d n × (Fin n → Fin q)) :
    0 ≤ quenchedColoringPMF d n q p := by unfold quenchedColoringPMF; split_ifs <;> positivity

/-- Nonnegativity of `plantedColoringPairingPMF`. -/
theorem plantedColoringPairingPMF_nonneg (d n q : ℕ) (p : RegPairing d n × (Fin n → Fin q)) :
    0 ≤ plantedColoringPairingPMF d n q p := by
  unfold plantedColoringPairingPMF; split_ifs <;> positivity

/-- Whenever there exists a simple `q`-colorable pairing, `quenchedColoringPMF` sums to `1`. -/
theorem sum_quenchedColoringPMF {d n q : ℕ} (hne : (simpleColorablePairingsFinset d n q).Nonempty) :
    ∑ p : RegPairing d n × (Fin n → Fin q), quenchedColoringPMF d n q p = 1 := by
  rw [Fintype.sum_prod_type]
  have hrow (m : RegPairing d n) : ∑ σ : Fin n → Fin q, quenchedColoringPMF d n q (m, σ) =
      if m ∈ simpleColorablePairingsFinset d n q then
        1 / (#(simpleColorablePairingsFinset d n q) : ℝ) else 0 := by
    by_cases hm : m ∈ simpleColorablePairingsFinset d n q
    · have hZpos : 0 < coloringCountPairing (q := q) m := (Finset.mem_filter.mp hm).2
      simp only [quenchedColoringPMF, hm, true_and, ↓reduceIte, ← Finset.sum_filter,
        Finset.sum_const, nsmul_eq_mul]
      change (coloringCountPairing (q := q) m : ℝ) * _ = _
      field_simp [Nat.cast_ne_zero.mpr hZpos.ne']
    · simp [quenchedColoringPMF, hm]
  simp_rw [hrow, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul]
  exact mul_one_div_cancel (Nat.cast_ne_zero.mpr hne.card_pos.ne')

/-- Whenever `properPairingColoringsFinset` is nonempty, `plantedColoringPairingPMF` sums to `1`. -/
theorem sum_plantedColoringPairingPMF {d n q : ℕ}
    (hne : (properPairingColoringsFinset d n q).Nonempty) :
    ∑ p : RegPairing d n × (Fin n → Fin q), plantedColoringPairingPMF d n q p = 1 := by
  simp only [plantedColoringPairingPMF, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  exact mul_one_div_cancel (Nat.cast_ne_zero.mpr hne.card_pos.ne')

/-- If `simpleColorablePairingsFinset` is nonempty, so is `properPairingColoringsFinset`. -/
theorem properPairingColoringsFinset_nonempty_of_simpleColorable {d n q : ℕ}
    (hne : (simpleColorablePairingsFinset d n q).Nonempty) :
    (properPairingColoringsFinset d n q).Nonempty := by
  obtain ⟨m, hm⟩ := hne; obtain ⟨σ, hσ⟩ := Finset.card_pos.mp (Finset.mem_filter.mp hm).2
  exact ⟨(m, σ), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1, Finset.mem_univ _⟩,
    (Finset.mem_filter.mp hσ).2⟩⟩

/-- Pointwise Radon–Nikodym identity `ℙ_col(p) = ℚ̂_n(p) * f(p)` (`eq:hard-coloring-likelihood`). -/
theorem quenchedColoringPMF_eq_planted_mul_likelihood {d n q : ℕ}
    (hne : (simpleColorablePairingsFinset d n q).Nonempty) (p : RegPairing d n × (Fin n → Fin q)) :
    quenchedColoringPMF d n q p =
      plantedColoringPairingPMF d n q p * coloringLikelihoodRatio d n q p := by
  have htot : (#(properPairingColoringsFinset d n q) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (properPairingColoringsFinset_nonempty_of_simpleColorable hne).card_pos.ne'
  unfold quenchedColoringPMF plantedColoringPairingPMF coloringLikelihoodRatio
  by_cases h1 : p.1 ∈ simpleColorablePairingsFinset d n q
  · by_cases h2 : IsProperPairingColoring p.1 p.2
    · have hmem : p ∈ properPairingColoringsFinset d n q := Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1,
          Finset.mem_univ _⟩, h2⟩
      simp only [h1, h2, and_self, ↓reduceIte, hmem]; field_simp [htot]
    · have hnot : p ∉ properPairingColoringsFinset d n q := fun hp ↦ h2 (Finset.mem_filter.mp hp).2
      simp [h1, h2, hnot]
  · simp [h1]

private lemma integral_measure_sum_dirac {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) (F : α → ℝ) :
    ∫ x, F x ∂(Measure.sum fun p ↦ ENNReal.ofReal (w p) • Measure.dirac p) = ∑ x, w x * F x := by
  have : IsFiniteMeasure (Measure.sum fun p : α ↦ ENNReal.ofReal (w p) • Measure.dirac p) :=
    ⟨by rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
        exact ENNReal.sum_lt_top.mpr fun _ _ ↦ by simp⟩
  rw [integral_fintype (Integrable.of_finite)]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [measureReal_def, Measure.sum_apply _ (MeasurableSet.singleton x), tsum_fintype,
    Finset.sum_eq_single x (fun y _ hne ↦ by
      simp [Measure.dirac_apply' _ (MeasurableSet.singleton _), hne])
      (fun h ↦ False.elim (h (Finset.mem_univ x)))]
  simp [ENNReal.toReal_ofReal (hw x)]

/-- Integral under `quenchedColoringMeasure` equals the finite sum weighted by
`quenchedColoringPMF`. -/
theorem integral_quenchedColoringMeasure {d n q : ℕ} (F : RegPairing d n × (Fin n → Fin q) → ℝ) :
    ∫ p, F p ∂quenchedColoringMeasure d n q = ∑ p, quenchedColoringPMF d n q p * F p :=
  integral_measure_sum_dirac _ (quenchedColoringPMF_nonneg d n q) F

/-- Real measure of a set under `quenchedColoringMeasure`. -/
theorem quenchedColoringMeasure_real {d n q : ℕ} (s : Set (RegPairing d n × (Fin n → Fin q)))
    [DecidablePred (· ∈ s)] :
    (quenchedColoringMeasure d n q).real s =
      ∑ p ∈ Finset.univ.filter (· ∈ s), quenchedColoringPMF d n q p := by
  have h := integral_quenchedColoringMeasure (d := d) (n := n) (q := q)
    (s.indicator (1 : RegPairing d n × (Fin n → Fin q) → ℝ))
  rw [integral_indicator_one MeasurableSet.of_discrete] at h; rw [h, Finset.sum_filter]
  exact Finset.sum_congr rfl fun p _ ↦ by by_cases hp : p ∈ s <;> simp [Set.indicator, hp]

/-- Integral under `plantedColoringPairingMeasure` equals the finite sum weighted by
`plantedColoringPairingPMF`. -/
theorem integral_plantedColoringPairingMeasure {d n q : ℕ}
    (F : RegPairing d n × (Fin n → Fin q) → ℝ) :
    ∫ p, F p ∂plantedColoringPairingMeasure d n q = ∑ p, plantedColoringPairingPMF d n q p * F p :=
  integral_measure_sum_dirac _ (plantedColoringPairingPMF_nonneg d n q) F

/-- Explicit formula for `gibbsProb (pottsKernel d q) G 0`: uniform over proper colorings when `G`
is `q`-colorable, and uniform over all colorings otherwise. -/
theorem gibbsProb_potts_zero_eq {d n q : ℕ} (hq : 2 ≤ q) (G : SimpleGraph (Fin n))
    (σ : Fin n → Fin q) :
    letI := Classical.decRel G.Adj
    let C := Finset.univ.filter fun τ : Fin n → Fin q ↦ ∀ u v, G.Adj u v → τ u ≠ τ v
    gibbsProb (pottsKernel d q) G 0 σ =
      if #C = 0 then 1 / ((q : ℝ) ^ n) else if σ ∈ C then 1 / (#C : ℝ) else 0 := by
  classical
  intro C
  have hq0 : (0 : ℝ) < (q : ℝ) := by positivity
  have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ (q : ℝ) by exact_mod_cast hq]
  have hβC : (q : ℂ) - 1 + (0 : ℂ) ≠ 0 := by exact_mod_cast (show (q : ℝ) - 1 + 0 ≠ 0 by linarith)
  set c_pre : ℝ := (1 / (q : ℝ)) ^ n * ((q : ℝ) / ((q : ℝ) - 1)) ^ #G.edgeFinset
  have hc_pos : 0 < c_pre := by positivity
  have hw (τ : Fin n → Fin q) :
      (normConfigWeight (pottsKernel d q) G 0 τ).re = if τ ∈ C then c_pre else 0 := by
    have hπ (a : Fin q) : (pottsKernel d q).π 0 a = ((1 / (q : ℝ) : ℝ) : ℂ) := by
      rw [pottsKernel_π d (by omega) hβC]; push_cast; rfl
    have hM (a b : Fin q) : (pottsKernel d q).M 0 a b =
        ((if a = b then (0 : ℝ) else (q : ℝ) / ((q : ℝ) - 1) : ℝ) : ℂ) := by
      rw [pottsKernel_M d (by omega) hβC]; by_cases hab : a = b <;> simp [hab]
    have hCeq : normConfigWeight (pottsKernel d q) G 0 τ = ((if τ ∈ C then c_pre else 0 : ℝ) : ℂ) :=
      by
      rw [normConfigWeight]; simp only [hπ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hprod : (∏ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ (pottsKernel d q).M 0 (τ u) (τ v),
            fun _ _ ↦ (pottsKernel d q).M_symm 0 _ _⟩ e) =
          if τ ∈ C then (((q : ℝ) / ((q : ℝ) - 1) : ℝ) : ℂ) ^ #G.edgeFinset else 0 := by
        by_cases hτ : τ ∈ C
        · rw [ite_eq_left hτ, ← Finset.prod_const]; refine Finset.prod_congr rfl fun e he ↦ ?_
          rw [SimpleGraph.mem_edgeFinset] at he
          induction e using Sym2.ind with | _ u v => simp [hM, (Finset.mem_filter.mp hτ).2 u v he]
        · rw [ite_eq_right hτ]
          have ⟨u, v, huv, heq⟩ : ∃ u v, G.Adj u v ∧ τ u = τ v := by
            by_contra hall; push Not at hall
            exact hτ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
          exact Finset.prod_eq_zero (SimpleGraph.mem_edgeFinset (e := s(u, v)).mpr huv)
            (by simp [hM, heq])
      rw [hprod]; split_ifs <;> [ (simp only [c_pre]; push_cast; rfl); simp ]
    rw [hCeq, Complex.ofReal_re]
  have hZ : (normPartitionFn (pottsKernel d q) G 0).re = c_pre * (#C : ℝ) := by
    rw [normPartitionFn, Complex.re_sum]
    simp_rw [hw, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [gibbsProb, Complex.ofReal_zero, hZ, hw σ]
  by_cases hC0 : #C = 0
  · simp [hC0, Fintype.card_fin]
  · rw [ite_eq_right (mul_ne_zero hc_pos.ne' (Nat.cast_ne_zero.mpr hC0)), ite_eq_right hC0]
    split_ifs <;> [field_simp [hc_pos.ne', Nat.cast_ne_zero.mpr hC0]; simp]

/-- Color symmetry: for every graph `G` and `q ≥ 2`, the single-vertex marginal of
`gibbsProb (pottsKernel d q) G 0` is identically `1 / q`. -/
theorem marginal1_gibbsProb_potts_zero {d n q : ℕ} (hq : 2 ≤ q) (G : SimpleGraph (Fin n))
    (u : Fin n) (a : Fin q) :
    marginal1 (gibbsProb (pottsKernel d q) G 0) u a = 1 / (q : ℝ) := by
  classical
  have hinv (b : Fin q) : marginal1 (gibbsProb (pottsKernel d q) G 0) u a =
      marginal1 (gibbsProb (pottsKernel d q) G 0) u b := by
    let sw : (Fin n → Fin q) ≃ (Fin n → Fin q) := Equiv.piCongrRight fun _ ↦ Equiv.swap a b
    have hgibbs (σ : Fin n → Fin q) :
        gibbsProb (pottsKernel d q) G 0 (sw σ) = gibbsProb (pottsKernel d q) G 0 σ := by
      simp only [gibbsProb_potts_zero_eq hq G]
      have hiff : (sw σ ∈ Finset.univ.filter fun τ : Fin n → Fin q ↦ ∀ x y, G.Adj x y → τ x ≠ τ y) ↔
          (σ ∈ Finset.univ.filter fun τ : Fin n → Fin q ↦ ∀ x y, G.Adj x y → τ x ≠ τ y) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, sw, Equiv.piCongrRight_apply]
        exact forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦ (Equiv.swap a b).injective.ne_iff
      simp only [hiff]
    exact Finset.sum_bij (fun σ _ ↦ sw σ)
      (fun σ hσ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simp [sw, (Finset.mem_filter.mp hσ).2]⟩) (fun _ _ _ _ h ↦ sw.injective h)
      (fun τ hτ ↦ ⟨sw τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simp [sw, (Finset.mem_filter.mp hτ).2]⟩, by ext v; simp [sw]⟩) (fun σ _ ↦ (hgibbs σ).symm)
  have hsum : ∑ b : Fin q, marginal1 (gibbsProb (pottsKernel d q) G 0) u b = 1 := by
    simp only [marginal1]
    rw [Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun σ : Fin n → Fin q ↦ σ u) (f := fun σ ↦ gibbsProb (pottsKernel d q) G 0 σ)
      (fun _ _ ↦ Finset.mem_univ _)]
    have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩; exact sum_gibbsProb (pottsKernel d q) G 0
  have hconst : ∑ b : Fin q, marginal1 (gibbsProb (pottsKernel d q) G 0) u b =
      (q : ℝ) * marginal1 (gibbsProb (pottsKernel d q) G 0) u a := by
    rw [Finset.sum_congr rfl fun b _ ↦ (hinv b).symm, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [hconst] at hsum; field_simp [Nat.cast_ne_zero.mpr (by omega : q ≠ 0)]; linarith

end ColoringLaws

/-! ### 2. Uncolored Half-Edge Switch Kernel, Hellinger Identity, and IBP -/

section SwitchKernel

/-- The uncolored half-edge switch at `(i, j)` defined by conjugating `m` by `Equiv.swap i j`. -/
@[expose] def switchPairing {d n : ℕ} (m : RegPairing d n) (i j : RegHalfEdge d n) :
    RegPairing d n :=
  (Equiv.swap i j).permCongr m

/-- Ordered pairs `(i, j)` of distinct half-edges in `RegHalfEdge d n`. -/
@[expose] def distinctHalfEdgePairs (d n : ℕ) : Finset (RegHalfEdge d n × RegHalfEdge d n) :=
  Finset.univ.filter fun p ↦ p.1 ≠ p.2

/-- Color-preserving half-edge switch step: accepts `switchPairing m i j` when `σ` remains proper,
otherwise stays at `m`. -/
@[expose] def colorSwitchStep {d n q : ℕ} (m : RegPairing d n) (σ : Fin n → Fin q)
    (i j : RegHalfEdge d n) : RegPairing d n :=
  if IsProperPairingColoring (switchPairing m i j) σ then switchPairing m i j else m

/-- Transition operator `𝒦 Ψ` of the color-preserving half-edge switch chain. -/
@[expose] noncomputable def colorSwitchKernelOp (d n q : ℕ)
    (Ψ : RegPairing d n × (Fin n → Fin q) → ℝ) (p : RegPairing d n × (Fin n → Fin q)) : ℝ :=
  (#(distinctHalfEdgePairs d n) : ℝ)⁻¹ *
    ∑ qp ∈ distinctHalfEdgePairs d n, Ψ (colorSwitchStep p.1 p.2 qp.1 qp.2, p.2)

/-- Dirichlet form `ℰ_{ℚ̂_n}(g, g)` of the color-preserving switch kernel `𝒦` under `ℚ̂_n`. -/
@[expose] noncomputable def plantedDirichletForm (d n q : ℕ)
    (g : RegPairing d n × (Fin n → Fin q) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ p : RegPairing d n × (Fin n → Fin q), plantedColoringPairingPMF d n q p *
    ((#(distinctHalfEdgePairs d n) : ℝ)⁻¹ *
      ∑ qp ∈ distinctHalfEdgePairs d n, (g (colorSwitchStep p.1 p.2 qp.1 qp.2, p.2) - g p) ^ 2)

/-- `switchPairing · i j` is an involution for every fixed `(i, j)`. -/
theorem switchPairing_involutive {d n : ℕ} (m : RegPairing d n) (i j : RegHalfEdge d n) :
    switchPairing (switchPairing m i j) i j = m := Equiv.ext fun x ↦ by simp [switchPairing]

/-- `switchPairing` preserves `SimpleGraph.IsPairing`. -/
theorem isPairing_switchPairing_iff {d n : ℕ} (m : RegPairing d n) (i j : RegHalfEdge d n) :
    SimpleGraph.IsPairing (switchPairing m i j) ↔ SimpleGraph.IsPairing m :=
  SimpleGraph.isPairing_permCongr_iff (Equiv.swap i j) m

/-- When `m i = j`, `switchPairing m i j = m`. -/
theorem switchPairing_eq_self_of_apply {d n : ℕ} {m : RegPairing d n}
    (hm : SimpleGraph.IsPairing m) {i j : RegHalfEdge d n} (hij : m i = j) :
    switchPairing m i j = m := by
  refine Equiv.ext fun x ↦ ?_
  simp only [switchPairing, Equiv.permCongr_apply, Equiv.symm_swap]
  by_cases hx1 : x = i
  · subst hx1; rw [Equiv.swap_apply_left, ← hij, hm.apply_apply, Equiv.swap_apply_left]
  by_cases hx2 : x = j
  · subst hx2; rw [Equiv.swap_apply_right, hij, Equiv.swap_apply_right, ← hij, hm.apply_apply]
  rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2,
    Equiv.swap_apply_of_ne_of_ne (fun h ↦ hx2 (by rw [← hij, ← h, hm.apply_apply]))
      (fun h ↦ hx1 (m.injective (h.trans hij.symm)))]

/-- Explicit action of `switchPairing m i j` when `m i ≠ j`. -/
theorem switchPairing_apply {d n : ℕ} {m : RegPairing d n} (hm : SimpleGraph.IsPairing m)
    {i j : RegHalfEdge d n} (hmi : m i ≠ j) :
    switchPairing m i j i = m j ∧ switchPairing m i j j = m i ∧
    switchPairing m i j (m i) = j ∧ switchPairing m i j (m j) = i ∧
    ∀ x, x ≠ i → x ≠ j → x ≠ m i → x ≠ m j → switchPairing m i j x = m x := by
  have hmj_i : m j ≠ i := fun h ↦ hmi (by rw [← h, hm.apply_apply])
  refine ⟨by simp [switchPairing, Equiv.swap_apply_of_ne_of_ne hmj_i (hm.apply_ne j)],
    by simp [switchPairing, Equiv.swap_apply_of_ne_of_ne (hm.apply_ne i) hmi],
    by simp [switchPairing, Equiv.swap_apply_of_ne_of_ne (hm.apply_ne i) hmi, hm.apply_apply],
    by simp [switchPairing, Equiv.swap_apply_of_ne_of_ne hmj_i (hm.apply_ne j), hm.apply_apply],
    fun x hxi hxj hxmi hxmj ↦ by
      have h1 : m x ≠ i := fun h ↦ hxmi (by rw [← h, hm.apply_apply])
      have h2 : m x ≠ j := fun h ↦ hxmj (by rw [← h, hm.apply_apply])
      simp [switchPairing, Equiv.swap_apply_of_ne_of_ne hxi hxj,
        Equiv.swap_apply_of_ne_of_ne h1 h2]⟩

/-- `colorSwitchStep · σ i j` is an involution on pairings for which `σ` is proper. -/
theorem colorSwitchStep_involutive {d n q : ℕ} {m : RegPairing d n} {σ : Fin n → Fin q}
    (hprop : IsProperPairingColoring m σ) (i j : RegHalfEdge d n) :
    colorSwitchStep (colorSwitchStep m σ i j) σ i j = m := by
  by_cases h1 : IsProperPairingColoring (switchPairing m i j) σ <;>
    simp [colorSwitchStep, h1, switchPairing_involutive, hprop]

/-- `colorSwitchStep` preserves membership in `properPairingColoringsFinset`. -/
theorem colorSwitchStep_mem_proper {d n q : ℕ} {p : RegPairing d n × (Fin n → Fin q)}
    (hp : p ∈ properPairingColoringsFinset d n q) (i j : RegHalfEdge d n) :
    (colorSwitchStep p.1 p.2 i j, p.2) ∈ properPairingColoringsFinset d n q := by
  have hm := SimpleGraph.mem_pairingFinset.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  unfold colorSwitchStep; split_ifs with h1
  · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨SimpleGraph.mem_pairingFinset.mpr ((isPairing_switchPairing_iff p.1 i j).mpr hm),
        Finset.mem_univ _⟩, h1⟩
  · exact hp

/-- When `σ i.1 = σ j.1`, `σ` is proper for `switchPairing m i j` iff `σ` is proper for `m`. -/
theorem isProperPairingColoring_switchPairing_iff_of_same_color {d n q : ℕ}
    {m : RegPairing d n} (hm : SimpleGraph.IsPairing m) {σ : Fin n → Fin q}
    {i j : RegHalfEdge d n} (hcol : σ i.1 = σ j.1) :
    IsProperPairingColoring (switchPairing m i j) σ ↔ IsProperPairingColoring m σ := by
  by_cases hmi : m i = j; · rw [switchPairing_eq_self_of_apply hm hmi]
  obtain ⟨ha1, ha2, ha3, ha4, ha5⟩ := switchPairing_apply hm hmi
  constructor <;> intro h x
  · by_cases hx1 : x = i; · subst hx1; simpa [hcol, ha2] using h j
    by_cases hx2 : x = j; · subst hx2; simpa [← hcol, ha1] using h i
    by_cases hx3 : x = m i; · subst hx3; simpa [hm.apply_apply, hcol, ha3] using h (m i)
    by_cases hx4 : x = m j; · subst hx4; simpa [hm.apply_apply, ← hcol, ha4] using h (m j)
    simpa [ha5 x hx1 hx2 hx3 hx4] using h x
  · by_cases hx1 : x = i; · subst hx1; simpa [hcol, ha1] using h j
    by_cases hx2 : x = j; · subst hx2; simpa [← hcol, ha2] using h i
    by_cases hx3 : x = m i; · subst hx3; simpa [ha3, ← hcol, hm.apply_apply] using h (m i)
    by_cases hx4 : x = m j; · subst hx4; simpa [ha4, hcol, hm.apply_apply] using h (m j)
    simpa [ha5 x hx1 hx2 hx3 hx4] using h x

/-- **Exact switch Hellinger identity (`eq:hard-coloring-hellinger-switch`)**: for a pairing `m`,
half-edges `i, j`, `m' = switchPairing m i j`, and any color `a : Fin q`, the count `W_a` of
proper colorings with `σ i.1 = σ j.1 = a` is invariant and satisfies
`W_a (Z(m)^(-1/2) - Z(m')^(-1/2))² = (√(W_a/Z(m)) - √(W'_a/Z(m')))²`. -/
theorem hard_coloring_hellinger_switch {d n q : ℕ} {m : RegPairing d n}
    (hm : SimpleGraph.IsPairing m) (i j : RegHalfEdge d n) (a : Fin q) :
    let m' := switchPairing m i j
    let W_a := #(Finset.univ.filter fun σ : Fin n → Fin q ↦
      IsProperPairingColoring m σ ∧ σ i.1 = a ∧ σ j.1 = a)
    let W'_a := #(Finset.univ.filter fun σ : Fin n → Fin q ↦
      IsProperPairingColoring m' σ ∧ σ i.1 = a ∧ σ j.1 = a)
    W_a = W'_a ∧
      (0 < coloringCountPairing (q := q) m → 0 < coloringCountPairing (q := q) m' →
        (W_a : ℝ) * (1 / Real.sqrt (coloringCountPairing (q := q) m : ℝ) -
            1 / Real.sqrt (coloringCountPairing (q := q) m' : ℝ)) ^ 2 =
          (Real.sqrt ((W_a : ℝ) / (coloringCountPairing (q := q) m : ℝ)) -
            Real.sqrt ((W'_a : ℝ) / (coloringCountPairing (q := q) m' : ℝ))) ^ 2) := by
  intro m' W_a W'_a
  have hW : W_a = W'_a := congrArg Finset.card (by
    ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hp, h1, h2⟩ ↦ ⟨(isProperPairingColoring_switchPairing_iff_of_same_color hm
        (h1.trans h2.symm)).mpr hp, h1, h2⟩,
      fun ⟨hp, h1, h2⟩ ↦ ⟨(isProperPairingColoring_switchPairing_iff_of_same_color hm
        (h1.trans h2.symm)).mp hp, h1, h2⟩⟩)
  refine ⟨hW, fun _ _ ↦ ?_⟩
  rw [← hW, Real.sqrt_div (Nat.cast_nonneg W_a), Real.sqrt_div (Nat.cast_nonneg W_a)]
  linear_combination (1 / Real.sqrt (coloringCountPairing (q := q) m : ℝ) -
    1 / Real.sqrt (coloringCountPairing (q := q) m' : ℝ)) ^ 2 *
    (Real.sq_sqrt (Nat.cast_nonneg W_a)).symm

/-- Reversibility of `colorSwitchStep` with respect to `plantedColoringPairingPMF`. -/
theorem plantedColoringPairingPMF_switch_reversibility {d n q : ℕ}
    (G : RegPairing d n × (Fin n → Fin q) → RegPairing d n × (Fin n → Fin q) → ℝ) :
    ∑ p : RegPairing d n × (Fin n → Fin q), ∑ qp ∈ distinctHalfEdgePairs d n,
      plantedColoringPairingPMF d n q p * G p (colorSwitchStep p.1 p.2 qp.1 qp.2, p.2) =
    ∑ p : RegPairing d n × (Fin n → Fin q), ∑ qp ∈ distinctHalfEdgePairs d n,
      plantedColoringPairingPMF d n q p * G (colorSwitchStep p.1 p.2 qp.1 qp.2, p.2) p := by
  rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun qp _ ↦ ?_
  have hz (p) (hp : p ∉ properPairingColoringsFinset d n q) :
      plantedColoringPairingPMF d n q p = 0 := ite_eq_right hp
  rw [← Finset.sum_subset (Finset.subset_univ (properPairingColoringsFinset d n q))
        (fun p _ hp ↦ by rw [hz p hp, zero_mul]),
      ← Finset.sum_subset (Finset.subset_univ (properPairingColoringsFinset d n q))
        (fun p _ hp ↦ by rw [hz p hp, zero_mul])]
  refine Finset.sum_bij (fun p _ ↦ (colorSwitchStep p.1 p.2 qp.1 qp.2, p.2))
    (fun p hp ↦ colorSwitchStep_mem_proper hp qp.1 qp.2)
    (fun p₁ hp₁ p₂ hp₂ heq ↦ by
      obtain ⟨h1, h2⟩ := Prod.mk.inj heq
      have h1' := congrArg (fun m ↦ colorSwitchStep m p₁.2 qp.1 qp.2) h1
      rw [colorSwitchStep_involutive (Finset.mem_filter.mp hp₁).2, h2,
        colorSwitchStep_involutive (Finset.mem_filter.mp hp₂).2] at h1'
      exact Prod.ext h1' h2)
    (fun p hp ↦ ⟨(colorSwitchStep p.1 p.2 qp.1 qp.2, p.2),
      colorSwitchStep_mem_proper hp qp.1 qp.2,
      Prod.ext (colorSwitchStep_involutive (Finset.mem_filter.mp hp).2 _ _) rfl⟩)
    (fun p hp ↦ by
      have hmem' := colorSwitchStep_mem_proper hp qp.1 qp.2
      simp only [plantedColoringPairingPMF, hp, hmem', ↓reduceIte,
        colorSwitchStep_involutive (Finset.mem_filter.mp hp).2])

/-- Cardinality of `distinctHalfEdgePairs d n` is `d * n * (d * n - 1)`. -/
theorem card_distinctHalfEdgePairs (d n : ℕ) :
    #(distinctHalfEdgePairs d n) = d * n * (d * n - 1) := by
  rw [show distinctHalfEdgePairs d n = (Finset.univ : Finset (RegHalfEdge d n)).offDiag by
      ext ⟨_, _⟩; simp [distinctHalfEdgePairs],
    Finset.offDiag_card, Finset.card_univ, SimpleGraph.card_halfEdge]
  simp [Nat.mul_sub_left_distrib, mul_comm]

/-- **Integration-by-parts bound (`eq:hard-coloring-ibp`)**: for any observable `Ψ` whose
single-switch increment is bounded by `L ≥ 0` on proper pairing--coloring pairs,
`|𝔼_{ℙ_col}[𝒦 Ψ - Ψ]| ≤ 2 L √(2 ℰ_{ℚ̂_n}(√f, √f))`. -/
theorem hard_coloring_ibp {d n q : ℕ}
    (hne : (simpleColorablePairingsFinset d n q).Nonempty) (hS2 : 2 ≤ d * n)
    (Ψ : RegPairing d n × (Fin n → Fin q) → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ p ∈ properPairingColoringsFinset d n q, ∀ qp ∈ distinctHalfEdgePairs d n,
      |Ψ (colorSwitchStep p.1 p.2 qp.1 qp.2, p.2) - Ψ p| ≤ L) :
    |∫ p, (colorSwitchKernelOp d n q Ψ p - Ψ p) ∂quenchedColoringMeasure d n q| ≤
      2 * L * Real.sqrt (2 * plantedDirichletForm d n q
        (fun p ↦ Real.sqrt (coloringLikelihoodRatio d n q p))) := by
  let f := coloringLikelihoodRatio d n q; let g (p) := Real.sqrt (f p)
  let M : ℝ := (#(distinctHalfEdgePairs d n) : ℝ)
  have hMpos : 0 < M := Nat.cast_pos.mpr (by
    rw [card_distinctHalfEdgePairs]; exact Nat.mul_pos (by omega) (by omega))
  have hf_nn (p) : 0 ≤ f p := by unfold f coloringLikelihoodRatio; split_ifs <;> positivity
  let step (p : RegPairing d n × (Fin n → Fin q)) (qp : RegHalfEdge d n × RegHalfEdge d n) :=
    (colorSwitchStep p.1 p.2 qp.1 qp.2, p.2)
  have hExp_eq : ∫ p, (colorSwitchKernelOp d n q Ψ p - Ψ p) ∂quenchedColoringMeasure d n q =
      (1 / 2 : ℝ) * M⁻¹ * ∑ p, ∑ qp ∈ distinctHalfEdgePairs d n,
        plantedColoringPairingPMF d n q p * (f p - f (step p qp)) * (Ψ (step p qp) - Ψ p) := by
    rw [integral_quenchedColoringMeasure]
    have h1 : ∑ p, quenchedColoringPMF d n q p * (colorSwitchKernelOp d n q Ψ p - Ψ p) =
        M⁻¹ * ∑ p, ∑ qp ∈ distinctHalfEdgePairs d n,
          plantedColoringPairingPMF d n q p * (f p * (Ψ (step p qp) - Ψ p)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [quenchedColoringPMF_eq_planted_mul_likelihood hne p, colorSwitchKernelOp,
        show M⁻¹ * (∑ qp ∈ distinctHalfEdgePairs d n, Ψ (step p qp)) - Ψ p =
          M⁻¹ * ∑ qp ∈ distinctHalfEdgePairs d n, (Ψ (step p qp) - Ψ p) by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub,
            inv_mul_cancel_left₀ hMpos.ne'],
        ← mul_assoc, mul_comm _ (M⁻¹), mul_assoc, Finset.mul_sum]
      exact congrArg (M⁻¹ * ·) (Finset.sum_congr rfl fun qp _ ↦ by dsimp [f]; ring)
    have hrev := plantedColoringPairingPMF_switch_reversibility (d := d) (n := n) (q := q)
      (fun x y ↦ f x * (Ψ y - Ψ x))
    have hsum2 : (∑ p, ∑ qp ∈ distinctHalfEdgePairs d n,
          plantedColoringPairingPMF d n q p * (f p * (Ψ (step p qp) - Ψ p))) +
        (∑ p, ∑ qp ∈ distinctHalfEdgePairs d n,
          plantedColoringPairingPMF d n q p * (f (step p qp) * (Ψ p - Ψ (step p qp)))) =
        ∑ p, ∑ qp ∈ distinctHalfEdgePairs d n,
          plantedColoringPairingPMF d n q p * (f p - f (step p qp)) * (Ψ (step p qp) - Ψ p) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun p _ ↦ by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [← hrev] at hsum2; rw [h1]; linear_combination (1 / 2 : ℝ) * M⁻¹ * hsum2
  rw [hExp_eq, abs_mul, abs_of_pos (mul_pos (by positivity) (inv_pos.mpr hMpos))]
  let I := (Finset.univ : Finset (RegPairing d n × (Fin n → Fin q))) ×ˢ distinctHalfEdgePairs d n
  let w (p) : ℝ := plantedColoringPairingPMF d n q p * M⁻¹
  let A (z : _ × _) : ℝ := Real.sqrt (w z.1) * |g (step z.1 z.2) - g z.1|
  let B (z : _ × _) : ℝ := Real.sqrt (w z.1) * (g (step z.1 z.2) + g z.1)
  have hw_nn (p) : 0 ≤ w p :=
    mul_nonneg (plantedColoringPairingPMF_nonneg d n q p) (inv_nonneg.mpr hMpos.le)
  have htri : (1 / 2 : ℝ) * M⁻¹ * |∑ p, ∑ qp ∈ distinctHalfEdgePairs d n,
        plantedColoringPairingPMF d n q p * (f p - f (step p qp)) * (Ψ (step p qp) - Ψ p)| ≤
      (1 / 2 : ℝ) * L * ∑ z ∈ I, A z * B z := by
    calc _ ≤ (1 / 2 : ℝ) * M⁻¹ * ∑ p, ∑ qp ∈ distinctHalfEdgePairs d n,
            |plantedColoringPairingPMF d n q p * (f p - f (step p qp)) *
              (Ψ (step p qp) - Ψ p)| := by
          gcongr; exact (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ (1 / 2 : ℝ) * L * ∑ p, ∑ qp ∈ distinctHalfEdgePairs d n, A (p, qp) * B (p, qp) := by
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun p _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun qp hqp ↦ ?_
          by_cases hp : p ∈ properPairingColoringsFinset d n q
          · have hdiff : |f p - f (step p qp)| = |g (step p qp) - g p| * (g (step p qp) + g p) := by
              rw [abs_sub_comm, show f (step p qp) - f p =
                (g (step p qp) - g p) * (g (step p qp) + g p) by
                simp only [g]; nlinarith [Real.sq_sqrt (hf_nn p), Real.sq_sqrt (hf_nn (step p qp))],
                abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
            have hAB : A (p, qp) * B (p, qp) =
                w p * (|g (step p qp) - g p| * (g (step p qp) + g p)) := by
              simp only [A, B]; linear_combination
                (|g (step p qp) - g p| * (g (step p qp) + g p)) * (Real.mul_self_sqrt (hw_nn p))
            rw [abs_mul, abs_mul, abs_of_nonneg (plantedColoringPairingPMF_nonneg d n q p),
              hdiff, hAB]
            have hcoef :
                0 ≤ (1 / 2 : ℝ) * (w p * (|g (step p qp) - g p| * (g (step p qp) + g p))) :=
              mul_nonneg (by positivity) (mul_nonneg (hw_nn p) (mul_nonneg (abs_nonneg _)
                (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))))
            have hle := mul_le_mul_of_nonneg_left (hLip p hp qp hqp) hcoef
            dsimp only [w] at hle ⊢; linarith
          · simp [plantedColoringPairingPMF, hp, A, B, w]
      _ = (1 / 2 : ℝ) * L * ∑ z ∈ I, A z * B z := by rw [Finset.sum_product]
  have hCS : ∑ z ∈ I, A z * B z ≤
      Real.sqrt (∑ z ∈ I, A z ^ 2) * Real.sqrt (∑ z ∈ I, B z ^ 2) := by
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact (Real.le_sqrt (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity)
      (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))))
      (by positivity)).mpr (Finset.sum_mul_sq_le_sq_mul_sq I A B)
  have hA2 : ∑ z ∈ I, A z ^ 2 = 2 * plantedDirichletForm d n q g := by
    rw [Finset.sum_product, plantedDirichletForm, ← mul_assoc,
      show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_mul]
    exact Finset.sum_congr rfl fun p _ ↦ by
      rw [← mul_assoc, Finset.mul_sum]; exact Finset.sum_congr rfl fun qp _ ↦ by
        simp only [A, mul_pow, sq_abs, Real.sq_sqrt (hw_nn p)]; rfl
  have hB2 : ∑ z ∈ I, B z ^ 2 ≤ 4 := by
    rw [Finset.sum_product]
    have hle : ∑ p, ∑ qp ∈ distinctHalfEdgePairs d n, B (p, qp) ^ 2 ≤
        2 * M⁻¹ * ((∑ p, ∑ qp ∈ distinctHalfEdgePairs d n,
            plantedColoringPairingPMF d n q p * f (step p qp)) +
          (∑ p, ∑ _qp ∈ distinctHalfEdgePairs d n, plantedColoringPairingPMF d n q p * f p)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_le_sum fun p _ ↦ ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_le_sum fun qp _ ↦ ?_
      simp only [B, mul_pow, Real.sq_sqrt (hw_nn p)]
      have h2ab : (g (step p qp) + g p) ^ 2 ≤ 2 * (f (step p qp) + f p) := by
        nlinarith [Real.sq_sqrt (hf_nn p), Real.sq_sqrt (hf_nn (step p qp)),
          sq_nonneg (g (step p qp) - g p)]
      have hnn := hw_nn p; dsimp only [w] at hnn ⊢; nlinarith
    have hsum_f : ∑ p, ∑ _qp ∈ distinctHalfEdgePairs d n,
        plantedColoringPairingPMF d n q p * f p = M := by
      dsimp only [f]
      simp_rw [Finset.sum_const, nsmul_eq_mul, ← quenchedColoringPMF_eq_planted_mul_likelihood hne,
        ← Finset.mul_sum, sum_quenchedColoringPMF hne, mul_one]; rfl
    have hsum_f' : ∑ p, ∑ qp ∈ distinctHalfEdgePairs d n,
        plantedColoringPairingPMF d n q p * f (step p qp) = M :=
      (plantedColoringPairingPMF_switch_reversibility (d := d) (n := n) (q := q)
        (fun _ y ↦ f y)).trans hsum_f
    rw [hsum_f', hsum_f] at hle; exact hle.trans (le_of_eq (by field_simp [hMpos.ne']; ring))
  have hsqrtB : Real.sqrt (∑ z ∈ I, B z ^ 2) ≤ 2 :=
    (Real.sqrt_le_sqrt hB2).trans (by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
  calc _ ≤ (1 / 2 : ℝ) * L * ∑ z ∈ I, A z * B z := htri
    _ ≤ (1 / 2 : ℝ) * L * (Real.sqrt (2 * plantedDirichletForm d n q g) * 2) := by
        gcongr; exact hCS.trans (by rw [hA2]; gcongr)
    _ ≤ 2 * L * Real.sqrt (2 * plantedDirichletForm d n q g) := by
        linarith [mul_nonneg hL (Real.sqrt_nonneg (2 * plantedDirichletForm d n q g))]

private lemma card_halfEdge_vertex {d n : ℕ} (v : Fin n) :
    #(Finset.univ.filter fun j : RegHalfEdge d n ↦ j.1 = v) = d := by
  let e : {j : RegHalfEdge d n // j.1 = v} ≃ Fin d :=
    ⟨fun ⟨⟨_, k⟩, _⟩ ↦ k, fun k ↦ ⟨⟨v, k⟩, rfl⟩,
      fun ⟨⟨_, _⟩, hw⟩ ↦ Subtype.ext (by cases hw; rfl), fun _ ↦ rfl⟩
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fin]

/-- Explicit upper bound `3 * d + 2 * d ^ 2` on the number of half-edges `j` for which a switch
at `(i, j)` from a simple pairing `m` fails to produce a simple pairing or has `i.1 = j.1`. -/
theorem card_badSimpleSwitch_le {d n : ℕ} {m : RegPairing d n}
    (hm : SimpleGraph.IsSimplePairing m) (i : RegHalfEdge d n) :
    #(Finset.univ.filter fun j : RegHalfEdge d n ↦
        j = i ∨ j = m i ∨ j.1 = i.1 ∨ ¬ SimpleGraph.IsSimplePairing (switchPairing m i j)) ≤
      3 * d + 2 * d ^ 2 := by
  let hmP := hm.isPairing
  let S1 : Finset (RegHalfEdge d n) := Finset.univ.filter fun j ↦ j.1 = i.1
  let S2 : Finset (RegHalfEdge d n) := Finset.univ.filter fun j ↦ j.1 = (m i).1
  let S3 : Finset (RegHalfEdge d n) := Finset.univ.filter fun j ↦ (m j).1 = i.1
  let S4 : Finset (RegHalfEdge d n) := (Finset.univ : Finset (Fin d)).biUnion fun k ↦
    Finset.univ.filter fun j : RegHalfEdge d n ↦ (m j).1 = (m ⟨i.1, k⟩).1
  let S5 : Finset (RegHalfEdge d n) := (Finset.univ : Finset (Fin d)).biUnion fun k ↦
    Finset.univ.filter fun j : RegHalfEdge d n ↦ j.1 = (m ⟨(m i).1, k⟩).1
  have hcard_mv (v : Fin n) : #(Finset.univ.filter fun j : RegHalfEdge d n ↦ (m j).1 = v) = d :=
    (Finset.card_bij (fun j _ ↦ m j)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h ↦ m.injective h)
      (fun x hx ↦ ⟨m x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [hmP.apply_apply]; exact (Finset.mem_filter.mp hx).2⟩, hmP.apply_apply x⟩)).trans
      (card_halfEdge_vertex v)
  have hsub : (Finset.univ.filter fun j : RegHalfEdge d n ↦
        j = i ∨ j = m i ∨ j.1 = i.1 ∨ ¬ SimpleGraph.IsSimplePairing (switchPairing m i j)) ⊆
      S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5 := by
    intro j hj
    rcases (Finset.mem_filter.mp hj).2 with rfl | rfl | hsame | hns
    · simp [S1]
    · simp [S2]
    · simp [S1, hsame]
    · by_contra hnot
      simp only [Finset.mem_union, not_or, S1, S2, S3, S4, S5, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_biUnion, not_exists] at hnot
      rcases hnot with ⟨⟨⟨⟨hn1, hn2⟩, hn3⟩, hn4⟩, hn5⟩
      obtain ⟨ha1, ha2, ha3, ha4, ha5⟩ := switchPairing_apply hmP
        (fun h ↦ hn2 (congrArg Sigma.fst h.symm))
      refine hns ⟨(isPairing_switchPairing_iff m i j).mpr hmP, fun x ↦ ?_, fun x y hxy hmxy ↦ ?_⟩
      · by_cases hx1 : x = i; · subst hx1; rw [ha1]; exact hn3
        by_cases hx2 : x = j; · subst hx2; rw [ha2]; exact Ne.symm hn2
        by_cases hx3 : x = m i; · subst hx3; rw [ha3]; exact hn2
        by_cases hx4 : x = m j; · subst hx4; rw [ha4]; exact Ne.symm hn3
        rw [ha5 x hx1 hx2 hx3 hx4]; exact hm.fst_apply_ne x
      · by_contra hne
        have hnot4 (z : RegHalfEdge d n) :
            (z.1 = i.1 → (m z).1 ≠ (m j).1) ∧ (z.1 = j.1 → (m z).1 ≠ (m i).1) ∧
            (z.1 = (m i).1 → (m z).1 ≠ j.1) ∧ (z.1 = (m j).1 → (m z).1 ≠ i.1) :=
          ⟨fun h1 h2 ↦ hn4 z.2 (h2.symm.trans (congrArg (fun u ↦ (m u).1)
              (Sigma.ext h1 HEq.rfl : z = ⟨i.1, z.2⟩))),
           fun h1 h2 ↦ hn5 (m z).2 (h1.symm.trans (by
              have hmz : (⟨(m i).1, (m z).2⟩ : RegHalfEdge d n) = m z := Sigma.ext h2.symm HEq.rfl
              rw [hmz, hmP.apply_apply])),
           fun h1 h2 ↦ hn5 z.2 (h2.symm.trans (congrArg (fun u ↦ (m u).1)
              (Sigma.ext h1 HEq.rfl : z = ⟨(m i).1, z.2⟩))),
           fun h1 h2 ↦ hn4 (m z).2 (h1.symm.trans (by
              have hmz : (⟨i.1, (m z).2⟩ : RegHalfEdge d n) = m z := Sigma.ext h2.symm HEq.rfl
              rw [hmz, hmP.apply_apply]))⟩
        have hmij_ne : (m j).1 ≠ (m i).1 := fun h ↦ hn5 (m j).2 (by
          have hmj : (⟨(m i).1, (m j).2⟩ : RegHalfEdge d n) = m j := Sigma.ext h.symm HEq.rfl
          rw [hmj, hmP.apply_apply])
        have hcase (a b : RegHalfEdge d n) (hab : a.1 = b.1)
            (hmab : (switchPairing m i j a).1 = (switchPairing m i j b).1) (hneb : a ≠ b)
            (ha_mem : a = i ∨ a = j ∨ a = m i ∨ a = m j) : False := by
          rcases ha_mem with ha | ha | ha | ha <;> rw [ha] at hab hmab hneb
          · rw [ha1] at hmab
            by_cases hb1 : b = i; · exact hneb hb1.symm
            by_cases hb2 : b = j; · exact hn1 (hb2 ▸ hab.symm)
            by_cases hb3 : b = m i; · exact hm.fst_apply_ne i (hb3 ▸ hab.symm)
            by_cases hb4 : b = m j; · exact hn3 (hb4 ▸ hab.symm)
            exact (hnot4 b).1 hab.symm ((ha5 b hb1 hb2 hb3 hb4 ▸ hmab).symm)
          · rw [ha2] at hmab
            by_cases hb1 : b = i; · exact hn1 (hb1 ▸ hab)
            by_cases hb2 : b = j; · exact hneb hb2.symm
            by_cases hb3 : b = m i; · exact hn2 (hb3 ▸ hab)
            by_cases hb4 : b = m j; · exact hm.fst_apply_ne j (hb4 ▸ hab.symm)
            exact (hnot4 b).2.1 hab.symm ((ha5 b hb1 hb2 hb3 hb4 ▸ hmab).symm)
          · rw [ha3] at hmab
            by_cases hb1 : b = i; · exact hm.fst_apply_ne i (hb1 ▸ hab)
            by_cases hb2 : b = j; · exact hn2 (hb2 ▸ hab.symm)
            by_cases hb3 : b = m i; · exact hneb hb3.symm
            by_cases hb4 : b = m j; · exact hmij_ne (hb4 ▸ hab.symm)
            exact (hnot4 b).2.2.1 hab.symm ((ha5 b hb1 hb2 hb3 hb4 ▸ hmab).symm)
          · rw [ha4] at hmab
            by_cases hb1 : b = i; · exact hn3 (hb1 ▸ hab)
            by_cases hb2 : b = j; · exact hm.fst_apply_ne j (hb2 ▸ hab)
            by_cases hb3 : b = m i; · exact hmij_ne (hb3 ▸ hab)
            by_cases hb4 : b = m j; · exact hneb hb4.symm
            exact (hnot4 b).2.2.2 hab.symm ((ha5 b hb1 hb2 hb3 hb4 ▸ hmab).symm)
        by_cases hx : x = i ∨ x = j ∨ x = m i ∨ x = m j; · exact hcase x y hxy hmxy hne hx
        by_cases hy : y = i ∨ y = j ∨ y = m i ∨ y = m j
        · exact hcase y x hxy.symm hmxy.symm (Ne.symm hne) hy
        push Not at hx hy
        rw [ha5 x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2, ha5 y hy.1 hy.2.1 hy.2.2.1 hy.2.2.2] at hmxy
        exact hne (hm.eq_of_fst_eq hxy hmxy)
  have hS4 : #S4 ≤ d ^ 2 := Finset.card_biUnion_le.trans (by simp_rw [hcard_mv]; simp [sq])
  have hS5 : #S5 ≤ d ^ 2 :=
    Finset.card_biUnion_le.trans (by simp_rw [card_halfEdge_vertex]; simp [sq])
  have := Finset.card_le_card hsub; have := Finset.card_union_le (S1 ∪ S2 ∪ S3 ∪ S4) S5
  have := Finset.card_union_le (S1 ∪ S2 ∪ S3) S4; have := Finset.card_union_le (S1 ∪ S2) S3
  have := Finset.card_union_le S1 S2; have : #S1 = d := card_halfEdge_vertex i.1
  have : #S2 = d := card_halfEdge_vertex (m i).1; have : #S3 = d := hcard_mv i.1; omega

private lemma hellinger_le_one {Z Z' W : ℝ} (hZ : 0 < Z) (hZ' : 0 < Z')
    (hW0 : 0 ≤ W) (hWZ : W ≤ Z) (hWZ' : W ≤ Z') :
    W * (1 / Real.sqrt Z - 1 / Real.sqrt Z') ^ 2 ≤ 1 := by
  have hid : W * (1 / Real.sqrt Z - 1 / Real.sqrt Z') ^ 2 =
      (Real.sqrt (W / Z) - Real.sqrt (W / Z')) ^ 2 := by
    rw [Real.sqrt_div hW0, Real.sqrt_div hW0]
    linear_combination (1 / Real.sqrt Z - 1 / Real.sqrt Z') ^ 2 * (Real.sq_sqrt hW0).symm
  rw [hid, ← sq_abs]
  have habs : |Real.sqrt (W / Z) - Real.sqrt (W / Z')| ≤ 1 := abs_le.mpr
    ⟨by linarith [Real.sqrt_nonneg (W / Z), Real.sqrt_le_one.mpr ((div_le_one hZ').mpr hWZ')],
     by linarith [Real.sqrt_nonneg (W / Z'), Real.sqrt_le_one.mpr ((div_le_one hZ).mpr hWZ)]⟩
  simpa using pow_le_pow_left₀ (abs_nonneg _) habs 2

private lemma hellinger_ratio_le_abs {Z Z' W Weq q : ℝ} (hZ : 0 < Z) (hZ' : 0 < Z')
    (hq : 0 < q) (hW0 : 0 ≤ W) (hWZ : W ≤ Z) (hWZ' : W ≤ Z') (hWeq0 : 0 ≤ Weq) :
    W * (1 / Real.sqrt Z - 1 / Real.sqrt Z') ^ 2 ≤
      2 * q * |Weq / Z - 1 / q| + 2 * q * |Weq / Z' - 1 / q| := by
  have hsq_le : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (Real.sqrt x - Real.sqrt y) ^ 2 ≤ |x - y| :=
    fun x y hx hy ↦ by
      have h1 : |Real.sqrt x - Real.sqrt y| ≤ Real.sqrt x + Real.sqrt y :=
        abs_sub_le_iff.mpr ⟨by linarith [Real.sqrt_nonneg y], by linarith [Real.sqrt_nonneg x]⟩
      calc (Real.sqrt x - Real.sqrt y) ^ 2
          = |Real.sqrt x - Real.sqrt y| * |Real.sqrt x - Real.sqrt y| := by rw [← sq, sq_abs]
        _ ≤ |Real.sqrt x - Real.sqrt y| * (Real.sqrt x + Real.sqrt y) := by gcongr
        _ = |(Real.sqrt x - Real.sqrt y) * (Real.sqrt x + Real.sqrt y)| := by
            rw [abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
        _ = |x - y| := by congr 1; nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy]
  have h2q : 0 < 2 * q := by positivity
  by_cases hcase : 1 / (2 * q) ≤ Weq / Z
  · have hW_le : W ≤ 2 * q * Weq := hWZ.trans <| by
      have := mul_le_mul_of_nonneg_left ((le_div_iff₀ hZ).mp hcase) h2q.le
      rwa [← mul_assoc, mul_one_div_cancel h2q.ne', one_mul] at this
    have hid : Weq * (1 / Real.sqrt Z - 1 / Real.sqrt Z') ^ 2 =
        (Real.sqrt (Weq / Z) - Real.sqrt (Weq / Z')) ^ 2 := by
      rw [Real.sqrt_div hWeq0, Real.sqrt_div hWeq0]
      linear_combination (1 / Real.sqrt Z - 1 / Real.sqrt Z') ^ 2 * (Real.sq_sqrt hWeq0).symm
    calc W * (1 / Real.sqrt Z - 1 / Real.sqrt Z') ^ 2
        ≤ 2 * q * (Weq * (1 / Real.sqrt Z - 1 / Real.sqrt Z') ^ 2) := by rw [← mul_assoc]; gcongr
      _ ≤ 2 * q * |Weq / Z - Weq / Z'| := by
          rw [hid]; gcongr; exact hsq_le _ _ (div_nonneg hWeq0 hZ.le) (div_nonneg hWeq0 hZ'.le)
      _ ≤ 2 * q * (|Weq / Z - 1 / q| + |Weq / Z' - 1 / q|) := by
          gcongr; rw [show Weq / Z - Weq / Z' = (Weq / Z - 1 / q) - (Weq / Z' - 1 / q) by ring]
          exact abs_sub _ _
      _ = _ := by ring
  · push Not at hcase
    have hle1 := hellinger_le_one hZ hZ' hW0 hWZ hWZ'
    have hsub : 1 / (2 * q) < 1 / q - Weq / Z := by
      have : 1 / q = 1 / (2 * q) + 1 / (2 * q) := by field_simp [hq.ne']; ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left (le_of_lt hsub) h2q.le
    rw [mul_one_div_cancel h2q.ne'] at hmul
    have hgap : 1 ≤ 2 * q * |Weq / Z - 1 / q| := hmul.trans
      (mul_le_mul_of_nonneg_left (by rw [abs_sub_comm]; exact le_abs_self _) h2q.le)
    linarith [mul_nonneg h2q.le (abs_nonneg (Weq / Z' - 1 / q))]

/-- On a simple `q`-colorable pairing `m`, `gibbsProb (pottsKernel d q) (pairingToSimpleGraph m) 0`
is the uniform distribution on proper `q`-colorings of `m`. -/
theorem gibbsProb_potts_zero_of_simpleColorable {d n q : ℕ} (hq : 2 ≤ q)
    {m : RegPairing d n} (hm : m ∈ simpleColorablePairingsFinset d n q) (σ : Fin n → Fin q) :
    gibbsProb (pottsKernel d q) (SimpleGraph.pairingToSimpleGraph m) 0 σ =
      if IsProperPairingColoring m σ then 1 / (coloringCountPairing (q := q) m : ℝ) else 0 := by
  let := Classical.decRel (SimpleGraph.pairingToSimpleGraph m).Adj
  have hmS := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2
  have hZpos := (Finset.mem_filter.mp hm).2
  rw [gibbsProb_potts_zero_eq hq (SimpleGraph.pairingToSimpleGraph m) σ]
  have hCeq : (Finset.univ.filter fun τ : Fin n → Fin q ↦
      ∀ u v, (SimpleGraph.pairingToSimpleGraph m).Adj u v → τ u ≠ τ v) =
      Finset.univ.filter fun τ : Fin n → Fin q ↦ IsProperPairingColoring m τ := by
    ext τ; simp [isProperPairingColoring_iff_simpleGraph hmS]
  rw [hCeq]; change (if coloringCountPairing (q := q) m = 0 then _ else _) = _
  rw [ite_eq_right hZpos.ne']; by_cases hσ : IsProperPairingColoring m σ <;>
    simp [hσ, coloringCountPairing]

private lemma abs_same_color_prob_sub_le_tv {d n q : ℕ} (hq : 2 ≤ q)
    {m : RegPairing d n} (hm : m ∈ simpleColorablePairingsFinset d n q) (u v : Fin n) :
    let G := SimpleGraph.pairingToSimpleGraph m
    let Weq := #(Finset.univ.filter fun σ : Fin n → Fin q ↦ IsProperPairingColoring m σ ∧ σ u = σ v)
    |(Weq : ℝ) / (coloringCountPairing (q := q) m : ℝ) - 1 / (q : ℝ)| ≤
      2 * pairCorrelationTV (gibbsProb (pottsKernel d q) G 0) u v := by
  intro G Weq
  let μ := gibbsProb (pottsKernel d q) G 0
  have hWeq_eq : (Weq : ℝ) / (coloringCountPairing (q := q) m : ℝ) =
      ∑ a : Fin q, marginal2 μ u v a a := by
    simp only [marginal2, μ, G, gibbsProb_potts_zero_of_simpleColorable hq hm]
    have hterm (a : Fin q) : ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Fin q ↦ σ u = a ∧ σ v = a),
        (if IsProperPairingColoring m σ then 1 / (coloringCountPairing (q := q) m : ℝ) else 0) =
        (#(Finset.univ.filter fun σ : Fin n → Fin q ↦
          IsProperPairingColoring m σ ∧ σ u = a ∧ σ v = a) : ℝ) /
        (coloringCountPairing (q := q) m : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
      exact congrArg (· / _) (congrArg (Nat.cast (R := ℝ)) (congrArg Finset.card (by
        ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto)))
    simp_rw [hterm, ← Finset.sum_div, ← Nat.cast_sum]; congr 2
    rw [show Weq = #(Finset.univ.filter fun σ : Fin n → Fin q ↦
          IsProperPairingColoring m σ ∧ σ u = σ v) from rfl,
      Finset.card_eq_sum_card_fiberwise (f := fun σ : Fin n → Fin q ↦ σ u)
        (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun a _ ↦ congrArg Finset.card (by
      ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨hp, huv⟩, hua⟩ ↦ ⟨hp, hua, huv.symm.trans hua⟩,
        fun ⟨hp, hua, hva⟩ ↦ ⟨⟨hp, hua.trans hva.symm⟩, hua⟩⟩)
  have h1q : (1 : ℝ) / (q : ℝ) = ∑ a : Fin q, marginal1 μ u a * marginal1 μ v a := by
    simp_rw [μ, marginal1_gibbsProb_potts_zero hq G]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [Nat.cast_ne_zero.mpr (by omega : q ≠ 0)]
  rw [hWeq_eq, h1q, ← Finset.sum_sub_distrib, pairCorrelationTV, tvDist,
    ← mul_assoc, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← Finset.sum_image (f := fun p : Fin q × Fin q ↦
      |marginal2 μ u v p.1 p.2 - marginal1 μ u p.1 * marginal1 μ v p.2|) (g := fun a ↦ (a, a))
      (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ abs_nonneg _

/-- Nonnegativity of `avgPairTV (pottsKernel d q) d n 0`. -/
theorem avgPairTV_potts_zero_nonneg {d n q : ℕ} : 0 ≤ avgPairTV (pottsKernel d q) d n 0 := by
  rw [avgPairTV]; refine mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ ?_)
  rw [integral_rrgMeasure_eq_avg_simplePairings]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))

/-- Off-diagonal sum of `pairCorrelationTV` equals twice the upper-triangular sum. -/
theorem sum_pairCorrelationTV_offDiag {d n q : ℕ} (m : RegPairing d n) :
    let F := fun u v : Fin n ↦
      pairCorrelationTV (gibbsProb (pottsKernel d q) (SimpleGraph.pairingToSimpleGraph m) 0) u v
    ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 ≠ p.2), F p.1 p.2 =
      2 * ∑ u : Fin n, ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ u < v), F u v := by
  intro F
  have hF_symm (u v : Fin n) : F u v = F v u := by
    simp only [F, pairCorrelationTV, tvDist]; congr 1
    refine Finset.sum_bij (fun p _ ↦ p.swap) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun p _ ↦ ⟨p.swap, Finset.mem_univ _, Prod.swap_swap p⟩) fun p _ ↦ ?_
    congr 2
    · simp only [marginal2, Prod.fst_swap, Prod.snd_swap]; congr 1; ext σ; simp [and_comm]
    · simp [mul_comm]
  have hlt : ((Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.1 ≠ p.2).filter
      (fun p ↦ p.1 < p.2) = Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 := by
    ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨ne_of_lt h, h⟩⟩
  have hlt_eq : ∑ p ∈ ((Finset.univ : Finset (Fin n × Fin n)).filter
      fun p ↦ p.1 ≠ p.2).filter (fun p ↦ p.1 < p.2), F p.1 p.2 =
      ∑ u : Fin n, ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ u < v), F u v := by
    rw [hlt, Finset.sum_filter, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_filter _ _).symm
  have hgt_eq : ∑ p ∈ ((Finset.univ : Finset (Fin n × Fin n)).filter
      fun p ↦ p.1 ≠ p.2).filter (fun p ↦ ¬ p.1 < p.2), F p.1 p.2 =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), F p.1 p.2 :=
    Finset.sum_bij (fun p _ ↦ p.swap)
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_of_le_of_ne (not_lt.mp (Finset.mem_filter.mp hp).2)
          (Ne.symm (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2)⟩)
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun p hp ↦ ⟨p.swap, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ne_of_gt (Finset.mem_filter.mp hp).2⟩,
        not_lt.mpr (le_of_lt (Finset.mem_filter.mp hp).2)⟩, Prod.swap_swap p⟩)
      (fun p _ ↦ hF_symm p.1 p.2)
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun p : Fin n × Fin n ↦ p.1 < p.2),
    hgt_eq, ← hlt, hlt_eq]; ring

/-- Quantitative upper bound on the planted Dirichlet energy `ℰ_{ℚ̂_n}(√f, √f)` in terms of
`avgPairTV`, the colorability probability, and `O_{d}(1/n)`. -/
theorem plantedDirichletForm_le_avgPairTV {d n q : ℕ} (hd : 1 ≤ d) (hq : 2 ≤ q) (hn : 2 ≤ n)
    (hne : (simpleColorablePairingsFinset d n q).Nonempty) :
    let pcol := (rrgMeasure d n).real
      {G : SimpleGraph (Fin n) | 0 < (canonicalPartitionFn (pottsKernel d q) G 0).re}
    plantedDirichletForm d n q (fun p ↦ Real.sqrt (coloringLikelihoodRatio d n q p)) ≤
      ((3 * d + 2 * d ^ 2 + d : ℝ) / ((d * n - 1 : ℕ) : ℝ)) +
        16 * (q : ℝ) / pcol * avgPairTV (pottsKernel d q) d n 0 := by
  intro pcol
  set SC := simpleColorablePairingsFinset d n q; set SP := simplePairingsFinset d n
  set D := distinctHalfEdgePairs d n; have hS2 : 2 ≤ d * n := by nlinarith
  have hD_card : #D = d * n * (d * n - 1) := card_distinctHalfEdgePairs d n
  have hD_pos : (0 : ℝ) < (#D : ℝ) := Nat.cast_pos.mpr (hD_card ▸ Nat.mul_pos (by omega) (by omega))
  have hSC_pos : (0 : ℝ) < (#SC : ℝ) := Nat.cast_pos.mpr hne.card_pos
  have hSP_pos : (0 : ℝ) < (#SP : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le hne.card_pos (Finset.card_le_card (Finset.filter_subset _ _)))
  have htot_pos : (0 : ℝ) < (#(properPairingColoringsFinset d n q) : ℝ) :=
    Nat.cast_pos.mpr (properPairingColoringsFinset_nonempty_of_simpleColorable hne).card_pos
  have hpcol_eq : pcol = (#SC : ℝ) / (#SP : ℝ) := by
    classical
    dsimp only [pcol]; rw [rrgMeasure_real_eq_card_simplePairings]
    congr 1; exact congrArg (Nat.cast (R := ℝ)) (congrArg Finset.card (by
      ext m; simp only [Finset.mem_filter, Set.mem_ofPred_eq, SC, simpleColorablePairingsFinset]
      refine and_congr_right fun hm ↦ ?_
      rw [← coloringCountPairing_eq_canonical_re hq (Finset.mem_filter.mp hm).2]
      exact Nat.cast_pos))
  let hfun (m : RegPairing d n) : ℝ :=
    if m ∈ SC then 1 / Real.sqrt (coloringCountPairing (q := q) m : ℝ) else 0
  have hE_eq : plantedDirichletForm d n q (fun p ↦ Real.sqrt (coloringLikelihoodRatio d n q p)) =
      (1 / 2 : ℝ) * (#SC : ℝ)⁻¹ * (#D : ℝ)⁻¹ * ∑ p ∈ properPairingColoringsFinset d n q,
        ∑ qp ∈ D, (hfun (colorSwitchStep p.1 p.2 qp.1 qp.2) - hfun p.1) ^ 2 := by
    unfold plantedDirichletForm
    rw [← Finset.sum_subset (Finset.subset_univ (properPairingColoringsFinset d n q))
      (fun p _ hp ↦ by simp [plantedColoringPairingPMF, hp]), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp only [plantedColoringPairingPMF, hp, ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun qp _ ↦ ?_
    have hsq (x : RegPairing d n × (Fin n → Fin q)) :
        Real.sqrt (coloringLikelihoodRatio d n q x) =
          Real.sqrt ((#(properPairingColoringsFinset d n q) : ℝ) / (#SC : ℝ)) * hfun x.1 := by
      unfold coloringLikelihoodRatio hfun; split_ifs with hx
      · rw [show (#(properPairingColoringsFinset d n q) : ℝ) /
            ((#SC : ℝ) * (coloringCountPairing (q := q) x.1 : ℝ)) =
          ((#(properPairingColoringsFinset d n q) : ℝ) / (#SC : ℝ)) *
            (1 / (coloringCountPairing (q := q) x.1 : ℝ)) by ring,
          Real.sqrt_mul (div_nonneg htot_pos.le hSC_pos.le), Real.sqrt_div zero_le_one,
          Real.sqrt_one]
      · simp
    rw [hsq, hsq, ← mul_sub, mul_pow, Real.sq_sqrt (div_nonneg htot_pos.le hSC_pos.le)]
    dsimp only [D]; field_simp [htot_pos.ne', hSC_pos.ne', hD_pos.ne']
  let bdSum := ∑ p ∈ properPairingColoringsFinset d n q, ∑ qp ∈ D,
    if p.1 ∈ SC ∧ colorSwitchStep p.1 p.2 qp.1 qp.2 ∉ SC then
      (hfun (colorSwitchStep p.1 p.2 qp.1 qp.2) - hfun p.1) ^ 2 else 0
  let bdSum' := ∑ p ∈ properPairingColoringsFinset d n q, ∑ qp ∈ D,
    if p.1 ∉ SC ∧ colorSwitchStep p.1 p.2 qp.1 qp.2 ∈ SC then
      (hfun (colorSwitchStep p.1 p.2 qp.1 qp.2) - hfun p.1) ^ 2 else 0
  let goodSum := ∑ p ∈ properPairingColoringsFinset d n q, ∑ qp ∈ D,
    if p.1 ∈ SC ∧ colorSwitchStep p.1 p.2 qp.1 qp.2 ∈ SC then
      (hfun (colorSwitchStep p.1 p.2 qp.1 qp.2) - hfun p.1) ^ 2 else 0
  have hsplit : (∑ p ∈ properPairingColoringsFinset d n q, ∑ qp ∈ D,
      (hfun (colorSwitchStep p.1 p.2 qp.1 qp.2) - hfun p.1) ^ 2) = bdSum + bdSum' + goodSum := by
    simp only [bdSum, bdSum', goodSum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun qp _ ↦ ?_
    by_cases h1 : p.1 ∈ SC <;> by_cases h2 : colorSwitchStep p.1 p.2 qp.1 qp.2 ∈ SC <;>
      simp [h1, h2, hfun]
  have hbd_eq : bdSum' = bdSum := by
    have hrev := plantedColoringPairingPMF_switch_reversibility (d := d) (n := n) (q := q)
      (fun x y ↦ if x.1 ∈ SC ∧ y.1 ∉ SC then (hfun y.1 - hfun x.1) ^ 2 else 0)
    have hside (F : (RegPairing d n × (Fin n → Fin q)) →
        (RegHalfEdge d n × RegHalfEdge d n) → ℝ) :
        (∑ p, ∑ qp ∈ D, plantedColoringPairingPMF d n q p * F p qp) =
        (#(properPairingColoringsFinset d n q) : ℝ)⁻¹ *
          ∑ p ∈ properPairingColoringsFinset d n q, ∑ qp ∈ D, F p qp := by
      rw [← Finset.sum_subset (Finset.subset_univ (properPairingColoringsFinset d n q))
        (fun p _ hp ↦ by simp [plantedColoringPairingPMF, hp]), Finset.mul_sum]
      exact Finset.sum_congr rfl fun p hp ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
          simp [plantedColoringPairingPMF, hp]
    rw [hside, hside] at hrev
    have hc := mul_left_cancel₀ (inv_ne_zero htot_pos.ne') hrev
    refine (Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun qp _ ↦ ?_).trans hc.symm
    by_cases h1 : p.1 ∈ SC <;> by_cases h2 : colorSwitchStep p.1 p.2 qp.1 qp.2 ∈ SC <;>
      simp [h1, h2]; ring
  have hsubSC : SC ⊆ SimpleGraph.pairingFinset (RegHalfEdge d n) :=
    fun _ hm ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1
  have hbd_le : bdSum ≤ (#SC : ℝ) * ((d * n : ℕ) : ℝ) * ((3 * d + 2 * d ^ 2 : ℕ) : ℝ) := by
    have hreidx : bdSum ≤ ∑ m ∈ SC,
        ∑ _σ ∈ Finset.univ.filter (IsProperPairingColoring (q := q) m), ∑ qp ∈ D,
          if ¬ SimpleGraph.IsSimplePairing (switchPairing m qp.1 qp.2) then
            1 / (coloringCountPairing (q := q) m : ℝ) else 0 := by
      rw [show bdSum = ∑ m ∈ SC, ∑ σ ∈ Finset.univ.filter (IsProperPairingColoring (q := q) m),
          ∑ qp ∈ D, if m ∈ SC ∧ colorSwitchStep m σ qp.1 qp.2 ∉ SC then
            (hfun (colorSwitchStep m σ qp.1 qp.2) - hfun m) ^ 2 else 0 by
        unfold bdSum; rw [properPairingColoringsFinset, Finset.sum_filter, Finset.sum_product,
          ← Finset.sum_subset hsubSC (fun m _ hm ↦ by simp [hm])]
        exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_filter _ _).symm]
      refine Finset.sum_le_sum fun m hm ↦ Finset.sum_le_sum fun σ _ ↦
        Finset.sum_le_sum fun qp _ ↦ ?_
      by_cases hnot : colorSwitchStep m σ qp.1 qp.2 ∉ SC
      · have hacc : IsProperPairingColoring (switchPairing m qp.1 qp.2) σ := by
          by_contra hna; exact hnot (by simpa [colorSwitchStep, hna] using hm)
        have hns : ¬ SimpleGraph.IsSimplePairing (switchPairing m qp.1 qp.2) := fun hs ↦ hnot (by
          simp only [colorSwitchStep, hacc, ↓reduceIte]; exact Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨SimpleGraph.mem_pairingFinset.mpr hs.isPairing, hs⟩,
              Finset.card_pos.mpr ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hacc⟩⟩⟩)
        rw [ite_eq_left ⟨hm, hnot⟩, ite_eq_left hns]
        simp only [hfun, hm, hnot, ↓reduceIte, zero_sub, neg_sq, one_div, inv_pow,
          Real.sq_sqrt (Nat.cast_nonneg _), le_refl]
      · simp only [hnot, and_false, ↓reduceIte]; split_ifs <;> positivity
    refine hreidx.trans ((Finset.sum_le_sum fun m hm ↦ ?_).trans
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]))
    have hmS := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2
    have hZpos := (Finset.mem_filter.mp hm).2
    rw [Finset.sum_const, nsmul_eq_mul, show #(Finset.univ.filter (IsProperPairingColoring (q := q)
        m)) = coloringCountPairing (q := q) m from rfl, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, mul_left_comm, mul_one_div_cancel (Nat.cast_ne_zero.mpr hZpos.ne'), mul_one]
    have hcard_le : #(D.filter fun qp ↦ ¬ SimpleGraph.IsSimplePairing (switchPairing m qp.1 qp.2)) ≤
        d * n * (3 * d + 2 * d ^ 2) := by
      rw [Finset.card_filter]; dsimp only [D]
      rw [distinctHalfEdgePairs, Finset.sum_filter, Fintype.sum_prod_type]
      refine (Finset.sum_le_sum (g := fun _ ↦ 3 * d + 2 * d ^ 2) fun i _ ↦ ?_).trans (by
        rw [Finset.sum_const, Finset.card_univ, SimpleGraph.card_halfEdge]; simp [mul_comm])
      refine (Finset.sum_le_sum fun j _ ↦ show (if i ≠ j then
          if ¬ SimpleGraph.IsSimplePairing (switchPairing m i j) then 1 else 0 else 0) ≤
          if j = i ∨ j = m i ∨ j.1 = i.1 ∨ ¬ SimpleGraph.IsSimplePairing (switchPairing m i j)
          then 1 else 0 by split_ifs <;> first | omega | tauto).trans ?_
      rw [← Finset.card_filter]; exact card_badSimpleSwitch_le hmS i
    exact_mod_cast hcard_le
  let pairSame (m : RegPairing d n) (qp : RegHalfEdge d n × RegHalfEdge d n) : ℝ :=
    |(#(Finset.univ.filter fun σ : Fin n → Fin q ↦ IsProperPairingColoring m σ ∧
        σ qp.1.1 = σ qp.2.1) : ℝ) / (coloringCountPairing (q := q) m : ℝ) - 1 / (q : ℝ)|
  let Wboth (m : RegPairing d n) (qp : RegHalfEdge d n × RegHalfEdge d n) : ℝ :=
    (#(Finset.univ.filter fun σ : Fin n → Fin q ↦
      IsProperPairingColoring m σ ∧ IsProperPairingColoring (switchPairing m qp.1 qp.2) σ) : ℝ)
  let hdiffSq (m : RegPairing d n) (qp : RegHalfEdge d n × RegHalfEdge d n) : ℝ :=
    (1 / Real.sqrt (coloringCountPairing (q := q) m : ℝ) -
      1 / Real.sqrt (coloringCountPairing (q := q) (switchPairing m qp.1 qp.2) : ℝ)) ^ 2
  let Dne := D.filter fun p ↦ p.1.1 ≠ p.2.1
  let Dgood (m : RegPairing d n) := D.filter fun qp ↦ switchPairing m qp.1 qp.2 ∈ SC
  let DgoodNe (m : RegPairing d n) := Dne.filter fun qp ↦ switchPairing m qp.1 qp.2 ∈ SC
  have hW_le₁ (m qp) : Wboth m qp ≤ (coloringCountPairing (q := q) m : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card fun _ h ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2.1⟩)
  have hW_le₂ (m qp) :
      Wboth m qp ≤ (coloringCountPairing (q := q) (switchPairing m qp.1 qp.2) : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card fun _ h ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2.2⟩)
  have hgood_le : goodSum ≤ (#SC : ℝ) * ((d * n : ℕ) : ℝ) * (d : ℝ) +
      4 * (q : ℝ) * ∑ m ∈ SC, ∑ qp ∈ Dne, pairSame m qp := by
    have hgood_eq : goodSum = ∑ m ∈ SC, ∑ qp ∈ Dgood m, Wboth m qp * hdiffSq m qp := by
      unfold goodSum
      rw [properPairingColoringsFinset, Finset.sum_filter, Finset.sum_product,
        ← Finset.sum_subset hsubSC (fun m _ hm ↦ by simp [hm])]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hpush (y : Fin n → Fin q) :
          (if IsProperPairingColoring m y then ∑ qp ∈ D, if m ∈ SC ∧ colorSwitchStep m y qp.1 qp.2
              ∈ SC then (hfun (colorSwitchStep m y qp.1 qp.2) - hfun m) ^ 2 else 0 else 0) =
          ∑ qp ∈ D, if IsProperPairingColoring m y then if m ∈ SC ∧ colorSwitchStep m y qp.1 qp.2
              ∈ SC then (hfun (colorSwitchStep m y qp.1 qp.2) - hfun m) ^ 2 else 0 else 0 := by
        by_cases hy : IsProperPairingColoring m y <;> simp [hy]
      simp_rw [hpush]; rw [Finset.sum_comm, Finset.sum_filter]
      refine Finset.sum_congr rfl fun qp _ ↦ ?_
      by_cases hm' : switchPairing m qp.1 qp.2 ∈ SC
      · rw [ite_eq_left hm']
        have hstep (σ : Fin n → Fin q) :
            (if IsProperPairingColoring m σ then if m ∈ SC ∧ colorSwitchStep m σ qp.1 qp.2 ∈ SC
              then (hfun (colorSwitchStep m σ qp.1 qp.2) - hfun m) ^ 2 else 0 else 0) =
            if IsProperPairingColoring m σ ∧ IsProperPairingColoring (switchPairing m qp.1 qp.2) σ
            then hdiffSq m qp else 0 := by
          by_cases h1 : IsProperPairingColoring m σ <;>
            by_cases h2 : IsProperPairingColoring (switchPairing m qp.1 qp.2) σ <;>
            simp [h1, h2, colorSwitchStep, hm, hm', hfun, hdiffSq]; ring
        simp_rw [hstep, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; rfl
      · rw [ite_eq_right hm']; refine Finset.sum_eq_zero fun σ _ ↦ ?_
        by_cases h1 : IsProperPairingColoring m σ <;>
          by_cases h2 : IsProperPairingColoring (switchPairing m qp.1 qp.2) σ <;>
          simp [h1, h2, colorSwitchStep, hm, hm', hfun]
    have hreidx_m' : ∑ m ∈ SC, ∑ qp ∈ DgoodNe m, pairSame (switchPairing m qp.1 qp.2) qp =
        ∑ m ∈ SC, ∑ qp ∈ DgoodNe m, pairSame m qp := by
      simp_rw [DgoodNe, Finset.sum_filter]; rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun qp _ ↦ ?_
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      exact Finset.sum_bij (fun m _ ↦ switchPairing m qp.1 qp.2)
        (fun m hm ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).2,
          by rw [switchPairing_involutive]; exact (Finset.mem_filter.mp hm).1⟩)
        (fun _ _ _ _ h ↦ by
          simpa [switchPairing_involutive] using congrArg (fun m ↦ switchPairing m qp.1 qp.2) h)
        (fun m hm ↦ ⟨switchPairing m qp.1 qp.2, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).2,
          by rw [switchPairing_involutive]; exact (Finset.mem_filter.mp hm).1⟩,
          switchPairing_involutive m _ _⟩) (fun _ _ ↦ rfl)
    rw [hgood_eq]
    have hsplit_uv : ∑ m ∈ SC, ∑ qp ∈ Dgood m, Wboth m qp * hdiffSq m qp ≤
        (#SC : ℝ) * ((d * n : ℕ) : ℝ) * (d : ℝ) + ∑ m ∈ SC, ∑ qp ∈ DgoodNe m,
          (2 * (q : ℝ) * pairSame m qp +
            2 * (q : ℝ) * pairSame (switchPairing m qp.1 qp.2) qp) := by
      have hsame (m : RegPairing d n) (hm : m ∈ SC) :
          ∑ qp ∈ (Dgood m).filter (fun qp ↦ qp.1.1 = qp.2.1), Wboth m qp * hdiffSq m qp ≤
            ((d * n : ℕ) : ℝ) * (d : ℝ) := by
        refine (Finset.sum_le_sum fun qp hqp ↦ ?_).trans (by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          have hc : #((Dgood m).filter fun qp ↦ qp.1.1 = qp.2.1) ≤ d * n * d := by
            refine (Finset.card_le_card (show (Dgood m).filter (fun qp ↦ qp.1.1 = qp.2.1) ⊆
                Finset.univ.filter (fun qp : RegHalfEdge d n × RegHalfEdge d n ↦ qp.1.1 = qp.2.1)
                from fun _ h ↦ Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩)).trans (le_of_eq ?_)
            rw [Finset.card_filter, Fintype.sum_prod_type]
            have hrow (i : RegHalfEdge d n) :
                (∑ j : RegHalfEdge d n, if i.1 = j.1 then 1 else 0) = d := by
              refine (Finset.sum_congr rfl (g := fun j : RegHalfEdge d n ↦
                if j.1 = i.1 then 1 else 0) fun j _ ↦
                if h : i.1 = j.1 then by simp [h] else by simp [h, Ne.symm h]).trans ?_
              rw [← Finset.card_filter]; exact card_halfEdge_vertex i.1
            simp_rw [hrow]; rw [Finset.sum_const, Finset.card_univ, SimpleGraph.card_halfEdge]
            simp [mul_comm]
          exact_mod_cast hc)
        exact hellinger_le_one (Nat.cast_pos.mpr (Finset.mem_filter.mp hm).2)
          (Nat.cast_pos.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp
            (Finset.mem_filter.mp hqp).1).2).2) (Nat.cast_nonneg _) (hW_le₁ m qp) (hW_le₂ m qp)
      have hdiff (m : RegPairing d n) (hm : m ∈ SC) :
          ∑ qp ∈ (Dgood m).filter (fun qp ↦ ¬ qp.1.1 = qp.2.1), Wboth m qp * hdiffSq m qp ≤
            ∑ qp ∈ DgoodNe m, (2 * (q : ℝ) * pairSame m qp +
              2 * (q : ℝ) * pairSame (switchPairing m qp.1 qp.2) qp) := by
        rw [show (Dgood m).filter (fun qp ↦ ¬ qp.1.1 = qp.2.1) = DgoodNe m by
          ext; simp [Dgood, DgoodNe, Dne]; tauto]
        refine Finset.sum_le_sum fun qp hqp ↦ ?_
        have hm' := (Finset.mem_filter.mp hqp).2
        have hmP := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2.isPairing
        have hWeq_eq : #(Finset.univ.filter fun σ : Fin n → Fin q ↦
              IsProperPairingColoring m σ ∧ σ qp.1.1 = σ qp.2.1) =
            #(Finset.univ.filter fun σ : Fin n → Fin q ↦
              IsProperPairingColoring (switchPairing m qp.1 qp.2) σ ∧ σ qp.1.1 = σ qp.2.1) :=
          congrArg Finset.card (by
            ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨hp, hc⟩ ↦ ⟨(isProperPairingColoring_switchPairing_iff_of_same_color
                hmP hc).mpr hp, hc⟩, fun ⟨hp, hc⟩ ↦
              ⟨(isProperPairingColoring_switchPairing_iff_of_same_color hmP hc).mp hp, hc⟩⟩)
        simpa only [pairSame, Wboth, hdiffSq, ← hWeq_eq] using hellinger_ratio_le_abs
          (Z := (coloringCountPairing (q := q) m : ℝ))
          (Z' := (coloringCountPairing (q := q) (switchPairing m qp.1 qp.2) : ℝ))
          (W := Wboth m qp) (Weq := (#(Finset.univ.filter fun σ : Fin n → Fin q ↦
            IsProperPairingColoring m σ ∧ σ qp.1.1 = σ qp.2.1) : ℝ)) (q := (q : ℝ))
          (Nat.cast_pos.mpr (Finset.mem_filter.mp hm).2)
          (Nat.cast_pos.mpr (Finset.mem_filter.mp hm').2) (by positivity) (Nat.cast_nonneg _)
          (hW_le₁ m qp) (hW_le₂ m qp) (Nat.cast_nonneg _)
      calc _ = ∑ m ∈ SC, ((∑ qp ∈ (Dgood m).filter (fun qp ↦ qp.1.1 = qp.2.1),
                  Wboth m qp * hdiffSq m qp) +
                ∑ qp ∈ (Dgood m).filter (fun qp ↦ ¬ qp.1.1 = qp.2.1), Wboth m qp * hdiffSq m qp) :=
              Finset.sum_congr rfl fun m _ ↦ (Finset.sum_filter_add_sum_filter_not _ _ _).symm
        _ ≤ ∑ m ∈ SC, (((d * n : ℕ) : ℝ) * (d : ℝ) + ∑ qp ∈ DgoodNe m,
              (2 * (q : ℝ) * pairSame m qp +
                2 * (q : ℝ) * pairSame (switchPairing m qp.1 qp.2) qp)) :=
            Finset.sum_le_sum fun m hm ↦ add_le_add (hsame m hm) (hdiff m hm)
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_assoc]
    refine hsplit_uv.trans (add_le_add le_rfl ?_)
    have hsum_add : (∑ m ∈ SC, ∑ qp ∈ DgoodNe m,
        (2 * (q : ℝ) * pairSame m qp + 2 * (q : ℝ) * pairSame (switchPairing m qp.1 qp.2) qp)) =
        4 * (q : ℝ) * ∑ m ∈ SC, ∑ qp ∈ DgoodNe m, pairSame m qp := by
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hreidx_m']; ring
    rw [hsum_add]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ abs_nonneg _)
      (by positivity)
  let tv (m : RegPairing d n) (u v : Fin n) :=
    pairCorrelationTV (gibbsProb (pottsKernel d q) (SimpleGraph.pairingToSimpleGraph m) 0) u v
  have htv_sum : ∑ m ∈ SC, ∑ qp ∈ Dne, pairSame m qp ≤
      4 * (d : ℝ) ^ 2 * (#SP : ℝ) * (n : ℝ) ^ 2 * avgPairTV (pottsKernel d q) d n 0 := by
    have h1 : ∀ m ∈ SC, ∑ qp ∈ Dne, pairSame m qp ≤ 4 * (d : ℝ) ^ 2 *
        ∑ u : Fin n, ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ u < v), tv m u v := fun m hm ↦ by
      calc _ ≤ ∑ qp ∈ Dne, 2 * tv m qp.1.1 qp.2.1 :=
            Finset.sum_le_sum fun qp _ ↦ abs_same_color_prob_sub_le_tv hq hm qp.1.1 qp.2.1
        _ = 2 * ∑ qp ∈ (Finset.univ : Finset (RegHalfEdge d n × RegHalfEdge d n)).filter
              (fun p ↦ p.1.1 ≠ p.2.1), tv m qp.1.1 qp.2.1 := by
            rw [← Finset.mul_sum]; congr 2; ext ⟨i, j⟩
            simp only [Dne, D, distinctHalfEdgePairs, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨fun heq ↦ h (congrArg Sigma.fst heq), h⟩⟩
        _ = 2 * ((d : ℝ) ^ 2 * ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter
              (fun p ↦ p.1 ≠ p.2), tv m p.1 p.2) := by
            congr 1
            rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : RegHalfEdge d n × RegHalfEdge d n ↦
                (p.1.1, p.2.1)) (t := (Finset.univ : Finset (Fin n × Fin n)).filter
                fun p ↦ p.1 ≠ p.2) (fun p hp ↦ Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩), Finset.mul_sum]
            refine Finset.sum_congr rfl fun ⟨u, v⟩ huv ↦ ?_
            rw [Finset.sum_congr rfl fun p hp ↦ by
                have h2 := Prod.mk.inj (Finset.mem_filter.mp hp).2; rw [h2.1, h2.2],
              Finset.sum_const, nsmul_eq_mul]
            congr 1
            have hfib : #(((Finset.univ : Finset (RegHalfEdge d n × RegHalfEdge d n)).filter
                fun p ↦ p.1.1 ≠ p.2.1).filter fun p ↦ (p.1.1, p.2.1) = (u, v)) = d ^ 2 := by
              let e : {p : RegHalfEdge d n × RegHalfEdge d n //
                  p.1.1 ≠ p.2.1 ∧ (p.1.1, p.2.1) = (u, v)} ≃ Fin d × Fin d :=
                ⟨fun ⟨⟨⟨_, k₁⟩, ⟨_, k₂⟩⟩, _⟩ ↦ (k₁, k₂),
                 fun ⟨k₁, k₂⟩ ↦ ⟨(⟨u, k₁⟩, ⟨v, k₂⟩), (Finset.mem_filter.mp huv).2, rfl⟩,
                 fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _, heq⟩ ↦ Subtype.ext (by
                   rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; rfl), fun _ ↦ rfl⟩
              rw [Finset.filter_filter, ← Fintype.card_subtype, Fintype.card_congr e,
                Fintype.card_prod, Fintype.card_fin, sq]
            exact_mod_cast hfib
        _ = 4 * (d : ℝ) ^ 2 *
              ∑ u : Fin n, ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ u < v), tv m u v := by
            rw [sum_pairCorrelationTV_offDiag]; ring
    calc _ ≤ ∑ m ∈ SC, 4 * (d : ℝ) ^ 2 *
              ∑ u : Fin n, ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ u < v), tv m u v :=
            Finset.sum_le_sum h1
      _ ≤ ∑ m ∈ SP, 4 * (d : ℝ) ^ 2 *
              ∑ u : Fin n, ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ u < v), tv m u v :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
            mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
              mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
      _ = 4 * (d : ℝ) ^ 2 * (#SP : ℝ) * (n : ℝ) ^ 2 * avgPairTV (pottsKernel d q) d n 0 := by
          rw [avgPairTV]; simp_rw [integral_rrgMeasure_eq_avg_simplePairings, ← Finset.mul_sum]
          rw [show (∑ u : Fin n, ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ u < v),
              ∑ m ∈ SP, tv m u v) =
              ∑ m ∈ SP, ∑ u : Fin n, ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ u < v), tv m u v by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
          have hSP' : (#(simplePairingsFinset d n) : ℝ) ≠ 0 := hSP_pos.ne'
          dsimp only [SP]; field_simp [hSP', Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]
  rw [hE_eq, hsplit, hbd_eq]
  have hdn1_pos : (0 : ℝ) < ((d * n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD_real : (#D : ℝ) = ((d * n : ℕ) : ℝ) * ((d * n - 1 : ℕ) : ℝ) := by exact_mod_cast hD_card
  have hdn_ratio : ((d * n : ℕ) : ℝ) / ((d * n - 1 : ℕ) : ℝ) ≤ 2 :=
    (div_le_iff₀ hdn1_pos).mpr (by exact_mod_cast (by omega : d * n ≤ 2 * (d * n - 1)))
  calc (1 / 2 : ℝ) * (#SC : ℝ)⁻¹ * (#D : ℝ)⁻¹ * (bdSum + bdSum + goodSum)
      ≤ (1 / 2 : ℝ) * (#SC : ℝ)⁻¹ * (#D : ℝ)⁻¹ *
          (2 * ((#SC : ℝ) * ((d * n : ℕ) : ℝ) * ((3 * d + 2 * d ^ 2 : ℕ) : ℝ)) +
            ((#SC : ℝ) * ((d * n : ℕ) : ℝ) * (d : ℝ) + 4 * (q : ℝ) *
              (4 * (d : ℝ) ^ 2 * (#SP : ℝ) * (n : ℝ) ^ 2 * avgPairTV (pottsKernel d q) d n 0))) :=
        by gcongr <;> [linarith; exact hgood_le.trans (by gcongr)]
    _ = ((3 * d + 2 * d ^ 2 : ℝ) + (d : ℝ) / 2) / ((d * n - 1 : ℕ) : ℝ) +
          8 * (q : ℝ) / pcol * (((d * n : ℕ) : ℝ) / ((d * n - 1 : ℕ) : ℝ)) *
            avgPairTV (pottsKernel d q) d n 0 := by
        rw [hD_real, hpcol_eq]; push_cast
        field_simp [hSC_pos.ne', hSP_pos.ne', hdn1_pos.ne',
          Nat.cast_ne_zero.mpr (by omega : d ≠ 0), Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]; ring
    _ ≤ ((3 * d + 2 * d ^ 2 + d : ℝ) / ((d * n - 1 : ℕ) : ℝ)) +
          16 * (q : ℝ) / pcol * avgPairTV (pottsKernel d q) d n 0 := by
        have hpcol_pos : 0 < pcol := by rw [hpcol_eq]; positivity
        have h1 : ((3 * d + 2 * d ^ 2 : ℝ) + (d : ℝ) / 2) / ((d * n - 1 : ℕ) : ℝ) ≤
            (3 * d + 2 * d ^ 2 + d : ℝ) / ((d * n - 1 : ℕ) : ℝ) := by gcongr; linarith
        have h2 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hdn_ratio (show 0 ≤ 8 * (q : ℝ) / pcol by positivity))
          (avgPairTV_potts_zero_nonneg (d := d) (n := n) (q := q))
        have h2eq : 8 * (q : ℝ) / pcol * 2 * avgPairTV (pottsKernel d q) d n 0 =
            16 * (q : ℝ) / pcol * avgPairTV (pottsKernel d q) d n 0 := by ring
        linarith

/-- **Step 1 of Lemma B.2**: under high-probability `q`-colorability and geometric replica
symmetry, the planted Dirichlet energy `ℰ_{ℚ̂_n}(√f, √f)` vanishes along `admissibleFilter d`. -/
theorem plantedDirichletForm_tendsto_zero {d q : ℕ} (hd : 3 ≤ d) (hq : 3 ≤ q)
    (hcol : IsColorableWHP d q) (hrs : IsReplicaSymmetric (pottsKernel d q) d 0) :
    Tendsto (fun n ↦ plantedDirichletForm d n q
        (fun p ↦ Real.sqrt (coloringLikelihoodRatio d n q p)))
      (admissibleFilter d) (𝓝 0) := by
  obtain ⟨cstar, hcstar, hcp⟩ := exists_simpleColorableProb_lower hd (by omega) hcol
  have hnonneg (n : ℕ) : 0 ≤ plantedDirichletForm d n q
      (fun p ↦ Real.sqrt (coloringLikelihoodRatio d n q p)) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun p _ ↦ mul_nonneg
      (plantedColoringPairingPMF_nonneg d n q p) (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
  have hub_ev : ∀ᶠ n in admissibleFilter d,
      plantedDirichletForm d n q (fun p ↦ Real.sqrt (coloringLikelihoodRatio d n q p)) ≤
        ((3 * d + 2 * d ^ 2 + d : ℝ) / ((d * n - 1 : ℕ) : ℝ)) +
          32 * (q : ℝ) * avgPairTV (pottsKernel d q) d n 0 := by
    filter_upwards [hcp, hcol.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      Filter.Eventually.filter_mono inf_le_left (Filter.eventually_ge_atTop 2)] with n hcn hpcol hn2
    have hne : (simpleColorablePairingsFinset d n q).Nonempty := Finset.card_pos.mp (by
      have hpos : 0 < (#(simpleColorablePairingsFinset d n q) : ℝ) /
          (#(SimpleGraph.pairingFinset (RegHalfEdge d n)) : ℝ) :=
        lt_of_lt_of_le hcstar (simpleColorableProb_eq_div d n q ▸ hcn)
      by_contra h0; push Not at h0; simp [Nat.eq_zero_of_le_zero h0] at hpos)
    have hdiv : 16 * (q : ℝ) / (rrgMeasure d n).real
        {G : SimpleGraph (Fin n) | 0 < (canonicalPartitionFn (pottsKernel d q) G 0).re} ≤
        32 * (q : ℝ) := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < _)]; nlinarith [Nat.cast_nonneg (α := ℝ) q]
    exact (plantedDirichletForm_le_avgPairTV (by omega) (by omega) hn2 hne).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hdiv avgPairTV_potts_zero_nonneg))
  have hterm1 : Tendsto (fun n : ℕ ↦ (3 * d + 2 * d ^ 2 + d : ℝ) / ((d * n - 1 : ℕ) : ℝ))
      (admissibleFilter d) (𝓝 0) := (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp
      ((tendsto_sub_atTop_nat 1).comp ((Filter.tendsto_atTop_atTop).mpr fun b ↦
        ⟨b, fun n hn ↦ by nlinarith⟩)))).mono_left inf_le_left
  exact squeeze_zero' (Eventually.of_forall hnonneg) hub_ev
    (by simpa using hterm1.add (by simpa using hrs.2.const_mul (32 * (q : ℝ))))

end SwitchKernel

end Papers.arxiv_2610_40510
