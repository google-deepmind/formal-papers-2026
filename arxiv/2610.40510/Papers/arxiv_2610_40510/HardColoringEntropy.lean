module

/-
Formalization of:
  Zejia Chen, Chunyang Wang, Xinyuan Zhang,
  "Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold"
  (arXiv:2610.40510v2, 2026), https://arxiv.org/abs/2610.40510.
Source sections: Appendix B (KL chain rule) and Section 4 (Lemma 4.22
`lem:coloring-pointwise-rs-free-energy`).
-/

public import Papers.arxiv_2610_40510.HardColoringCoercivity
public import Mathlib.Probability.ConditionalProbability

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Monoid
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Proper-Coloring Relative Entropy and Pointwise RS Free Energy (Lemma 4.22)

Formalization of the KL chain rule and Lemma 4.22 (`lem:coloring-pointwise-rs-free-energy`)
of Chen--Wang--Zhang (arXiv:2610.40510v2):
1. `klDivQuenchedPlanted`, `klDivQuenchedPlanted_eq`, `klDivQuenchedPlanted_nonneg`, and
   `klDivQuenchedPlanted_div_n_tendsto_zero`.
2. **Lemma 4.22 (`coloring_pointwise_rs_free_energy`)**: `IsColorableWHP`, `IsReplicaSymmetric`,
   and `GlobalEntropyCoercivityHyp` imply `IsThermoRS (pottsKernel d q) d 0` and convergence of
   the conditional quenched free energy to `coloringBethePhi d q`.
-/

public section

namespace Papers.arxiv_2610_40510

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Finset Nat ProbabilityTheory

section KLChainRule

/-- Relative entropy `D_KL(ℙ_col ‖ ℚ̂_n)` between the quenched coloring law and planted law. -/
@[expose] noncomputable def klDivQuenchedPlanted (d n q : ℕ) : ℝ :=
  ∑ p : RegPairing d n × (Fin n → Fin q),
    quenchedColoringPMF d n q p * Real.log (coloringLikelihoodRatio d n q p)

/-- Exact identity `D_KL(ℙ_col ‖ ℚ̂_n) = log 𝔼_{CM}[Z] - log c - 𝔼_{ℙ_col}[log Z]`. -/
theorem klDivQuenchedPlanted_eq {d n q : ℕ}
    (hne : (simpleColorablePairingsFinset d n q).Nonempty) :
    klDivQuenchedPlanted d n q =
      Real.log (∫ m, (coloringCountPairing (q := q) m : ℝ) ∂cmMeasure d n) -
        Real.log (simpleColorableProb d n q) -
        ∫ p, Real.log (coloringCountPairing (q := q) p.1 : ℝ) ∂quenchedColoringMeasure d n q := by
  have hP_pos : (0 : ℝ) < (#(SimpleGraph.pairingFinset (RegHalfEdge d n)) : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (hne.mono
      ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))))
  have hSC_pos : (0 : ℝ) < (#(simpleColorablePairingsFinset d n q) : ℝ) :=
    Nat.cast_pos.mpr hne.card_pos
  have hprop_pos : (0 : ℝ) < (#(properPairingColoringsFinset d n q) : ℝ) :=
    Nat.cast_pos.mpr (properPairingColoringsFinset_nonempty_of_simpleColorable hne).card_pos
  have hterm (p : RegPairing d n × (Fin n → Fin q)) :
      quenchedColoringPMF d n q p * Real.log (coloringLikelihoodRatio d n q p) =
        quenchedColoringPMF d n q p *
          (Real.log (∫ m, (coloringCountPairing (q := q) m : ℝ) ∂cmMeasure d n) -
            Real.log (simpleColorableProb d n q)) -
          quenchedColoringPMF d n q p * Real.log (coloringCountPairing (q := q) p.1 : ℝ) := by
    by_cases hp : p.1 ∈ simpleColorablePairingsFinset d n q ∧ IsProperPairingColoring p.1 p.2
    · have hZ_pos : (0 : ℝ) < (coloringCountPairing (q := q) p.1 : ℝ) :=
        Nat.cast_pos.mpr (Finset.mem_filter.mp hp.1).2
      have hlr : coloringLikelihoodRatio d n q p =
          ((#(properPairingColoringsFinset d n q) : ℝ) /
            (#(SimpleGraph.pairingFinset (RegHalfEdge d n)) : ℝ)) /
          ((#(simpleColorablePairingsFinset d n q) : ℝ) /
            (#(SimpleGraph.pairingFinset (RegHalfEdge d n)) : ℝ)) /
          (coloringCountPairing (q := q) p.1 : ℝ) := by
        simp only [coloringLikelihoodRatio, hp.1, ↓reduceIte]
        field_simp [hP_pos.ne', hSC_pos.ne', hZ_pos.ne']
      rw [hlr, ← integral_coloringCountPairing_cmMeasure, ← simpleColorableProb_eq_div,
        Real.log_div (div_pos (by rw [integral_coloringCountPairing_cmMeasure]; positivity)
          (by rw [simpleColorableProb_eq_div]; positivity)).ne' hZ_pos.ne',
        Real.log_div (by rw [integral_coloringCountPairing_cmMeasure]; positivity)
          (by rw [simpleColorableProb_eq_div]; positivity)]
      ring
    · simp [quenchedColoringPMF, hp]
  rw [klDivQuenchedPlanted, integral_quenchedColoringMeasure,
    Finset.sum_congr rfl fun p _ ↦ hterm p, Finset.sum_sub_distrib, ← Finset.sum_mul,
    sum_quenchedColoringPMF hne, one_mul]

/-- Nonnegativity of `D_KL(ℙ_col ‖ ℚ̂_n)` by Gibbs' inequality. -/
theorem klDivQuenchedPlanted_nonneg {d n q : ℕ}
    (hne : (simpleColorablePairingsFinset d n q).Nonempty) :
    0 ≤ klDivQuenchedPlanted d n q := by
  have hpt (p : RegPairing d n × (Fin n → Fin q)) :
      quenchedColoringPMF d n q p - plantedColoringPairingPMF d n q p ≤
        quenchedColoringPMF d n q p * Real.log (coloringLikelihoodRatio d n q p) := by
    by_cases hp : p.1 ∈ simpleColorablePairingsFinset d n q ∧ IsProperPairingColoring p.1 p.2
    · have hp_prop : p ∈ properPairingColoringsFinset d n q := Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp.1).1).1,
          Finset.mem_univ _⟩, hp.2⟩
      have hSC_pos : (0 : ℝ) < (#(simpleColorablePairingsFinset d n q) : ℝ) :=
        Nat.cast_pos.mpr hne.card_pos
      have hZ_pos : (0 : ℝ) < (coloringCountPairing (q := q) p.1 : ℝ) :=
        Nat.cast_pos.mpr (Finset.mem_filter.mp hp.1).2
      have hprop_pos : (0 : ℝ) < (#(properPairingColoringsFinset d n q) : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨p, hp_prop⟩)
      have hPpos : 0 < quenchedColoringPMF d n q p := by
        simp only [quenchedColoringPMF, hp, and_self, ↓reduceIte]; positivity
      have hQpos : 0 < plantedColoringPairingPMF d n q p := by
        simp only [plantedColoringPairingPMF, hp_prop, ↓reduceIte]; positivity
      have hrat : coloringLikelihoodRatio d n q p =
          quenchedColoringPMF d n q p / plantedColoringPairingPMF d n q p := by
        simp only [coloringLikelihoodRatio, quenchedColoringPMF, plantedColoringPairingPMF,
          hp, hp_prop, and_self, ↓reduceIte]
        field_simp [hSC_pos.ne', hZ_pos.ne', hprop_pos.ne']
      have hlog := Real.log_le_sub_one_of_pos (div_pos hQpos hPpos)
      rw [Real.log_div hQpos.ne' hPpos.ne'] at hlog
      rw [hrat, Real.log_div hPpos.ne' hQpos.ne']
      have hm := mul_le_mul_of_nonneg_left hlog hPpos.le
      rw [mul_sub, mul_sub, mul_one, mul_div_cancel₀ _ hPpos.ne'] at hm; linarith
    · simp [quenchedColoringPMF, hp, plantedColoringPairingPMF_nonneg d n q p]
  have hsum := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) ↦ hpt p
  rw [Finset.sum_sub_distrib, sum_quenchedColoringPMF hne,
    sum_plantedColoringPairingPMF (properPairingColoringsFinset_nonempty_of_simpleColorable hne),
    sub_self] at hsum
  exact hsum

private lemma liftedProfileDensity_entropy_eq {d n q : ℕ}
    {σ₀ : Fin n → Fin q} {m₀ : RegPairing d n} {E : Fin q → Fin q → ℕ}
    (hm₀ : m₀ ∈ compatiblePairings d σ₀ E)
    (hfeas : IsFeasibleProfile n d q (vertexSpinCount σ₀) E)
    (hdiag : ∀ a, E a a = 0)
    (hPpos : 0 < quenchedProfileProb d n q (vertexSpinCount σ₀, E)) :
    quenchedProfileProb d n q (vertexSpinCount σ₀, E) *
        prodPermEntropy (fun a ↦ d * vertexSpinCount σ₀ a) (liftedProfileDensity σ₀ m₀) =
      ∑ p ∈ (properPairingColoringsFinset d n q).filter
          (fun p ↦ spinProfile p.2 p.1 = (vertexSpinCount σ₀, E)),
        quenchedColoringPMF d n q p *
          Real.log ((plantedProfileProb d n q (vertexSpinCount σ₀, E) /
              quenchedProfileProb d n q (vertexSpinCount σ₀, E)) *
            coloringLikelihoodRatio d n q p) := by
  let vCount := vertexSpinCount σ₀
  let τ := (vCount, E)
  let N : Fin q → ℕ := fun a ↦ d * vCount a
  let f_τ := liftedProfileDensity σ₀ m₀
  let A := #(Finset.univ.filter fun σ : Fin n → Fin q ↦ vertexSpinCount σ = vCount)
  let F := ∏ p ∈ strictUpperPairs q, (E p.1 p.2)!
  have hsp₀ : spinProfile σ₀ m₀ = τ := Prod.ext rfl (Finset.mem_filter.mp hm₀).2
  have hcardP : Fintype.card (ProdPerm N) = #(compatiblePairings d σ₀ E) * F := by
    rw [Fintype.card_pi]
    have h1 : (∏ a : Fin q, Fintype.card (Equiv.Perm (Fin (N a)))) = ∏ a : Fin q, (N a)! :=
      Finset.prod_congr rfl fun a _ ↦ by rw [Fintype.card_perm, Fintype.card_fin]
    have hmul := card_compatiblePairings_mul d σ₀ E hfeas
    rw [show (∏ a : Fin q, (E a a)‼) = 1 from Finset.prod_eq_one fun a _ ↦ by simp [hdiag a],
      mul_one] at hmul
    exact h1.trans hmul.symm
  have hF_ne : (F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ ↦
    Nat.factorial_ne_zero _)
  have hN_ne : (#(compatiblePairings d σ₀ E) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨m₀, hm₀⟩).ne'
  have hlhs : quenchedProfileProb d n q τ * prodPermEntropy N f_τ =
      (A : ℝ) * ∑ m ∈ compatiblePairings d σ₀ E, quenchedColoringPMF d n q (m, σ₀) *
        Real.log ((plantedProfileProb d n q τ / quenchedProfileProb d n q τ) *
          coloringLikelihoodRatio d n q (m, σ₀)) := by
    rw [prodPermEntropy, prodPermExpect, hcardP, Nat.cast_mul,
      ← Finset.sum_fiberwise_of_maps_to (g := liftPairing σ₀ m₀)
        (t := compatiblePairings d σ₀ E) (fun ω _ ↦ liftPairing_mem hm₀ ω)]
    have hsum_ω : ∑ m ∈ compatiblePairings d σ₀ E,
          ∑ ω ∈ (Finset.univ : Finset (ProdPerm N)).filter (fun ω ↦ liftPairing σ₀ m₀ ω = m),
            f_τ ω * Real.log (f_τ ω) =
        (F : ℝ) * ((A : ℝ) * (#(compatiblePairings d σ₀ E) : ℝ) / quenchedProfileProb d n q τ) *
          ∑ m ∈ compatiblePairings d σ₀ E, quenchedColoringPMF d n q (m, σ₀) *
            Real.log ((plantedProfileProb d n q τ / quenchedProfileProb d n q τ) *
              coloringLikelihoodRatio d n q (m, σ₀)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.sum_congr (g := fun _ ↦
          ((A : ℝ) * (#(compatiblePairings d σ₀ E) : ℝ) / quenchedProfileProb d n q τ) *
            quenchedColoringPMF d n q (m, σ₀) *
            Real.log ((plantedProfileProb d n q τ / quenchedProfileProb d n q τ) *
              coloringLikelihoodRatio d n q (m, σ₀))) rfl fun ω hω ↦ by
          have h1 := liftedProfileDensity_eq_pmf hm₀ hdiag ω
          dsimp only at h1
          rw [(Finset.mem_filter.mp hω).2] at h1
          have h2 : f_τ ω = (plantedProfileProb d n q τ / quenchedProfileProb d n q τ) *
              coloringLikelihoodRatio d n q (m, σ₀) := by
            dsimp only [f_τ, liftedProfileDensity]; rw [hsp₀, (Finset.mem_filter.mp hω).2]
          exact congrArg₂ (· * Real.log ·) h1 h2,
        Finset.sum_const, nsmul_eq_mul, card_liftPairing_fiber hm₀ hm hfeas hdiag]; ring
    have hP_ne : quenchedProfileProb d n q τ ≠ 0 := hPpos.ne'
    rw [hsum_ω]; field_simp [hF_ne, hN_ne, hP_ne]
  rw [show quenchedProfileProb d n q (vertexSpinCount σ₀, E) *
      prodPermEntropy (fun a ↦ d * vertexSpinCount σ₀ a) (liftedProfileDensity σ₀ m₀) =
      quenchedProfileProb d n q τ * prodPermEntropy N f_τ from rfl, hlhs]
  have hfib_eq : (properPairingColoringsFinset d n q).filter
        (fun p ↦ spinProfile p.2 p.1 = τ) =
      (Finset.univ.filter fun σ : Fin n → Fin q ↦ vertexSpinCount σ = vCount).biUnion
        fun σ ↦ (compatiblePairings d σ E).image fun m ↦ (m, σ) := by
    ext ⟨m, σ⟩
    simp only [Finset.mem_filter, properPairingColoringsFinset, Finset.mem_product,
      Finset.mem_univ, true_and, and_true, Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq,
      compatiblePairings, spinProfile, τ]
    constructor
    · rintro ⟨⟨hmP, _⟩, hv, hE⟩
      exact ⟨σ, hv, m, ⟨hmP, hE⟩, rfl, rfl⟩
    · rintro ⟨σ', hσ', m', ⟨hmP', hE'⟩, rfl, rfl⟩
      refine ⟨⟨hmP', fun h heq ↦ ?_⟩, hσ', hE'⟩
      have h0 : halfEdgeEdgeCount (fun u ↦ σ' u.1) m' (σ' h.1) (σ' h.1) = 0 :=
        (congrFun (congrFun hE' (σ' h.1)) (σ' h.1)).trans (hdiag _)
      exact (Finset.card_pos.mpr ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, heq.symm⟩⟩).ne'
        h0
  have hdisj : Set.PairwiseDisjoint
      (↑(Finset.univ.filter fun σ : Fin n → Fin q ↦ vertexSpinCount σ = vCount) :
        Set (Fin n → Fin q))
      (fun σ ↦ (compatiblePairings d σ E).image fun m ↦ (m, σ)) := fun σ₁ _ σ₂ _ hne ↦
    Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      obtain ⟨_, _, h1'⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
      exact hne ((Prod.mk.inj h1').2.trans (Prod.mk.inj h2').2.symm)
  rw [hfib_eq, Finset.sum_biUnion hdisj]
  let Flog (m : RegPairing d n) : ℝ := Real.log ((plantedProfileProb d n q τ /
    quenchedProfileProb d n q τ) * coloringLikelihoodRatio d n q (m, σ₀))
  have hlog_inv (π : Equiv.Perm (Fin n)) (m : RegPairing d n) : Flog (actPairing π m) = Flog m := by
    dsimp only [Flog, coloringLikelihoodRatio]
    simp only [actPairing_mem_simpleColorable, actPairing_coloringCount]
  calc _ = ∑ _σ ∈ Finset.univ.filter (fun σ : Fin n → Fin q ↦ vertexSpinCount σ = vCount),
            ∑ m ∈ compatiblePairings d σ₀ E, quenchedColoringPMF d n q (m, σ₀) * Flog m := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Fin q ↦ vertexSpinCount σ = vCount),
          ∑ m ∈ compatiblePairings d σ E, quenchedColoringPMF d n q (m, σ) * Flog m :=
        Finset.sum_congr rfl fun σ hσ ↦
          (sum_compatiblePairings_invariant (Finset.mem_filter.mp hσ).2 Flog hlog_inv).symm
    _ = _ := Finset.sum_congr rfl fun σ _ ↦ by
        rw [Finset.sum_image fun _ _ _ _ h ↦ (Prod.mk.inj h).1]
        exact Finset.sum_congr rfl fun m _ ↦ rfl

private lemma retained_profile_kl_le {d n q : ℕ} (hd : 3 ≤ d) (hq : 3 ≤ q) (hn1 : 1 ≤ n)
    (heven : Even (d * n)) {cstar ε η : ℝ} (hcstar : 0 < cstar) (hε : 0 < ε) (hη : 0 < η)
    (hcn : cstar ≤ simpleColorableProb d n q)
    (hne : (simpleColorablePairingsFinset d n q).Nonempty)
    (hlog_n : ((q + q * q + 2 : ℕ) : ℝ) * Real.log (n : ℝ) - Real.log cstar ≤ 2 * (n : ℝ))
    (hcstar_n : 1 / cstar ≤ (n : ℝ))
    (hc₀dn : 2 ≤ (1 / (2 * (q : ℝ) ^ 2)) * ((d * n : ℕ) : ℝ))
    (hlr_le : ∀ p, coloringLikelihoodRatio d n q p ≤ (q : ℝ) ^ n / cstar)
    (hcoerc_n : ∀ (N : Fin q → ℕ),
      (∀ a, ((d : ℝ) * (1 / (2 * (q : ℝ) ^ 2))) * (n : ℝ) ≤ (N a : ℝ) ∧
        (N a : ℝ) ≤ (d : ℝ) * (n : ℝ)) →
      ∀ f : ProdPerm N → ℝ,
        (∀ ω, 0 ≤ f ω ∧ f ω ≤ Real.exp ((Real.log (q : ℝ) + 2) * (n : ℝ))) →
        prodPermExpect N f = 1 →
        (∀ S, IsConsistentRestriction S →
          prodPermCondL2 S (fun ω ↦ Real.sqrt (f ω)) ≤
            (n : ℝ) ^ (((q + q * q + 2 + 1 : ℕ) : ℝ) / 2) *
              (2 * Real.exp 3 / (1 / (2 * (q : ℝ) ^ 2)) ^ 2) ^ (restrictionSize S)) →
        (ε / 4) * (n : ℝ) ≤ prodPermEntropy N f →
        η ≤ prodPermDirichlet N (fun ω ↦ Real.sqrt (f ω)))
    {τ : (Fin q → ℕ) × (Fin q → Fin q → ℕ)} (hτ : τ ∈ retainedProfilesFinset d n q) :
    ∑ p ∈ (properPairingColoringsFinset d n q).filter (fun p ↦ spinProfile p.2 p.1 = τ),
        quenchedColoringPMF d n q p * Real.log (coloringLikelihoodRatio d n q p) ≤
      (∑ p ∈ (properPairingColoringsFinset d n q).filter (fun p ↦ spinProfile p.2 p.1 = τ),
          quenchedColoringPMF d n q p * (-Real.log (plantedProfileProb d n q τ))) +
        (ε / 4) * (n : ℝ) * quenchedProfileProb d n q τ +
        (n : ℝ) * ((Real.log (q : ℝ) + 2) / η) * (2 / (1 / (2 * (q : ℝ) ^ 2)) ^ 2) * ((1 / 2 : ℝ) *
          ∑ p ∈ (properPairingColoringsFinset d n q).filter (fun p ↦ spinProfile p.2 p.1 = τ),
            plantedColoringPairingPMF d n q p * (#(distinctHalfEdgePairs d n) : ℝ)⁻¹ *
              ∑ qp ∈ distinctHalfEdgePairs d n,
                (Real.sqrt (coloringLikelihoodRatio d n q (colorSwitchStep p.1 p.2 qp.1 qp.2, p.2))
                  - Real.sqrt (coloringLikelihoodRatio d n q p)) ^ 2) := by
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let c₀ : ℝ := 1 / (2 * (q : ℝ) ^ 2)
  have hc₀ : 0 < c₀ := by positivity
  have hc₀1 : c₀ ≤ 1 := by dsimp only [c₀]; rw [div_le_one (by positivity)]; nlinarith
  let K₀ : ℕ := q + q * q + 2
  let L_ent : ℝ := Real.log (q : ℝ) + 2
  have hL_pos : 0 < L_ent := by
    have : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by linarith); positivity
  let A_ent : ℝ := 2 * Real.exp 3 / c₀ ^ 2
  have hA_ge1 : 1 ≤ A_ent := by
    dsimp only [A_ent]; rw [le_div_iff₀ (by positivity)]
    have hc₀_sq : c₀ ^ 2 ≤ 1 := by nlinarith
    have hexp : (1 : ℝ) ≤ Real.exp 3 := Real.one_le_exp (by norm_num)
    nlinarith
  have hτ_filt := Finset.mem_filter.mp hτ
  obtain ⟨p₀, hp₀, hp₀_eq⟩ := Finset.mem_image.mp hτ_filt.1
  rcases p₀ with ⟨m₀, σ₀⟩
  have hm₀_prop := Finset.mem_filter.mp hp₀
  have hm₀P := SimpleGraph.mem_pairingFinset.mp (Finset.mem_product.mp hm₀_prop.1).1
  obtain ⟨hfeas₀, hdiag₀⟩ := isFeasibleProfile_of_proper hm₀P hm₀_prop.2
  rw [hp₀_eq] at hfeas₀ hdiag₀
  have hv_eq : vertexSpinCount σ₀ = τ.1 := (Prod.mk.inj hp₀_eq).1
  have hE_eq : halfEdgeEdgeCount (fun h ↦ σ₀ h.1) m₀ = τ.2 := (Prod.mk.inj hp₀_eq).2
  have hτ_pair : (vertexSpinCount σ₀, τ.2) = τ := Prod.ext hv_eq rfl
  have hm₀_compat : m₀ ∈ compatiblePairings d σ₀ τ.2 :=
    Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hm₀_prop.1).1, hE_eq⟩
  have hP_lo : (n : ℝ) ^ (-(K₀ : ℤ)) ≤ quenchedProfileProb d n q τ := hτ_filt.2.2.2
  have hPpos : 0 < quenchedProfileProb d n q τ := lt_of_lt_of_le (by positivity) hP_lo
  have hPle1 : quenchedProfileProb d n q τ ≤ 1 := by
    unfold quenchedProfileProb
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
      quenchedColoringPMF_nonneg d n q _).trans_eq (sum_quenchedColoringPMF hne)
  have hQpos : 0 < plantedProfileProb d n q τ := by
    have h2 := (profile_fiber_sums hm₀_compat hdiag₀).2
    rw [hτ_pair] at h2; rw [h2]
    have hApos : 0 < #(Finset.univ.filter fun σ : Fin n → Fin q ↦
        vertexSpinCount σ = vertexSpinCount σ₀) :=
      Finset.card_pos.mpr ⟨σ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have hNpos : 0 < #(compatiblePairings d σ₀ τ.2) := Finset.card_pos.mpr ⟨m₀, hm₀_compat⟩
    have hppos : 0 < #(properPairingColoringsFinset d n q) := Finset.card_pos.mpr ⟨(m₀, σ₀), hp₀⟩
    positivity
  have hQle1 : plantedProfileProb d n q τ ≤ 1 := by
    unfold plantedProfileProb
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
      plantedColoringPairingPMF_nonneg d n q _).trans_eq
      (sum_plantedColoringPairingPMF ⟨(m₀, σ₀), hp₀⟩)
  let N : Fin q → ℕ := fun a ↦ d * vertexSpinCount σ₀ a
  let f_τ := liftedProfileDensity σ₀ m₀
  have hf_bounds (ω : ProdPerm N) : 0 ≤ f_τ ω ∧ f_τ ω ≤ Real.exp (L_ent * (n : ℝ)) := by
    refine ⟨mul_nonneg (by rw [hp₀_eq]; exact div_nonneg hQpos.le hPpos.le)
      (by dsimp only [coloringLikelihoodRatio]; split_ifs <;> positivity), ?_⟩
    calc f_τ ω ≤ (1 / (n : ℝ) ^ (-(K₀ : ℤ))) * ((q : ℝ) ^ n / cstar) := by
          dsimp only [f_τ]; rw [liftedProfileDensity, hp₀_eq]
          exact mul_le_mul (div_le_div₀ zero_le_one hQle1 (by positivity) hP_lo)
            (hlr_le _) (by dsimp only [coloringLikelihoodRatio]; split_ifs <;> positivity)
            (by positivity)
      _ = (q : ℝ) ^ n * (n : ℝ) ^ K₀ / cstar := by rw [zpow_neg, zpow_natCast]; field_simp
      _ ≤ Real.exp (L_ent * (n : ℝ)) := by
          rw [← Real.exp_log (show 0 < (q : ℝ) ^ n * (n : ℝ) ^ K₀ / cstar by positivity)]
          apply Real.exp_le_exp.mpr
          rw [Real.log_div (by positivity) hcstar.ne',
            Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
          dsimp only [L_ent]; linarith
  have hf_exp1 : prodPermExpect N f_τ = 1 :=
    liftedProfileDensity_expect_one hm₀_compat (hv_eq ▸ hfeas₀) hdiag₀ (by rwa [hτ_pair])
  have hN_bounds (a : Fin q) : ((d : ℝ) * c₀) * (n : ℝ) ≤ (N a : ℝ) ∧
      (N a : ℝ) ≤ (d : ℝ) * (n : ℝ) := by
    refine ⟨?_, ?_⟩
    · have := mul_le_mul_of_nonneg_left (hv_eq ▸ hτ_filt.2.1 a) (Nat.cast_nonneg d)
      dsimp only [N]; rw [Nat.cast_mul]; linarith
    · have : vertexSpinCount σ₀ a ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
      exact_mod_cast Nat.mul_le_mul_left d this
  have hf_condL2 (S : ∀ a : Fin q, Finset (Fin (N a) × Fin (N a)))
      (hS : IsConsistentRestriction S) :
      prodPermCondL2 S (fun ω ↦ Real.sqrt (f_τ ω)) ≤
        (n : ℝ) ^ (((K₀ + 1 : ℕ) : ℝ) / 2) * A_ent ^ (restrictionSize S) := by
    rw [prodPermCondL2]
    have hsq : ∑ ω ∈ restrictionEvent S, Real.sqrt (f_τ ω) ^ 2 =
        ∑ ω ∈ restrictionEvent S, f_τ ω :=
      Finset.sum_congr rfl fun ω _ ↦ Real.sq_sqrt (hf_bounds ω).1
    rw [hsq]
    have h2 := step2_condL2_sq_bound (by omega) hn1 heven hm₀_compat (hv_eq ▸ hfeas₀)
      hdiag₀ hc₀ hc₀1 (fun a ↦ hv_eq ▸ hτ_filt.2.1 a) hτ_filt.2.2.1
      (by rwa [hτ_pair]) hne S hS
    rw [hτ_pair] at h2
    have hfac : (quenchedProfileProb d n q τ * simpleColorableProb d n q)⁻¹ ≤
        (n : ℝ) ^ (K₀ + 1) := by
      rw [inv_le_comm₀ (mul_pos hPpos (lt_of_lt_of_le hcstar hcn)) (by positivity)]
      calc ((n : ℝ) ^ (K₀ + 1))⁻¹ = (n : ℝ) ^ (-(K₀ : ℤ)) * (n : ℝ)⁻¹ := by
            rw [pow_succ, mul_inv, zpow_neg, zpow_natCast]
        _ ≤ quenchedProfileProb d n q τ * cstar :=
            mul_le_mul hP_lo ((inv_le_comm₀ hn_pos hcstar).mpr (by rwa [one_div] at hcstar_n))
              (by positivity) hPpos.le
        _ ≤ quenchedProfileProb d n q τ * simpleColorableProb d n q :=
            mul_le_mul_of_nonneg_left hcn hPpos.le
    have hle_sq : (#(restrictionEvent S) : ℝ)⁻¹ * ∑ ω ∈ restrictionEvent S, f_τ ω ≤
        ((n : ℝ) ^ (((K₀ + 1 : ℕ) : ℝ) / 2) * A_ent ^ (restrictionSize S)) ^ 2 := by
      calc _ ≤ (n : ℝ) ^ (K₀ + 1) * A_ent ^ (restrictionSize S) :=
            h2.trans (mul_le_mul_of_nonneg_right hfac (by positivity))
        _ ≤ (n : ℝ) ^ (K₀ + 1) * (A_ent ^ (restrictionSize S)) ^ 2 := by
            have hA1 : 1 ≤ A_ent ^ (restrictionSize S) := one_le_pow₀ hA_ge1
            exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
        _ = _ := by
            rw [mul_pow, ← Real.rpow_natCast (n : ℝ) (K₀ + 1),
              ← Real.rpow_natCast ((n : ℝ) ^ (((K₀ + 1 : ℕ) : ℝ) / 2)) 2,
              ← Real.rpow_mul hn_pos.le]
            congr 2; push_cast; ring
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hle_sq⟩
  have hent_le : prodPermEntropy N f_τ ≤
      (ε / 4) * (n : ℝ) + (L_ent * (n : ℝ) / η) *
        prodPermDirichlet N (fun ω ↦ Real.sqrt (f_τ ω)) := by
    have hdir_nn : 0 ≤ prodPermDirichlet N (fun ω ↦ Real.sqrt (f_τ ω)) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ ↦
        mul_nonneg (by positivity) (Finset.sum_nonneg fun ω _ ↦
          mul_nonneg (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (by
            have := hN_bounds a; have : (2 : ℝ) ≤ ((d : ℝ) * c₀) * (n : ℝ) := by
              rw [Nat.cast_mul] at hc₀dn; linarith
            linarith)))
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)))
    by_cases hent_big : (ε / 4) * (n : ℝ) ≤ prodPermEntropy N f_τ
    · have hdir_ge := hcoerc_n N hN_bounds f_τ hf_bounds hf_exp1 hf_condL2 hent_big
      have hent_ub : prodPermEntropy N f_τ ≤ L_ent * (n : ℝ) := by
        calc prodPermEntropy N f_τ
            ≤ prodPermExpect N (fun ω ↦ f_τ ω * (L_ent * (n : ℝ))) := by
              rw [prodPermEntropy, prodPermExpect, prodPermExpect]
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ ↦ ?_) (by positivity)
              by_cases h0 : f_τ ω = 0; · simp [h0]
              have hpos : 0 < f_τ ω := lt_of_le_of_ne (hf_bounds ω).1 (Ne.symm h0)
              exact mul_le_mul_of_nonneg_left
                ((Real.log_le_log hpos (hf_bounds ω).2).trans_eq (Real.log_exp _)) hpos.le
          _ = L_ent * (n : ℝ) := by
              rw [prodPermExpect, ← Finset.sum_mul, ← mul_assoc, mul_comm _ (L_ent * (n : ℝ)),
                mul_assoc, ← prodPermExpect, hf_exp1, mul_one]
      have h1 : L_ent * (n : ℝ) ≤ (L_ent * (n : ℝ) / η) *
          prodPermDirichlet N (fun ω ↦ Real.sqrt (f_τ ω)) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hη]
        exact mul_le_mul_of_nonneg_left hdir_ge (by positivity)
      linarith [show 0 ≤ (ε / 4) * (n : ℝ) by positivity]
    · linarith [mul_nonneg (show 0 ≤ L_ent * (n : ℝ) / η by positivity) hdir_nn]
  have hent_eq : quenchedProfileProb d n q τ * prodPermEntropy N f_τ =
      ∑ p ∈ (properPairingColoringsFinset d n q).filter (fun p ↦ spinProfile p.2 p.1 = τ),
        quenchedColoringPMF d n q p *
          Real.log ((plantedProfileProb d n q τ / quenchedProfileProb d n q τ) *
            coloringLikelihoodRatio d n q p) := by
    have h := liftedProfileDensity_entropy_eq hm₀_compat (hv_eq ▸ hfeas₀) hdiag₀ (by rwa [hτ_pair])
    rwa [hτ_pair] at h
  have hkl_τ : ∑ p ∈ (properPairingColoringsFinset d n q).filter
        (fun p ↦ spinProfile p.2 p.1 = τ),
        quenchedColoringPMF d n q p * Real.log (coloringLikelihoodRatio d n q p) ≤
      (∑ p ∈ (properPairingColoringsFinset d n q).filter (fun p ↦ spinProfile p.2 p.1 = τ),
          quenchedColoringPMF d n q p * (-Real.log (plantedProfileProb d n q τ))) +
        quenchedProfileProb d n q τ * prodPermEntropy N f_τ := by
    rw [hent_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    by_cases hsc : p.1 ∈ simpleColorablePairingsFinset d n q ∧ IsProperPairingColoring p.1 p.2
    · have hlr_pos : 0 < coloringLikelihoodRatio d n q p := by
        simp only [coloringLikelihoodRatio, hsc.1, ↓reduceIte]
        have hZpos : 0 < coloringCountPairing (q := q) p.1 := (Finset.mem_filter.mp hsc.1).2
        have hp_pos : 0 < #(properPairingColoringsFinset d n q) :=
          (properPairingColoringsFinset_nonempty_of_simpleColorable hne).card_pos
        have hsc_pos : 0 < #(simpleColorablePairingsFinset d n q) := hne.card_pos
        positivity
      rw [Real.log_mul (div_pos hQpos hPpos).ne' hlr_pos.ne', Real.log_div hQpos.ne' hPpos.ne']
      have hlogP : Real.log (quenchedProfileProb d n q τ) ≤ 0 := Real.log_nonpos hPpos.le hPle1
      have := mul_nonpos_of_nonneg_of_nonpos (quenchedColoringPMF_nonneg d n q p) hlogP
      linarith
    · simp [quenchedColoringPMF, hsc]
  have hdir_τ := step3_profile_dirichlet_le hm₀_compat (hv_eq ▸ hfeas₀) hdiag₀ hc₀
    (fun a ↦ hv_eq ▸ hτ_filt.2.1 a) hc₀dn (by rwa [hτ_pair])
  dsimp only at hdir_τ
  rw [hτ_pair] at hdir_τ
  have hmul_ent := mul_le_mul_of_nonneg_left hent_le hPpos.le
  have hmul_dir := mul_le_mul_of_nonneg_left hdir_τ (show 0 ≤ L_ent * (n : ℝ) / η by positivity)
  change _ ≤ _ + _ + (n : ℝ) * (L_ent / η) * (2 / c₀ ^ 2) * _
  dsimp only [N, f_τ] at hmul_ent
  linarith [show quenchedProfileProb d n q τ * ((ε / 4) * (n : ℝ) +
      L_ent * (n : ℝ) / η * prodPermDirichlet (fun a ↦ d * vertexSpinCount σ₀ a)
        (fun ω ↦ Real.sqrt (liftedProfileDensity σ₀ m₀ ω))) =
      (ε / 4) * (n : ℝ) * quenchedProfileProb d n q τ +
      L_ent * (n : ℝ) / η * (quenchedProfileProb d n q τ *
        prodPermDirichlet (fun a ↦ d * vertexSpinCount σ₀ a)
          (fun ω ↦ Real.sqrt (liftedProfileDensity σ₀ m₀ ω))) by ring,
    show L_ent * (n : ℝ) / η * ((2 / c₀ ^ 2) * ((1 / 2 : ℝ) *
      ∑ p ∈ (properPairingColoringsFinset d n q).filter (fun p ↦ spinProfile p.2 p.1 = τ),
        plantedColoringPairingPMF d n q p * (#(distinctHalfEdgePairs d n) : ℝ)⁻¹ *
          ∑ qp ∈ distinctHalfEdgePairs d n,
            (Real.sqrt (coloringLikelihoodRatio d n q (colorSwitchStep p.1 p.2 qp.1 qp.2, p.2)) -
              Real.sqrt (coloringLikelihoodRatio d n q p)) ^ 2)) =
      (n : ℝ) * (L_ent / η) * (2 / c₀ ^ 2) * ((1 / 2 : ℝ) *
        ∑ p ∈ (properPairingColoringsFinset d n q).filter (fun p ↦ spinProfile p.2 p.1 = τ),
          plantedColoringPairingPMF d n q p * (#(distinctHalfEdgePairs d n) : ℝ)⁻¹ *
            ∑ qp ∈ distinctHalfEdgePairs d n,
              (Real.sqrt (coloringLikelihoodRatio d n q (colorSwitchStep p.1 p.2 qp.1 qp.2, p.2)) -
                Real.sqrt (coloringLikelihoodRatio d n q p)) ^ 2) by ring]

private lemma sum_retained_fiber_le {d n q : ℕ}
    (H : RegPairing d n × (Fin n → Fin q) → ℝ) (hH : ∀ p, 0 ≤ H p) :
    ∑ τ ∈ retainedProfilesFinset d n q,
      ∑ p ∈ (properPairingColoringsFinset d n q).filter (fun p ↦ spinProfile p.2 p.1 = τ),
        H p ≤ ∑ p : RegPairing d n × (Fin n → Fin q), H p := by
  classical
  rw [← Finset.sum_biUnion (fun τ₁ _ τ₂ _ hne ↦ Finset.disjoint_left.mpr fun p h1 h2 ↦
    hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ ↦ hH p

/-- **Main Appendix B entropy theorem**: under `IsColorableWHP`, `IsReplicaSymmetric`, and
`GlobalEntropyCoercivityHyp`, `(1/n) * D_KL(ℙ_col ‖ ℚ̂_n) → 0` along `admissibleFilter d`. -/
theorem klDivQuenchedPlanted_div_n_tendsto_zero {d q : ℕ} (hd : 3 ≤ d) (hq : 3 ≤ q)
    (hcol : IsColorableWHP d q) (hrs : IsReplicaSymmetric (pottsKernel d q) d 0)
    (hcoerc : GlobalEntropyCoercivityHyp) :
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * klDivQuenchedPlanted d n q)
      (admissibleFilter d) (𝓝 0) := by
  obtain ⟨cstar, hcstar, hcp⟩ := exists_simpleColorableProb_lower hd (by omega) hcol
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  let c₀ : ℝ := 1 / (2 * (q : ℝ) ^ 2)
  have hc₀ : 0 < c₀ := by positivity
  have hc₀1 : c₀ ≤ 1 := by dsimp only [c₀]; rw [div_le_one (by positivity)]; nlinarith
  let K₀ : ℕ := q + q * q + 2
  let L_ent : ℝ := Real.log (q : ℝ) + 2
  have hL_pos : 0 < L_ent := by
    have : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by linarith)
    positivity
  let A_ent : ℝ := 2 * Real.exp 3 / c₀ ^ 2
  have hA_ge1 : 1 ≤ A_ent := by
    have hexp3 : (1 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
    have hc₀sq : c₀ ^ 2 ≤ 1 := by nlinarith
    dsimp only [A_ent]; rw [one_le_div (by positivity)]; nlinarith
  have hnn : ∀ᶠ n : ℕ in admissibleFilter d, 0 ≤ (1 / (n : ℝ)) * klDivQuenchedPlanted d n q := by
    filter_upwards [hcp, Filter.Eventually.filter_mono inf_le_left (Filter.eventually_ge_atTop 1)]
      with n hcn _
    have hne : (simpleColorablePairingsFinset d n q).Nonempty := Finset.card_pos.mp (by
      have hpos : 0 < (#(simpleColorablePairingsFinset d n q) : ℝ) /
          (#(SimpleGraph.pairingFinset (RegHalfEdge d n)) : ℝ) :=
        lt_of_lt_of_le hcstar (simpleColorableProb_eq_div d n q ▸ hcn)
      by_contra h0; push Not at h0; simp [Nat.eq_zero_of_le_zero h0] at hpos)
    exact mul_nonneg (by positivity) (klDivQuenchedPlanted_nonneg hne)
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨η, hη, n₀, hcoerc_app⟩ := hcoerc q (by omega) ((d : ℝ) * c₀) (d : ℝ) L_ent A_ent
    ((K₀ + 1 : ℕ) : ℝ) (ε / 4) (by positivity) (by positivity) hL_pos hA_ge1 (by positivity)
    (by linarith)
  have hprof := (profile_neg_log_planted_tendsto_zero hd hq hcol hrs).eventually
    (Iio_mem_nhds (show 0 < ε / 4 by linarith))
  have hdir := (plantedDirichletForm_tendsto_zero hd hq hcol hrs).eventually
    (Iio_mem_nhds (div_pos (show 0 < ε / 4 by linarith)
      (show 0 < (L_ent / η) * (2 / c₀ ^ 2) by positivity)))
  have hdisc := (retainedProfiles_compl_tendsto_zero hd hq hcol hrs).eventually
    (Iio_mem_nhds (div_pos (show 0 < ε / 4 by linarith) hL_pos))
  have hlog_small : ∀ᶠ n : ℕ in admissibleFilter d,
      ((K₀ : ℝ) * Real.log (n : ℝ) - Real.log cstar) ≤ 2 * (n : ℝ) ∧
        1 / cstar ≤ (n : ℝ) ∧ 2 ≤ c₀ * ((d * n : ℕ) : ℝ) ∧ n₀ ≤ n ∧ 1 ≤ n := by
    have h1 : Tendsto (fun n : ℕ ↦ ((K₀ : ℝ) * (Real.log (n : ℝ) / (n : ℝ)) +
        (-Real.log cstar) / (n : ℝ))) atTop (𝓝 0) := by
      have hlogx : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
        simpa [Real.rpow_neg_one, div_eq_mul_inv] using
          Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      simpa using ((hlogx.comp tendsto_natCast_atTop_atTop).const_mul (K₀ : ℝ)).add
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards
      [(h1.mono_left inf_le_left).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 2)),
       Filter.Eventually.filter_mono inf_le_left
         (Filter.eventually_ge_atTop (max (max n₀ 1) (max (Nat.ceil (1 / cstar))
          (Nat.ceil (2 / (c₀ * (d : ℝ))) + 1))))] with n hlt hnbig
    have hn1 : 1 ≤ n := le_trans (le_max_right n₀ 1) (le_trans (le_max_left _ _) hnbig)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    refine ⟨?_, ?_, ?_, le_trans (le_max_left n₀ 1) (le_trans (le_max_left _ _) hnbig), hn1⟩
    · have := (mul_lt_mul_of_pos_right hlt hn_pos).le
      have heq : ((K₀ : ℝ) * (Real.log (n : ℝ) / (n : ℝ)) + (-Real.log cstar) / (n : ℝ)) * (n : ℝ) =
          (K₀ : ℝ) * Real.log (n : ℝ) - Real.log cstar := by field_simp [hn_pos.ne']; ring
      linarith
    · have hc_nat : Nat.ceil (1 / cstar) ≤ n :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnbig)
      exact (Nat.le_ceil _).trans (by exact_mod_cast hc_nat)
    · have hd_nat : Nat.ceil (2 / (c₀ * (d : ℝ))) ≤ n :=
        le_trans (Nat.le_add_right _ 1)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnbig))
      have h2 : 2 / (c₀ * (d : ℝ)) ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hd_nat)
      rw [div_le_iff₀ (by positivity)] at h2; push_cast; linarith
  filter_upwards [hnn, hcp, hprof, hdir, hdisc, hlog_small,
    Filter.eventually_inf_principal.mpr (Filter.Eventually.of_forall fun _ h ↦ h)]
    with n hnn_n hcn hprof_n hdir_n hdisc_n ⟨hlog_n, hcstar_n, hc₀dn, hn₀, hn1⟩ hadm
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hne : (simpleColorablePairingsFinset d n q).Nonempty := Finset.card_pos.mp (by
    have hpos : 0 < (#(simpleColorablePairingsFinset d n q) : ℝ) /
        (#(SimpleGraph.pairingFinset (RegHalfEdge d n)) : ℝ) :=
      lt_of_lt_of_le hcstar (simpleColorableProb_eq_div d n q ▸ hcn)
    by_contra h0; push Not at h0; simp [Nat.eq_zero_of_le_zero h0] at hpos)
  have hlr_le (p : RegPairing d n × (Fin n → Fin q)) :
      coloringLikelihoodRatio d n q p ≤ (q : ℝ) ^ n / cstar := by
    by_cases hsc : p.1 ∈ simpleColorablePairingsFinset d n q
    · have hZ1 : (1 : ℝ) ≤ (coloringCountPairing (q := q) p.1 : ℝ) :=
        Nat.one_le_cast.mpr (Finset.mem_filter.mp hsc).2
      have hP_pos : (0 : ℝ) < (#(SimpleGraph.pairingFinset (RegHalfEdge d n)) : ℝ) := by
        refine Nat.cast_pos.mpr ?_
        rw [card_pairingFinset_regHalfEdge hadm.2.2]
        exact Nat.doubleFactorial_pos _
      have hEZ_le : ∫ m, (coloringCountPairing (q := q) m : ℝ) ∂cmMeasure d n ≤ (q : ℝ) ^ n := by
        rw [integral_coloringCountPairing_cmMeasure, div_le_iff₀ hP_pos]
        have hcnt : #(properPairingColoringsFinset d n q) ≤
            #(SimpleGraph.pairingFinset (RegHalfEdge d n)) * q ^ n := by
          calc #(properPairingColoringsFinset d n q)
              ≤ #(SimpleGraph.pairingFinset (RegHalfEdge d n) ×ˢ
                  (Finset.univ : Finset (Fin n → Fin q))) := Finset.card_filter_le _ _
            _ = #(SimpleGraph.pairingFinset (RegHalfEdge d n)) * q ^ n := by
                rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
                  Fintype.card_fin]
        exact_mod_cast hcnt.trans_eq (mul_comm _ _)
      have hSC_pos : (0 : ℝ) < (#(simpleColorablePairingsFinset d n q) : ℝ) :=
        Nat.cast_pos.mpr hne.card_pos
      have hrew : coloringLikelihoodRatio d n q p =
          (∫ m, (coloringCountPairing (q := q) m : ℝ) ∂cmMeasure d n) /
            (simpleColorableProb d n q * (coloringCountPairing (q := q) p.1 : ℝ)) := by
        simp only [coloringLikelihoodRatio, hsc, ↓reduceIte,
          integral_coloringCountPairing_cmMeasure, simpleColorableProb_eq_div]
        field_simp [hP_pos.ne', hSC_pos.ne', (show (coloringCountPairing (q := q) p.1 : ℝ) ≠ 0 by
          linarith)]
      rw [hrew]
      exact div_le_div₀ (by positivity) hEZ_le hcstar (by nlinarith)
    · simp only [coloringLikelihoodRatio, hsc, ↓reduceIte]; positivity
  classical
  have hkl_split : klDivQuenchedPlanted d n q =
      (∑ τ ∈ retainedProfilesFinset d n q,
        ∑ p ∈ (properPairingColoringsFinset d n q).filter (fun p ↦ spinProfile p.2 p.1 = τ),
          quenchedColoringPMF d n q p * Real.log (coloringLikelihoodRatio d n q p)) +
      (∑ τ ∈ properProfilesFinset d n q \ retainedProfilesFinset d n q,
        ∑ p ∈ (properPairingColoringsFinset d n q).filter (fun p ↦ spinProfile p.2 p.1 = τ),
          quenchedColoringPMF d n q p * Real.log (coloringLikelihoodRatio d n q p)) := by
    have hsub_ret : retainedProfilesFinset d n q ⊆ properProfilesFinset d n q :=
      Finset.filter_subset _ _
    rw [← Finset.sum_union (Finset.disjoint_sdiff), Finset.union_sdiff_of_subset hsub_ret,
      Finset.sum_fiberwise_of_maps_to (t := properProfilesFinset d n q)
        (g := fun p : RegPairing d n × (Fin n → Fin q) ↦ spinProfile p.2 p.1)
        (fun p hp ↦ Finset.mem_image.mpr ⟨p, hp, rfl⟩)]
    rw [klDivQuenchedPlanted, ← Finset.sum_subset (Finset.subset_univ
      (properPairingColoringsFinset d n q))]
    intro p _ hp
    have hnot : ¬ (p.1 ∈ simpleColorablePairingsFinset d n q ∧ IsProperPairingColoring p.1 p.2) :=
      fun h ↦ hp (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp h.1).1).1, Finset.mem_univ _⟩, h.2⟩)
    simp [quenchedColoringPMF, hnot]
  have hdisc_le : ∑ τ ∈ properProfilesFinset d n q \ retainedProfilesFinset d n q,
        ∑ p ∈ (properPairingColoringsFinset d n q).filter (fun p ↦ spinProfile p.2 p.1 = τ),
          quenchedColoringPMF d n q p * Real.log (coloringLikelihoodRatio d n q p) ≤
      (L_ent * (n : ℝ)) * ∑ τ ∈ properProfilesFinset d n q \ retainedProfilesFinset d n q,
        quenchedProfileProb d n q τ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun τ _ ↦ ?_
    rw [quenchedProfileProb, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    by_cases hsc : p.1 ∈ simpleColorablePairingsFinset d n q ∧ IsProperPairingColoring p.1 p.2
    · have hlr_pos : 0 < coloringLikelihoodRatio d n q p := by
        simp only [coloringLikelihoodRatio, hsc.1, ↓reduceIte]
        have hZpos : 0 < coloringCountPairing (q := q) p.1 := (Finset.mem_filter.mp hsc.1).2
        have hp_pos : 0 < #(properPairingColoringsFinset d n q) :=
          (properPairingColoringsFinset_nonempty_of_simpleColorable hne).card_pos
        have hsc_pos : 0 < #(simpleColorablePairingsFinset d n q) := hne.card_pos
        positivity
      have hlog_le : Real.log (coloringLikelihoodRatio d n q p) ≤ L_ent * (n : ℝ) := by
        calc Real.log (coloringLikelihoodRatio d n q p)
            ≤ Real.log ((q : ℝ) ^ n / cstar) := Real.log_le_log hlr_pos (hlr_le p)
          _ = (n : ℝ) * Real.log (q : ℝ) - Real.log cstar := by
              rw [Real.log_div (by positivity) hcstar.ne', Real.log_pow]
          _ ≤ L_ent * (n : ℝ) := by
              have hkn : 0 ≤ (K₀ : ℝ) * Real.log (n : ℝ) :=
                mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hn1))
              dsimp only [L_ent]; linarith
      rw [mul_comm (L_ent * (n : ℝ))]
      exact mul_le_mul_of_nonneg_left hlog_le (quenchedColoringPMF_nonneg d n q p)
    · simp [quenchedColoringPMF, hsc]
  have hret_le : ∑ τ ∈ retainedProfilesFinset d n q,
        ∑ p ∈ (properPairingColoringsFinset d n q).filter (fun p ↦ spinProfile p.2 p.1 = τ),
          quenchedColoringPMF d n q p * Real.log (coloringLikelihoodRatio d n q p) ≤
      (∫ p, (-Real.log (plantedProfileProb d n q (spinProfile p.2 p.1)))
          ∂quenchedColoringMeasure d n q) +
        (n : ℝ) * (ε / 4 + (L_ent / η) * (2 / c₀ ^ 2) *
          plantedDirichletForm d n q (fun p ↦ Real.sqrt (coloringLikelihoodRatio d n q p))) := by
    let g : RegPairing d n × (Fin n → Fin q) → ℝ :=
      fun p ↦ Real.sqrt (coloringLikelihoodRatio d n q p)
    have hper_τ (τ : (Fin q → ℕ) × (Fin q → Fin q → ℕ)) (hτ : τ ∈ retainedProfilesFinset d n q) :
        ∑ p ∈ (properPairingColoringsFinset d n q).filter (fun p ↦ spinProfile p.2 p.1 = τ),
            quenchedColoringPMF d n q p * Real.log (coloringLikelihoodRatio d n q p) ≤
          (∑ p ∈ (properPairingColoringsFinset d n q).filter (fun p ↦ spinProfile p.2 p.1 = τ),
              quenchedColoringPMF d n q p * (-Real.log (plantedProfileProb d n q τ))) +
            (ε / 4) * (n : ℝ) * quenchedProfileProb d n q τ +
            (n : ℝ) * (L_ent / η) * (2 / c₀ ^ 2) * ((1 / 2 : ℝ) *
              ∑ p ∈ (properPairingColoringsFinset d n q).filter (fun p ↦ spinProfile p.2 p.1 = τ),
                plantedColoringPairingPMF d n q p * (#(distinctHalfEdgePairs d n) : ℝ)⁻¹ *
                  ∑ qp ∈ distinctHalfEdgePairs d n,
                    (g (colorSwitchStep p.1 p.2 qp.1 qp.2, p.2) - g p) ^ 2) :=
      retained_profile_kl_le hd hq hn1 hadm.2.2 hcstar hε hη hcn hne hlog_n hcstar_n hc₀dn
        hlr_le (hcoerc_app n hn₀) hτ
    have hsum_all := Finset.sum_le_sum hper_τ
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_all
    have h1_le : ∑ τ ∈ retainedProfilesFinset d n q,
          ∑ p ∈ (properPairingColoringsFinset d n q).filter (fun p ↦ spinProfile p.2 p.1 = τ),
            quenchedColoringPMF d n q p * (-Real.log (plantedProfileProb d n q τ)) ≤
        ∫ p, (-Real.log (plantedProfileProb d n q (spinProfile p.2 p.1)))
          ∂quenchedColoringMeasure d n q := by
      rw [integral_quenchedColoringMeasure]
      have hcongr : ∑ τ ∈ retainedProfilesFinset d n q,
            ∑ p ∈ (properPairingColoringsFinset d n q).filter (fun p ↦ spinProfile p.2 p.1 = τ),
              quenchedColoringPMF d n q p * (-Real.log (plantedProfileProb d n q τ)) =
          ∑ τ ∈ retainedProfilesFinset d n q,
            ∑ p ∈ (properPairingColoringsFinset d n q).filter (fun p ↦ spinProfile p.2 p.1 = τ),
              quenchedColoringPMF d n q p *
                (-Real.log (plantedProfileProb d n q (spinProfile p.2 p.1))) :=
        Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun p hp ↦ by
          rw [(Finset.mem_filter.mp hp).2]
      rw [hcongr]
      refine sum_retained_fiber_le _ fun p ↦ ?_
      by_cases hp : p.1 ∈ simpleColorablePairingsFinset d n q ∧ IsProperPairingColoring p.1 p.2
      · have hp_mem : p ∈ properPairingColoringsFinset d n q := Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp.1).1).1,
            Finset.mem_univ _⟩, hp.2⟩
        have hprob_le : plantedProfileProb d n q (spinProfile p.2 p.1) ≤ 1 :=
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
            plantedColoringPairingPMF_nonneg d n q _).trans_eq
            (sum_plantedColoringPairingPMF ⟨p, hp_mem⟩)
        have hprob_pos : 0 < plantedProfileProb d n q (spinProfile p.2 p.1) := by
          refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun r _ ↦
            plantedColoringPairingPMF_nonneg d n q r) (Finset.mem_filter.mpr ⟨hp_mem, rfl⟩))
          simp only [plantedColoringPairingPMF, hp_mem, ↓reduceIte]
          exact one_div_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨p, hp_mem⟩))
        exact mul_nonneg (quenchedColoringPMF_nonneg d n q p)
          (neg_nonneg.mpr (Real.log_nonpos hprob_pos.le hprob_le))
      · simp [quenchedColoringPMF, hp]
    have h2_le : ∑ τ ∈ retainedProfilesFinset d n q, quenchedProfileProb d n q τ ≤ 1 := by
      simp_rw [quenchedProfileProb]
      exact (sum_retained_fiber_le _ fun p ↦ quenchedColoringPMF_nonneg d n q p).trans_eq
        (sum_quenchedColoringPMF hne)
    have h3_le : (1 / 2 : ℝ) * ∑ τ ∈ retainedProfilesFinset d n q,
          ∑ p ∈ (properPairingColoringsFinset d n q).filter (fun p ↦ spinProfile p.2 p.1 = τ),
            plantedColoringPairingPMF d n q p * (#(distinctHalfEdgePairs d n) : ℝ)⁻¹ *
              ∑ qp ∈ distinctHalfEdgePairs d n,
                (g (colorSwitchStep p.1 p.2 qp.1 qp.2, p.2) - g p) ^ 2 ≤
        plantedDirichletForm d n q g := by
      rw [plantedDirichletForm]
      simp_rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (sum_retained_fiber_le _ fun p ↦
        mul_nonneg (plantedColoringPairingPMF_nonneg d n q p)
          (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))) (by positivity)
    have hm2 := mul_le_mul_of_nonneg_left h2_le (show 0 ≤ (ε / 4) * (n : ℝ) by positivity)
    have hm3 := mul_le_mul_of_nonneg_left h3_le
      (show 0 ≤ (n : ℝ) * (L_ent / η) * (2 / c₀ ^ 2) by positivity)
    linarith [show (n : ℝ) * (ε / 4 + L_ent / η * (2 / c₀ ^ 2) * plantedDirichletForm d n q g) =
      (ε / 4) * (n : ℝ) * 1 + (n : ℝ) * (L_ent / η) * (2 / c₀ ^ 2) * plantedDirichletForm d n q g
      by ring]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn_n]
  have hdiv_le : (1 / (n : ℝ)) * klDivQuenchedPlanted d n q ≤
      (1 / (n : ℝ)) * ∫ p, (-Real.log (plantedProfileProb d n q (spinProfile p.2 p.1)))
          ∂quenchedColoringMeasure d n q +
        ε / 4 + (L_ent / η) * (2 / c₀ ^ 2) *
          plantedDirichletForm d n q (fun p ↦ Real.sqrt (coloringLikelihoodRatio d n q p)) +
        L_ent * ∑ τ ∈ properProfilesFinset d n q \ retainedProfilesFinset d n q,
          quenchedProfileProb d n q τ := by
    have hcomb := add_le_add hret_le hdisc_le
    rw [← hkl_split] at hcomb
    have := mul_le_mul_of_nonneg_left hcomb (show 0 ≤ 1 / (n : ℝ) by positivity)
    have hrhs : (1 / (n : ℝ)) *
        ((∫ p, (-Real.log (plantedProfileProb d n q (spinProfile p.2 p.1)))
            ∂quenchedColoringMeasure d n q) +
          (n : ℝ) * (ε / 4 + L_ent / η * (2 / c₀ ^ 2) *
            plantedDirichletForm d n q (fun p ↦ Real.sqrt (coloringLikelihoodRatio d n q p))) +
          L_ent * (n : ℝ) * ∑ τ ∈ properProfilesFinset d n q \ retainedProfilesFinset d n q,
            quenchedProfileProb d n q τ) =
        (1 / (n : ℝ)) * ∫ p, (-Real.log (plantedProfileProb d n q (spinProfile p.2 p.1)))
            ∂quenchedColoringMeasure d n q +
          ε / 4 + L_ent / η * (2 / c₀ ^ 2) *
            plantedDirichletForm d n q (fun p ↦ Real.sqrt (coloringLikelihoodRatio d n q p)) +
          L_ent * ∑ τ ∈ properProfilesFinset d n q \ retainedProfilesFinset d n q,
            quenchedProfileProb d n q τ := by field_simp [hn_pos.ne']; ring
    linarith
  have hdir_lt : (L_ent / η) * (2 / c₀ ^ 2) *
      plantedDirichletForm d n q (fun p ↦ Real.sqrt (coloringLikelihoodRatio d n q p)) < ε / 4 := by
    have := (lt_div_iff₀ (show 0 < (L_ent / η) * (2 / c₀ ^ 2) by positivity)).mp hdir_n
    linarith
  have hdisc_lt : L_ent * ∑ τ ∈ properProfilesFinset d n q \ retainedProfilesFinset d n q,
      quenchedProfileProb d n q τ < ε / 4 := by
    have := (lt_div_iff₀ hL_pos).mp hdisc_n; linarith
  linarith

end KLChainRule

/-! ### 4. Proof of Lemma 4.22 (`lem:coloring-pointwise-rs-free-energy`) -/

section Lemma422

private lemma integral_cond_rrgMeasure_eq_avg_simpleColorable {d n q : ℕ} (hq : 2 ≤ q)
    (hne : (simpleColorablePairingsFinset d n q).Nonempty) (F : SimpleGraph (Fin n) → ℝ) :
    ∫ G, F G ∂((rrgMeasure d n)[|{G : SimpleGraph (Fin n) |
        0 < (canonicalPartitionFn (pottsKernel d q) G 0).re}]) =
      (#(simpleColorablePairingsFinset d n q) : ℝ)⁻¹ *
        ∑ m ∈ simpleColorablePairingsFinset d n q, F (SimpleGraph.pairingToSimpleGraph m) := by
  classical
  let A : Set (SimpleGraph (Fin n)) :=
    {G : SimpleGraph (Fin n) | 0 < (canonicalPartitionFn (pottsKernel d q) G 0).re}
  have hfilt : (simplePairingsFinset d n).filter
      (fun m ↦ SimpleGraph.pairingToSimpleGraph m ∈ A) = simpleColorablePairingsFinset d n q := by
    ext m; simp only [Finset.mem_filter, simpleColorablePairingsFinset, A, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hm, hpos⟩ ↦ ⟨hm, ?_⟩, fun ⟨hm, hpos⟩ ↦ ⟨hm, ?_⟩⟩
    · rw [← coloringCountPairing_eq_canonical_re hq (Finset.mem_filter.mp hm).2] at hpos
      exact Nat.cast_pos.mp hpos
    · rw [← coloringCountPairing_eq_canonical_re hq (Finset.mem_filter.mp hm).2]
      exact Nat.cast_pos.mpr hpos
  have hA_meas : MeasurableSet A := (Set.toFinite A).measurableSet
  have hSP_pos : (0 : ℝ) < (#(simplePairingsFinset d n) : ℝ) :=
    Nat.cast_pos.mpr (hne.mono (Finset.filter_subset _ _)).card_pos
  have hSC_pos : (0 : ℝ) < (#(simpleColorablePairingsFinset d n q) : ℝ) :=
    Nat.cast_pos.mpr hne.card_pos
  have hprob : (rrgMeasure d n).real A =
      (#(simpleColorablePairingsFinset d n q) : ℝ) / (#(simplePairingsFinset d n) : ℝ) := by
    rw [rrgMeasure_real_eq_card_simplePairings, hfilt]
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
    ← measureReal_def, hprob, ← integral_indicator hA_meas,
    integral_rrgMeasure_eq_avg_simplePairings]
  have hsum : ∑ m ∈ simplePairingsFinset d n, A.indicator F (SimpleGraph.pairingToSimpleGraph m) =
      ∑ m ∈ simpleColorablePairingsFinset d n q, F (SimpleGraph.pairingToSimpleGraph m) := by
    rw [← hfilt, Finset.sum_filter]
    exact Finset.sum_congr rfl fun m _ ↦ by
      by_cases hm : SimpleGraph.pairingToSimpleGraph m ∈ A <;> simp [Set.indicator, hm]
  rw [hsum]; field_simp [hSP_pos.ne', hSC_pos.ne']

private lemma integral_quenchedColoringMeasure_logZ {d n q : ℕ}
    (hne : (simpleColorablePairingsFinset d n q).Nonempty) :
    ∫ p, Real.log (coloringCountPairing (q := q) p.1 : ℝ) ∂quenchedColoringMeasure d n q =
      (#(simpleColorablePairingsFinset d n q) : ℝ)⁻¹ *
        ∑ m ∈ simpleColorablePairingsFinset d n q,
          Real.log (coloringCountPairing (q := q) m : ℝ) := by
  rw [integral_quenchedColoringMeasure, Fintype.sum_prod_type, Finset.mul_sum,
    ← Finset.sum_subset (Finset.subset_univ (simpleColorablePairingsFinset d n q)) fun m _ hm ↦
      Finset.sum_eq_zero fun σ _ ↦ by simp [quenchedColoringPMF, hm]]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  dsimp only
  have hrow : ∑ σ : Fin n → Fin q, quenchedColoringPMF d n q (m, σ) =
      (#(simpleColorablePairingsFinset d n q) : ℝ)⁻¹ := by
    have hpos : (0 : ℝ) < (coloringCountPairing (q := q) m : ℝ) :=
      Nat.cast_pos.mpr (Finset.mem_filter.mp hm).2
    simp only [quenchedColoringPMF, hm, true_and, ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul]
    change (coloringCountPairing (q := q) m : ℝ) * _ = _
    field_simp [hpos.ne']
  rw [← Finset.sum_mul, hrow]

/-- **Lemma 4.22 (`lem:coloring-pointwise-rs-free-energy`)**: for `d, q ≥ 3`, if `G ~ 𝒢_{n,d}` is
`q`-colorable w.h.p. and satisfies geometric replica symmetry at `β = 0`, then (assuming Lemma B.1)
it satisfies thermodynamic replica symmetry at `β = 0` and the conditional quenched free energy
converges to `φ_{d,q}(0)`. -/
theorem coloring_pointwise_rs_free_energy {d q : ℕ} (hd : 3 ≤ d) (hq : 3 ≤ q)
    (hcol : IsColorableWHP d q) (hrs : IsReplicaSymmetric (pottsKernel d q) d 0)
    (hcoerc : GlobalEntropyCoercivityHyp) :
    IsThermoRS (pottsKernel d q) d 0 ∧
      Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) *
          ∫ G, Real.log (canonicalPartitionFn (pottsKernel d q) G 0).re
            ∂((rrgMeasure d n)[|{G : SimpleGraph (Fin n) |
              0 < (canonicalPartitionFn (pottsKernel d q) G 0).re}]))
        (admissibleFilter d) (𝓝 (coloringBethePhi d q)) := by
  obtain ⟨cstar, hcstar, hcp⟩ := exists_simpleColorableProb_lower hd (by omega) hcol
  obtain ⟨C₀, hC₀, hasymp⟩ := log_expected_coloringCount_asymptotic hd hq
  have hlog_c_zero : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.log (simpleColorableProb d n q))
      (admissibleFilter d) (𝓝 0) := by
    have hbd : Tendsto (fun n : ℕ ↦ |Real.log cstar| / (n : ℝ)) (admissibleFilter d) (𝓝 0) :=
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).mono_left inf_le_left
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [hcp, hbd.eventually (Iio_mem_nhds hε),
      Filter.Eventually.filter_mono inf_le_left (Filter.eventually_ge_atTop 1)] with n hcn hlt hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hc_le1 : simpleColorableProb d n q ≤ 1 := by
      rw [simpleColorableProb_eq_div]
      exact (div_le_one (Nat.cast_pos.mpr (Finset.card_pos.mpr (by
        have hpos : 0 < (#(simpleColorablePairingsFinset d n q) : ℝ) /
            (#(SimpleGraph.pairingFinset (RegHalfEdge d n)) : ℝ) :=
          lt_of_lt_of_le hcstar (simpleColorableProb_eq_div d n q ▸ hcn)
        have hne : (simpleColorablePairingsFinset d n q).Nonempty := Finset.card_pos.mp (by
          by_contra h0; push Not at h0; simp [Nat.eq_zero_of_le_zero h0] at hpos)
        exact hne.mono ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)))))).mpr
        (Nat.cast_le.mpr (Finset.card_le_card ((Finset.filter_subset _ _).trans
          (Finset.filter_subset _ _))))
    have hlog_abs : |Real.log (simpleColorableProb d n q)| ≤ |Real.log cstar| := by
      rw [abs_of_nonpos (Real.log_nonpos (lt_of_lt_of_le hcstar hcn).le hc_le1)]
      exact (neg_le_neg (Real.log_le_log hcstar hcn)).trans (neg_le_abs _)
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (one_div_pos.mpr hn_pos), one_div_mul_eq_div]
    exact ((div_le_div_iff_of_pos_right hn_pos).mpr hlog_abs).trans_lt hlt
  have hmean_quenched : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) *
        ∫ p, Real.log (coloringCountPairing (q := q) p.1 : ℝ) ∂quenchedColoringMeasure d n q)
      (admissibleFilter d) (𝓝 (coloringBethePhi d q)) := by
    have hlim := ((expected_coloringCount_log_tendsto hd hq).sub hlog_c_zero).sub
      (klDivQuenchedPlanted_div_n_tendsto_zero hd hq hcol hrs hcoerc)
    rw [sub_zero, sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [hcp] with n hcn
    have hne : (simpleColorablePairingsFinset d n q).Nonempty := Finset.card_pos.mp (by
      have hpos : 0 < (#(simpleColorablePairingsFinset d n q) : ℝ) /
          (#(SimpleGraph.pairingFinset (RegHalfEdge d n)) : ℝ) :=
        lt_of_lt_of_le hcstar (simpleColorableProb_eq_div d n q ▸ hcn)
      by_contra h0; push Not at h0; simp [Nat.eq_zero_of_le_zero h0] at hpos)
    rw [klDivQuenchedPlanted_eq hne]; ring
  have hmean_cond : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) *
        ∫ G, Real.log (canonicalPartitionFn (pottsKernel d q) G 0).re
          ∂((rrgMeasure d n)[|{G : SimpleGraph (Fin n) |
            0 < (canonicalPartitionFn (pottsKernel d q) G 0).re}]))
      (admissibleFilter d) (𝓝 (coloringBethePhi d q)) := by
    refine hmean_quenched.congr' ?_
    filter_upwards [hcp] with n hcn
    have hne : (simpleColorablePairingsFinset d n q).Nonempty := Finset.card_pos.mp (by
      have hpos : 0 < (#(simpleColorablePairingsFinset d n q) : ℝ) /
          (#(SimpleGraph.pairingFinset (RegHalfEdge d n)) : ℝ) :=
        lt_of_lt_of_le hcstar (simpleColorableProb_eq_div d n q ▸ hcn)
      by_contra h0; push Not at h0; simp [Nat.eq_zero_of_le_zero h0] at hpos)
    rw [integral_quenchedColoringMeasure_logZ hne,
      integral_cond_rrgMeasure_eq_avg_simpleColorable (by omega) hne]
    congr 2
    exact Finset.sum_congr rfl fun m hm ↦ by
      rw [coloringCountPairing_eq_canonical_re (by omega)
        (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2]
  have hupper_tail (δ : ℝ) (hδ : 0 < δ) :
      Tendsto (fun n : ℕ ↦ (#((simpleColorablePairingsFinset d n q).filter fun m ↦
          coloringBethePhi d q + δ ≤ Real.log (coloringCountPairing (q := q) m : ℝ) / (n : ℝ)) : ℝ)
          / (#(simpleColorablePairingsFinset d n q) : ℝ))
        (admissibleFilter d) (𝓝 0) := by
    have hnn_up (n : ℕ) : 0 ≤ (#((simpleColorablePairingsFinset d n q).filter fun m ↦
        coloringBethePhi d q + δ ≤ Real.log (coloringCountPairing (q := q) m : ℝ) / (n : ℝ)) : ℝ)
        / (#(simpleColorablePairingsFinset d n q) : ℝ) := by positivity
    have hexp_zero : Tendsto (fun n : ℕ ↦ cstar⁻¹ *
        Real.exp (C₀ * Real.log (n : ℝ) + C₀ - δ * (n : ℝ))) (admissibleFilter d) (𝓝 0) := by
      have harg : Tendsto (fun n : ℕ ↦ C₀ * Real.log (n : ℝ) + C₀ - δ * (n : ℝ))
          atTop atBot := by
        have h1 : Tendsto (fun n : ℕ ↦ (C₀ * (Real.log (n : ℝ) / (n : ℝ)) + C₀ / (n : ℝ) - δ))
            atTop (𝓝 (0 + 0 - δ)) := by
          have hlogx : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
            simpa [Real.rpow_neg_one, div_eq_mul_inv] using
              Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
          simpa using (((hlogx.comp tendsto_natCast_atTop_atTop).const_mul C₀).add
            (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).sub tendsto_const_nhds
        rw [zero_add, zero_sub] at h1
        refine Filter.tendsto_atBot.mpr fun B ↦ ?_
        filter_upwards [h1.eventually (Iio_mem_nhds (by linarith : -δ < -δ / 2)),
          Filter.eventually_ge_atTop (max 1 (Nat.ceil (2 * max 0 (-B) / δ) + 1))] with n hlt hnbig
        have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hnbig
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hmul := mul_le_mul_of_nonneg_right hlt.le hn_pos.le
        have heq : (C₀ * (Real.log (n : ℝ) / (n : ℝ)) + C₀ / (n : ℝ) - δ) * (n : ℝ) =
            C₀ * Real.log (n : ℝ) + C₀ - δ * (n : ℝ) := by field_simp [hn_pos.ne']
        have hB_nat : Nat.ceil (2 * max 0 (-B) / δ) ≤ n :=
          le_trans (Nat.le_add_right _ 1) (le_trans (le_max_right _ _) hnbig)
        have hB : 2 * max 0 (-B) / δ ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hB_nat)
        rw [div_le_iff₀ hδ] at hB
        linarith [le_max_right (0 : ℝ) (-B)]
      rw [admissibleFilter]
      simpa using ((Real.tendsto_exp_atBot.comp harg).const_mul cstar⁻¹).mono_left inf_le_left
    refine squeeze_zero' (Eventually.of_forall hnn_up) ?_ hexp_zero
    filter_upwards [hcp, hasymp,
      Filter.Eventually.filter_mono inf_le_left (Filter.eventually_ge_atTop 1)] with n hcn has_n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hne : (simpleColorablePairingsFinset d n q).Nonempty := Finset.card_pos.mp (by
      have hpos : 0 < (#(simpleColorablePairingsFinset d n q) : ℝ) /
          (#(SimpleGraph.pairingFinset (RegHalfEdge d n)) : ℝ) :=
        lt_of_lt_of_le hcstar (simpleColorableProb_eq_div d n q ▸ hcn)
      by_contra h0; push Not at h0; simp [Nat.eq_zero_of_le_zero h0] at hpos)
    let Bup := (simpleColorablePairingsFinset d n q).filter fun m ↦
      coloringBethePhi d q + δ ≤ Real.log (coloringCountPairing (q := q) m : ℝ) / (n : ℝ)
    have hmarkov : (#Bup : ℝ) * Real.exp ((n : ℝ) * (coloringBethePhi d q + δ)) ≤
        (#(SimpleGraph.pairingFinset (RegHalfEdge d n)) : ℝ) *
          ∫ m, (coloringCountPairing (q := q) m : ℝ) ∂cmMeasure d n := by
      have h1 : (#Bup : ℝ) * Real.exp ((n : ℝ) * (coloringBethePhi d q + δ)) ≤
          ∑ m ∈ Bup, (coloringCountPairing (q := q) m : ℝ) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun m hm ↦ ?_
        have hZpos : (0 : ℝ) < (coloringCountPairing (q := q) m : ℝ) :=
          Nat.cast_pos.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2
        have hge := (le_div_iff₀ hn_pos).mp (Finset.mem_filter.mp hm).2
        rw [← Real.exp_log hZpos]; exact Real.exp_le_exp.mpr (by linarith)
      have hsub : Bup ⊆ SimpleGraph.pairingFinset (RegHalfEdge d n) :=
        ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)).trans
          (Finset.filter_subset _ _)
      have h2 : ∑ m ∈ Bup, (coloringCountPairing (q := q) m : ℝ) ≤
          ∑ m ∈ SimpleGraph.pairingFinset (RegHalfEdge d n),
            (coloringCountPairing (q := q) m : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _
      have h3 : ∑ m ∈ SimpleGraph.pairingFinset (RegHalfEdge d n),
            (coloringCountPairing (q := q) m : ℝ) =
          (#(SimpleGraph.pairingFinset (RegHalfEdge d n)) : ℝ) *
            ∫ m, (coloringCountPairing (q := q) m : ℝ) ∂cmMeasure d n := by
        rw [integral_coloringCountPairing_cmMeasure,
          mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr
            (hne.mono ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)))).ne')]
        exact_mod_cast (by
          rw [properPairingColoringsFinset, Finset.card_filter, Finset.sum_product]
          exact Finset.sum_congr rfl fun m _ ↦ by rw [coloringCountPairing, Finset.card_filter] :
          ∑ m ∈ SimpleGraph.pairingFinset (RegHalfEdge d n), coloringCountPairing (q := q) m =
            #(properPairingColoringsFinset d n q))
      linarith
    have hSC_pos : (0 : ℝ) < (#(simpleColorablePairingsFinset d n q) : ℝ) :=
      Nat.cast_pos.mpr hne.card_pos
    have hEZ_ub : ∫ m, (coloringCountPairing (q := q) m : ℝ) ∂cmMeasure d n ≤
        Real.exp ((n : ℝ) * coloringBethePhi d q + C₀ * Real.log (n : ℝ) + C₀) := by
      rw [← Real.exp_log has_n.1]
      exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp has_n.2).2])
    calc (#Bup : ℝ) / (#(simpleColorablePairingsFinset d n q) : ℝ)
        ≤ (simpleColorableProb d n q)⁻¹ *
            ((∫ m, (coloringCountPairing (q := q) m : ℝ) ∂cmMeasure d n) *
              Real.exp (-((n : ℝ) * (coloringBethePhi d q + δ)))) := by
          rw [simpleColorableProb_eq_div, inv_div, div_le_iff₀ hSC_pos, Real.exp_neg]
          have h1 := (le_div_iff₀ (Real.exp_pos _)).mpr hmarkov
          rw [div_eq_mul_inv] at h1
          have hrhs : (#(SimpleGraph.pairingFinset (RegHalfEdge d n)) : ℝ) /
              (#(simpleColorablePairingsFinset d n q) : ℝ) *
              ((∫ m, (coloringCountPairing (q := q) m : ℝ) ∂cmMeasure d n) *
                (Real.exp ((n : ℝ) * (coloringBethePhi d q + δ)))⁻¹) *
              (#(simpleColorablePairingsFinset d n q) : ℝ) =
              (#(SimpleGraph.pairingFinset (RegHalfEdge d n)) : ℝ) *
              (∫ m, (coloringCountPairing (q := q) m : ℝ) ∂cmMeasure d n) *
              (Real.exp ((n : ℝ) * (coloringBethePhi d q + δ)))⁻¹ := by
            field_simp [hSC_pos.ne']
          linarith
      _ ≤ cstar⁻¹ * Real.exp (C₀ * Real.log (n : ℝ) + C₀ - δ * (n : ℝ)) := by
          have h1 := inv_anti₀ hcstar hcn
          have h2 : (∫ m, (coloringCountPairing (q := q) m : ℝ) ∂cmMeasure d n) *
              Real.exp (-((n : ℝ) * (coloringBethePhi d q + δ))) ≤
              Real.exp (C₀ * Real.log (n : ℝ) + C₀ - δ * (n : ℝ)) := by
            refine (mul_le_mul_of_nonneg_right hEZ_ub (Real.exp_pos _).le).trans ?_
            rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
          exact mul_le_mul h1 h2 (mul_nonneg has_n.1.le (Real.exp_pos _).le) (by positivity)
  have hlower_tail (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n : ℕ ↦ (#((simpleColorablePairingsFinset d n q).filter fun m ↦
          Real.log (coloringCountPairing (q := q) m : ℝ) / (n : ℝ) ≤ coloringBethePhi d q - ε) : ℝ)
          / (#(simpleColorablePairingsFinset d n q) : ℝ))
        (admissibleFilter d) (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro η hη
    let phiBethe := coloringBethePhi d q
    have hφ_le : phiBethe ≤ Real.log (q : ℝ) := by
      dsimp only [phiBethe, coloringBethePhi]
      have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      have hlog_np : Real.log (1 - 1 / (q : ℝ)) ≤ 0 :=
        Real.log_nonpos (by rw [sub_nonneg, div_le_one (by linarith)]; linarith)
          (by linarith [show 0 < 1 / (q : ℝ) by positivity])
      nlinarith [show (0 : ℝ) ≤ (d : ℝ) / 2 by positivity]
    let δ : ℝ := ε * η / 4
    have hδ : 0 < δ := by positivity
    filter_upwards [hcp,
      hmean_quenched.eventually (Ioi_mem_nhds
        (by dsimp only [δ] at hδ; linarith : phiBethe - ε * η / 4 < phiBethe)),
      (hupper_tail δ hδ).eventually (Iio_mem_nhds (div_pos (show 0 < ε * η / 4 by positivity)
        (show 0 < Real.log (q : ℝ) - phiBethe + 1 by linarith))),
      Filter.Eventually.filter_mono inf_le_left (Filter.eventually_ge_atTop 1)]
      with n hcn hmean_n hup_n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hne : (simpleColorablePairingsFinset d n q).Nonempty := Finset.card_pos.mp (by
      have hpos : 0 < (#(simpleColorablePairingsFinset d n q) : ℝ) /
          (#(SimpleGraph.pairingFinset (RegHalfEdge d n)) : ℝ) :=
        lt_of_lt_of_le hcstar (simpleColorableProb_eq_div d n q ▸ hcn)
      by_contra h0; push Not at h0; simp [Nat.eq_zero_of_le_zero h0] at hpos)
    have hSC_pos : (0 : ℝ) < (#(simpleColorablePairingsFinset d n q) : ℝ) :=
      Nat.cast_pos.mpr hne.card_pos
    let SC := simpleColorablePairingsFinset d n q
    let X (m : RegPairing d n) : ℝ := Real.log (coloringCountPairing (q := q) m : ℝ) / (n : ℝ)
    let Alo := SC.filter fun m ↦ X m ≤ phiBethe - ε
    let Ahi := SC.filter fun m ↦ phiBethe + δ ≤ X m
    let Amid := (SC.filter fun m ↦ ¬ X m ≤ phiBethe - ε).filter fun m ↦ ¬ phiBethe + δ ≤ X m
    have hX_ub (m : RegPairing d n) (hm : m ∈ SC) : X m ≤ Real.log (q : ℝ) := by
      have hZ_pos : (0 : ℝ) < (coloringCountPairing (q := q) m : ℝ) :=
        Nat.cast_pos.mpr (Finset.mem_filter.mp hm).2
      have hZ_le : (coloringCountPairing (q := q) m : ℝ) ≤ (q : ℝ) ^ n := by
        exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin])
      rw [show X m = Real.log (coloringCountPairing (q := q) m : ℝ) / (n : ℝ) from rfl,
        div_le_iff₀ hn_pos]
      exact (Real.log_le_log hZ_pos hZ_le).trans_eq (by rw [Real.log_pow]; ring)
    have hcard_split : (#Alo : ℝ) + (#Amid : ℝ) + (#Ahi : ℝ) = (#SC : ℝ) := by
      have h1 : #SC = #Alo + #(SC.filter fun m ↦ ¬ X m ≤ phiBethe - ε) :=
        (Finset.card_filter_add_card_filter_not _).symm
      have h2 : #(SC.filter fun m ↦ ¬ X m ≤ phiBethe - ε) =
          #((SC.filter fun m ↦ ¬ X m ≤ phiBethe - ε).filter fun m ↦ phiBethe + δ ≤ X m) +
            #Amid :=
        (Finset.card_filter_add_card_filter_not _).symm
      have h3 : ((SC.filter fun m ↦ ¬ X m ≤ phiBethe - ε).filter fun m ↦ phiBethe + δ ≤ X m) =
          Ahi := by
        ext m; simp only [Ahi, Finset.mem_filter]
        exact ⟨fun ⟨⟨hm, _⟩, h⟩ ↦ ⟨hm, h⟩, fun ⟨hm, h⟩ ↦ ⟨⟨hm, by linarith⟩, h⟩⟩
      rw [h3] at h2
      have : #Alo + #Amid + #Ahi = #SC := by omega
      exact_mod_cast this
    have hsum_X : ∑ m ∈ SC, X m ≤
        (phiBethe - ε) * (#Alo : ℝ) + (phiBethe + δ) * (#Amid : ℝ) +
          Real.log (q : ℝ) * (#Ahi : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not SC (fun m ↦ X m ≤ phiBethe - ε),
        ← Finset.sum_filter_add_sum_filter_not (SC.filter fun m ↦ ¬ X m ≤ phiBethe - ε)
          (fun m ↦ phiBethe + δ ≤ X m)]
      have h3 : ((SC.filter fun m ↦ ¬ X m ≤ phiBethe - ε).filter fun m ↦ phiBethe + δ ≤ X m) =
          Ahi := by
        ext m; simp only [Ahi, Finset.mem_filter]
        exact ⟨fun ⟨⟨hm, _⟩, h⟩ ↦ ⟨hm, h⟩, fun ⟨hm, h⟩ ↦ ⟨⟨hm, by linarith⟩, h⟩⟩
      rw [h3]
      have hlo : ∑ m ∈ Alo, X m ≤ (phiBethe - ε) * (#Alo : ℝ) :=
        (Finset.sum_le_sum fun m hm ↦ (Finset.mem_filter.mp hm).2).trans
          (by rw [Finset.sum_const, nsmul_eq_mul, mul_comm])
      have hmid : ∑ m ∈ Amid, X m ≤ (phiBethe + δ) * (#Amid : ℝ) :=
        (Finset.sum_le_sum fun m hm ↦ (not_le.mp (Finset.mem_filter.mp hm).2).le).trans
          (by rw [Finset.sum_const, nsmul_eq_mul, mul_comm])
      have hhi : ∑ m ∈ Ahi, X m ≤ Real.log (q : ℝ) * (#Ahi : ℝ) :=
        (Finset.sum_le_sum fun m hm ↦ hX_ub m (Finset.mem_filter.mp hm).1).trans
          (by rw [Finset.sum_const, nsmul_eq_mul, mul_comm])
      linarith
    have hmean_eq : (1 / (n : ℝ)) *
        ∫ p, Real.log (coloringCountPairing (q := q) p.1 : ℝ) ∂quenchedColoringMeasure d n q =
        (#SC : ℝ)⁻¹ * ∑ m ∈ SC, X m := by
      rw [integral_quenchedColoringMeasure_logZ hne, mul_left_comm, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun m _ ↦ by dsimp only [X]; ring
    rw [hmean_eq] at hmean_n
    have hmid_eq : (#Amid : ℝ) / (#SC : ℝ) =
        1 - (#Alo : ℝ) / (#SC : ℝ) - (#Ahi : ℝ) / (#SC : ℝ) := by
      field_simp [hSC_pos.ne']; linarith
    have hup_mul : (Real.log (q : ℝ) - phiBethe + 1) * ((#Ahi : ℝ) / (#SC : ℝ)) < ε * η / 4 := by
      have := (lt_div_iff₀ (show 0 < Real.log (q : ℝ) - phiBethe + 1 by linarith)).mp hup_n
      linarith
    have halo_nn : 0 ≤ (#Alo : ℝ) / (#SC : ℝ) := by positivity
    have hahi_nn : 0 ≤ (#Ahi : ℝ) / (#SC : ℝ) := by positivity
    have hdiv : (#SC : ℝ)⁻¹ * ∑ m ∈ SC, X m ≤
        (phiBethe - ε) * ((#Alo : ℝ) / (#SC : ℝ)) +
          (phiBethe + δ) * (1 - (#Alo : ℝ) / (#SC : ℝ) - (#Ahi : ℝ) / (#SC : ℝ)) +
          Real.log (q : ℝ) * ((#Ahi : ℝ) / (#SC : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hsum_X (inv_nonneg.mpr hSC_pos.le)
      have hrhs_eq : (#SC : ℝ)⁻¹ *
          ((phiBethe - ε) * (#Alo : ℝ) + (phiBethe + δ) * (#Amid : ℝ) +
            Real.log (q : ℝ) * (#Ahi : ℝ)) =
          (phiBethe - ε) * ((#Alo : ℝ) / (#SC : ℝ)) + (phiBethe + δ) * ((#Amid : ℝ) / (#SC : ℝ)) +
            Real.log (q : ℝ) * ((#Ahi : ℝ) / (#SC : ℝ)) := by ring
      change (#SC : ℝ)⁻¹ * ∑ m ∈ SC, X m ≤ _ at h1
      rwa [hrhs_eq, hmid_eq] at h1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg halo_nn]
    have hlt_eps : ε * ((#Alo : ℝ) / (#SC : ℝ)) < ε * η := by
      have h1 : 0 ≤ δ * ((#Alo : ℝ) / (#SC : ℝ)) := mul_nonneg hδ.le halo_nn
      have h2 : 0 ≤ (1 + δ) * ((#Ahi : ℝ) / (#SC : ℝ)) := mul_nonneg (by linarith) hahi_nn
      have h3 : δ = ε * η / 4 := rfl
      have hring : (phiBethe - ε) * ((#Alo : ℝ) / (#SC : ℝ)) +
          (phiBethe + δ) * (1 - (#Alo : ℝ) / (#SC : ℝ) - (#Ahi : ℝ) / (#SC : ℝ)) +
          Real.log (q : ℝ) * ((#Ahi : ℝ) / (#SC : ℝ)) =
          phiBethe + δ - ε * ((#Alo : ℝ) / (#SC : ℝ)) - δ * ((#Alo : ℝ) / (#SC : ℝ)) +
            (Real.log (q : ℝ) - phiBethe + 1) * ((#Ahi : ℝ) / (#SC : ℝ)) -
            (1 + δ) * ((#Ahi : ℝ) / (#SC : ℝ)) := by ring
      linarith
    exact (mul_lt_mul_iff_right₀ hε).mp hlt_eps
  refine ⟨fun ε hε ↦ ?_, hmean_cond⟩
  have hnn_rs (n : ℕ) : 0 ≤ (rrgMeasure d n).real {G : SimpleGraph (Fin n) |
      ¬ (0 < (canonicalPartitionFn (pottsKernel d q) G 0).re ∧
        |Real.log (canonicalPartitionFn (pottsKernel d q) G 0).re / (n : ℝ) -
          ((pottsKernel d q).φ 0).re| < ε)} := measureReal_nonneg
  have hcompl_zero : Tendsto (fun n : ℕ ↦ 1 - (rrgMeasure d n).real {G : SimpleGraph (Fin n) |
      0 < (canonicalPartitionFn (pottsKernel d q) G 0).re}) (admissibleFilter d) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hcol
  have hub_rs : ∀ᶠ n : ℕ in admissibleFilter d,
      (rrgMeasure d n).real {G : SimpleGraph (Fin n) |
        ¬ (0 < (canonicalPartitionFn (pottsKernel d q) G 0).re ∧
          |Real.log (canonicalPartitionFn (pottsKernel d q) G 0).re / (n : ℝ) -
            ((pottsKernel d q).φ 0).re| < ε)} ≤
      (1 - (rrgMeasure d n).real {G : SimpleGraph (Fin n) |
          0 < (canonicalPartitionFn (pottsKernel d q) G 0).re}) +
        (#((simpleColorablePairingsFinset d n q).filter fun m ↦
            coloringBethePhi d q + ε ≤
              Real.log (coloringCountPairing (q := q) m : ℝ) / (n : ℝ)) : ℝ)
          / (#(simpleColorablePairingsFinset d n q) : ℝ) +
        (#((simpleColorablePairingsFinset d n q).filter fun m ↦
            Real.log (coloringCountPairing (q := q) m : ℝ) / (n : ℝ) ≤
              coloringBethePhi d q - ε) : ℝ)
          / (#(simpleColorablePairingsFinset d n q) : ℝ) := by
    filter_upwards [hcp] with n hcn
    classical
    have hne : (simpleColorablePairingsFinset d n q).Nonempty := Finset.card_pos.mp (by
      have hpos : 0 < (#(simpleColorablePairingsFinset d n q) : ℝ) /
          (#(SimpleGraph.pairingFinset (RegHalfEdge d n)) : ℝ) :=
        lt_of_lt_of_le hcstar (simpleColorableProb_eq_div d n q ▸ hcn)
      by_contra h0; push Not at h0; simp [Nat.eq_zero_of_le_zero h0] at hpos)
    have hSP_pos : (0 : ℝ) < (#(simplePairingsFinset d n) : ℝ) :=
      Nat.cast_pos.mpr (hne.mono (Finset.filter_subset _ _)).card_pos
    have hSC_pos : (0 : ℝ) < (#(simpleColorablePairingsFinset d n q) : ℝ) :=
      Nat.cast_pos.mpr hne.card_pos
    have hSC_le_SP : (#(simpleColorablePairingsFinset d n q) : ℝ) ≤
        (#(simplePairingsFinset d n) : ℝ) :=
      Nat.cast_le.mpr (Finset.card_filter_le _ _)
    rw [rrgMeasure_real_eq_card_simplePairings, rrgMeasure_real_eq_card_simplePairings,
      pottsPhi_zero_re d (by omega)]
    let SP := simplePairingsFinset d n
    let SC := simpleColorablePairingsFinset d n q
    let Bad := SP.filter fun m ↦
      ¬ (0 < (canonicalPartitionFn (pottsKernel d q) (SimpleGraph.pairingToSimpleGraph m) 0).re ∧
        |Real.log (canonicalPartitionFn (pottsKernel d q) (SimpleGraph.pairingToSimpleGraph m) 0).re
          / (n : ℝ) - coloringBethePhi d q| < ε)
    let Uncol := SP.filter fun m ↦
      ¬ 0 < (canonicalPartitionFn (pottsKernel d q) (SimpleGraph.pairingToSimpleGraph m) 0).re
    let Up := SC.filter fun m ↦
      coloringBethePhi d q + ε ≤ Real.log (coloringCountPairing (q := q) m : ℝ) / (n : ℝ)
    let Lo := SC.filter fun m ↦
      Real.log (coloringCountPairing (q := q) m : ℝ) / (n : ℝ) ≤ coloringBethePhi d q - ε
    have hsub : Bad ⊆ Uncol ∪ (Up ∪ Lo) := fun m hm ↦ by
      have hm1 := Finset.mem_filter.mp hm
      simp only [Finset.mem_union, Uncol, Up, Lo, SC, simpleColorablePairingsFinset,
        Finset.mem_filter]
      by_cases hpos : 0 < (canonicalPartitionFn (pottsKernel d q)
          (SimpleGraph.pairingToSimpleGraph m) 0).re
      · right
        have hcm : 0 < coloringCountPairing (q := q) m := by
          rw [← coloringCountPairing_eq_canonical_re (by omega)
            (Finset.mem_filter.mp hm1.1).2] at hpos
          exact Nat.cast_pos.mp hpos
        have hnot_lt : ε ≤ |Real.log (coloringCountPairing (q := q) m : ℝ) / (n : ℝ) -
            coloringBethePhi d q| := by
          rw [coloringCountPairing_eq_canonical_re (by omega) (Finset.mem_filter.mp hm1.1).2]
          exact not_lt.mp fun hlt ↦ hm1.2 ⟨hpos, hlt⟩
        rcases le_abs.mp hnot_lt with h1 | h2
        · left; exact ⟨⟨hm1.1, hcm⟩, by linarith⟩
        · right; exact ⟨⟨hm1.1, hcm⟩, by linarith⟩
      · left; exact ⟨hm1.1, hpos⟩
    have huncol_eq : (#Uncol : ℝ) / (#SP : ℝ) =
        1 - (#(SP.filter fun m ↦ SimpleGraph.pairingToSimpleGraph m ∈
          {G : SimpleGraph (Fin n) | 0 < (canonicalPartitionFn (pottsKernel d q) G 0).re}) : ℝ) /
          (#SP : ℝ) := by
      have hc : #(SP.filter fun m ↦ 0 < (canonicalPartitionFn (pottsKernel d q)
            (SimpleGraph.pairingToSimpleGraph m) 0).re) + #Uncol = #SP :=
        Finset.card_filter_add_card_filter_not _
      have hcR : (#(SP.filter fun m ↦ 0 < (canonicalPartitionFn (pottsKernel d q)
            (SimpleGraph.pairingToSimpleGraph m) 0).re) : ℝ) + (#Uncol : ℝ) = (#SP : ℝ) := by
        exact_mod_cast hc
      have hSP_ne : (#SP : ℝ) ≠ 0 := hSP_pos.ne'
      simp only [Set.mem_ofPred_eq]
      field_simp [hSP_ne]; linarith
    have hcard_bd : (#Bad : ℝ) ≤ (#Uncol : ℝ) + (#Up : ℝ) + (#Lo : ℝ) := by
      have h1 : #Bad ≤ #Uncol + #Up + #Lo :=
        (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
          (by have := Finset.card_union_le Up Lo; omega))
      exact_mod_cast h1
    calc (#Bad : ℝ) / (#SP : ℝ)
        ≤ (#Uncol : ℝ) / (#SP : ℝ) + (#Up : ℝ) / (#SP : ℝ) + (#Lo : ℝ) / (#SP : ℝ) := by
          rw [← add_div, ← add_div]; exact div_le_div_of_nonneg_right hcard_bd hSP_pos.le
      _ ≤ _ := by
          rw [huncol_eq]
          gcongr
  exact squeeze_zero' (Eventually.of_forall hnn_rs) hub_rs
    (by simpa using (hcompl_zero.add (hupper_tail ε hε)).add (hlower_tail ε hε))

end Lemma422

end Papers.arxiv_2610_40510
