module

/-
Formalization of:
  Zejia Chen, Chunyang Wang, Xinyuan Zhang,
  "Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold"
  (arXiv:2610.40510v2, 2026), https://arxiv.org/abs/2610.40510.
Source sections: Appendix B (Steps 2--3 of Lemma 4.22: global conditional L² bounds,
retained color profiles, and transposition-to-switch Dirichlet reduction).
-/

public import Papers.arxiv_2610_40510.HardColoringLift

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Perm

/-!
# Step 2 Global Conditional L² Bounds and Step 3 Dirichlet Reduction

Formalization of Steps 2 and 3 of the proof of Lemma 4.22 in Appendix B of
Chen--Wang--Zhang (arXiv:2610.40510v2):
1. `liftedProfileDensity`, `liftedProfileDensity_expect_one`, and `step2_condL2_sq_bound`.
2. `retainedProfilesFinset` and `retainedProfiles_compl_tendsto_zero`.
3. `step3_profile_dirichlet_le`: per-profile cancellation of `P_col(τ)` and domination by
   `plantedDirichletForm`.
-/

public section

namespace Papers.arxiv_2610_40510

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Finset Nat ProbabilityTheory

section ProfileCoercivity

private lemma actPairing_symm_actPairing {d n : ℕ} (π : Equiv.Perm (Fin n)) (m : RegPairing d n) :
    actPairing π.symm (actPairing π m) = m := Equiv.ext fun ⟨v, j⟩ ↦ by
  change (coloringLiftVertexPerm π.symm) ((coloringLiftVertexPerm π)
    (m ((coloringLiftVertexPerm π).symm ((coloringLiftVertexPerm π.symm).symm ⟨v, j⟩)))) = m ⟨v, j⟩
  have h1 : (coloringLiftVertexPerm (d := d) π).symm
      ((coloringLiftVertexPerm (d := d) π.symm).symm ⟨v, j⟩) = ⟨v, j⟩ := by
    simp [coloringLiftVertexPerm]
  rw [h1]
  generalize m ⟨v, j⟩ = u
  rcases u with ⟨w, k⟩
  simp [coloringLiftVertexPerm]

private lemma actPairing_actPairing_symm {d n : ℕ} (π : Equiv.Perm (Fin n)) (m : RegPairing d n) :
    actPairing π (actPairing π.symm m) = m := by
  simpa using actPairing_symm_actPairing π.symm m

private lemma actColoring_symm_actColoring {n q : ℕ} (π : Equiv.Perm (Fin n)) (σ : Fin n → Fin q) :
    actColoring π.symm (actColoring π σ) = σ := funext fun v ↦ by simp [actColoring]

private lemma actColoring_actColoring_symm {n q : ℕ} (π : Equiv.Perm (Fin n)) (σ : Fin n → Fin q) :
    actColoring π (actColoring π.symm σ) = σ := funext fun v ↦ by simp [actColoring]

/-- Vertex-permutation invariant averages over `compatiblePairings` depend only on
`vertexSpinCount`. -/
theorem sum_compatiblePairings_congr {d n q : ℕ} {σ₀ σ : Fin n → Fin q}
    {E : Fin q → Fin q → ℕ} (hσ : vertexSpinCount σ = vertexSpinCount σ₀)
    (F : RegPairing d n → (Fin n → Fin q) → ℝ)
    (hF : ∀ π : Equiv.Perm (Fin n), ∀ m τ, F (actPairing π m) (actColoring π τ) = F m τ) :
    ∑ m ∈ compatiblePairings d σ E, F m σ =
      ∑ m ∈ compatiblePairings d σ₀ E, F m σ₀ := by
  obtain ⟨π, hπ⟩ := exists_perm_actColoring hσ
  subst hπ
  refine Finset.sum_bij (fun m _ ↦ actPairing π.symm m) (fun m hm ↦ ?_)
    (fun m₁ _ m₂ _ h ↦ by
      have := congrArg (actPairing π) h
      rwa [actPairing_actPairing_symm, actPairing_actPairing_symm] at this)
    (fun m hm ↦ ⟨actPairing π m, ?_, actPairing_symm_actPairing π m⟩)
    (fun m _ ↦ by
      rw [← hF π.symm m (actColoring π σ₀), actColoring_symm_actColoring])
  · rw [compatiblePairings, Finset.mem_filter, SimpleGraph.mem_pairingFinset] at hm ⊢
    refine ⟨(SimpleGraph.isPairing_permCongr_iff _ _).mpr hm.1, ?_⟩
    have hsp := congrArg Prod.snd (actPairing_spinProfile π.symm m (actColoring π σ₀))
    rw [actColoring_symm_actColoring] at hsp
    exact hsp.trans hm.2
  · rw [compatiblePairings, Finset.mem_filter, SimpleGraph.mem_pairingFinset] at hm ⊢
    refine ⟨(SimpleGraph.isPairing_permCongr_iff _ _).mpr hm.1, ?_⟩
    exact (congrArg Prod.snd (actPairing_spinProfile π m σ₀)).trans hm.2

/-- Vertex-permutation invariant averages over `compatiblePairings` depend only on
`vertexSpinCount`. -/
theorem sum_compatiblePairings_invariant {d n q : ℕ} {σ₀ σ : Fin n → Fin q}
    {E : Fin q → Fin q → ℕ} (hσ : vertexSpinCount σ = vertexSpinCount σ₀)
    (F : RegPairing d n → ℝ) (hF : ∀ π : Equiv.Perm (Fin n), ∀ m, F (actPairing π m) = F m) :
    ∑ m ∈ compatiblePairings d σ E, quenchedColoringPMF d n q (m, σ) * F m =
      ∑ m ∈ compatiblePairings d σ₀ E, quenchedColoringPMF d n q (m, σ₀) * F m := by
  apply sum_compatiblePairings_congr hσ (fun m τ => quenchedColoringPMF d n q (m, τ) * F m)
  intro π m τ
  rw [actPairing_quenchedColoringPMF, hF]

/-- Factorization of `quenchedProfileProb` and `plantedProfileProb` over colorings with fixed
counts. -/
theorem profile_fiber_sums {d n q : ℕ} {σ₀ : Fin n → Fin q} {E : Fin q → Fin q → ℕ}
    {m₀ : RegPairing d n} (_hm₀ : m₀ ∈ compatiblePairings d σ₀ E) (hdiag : ∀ a, E a a = 0) :
    let vCount := vertexSpinCount σ₀
    let A := #(Finset.univ.filter fun σ : Fin n → Fin q ↦ vertexSpinCount σ = vCount)
    quenchedProfileProb d n q (vCount, E) =
      (A : ℝ) * ∑ m ∈ compatiblePairings d σ₀ E, quenchedColoringPMF d n q (m, σ₀) ∧
    plantedProfileProb d n q (vCount, E) =
      (A : ℝ) * (#(compatiblePairings d σ₀ E) : ℝ) /
        (#(properPairingColoringsFinset d n q) : ℝ) := by
  intro vCount A
  have hfib_eq : (properPairingColoringsFinset d n q).filter
        (fun p ↦ spinProfile p.2 p.1 = (vCount, E)) =
      (Finset.univ.filter fun σ : Fin n → Fin q ↦ vertexSpinCount σ = vCount).biUnion
        fun σ ↦ (compatiblePairings d σ E).image fun m ↦ (m, σ) := by
    ext ⟨m, σ⟩
    simp only [Finset.mem_filter, properPairingColoringsFinset, Finset.mem_product,
      Finset.mem_univ, true_and, and_true, Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq,
      compatiblePairings, spinProfile]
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
  constructor
  · rw [quenchedProfileProb, hfib_eq, Finset.sum_biUnion hdisj]
    calc _ = ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Fin q ↦ vertexSpinCount σ = vCount),
              ∑ m ∈ compatiblePairings d σ E, quenchedColoringPMF d n q (m, σ) :=
          Finset.sum_congr rfl fun σ _ ↦ Finset.sum_image fun _ _ _ _ h ↦ (Prod.mk.inj h).1
      _ = ∑ _σ ∈ Finset.univ.filter (fun σ : Fin n → Fin q ↦ vertexSpinCount σ = vCount),
            ∑ m ∈ compatiblePairings d σ₀ E, quenchedColoringPMF d n q (m, σ₀) :=
          Finset.sum_congr rfl fun σ hσ ↦ by
            simpa using sum_compatiblePairings_invariant (Finset.mem_filter.mp hσ).2
              (fun _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  · rw [plantedProfileProb, hfib_eq, Finset.sum_biUnion hdisj]
    have hcard_compat (σ : Fin n → Fin q) (hσ : vertexSpinCount σ = vCount) :
        #(compatiblePairings d σ E) = #(compatiblePairings d σ₀ E) := by
      obtain ⟨π, rfl⟩ := exists_perm_actColoring hσ
      refine Finset.card_bij (fun m _ ↦ actPairing π.symm m) (fun m hm ↦ ?_)
        (fun m₁ _ m₂ _ h ↦ by
          have := congrArg (actPairing π) h
          rwa [actPairing_actPairing_symm, actPairing_actPairing_symm] at this)
        (fun m hm ↦ ⟨actPairing π m, ?_, actPairing_symm_actPairing π m⟩)
      · rw [compatiblePairings, Finset.mem_filter, SimpleGraph.mem_pairingFinset] at hm ⊢
        refine ⟨(SimpleGraph.isPairing_permCongr_iff _ _).mpr hm.1, ?_⟩
        have hsp := congrArg Prod.snd (actPairing_spinProfile π.symm m (actColoring π σ₀))
        rw [actColoring_symm_actColoring] at hsp
        exact hsp.trans hm.2
      · rw [compatiblePairings, Finset.mem_filter, SimpleGraph.mem_pairingFinset] at hm ⊢
        exact ⟨(SimpleGraph.isPairing_permCongr_iff _ _).mpr hm.1,
          (congrArg Prod.snd (actPairing_spinProfile π m σ₀)).trans hm.2⟩
    calc _ = ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Fin q ↦ vertexSpinCount σ = vCount),
              (#(compatiblePairings d σ E) : ℝ) *
                (1 / (#(properPairingColoringsFinset d n q) : ℝ)) :=
          Finset.sum_congr rfl fun σ hσ ↦ by
            rw [Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).1), Finset.sum_congr
              (g := fun _ ↦ 1 / (#(properPairingColoringsFinset d n q) : ℝ)) rfl fun m hm ↦ ?_,
              Finset.sum_const, nsmul_eq_mul]
            have hmem : (m, σ) ∈ properPairingColoringsFinset d n q := by
              have hm' := Finset.mem_filter.mp hm
              refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm'.1, Finset.mem_univ _⟩,
                fun h heq ↦ ?_⟩
              have h0 : halfEdgeEdgeCount (fun u ↦ σ u.1) m (σ h.1) (σ h.1) = 0 :=
                (congrFun (congrFun hm'.2 (σ h.1)) (σ h.1)).trans (hdiag _)
              exact (Finset.card_pos.mpr ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl,
                heq.symm⟩⟩).ne' h0
            simp only [plantedColoringPairingPMF, hmem, ↓reduceIte]
      _ = ∑ _σ ∈ Finset.univ.filter (fun σ : Fin n → Fin q ↦ vertexSpinCount σ = vCount),
            (#(compatiblePairings d σ₀ E) : ℝ) *
              (1 / (#(properPairingColoringsFinset d n q) : ℝ)) :=
          Finset.sum_congr rfl fun σ hσ ↦ by rw [hcard_compat σ (Finset.mem_filter.mp hσ).2]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- Lifted density `f_τ(ω) = (ℚ̂_n(τ) / ℙ_col(τ)) * f(M_lift ω, σ₀)` on `ProdPerm (d * n_a)`. -/
@[expose] noncomputable def liftedProfileDensity {d n q : ℕ} (σ₀ : Fin n → Fin q)
    (m₀ : RegPairing d n) (ω : ProdPerm (fun a : Fin q ↦ d * vertexSpinCount σ₀ a)) : ℝ :=
  (plantedProfileProb d n q (spinProfile σ₀ m₀) /
    quenchedProfileProb d n q (spinProfile σ₀ m₀)) *
    coloringLikelihoodRatio d n q (liftPairing σ₀ m₀ ω, σ₀)

/-- Explicit PMF form of `liftedProfileDensity`. -/
theorem liftedProfileDensity_eq_pmf {d n q : ℕ} {σ₀ : Fin n → Fin q}
    {E : Fin q → Fin q → ℕ} {m₀ : RegPairing d n} (hm₀ : m₀ ∈ compatiblePairings d σ₀ E)
    (hdiag : ∀ a, E a a = 0)
    (ω : ProdPerm (fun a : Fin q ↦ d * vertexSpinCount σ₀ a)) :
    let vCount := vertexSpinCount σ₀
    let A := #(Finset.univ.filter fun σ : Fin n → Fin q ↦ vertexSpinCount σ = vCount)
    liftedProfileDensity σ₀ m₀ ω =
      ((A : ℝ) * (#(compatiblePairings d σ₀ E) : ℝ) / quenchedProfileProb d n q (vCount, E)) *
        quenchedColoringPMF d n q (liftPairing σ₀ m₀ ω, σ₀) := by
  intro vCount A
  have hsp : spinProfile σ₀ m₀ = (vCount, E) := Prod.ext rfl (Finset.mem_filter.mp hm₀).2
  have hplant := (profile_fiber_sums hm₀ hdiag).2
  have hprop_m : IsProperPairingColoring (liftPairing σ₀ m₀ ω) σ₀ := fun h heq ↦ by
    have hm := liftPairing_mem hm₀ ω
    have h0 : halfEdgeEdgeCount (fun u ↦ σ₀ u.1) (liftPairing σ₀ m₀ ω) (σ₀ h.1) (σ₀ h.1) = 0 :=
      (congrFun (congrFun (Finset.mem_filter.mp hm).2 (σ₀ h.1)) (σ₀ h.1)).trans (hdiag _)
    exact (Finset.card_pos.mpr ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, heq.symm⟩⟩).ne' h0
  rw [liftedProfileDensity, hsp, hplant]
  by_cases hsc : liftPairing σ₀ m₀ ω ∈ simpleColorablePairingsFinset d n q
  · have hprop_ne : (#(properPairingColoringsFinset d n q) : ℝ) ≠ 0 := by
      have hmP := (Finset.mem_filter.mp hm₀).1
      have hprop0 : IsProperPairingColoring m₀ σ₀ := fun h heq ↦ by
        have h0 : halfEdgeEdgeCount (fun u ↦ σ₀ u.1) m₀ (σ₀ h.1) (σ₀ h.1) = 0 :=
          (congrFun (congrFun (Finset.mem_filter.mp hm₀).2 (σ₀ h.1)) (σ₀ h.1)).trans (hdiag _)
        exact (Finset.card_pos.mpr ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl,
          heq.symm⟩⟩).ne' h0
      exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨(m₀, σ₀),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hmP, Finset.mem_univ _⟩, hprop0⟩⟩).ne'
    simp only [coloringLikelihoodRatio, quenchedColoringPMF, hsc, hprop_m, and_self, ↓reduceIte]
    dsimp only [A, vCount]
    field_simp [hprop_ne]
  · simp [coloringLikelihoodRatio, quenchedColoringPMF, hsc]

/-- `liftedProfileDensity` has unit expectation on `ProdPerm`. -/
theorem liftedProfileDensity_expect_one {d n q : ℕ} {σ₀ : Fin n → Fin q}
    {E : Fin q → Fin q → ℕ} {m₀ : RegPairing d n} (hm₀ : m₀ ∈ compatiblePairings d σ₀ E)
    (hfeas : IsFeasibleProfile n d q (vertexSpinCount σ₀) E) (hdiag : ∀ a, E a a = 0)
    (hPpos : 0 < quenchedProfileProb d n q (vertexSpinCount σ₀, E)) :
    prodPermExpect (fun a : Fin q ↦ d * vertexSpinCount σ₀ a) (liftedProfileDensity σ₀ m₀) = 1 := by
  let N : Fin q → ℕ := fun a ↦ d * vertexSpinCount σ₀ a
  let A := #(Finset.univ.filter fun σ : Fin n → Fin q ↦ vertexSpinCount σ = vertexSpinCount σ₀)
  let F := ∏ p ∈ strictUpperPairs q, (E p.1 p.2)!
  have hcardP : Fintype.card (ProdPerm N) = #(compatiblePairings d σ₀ E) * F := by
    rw [Fintype.card_pi]
    have h1 : (∏ a : Fin q, Fintype.card (Equiv.Perm (Fin (N a)))) = ∏ a : Fin q, (N a)! :=
      Finset.prod_congr rfl fun a _ ↦ by rw [Fintype.card_perm, Fintype.card_fin]
    have hmul := card_compatiblePairings_mul d σ₀ E hfeas
    rw [show (∏ a : Fin q, (E a a)‼) = 1 from Finset.prod_eq_one fun a _ ↦ by simp [hdiag a],
      mul_one] at hmul
    exact h1.trans hmul.symm
  rw [prodPermExpect, hcardP, Nat.cast_mul,
    ← Finset.sum_fiberwise_of_maps_to (g := liftPairing σ₀ m₀) (t := compatiblePairings d σ₀ E)
      (fun ω _ ↦ liftPairing_mem hm₀ ω)]
  have hsum : ∑ m ∈ compatiblePairings d σ₀ E,
        ∑ ω ∈ (Finset.univ : Finset (ProdPerm N)).filter (fun ω ↦ liftPairing σ₀ m₀ ω = m),
          liftedProfileDensity σ₀ m₀ ω =
      (F : ℝ) * ((A : ℝ) * (#(compatiblePairings d σ₀ E) : ℝ) /
          quenchedProfileProb d n q (vertexSpinCount σ₀, E)) *
        ∑ m ∈ compatiblePairings d σ₀ E, quenchedColoringPMF d n q (m, σ₀) := by
    rw [mul_assoc, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.sum_congr (g := fun _ ↦ ((A : ℝ) * (#(compatiblePairings d σ₀ E) : ℝ) /
        quenchedProfileProb d n q (vertexSpinCount σ₀, E)) *
        quenchedColoringPMF d n q (m, σ₀)) rfl fun ω hω ↦ by
        rw [liftedProfileDensity_eq_pmf hm₀ hdiag ω, (Finset.mem_filter.mp hω).2],
      Finset.sum_const, nsmul_eq_mul, card_liftPairing_fiber hm₀ hm hfeas hdiag]
  rw [hsum]
  have hPeq := (profile_fiber_sums hm₀ hdiag).1
  have hrew : (F : ℝ) * ((A : ℝ) * (#(compatiblePairings d σ₀ E) : ℝ) /
        quenchedProfileProb d n q (vertexSpinCount σ₀, E)) *
        (∑ m ∈ compatiblePairings d σ₀ E, quenchedColoringPMF d n q (m, σ₀)) =
      (F : ℝ) * (#(compatiblePairings d σ₀ E) : ℝ) *
        ((A : ℝ) * ∑ m ∈ compatiblePairings d σ₀ E, quenchedColoringPMF d n q (m, σ₀)) /
        quenchedProfileProb d n q (vertexSpinCount σ₀, E) := by ring
  rw [hrew, ← hPeq]
  have hN_ne : (#(compatiblePairings d σ₀ E) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨m₀, hm₀⟩).ne'
  have hF_ne : (F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ ↦
    Nat.factorial_ne_zero _)
  have hP_ne : quenchedProfileProb d n q (vertexSpinCount σ₀, E) ≠ 0 := hPpos.ne'
  field_simp [hN_ne, hF_ne, hP_ne]

private lemma step2_comb_ratio_le {d n q : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {σ₀ : Fin n → Fin q} {E : Fin q → Fin q → ℕ}
    (hfeas : IsFeasibleProfile n d q (vertexSpinCount σ₀) E) (hdiag : ∀ a, E a a = 0)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hE_lo : ∀ a b, a ≠ b → c₀ * ((d * n : ℕ) : ℝ) ≤ (E a b : ℝ))
    (S : ∀ a : Fin q, Finset (Fin (d * vertexSpinCount σ₀ a) × Fin (d * vertexSpinCount σ₀ a)))
    (hS : IsConsistentRestriction S) (t : Fin q → Fin q → ℕ) (e : ℕ)
    (hsum_t : (∑ p ∈ strictUpperPairs q, t p.1 p.2) + e = restrictionSize S)
    (ht_le : ∀ p ∈ strictUpperPairs q, t p.1 p.2 ≤ E p.1 p.2) :
    (#(compatiblePairings d σ₀ E) : ℝ) *
        (∏ p ∈ strictUpperPairs q, (((E p.1 p.2 - t p.1 p.2)! : ℕ) : ℝ)) /
          (#(restrictionEvent S) : ℝ) ≤
      (Real.exp 1 / c₀) ^ (restrictionSize S - e) * (((d * n : ℕ) : ℝ)) ^ e := by
  let N : Fin q → ℕ := fun a ↦ d * vertexSpinCount σ₀ a
  let k := restrictionSize S
  have hSpos : (0 : ℝ) < ((d * n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
  have hmul := card_compatiblePairings_mul d σ₀ E hfeas
  rw [show (∏ a : Fin q, (E a a)‼) = 1 from Finset.prod_eq_one fun a _ ↦ by simp [hdiag a],
    mul_one] at hmul
  have hN_eq : (#(compatiblePairings d σ₀ E) : ℝ) =
      (∏ a : Fin q, ((N a)! : ℝ)) / (∏ p ∈ strictUpperPairs q, ((E p.1 p.2)! : ℝ)) := by
    have hR : (#(compatiblePairings d σ₀ E) : ℝ) *
        (∏ p ∈ strictUpperPairs q, ((E p.1 p.2)! : ℝ)) =
        ∏ a : Fin q, ((N a)! : ℝ) := by exact_mod_cast hmul
    exact eq_div_of_mul_eq (Finset.prod_ne_zero_iff.mpr fun _ _ ↦
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) hR
  have hR_eq : (#(restrictionEvent S) : ℝ) = ∏ a : Fin q, (((N a - #(S a))! : ℕ) : ℝ) := by
    exact_mod_cast card_restrictionEvent S hS
  rw [hN_eq, hR_eq, show (∏ a : Fin q, ((N a)! : ℝ)) /
        (∏ p ∈ strictUpperPairs q, ((E p.1 p.2)! : ℝ)) *
        (∏ p ∈ strictUpperPairs q, (((E p.1 p.2 - t p.1 p.2)! : ℕ) : ℝ)) /
        (∏ a : Fin q, (((N a - #(S a))! : ℕ) : ℝ)) =
      (∏ a : Fin q, ((N a)! : ℝ) / (((N a - #(S a))! : ℕ) : ℝ)) *
        (∏ p ∈ strictUpperPairs q, (((E p.1 p.2 - t p.1 p.2)! : ℕ) : ℝ) /
          ((E p.1 p.2)! : ℝ)) by
    rw [Finset.prod_div_distrib, Finset.prod_div_distrib]; ring]
  have h1 : (∏ a : Fin q, ((N a)! : ℝ) / (((N a - #(S a))! : ℕ) : ℝ)) ≤
      (((d * n : ℕ) : ℝ)) ^ k := by
    have hper (a : Fin q) : ((N a)! : ℝ) / (((N a - #(S a))! : ℕ) : ℝ) ≤
        (((d * n : ℕ) : ℝ)) ^ #(S a) := by
      have hle_N : #(S a) ≤ N a := by
        have h1 : #((S a).image Prod.fst) = #(S a) :=
          Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ heq ↦
            Prod.ext heq ((hS a p₁ hp₁ p₂ hp₂).mp heq)
        exact h1 ▸ (Finset.card_le_univ _).trans_eq (Fintype.card_fin (N a))
      have hnat : (N a)! ≤ (N a - #(S a))! * (N a) ^ #(S a) := by
        generalize #(S a) = r at hle_N
        induction r with
        | zero => simp
        | succ j ih =>
          have hstep : (N a - j)! = (N a - j) * (N a - (j + 1))! := by
            rw [show N a - j = (N a - (j + 1)) + 1 by omega, Nat.factorial_succ]
          have hih := ih (by omega)
          rw [hstep] at hih
          rw [pow_succ]
          nlinarith [Nat.sub_le (N a) j, Nat.zero_le ((N a - (j + 1))! * (N a) ^ j)]
      have hNle : (N a : ℝ) ≤ ((d * n : ℕ) : ℝ) := by
        have : vertexSpinCount σ₀ a ≤ n :=
          (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
        exact_mod_cast Nat.mul_le_mul_left d this
      rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _)), mul_comm]
      exact (show ((N a)! : ℝ) ≤ (((N a - #(S a))! : ℕ) : ℝ) * (N a : ℝ) ^ #(S a) by
        exact_mod_cast hnat).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hNle _) (Nat.cast_nonneg _))
    exact (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun a _ ↦ hper a).trans_eq
      (Finset.prod_pow_eq_pow_sum _ _ _)
  have h2 : (∏ p ∈ strictUpperPairs q, (((E p.1 p.2 - t p.1 p.2)! : ℕ) : ℝ) /
        ((E p.1 p.2)! : ℝ)) ≤ (Real.exp 1 / (c₀ * ((d * n : ℕ) : ℝ))) ^ (k - e) := by
    calc _ ≤ ∏ p ∈ strictUpperPairs q, (Real.exp 1 / (E p.1 p.2 : ℝ)) ^ t p.1 p.2 :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p hp ↦
            falling_factorial_ratio_le (by
              have hne : p.1 ≠ p.2 := ne_of_lt (Finset.mem_filter.mp hp).2
              exact Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) (hE_lo p.1 p.2 hne)))
              (ht_le p hp)
      _ ≤ ∏ p ∈ strictUpperPairs q, (Real.exp 1 / (c₀ * ((d * n : ℕ) : ℝ))) ^ t p.1 p.2 :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p hp ↦
            pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left (Real.exp_pos 1).le
              (by positivity) (hE_lo p.1 p.2 (ne_of_lt (Finset.mem_filter.mp hp).2))) _
      _ = (Real.exp 1 / (c₀ * ((d * n : ℕ) : ℝ))) ^ (k - e) := by
          rw [Finset.prod_pow_eq_pow_sum, show ∑ p ∈ strictUpperPairs q, t p.1 p.2 = k - e by omega]
  have hmul12 := mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)
  refine hmul12.trans_eq ?_
  have hek : e ≤ k := by omega
  have hk_pow : (((d * n : ℕ) : ℝ)) ^ k = (((d * n : ℕ) : ℝ)) ^ (k - e) * (((d * n : ℕ) : ℝ)) ^ e :=
    by rw [← pow_add, Nat.sub_add_cancel hek]
  rw [hk_pow, show (((d * n : ℕ) : ℝ)) ^ (k - e) * (((d * n : ℕ) : ℝ)) ^ e *
        (Real.exp 1 / (c₀ * ((d * n : ℕ) : ℝ))) ^ (k - e) =
      ((((d * n : ℕ) : ℝ)) * (Real.exp 1 / (c₀ * ((d * n : ℕ) : ℝ)))) ^ (k - e) *
        (((d * n : ℕ) : ℝ)) ^ e by rw [mul_pow]; ring]
  congr 2; field_simp [hc₀.ne', hSpos.ne']

private lemma step2_hit_avg_le {d n q e : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (hS_even : Even (d * n))
    (σ₀ : Fin n → Fin q) (E : Fin q → Fin q → ℕ)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hv_lo : ∀ a, c₀ * (n : ℝ) ≤ (vertexSpinCount σ₀ a : ℝ))
    (hSC_ne : (simpleColorablePairingsFinset d n q).Nonempty)
    (h₁ h₂ : Fin e → RegHalfEdge d n) (hinj_h : Function.Injective (Sum.elim h₁ h₂)) :
    let vCount := vertexSpinCount σ₀
    let A := #(Finset.univ.filter fun σ : Fin n → Fin q ↦ vertexSpinCount σ = vCount)
    (A : ℝ) * ∑ m ∈ compatiblePairings d σ₀ E, quenchedColoringPMF d n q (m, σ₀) *
        (if ∀ r : Fin e, m (h₁ r) = h₂ r then (1 : ℝ) else 0) ≤
      (Real.exp 1 / c₀) ^ (2 * e) *
        ((simpleColorableProb d n q)⁻¹ * (2 * Real.exp 1 / ((d * n : ℕ) : ℝ)) ^ e) := by
  classical
  intro vCount A
  have hS2 : 2 ≤ d * n := by
    obtain ⟨M, hM⟩ := hS_even
    have hpos : 0 < d * n := Nat.mul_pos (by omega) (by omega)
    omega
  have he_2le : 2 * e ≤ d * n := by
    have hcard : Fintype.card (Fin e ⊕ Fin e) ≤ Fintype.card (RegHalfEdge d n) :=
      Fintype.card_le_of_injective _ hinj_h
    rw [Fintype.card_sum, Fintype.card_fin, SimpleGraph.card_halfEdge] at hcard
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm n d]
      at hcard
    omega
  let I_hit (m : RegPairing d n) : ℝ := if ∀ r : Fin e, m (h₁ r) = h₂ r then 1 else 0
  let G₀ : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter fun π ↦ ∀ v, σ₀ (π v) = σ₀ v
  let X (m : RegPairing d n) : ℝ :=
    ((n ! : ℕ) : ℝ)⁻¹ * (#((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun π ↦
      ∀ r : Fin e, m (coloringLiftVertexPerm π (h₁ r)) = coloringLiftVertexPerm π (h₂ r)) : ℝ)
  have hX_inv (ρ : Equiv.Perm (Fin n)) (m : RegPairing d n) : X (actPairing ρ m) = X m := by
    dsimp only [X]; congr 2
    refine Finset.card_bij (fun π _ ↦ ρ⁻¹ * π)
      (fun π hπ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r ↦ ?_⟩)
      (fun _ _ _ _ h ↦ mul_left_cancel h)
      (fun π hπ ↦ ⟨ρ * π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r ↦ ?_⟩, by group⟩)
    · have h := (Finset.mem_filter.mp hπ).2 r
      have h1 (u : RegHalfEdge d n) :
          coloringLiftVertexPerm (ρ⁻¹ * π) u =
            (coloringLiftVertexPerm ρ).symm (coloringLiftVertexPerm π u) := by
        rcases u with ⟨v, j⟩; simp [coloringLiftVertexPerm, Equiv.Perm.inv_def]
      have h2 := congrArg (coloringLiftVertexPerm ρ).symm h
      simpa [h1, actPairing, Equiv.permCongr_apply] using h2
    · have h := (Finset.mem_filter.mp hπ).2 r
      have h1 (u : RegHalfEdge d n) :
          coloringLiftVertexPerm (ρ * π) u =
            coloringLiftVertexPerm ρ (coloringLiftVertexPerm π u) := by
        rcases u with ⟨v, j⟩; simp [coloringLiftVertexPerm]
      have h2 := congrArg (coloringLiftVertexPerm ρ) h
      simpa [h1, actPairing, Equiv.permCongr_apply] using h2
  have havg_G₀ : ∑ m ∈ compatiblePairings d σ₀ E, quenchedColoringPMF d n q (m, σ₀) * I_hit m ≤
      (Real.exp 1 / c₀) ^ (2 * e) *
        ∑ m ∈ compatiblePairings d σ₀ E, quenchedColoringPMF d n q (m, σ₀) * X m := by
    have hG₀_pos : (0 : ℝ) < (#G₀ : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun _ ↦ rfl⟩⟩)
    have heq_G₀ : ∑ m ∈ compatiblePairings d σ₀ E, quenchedColoringPMF d n q (m, σ₀) * I_hit m =
        ∑ m ∈ compatiblePairings d σ₀ E, quenchedColoringPMF d n q (m, σ₀) *
          ((#G₀ : ℝ)⁻¹ * (#(G₀.filter fun π ↦
            ∀ r : Fin e,
              m (coloringLiftVertexPerm π (h₁ r)) = coloringLiftVertexPerm π (h₂ r)) : ℝ)) := by
      have hshift (π : Equiv.Perm (Fin n)) (hπ : π ∈ G₀) :
          ∑ m ∈ compatiblePairings d σ₀ E, quenchedColoringPMF d n q (m, σ₀) * I_hit m =
            ∑ m ∈ compatiblePairings d σ₀ E, quenchedColoringPMF d n q (m, σ₀) *
              (if ∀ r : Fin e,
                  m (coloringLiftVertexPerm π (h₁ r)) = coloringLiftVertexPerm π (h₂ r)
                then 1 else 0) := by
        have hact_σ : actColoring π σ₀ = σ₀ := funext fun v ↦ by
          have h := (Finset.mem_filter.mp hπ).2 (π.symm v)
          rw [π.apply_symm_apply] at h
          exact h.symm
        refine Finset.sum_bij (fun m _ ↦ actPairing π m) (fun m hm ↦ ?_)
          (fun m₁ _ m₂ _ h ↦ by
            have := congrArg (actPairing π.symm) h
            rwa [actPairing_symm_actPairing, actPairing_symm_actPairing] at this)
          (fun m hm ↦ ⟨actPairing π.symm m, ?_, actPairing_actPairing_symm π m⟩)
          (fun m _ ↦ ?_)
        · rw [compatiblePairings, Finset.mem_filter, SimpleGraph.mem_pairingFinset] at hm ⊢
          have hsp := congrArg Prod.snd (actPairing_spinProfile π m σ₀)
          rw [hact_σ] at hsp
          exact ⟨(SimpleGraph.isPairing_permCongr_iff _ _).mpr hm.1, hsp.trans hm.2⟩
        · rw [compatiblePairings, Finset.mem_filter, SimpleGraph.mem_pairingFinset] at hm ⊢
          have hsp := congrArg Prod.snd (actPairing_spinProfile π.symm m σ₀)
          have hact_inv : actColoring π.symm σ₀ = σ₀ := funext fun v ↦ by
            simpa [actColoring] using (Finset.mem_filter.mp hπ).2 v
          rw [hact_inv] at hsp
          exact ⟨(SimpleGraph.isPairing_permCongr_iff _ _).mpr hm.1, hsp.trans hm.2⟩
        · conv_rhs => rw [← hact_σ, actPairing_quenchedColoringPMF]
          congr 1
          have hiff : (∀ r : Fin e, m (h₁ r) = h₂ r) ↔
              ∀ r : Fin e,
                actPairing π m (coloringLiftVertexPerm π (h₁ r)) =
                  coloringLiftVertexPerm π (h₂ r) :=
            ⟨fun h r ↦ by simp [actPairing, h r],
             fun h r ↦ (coloringLiftVertexPerm π).injective (by
               simpa [actPairing, Equiv.permCongr_apply] using h r)⟩
          simp only [I_hit, hiff]
      calc _ = (#G₀ : ℝ)⁻¹ * ∑ π ∈ G₀, ∑ m ∈ compatiblePairings d σ₀ E,
                quenchedColoringPMF d n q (m, σ₀) *
                  (if ∀ r : Fin e,
                      m (coloringLiftVertexPerm π (h₁ r)) = coloringLiftVertexPerm π (h₂ r)
                    then 1 else 0) := by
              rw [← Finset.sum_congr rfl hshift, Finset.sum_const, nsmul_eq_mul,
                inv_mul_cancel_left₀ hG₀_pos.ne']
        _ = _ := by
              rw [Finset.sum_comm, Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              rw [← Finset.mul_sum, Finset.sum_boole]; ring
    rw [heq_G₀, Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    rw [mul_left_comm ((Real.exp 1 / c₀) ^ (2 * e))]
    exact mul_le_mul_of_nonneg_left
      (color_stabilizer_avg_le_perm_avg σ₀ hc₀ hv_lo hn h₁ h₂ m)
      (quenchedColoringPMF_nonneg d n q (m, σ₀))
  have hAX_le : (A : ℝ) * ∑ m ∈ compatiblePairings d σ₀ E, quenchedColoringPMF d n q (m, σ₀) * X m ≤
      (simpleColorableProb d n q)⁻¹ * (2 * Real.exp 1 / ((d * n : ℕ) : ℝ)) ^ e := by
    have hX_nn (m : RegPairing d n) : 0 ≤ X m := by positivity
    have hsum_σ : (A : ℝ) * ∑ m ∈ compatiblePairings d σ₀ E,
          quenchedColoringPMF d n q (m, σ₀) * X m ≤
        ∑ p : RegPairing d n × (Fin n → Fin q), quenchedColoringPMF d n q p * X p.1 := by
      have h1 : (A : ℝ) * ∑ m ∈ compatiblePairings d σ₀ E, quenchedColoringPMF d n q (m, σ₀) * X m =
          ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Fin q ↦ vertexSpinCount σ = vCount),
            ∑ m ∈ compatiblePairings d σ E, quenchedColoringPMF d n q (m, σ) * X m := by
        rw [Finset.sum_congr rfl fun σ hσ ↦
            sum_compatiblePairings_invariant (Finset.mem_filter.mp hσ).2 X hX_inv,
          Finset.sum_const, nsmul_eq_mul]
      rw [h1]
      calc _ = ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Fin q ↦ vertexSpinCount σ = vCount),
                ∑ m ∈ compatiblePairings d σ E, quenchedColoringPMF d n q (m, σ) * X m := rfl
        _ ≤ ∑ σ : Fin n → Fin q, ∑ m : RegPairing d n, quenchedColoringPMF d n q (m, σ) * X m :=
            (Finset.sum_le_sum fun σ _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.subset_univ _) fun m _ _ ↦
                mul_nonneg (quenchedColoringPMF_nonneg d n q (m, σ)) (hX_nn m)).trans
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun σ _ _ ↦
                Finset.sum_nonneg fun m _ ↦
                  mul_nonneg (quenchedColoringPMF_nonneg d n q (m, σ)) (hX_nn m))
        _ = _ := by rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hsum_all : ∑ p : RegPairing d n × (Fin n → Fin q), quenchedColoringPMF d n q p * X p.1 =
        (#(simpleColorablePairingsFinset d n q) : ℝ)⁻¹ *
          ∑ m ∈ simpleColorablePairingsFinset d n q, X m := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      rw [← Finset.sum_subset (Finset.subset_univ (simpleColorablePairingsFinset d n q))
        fun m _ hm ↦ Finset.sum_eq_zero fun σ _ ↦ by simp [quenchedColoringPMF, hm]]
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
    have hsum_pair : ∑ m ∈ SimpleGraph.pairingFinset (RegHalfEdge d n), X m =
        (((d * n - 2 * e - 1)‼ : ℕ) : ℝ) := by
      simp_rw [X, ← Finset.mul_sum, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero]
      rw [Finset.sum_comm]
      have hinner (π : Equiv.Perm (Fin n)) :
          ∑ m ∈ SimpleGraph.pairingFinset (RegHalfEdge d n),
            (if ∀ r : Fin e, m (coloringLiftVertexPerm π (h₁ r)) = coloringLiftVertexPerm π (h₂ r)
              then (1 : ℝ) else 0) = (((d * n - 2 * e - 1)‼ : ℕ) : ℝ) := by
        rw [Finset.sum_boole]
        have hinj_π : Function.Injective (Sum.elim (fun r ↦ coloringLiftVertexPerm π (h₁ r))
            (fun r ↦ coloringLiftVertexPerm π (h₂ r))) := fun s₁ s₂ h ↦
          hinj_h ((coloringLiftVertexPerm π).injective (by
            rcases s₁ with r₁ | r₁ <;> rcases s₂ with r₂ | r₂ <;> exact h))
        exact_mod_cast card_pairingFinset_filter_pairs hS_even _ _ hinj_π
      rw [Finset.sum_congr rfl fun π _ ↦ hinner π, Finset.sum_const, Finset.card_univ,
        Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
        inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
    have hSC_pos : (0 : ℝ) < (#(simpleColorablePairingsFinset d n q) : ℝ) :=
      Nat.cast_pos.mpr hSC_ne.card_pos
    have hsub_SC : simpleColorablePairingsFinset d n q ⊆
        SimpleGraph.pairingFinset (RegHalfEdge d n) :=
      (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    calc (A : ℝ) * ∑ m ∈ compatiblePairings d σ₀ E, quenchedColoringPMF d n q (m, σ₀) * X m
        ≤ (#(simpleColorablePairingsFinset d n q) : ℝ)⁻¹ *
            ∑ m ∈ simpleColorablePairingsFinset d n q, X m := hsum_all ▸ hsum_σ
      _ ≤ (#(simpleColorablePairingsFinset d n q) : ℝ)⁻¹ *
            ∑ m ∈ SimpleGraph.pairingFinset (RegHalfEdge d n), X m :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub_SC
            fun m _ _ ↦ hX_nn m) (by positivity)
      _ = (simpleColorableProb d n q)⁻¹ *
            ((((d * n - 2 * e - 1)‼ : ℕ) : ℝ) / (((d * n - 1)‼ : ℕ) : ℝ)) := by
          rw [hsum_pair, simpleColorableProb_eq_div, inv_div,
            card_pairingFinset_regHalfEdge hS_even]
          field_simp [hSC_pos.ne', Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.doubleFactorial_pos _))]
      _ ≤ (simpleColorableProb d n q)⁻¹ * (2 * Real.exp 1 / ((d * n : ℕ) : ℝ)) ^ e :=
          mul_le_mul_of_nonneg_left (odd_doubleFactorial_ratio_le hS_even hS2 he_2le) (by
            rw [simpleColorableProb_eq_div]; positivity)
  calc (A : ℝ) * ∑ m ∈ compatiblePairings d σ₀ E, quenchedColoringPMF d n q (m, σ₀) * I_hit m
      ≤ (A : ℝ) * ((Real.exp 1 / c₀) ^ (2 * e) *
          ∑ m ∈ compatiblePairings d σ₀ E, quenchedColoringPMF d n q (m, σ₀) * X m) :=
        mul_le_mul_of_nonneg_left havg_G₀ (Nat.cast_nonneg _)
    _ = (Real.exp 1 / c₀) ^ (2 * e) *
          ((A : ℝ) * ∑ m ∈ compatiblePairings d σ₀ E, quenchedColoringPMF d n q (m, σ₀) * X m) := by
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hAX_le (by positivity)

/-- **Step 2 global conditional `L²` bound**: for every balanced profile `τ` and consistent
restriction `S`, `‖√f_τ‖_{L²(U | R_S)}² ≤ (P_col(τ) * simpleColorableProb)⁻¹ * (2 e³ / c₀²)^|S|`. -/
theorem step2_condL2_sq_bound {d n q : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (hS_even : Even (d * n))
    {σ₀ : Fin n → Fin q} {E : Fin q → Fin q → ℕ} {m₀ : RegPairing d n}
    (hm₀ : m₀ ∈ compatiblePairings d σ₀ E) (hfeas : IsFeasibleProfile n d q (vertexSpinCount σ₀) E)
    (hdiag : ∀ a, E a a = 0) {c₀ : ℝ} (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
    (hv_lo : ∀ a, c₀ * (n : ℝ) ≤ (vertexSpinCount σ₀ a : ℝ))
    (hE_lo : ∀ a b, a ≠ b → c₀ * ((d * n : ℕ) : ℝ) ≤ (E a b : ℝ))
    (hPpos : 0 < quenchedProfileProb d n q (vertexSpinCount σ₀, E))
    (hSC_ne : (simpleColorablePairingsFinset d n q).Nonempty)
    (S : ∀ a : Fin q, Finset (Fin (d * vertexSpinCount σ₀ a) × Fin (d * vertexSpinCount σ₀ a)))
    (hS : IsConsistentRestriction S) :
    (#(restrictionEvent S) : ℝ)⁻¹ *
        ∑ ω ∈ restrictionEvent S, liftedProfileDensity σ₀ m₀ ω ≤
      (quenchedProfileProb d n q (vertexSpinCount σ₀, E) * simpleColorableProb d n q)⁻¹ *
        (2 * Real.exp 3 / c₀ ^ 2) ^ (restrictionSize S) := by
  classical
  let vCount := vertexSpinCount σ₀
  let A := #(Finset.univ.filter fun σ : Fin n → Fin q ↦ vertexSpinCount σ = vCount)
  let k := restrictionSize S
  have hSpos : (0 : ℝ) < ((d * n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
  obtain ⟨hsum_T, hT_le, ψ, _hψ_eq, hψ_inj, hfib_bd⟩ :=
    card_liftPairing_restriction_le hm₀ hdiag S hS
  let U : Finset (RegHalfEdge d n) := Finset.univ.filter fun h ↦
    ∃ p ∈ S (σ₀ h.1), h = (colorHalfEdgeEquiv σ₀ (σ₀ h.1) p.1).1
  let T (a b : Fin q) : Finset (RegHalfEdge d n) :=
    (Finset.univ.filter fun h : RegHalfEdge d n ↦ σ₀ h.1 = a ∧ σ₀ (m₀ h).1 = b).filter
      fun h ↦ h ∈ U ∨ m₀ h ∈ U
  let E₂ : Finset (RegHalfEdge d n) :=
    Finset.univ.filter fun h ↦ σ₀ h.1 < σ₀ (m₀ h).1 ∧ h ∈ U ∧ m₀ h ∈ U
  let e := #E₂
  have hsum_Te : (∑ p ∈ strictUpperPairs q, #(T p.1 p.2)) + e = k := hsum_T
  let eE₂ : Fin e ≃ {h : RegHalfEdge d n // h ∈ E₂} :=
    (Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_fin])).symm
  let h₁ : Fin e → RegHalfEdge d n := fun r ↦ ψ (eE₂ r).1
  let h₂ : Fin e → RegHalfEdge d n := fun r ↦ ψ (m₀ (eE₂ r).1)
  have hm₀P := SimpleGraph.mem_pairingFinset.mp (Finset.mem_filter.mp hm₀).1
  have hinj_h : Function.Injective (Sum.elim h₁ h₂) := fun s₁ s₂ heq ↦ by
    have hmem₁ (r : Fin e) : (eE₂ r).1 ∈ U := (Finset.mem_filter.mp (eE₂ r).2).2.2.1
    have hmem₂ (r : Fin e) : m₀ (eE₂ r).1 ∈ U := (Finset.mem_filter.mp (eE₂ r).2).2.2.2
    have hlt (r : Fin e) : σ₀ (eE₂ r).1.1 < σ₀ (m₀ (eE₂ r).1).1 :=
      (Finset.mem_filter.mp (eE₂ r).2).2.1
    rcases s₁ with r₁ | r₁ <;> rcases s₂ with r₂ | r₂
    · exact congrArg Sum.inl (eE₂.injective (Subtype.ext (hψ_inj (hmem₁ r₁) (hmem₁ r₂) heq)))
    · exfalso
      have h1 : (eE₂ r₁).1 = m₀ (eE₂ r₂).1 := hψ_inj (hmem₁ r₁) (hmem₂ r₂) heq
      have hlt1 := hlt r₁; have hlt2 := hlt r₂
      rw [h1, hm₀P.apply_apply] at hlt1; exact lt_asymm hlt1 hlt2
    · exfalso
      have h1 : m₀ (eE₂ r₁).1 = (eE₂ r₂).1 := hψ_inj (hmem₂ r₁) (hmem₁ r₂) heq
      have hlt1 := hlt r₁; have hlt2 := hlt r₂
      rw [← h1, hm₀P.apply_apply] at hlt2; exact lt_asymm hlt1 hlt2
    · exact congrArg Sum.inr (eE₂.injective (Subtype.ext (m₀.injective
        (hψ_inj (hmem₂ r₁) (hmem₂ r₂) heq))))
  have hhit_of_fib (m : RegPairing d n) (hfib : ∃ ω ∈ restrictionEvent S, liftPairing σ₀ m₀ ω = m) :
      ∀ r : Fin e, m (h₁ r) = h₂ r := fun r ↦ (hfib_bd m).1 hfib (eE₂ r).1 (eE₂ r).2
  let I_hit (m : RegPairing d n) : ℝ := if ∀ r : Fin e, m (h₁ r) = h₂ r then 1 else 0
  have hsum_R : (#(restrictionEvent S) : ℝ)⁻¹ *
        ∑ ω ∈ restrictionEvent S, liftedProfileDensity σ₀ m₀ ω ≤
      ((#(compatiblePairings d σ₀ E) : ℝ) *
        (∏ p ∈ strictUpperPairs q, (((E p.1 p.2 - #(T p.1 p.2))! : ℕ) : ℝ)) /
          (#(restrictionEvent S) : ℝ)) *
        (quenchedProfileProb d n q (vCount, E))⁻¹ *
        ((A : ℝ) * ∑ m ∈ compatiblePairings d σ₀ E,
          quenchedColoringPMF d n q (m, σ₀) * I_hit m) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := liftPairing σ₀ m₀) (t := compatiblePairings d σ₀ E)
      (fun ω _ ↦ liftPairing_mem hm₀ ω)]
    have hterm (m : RegPairing d n) (_hm : m ∈ compatiblePairings d σ₀ E) :
        ∑ ω ∈ (restrictionEvent S).filter (fun ω ↦ liftPairing σ₀ m₀ ω = m),
            liftedProfileDensity σ₀ m₀ ω ≤
          (∏ p ∈ strictUpperPairs q, (((E p.1 p.2 - #(T p.1 p.2))! : ℕ) : ℝ)) *
            (((A : ℝ) * (#(compatiblePairings d σ₀ E) : ℝ) /
              quenchedProfileProb d n q (vCount, E)) *
              (quenchedColoringPMF d n q (m, σ₀) * I_hit m)) := by
      by_cases hne : ((restrictionEvent S).filter fun ω ↦ liftPairing σ₀ m₀ ω = m).Nonempty
      · obtain ⟨ω', hω'⟩ := hne
        have hh : ∀ r : Fin e, m (h₁ r) = h₂ r :=
          hhit_of_fib m ⟨ω', (Finset.mem_filter.mp hω').1, (Finset.mem_filter.mp hω').2⟩
        rw [Finset.sum_congr (g := fun _ ↦ ((A : ℝ) * (#(compatiblePairings d σ₀ E) : ℝ) /
            quenchedProfileProb d n q (vCount, E)) * quenchedColoringPMF d n q (m, σ₀)) rfl
            fun ω hω ↦ by
              rw [liftedProfileDensity_eq_pmf hm₀ hdiag ω, (Finset.mem_filter.mp hω).2],
          Finset.sum_const, nsmul_eq_mul, show I_hit m = 1 by simp [I_hit, hh], mul_one]
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by positivity)
          (quenchedColoringPMF_nonneg d n q (m, σ₀)))
        exact_mod_cast (hfib_bd m).2
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
        have : 0 ≤ I_hit m := by dsimp only [I_hit]; split_ifs <;> positivity
        exact mul_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity)
          (mul_nonneg (by positivity) (mul_nonneg (quenchedColoringPMF_nonneg d n q (m, σ₀)) this))
    calc _ ≤ (#(restrictionEvent S) : ℝ)⁻¹ * ∑ m ∈ compatiblePairings d σ₀ E,
              (∏ p ∈ strictUpperPairs q, (((E p.1 p.2 - #(T p.1 p.2))! : ℕ) : ℝ)) *
                (((A : ℝ) * (#(compatiblePairings d σ₀ E) : ℝ) /
                  quenchedProfileProb d n q (vCount, E)) *
                  (quenchedColoringPMF d n q (m, σ₀) * I_hit m)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
      _ = _ := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
  have hcomb_ratio := step2_comb_ratio_le hd hn hfeas hdiag hc₀ hE_lo S hS
    (fun a b ↦ #(T a b)) e hsum_Te hT_le
  have hhit_le := step2_hit_avg_le hd hn hS_even σ₀ E hc₀ hv_lo hSC_ne h₁ h₂ hinj_h
  have hsc_pos : 0 < simpleColorableProb d n q := by
    rw [simpleColorableProb_eq_div]
    exact div_pos (Nat.cast_pos.mpr hSC_ne.card_pos) (Nat.cast_pos.mpr (by
      rw [card_pairingFinset_regHalfEdge hS_even]; exact Nat.doubleFactorial_pos _))
  have hI_nn : 0 ≤ (A : ℝ) * ∑ m ∈ compatiblePairings d σ₀ E,
      quenchedColoringPMF d n q (m, σ₀) * I_hit m :=
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun m _ ↦
      mul_nonneg (quenchedColoringPMF_nonneg d n q (m, σ₀))
        (by dsimp only [I_hit]; split_ifs <;> positivity))
  calc (#(restrictionEvent S) : ℝ)⁻¹ * ∑ ω ∈ restrictionEvent S, liftedProfileDensity σ₀ m₀ ω
      ≤ ((#(compatiblePairings d σ₀ E) : ℝ) *
          (∏ p ∈ strictUpperPairs q, (((E p.1 p.2 - #(T p.1 p.2))! : ℕ) : ℝ)) /
            (#(restrictionEvent S) : ℝ)) *
          (quenchedProfileProb d n q (vCount, E))⁻¹ *
          ((A : ℝ) * ∑ m ∈ compatiblePairings d σ₀ E,
            quenchedColoringPMF d n q (m, σ₀) * I_hit m) := hsum_R
    _ ≤ ((Real.exp 1 / c₀) ^ (k - e) * (((d * n : ℕ) : ℝ)) ^ e) *
          (quenchedProfileProb d n q (vCount, E))⁻¹ *
          ((Real.exp 1 / c₀) ^ (2 * e) *
            ((simpleColorableProb d n q)⁻¹ * (2 * Real.exp 1 / ((d * n : ℕ) : ℝ)) ^ e)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hcomb_ratio (by positivity)) hhit_le hI_nn
          (by positivity)
    _ = (quenchedProfileProb d n q (vCount, E) * simpleColorableProb d n q)⁻¹ *
          ((Real.exp 1 / c₀) ^ k * (2 * Real.exp 1 ^ 2 / c₀) ^ e) := by
        have hek : e ≤ k := by omega
        have h1 : (Real.exp 1 / c₀) ^ (2 * e) =
            (Real.exp 1 / c₀) ^ e * (Real.exp 1 / c₀) ^ e := by rw [two_mul, pow_add]
        have h2 : (((d * n : ℕ) : ℝ)) ^ e * (2 * Real.exp 1 / ((d * n : ℕ) : ℝ)) ^ e =
            (2 * Real.exp 1) ^ e := by rw [← mul_pow]; congr 1; field_simp [hSpos.ne']
        have h3 : (Real.exp 1 / c₀) ^ (k - e) * (Real.exp 1 / c₀) ^ e =
            (Real.exp 1 / c₀) ^ k := by rw [← pow_add, Nat.sub_add_cancel hek]
        have h4 : (Real.exp 1 / c₀) ^ e * (2 * Real.exp 1) ^ e =
            (2 * Real.exp 1 ^ 2 / c₀) ^ e := by rw [← mul_pow]; congr 1; ring
        rw [h1, mul_inv]
        calc ((Real.exp 1 / c₀) ^ (k - e) * (((d * n : ℕ) : ℝ)) ^ e) *
                (quenchedProfileProb d n q (vCount, E))⁻¹ *
                ((Real.exp 1 / c₀) ^ e * (Real.exp 1 / c₀) ^ e *
                  ((simpleColorableProb d n q)⁻¹ * (2 * Real.exp 1 / ((d * n : ℕ) : ℝ)) ^ e))
            = ((quenchedProfileProb d n q (vCount, E))⁻¹ * (simpleColorableProb d n q)⁻¹) *
                (((Real.exp 1 / c₀) ^ (k - e) * (Real.exp 1 / c₀) ^ e) *
                  ((Real.exp 1 / c₀) ^ e *
                    ((((d * n : ℕ) : ℝ)) ^ e * (2 * Real.exp 1 / ((d * n : ℕ) : ℝ)) ^ e))) := by
              ring
          _ = _ := by rw [h2, h3, h4]
    _ ≤ (quenchedProfileProb d n q (vCount, E) * simpleColorableProb d n q)⁻¹ *
          (2 * Real.exp 3 / c₀ ^ 2) ^ k := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hbase1 : 1 ≤ 2 * Real.exp 1 ^ 2 / c₀ := by
          have hexp1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          rw [one_le_div hc₀]; nlinarith
        have hle_e : (2 * Real.exp 1 ^ 2 / c₀) ^ e ≤ (2 * Real.exp 1 ^ 2 / c₀) ^ k :=
          pow_le_pow_right₀ hbase1 (by omega)
        calc (Real.exp 1 / c₀) ^ k * (2 * Real.exp 1 ^ 2 / c₀) ^ e
            ≤ (Real.exp 1 / c₀) ^ k * (2 * Real.exp 1 ^ 2 / c₀) ^ k :=
              mul_le_mul_of_nonneg_left hle_e (by positivity)
          _ = (2 * Real.exp 3 / c₀ ^ 2) ^ k := by
              rw [← mul_pow]; congr 1
              rw [show Real.exp (3 : ℝ) = Real.exp 1 ^ 3 by
                rw [← Real.exp_nat_mul]; norm_num]; ring



/-- The finite set of retained balanced, non-negligible color profiles for Step 2--3. -/
@[expose] noncomputable def retainedProfilesFinset (d n q : ℕ) :
    Finset ((Fin q → ℕ) × (Fin q → Fin q → ℕ)) :=
  (properProfilesFinset d n q).filter fun τ ↦
    (∀ a, (1 : ℝ) / (2 * (q : ℝ) ^ 2) * (n : ℝ) ≤ (τ.1 a : ℝ)) ∧
    (∀ a b, a ≠ b → (1 : ℝ) / (2 * (q : ℝ) ^ 2) * ((d * n : ℕ) : ℝ) ≤ (τ.2 a b : ℝ)) ∧
    ((n : ℝ) ^ (-((q + q * q + 2 : ℕ) : ℤ)) ≤ quenchedProfileProb d n q τ)

/-- Discarded color profiles have vanishing quenched probability along `admissibleFilter d`. -/
theorem retainedProfiles_compl_tendsto_zero {d q : ℕ} (hd : 3 ≤ d) (hq : 3 ≤ q)
    (hcol : IsColorableWHP d q) (hrs : IsReplicaSymmetric (pottsKernel d q) d 0) :
    Tendsto (fun n : ℕ ↦ ∑ τ ∈ properProfilesFinset d n q \ retainedProfilesFinset d n q,
        quenchedProfileProb d n q τ)
      (admissibleFilter d) (𝓝 0) := by
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  let δ₀ : ℝ := 1 / (2 * (q : ℝ) ^ 2)
  have hδ₀ : 0 < δ₀ := by positivity
  let K₀ : ℕ := q + q * q + 2
  have hnn (n : ℕ) : 0 ≤ ∑ τ ∈ properProfilesFinset d n q \ retainedProfilesFinset d n q,
      quenchedProfileProb d n q τ :=
    Finset.sum_nonneg fun τ _ ↦ Finset.sum_nonneg fun p _ ↦ quenchedColoringPMF_nonneg d n q p
  have hub : ∀ᶠ n : ℕ in admissibleFilter d,
      ∑ τ ∈ properProfilesFinset d n q \ retainedProfilesFinset d n q,
        quenchedProfileProb d n q τ ≤
      (quenchedColoringMeasure d n q).real
        {p | (∃ a : Fin q, |(vertexSpinCount p.2 a : ℝ) / (n : ℝ) - 1 / (q : ℝ)| ≥ δ₀) ∨
          (∃ a b : Fin q, a ≠ b ∧
            |edgeColorFreq p.1 p.2 a b - 1 / ((q : ℝ) * ((q : ℝ) - 1))| ≥ δ₀)} +
        (((d : ℝ) + 1) ^ (q + q * q)) / (n : ℝ) ^ 2 := by
    filter_upwards [Filter.Eventually.filter_mono inf_le_left (Filter.eventually_ge_atTop 1)]
      with n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hS_pos : (0 : ℝ) < ((d * n : ℕ) : ℝ) := Nat.cast_pos.mpr (by nlinarith)
    classical
    let badEdge : Set (RegPairing d n × (Fin n → Fin q)) :=
      {p | (∃ a : Fin q, |(vertexSpinCount p.2 a : ℝ) / (n : ℝ) - 1 / (q : ℝ)| ≥ δ₀) ∨
        (∃ a b : Fin q, a ≠ b ∧
          |edgeColorFreq p.1 p.2 a b - 1 / ((q : ℝ) * ((q : ℝ) - 1))| ≥ δ₀)}
    let S₁ := (properProfilesFinset d n q).filter fun τ ↦
      ¬ ((∀ a, δ₀ * (n : ℝ) ≤ (τ.1 a : ℝ)) ∧
         (∀ a b, a ≠ b → δ₀ * ((d * n : ℕ) : ℝ) ≤ (τ.2 a b : ℝ)))
    let S₂ := (properProfilesFinset d n q).filter fun τ ↦
      quenchedProfileProb d n q τ < (n : ℝ) ^ (-(K₀ : ℤ))
    have hsub : properProfilesFinset d n q \ retainedProfilesFinset d n q ⊆ S₁ ∪ S₂ := fun τ hτ ↦ by
      rw [Finset.mem_sdiff, retainedProfilesFinset, Finset.mem_filter, not_and] at hτ
      simp only [Finset.mem_union, S₁, S₂, Finset.mem_filter]
      by_cases h1 : (∀ a, δ₀ * (n : ℝ) ≤ (τ.1 a : ℝ)) ∧
          (∀ a b, a ≠ b → δ₀ * ((d * n : ℕ) : ℝ) ≤ (τ.2 a b : ℝ))
      · right; refine ⟨hτ.1, lt_of_not_ge fun hge ↦ hτ.2 hτ.1 ⟨h1.1, h1.2, hge⟩⟩
      · left; exact ⟨hτ.1, h1⟩
    have hsum_S₁ : ∑ τ ∈ S₁, quenchedProfileProb d n q τ ≤
        (quenchedColoringMeasure d n q).real badEdge := by
      rw [quenchedColoringMeasure_real]
      have hbiU : ∑ τ ∈ S₁, quenchedProfileProb d n q τ =
          ∑ p ∈ S₁.biUnion (fun τ ↦ (properPairingColoringsFinset d n q).filter
            fun p ↦ spinProfile p.2 p.1 = τ), quenchedColoringPMF d n q p := by
        simp_rw [quenchedProfileProb]
        rw [Finset.sum_biUnion]
        intro τ₁ _ τ₂ _ hne
        exact Finset.disjoint_left.mpr fun p h1 h2 ↦
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [hbiU]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_)
        fun p _ _ ↦ quenchedColoringPMF_nonneg d n q p
      obtain ⟨τ, hτ, hpτ⟩ := Finset.mem_biUnion.mp hp
      have hsp := (Finset.mem_filter.mp hpτ).2
      have hnot := (Finset.mem_filter.mp hτ).2
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      rw [not_and_or] at hnot
      rcases hnot with h1 | h2
      · push Not at h1; obtain ⟨a, ha⟩ := h1
        left; refine ⟨a, ?_⟩
        rw [← congrFun (Prod.mk.inj hsp).1 a] at ha
        have h1' : (vertexSpinCount p.2 a : ℝ) / (n : ℝ) < δ₀ := (div_lt_iff₀ hn_pos).mpr ha
        have hqq : 2 * δ₀ ≤ 1 / (q : ℝ) := by dsimp only [δ₀]; field_simp; nlinarith
        rw [ge_iff_le]; exact le_trans (by linarith) (neg_le_abs _)
      · push Not at h2; obtain ⟨a, b, hab, hlt⟩ := h2
        right; refine ⟨a, b, hab, ?_⟩
        rw [← congrFun (congrFun (Prod.mk.inj hsp).2 a) b] at hlt
        have h1' : edgeColorFreq p.1 p.2 a b < δ₀ := by
          rw [edgeColorFreq]; exact (div_lt_iff₀ hS_pos).mpr hlt
        have hqq : 2 * δ₀ ≤ 1 / ((q : ℝ) * ((q : ℝ) - 1)) := by
          dsimp only [δ₀]; rw [show 2 * (1 / (2 * (q : ℝ) ^ 2)) = 1 / ((q : ℝ) ^ 2) by ring]
          exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
        rw [ge_iff_le]; exact le_trans (by linarith) (neg_le_abs _)
    have hsum_S₂ : ∑ τ ∈ S₂, quenchedProfileProb d n q τ ≤
        (((d : ℝ) + 1) ^ (q + q * q)) / (n : ℝ) ^ 2 := by
      have hcard : (#S₂ : ℝ) ≤ (((d : ℝ) + 1) * (n : ℝ)) ^ (q + q * q) := by
        have h1 : #S₂ ≤ (n + 1) ^ q * (d * n + 1) ^ (q * q) :=
          (Finset.card_filter_le _ _).trans (card_properProfilesFinset_le d n q)
        have h2 : (n + 1) ^ q * (d * n + 1) ^ (q * q) ≤ ((d + 1) * n) ^ (q + q * q) := by
          rw [pow_add]
          exact Nat.mul_le_mul (Nat.pow_le_pow_left (by nlinarith) q)
            (Nat.pow_le_pow_left (by nlinarith) (q * q))
        exact_mod_cast h1.trans h2
      calc ∑ τ ∈ S₂, quenchedProfileProb d n q τ
          ≤ ∑ _τ ∈ S₂, (n : ℝ) ^ (-(K₀ : ℤ)) :=
            Finset.sum_le_sum fun τ hτ ↦ (Finset.mem_filter.mp hτ).2.le
        _ = (#S₂ : ℝ) * (n : ℝ) ^ (-(K₀ : ℤ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (((d : ℝ) + 1) * (n : ℝ)) ^ (q + q * q) * (n : ℝ) ^ (-(K₀ : ℤ)) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = (((d : ℝ) + 1) ^ (q + q * q)) / (n : ℝ) ^ 2 := by
            dsimp only [K₀]
            rw [mul_pow, zpow_neg, zpow_natCast, pow_add (n : ℝ) (q + q * q) 2]
            field_simp [hn_pos.ne']
    have hunion : ∑ τ ∈ S₁ ∪ S₂, quenchedProfileProb d n q τ ≤
        (∑ τ ∈ S₁, quenchedProfileProb d n q τ) + ∑ τ ∈ S₂, quenchedProfileProb d n q τ := by
      have h1 := Finset.sum_union_inter (s₁ := S₁) (s₂ := S₂) (f := quenchedProfileProb d n q)
      have h2 : 0 ≤ ∑ τ ∈ S₁ ∩ S₂, quenchedProfileProb d n q τ :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ quenchedColoringPMF_nonneg d n q _
      linarith
    calc ∑ τ ∈ properProfilesFinset d n q \ retainedProfilesFinset d n q,
            quenchedProfileProb d n q τ
        ≤ ∑ τ ∈ S₁ ∪ S₂, quenchedProfileProb d n q τ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ quenchedColoringPMF_nonneg d n q _
      _ ≤ (∑ τ ∈ S₁, quenchedProfileProb d n q τ) + ∑ τ ∈ S₂, quenchedProfileProb d n q τ := hunion
      _ ≤ _ := add_le_add hsum_S₁ hsum_S₂
  have ht2 : Tendsto (fun n : ℕ ↦ (((d : ℝ) + 1) ^ (q + q * q)) / (n : ℝ) ^ 2)
      (admissibleFilter d) (𝓝 0) :=
    (tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)).mono_left
      inf_le_left
  exact squeeze_zero' (Eventually.of_forall hnn) hub
    (by simpa using (hard_coloring_edge_type hd hq hcol hrs δ₀ hδ₀).add ht2)

private lemma step3_rhs_eq {d n q : ℕ} (σ₀ : Fin n → Fin q) (E : Fin q → Fin q → ℕ)
    (hdiag : ∀ a, E a a = 0) :
    let vCount := vertexSpinCount σ₀
    let A := #(Finset.univ.filter fun σ : Fin n → Fin q ↦ vertexSpinCount σ = vCount)
    let g : RegPairing d n × (Fin n → Fin q) → ℝ :=
      fun p ↦ Real.sqrt (coloringLikelihoodRatio d n q p)
    let swSum (m : RegPairing d n) (σ : Fin n → Fin q) : ℝ :=
      ∑ qp ∈ distinctHalfEdgePairs d n, (g (colorSwitchStep m σ qp.1 qp.2, σ) - g (m, σ)) ^ 2
    ∑ p ∈ (properPairingColoringsFinset d n q).filter
        (fun p ↦ spinProfile p.2 p.1 = (vCount, E)),
        plantedColoringPairingPMF d n q p * (#(distinctHalfEdgePairs d n) : ℝ)⁻¹ *
          swSum p.1 p.2 =
      ((A : ℝ) / (#(properPairingColoringsFinset d n q) : ℝ)) *
        (#(distinctHalfEdgePairs d n) : ℝ)⁻¹ *
        ∑ m ∈ compatiblePairings d σ₀ E, swSum m σ₀ := by
  intro vCount A g swSum
  have hsw_inv (π : Equiv.Perm (Fin n)) (m : RegPairing d n) (σ : Fin n → Fin q) :
      swSum (actPairing π m) (actColoring π σ) = swSum m σ := by
    refine Finset.sum_bij
      (fun qp _ ↦ ((coloringLiftVertexPerm π).symm qp.1, (coloringLiftVertexPerm π).symm qp.2))
      (fun qp hqp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦
        (Finset.mem_filter.mp hqp).2 ((coloringLiftVertexPerm π).symm.injective h)⟩)
      (fun _ _ _ _ h ↦ Prod.ext ((coloringLiftVertexPerm π).symm.injective (Prod.mk.inj h).1)
        ((coloringLiftVertexPerm π).symm.injective (Prod.mk.inj h).2))
      (fun qp hqp ↦ ⟨(coloringLiftVertexPerm π qp.1, coloringLiftVertexPerm π qp.2),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦
          (Finset.mem_filter.mp hqp).2 ((coloringLiftVertexPerm π).injective h)⟩,
        Prod.ext ((coloringLiftVertexPerm π).symm_apply_apply _)
          ((coloringLiftVertexPerm π).symm_apply_apply _)⟩)
      fun qp _ ↦ ?_
    have hsw_act : switchPairing (actPairing π m) qp.1 qp.2 =
        actPairing π (switchPairing m ((coloringLiftVertexPerm π).symm qp.1)
          ((coloringLiftVertexPerm π).symm qp.2)) := Equiv.ext fun h ↦ by
      simp only [switchPairing, actPairing, Equiv.permCongr_apply, Equiv.symm_swap]
      have hswap (u : RegHalfEdge d n) :
          (coloringLiftVertexPerm π).symm (Equiv.swap qp.1 qp.2 u) =
            Equiv.swap ((coloringLiftVertexPerm π).symm qp.1) ((coloringLiftVertexPerm π).symm qp.2)
              ((coloringLiftVertexPerm π).symm u) := by
        simp only [Equiv.swap_apply_def, (coloringLiftVertexPerm π).symm.injective.eq_iff]
        split_ifs <;> rfl
      have hswap2 (u : RegHalfEdge d n) :
          Equiv.swap qp.1 qp.2 (coloringLiftVertexPerm π u) =
            coloringLiftVertexPerm π (Equiv.swap ((coloringLiftVertexPerm π).symm qp.1)
              ((coloringLiftVertexPerm π).symm qp.2) u) := by
        apply (coloringLiftVertexPerm π).symm.injective
        rw [Equiv.symm_apply_apply, hswap, Equiv.symm_apply_apply]
      rw [hswap, hswap2]
    have hstep_act : colorSwitchStep (actPairing π m) (actColoring π σ) qp.1 qp.2 =
        actPairing π (colorSwitchStep m σ ((coloringLiftVertexPerm π).symm qp.1)
          ((coloringLiftVertexPerm π).symm qp.2)) := by
      simp only [colorSwitchStep, hsw_act, actPairing_isProper]
      split_ifs <;> rfl
    have hlr_act (m' : RegPairing d n) (σ' : Fin n → Fin q) :
        coloringLikelihoodRatio d n q (actPairing π m', actColoring π σ') =
          coloringLikelihoodRatio d n q (m', σ') := by
      simp only [coloringLikelihoodRatio, actPairing_mem_simpleColorable, actPairing_coloringCount]
    rw [hstep_act]; dsimp only [g]; rw [hlr_act, hlr_act]
  have hfib_eq : (properPairingColoringsFinset d n q).filter
        (fun p ↦ spinProfile p.2 p.1 = (vCount, E)) =
      (Finset.univ.filter fun σ : Fin n → Fin q ↦ vertexSpinCount σ = vCount).biUnion
        fun σ ↦ (compatiblePairings d σ E).image fun m ↦ (m, σ) := by
    ext ⟨m, σ⟩
    simp only [Finset.mem_filter, properPairingColoringsFinset, Finset.mem_product,
      Finset.mem_univ, true_and, and_true, Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq,
      compatiblePairings, spinProfile]
    constructor
    · rintro ⟨⟨hmP, _⟩, hv, hE⟩; exact ⟨σ, hv, m, ⟨hmP, hE⟩, rfl, rfl⟩
    · rintro ⟨σ', hσ', m', ⟨hmP', hE'⟩, rfl, rfl⟩
      refine ⟨⟨hmP', fun h heq ↦ ?_⟩, hσ', hE'⟩
      have h0 : halfEdgeEdgeCount (fun u ↦ σ' u.1) m' (σ' h.1) (σ' h.1) = 0 :=
        (congrFun (congrFun hE' (σ' h.1)) (σ' h.1)).trans (hdiag _)
      exact (Finset.card_pos.mpr ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl,
        heq.symm⟩⟩).ne' h0
  have hdisj : Set.PairwiseDisjoint
      (↑(Finset.univ.filter fun σ : Fin n → Fin q ↦ vertexSpinCount σ = vCount) :
        Set (Fin n → Fin q))
      (fun σ ↦ (compatiblePairings d σ E).image fun m ↦ (m, σ)) := fun σ₁ _ σ₂ _ hne ↦
    Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      obtain ⟨_, _, h1'⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
      exact hne ((Prod.mk.inj h1').2.trans (Prod.mk.inj h2').2.symm)
  rw [hfib_eq, Finset.sum_biUnion hdisj]
  have hper_σ (σ : Fin n → Fin q) (hσ : vertexSpinCount σ = vCount) :
      ∑ p ∈ (compatiblePairings d σ E).image (fun m ↦ (m, σ)),
        plantedColoringPairingPMF d n q p * (#(distinctHalfEdgePairs d n) : ℝ)⁻¹ * swSum p.1 p.2 =
      (1 / (#(properPairingColoringsFinset d n q) : ℝ)) *
        (#(distinctHalfEdgePairs d n) : ℝ)⁻¹ *
        ∑ m ∈ compatiblePairings d σ₀ E, swSum m σ₀ := by
    rw [Finset.sum_image fun _ _ _ _ h ↦ (Prod.mk.inj h).1]
    have hpmf (m : RegPairing d n) (hm : m ∈ compatiblePairings d σ E) :
        plantedColoringPairingPMF d n q (m, σ) =
          1 / (#(properPairingColoringsFinset d n q) : ℝ) := by
      have hm' := Finset.mem_filter.mp hm
      have hmem : (m, σ) ∈ properPairingColoringsFinset d n q :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm'.1, Finset.mem_univ _⟩, fun h heq ↦ by
          have h0 : halfEdgeEdgeCount (fun u ↦ σ u.1) m (σ h.1) (σ h.1) = 0 :=
            (congrFun (congrFun hm'.2 (σ h.1)) (σ h.1)).trans (hdiag _)
          exact (Finset.card_pos.mpr ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl,
            heq.symm⟩⟩).ne' h0⟩
      simp only [plantedColoringPairingPMF, hmem, ↓reduceIte]
    rw [Finset.sum_congr rfl fun m hm ↦ by rw [hpmf m hm], ← Finset.mul_sum]
    congr 1; obtain ⟨π, rfl⟩ := exists_perm_actColoring hσ
    refine Finset.sum_bij (fun m _ ↦ actPairing π.symm m) (fun m hm ↦ ?_)
      (fun m₁ _ m₂ _ h ↦ by
        have := congrArg (actPairing π) h
        rwa [actPairing_actPairing_symm, actPairing_actPairing_symm] at this)
      (fun m hm ↦ ⟨actPairing π m, ?_, actPairing_symm_actPairing π m⟩)
      (fun m _ ↦ by
        rw [← hsw_inv π.symm m (actColoring π σ₀), actColoring_symm_actColoring])
    · rw [compatiblePairings, Finset.mem_filter, SimpleGraph.mem_pairingFinset] at hm ⊢
      have hsp := congrArg Prod.snd (actPairing_spinProfile π.symm m (actColoring π σ₀))
      rw [actColoring_symm_actColoring] at hsp
      exact ⟨(SimpleGraph.isPairing_permCongr_iff _ _).mpr hm.1, hsp.trans hm.2⟩
    · rw [compatiblePairings, Finset.mem_filter, SimpleGraph.mem_pairingFinset] at hm ⊢
      exact ⟨(SimpleGraph.isPairing_permCongr_iff _ _).mpr hm.1,
        (congrArg Prod.snd (actPairing_spinProfile π m σ₀)).trans hm.2⟩
  rw [Finset.sum_congr rfl fun σ hσ ↦ hper_σ σ (Finset.mem_filter.mp hσ).2, Finset.sum_const,
    nsmul_eq_mul]; ring

/-- **Step 3 per-profile Dirichlet cancellation**: for a retained profile `τ` with witness
`(m₀, σ₀)`, `P_col(τ) * ℰ_{U_τ}(√f_τ)` cancels `P_col(τ)` identically and is dominated by
`(2 / c₀²) *` the `τ`-fiber contribution to `plantedDirichletForm d n q (√f)`. -/
theorem step3_profile_dirichlet_le {d n q : ℕ} {σ₀ : Fin n → Fin q} {E : Fin q → Fin q → ℕ}
    {m₀ : RegPairing d n} (hm₀ : m₀ ∈ compatiblePairings d σ₀ E)
    (hfeas : IsFeasibleProfile n d q (vertexSpinCount σ₀) E) (hdiag : ∀ a, E a a = 0)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hv_lo : ∀ a, c₀ * (n : ℝ) ≤ (vertexSpinCount σ₀ a : ℝ))
    (hc₀dn : 2 ≤ c₀ * ((d * n : ℕ) : ℝ))
    (hPpos : 0 < quenchedProfileProb d n q (vertexSpinCount σ₀, E)) :
    let vCount := vertexSpinCount σ₀
    let N : Fin q → ℕ := fun a ↦ d * vCount a
    let g : RegPairing d n × (Fin n → Fin q) → ℝ :=
      fun p ↦ Real.sqrt (coloringLikelihoodRatio d n q p)
    quenchedProfileProb d n q (vCount, E) *
        prodPermDirichlet N (fun ω ↦ Real.sqrt (liftedProfileDensity σ₀ m₀ ω)) ≤
      (2 / c₀ ^ 2) * ((1 / 2 : ℝ) *
        ∑ p ∈ (properPairingColoringsFinset d n q).filter
            (fun p ↦ spinProfile p.2 p.1 = (vCount, E)),
          plantedColoringPairingPMF d n q p * (#(distinctHalfEdgePairs d n) : ℝ)⁻¹ *
            ∑ qp ∈ distinctHalfEdgePairs d n,
              (g (colorSwitchStep p.1 p.2 qp.1 qp.2, p.2) - g p) ^ 2) := by
  intro vCount N g
  let F := ∏ p ∈ strictUpperPairs q, (E p.1 p.2)!
  have hQnn : 0 ≤ plantedProfileProb d n q (vCount, E) :=
    Finset.sum_nonneg fun p _ ↦ plantedColoringPairingPMF_nonneg d n q p
  have hsp₀ : spinProfile σ₀ m₀ = (vCount, E) := Prod.ext rfl (Finset.mem_filter.mp hm₀).2
  have hsq_eq (ω₁ ω₂ : ProdPerm N) :
      (Real.sqrt (liftedProfileDensity σ₀ m₀ ω₁) - Real.sqrt (liftedProfileDensity σ₀ m₀ ω₂)) ^ 2 =
        (plantedProfileProb d n q (vCount, E) / quenchedProfileProb d n q (vCount, E)) *
          (g (liftPairing σ₀ m₀ ω₁, σ₀) - g (liftPairing σ₀ m₀ ω₂, σ₀)) ^ 2 := by
    rw [liftedProfileDensity, liftedProfileDensity, hsp₀, Real.sqrt_mul (div_nonneg hQnn hPpos.le),
      Real.sqrt_mul (div_nonneg hQnn hPpos.le), ← mul_sub, mul_pow,
      Real.sq_sqrt (div_nonneg hQnn hPpos.le)]
  have hN_ge (a : Fin q) : c₀ * ((d * n : ℕ) : ℝ) ≤ (N a : ℝ) := by
    have : (d : ℝ) * (c₀ * (n : ℝ)) ≤ (d : ℝ) * (vCount a : ℝ) :=
      mul_le_mul_of_nonneg_left (hv_lo a) (Nat.cast_nonneg d)
    rw [Nat.cast_mul]; dsimp only [N]; rw [Nat.cast_mul]; linarith
  have hden_le (a : Fin q) : ((N a : ℝ) * ((N a : ℝ) - 1))⁻¹ ≤
      (2 / c₀ ^ 2) * (#(distinctHalfEdgePairs d n) : ℝ)⁻¹ := by
    have hNa2 : 2 ≤ (N a : ℝ) := hc₀dn.trans (hN_ge a)
    have hNa1 : (c₀ / 2) * ((d * n : ℕ) : ℝ) ≤ (N a : ℝ) - 1 := by linarith [hN_ge a]
    have hdn_card : (#(distinctHalfEdgePairs d n) : ℝ) =
        ((d * n : ℕ) : ℝ) * (((d * n : ℕ) : ℝ) - 1) := by
      have h1 := card_distinctHalfEdgePairs d n
      have hdn1 : 1 ≤ d * n := by
        have : (0 : ℝ) < ((d * n : ℕ) : ℝ) := by nlinarith
        exact Nat.cast_pos.mp this
      rw [h1, Nat.cast_mul, Nat.cast_sub hdn1, Nat.cast_one]
    have hdn1_le : ((d * n : ℕ) : ℝ) - 1 ≤ ((d * n : ℕ) : ℝ) := by linarith
    have hdn_pos : (0 : ℝ) < ((d * n : ℕ) : ℝ) := by nlinarith
    have hdn1_pos : (0 : ℝ) < ((d * n : ℕ) : ℝ) - 1 := by
      have : (2 : ℝ) ≤ ((d * n : ℕ) : ℝ) := by
        have : c₀ ≤ 1 := by
          have hv_le : (vCount a : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
          have hn_pos : (0 : ℝ) < (n : ℝ) := by
            have hdn' : (0 : ℝ) < (d : ℝ) * (n : ℝ) := by simpa [Nat.cast_mul] using hdn_pos
            exact pos_of_mul_pos_right hdn' (Nat.cast_nonneg d)
          nlinarith [hv_lo a]
        nlinarith
      linarith
    rw [hdn_card, show (2 / c₀ ^ 2) * (((d * n : ℕ) : ℝ) * (((d * n : ℕ) : ℝ) - 1))⁻¹ =
        ((c₀ ^ 2 / 2) * (((d * n : ℕ) : ℝ) * (((d * n : ℕ) : ℝ) - 1)))⁻¹ by
      field_simp [hc₀.ne', hdn_pos.ne', hdn1_pos.ne']]
    refine inv_anti₀ (by positivity) ?_
    have hprod := mul_le_mul (hN_ge a) (hNa1.trans' (mul_le_mul_of_nonneg_left hdn1_le
      (by positivity))) (by positivity) (by positivity)
    linarith [show c₀ * ((d * n : ℕ) : ℝ) * ((c₀ / 2) * (((d * n : ℕ) : ℝ) - 1)) =
      c₀ ^ 2 / 2 * (((d * n : ℕ) : ℝ) * (((d * n : ℕ) : ℝ) - 1)) by ring]
  let swSum (m : RegPairing d n) (σ : Fin n → Fin q) : ℝ :=
    ∑ qp ∈ distinctHalfEdgePairs d n, (g (colorSwitchStep m σ qp.1 qp.2, σ) - g (m, σ)) ^ 2
  have hinner_le (ω : ProdPerm N) :
      ∑ a : Fin q, ((N a : ℝ) * ((N a : ℝ) - 1))⁻¹ *
        ∑ x : Fin (N a), ∑ y : Fin (N a),
          (if x ≠ y then (g (liftPairing σ₀ m₀ (Function.update ω a (ω a * Equiv.swap x y)), σ₀) -
            g (liftPairing σ₀ m₀ ω, σ₀)) ^ 2 else 0) ≤
      (2 / c₀ ^ 2) * (#(distinctHalfEdgePairs d n) : ℝ)⁻¹ * swSum (liftPairing σ₀ m₀ ω) σ₀ := by
    have hper_a (a : Fin q) :
        ∑ x : Fin (N a), ∑ y : Fin (N a),
          (if x ≠ y then (g (liftPairing σ₀ m₀ (Function.update ω a (ω a * Equiv.swap x y)), σ₀) -
            g (liftPairing σ₀ m₀ ω, σ₀)) ^ 2 else 0) =
        ∑ qp ∈ (distinctHalfEdgePairs d n).filter (fun qp ↦ σ₀ qp.1.1 = a ∧ σ₀ qp.2.1 = a),
          (g (colorSwitchStep (liftPairing σ₀ m₀ ω) σ₀ qp.1 qp.2, σ₀) -
            g (liftPairing σ₀ m₀ ω, σ₀)) ^ 2 := by
      rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
      refine Finset.sum_bij (fun p _ ↦
        ((colorHalfEdgeEquiv σ₀ a (ω a p.1)).1, (colorHalfEdgeEquiv σ₀ a (ω a p.2)).1))
        (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun heq ↦
            (Finset.mem_filter.mp hp).2 ((ω a).injective ((colorHalfEdgeEquiv σ₀ a).injective
              (Subtype.ext heq)))⟩,
          (colorHalfEdgeEquiv σ₀ a (ω a p.1)).2, (colorHalfEdgeEquiv σ₀ a (ω a p.2)).2⟩)
        (fun p₁ _ p₂ _ h ↦ Prod.ext
          ((ω a).injective ((colorHalfEdgeEquiv σ₀ a).injective (Subtype.ext (Prod.mk.inj h).1)))
          ((ω a).injective ((colorHalfEdgeEquiv σ₀ a).injective (Subtype.ext (Prod.mk.inj h).2))))
        (fun qp hqp ↦ by
          have h1 := (Finset.mem_filter.mp hqp).2
          have hne := (Finset.mem_filter.mp (Finset.mem_filter.mp hqp).1).2
          refine ⟨((ω a).symm ((colorHalfEdgeEquiv σ₀ a).symm ⟨qp.1, h1.1⟩),
            (ω a).symm ((colorHalfEdgeEquiv σ₀ a).symm ⟨qp.2, h1.2⟩)),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun heq ↦ hne (by
              have := congrArg (fun z ↦ (colorHalfEdgeEquiv σ₀ a (ω a z)).1) heq
              simpa using this)⟩,
            Prod.ext (by simp) (by simp)⟩)
        (fun p _ ↦ by
          rw [liftPairing_update_swap]
          have hmP := SimpleGraph.mem_pairingFinset.mp (Finset.mem_filter.mp
            (liftPairing_mem hm₀ ω)).1
          have hcol_eq : σ₀ (colorHalfEdgeEquiv σ₀ a (ω a p.1)).1.1 =
              σ₀ (colorHalfEdgeEquiv σ₀ a (ω a p.2)).1.1 :=
            ((colorHalfEdgeEquiv σ₀ a (ω a p.1)).2).trans
              ((colorHalfEdgeEquiv σ₀ a (ω a p.2)).2).symm
          have hprop_m : IsProperPairingColoring (liftPairing σ₀ m₀ ω) σ₀ := fun h heq ↦ by
            have h0 : halfEdgeEdgeCount (fun u ↦ σ₀ u.1) (liftPairing σ₀ m₀ ω) (σ₀ h.1) (σ₀ h.1)
                = 0 := (congrFun (congrFun (Finset.mem_filter.mp
                  (liftPairing_mem hm₀ ω)).2 (σ₀ h.1)) (σ₀ h.1)).trans (hdiag _)
            exact (Finset.card_pos.mpr ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl,
              heq.symm⟩⟩).ne' h0
          have hsw_prop := (isProperPairingColoring_switchPairing_iff_of_same_color hmP
            hcol_eq).mpr hprop_m
          simp only [colorSwitchStep, hsw_prop, ↓reduceIte])
    calc _ ≤ ∑ a : Fin q, ((2 / c₀ ^ 2) * (#(distinctHalfEdgePairs d n) : ℝ)⁻¹) *
              ∑ qp ∈ (distinctHalfEdgePairs d n).filter (fun qp ↦ σ₀ qp.1.1 = a ∧ σ₀ qp.2.1 = a),
                (g (colorSwitchStep (liftPairing σ₀ m₀ ω) σ₀ qp.1 qp.2, σ₀) -
                  g (liftPairing σ₀ m₀ ω, σ₀)) ^ 2 :=
          Finset.sum_le_sum fun a _ ↦ by
            rw [hper_a a]; exact mul_le_mul_of_nonneg_right (hden_le a)
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ = (2 / c₀ ^ 2) * (#(distinctHalfEdgePairs d n) : ℝ)⁻¹ *
            ∑ qp ∈ Finset.univ.biUnion (fun a : Fin q ↦ (distinctHalfEdgePairs d n).filter
              fun qp ↦ σ₀ qp.1.1 = a ∧ σ₀ qp.2.1 = a),
              (g (colorSwitchStep (liftPairing σ₀ m₀ ω) σ₀ qp.1 qp.2, σ₀) -
                g (liftPairing σ₀ m₀ ω, σ₀)) ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_biUnion]
          intro a₁ _ a₂ _ hne
          exact Finset.disjoint_left.mpr fun qp h1 h2 ↦
            hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _)
          fun _ _ _ ↦ sq_nonneg _) (by positivity)
  have hcardP : Fintype.card (ProdPerm N) = #(compatiblePairings d σ₀ E) * F := by
    rw [Fintype.card_pi]
    have h1 : (∏ a : Fin q, Fintype.card (Equiv.Perm (Fin (N a)))) = ∏ a : Fin q, (N a)! :=
      Finset.prod_congr rfl fun a _ ↦ by rw [Fintype.card_perm, Fintype.card_fin]
    have hmul := card_compatiblePairings_mul d σ₀ E hfeas
    rw [show (∏ a : Fin q, (E a a)‼) = 1 from Finset.prod_eq_one fun a _ ↦ by simp [hdiag a],
      mul_one] at hmul
    exact h1.trans hmul.symm
  have hrhs_eq := step3_rhs_eq (d := d) σ₀ E hdiag
  rw [hrhs_eq, prodPermDirichlet]
  simp_rw [prodPermExpect]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hsum_step :
      quenchedProfileProb d n q (vCount, E) * ((1 / 2 : ℝ) *
        ((Fintype.card (ProdPerm N) : ℝ)⁻¹ * ∑ ω : ProdPerm N, ∑ a : Fin q,
          ((N a : ℝ) * ((N a : ℝ) - 1))⁻¹ * ∑ x : Fin (N a), ∑ y : Fin (N a),
            if x ≠ y then (Real.sqrt (liftedProfileDensity σ₀ m₀
              (Function.update ω a (ω a * Equiv.swap x y))) -
              Real.sqrt (liftedProfileDensity σ₀ m₀ ω)) ^ 2 else 0)) =
      (1 / 2 : ℝ) * plantedProfileProb d n q (vCount, E) * (Fintype.card (ProdPerm N) : ℝ)⁻¹ *
        ∑ ω : ProdPerm N, ∑ a : Fin q, ((N a : ℝ) * ((N a : ℝ) - 1))⁻¹ *
          ∑ x : Fin (N a), ∑ y : Fin (N a),
            if x ≠ y then (g (liftPairing σ₀ m₀ (Function.update ω a (ω a * Equiv.swap x y)), σ₀) -
              g (liftPairing σ₀ m₀ ω, σ₀)) ^ 2 else 0 := by
    have hrew (ω : ProdPerm N) (a : Fin q) (x y : Fin (N a)) :
        (if x ≠ y then (Real.sqrt (liftedProfileDensity σ₀ m₀
            (Function.update ω a (ω a * Equiv.swap x y))) -
            Real.sqrt (liftedProfileDensity σ₀ m₀ ω)) ^ 2 else 0) =
        (plantedProfileProb d n q (vCount, E) / quenchedProfileProb d n q (vCount, E)) *
          (if x ≠ y then (g (liftPairing σ₀ m₀ (Function.update ω a (ω a * Equiv.swap x y)), σ₀) -
            g (liftPairing σ₀ m₀ ω, σ₀)) ^ 2 else 0) := by
      split_ifs
      · exact hsq_eq _ _
      · ring
    simp_rw [hrew, ← Finset.mul_sum, mul_left_comm _ (plantedProfileProb d n q (vCount, E) / _),
      ← Finset.mul_sum]
    dsimp only [vCount]
    field_simp [hPpos.ne']
  rw [hsum_step]
  have hfib_sw : (Fintype.card (ProdPerm N) : ℝ)⁻¹ * ∑ ω : ProdPerm N,
        swSum (liftPairing σ₀ m₀ ω) σ₀ =
      (#(compatiblePairings d σ₀ E) : ℝ)⁻¹ * ∑ m ∈ compatiblePairings d σ₀ E, swSum m σ₀ := by
    rw [hcardP, Nat.cast_mul, ← Finset.sum_fiberwise_of_maps_to (g := liftPairing σ₀ m₀)
      (t := compatiblePairings d σ₀ E) (fun ω _ ↦ liftPairing_mem hm₀ ω)]
    have h1 : ∑ m ∈ compatiblePairings d σ₀ E,
          ∑ ω ∈ (Finset.univ : Finset (ProdPerm N)).filter (fun ω ↦ liftPairing σ₀ m₀ ω = m),
            swSum (liftPairing σ₀ m₀ ω) σ₀ =
        (F : ℝ) * ∑ m ∈ compatiblePairings d σ₀ E, swSum m σ₀ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.sum_congr (g := fun _ ↦ swSum m σ₀) rfl fun ω hω ↦ by
            rw [(Finset.mem_filter.mp hω).2],
          Finset.sum_const, nsmul_eq_mul, card_liftPairing_fiber hm₀ hm hfeas hdiag]
    rw [h1]
    have hF_ne : (F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ ↦
      Nat.factorial_ne_zero _)
    field_simp [hF_ne]
  calc _ ≤ (1 / 2 : ℝ) * plantedProfileProb d n q (vCount, E) * (Fintype.card (ProdPerm N) : ℝ)⁻¹ *
            ∑ ω : ProdPerm N, (2 / c₀ ^ 2) * (#(distinctHalfEdgePairs d n) : ℝ)⁻¹ *
              swSum (liftPairing σ₀ m₀ ω) σ₀ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ ↦ hinner_le ω) (by positivity)
    _ = (2 / c₀ ^ 2) * ((1 / 2 : ℝ) * plantedProfileProb d n q (vCount, E) *
          (#(distinctHalfEdgePairs d n) : ℝ)⁻¹ *
          ((Fintype.card (ProdPerm N) : ℝ)⁻¹ * ∑ ω : ProdPerm N,
            swSum (liftPairing σ₀ m₀ ω) σ₀)) := by
        rw [← Finset.mul_sum]; ring
    _ = _ := by
        rw [hfib_sw, (profile_fiber_sums hm₀ hdiag).2]
        have hN_ne : (#(compatiblePairings d σ₀ E) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨m₀, hm₀⟩).ne'
        dsimp only [swSum, g]
        field_simp [hN_ne]

end ProfileCoercivity

end Papers.arxiv_2610_40510
