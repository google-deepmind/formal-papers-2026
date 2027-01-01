module
/- Source paper attribution: Formalization of: Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold",
arXiv:2610.40510v2, https://arxiv.org/abs/2610.40510 (author-contributed under the Google CLA and
Apache-2.0). -/

public import Papers.arxiv_2610_40510.PlantedPinningCore

import Mathlib.Data.Fintype.Perm
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Partial Pairings, Planted Partial-Pairing Laws, and Independent-Pair Representation

Formalization of Definition 4.19, the partial-pairing planted law `ℚ_{n,j}`, and **Lemma E.2**
(`lem:independent-pair-representation`) of Chen–Wang–Zhang,
*Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold*
(arXiv:2610.40510v2):

1. Fixed-size partial pairings `IsPartialPairingJ`, `partialPairingFinset`, `cmPartialMeasure`,
   the planted partial-pairing law `plantedPartialMeasure` (`ℚ_{n,j}`), full-pairing planted law
   `plantedMeasure` (`ℚ_n`, Definition 4.19), profile center `profileCenter`, and bridges to
   `SpinModels.lean`.
2. Multinomial count probabilities `multinomialProb`, exact factorial formula, self-mode lower
   bound `multinomialProb_self_ge`, general mode existence, and coordinate mode-deviation bound
   `|k_a - m p_a| ≤ |ι|`.
3. **Lemma E.2 (`lem:independent-pair-representation`)**: exact independent-pair identity
   `lemma_E2_independent_pair_representation` and polynomial upper bound `lemma_E2_upper_bound`.
-/

public section

namespace Papers.arxiv_2610_40510

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators ENNReal Finset Nat ProbabilityTheory

/-! ### 1. Fixed-size partial pairings and planted measures (Definition 4.19) -/

section PartialPairingsAndPlantedLaw

/-- `g` is a partial pairing with `j` paired edges (`2 * j` matched half-edges). -/
@[expose] def IsPartialPairingJ {α : Type*} [Fintype α] [DecidableEq α]
    (g : Equiv.Perm α) (j : ℕ) : Prop :=
  IsPartialPairing g ∧ #(Finset.univ.filter fun x : α => g x ≠ x) = 2 * j

instance instDecidableIsPartialPairingJ {α : Type*} [Fintype α] [DecidableEq α]
    (g : Equiv.Perm α) (j : ℕ) : Decidable (IsPartialPairingJ g j) :=
  inferInstanceAs (Decidable (IsPartialPairing g ∧ _))

/-- On a `j`-edge partial pairing, `#(partialPairingEdges g) = j`. -/
theorem IsPartialPairingJ.card_edges {α : Type*} [Fintype α] [DecidableEq α]
    {g : Equiv.Perm α} {j : ℕ} (hg : IsPartialPairingJ g j) : #(partialPairingEdges g) = j := by
  have h1 := two_mul_card_partialPairingEdges hg.1; have h2 := hg.2; omega

/-- Finite set of all `j`-edge partial pairings on `α`. -/
@[expose] def partialPairingFinset (α : Type*) [Fintype α] [DecidableEq α] (j : ℕ) :
    Finset (Equiv.Perm α) := Finset.univ.filter fun g => IsPartialPairingJ g j

@[simp]
theorem mem_partialPairingFinset {α : Type*} [Fintype α] [DecidableEq α]
    {g : Equiv.Perm α} {j : ℕ} : g ∈ partialPairingFinset α j ↔ IsPartialPairingJ g j := by
  simp [partialPairingFinset]

@[simp]
theorem isPartialPairingJ_permCongr_iff {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (g : Equiv.Perm α) (j : ℕ) :
    IsPartialPairingJ (e.permCongr g) j ↔ IsPartialPairingJ g j := by
  have hcard : #(Finset.univ.filter fun y : β => e.permCongr g y ≠ y) =
      #(Finset.univ.filter fun x : α => g x ≠ x) :=
    Finset.card_bij (fun y _ => e.symm y)
      (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h =>
        (Finset.mem_filter.mp hy).2 (by simp [Equiv.permCongr_apply, h])⟩)
      (fun _ _ _ _ h => e.symm.injective h)
      (fun x hx => ⟨e x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [Equiv.permCongr_apply] using fun h => (Finset.mem_filter.mp hx).2 (e.injective h)⟩,
        e.symm_apply_apply x⟩)
  simp only [IsPartialPairingJ, isPartialPairing_permCongr_iff, hcard]

/-- Canonical index splitting `(Fin j × Bool) ⊕ Fin (S - 2 * j) ≃ Fin S`. -/
@[expose] def splitIdxEquiv (S j : ℕ) (hj : 2 * j ≤ S) :
    (Fin j × Bool) ⊕ Fin (S - 2 * j) ≃ Fin S where
  toFun
    | .inl (k, false) => ⟨2 * k.1, by omega⟩
    | .inl (k, true) => ⟨2 * k.1 + 1, by omega⟩
    | .inr r => ⟨2 * j + r.1, by omega⟩
  invFun r :=
    if h : r.1 < 2 * j then
      .inl (⟨r.1 / 2, by omega⟩, decide (r.1 % 2 ≠ 0))
    else
      .inr ⟨r.1 - 2 * j, by omega⟩
  left_inv x := by
    rcases x with ⟨k, b⟩ | r
    · cases b
      · have h1 : 2 * k.1 < 2 * j := by omega
        have h3 : (2 * k.1) / 2 = k.1 := by omega
        simp [h1, h3]
      · have h1 : 2 * k.1 + 1 < 2 * j := by omega
        have h3 : (2 * k.1 + 1) / 2 = k.1 := by omega
        simp [h1, h3]
    · have h1 : ¬ (2 * j + r.1 < 2 * j) := by omega
      have h2 : 2 * j + r.1 - 2 * j = r.1 := by omega
      simp [h1, h2]
  right_inv r := by
    by_cases h : r.1 < 2 * j
    · simp only [h, ↓reduceDIte]
      by_cases hp : r.1 % 2 = 0
      · simp only [ne_eq, hp, not_true_eq_false, decide_false]; exact Fin.ext (by dsimp; omega)
      · simp only [ne_eq, hp, not_false_eq_true, decide_true]; exact Fin.ext (by dsimp; omega)
    · simp only [h, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)

/-- Canonical pair-swap involution on `(Fin j × Bool) ⊕ Fin m`. -/
@[expose] def swapPairPerm (j m : ℕ) : Equiv.Perm ((Fin j × Bool) ⊕ Fin m) where
  toFun
    | .inl (k, b) => .inl (k, !b)
    | .inr r => .inr r
  invFun
    | .inl (k, b) => .inl (k, !b)
    | .inr r => .inr r
  left_inv x := by rcases x with ⟨k, b⟩ | r <;> simp
  right_inv x := by rcases x with ⟨k, b⟩ | r <;> simp

/-- Canonical `j`-edge partial pairing induced by an ordering `π : Fin S ≃ α`. -/
@[expose] def orderToPartialPairing {α : Type*} {S : ℕ} (j : ℕ)
    (hj : 2 * j ≤ S) (π : Fin S ≃ α) : Equiv.Perm α :=
  ((splitIdxEquiv S j hj).trans π).permCongr (swapPairPerm j (S - 2 * j))

/-- `orderToPartialPairing j hj π` is always a `j`-edge partial pairing. -/
theorem isPartialPairingJ_orderToPartialPairing {α : Type*} [Fintype α] [DecidableEq α]
    {S : ℕ} (j : ℕ) (hj : 2 * j ≤ S) (π : Fin S ≃ α) :
    IsPartialPairingJ (orderToPartialPairing j hj π) j := by
  rw [orderToPartialPairing, isPartialPairingJ_permCongr_iff]
  refine ⟨fun x => by rcases x with ⟨k, b⟩ | r <;> simp [swapPairPerm], ?_⟩
  have hfilt : (Finset.univ.filter fun x : (Fin j × Bool) ⊕ Fin (S - 2 * j) =>
        swapPairPerm j (S - 2 * j) x ≠ x) =
      Finset.univ.image (fun p : Fin j × Bool =>
        (Sum.inl p : (Fin j × Bool) ⊕ Fin (S - 2 * j))) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    rcases x with ⟨k, b⟩ | r
    · refine ⟨fun _ => ⟨(k, b), rfl⟩, fun _ => ?_⟩
      simp [swapPairPerm]
    · simp [swapPairPerm]
  rw [hfilt, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]

/-- `partialPairingFinset α j` is nonempty whenever `2 * j ≤ Fintype.card α`. -/
theorem partialPairingFinset_nonempty {α : Type*} [Fintype α] [DecidableEq α] {j : ℕ}
    (hj : 2 * j ≤ Fintype.card α) : (partialPairingFinset α j).Nonempty :=
  ⟨orderToPartialPairing j hj (Fintype.equivFin α).symm,
    mem_partialPairingFinset.mpr (isPartialPairingJ_orderToPartialPairing j hj _)⟩

/-- When `2 * j = Fintype.card α`, `partialPairingFinset α j = SimpleGraph.pairingFinset α`. -/
theorem partialPairingFinset_eq_pairingFinset {α : Type*} [Fintype α] [DecidableEq α] {j : ℕ}
    (hj : 2 * j = Fintype.card α) :
    partialPairingFinset α j = SimpleGraph.pairingFinset α := by
  ext g; simp only [mem_partialPairingFinset, IsPartialPairingJ, IsPartialPairing,
    SimpleGraph.mem_pairingFinset, SimpleGraph.isPairing_iff]
  refine ⟨fun ⟨hinv, hcard⟩ => ⟨hinv, fun x => ?_⟩,
    fun ⟨hinv, hne⟩ => ⟨hinv, by rw [Finset.filter_true_of_mem fun x _ => hne x, Finset.card_univ,
      hj]⟩⟩
  have hall : Finset.univ.filter (fun y : α => g y ≠ y) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [hcard, hj])
  have hx : x ∈ Finset.univ.filter (fun y : α => g y ≠ y) := by rw [hall]; exact Finset.mem_univ x
  exact (Finset.mem_filter.mp hx).2

/-- Uniform partial-pairing configuration model `CM_{n,d,j}` on `RegPairing d n`. -/
@[expose] noncomputable def cmPartialMeasure (d n j : ℕ) : Measure (RegPairing d n) :=
  uniformOn (partialPairingFinset (RegHalfEdge d n) j : Set (RegPairing d n))

/-- `cmPartialMeasure d n j` is always a finite measure. -/
instance isFiniteMeasure_cmPartialMeasure (d n j : ℕ) :
    IsFiniteMeasure (cmPartialMeasure d n j) :=
  ⟨by
    unfold cmPartialMeasure
    by_cases h : (partialPairingFinset (RegHalfEdge d n) j).Nonempty
    · have := isProbabilityMeasure_uniformOn (Set.toFinite _) (Finset.coe_nonempty.mpr h)
      exact measure_lt_top _ Set.univ
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]⟩

/-- Whenever `2 * j ≤ d * n`, `cmPartialMeasure d n j` is a probability measure. -/
theorem isProbabilityMeasure_cmPartialMeasure {d n j : ℕ} (hj : 2 * j ≤ d * n) :
    IsProbabilityMeasure (cmPartialMeasure d n j) :=
  isProbabilityMeasure_uniformOn (Set.toFinite _) (Finset.coe_nonempty.mpr
    (partialPairingFinset_nonempty (by simpa [RegHalfEdge, mul_comm] using hj)))

/-- At full pairing (`Even (d * n)`, `j = d * n / 2`), `cmPartialMeasure` equals `cmMeasure`. -/
theorem cmPartialMeasure_max_eq_cmMeasure {d n : ℕ} (heven : Even (d * n)) :
    cmPartialMeasure d n (d * n / 2) = cmMeasure d n := by
  have hj : 2 * (d * n / 2) = Fintype.card (RegHalfEdge d n) := by
    simp only [RegHalfEdge, SimpleGraph.card_halfEdge, Finset.sum_const, Finset.card_fin,
      smul_eq_mul, mul_comm n d]; rcases heven with ⟨k, hk⟩; omega
  rw [cmPartialMeasure, cmMeasure, SimpleGraph.configPairingMeasure_eq_uniformPairingMeasure,
    SimpleGraph.uniformPairingMeasure, partialPairingFinset_eq_pairingFinset hj]

/-- Edge-interaction product `∏_{e ∈ E(g)} M_{σ_u, σ_v}(t)` for a partial pairing `g`. -/
@[expose] noncomputable def partialEdgeWeight {d n : ℕ} {Ω : Type*} [Fintype Ω]
    (bk : BetheKernel Ω) (g : RegPairing d n) (t : ℝ) (σ : Fin n → Ω) : ℝ :=
  ∏ e ∈ partialPairingEdges g,
    Sym2.lift ⟨fun x y : RegHalfEdge d n => (bk.M (t : ℂ) (σ x.1) (σ y.1)).re,
      fun _ _ => congrArg Complex.re (bk.M_symm (t : ℂ) _ _)⟩ e

/-- Normalized configuration weight `(∏_v π_{σ_v}(t)) * partialEdgeWeight`. -/
@[expose] noncomputable def partialConfigWeight {d n : ℕ} {Ω : Type*} [Fintype Ω]
    (bk : BetheKernel Ω) (g : RegPairing d n) (t : ℝ) (σ : Fin n → Ω) : ℝ :=
  (∏ v : Fin n, (bk.π (t : ℂ) (σ v)).re) * partialEdgeWeight bk g t σ

/-- Normalized partition function `𝒵_G(t)` on a partial pairing `g`. -/
@[expose] noncomputable def partialPartitionFn {d n : ℕ} {Ω : Type*} [Fintype Ω]
    (bk : BetheKernel Ω) (g : RegPairing d n) (t : ℝ) : ℝ :=
  ∑ σ : Fin n → Ω, partialConfigWeight bk g t σ

/-- Partial-pairing first moment `a_{n,j} = 𝔼_{CM_{n,d,j}}[𝒵_G(t)]` (Appendix E.2). -/
@[expose] noncomputable def partialFirstMoment (d n j : ℕ) {Ω : Type*} [Fintype Ω]
    (bk : BetheKernel Ω) (t : ℝ) : ℝ :=
  ∫ g, partialPartitionFn bk g t ∂cmPartialMeasure d n j

/-- Canonical Gibbs law on a partial pairing `g`. -/
@[expose] noncomputable def partialGibbsProb {d n : ℕ} {Ω : Type*} [Fintype Ω]
    (bk : BetheKernel Ω) (g : RegPairing d n) (t : ℝ) (σ : Fin n → Ω) : ℝ :=
  if partialPartitionFn bk g t = 0 then 1 / (Fintype.card (Fin n → Ω) : ℝ)
  else partialConfigWeight bk g t σ / partialPartitionFn bk g t

/-- Planted partial-pairing law `ℚ_{n,j}` on `(g, σ)` (Appendix E.2). -/
@[expose] noncomputable def plantedPartialMeasure (d n j : ℕ) {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] (bk : BetheKernel Ω) (t : ℝ) : Measure (RegPairing d n × (Fin n → Ω)) :=
  Measure.sum fun x : RegPairing d n × (Fin n → Ω) =>
    ENNReal.ofReal ((cmPartialMeasure d n j).real {x.1} *
      partialConfigWeight bk x.1 t x.2 / partialFirstMoment d n j bk t) • Measure.dirac x

/-- Planted full-pairing law `ℚ_n` on `(g, σ)` (**Definition 4.19**). -/
@[expose] noncomputable def plantedMeasure (d n : ℕ) {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] (bk : BetheKernel Ω) (t : ℝ) : Measure (RegPairing d n × (Fin n → Ω)) :=
  plantedPartialMeasure d n (d * n / 2) bk t

/-- Expected profile center `p* = (π, d θ_j P, d (1 - θ_j) π)` for `ℚ_{n,j}`. -/
@[expose] noncomputable def profileCenter (d n j : ℕ) {Ω : Type*} [Fintype Ω]
    (bk : BetheKernel Ω) (t : ℝ) : PairingProfile Ω where
  ρ a := (bk.π (t : ℂ) a).re
  W a b := (2 * (j : ℝ) / (n : ℝ)) * (bk.P (t : ℂ) a b).re
  u a := ((d : ℝ) - 2 * (j : ℝ) / (n : ℝ)) * (bk.π (t : ℂ) a).re

/-- On a full pairing with real `P(t)`, `partialConfigWeight` matches `normConfigWeightPairing`. -/
theorem partialConfigWeight_eq_normConfigWeightPairing_re {d n : ℕ} {Ω : Type*} [Fintype Ω]
    (bk : BetheKernel Ω) {g : RegPairing d n} (hg : SimpleGraph.IsPairing g) {t : ℝ}
    (hPreal : ∀ a b : Ω, (bk.P (t : ℂ) a b).im = 0) (σ : Fin n → Ω) :
    partialConfigWeight bk g t σ = (normConfigWeightPairing bk g (t : ℂ) σ).re := by
  have hR : ∀ z : ℂ, z.im = 0 → z = (z.re : ℂ) := fun z hz => Complex.ext rfl hz
  have hπim : ∀ a, (bk.π (t : ℂ) a).im = 0 := fun a => by simp [BetheKernel.π, hPreal]
  have hMim : ∀ a b, (bk.M (t : ℂ) a b).im = 0 := fun a b => by
    rw [BetheKernel.M, hR _ (hPreal a b), hR _ (hπim a), hR _ (hπim b),
      ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_im]
  have hπeq : (∏ v : Fin n, bk.π (t : ℂ) (σ v)) = ((∏ v, (bk.π (t : ℂ) (σ v)).re : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]; exact Finset.prod_congr rfl fun v _ => hR _ (hπim (σ v))
  have hMeq : (∏ e ∈ pairingEdges g, Sym2.lift ⟨fun x y : RegHalfEdge d n =>
        bk.M (t : ℂ) (σ x.1) (σ y.1), fun _ _ => bk.M_symm (t : ℂ) _ _⟩ e) =
      ((partialEdgeWeight bk g t σ : ℝ) : ℂ) := by
    rw [partialEdgeWeight, partialPairingEdges_eq_pairingEdges hg, Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun e _ => by
      induction e using Sym2.ind with | _ x y => exact hR _ (hMim (σ x.1) (σ y.1))
  simp only [normConfigWeightPairing, partialConfigWeight, hπeq, hMeq, ← Complex.ofReal_mul,
    Complex.ofReal_re]

/-- On a full pairing with real `P(t)`, `partialPartitionFn` matches `normPartitionFnPairing`. -/
theorem partialPartitionFn_eq_normPartitionFnPairing_re {d n : ℕ} {Ω : Type*} [Fintype Ω]
    (bk : BetheKernel Ω) {g : RegPairing d n} (hg : SimpleGraph.IsPairing g) {t : ℝ}
    (hPreal : ∀ a b : Ω, (bk.P (t : ℂ) a b).im = 0) :
    partialPartitionFn bk g t = (normPartitionFnPairing bk g (t : ℂ)).re := by
  simp only [partialPartitionFn, normPartitionFnPairing, Complex.re_sum]
  exact Finset.sum_congr rfl fun σ _ =>
    partialConfigWeight_eq_normConfigWeightPairing_re bk hg hPreal σ

/-- At full pairing (`Even (d * n)`), `partialFirstMoment` matches `(cmFirstMoment).re`. -/
theorem partialFirstMoment_max_eq_cmFirstMoment_re {d n : ℕ} (heven : Even (d * n))
    {Ω : Type*} [Fintype Ω] (bk : BetheKernel Ω) {t : ℝ}
    (hPreal : ∀ a b : Ω, (bk.P (t : ℂ) a b).im = 0) :
    partialFirstMoment d n (d * n / 2) bk t = (cmFirstMoment d n bk (t : ℂ)).re := by
  have hj : 2 * (d * n / 2) = Fintype.card (RegHalfEdge d n) := by
    simp only [RegHalfEdge, SimpleGraph.card_halfEdge, Finset.sum_const, Finset.card_fin,
      smul_eq_mul, mul_comm n d]; rcases heven with ⟨k, hk⟩; omega
  have : IsFiniteMeasure (cmMeasure d n) := by
    rw [← cmPartialMeasure_max_eq_cmMeasure heven]; infer_instance
  rw [partialFirstMoment, cmFirstMoment, cmPartialMeasure_max_eq_cmMeasure heven,
    integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite, Complex.re_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases hg : SimpleGraph.IsPairing g
  · rw [smul_eq_mul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, partialPartitionFn_eq_normPartitionFnPairing_re bk hg hPreal]
  · have hzero : (cmMeasure d n).real {g} = 0 := by
      rw [← cmPartialMeasure_max_eq_cmMeasure heven, cmPartialMeasure, Measure.real,
        Finset.uniformOn_coe_finset_apply_singleton, partialPairingFinset_eq_pairingFinset hj]
      simp [hg]
    simp [hzero]

/-- Explicit finite-sum formula for `partialFirstMoment`. -/
theorem partialFirstMoment_eq_sum {d n j : ℕ} (hj : 2 * j ≤ d * n) {Ω : Type*} [Fintype Ω]
    (bk : BetheKernel Ω) (t : ℝ) :
    partialFirstMoment d n j bk t =
      ∑ σ : Fin n → Ω, (∏ v : Fin n, (bk.π (t : ℂ) (σ v)).re) *
        ((#(partialPairingFinset (RegHalfEdge d n) j) : ℝ)⁻¹ *
          ∑ g ∈ partialPairingFinset (RegHalfEdge d n) j, partialEdgeWeight bk g t σ) := by
  have := isProbabilityMeasure_cmPartialMeasure hj
  rw [partialFirstMoment, integral_fintype Integrable.of_finite]
  have hcm : ∀ g : RegPairing d n, (cmPartialMeasure d n j).real {g} =
      if g ∈ partialPairingFinset (RegHalfEdge d n) j then
        (#(partialPairingFinset (RegHalfEdge d n) j) : ℝ)⁻¹ else 0 := fun g => by
    rw [cmPartialMeasure, Measure.real, Finset.uniformOn_coe_finset_apply_singleton]
    split_ifs <;> simp
  simp only [smul_eq_mul, hcm, ite_mul, zero_mul, ← Finset.sum_filter]
  have hfilt : Finset.univ.filter (fun g : RegPairing d n =>
      g ∈ partialPairingFinset (RegHalfEdge d n) j) = partialPairingFinset (RegHalfEdge d n) j := by
    ext g; simp
  rw [hfilt]
  simp only [partialPartitionFn, partialConfigWeight, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  exact Finset.sum_congr rfl fun g _ => by ring

/-- Singleton probability under `plantedPartialMeasure`. -/
theorem plantedPartialMeasure_real_singleton {d n j : ℕ} {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {bk : BetheKernel Ω} {t : ℝ}
    (hπ : ∀ a, 0 ≤ (bk.π (t : ℂ) a).re) (hM : ∀ a b, 0 ≤ (bk.M (t : ℂ) a b).re)
    (ha : 0 < partialFirstMoment d n j bk t) (x : RegPairing d n × (Fin n → Ω)) :
    (plantedPartialMeasure d n j bk t).real {x} =
      (cmPartialMeasure d n j).real {x.1} * partialConfigWeight bk x.1 t x.2 /
        partialFirstMoment d n j bk t := by
  have hnn : 0 ≤ (cmPartialMeasure d n j).real {x.1} * partialConfigWeight bk x.1 t x.2 /
      partialFirstMoment d n j bk t :=
    div_nonneg (mul_nonneg measureReal_nonneg (mul_nonneg (Finset.prod_nonneg fun v _ => hπ _)
      (Finset.prod_nonneg fun e _ => by induction e using Sym2.ind with | _ _ _ => exact hM _ _)))
      ha.le
  rw [Measure.real, plantedPartialMeasure, Measure.sum_apply _ (MeasurableSet.singleton _),
    tsum_fintype, Finset.sum_eq_single x]
  · simp [Measure.dirac_apply' _ (MeasurableSet.singleton _), ENNReal.toReal_ofReal hnn]
  · intro y _ hy; simp [Measure.dirac_apply' _ (MeasurableSet.singleton _), hy]
  · intro hx; exact absurd (Finset.mem_univ x) hx

/-- Whenever `π ≥ 0`, `M ≥ 0`, and `a_{n,j} > 0`, `plantedPartialMeasure` is a probability law. -/
theorem isProbabilityMeasure_plantedPartialMeasure {d n j : ℕ} {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] {bk : BetheKernel Ω} {t : ℝ}
    (hπ : ∀ a, 0 ≤ (bk.π (t : ℂ) a).re) (hM : ∀ a b, 0 ≤ (bk.M (t : ℂ) a b).re)
    (ha : 0 < partialFirstMoment d n j bk t) :
    IsProbabilityMeasure (plantedPartialMeasure d n j bk t) := by
  constructor
  rw [plantedPartialMeasure, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  have hcw : ∀ (g : RegPairing d n) (σ : Fin n → Ω), 0 ≤ partialConfigWeight bk g t σ :=
    fun g σ => mul_nonneg (Finset.prod_nonneg fun v _ => hπ (σ v))
      (Finset.prod_nonneg fun e _ => by induction e using Sym2.ind with | _ _ _ => exact hM _ _)
  have hsum : (∑ x : RegPairing d n × (Fin n → Ω),
      (cmPartialMeasure d n j).real {x.1} * partialConfigWeight bk x.1 t x.2 /
        partialFirstMoment d n j bk t) = 1 := by
    rw [← Finset.sum_div, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    have hint : (∑ g : RegPairing d n, (cmPartialMeasure d n j).real {g} *
        partialPartitionFn bk g t) = partialFirstMoment d n j bk t := by
      rw [partialFirstMoment, integral_fintype Integrable.of_finite]; rfl
    exact (congrArg (· / partialFirstMoment d n j bk t) hint).trans (div_self ha.ne')
  simp only [_root_.smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ =>
    div_nonneg (mul_nonneg measureReal_nonneg (hcw x.1 x.2)) ha.le), hsum, ENNReal.ofReal_one]

/-- Every point in the support of `plantedPartialMeasure d n j bk t` is a `j`-edge partial
pairing. -/
theorem plantedPartialMeasure_supp_isPartialPairingJ {d n j : ℕ} {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {bk : BetheKernel Ω} {t : ℝ}
    (hπ : ∀ a, 0 ≤ (bk.π (t : ℂ) a).re) (hM : ∀ a b, 0 ≤ (bk.M (t : ℂ) a b).re)
    (ha : 0 < partialFirstMoment d n j bk t)
    {x : RegPairing d n × (Fin n → Ω)} (hx : 0 < (plantedPartialMeasure d n j bk t).real {x}) :
    IsPartialPairingJ x.1 j := by
  rw [plantedPartialMeasure_real_singleton hπ hM ha] at hx
  by_contra hnot
  have h0 : (cmPartialMeasure d n j).real {x.1} = 0 := by
    rw [cmPartialMeasure, Measure.real, Finset.uniformOn_coe_finset_apply_singleton]
    simp [hnot]
  simp [h0] at hx

/-- Under `plantedPartialMeasure` with `M ≥ 0`, the point probability of `(g, σ)` depends only on
its integer profile `intProfileOf g σ`. -/
theorem plantedPartialMeasure_profile_uniform {d n j : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {bk : BetheKernel Ω} {t : ℝ}
    (hM : ∀ a b, 0 ≤ (bk.M (t : ℂ) a b).re)
    {g₁ g₂ : RegPairing d n} {σ₁ σ₂ : Fin n → Ω}
    (hg₁ : IsPartialPairing g₁) (hg₂ : IsPartialPairing g₂)
    (hp : intProfileOf g₁ σ₁ = intProfileOf g₂ σ₂) :
    plantedPartialMeasure d n j bk t {(g₁, σ₁)} =
      plantedPartialMeasure d n j bk t {(g₂, σ₂)} := by
  have hcm : (cmPartialMeasure d n j).real {g₁} = (cmPartialMeasure d n j).real {g₂} := by
    have htot : ∀ (g : RegPairing d n) (σ : Fin n → Ω),
        #(Finset.univ.filter fun x : RegHalfEdge d n => g x ≠ x) =
          ∑ a : Ω, ∑ b : Ω, (intProfileOf g σ).eCount a b := fun g σ => by
      rw [Finset.card_eq_sum_card_fiberwise
        (f := fun x : RegHalfEdge d n => (σ x.1, σ (g x).1)) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _), Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        congrArg Finset.card (by ext x; simp)
    simp only [cmPartialMeasure, Measure.real, Finset.uniformOn_coe_finset_apply_singleton,
      mem_partialPairingFinset, IsPartialPairingJ, hg₁, hg₂, true_and, htot g₁ σ₁, htot g₂ σ₂, hp]
  have hπprod : (∏ v : Fin n, (bk.π (t : ℂ) (σ₁ v)).re) =
      ∏ v : Fin n, (bk.π (t : ℂ) (σ₂ v)).re := by
    have hfib : ∀ σ : Fin n → Ω, (∏ v : Fin n, (bk.π (t : ℂ) (σ v)).re) =
        ∏ a : Ω, (bk.π (t : ℂ) a).re ^ #(Finset.univ.filter fun v : Fin n => σ v = a) :=
      fun σ => by
        rw [← Finset.prod_fiberwise_of_maps_to (t := Finset.univ) (g := σ)
          (fun _ _ => Finset.mem_univ _)]
        exact Finset.prod_congr rfl fun a _ => by
          rw [Finset.prod_congr rfl fun v hv => by rw [(Finset.mem_filter.mp hv).2],
            Finset.prod_const]
    rw [hfib σ₁, hfib σ₂]
    exact Finset.prod_congr rfl fun a _ =>
      congrArg (_ ^ ·) (congrFun (congrArg IntProfile.vCount hp) a)
  have hMprod : partialEdgeWeight bk g₁ t σ₁ = partialEdgeWeight bk g₂ t σ₂ := by
    have hsq : ∀ (g : RegPairing d n) (σ : Fin n → Ω), IsPartialPairing g →
        (partialEdgeWeight bk g t σ) ^ 2 =
          ∏ a : Ω, ∏ b : Ω, (bk.M (t : ℂ) a b).re ^ (intProfileOf g σ).eCount a b :=
      fun g σ hg => by
        have hfib : (∏ x ∈ Finset.univ.filter (fun x : RegHalfEdge d n => g x ≠ x),
              (bk.M (t : ℂ) (σ x.1) (σ (g x).1)).re) = (partialEdgeWeight bk g t σ) ^ 2 := by
          rw [partialEdgeWeight, sq, ← Finset.prod_mul_distrib, ← Finset.prod_fiberwise_of_maps_to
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
            congrArg Complex.re (bk.M_symm (t : ℂ) (σ (g a).1) (σ a.1))]
        rw [← hfib, ← Finset.prod_fiberwise_of_maps_to (t := Finset.univ)
          (g := fun x : RegHalfEdge d n => (σ x.1, σ (g x).1)) (fun _ _ => Finset.mem_univ _),
          Fintype.prod_prod_type]
        refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ => ?_
        rw [Finset.prod_congr rfl fun x hx => by
          have := Prod.mk.inj (Finset.mem_filter.mp hx).2; rw [this.1, this.2], Finset.prod_const]
        exact congrArg (_ ^ ·) (congrArg Finset.card (by ext x; simp))
    have hnn : ∀ (g : RegPairing d n) (σ : Fin n → Ω), 0 ≤ partialEdgeWeight bk g t σ :=
      fun g σ => Finset.prod_nonneg fun e _ => by
        induction e using Sym2.ind with | _ _ _ => exact hM _ _
    have heq2 : (partialEdgeWeight bk g₁ t σ₁) ^ 2 = (partialEdgeWeight bk g₂ t σ₂) ^ 2 := by
      rw [hsq g₁ σ₁ hg₁, hsq g₂ σ₂ hg₂, hp]
    nlinarith [sq_abs (partialEdgeWeight bk g₁ t σ₁), sq_abs (partialEdgeWeight bk g₂ t σ₂),
      hnn g₁ σ₁, hnn g₂ σ₂]
  simp only [plantedPartialMeasure, Measure.sum_apply _ (MeasurableSet.singleton _), tsum_fintype]
  rw [Finset.sum_eq_single (g₁, σ₁), Finset.sum_eq_single (g₂, σ₂)]
  · simp [Measure.dirac_apply' _ (MeasurableSet.singleton _), hcm, partialConfigWeight,
      hπprod, hMprod]
  · intro y _ hy; simp [Measure.dirac_apply' _ (MeasurableSet.singleton _), hy]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro y _ hy; simp [Measure.dirac_apply' _ (MeasurableSet.singleton _), hy]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Real-valued profile uniformity of `plantedPartialMeasure` (matching Lemma E.1). -/
theorem plantedPartialMeasure_real_profile_uniform {d n j : ℕ} {Ω : Type*} [Fintype Ω]
    [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {bk : BetheKernel Ω} {t : ℝ}
    (hM : ∀ a b, 0 ≤ (bk.M (t : ℂ) a b).re)
    {y₁ y₂ : RegPairing d n × (Fin n → Ω)}
    (hg₁ : IsPartialPairing y₁.1) (hg₂ : IsPartialPairing y₂.1)
    (hp : intProfileOf y₁.1 y₁.2 = intProfileOf y₂.1 y₂.2) :
    (plantedPartialMeasure d n j bk t).real {y₁} =
      (plantedPartialMeasure d n j bk t).real {y₂} :=
  congrArg ENNReal.toReal (plantedPartialMeasure_profile_uniform hM hg₁ hg₂ hp)

end PartialPairingsAndPlantedLaw

/-! ### 2. Multinomial count probabilities, modes, and coordinate deviation -/

section MultinomialBounds

/-- Type count vector of a map `τ : α → ι`. -/
@[expose] def typeCount {α ι : Type*} [Fintype α] [DecidableEq ι] (τ : α → ι) (a : ι) : ℕ :=
  #(Finset.univ.filter fun u : α => τ u = a)

/-- Sum of `typeCount τ` over all types equals `Fintype.card α`. -/
theorem sum_typeCount {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι] (τ : α → ι) :
    ∑ a : ι, typeCount τ a = Fintype.card α := by
  rw [← Finset.card_univ]
  exact (Finset.card_eq_sum_card_fiberwise (f := τ) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)).symm

/-- Multinomial probability `Pr[Mult(m, p₀) = T]` of a count vector `T : ι → ℕ`. -/
@[expose] noncomputable def multinomialProb (m : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p₀ : ι → ℝ) (T : ι → ℕ) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x : Fin m → ι => typeCount x = T), ∏ i : Fin m, p₀ (x i)

theorem multinomialProb_nonneg {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p₀ : ι → ℝ} (hp₀ : ∀ a, 0 ≤ p₀ a) (T : ι → ℕ) :
    0 ≤ multinomialProb m p₀ T :=
  Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hp₀ _

/-- Any two finite maps `τ₁ : α → ι`, `τ₂ : β → ι` with identical type counts are intertwined by a
bijection `e : α ≃ β`. -/
private lemma exists_equiv_of_typeCount_eq {α β ι : Type*} [Fintype α] [Fintype β] [DecidableEq ι]
    {τ₁ : α → ι} {τ₂ : β → ι} (h : typeCount τ₁ = typeCount τ₂) :
    ∃ e : α ≃ β, ∀ u : α, τ₂ (e u) = τ₁ u := by
  let ψ : ∀ a : ι, {u : α // τ₁ u = a} ≃ {v : β // τ₂ v = a} := fun a =>
    Fintype.equivOfCardEq (by simpa only [Fintype.card_subtype, typeCount] using congrFun h a)
  refine ⟨{
    toFun := fun u => (ψ (τ₁ u) ⟨u, rfl⟩).1
    invFun := fun v => ((ψ (τ₂ v)).symm ⟨v, rfl⟩).1
    left_inv := fun u => by
      have haux : ∀ (b : ι) (v : β) (hv : τ₂ v = b) (hb : b = τ₁ u),
          (ψ (τ₁ u) ⟨u, rfl⟩).1 = v → ((ψ b).symm ⟨v, hv⟩).1 = u := by
        rintro b v hv rfl hEq
        have hsub : (⟨v, hv⟩ : {w : β // τ₂ w = τ₁ u}) = ψ (τ₁ u) ⟨u, rfl⟩ := Subtype.ext hEq.symm
        rw [hsub, Equiv.symm_apply_apply]
      exact haux (τ₂ (ψ (τ₁ u) ⟨u, rfl⟩).1) (ψ (τ₁ u) ⟨u, rfl⟩).1 rfl (ψ (τ₁ u) ⟨u, rfl⟩).2 rfl
    right_inv := fun v => by
      have haux : ∀ (b : ι) (u : α) (hu : τ₁ u = b) (hb : b = τ₂ v),
          ((ψ (τ₂ v)).symm ⟨v, rfl⟩).1 = u → (ψ b ⟨u, hu⟩).1 = v := by
        rintro b u hu rfl hEq
        have hsub : (⟨u, hu⟩ : {w : α // τ₁ w = τ₂ v}) = (ψ (τ₂ v)).symm ⟨v, rfl⟩ :=
          Subtype.ext hEq.symm
        rw [hsub, Equiv.apply_symm_apply]
      exact haux (τ₁ ((ψ (τ₂ v)).symm ⟨v, rfl⟩).1) ((ψ (τ₂ v)).symm ⟨v, rfl⟩).1 rfl
        ((ψ (τ₂ v)).symm ⟨v, rfl⟩).2 rfl
  }, fun u => (ψ (τ₁ u) ⟨u, rfl⟩).2⟩

/-- Fiber cardinality of `π ↦ τ ∘ π` over any sequence `x : Fin S → ι` with `typeCount x = T` is
`∏ a, (T a)!`. -/
private lemma card_order_fiber_typeCount {α ι : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι] {S : ℕ} (_hS : Fintype.card α = S) (τ : α → ι)
    {x : Fin S → ι} (hx : typeCount x = typeCount τ) :
    #(Finset.univ.filter fun π : Fin S ≃ α => τ ∘ π = x) = ∏ a : ι, (typeCount τ a)! := by
  obtain ⟨π₀, hπ₀⟩ := exists_equiv_of_typeCount_eq hx
  have hbij : #(Finset.univ.filter fun π : Fin S ≃ α => τ ∘ π = x) =
      #(Finset.univ.filter fun σ : Equiv.Perm α => ∀ u : α, τ (σ u) = τ u) :=
    Finset.card_bij (fun π _ => π₀.symm.trans π)
      (fun π hπ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u => by
        have h1 : τ (π (π₀.symm u)) = x (π₀.symm u) :=
          congrFun (Finset.mem_filter.mp hπ).2 (π₀.symm u)
        rw [Equiv.trans_apply, h1, ← hπ₀ (π₀.symm u), Equiv.apply_symm_apply]⟩)
      (fun π₁ _ π₂ _ h => by
        ext i; have := Equiv.congr_fun h (π₀ i); simpa using this)
      (fun σ hσ => ⟨π₀.trans σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun i => by
        rw [Function.comp_apply, Equiv.trans_apply, (Finset.mem_filter.mp hσ).2, hπ₀]⟩, by
        ext u; simp⟩)
  rw [hbij]
  let e : {σ : Equiv.Perm α // ∀ u : α, τ (σ u) = τ u} ≃
      ∀ a : ι, Equiv.Perm {u : α // τ u = a} := {
    toFun := fun ⟨σ, hσ⟩ a => {
      toFun := fun ⟨u, hu⟩ => ⟨σ u, by rw [hσ u, hu]⟩
      invFun := fun ⟨u, hu⟩ => ⟨σ.symm u, by rw [← hσ (σ.symm u), Equiv.apply_symm_apply, hu]⟩
      left_inv := fun ⟨u, _⟩ => Subtype.ext (σ.symm_apply_apply u)
      right_inv := fun ⟨u, _⟩ => Subtype.ext (σ.apply_symm_apply u) }
    invFun := fun f => ⟨{
      toFun := fun u => (f (τ u) ⟨u, rfl⟩).1
      invFun := fun u => ((f (τ u)).symm ⟨u, rfl⟩).1
      left_inv := fun u => by
        have haux : ∀ (b : ι) (w : α) (hw : τ w = b) (hb : b = τ u),
            (f (τ u) ⟨u, rfl⟩).1 = w → ((f b).symm ⟨w, hw⟩).1 = u := by
          rintro b w hw rfl hEq
          have hsub : (⟨w, hw⟩ : {z : α // τ z = τ u}) = f (τ u) ⟨u, rfl⟩ := Subtype.ext hEq.symm
          rw [hsub, Equiv.symm_apply_apply]
        exact haux (τ (f (τ u) ⟨u, rfl⟩).1) (f (τ u) ⟨u, rfl⟩).1 rfl (f (τ u) ⟨u, rfl⟩).2 rfl
      right_inv := fun u => by
        have haux : ∀ (b : ι) (w : α) (hw : τ w = b) (hb : b = τ u),
            ((f (τ u)).symm ⟨u, rfl⟩).1 = w → (f b ⟨w, hw⟩).1 = u := by
          rintro b w hw rfl hEq
          have hsub : (⟨w, hw⟩ : {z : α // τ z = τ u}) = (f (τ u)).symm ⟨u, rfl⟩ :=
            Subtype.ext hEq.symm
          rw [hsub, Equiv.apply_symm_apply]
        exact haux (τ ((f (τ u)).symm ⟨u, rfl⟩).1) ((f (τ u)).symm ⟨u, rfl⟩).1 rfl
          ((f (τ u)).symm ⟨u, rfl⟩).2 rfl },
      fun u => (f (τ u) ⟨u, rfl⟩).2⟩
    left_inv := fun ⟨σ, _⟩ => Subtype.ext (Equiv.ext fun _ => rfl)
    right_inv := fun f => funext fun a => Equiv.ext fun ⟨u, hu⟩ => by subst hu; rfl }
  have hcard : #(Finset.univ.filter fun σ : Equiv.Perm α => ∀ u : α, τ (σ u) = τ u) =
      Fintype.card {σ : Equiv.Perm α // ∀ u : α, τ (σ u) = τ u} :=
    (Fintype.card_subtype _).symm
  rw [hcard, Fintype.card_congr e, Fintype.card_pi]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Fintype.card_perm, Fintype.card_subtype]; rfl

/-- Any count vector `T : ι → ℕ` with `∑ a, T a = m` is realized by some sequence
`x : Fin m → ι`. -/
theorem exists_seq_typeCount {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → ℕ} (hT : ∑ a : ι, T a = m) :
    ∃ x : Fin m → ι, typeCount x = T := by
  have hcard : Fintype.card (Σ a : ι, Fin (T a)) = m := by
    rw [Fintype.card_sigma]; simpa using hT
  let e : Fin m ≃ (Σ a : ι, Fin (T a)) := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun i => (e i).1, funext fun a => ?_⟩
  simp only [typeCount]
  refine (Finset.card_bij (fun i hi =>
      (⟨(e i).2.1, by rw [← (Finset.mem_filter.mp hi).2]; exact (e i).2.2⟩ : Fin (T a)))
    (fun _ _ => Finset.mem_univ _)
    (fun i₁ hi₁ i₂ hi₂ h => by
      have h1 : (e i₁).1 = a := (Finset.mem_filter.mp hi₁).2
      have h2 : (e i₂).1 = a := (Finset.mem_filter.mp hi₂).2
      have hv : (e i₁).2.1 = (e i₂).2.1 := Fin.mk.inj h
      exact e.injective (Sigma.ext (h1.trans h2.symm)
        ((Fin.heq_ext_iff (congrArg T (h1.trans h2.symm))).mpr hv)))
    fun k _ => ⟨e.symm ⟨a, k⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, by
      ext; dsimp; rw [Equiv.apply_symm_apply]⟩).trans (by simp)

/-- Exact factorial identity for `multinomialProb`:
`multinomialProb m p₀ T * ∏ a, (T a)! = m! * ∏ a, p₀ a ^ T a` whenever `∑ a, T a = m`. -/
theorem multinomialProb_mul_prod_factorial {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p₀ : ι → ℝ) {T : ι → ℕ} (hT : ∑ a : ι, T a = m) :
    multinomialProb m p₀ T * (∏ a : ι, ((T a)! : ℝ)) =
      (m ! : ℝ) * ∏ a : ι, p₀ a ^ T a := by
  obtain ⟨x₀, hx₀⟩ := exists_seq_typeCount hT
  have hprod_const : ∀ x ∈ Finset.univ.filter (fun x : Fin m → ι => typeCount x = T),
      (∏ i : Fin m, p₀ (x i)) = ∏ a : ι, p₀ a ^ T a := fun x hx => by
    rw [← Finset.prod_fiberwise_of_maps_to (t := Finset.univ) (g := x)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2], Finset.prod_const]
    exact congrArg (p₀ a ^ ·) (congrFun (Finset.mem_filter.mp hx).2 a)
  have hcard : #(Finset.univ.filter fun x : Fin m → ι => typeCount x = T) *
      (∏ a : ι, (T a)!) = m ! := by
    have hfib := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin m ≃ Fin m)))
      (t := Finset.univ.filter fun x : Fin m → ι => typeCount x = T)
      (f := fun π : Fin m ≃ Fin m => x₀ ∘ π) fun π _ => by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun a => ?_⟩
        rw [← hx₀]; simp only [typeCount]
        exact Finset.card_bij (fun i _ => π i)
          (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ _ _ h => π.injective h)
          (fun j hj => ⟨π.symm j, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hj).2⟩, π.apply_symm_apply j⟩)
    rw [Finset.sum_congr rfl fun x hx => by
        rw [card_order_fiber_typeCount (Fintype.card_fin m) x₀
          ((Finset.mem_filter.mp hx).2.trans hx₀.symm), hx₀],
      Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hfib
    exact hfib.symm
  rw [multinomialProb, Finset.sum_congr rfl hprod_const, Finset.sum_const, nsmul_eq_mul,
    mul_right_comm, ← Nat.cast_prod, ← Nat.cast_mul, hcard]

/-- Sum of `multinomialProb m p₀ T` over all realizable count vectors `T` equals `1`. -/
theorem sum_multinomialProb_image {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p₀ : ι → ℝ} (hp₀ : ∑ a : ι, p₀ a = 1) :
    ∑ T ∈ (Finset.univ : Finset (Fin m → ι)).image typeCount, multinomialProb m p₀ T = 1 := by
  have h1 := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin m → ι)))
    (t := (Finset.univ : Finset (Fin m → ι)).image typeCount)
    (g := typeCount) (fun x _ => Finset.mem_image_of_mem _ (Finset.mem_univ x))
    (fun x : Fin m → ι => ∏ i : Fin m, p₀ (x i))
  calc ∑ T ∈ (Finset.univ : Finset (Fin m → ι)).image typeCount, multinomialProb m p₀ T
      = ∑ x : Fin m → ι, ∏ i : Fin m, p₀ (x i) := h1
    _ = ∏ _i : Fin m, ∑ a : ι, p₀ a := (Fintype.prod_sum fun _ a => p₀ a).symm
    _ = 1 := by simp [hp₀]

/-- The number of realizable `m`-sample count vectors on `ι` is at most `(m + 1) ^ |ι|`. -/
theorem card_image_typeCount_le (m : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    #((Finset.univ : Finset (Fin m → ι)).image typeCount) ≤ (m + 1) ^ Fintype.card ι := by
  have hsub : ((Finset.univ : Finset (Fin m → ι)).image typeCount) ⊆
      Fintype.piFinset fun _ : ι => Finset.range (m + 1) := by
    intro T hT; rcases Finset.mem_image.mp hT with ⟨x, _, rfl⟩
    refine Fintype.mem_piFinset.mpr fun a => Finset.mem_range.mpr ?_
    have hle : typeCount x a ≤ Fintype.card (Fin m) := Finset.card_le_univ _
    rw [Fintype.card_fin] at hle; omega
  exact (Finset.card_le_card hsub).trans_eq (by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ])

/-- Elementary factorial-power inequality: `t! * t ^ k ≤ k! * t ^ t` for all `t, k : ℕ`. -/
private lemma factorial_mul_pow_le (t k : ℕ) : t ! * t ^ k ≤ k ! * t ^ t := by
  rcases le_total k t with hkt | htk
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkt
    have hstep : ∀ k' d' M : ℕ, k' + d' ≤ M → (k' + d')! ≤ k' ! * M ^ d' := by
      intro k' d'; induction d' with
      | zero => intro M _; simp
      | succ d' ih =>
        intro M hM
        calc (k' + (d' + 1))! = (k' + d' + 1) * (k' + d')! := by
              rw [show k' + (d' + 1) = (k' + d') + 1 by omega, Nat.factorial_succ]
          _ ≤ M * (k' ! * M ^ d') := Nat.mul_le_mul hM (ih M (by omega))
          _ = k' ! * M ^ (d' + 1) := by rw [pow_succ]; ring
    calc (k + d)! * (k + d) ^ k ≤ (k ! * (k + d) ^ d) * (k + d) ^ k :=
          Nat.mul_le_mul_right _ (hstep k d (k + d) le_rfl)
      _ = k ! * (k + d) ^ (k + d) := by rw [pow_add]; ring
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le htk
    have hstep : ∀ t' d' : ℕ, t' ! * t' ^ d' ≤ (t' + d')! := by
      intro t' d'; induction d' with
      | zero => simp
      | succ d' ih =>
        calc t' ! * t' ^ (d' + 1) = (t' ! * t' ^ d') * t' := by rw [pow_succ]; ring
          _ ≤ (t' + d')! * (t' + d' + 1) := Nat.mul_le_mul ih (by omega)
          _ = (t' + (d' + 1))! := by
              rw [show t' + (d' + 1) = (t' + d') + 1 by omega, Nat.factorial_succ, mul_comm]
    calc t ! * t ^ (t + d) = (t ! * t ^ d) * t ^ t := by rw [pow_add]; ring
      _ ≤ (t + d)! * t ^ t := Nat.mul_le_mul_right _ (hstep t d)

/-- Self-mode optimality: `T` maximizes `multinomialProb S (T / S)` over all count vectors, hence
`((S : ℝ) + 1) ^ |ι| * multinomialProb S (T / S) T ≥ 1`. -/
theorem multinomialProb_self_ge {S : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → ℕ} (hT : ∑ a : ι, T a = S) :
    1 ≤ ((S : ℝ) + 1) ^ Fintype.card ι *
      multinomialProb S (fun a => (T a : ℝ) / (S : ℝ)) T := by
  by_cases hS : S = 0
  · subst hS
    have hT0 : T = fun _ => 0 := funext fun a =>
      Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ a)).trans_eq hT)
    subst hT0
    rw [multinomialProb, Finset.filter_true_of_mem fun x _ => funext fun a => by simp [typeCount]]
    simp
  · have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS)
    let p₀ : ι → ℝ := fun a => (T a : ℝ) / (S : ℝ)
    have hp₀_sum : ∑ a : ι, p₀ a = 1 := by
      simp only [p₀, ← Finset.sum_div, ← Nat.cast_sum, hT, div_self hSpos.ne']
    have hmax : ∀ k : ι → ℕ, ∑ a : ι, k a = S →
        multinomialProb S p₀ k ≤ multinomialProb S p₀ T := fun k hk => by
      have hfac_pos : 0 < (∏ a : ι, ((k a)! : ℝ)) * (∏ a : ι, ((T a)! : ℝ)) :=
        mul_pos (Finset.prod_pos fun a _ => Nat.cast_pos.mpr (Nat.factorial_pos _))
          (Finset.prod_pos fun a _ => Nat.cast_pos.mpr (Nat.factorial_pos _))
      have hprod_div : ∀ r : ι → ℕ, ∑ a : ι, r a = S →
          (∏ a : ι, p₀ a ^ r a) = (∏ a : ι, (T a : ℝ) ^ r a) / (S : ℝ) ^ S := fun r hr => by
        simp only [p₀, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hr]
      have hL : multinomialProb S p₀ k *
            ((∏ a : ι, ((k a)! : ℝ)) * (∏ a : ι, ((T a)! : ℝ))) =
          ((S ! : ℝ) / (S : ℝ) ^ S) * ∏ a : ι, ((T a)! : ℝ) * (T a : ℝ) ^ k a := by
        rw [← mul_assoc, multinomialProb_mul_prod_factorial p₀ hk, hprod_div k hk,
          Finset.prod_mul_distrib]; ring
      have hR : multinomialProb S p₀ T *
            ((∏ a : ι, ((k a)! : ℝ)) * (∏ a : ι, ((T a)! : ℝ))) =
          ((S ! : ℝ) / (S : ℝ) ^ S) * ∏ a : ι, ((k a)! : ℝ) * (T a : ℝ) ^ T a := by
        rw [mul_comm (∏ a, ((k a)! : ℝ)), ← mul_assoc, multinomialProb_mul_prod_factorial p₀ hT,
          hprod_div T hT, Finset.prod_mul_distrib]; ring
      have hineq : ∏ a : ι, ((T a)! : ℝ) * (T a : ℝ) ^ k a ≤
          ∏ a : ι, ((k a)! : ℝ) * (T a : ℝ) ^ T a := by
        have hnat : ∏ a : ι, (T a)! * T a ^ k a ≤ ∏ a : ι, (k a)! * T a ^ T a :=
          Finset.prod_le_prod fun a _ => factorial_mul_pow_le (T a) (k a)
        simpa only [Nat.cast_prod, Nat.cast_mul, Nat.cast_pow] using
          (Nat.cast_le (α := ℝ)).mpr hnat
      have hmul := mul_le_mul_of_nonneg_left hineq
        (div_nonneg (Nat.cast_nonneg (S !)) (pow_nonneg hSpos.le S))
      rw [← hL, ← hR] at hmul
      exact le_of_mul_le_mul_right hmul hfac_pos
    have hsum1 := sum_multinomialProb_image (m := S) hp₀_sum
    have hle : (1 : ℝ) ≤ (#((Finset.univ : Finset (Fin S → ι)).image typeCount) : ℝ) *
        multinomialProb S p₀ T := by
      rw [← hsum1, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun k hk => ?_
      rcases Finset.mem_image.mp hk with ⟨x, _, rfl⟩
      exact hmax (typeCount x) (by simpa using sum_typeCount x)
    have hcardR : (#((Finset.univ : Finset (Fin S → ι)).image typeCount) : ℝ) ≤
        ((S : ℝ) + 1) ^ Fintype.card ι := by
      exact_mod_cast card_image_typeCount_le S ι
    exact hle.trans (mul_le_mul_of_nonneg_right hcardR
      (multinomialProb_nonneg (fun a => div_nonneg (Nat.cast_nonneg _) hSpos.le) T))

/-- Existence of a multinomial mode `k` for `Mult(m, p₀)`, with polynomial lower bound
`1 ≤ (m + 1)^|ι| * Pr[Mult(m, p₀) = k]` and coordinatewise deviation `|k_a - m p₀ a| ≤ |ι|`. -/
theorem exists_multinomial_mode {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {p₀ : ι → ℝ} (hp₀ : ∀ a, 0 ≤ p₀ a) (hsum : ∑ a : ι, p₀ a = 1) :
    ∃ k : ι → ℕ, (∑ a : ι, k a = m) ∧
      (1 ≤ ((m : ℝ) + 1) ^ Fintype.card ι * multinomialProb m p₀ k) ∧
      (∀ a : ι, |(k a : ℝ) - (m : ℝ) * p₀ a| ≤ (Fintype.card ι : ℝ)) := by
  let K := (Finset.univ : Finset (Fin m → ι)).image typeCount
  have hKne : K.Nonempty := by
    obtain ⟨a₀⟩ := ‹Nonempty ι›
    exact ⟨typeCount (fun _ : Fin m => a₀), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  obtain ⟨k, hkK, hkmax⟩ := Finset.exists_max_image K (multinomialProb m p₀) hKne
  rcases Finset.mem_image.mp hkK with ⟨x₀, _, rfl⟩
  set k := typeCount x₀
  have hk_sum : ∑ a : ι, k a = m := by simpa [k] using sum_typeCount x₀
  have hlb : 1 ≤ ((m : ℝ) + 1) ^ Fintype.card ι * multinomialProb m p₀ k := by
    have h1 := sum_multinomialProb_image (m := m) hsum
    have hle : (1 : ℝ) ≤ (#K : ℝ) * multinomialProb m p₀ k := by
      rw [← h1, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun T hT => hkmax T hT
    have hcardR : (#K : ℝ) ≤ ((m : ℝ) + 1) ^ Fintype.card ι := by
      exact_mod_cast card_image_typeCount_le m ι
    exact hle.trans (mul_le_mul_of_nonneg_right hcardR (multinomialProb_nonneg hp₀ k))
  have hpos : 0 < multinomialProb m p₀ k := by
    by_contra hle; push Not at hle
    have h0 : ((m : ℝ) + 1) ^ Fintype.card ι * multinomialProb m p₀ k ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
    linarith
  have hcross : ∀ a b : ι, (k b : ℝ) * p₀ a ≤ ((k a : ℝ) + 1) * p₀ b := fun a b => by
    by_cases hkb : k b = 0
    · simp only [hkb, Nat.cast_zero, zero_mul]; exact mul_nonneg (by positivity) (hp₀ b)
    · by_cases hab : a = b
      · subst hab; nlinarith [hp₀ a]
      · let k' : ι → ℕ := fun c => if c = a then k a + 1 else if c = b then k b - 1 else k c
        have hk'_sum : ∑ c : ι, k' c = m := by
          have hsub : (∑ c : ι, k' c) + 1 = (∑ c : ι, k c) + 1 := by
            have hkb1 : 1 ≤ k b := Nat.pos_of_ne_zero hkb
            have hpair : ∀ f : ι → ℕ, ∑ c : ι, f c =
                f a + f b + ∑ c ∈ (Finset.univ.erase a).erase b, f c := fun f => by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
                ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩),
                add_assoc]
            rw [hpair k', hpair k]
            have hrest : ∑ c ∈ (Finset.univ.erase a).erase b, k' c =
                ∑ c ∈ (Finset.univ.erase a).erase b, k c :=
              Finset.sum_congr rfl fun c hc => by
                have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
                have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
                simp [k', hca, hcb]
            rw [hrest]; simp only [k', ↓reduceIte, Ne.symm hab]; omega
          omega
        obtain ⟨x', hx'⟩ := exists_seq_typeCount hk'_sum
        have hk'K : k' ∈ K := Finset.mem_image.mpr ⟨x', Finset.mem_univ _, hx'⟩
        have hle := hkmax k' hk'K
        have hfac_eq : (∏ c : ι, ((k' c)! : ℝ)) * (k b : ℝ) =
            (∏ c : ι, ((k c)! : ℝ)) * ((k a : ℝ) + 1) := by
          have hpair : ∀ f : ι → ℝ, ∏ c : ι, f c =
              f a * f b * ∏ c ∈ (Finset.univ.erase a).erase b, f c := fun f => by
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
              ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩),
              mul_assoc]
          rw [hpair (fun c => ((k' c)! : ℝ)), hpair (fun c => ((k c)! : ℝ))]
          have hrest : ∏ c ∈ (Finset.univ.erase a).erase b, ((k' c)! : ℝ) =
              ∏ c ∈ (Finset.univ.erase a).erase b, ((k c)! : ℝ) :=
            Finset.prod_congr rfl fun c hc => by
              have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
              have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
              simp [k', hca, hcb]
          rw [hrest]
          simp only [k', ↓reduceIte, Ne.symm hab, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
            Nat.cast_one]
          have hkb_fac : (k b : ℝ) * (((k b - 1)! : ℕ) : ℝ) = ((k b)! : ℝ) := by
            have : k b * (k b - 1)! = (k b)! := by
              conv_rhs => rw [show k b = (k b - 1) + 1 by omega, Nat.factorial_succ]
              rw [show k b - 1 + 1 = k b by omega]
            exact_mod_cast this
          calc ((k a : ℝ) + 1) * ((k a)! : ℝ) * (((k b - 1)! : ℕ) : ℝ) *
                (∏ c ∈ (Finset.univ.erase a).erase b, ((k c)! : ℝ)) * (k b : ℝ)
              = ((k a)! : ℝ) * ((k b : ℝ) * (((k b - 1)! : ℕ) : ℝ)) *
                (∏ c ∈ (Finset.univ.erase a).erase b, ((k c)! : ℝ)) * ((k a : ℝ) + 1) := by ring
            _ = _ := by rw [hkb_fac]
        have hpow_eq : (∏ c : ι, p₀ c ^ k' c) * p₀ b = (∏ c : ι, p₀ c ^ k c) * p₀ a := by
          have hpair : ∀ f : ι → ℝ, ∏ c : ι, f c =
              f a * f b * ∏ c ∈ (Finset.univ.erase a).erase b, f c := fun f => by
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
              ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩),
              mul_assoc]
          rw [hpair (fun c => p₀ c ^ k' c), hpair (fun c => p₀ c ^ k c)]
          have hrest : ∏ c ∈ (Finset.univ.erase a).erase b, p₀ c ^ k' c =
              ∏ c ∈ (Finset.univ.erase a).erase b, p₀ c ^ k c :=
            Finset.prod_congr rfl fun c hc => by
              have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
              have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
              simp [k', hca, hcb]
          rw [hrest]; simp only [k', ↓reduceIte, Ne.symm hab, pow_succ]
          have hpb : p₀ b ^ (k b - 1) * p₀ b = p₀ b ^ k b := by
            rw [← pow_succ, show k b - 1 + 1 = k b by omega]
          calc p₀ a ^ k a * p₀ a * p₀ b ^ (k b - 1) *
                (∏ c ∈ (Finset.univ.erase a).erase b, p₀ c ^ k c) * p₀ b
              = p₀ a ^ k a * (p₀ b ^ (k b - 1) * p₀ b) *
                (∏ c ∈ (Finset.univ.erase a).erase b, p₀ c ^ k c) * p₀ a := by ring
            _ = _ := by rw [hpb]
        have h1 := multinomialProb_mul_prod_factorial p₀ hk'_sum
        have h2 := multinomialProb_mul_prod_factorial p₀ hk_sum
        have hprod_pos : 0 < ∏ c : ι, p₀ c ^ k c := by
          have hpos2 : 0 < (m ! : ℝ) * ∏ c : ι, p₀ c ^ k c := by
            rw [← h2]
            exact mul_pos hpos (Finset.prod_pos fun c _ => Nat.cast_pos.mpr (Nat.factorial_pos _))
          exact (mul_pos_iff_of_pos_left (Nat.cast_pos.mpr (Nat.factorial_pos m))).mp hpos2
        have hpb_pos : 0 < p₀ b := by
          by_contra hpb0
          have h0 : p₀ b = 0 := le_antisymm (not_lt.mp hpb0) (hp₀ b)
          have hzero : (∏ c : ι, p₀ c ^ k c) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ b) (by rw [h0, zero_pow hkb])
          linarith
        have hineq : (m ! : ℝ) * (∏ c : ι, p₀ c ^ k c) * ((k b : ℝ) * p₀ a) ≤
            (m ! : ℝ) * (∏ c : ι, p₀ c ^ k c) * (((k a : ℝ) + 1) * p₀ b) := by
          calc (m ! : ℝ) * (∏ c : ι, p₀ c ^ k c) * ((k b : ℝ) * p₀ a)
              = ((m ! : ℝ) * ((∏ c : ι, p₀ c ^ k c) * p₀ a)) * (k b : ℝ) := by ring
            _ = ((m ! : ℝ) * (∏ c : ι, p₀ c ^ k' c)) * (k b : ℝ) * p₀ b := by
                rw [← hpow_eq]; ring
            _ = multinomialProb m p₀ k' * ((∏ c : ι, ((k' c)! : ℝ)) * (k b : ℝ)) * p₀ b := by
                rw [← h1]; ring
            _ = multinomialProb m p₀ k' * ((∏ c : ι, ((k c)! : ℝ)) * ((k a : ℝ) + 1)) * p₀ b := by
                rw [hfac_eq]
            _ ≤ multinomialProb m p₀ k * ((∏ c : ι, ((k c)! : ℝ)) * ((k a : ℝ) + 1)) * p₀ b :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hle (by positivity)) hpb_pos.le
            _ = (multinomialProb m p₀ k * (∏ c : ι, ((k c)! : ℝ))) * (((k a : ℝ) + 1) * p₀ b) := by
                ring
            _ = (m ! : ℝ) * (∏ c : ι, p₀ c ^ k c) * (((k a : ℝ) + 1) * p₀ b) := by rw [h2]
        exact le_of_mul_le_mul_left hineq
          (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos m)) hprod_pos)
  refine ⟨k, hk_sum, hlb, fun a => abs_le.mpr ⟨?_, ?_⟩⟩
  · have hsum_b := Finset.sum_le_sum (s := (Finset.univ : Finset ι)) fun b _ => hcross a b
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← Nat.cast_sum, hk_sum, hsum, mul_one] at hsum_b
    have hcard1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
    linarith
  · have hsum_a := Finset.sum_le_sum (s := (Finset.univ : Finset ι)) fun c _ => hcross c a
    rw [← Finset.mul_sum, ← Finset.sum_mul, hsum, mul_one, Finset.sum_add_distrib,
      ← Nat.cast_sum, hk_sum, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] at hsum_a
    have hp1 : p₀ a ≤ 1 := by
      rw [← hsum]; exact Finset.single_le_sum (fun c _ => hp₀ c) (Finset.mem_univ a)
    nlinarith [hp₀ a]

end MultinomialBounds

/-! ### 3. Independent-pair representation (Lemma E.2) -/

section LemmaE2

/-- Symmetrized directed pair-type counts of a partial pairing `g` with half-edge types `τ`. -/
@[expose] def pairingPairCount {α ι : Type*} [Fintype α] [DecidableEq α] [DecidableEq ι]
    (g : Equiv.Perm α) (τ : α → ι) (u v : ι) : ℕ :=
  #(Finset.univ.filter fun x : α => g x ≠ x ∧ τ x = u ∧ τ (g x) = v)

/-- Unmatched single-type counts of a partial pairing `g` with half-edge types `τ`. -/
@[expose] def pairingSingleCount {α ι : Type*} [Fintype α] [DecidableEq α] [DecidableEq ι]
    (g : Equiv.Perm α) (τ : α → ι) (u : ι) : ℕ :=
  #(Finset.univ.filter fun x : α => g x = x ∧ τ x = u)

/-- Edge-weight product `∏_{e ∈ E(g)} M₀(τ_{e₁}, τ_{e₂})` for a partial pairing `g`. -/
@[expose] noncomputable def pairingWeight {α ι : Type*} [Fintype α] [DecidableEq α]
    (M₀ : ι → ι → ℝ) (hM₀ : ∀ a b, M₀ a b = M₀ b a) (τ : α → ι) (g : Equiv.Perm α) : ℝ :=
  ∏ e ∈ partialPairingEdges g,
    Sym2.lift ⟨fun x y : α => M₀ (τ x) (τ y), fun _ _ => hM₀ _ _⟩ e

/-- Symmetrized directed pair-type counts of `j` independent ordered pairs `a : Fin j → ι × ι`. -/
@[expose] def indepPairCount {j : ℕ} {ι : Type*} [DecidableEq ι]
    (a : Fin j → ι × ι) (u v : ι) : ℕ :=
  #(Finset.univ.filter fun k : Fin j => (a k).1 = u ∧ (a k).2 = v) +
  #(Finset.univ.filter fun k : Fin j => (a k).2 = u ∧ (a k).1 = v)

/-- Total type counts `T̃` of `j` ordered pairs `a` and `m` singletons `b`. -/
@[expose] def indepTotalCount {j m : ℕ} {ι : Type*} [DecidableEq ι]
    (a : Fin j → ι × ι) (b : Fin m → ι) (u : ι) : ℕ :=
  #(Finset.univ.filter fun k : Fin j => (a k).1 = u) +
  #(Finset.univ.filter fun k : Fin j => (a k).2 = u) +
  typeCount b u

/-- Joint probability mass of `j` independent `Qt`-pairs and `m` independent `p₀`-singletons. -/
@[expose] noncomputable def indepPairLaw {j m : ℕ} {ι : Type*}
    (Qt : ι → ι → ℝ) (p₀ : ι → ℝ) (a : Fin j → ι × ι) (b : Fin m → ι) : ℝ :=
  (∏ k : Fin j, Qt (a k).1 (a k).2) * (∏ r : Fin m, p₀ (b r))

/-- `indepPairLaw` sums to `1` when `Qt` and `p₀` sum to `1`. -/
theorem sum_indepPairLaw {j m : ℕ} {ι : Type*} [Fintype ι]
    {Qt : ι → ι → ℝ} {p₀ : ι → ℝ} (hQ : ∑ u : ι, ∑ v : ι, Qt u v = 1) (hp : ∑ u : ι, p₀ u = 1) :
    ∑ a : Fin j → ι × ι, ∑ b : Fin m → ι, indepPairLaw Qt p₀ a b = 1 := by
  simp only [indepPairLaw, ← Finset.mul_sum, ← Finset.sum_mul]
  have h1 : (∑ a : Fin j → ι × ι, ∏ k : Fin j, Qt (a k).1 (a k).2) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin j) (p : ι × ι) => Qt p.1 p.2)]
    refine Finset.prod_eq_one fun _ _ => ?_
    rw [Fintype.sum_prod_type]; exact hQ
  have h2 : (∑ b : Fin m → ι, ∏ r : Fin m, p₀ (b r)) = 1 := by
    rw [← Fintype.prod_sum]; simp [hp]
  rw [h1, h2, one_mul]

/-- Every `j`-edge partial pairing on `α` (with `|α| = S`) is induced by some ordering
`π : Fin S ≃ α`. -/
private lemma exists_order_of_isPartialPairingJ {α : Type*} [Fintype α] [DecidableEq α]
    {S j : ℕ} (hS : Fintype.card α = S) (hj : 2 * j ≤ S)
    {g : Equiv.Perm α} (hg : IsPartialPairingJ g j) :
    ∃ π : Fin S ≃ α, orderToPartialPairing j hj π = g := by
  have hE : Fintype.card (partialPairingEdges g) = j := by rw [Fintype.card_coe, hg.card_edges]
  let eE : Fin j ≃ partialPairingEdges g := (Fintype.equivFinOfCardEq hE).symm
  have hrep : ∀ k : Fin j, ∃ x : α, g x ≠ x ∧ s(x, g x) = (eE k).1 := fun k =>
    mem_partialPairingEdges_iff.mp (eE k).2
  choose rep hrep_ne hrep_eq using hrep
  have hrep_inj : ∀ k₁ k₂ : Fin j,
      (rep k₁ = rep k₂ → k₁ = k₂) ∧ (rep k₁ = g (rep k₂) → False) := fun k₁ k₂ => by
    constructor
    · intro h
      have hs : s(rep k₁, g (rep k₁)) = s(rep k₂, g (rep k₂)) := by rw [h]
      exact eE.injective (Subtype.ext (by rw [← hrep_eq k₁, ← hrep_eq k₂, hs]))
    · intro h
      have hs : s(rep k₁, g (rep k₁)) = s(rep k₂, g (rep k₂)) := by
        rw [h, hg.1 (rep k₂), Sym2.eq_swap]
      have hk : k₁ = k₂ := eE.injective (Subtype.ext (by rw [← hrep_eq k₁, ← hrep_eq k₂, hs]))
      subst hk; exact (hrep_ne k₁) h.symm
  let F := Finset.univ.filter fun x : α => g x = x
  have hF : Fintype.card F = S - 2 * j := by
    rw [Fintype.card_coe]
    have hsum : #(Finset.univ.filter fun x : α => g x ≠ x) + #F = S := by
      have hcf := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α))
        (fun x : α => g x ≠ x)
      simpa only [Finset.card_univ, hS, not_not, F] using hcf
    have := hg.2; omega
  let eF : Fin (S - 2 * j) ≃ F := (Fintype.equivFinOfCardEq hF).symm
  let f₀ : (Fin j × Bool) ⊕ Fin (S - 2 * j) → α
    | .inl (k, false) => rep k
    | .inl (k, true) => g (rep k)
    | .inr r => (eF r).1
  have hf₀_inj : Function.Injective f₀ := by
    rintro (⟨k₁, b₁⟩ | r₁) (⟨k₂, b₂⟩ | r₂) h
    · cases b₁ <;> cases b₂
      · exact congrArg (fun k => Sum.inl (k, false)) ((hrep_inj k₁ k₂).1 h)
      · exact False.elim ((hrep_inj k₁ k₂).2 h)
      · exact False.elim ((hrep_inj k₂ k₁).2 h.symm)
      · exact congrArg (fun k => Sum.inl (k, true)) ((hrep_inj k₁ k₂).1 (g.injective h))
    · have hfix : g (eF r₂).1 = (eF r₂).1 := (Finset.mem_filter.mp (eF r₂).2).2
      cases b₁
      · exact False.elim (hrep_ne k₁ (by simpa [f₀, h] using hfix))
      · have h1 : g (rep k₁) = (eF r₂).1 := h
        have h2 : rep k₁ = (eF r₂).1 := by rw [← hg.1 (rep k₁), h1, hfix]
        exact False.elim (hrep_ne k₁ (h1.trans h2.symm))
    · have hfix : g (eF r₁).1 = (eF r₁).1 := (Finset.mem_filter.mp (eF r₁).2).2
      cases b₂
      · exact False.elim (hrep_ne k₂ (by simpa [f₀, ← h] using hfix))
      · have h1 : g (rep k₂) = (eF r₁).1 := h.symm
        have h2 : rep k₂ = (eF r₁).1 := by rw [← hg.1 (rep k₂), h1, hfix]
        exact False.elim (hrep_ne k₂ (h1.trans h2.symm))
    · exact congrArg Sum.inr (eF.injective (Subtype.ext h))
  have hcard₀ : Fintype.card ((Fin j × Bool) ⊕ Fin (S - 2 * j)) = Fintype.card α := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      Fintype.card_fin, hS]; omega
  let e₀ : (Fin j × Bool) ⊕ Fin (S - 2 * j) ≃ α :=
    Equiv.ofBijective f₀ ((Fintype.bijective_iff_injective_and_card f₀).mpr ⟨hf₀_inj, hcard₀⟩)
  let π : Fin S ≃ α := (splitIdxEquiv S j hj).symm.trans e₀
  refine ⟨π, Equiv.ext fun x => ?_⟩
  obtain ⟨z, rfl⟩ := e₀.surjective x
  have htr : (splitIdxEquiv S j hj).trans π = e₀ := by ext y; simp [π]
  rw [orderToPartialPairing, htr, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rcases z with ⟨k, b⟩ | r
  · cases b
    · simp [swapPairPerm, e₀, f₀]
    · simp only [swapPairPerm, Equiv.coe_fn_mk, Bool.not_true, e₀, Equiv.ofBijective_apply, f₀]
      exact (hg.1 (rep k)).symm
  · simp only [swapPairPerm, Equiv.coe_fn_mk, e₀, Equiv.ofBijective_apply, f₀]
    exact ((Finset.mem_filter.mp (eF r).2).2).symm

/-- Averaging over `partialPairingFinset α j` equals averaging over orderings `π : Fin S ≃ α`
via `orderToPartialPairing j hj`. -/
theorem avg_partialPairingFinset_eq_avg_order {α : Type*} [Fintype α] [DecidableEq α]
    {S j : ℕ} (hS : Fintype.card α = S) (hj : 2 * j ≤ S) (F : Equiv.Perm α → ℝ) :
    (#(partialPairingFinset α j) : ℝ)⁻¹ * ∑ g ∈ partialPairingFinset α j, F g =
      (#(Finset.univ : Finset (Fin S ≃ α)) : ℝ)⁻¹ *
        ∑ π : Fin S ≃ α, F (orderToPartialPairing j hj π) := by
  let g₀ := orderToPartialPairing j hj (Fintype.equivFinOfCardEq hS).symm
  set c := #((Finset.univ : Finset (Fin S ≃ α)).filter fun π => orderToPartialPairing j hj π = g₀)
  have hc : 0 < c := Finset.card_pos.mpr
    ⟨(Fintype.equivFinOfCardEq hS).symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hfib : ∀ g ∈ partialPairingFinset α j,
      #((Finset.univ : Finset (Fin S ≃ α)).filter
        fun π => orderToPartialPairing j hj π = g) = c := by
    intro g hg
    obtain ⟨πg, hπg⟩ := exists_order_of_isPartialPairingJ hS hj (mem_partialPairingFinset.mp hg)
    let e : Equiv.Perm α := πg.symm.trans (Fintype.equivFinOfCardEq hS).symm
    have hconj : ∀ (π : Fin S ≃ α) (e' : Equiv.Perm α),
        orderToPartialPairing j hj (π.trans e') = e'.permCongr (orderToPartialPairing j hj π) := by
      intro π e'; ext x; simp [orderToPartialPairing, Equiv.permCongr_apply]
    refine Finset.card_bij (fun π _ => π.trans e)
      (fun π hπ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [hconj, (Finset.mem_filter.mp hπ).2, ← hπg]
        ext x; simp [g₀, orderToPartialPairing, e, Equiv.permCongr_apply]⟩)
      (fun π₁ _ π₂ _ h => by ext i; exact e.injective (Equiv.congr_fun h i))
      (fun π hπ => ⟨π.trans e.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [hconj, (Finset.mem_filter.mp hπ).2, ← hπg]
        ext x; simp [g₀, orderToPartialPairing, e, Equiv.permCongr_apply]⟩, by ext i; simp⟩)
  exact (avg_comp_of_const_fiber hc
    (fun π _ => mem_partialPairingFinset.mpr (isPartialPairingJ_orderToPartialPairing j hj π))
    hfib F).symm

/-- Canonical bijection splitting `x : Fin S → ι` into `j` ordered pairs and `S - 2*j`
singletons via `splitIdxEquiv`. -/
private def splitSeqEquiv (S j : ℕ) (hj : 2 * j ≤ S) (ι : Type*) :
    (Fin S → ι) ≃ (Fin j → ι × ι) × (Fin (S - 2 * j) → ι) where
  toFun x :=
    (fun k => (x (splitIdxEquiv S j hj (.inl (k, false))),
      x (splitIdxEquiv S j hj (.inl (k, true)))),
    fun r => x (splitIdxEquiv S j hj (.inr r)))
  invFun ab i :=
    match (splitIdxEquiv S j hj).symm i with
    | .inl (k, false) => (ab.1 k).1
    | .inl (k, true) => (ab.1 k).2
    | .inr r => ab.2 r
  left_inv x := funext fun i => by
    dsimp only
    generalize h : (splitIdxEquiv S j hj).symm i = z
    have hi : i = splitIdxEquiv S j hj z := by rw [← h, Equiv.apply_symm_apply]
    rcases z with ⟨k, b⟩ | r
    · cases b <;> simp [hi]
    · simp [hi]
  right_inv ab := Prod.ext
    (funext fun k => Prod.ext (by simp) (by simp))
    (funext fun r => by simp)

private lemma orderToPartialPairing_counts_and_weight {α ι : Type*} [Fintype α] [DecidableEq α]
    [DecidableEq ι] {S j : ℕ} (hj : 2 * j ≤ S)
    (M₀ : ι → ι → ℝ) (hM₀ : ∀ a b, M₀ a b = M₀ b a) (τ : α → ι) (π : Fin S ≃ α) :
    let ab := splitSeqEquiv S j hj ι (τ ∘ π)
    pairingPairCount (orderToPartialPairing j hj π) τ = indepPairCount ab.1 ∧
    pairingSingleCount (orderToPartialPairing j hj π) τ = typeCount ab.2 ∧
    pairingWeight M₀ hM₀ τ (orderToPartialPairing j hj π) =
      ∏ k : Fin j, M₀ (ab.1 k).1 (ab.1 k).2 := by
  intro ab
  let e : (Fin j × Bool) ⊕ Fin (S - 2 * j) ≃ α := (splitIdxEquiv S j hj).trans π
  set g := orderToPartialPairing j hj π
  have hge : ∀ z, g (e z) = e (swapPairPerm j (S - 2 * j) z) := fun z => by
    simp [g, orderToPartialPairing, e, Equiv.permCongr_apply]
  refine ⟨funext fun u => funext fun v => ?_, funext fun u => ?_, ?_⟩
  · simp only [pairingPairCount, indepPairCount]
    have hbij : #(Finset.univ.filter fun x : α => g x ≠ x ∧ τ x = u ∧ τ (g x) = v) =
        #(Finset.univ.filter fun z : (Fin j × Bool) ⊕ Fin (S - 2 * j) =>
          swapPairPerm j (S - 2 * j) z ≠ z ∧ τ (e z) = u ∧
            τ (e (swapPairPerm j (S - 2 * j) z)) = v) :=
      Finset.card_bij (fun x _ => e.symm x)
        (fun x hx => by
          rcases Finset.mem_filter.mp hx with ⟨_, h1, h2, h3⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, by simpa using h2, ?_⟩
          · intro heq; exact h1 (by have := hge (e.symm x); simpa [heq] using this)
          · rw [← hge (e.symm x)]; simpa using h3)
        (fun _ _ _ _ h => e.symm.injective h)
        (fun z hz => ⟨e z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rcases Finset.mem_filter.mp hz with ⟨_, h1, h2, h3⟩
          exact ⟨fun h => h1 (e.injective (by rw [← hge z, h])), h2, by rwa [hge z]⟩⟩,
          e.symm_apply_apply z⟩)
    rw [hbij]
    have hdisj : Disjoint
        ((Finset.univ.filter fun k : Fin j => (ab.1 k).1 = u ∧ (ab.1 k).2 = v).image
          fun k => (Sum.inl (k, false) : (Fin j × Bool) ⊕ Fin (S - 2 * j)))
        ((Finset.univ.filter fun k : Fin j => (ab.1 k).2 = u ∧ (ab.1 k).1 = v).image
          fun k => (Sum.inl (k, true) : (Fin j × Bool) ⊕ Fin (S - 2 * j))) := by
      refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
      rcases Finset.mem_image.mp hz1 with ⟨k₁, _, rfl⟩
      rcases Finset.mem_image.mp hz2 with ⟨k₂, _, h⟩
      cases h
    have hunion : (Finset.univ.filter fun z : (Fin j × Bool) ⊕ Fin (S - 2 * j) =>
          swapPairPerm j (S - 2 * j) z ≠ z ∧ τ (e z) = u ∧
            τ (e (swapPairPerm j (S - 2 * j) z)) = v) =
        ((Finset.univ.filter fun k : Fin j => (ab.1 k).1 = u ∧ (ab.1 k).2 = v).image
          fun k => Sum.inl (k, false)) ∪
        ((Finset.univ.filter fun k : Fin j => (ab.1 k).2 = u ∧ (ab.1 k).1 = v).image
          fun k => Sum.inl (k, true)) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
      rcases z with ⟨k, b⟩ | r
      · cases b <;> simp [swapPairPerm, ab, splitSeqEquiv, e]
      · simp [swapPairPerm]
    rw [hunion, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl),
      Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl)]
  · simp only [pairingSingleCount, typeCount]
    refine (Finset.card_bij (fun r _ => e (.inr r))
      (fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hge]; rfl,
        (Finset.mem_filter.mp hr).2⟩)
      (fun _ _ _ _ h => Sum.inr.inj (e.injective h))
      fun x hx => ?_).symm
    rcases Finset.mem_filter.mp hx with ⟨_, hfix, hτ⟩
    cases h : e.symm x with
    | inr r =>
      have hx' : e (.inr r) = x := by rw [← h, Equiv.apply_symm_apply]
      refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hx'⟩
      change τ (e (.inr r)) = u; rw [hx', hτ]
    | inl p =>
      rcases p with ⟨k, b⟩
      have hx' : e (.inl (k, b)) = x := by rw [← h, Equiv.apply_symm_apply]
      have h2 := hge (.inl (k, b))
      rw [hx', hfix, ← hx'] at h2
      have h3 := e.injective h2
      cases b <;> simp [swapPairPerm] at h3
  · rw [pairingWeight]
    refine (Finset.prod_nbij (fun k : Fin j => s(e (.inl (k, false)), e (.inl (k, true))))
      ?_ ?_ ?_ ?_).symm
    · intro k _
      refine Finset.mem_coe.mpr (mem_partialPairingEdges_iff.mpr
        ⟨e (.inl (k, false)), ?_, by rw [hge]; rfl⟩)
      rw [hge]; intro h; have := e.injective h; simp [swapPairPerm] at this
    · intro k₁ _ k₂ _ h
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · have := e.injective h1; cases this; rfl
      · have := e.injective h1; cases this
    · intro ed hed
      rcases mem_partialPairingEdges_iff.mp (Finset.mem_coe.mp hed) with ⟨x, hx, rfl⟩
      obtain ⟨z, rfl⟩ := e.surjective x
      rcases z with ⟨k, b⟩ | r
      · refine ⟨k, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
        cases b
        · rw [hge]; rfl
        · rw [hge, Sym2.eq_swap]; rfl
      · exact False.elim (hx (by rw [hge]; rfl))
    · intro k _; simp [ab, splitSeqEquiv, e]

private lemma splitSeqEquiv_totalCount_and_prod {S j : ℕ} (hj : 2 * j ≤ S)
    {ι : Type*} [DecidableEq ι] (p₀ : ι → ℝ) (x : Fin S → ι) :
    let ab := splitSeqEquiv S j hj ι x
    indepTotalCount ab.1 ab.2 = typeCount x ∧
    (∏ i : Fin S, p₀ (x i)) =
      (∏ k : Fin j, p₀ (ab.1 k).1 * p₀ (ab.1 k).2) * (∏ r : Fin (S - 2 * j), p₀ (ab.2 r)) := by
  intro ab
  let e := splitIdxEquiv S j hj
  constructor
  · funext u; simp only [indepTotalCount, typeCount]
    have hbij : #(Finset.univ.filter fun i : Fin S => x i = u) =
        #(Finset.univ.filter fun z : (Fin j × Bool) ⊕ Fin (S - 2 * j) => x (e z) = u) :=
      Finset.card_bij (fun i _ => e.symm i)
        (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa using (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ _ _ h => e.symm.injective h)
        (fun z hz => ⟨e z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩,
          e.symm_apply_apply z⟩)
    rw [hbij]
    let A1 := (Finset.univ.filter fun k : Fin j => (ab.1 k).1 = u).image
      fun k => (Sum.inl (k, false) : (Fin j × Bool) ⊕ Fin (S - 2 * j))
    let A2 := (Finset.univ.filter fun k : Fin j => (ab.1 k).2 = u).image
      fun k => (Sum.inl (k, true) : (Fin j × Bool) ⊕ Fin (S - 2 * j))
    let A3 := (Finset.univ.filter fun r : Fin (S - 2 * j) => ab.2 r = u).image
      fun r => (Sum.inr r : (Fin j × Bool) ⊕ Fin (S - 2 * j))
    have hd12 : Disjoint A1 A2 := Finset.disjoint_left.mpr fun z h1 h2 => by
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
    have hd123 : Disjoint (A1 ∪ A2) A3 := Finset.disjoint_left.mpr fun z h1 h2 => by
      rcases Finset.mem_image.mp h2 with ⟨_, _, rfl⟩
      rcases Finset.mem_union.mp h1 with h | h <;>
        (rcases Finset.mem_image.mp h with ⟨_, _, h'⟩; cases h')
    have hunion : (Finset.univ.filter fun z : (Fin j × Bool) ⊕ Fin (S - 2 * j) => x (e z) = u) =
        (A1 ∪ A2) ∪ A3 := by
      ext z
      simp only [A1, A2, A3, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_image]
      rcases z with ⟨k, b⟩ | r
      · cases b <;> simp [ab, splitSeqEquiv, e]
      · simp [ab, splitSeqEquiv, e]
    rw [hunion, Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12,
      Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl),
      Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl),
      Finset.card_image_of_injective _ Sum.inr_injective]
  · rw [← Fintype.prod_equiv e (fun z => p₀ (x (e z))) (fun i => p₀ (x i)) (fun _ => rfl),
      Fintype.prod_sum_type, Fintype.prod_prod_type]
    congr 1
    exact Finset.prod_congr rfl fun k _ => by simp [ab, splitSeqEquiv, e, mul_comm]

/-- **Lemma E.2 (`lem:independent-pair-representation`, identity)**: exact independent-pair
representation for any event `A` determined by the pair-type and single-type counts. -/
theorem lemma_E2_independent_pair_representation {α ι : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι] {S j : ℕ} (hS : Fintype.card α = S) (hj : 2 * j ≤ S)
    (τ : α → ι) (p₀ : ι → ℝ) (hp₀ : ∀ a : ι, 0 < typeCount τ a → p₀ a ≠ 0)
    (M₀ : ι → ι → ℝ) (hM₀ : ∀ a b, M₀ a b = M₀ b a)
    (hγ : (∑ u : ι, ∑ v : ι, p₀ u * p₀ v * M₀ u v) ≠ 0)
    (A : (ι → ι → ℕ) → (ι → ℕ) → Prop) [∀ P U, Decidable (A P U)] :
    let γ₀ := ∑ u : ι, ∑ v : ι, p₀ u * p₀ v * M₀ u v
    let Qt : ι → ι → ℝ := fun u v => p₀ u * p₀ v * M₀ u v / γ₀
    (#(partialPairingFinset α j) : ℝ)⁻¹ *
        ∑ g ∈ partialPairingFinset α j,
          (if A (pairingPairCount g τ) (pairingSingleCount g τ) then
            pairingWeight M₀ hM₀ τ g else 0) =
      γ₀ ^ j *
        (∑ a : Fin j → ι × ι, ∑ b : Fin (S - 2 * j) → ι,
          if A (indepPairCount a) (typeCount b) ∧ indepTotalCount a b = typeCount τ
          then indepPairLaw Qt p₀ a b else 0) /
        multinomialProb S p₀ (typeCount τ) := by
  intro γ₀ Qt
  let G : (Fin S → ι) → ℝ := fun x =>
    let ab := splitSeqEquiv S j hj ι x
    if A (indepPairCount ab.1) (typeCount ab.2) then
      ∏ k : Fin j, M₀ (ab.1 k).1 (ab.1 k).2 else 0
  have h1 := avg_partialPairingFinset_eq_avg_order hS hj
    (fun g => if A (pairingPairCount g τ) (pairingSingleCount g τ) then
      pairingWeight M₀ hM₀ τ g else 0)
  have h2 : ∑ π : Fin S ≃ α,
        (if A (pairingPairCount (orderToPartialPairing j hj π) τ)
            (pairingSingleCount (orderToPartialPairing j hj π) τ) then
          pairingWeight M₀ hM₀ τ (orderToPartialPairing j hj π) else 0) =
      ∑ π : Fin S ≃ α, G (τ ∘ π) :=
    Finset.sum_congr rfl fun π _ => by
      obtain ⟨hP, hU, hW⟩ := orderToPartialPairing_counts_and_weight hj M₀ hM₀ τ π
      dsimp only [G]
      set ab := splitSeqEquiv S j hj ι (τ ∘ π)
      by_cases hA : A (indepPairCount ab.1) (typeCount ab.2)
      · have hA' : A (pairingPairCount (orderToPartialPairing j hj π) τ)
            (pairingSingleCount (orderToPartialPairing j hj π) τ) := by rw [hP, hU]; exact hA
        simp only [hA, hA', ↓reduceIte, hW]
      · have hA' : ¬ A (pairingPairCount (orderToPartialPairing j hj π) τ)
            (pairingSingleCount (orderToPartialPairing j hj π) τ) := by rw [hP, hU]; exact hA
        simp only [hA, hA', ↓reduceIte]
  let ST := Finset.univ.filter fun x : Fin S → ι => typeCount x = typeCount τ
  have hcpos : 0 < ∏ a : ι, (typeCount τ a)! :=
    Finset.prod_pos fun a _ => Nat.factorial_pos _
  have h3 : (#(Finset.univ : Finset (Fin S ≃ α)) : ℝ)⁻¹ * ∑ π : Fin S ≃ α, G (τ ∘ π) =
      (#ST : ℝ)⁻¹ * ∑ x ∈ ST, G x :=
    avg_comp_of_const_fiber (s := (Finset.univ : Finset (Fin S ≃ α))) (t := ST)
      (f := fun π : Fin S ≃ α => τ ∘ π) hcpos
      (fun π _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun a => by
        simp only [typeCount]
        exact Finset.card_bij (fun i _ => π i)
          (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ _ _ h => π.injective h)
          (fun u hu => ⟨π.symm u, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hu).2⟩,
            π.apply_symm_apply u⟩)⟩)
      (fun x hx => card_order_fiber_typeCount hS τ (Finset.mem_filter.mp hx).2) G
  have hPconst : ∀ x ∈ ST, (∏ i : Fin S, p₀ (x i)) = ∏ a : ι, p₀ a ^ typeCount τ a := fun x hx => by
    rw [← Finset.prod_fiberwise_of_maps_to (t := Finset.univ) (g := x)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2], Finset.prod_const]
    exact congrArg (p₀ a ^ ·) (congrFun (Finset.mem_filter.mp hx).2 a)
  have hPne : (∏ a : ι, p₀ a ^ typeCount τ a) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a _ => by
      by_cases h0 : typeCount τ a = 0
      · simp [h0]
      · exact pow_ne_zero _ (hp₀ a (Nat.pos_of_ne_zero h0))
  have hmult : multinomialProb S p₀ (typeCount τ) = (#ST : ℝ) * ∏ a : ι, p₀ a ^ typeCount τ a := by
    rw [multinomialProb, Finset.sum_congr rfl hPconst, Finset.sum_const, nsmul_eq_mul]
  have h4 : (#ST : ℝ)⁻¹ * ∑ x ∈ ST, G x =
      (∑ x ∈ ST, (∏ i : Fin S, p₀ (x i)) * G x) / multinomialProb S p₀ (typeCount τ) := by
    have hsumP : ∑ x ∈ ST, (∏ i : Fin S, p₀ (x i)) * G x =
        (∏ a : ι, p₀ a ^ typeCount τ a) * ∑ x ∈ ST, G x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x hx => by rw [hPconst x hx]
    rw [hsumP, hmult, mul_comm (#ST : ℝ), mul_div_mul_left _ _ hPne, div_eq_inv_mul]
  have h5 : ∑ x ∈ ST, (∏ i : Fin S, p₀ (x i)) * G x =
      γ₀ ^ j * ∑ a : Fin j → ι × ι, ∑ b : Fin (S - 2 * j) → ι,
        if A (indepPairCount a) (typeCount b) ∧ indepTotalCount a b = typeCount τ
        then indepPairLaw Qt p₀ a b else 0 := by
    rw [Finset.sum_filter, ← Fintype.sum_prod_type', Finset.mul_sum,
      ← Equiv.sum_comp (splitSeqEquiv S j hj ι)]
    refine Finset.sum_congr rfl fun x _ => ?_
    obtain ⟨hcnt, hprod⟩ := splitSeqEquiv_totalCount_and_prod hj p₀ x
    set ab := splitSeqEquiv S j hj ι x
    have hG : G x = if A (indepPairCount ab.1) (typeCount ab.2) then
        ∏ k : Fin j, M₀ (ab.1 k).1 (ab.1 k).2 else 0 := rfl
    by_cases hT : typeCount x = typeCount τ
    · have hT' : indepTotalCount ab.1 ab.2 = typeCount τ := hcnt.trans hT
      by_cases hA : A (indepPairCount ab.1) (typeCount ab.2)
      · simp only [hT, hT', hA, and_self, ↓reduceIte, hprod, hG, indepPairLaw, Qt]
        have hQprod : γ₀ ^ j * (∏ k : Fin j, p₀ (ab.1 k).1 * p₀ (ab.1 k).2 *
              M₀ (ab.1 k).1 (ab.1 k).2 / γ₀) =
            (∏ k : Fin j, p₀ (ab.1 k).1 * p₀ (ab.1 k).2) *
              ∏ k : Fin j, M₀ (ab.1 k).1 (ab.1 k).2 := by
          rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin,
            mul_div_cancel₀ _ (pow_ne_zero j hγ), Finset.prod_mul_distrib]
        calc (∏ k : Fin j, p₀ (ab.1 k).1 * p₀ (ab.1 k).2) * (∏ r, p₀ (ab.2 r)) *
              (∏ k : Fin j, M₀ (ab.1 k).1 (ab.1 k).2)
            = ((∏ k : Fin j, p₀ (ab.1 k).1 * p₀ (ab.1 k).2) *
                (∏ k : Fin j, M₀ (ab.1 k).1 (ab.1 k).2)) * ∏ r, p₀ (ab.2 r) := by ring
          _ = γ₀ ^ j * ((∏ k : Fin j, p₀ (ab.1 k).1 * p₀ (ab.1 k).2 *
                M₀ (ab.1 k).1 (ab.1 k).2 / γ₀) * ∏ r, p₀ (ab.2 r)) := by rw [← hQprod]; ring
      · simp only [hT, hA, false_and, ↓reduceIte, hG, mul_zero]
    · have hT' : indepTotalCount ab.1 ab.2 ≠ typeCount τ := fun h => hT (hcnt.symm.trans h)
      simp only [hT, hT', and_false, ↓reduceIte, mul_zero]
  rw [h1, h2, h3, h4, h5, mul_div_assoc]

/-- **Lemma E.2 (`lem:independent-pair-representation`, upper bound)**: with empirical law
`p₀ = typeCount τ / S`, the weighted partial-pairing probability is at most
`(S + 1)^|ι| * γ₀^j * Pr[A]` in the independent-pair experiment. -/
theorem lemma_E2_upper_bound {α ι : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι] {S j : ℕ} (hS : Fintype.card α = S) (hj : 2 * j ≤ S)
    (τ : α → ι) (M₀ : ι → ι → ℝ) (hM₀ : ∀ a b, M₀ a b = M₀ b a) (hM₀_nn : ∀ a b, 0 ≤ M₀ a b)
    (hγ_pos : 0 < ∑ u : ι, ∑ v : ι,
      ((typeCount τ u : ℝ) / (S : ℝ)) * ((typeCount τ v : ℝ) / (S : ℝ)) * M₀ u v)
    (A : (ι → ι → ℕ) → (ι → ℕ) → Prop) [∀ P U, Decidable (A P U)] :
    let p₀ : ι → ℝ := fun a => (typeCount τ a : ℝ) / (S : ℝ)
    let γ₀ := ∑ u : ι, ∑ v : ι, p₀ u * p₀ v * M₀ u v
    let Qt : ι → ι → ℝ := fun u v => p₀ u * p₀ v * M₀ u v / γ₀
    (#(partialPairingFinset α j) : ℝ)⁻¹ *
        ∑ g ∈ partialPairingFinset α j,
          (if A (pairingPairCount g τ) (pairingSingleCount g τ) then
            pairingWeight M₀ hM₀ τ g else 0) ≤
      ((S : ℝ) + 1) ^ Fintype.card ι * γ₀ ^ j *
        ∑ a : Fin j → ι × ι, ∑ b : Fin (S - 2 * j) → ι,
          if A (indepPairCount a) (typeCount b) then indepPairLaw Qt p₀ a b else 0 := by
  intro p₀ γ₀ Qt
  have hSpos : 0 < S := by
    by_contra h0; push Not at h0
    have hS0 : S = 0 := Nat.eq_zero_of_le_zero h0
    have : γ₀ = 0 := by simp [γ₀, p₀, hS0]
    linarith
  have hp₀_nn : ∀ a, 0 ≤ p₀ a := fun a => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hp₀_pos : ∀ a, 0 < typeCount τ a → p₀ a ≠ 0 := fun a ha =>
    div_ne_zero (Nat.cast_ne_zero.mpr ha.ne') (Nat.cast_ne_zero.mpr hSpos.ne')
  have hQ_nn : ∀ u v, 0 ≤ Qt u v := fun u v =>
    div_nonneg (mul_nonneg (mul_nonneg (hp₀_nn u) (hp₀_nn v)) (hM₀_nn u v)) hγ_pos.le
  have hlaw_nn : ∀ (a : Fin j → ι × ι) (b : Fin (S - 2 * j) → ι),
      0 ≤ indepPairLaw Qt p₀ a b := fun a b =>
    mul_nonneg (Finset.prod_nonneg fun k _ => hQ_nn _ _) (Finset.prod_nonneg fun r _ => hp₀_nn _)
  rw [lemma_E2_independent_pair_representation hS hj τ p₀ hp₀_pos M₀ hM₀ hγ_pos.ne' A]
  have hsumT : ∑ a : ι, typeCount τ a = S := (sum_typeCount τ).trans hS
  have hlb := multinomialProb_self_ge hsumT
  have hm_pos : 0 < multinomialProb S p₀ (typeCount τ) := by
    by_contra hle; push Not at hle
    have : ((S : ℝ) + 1) ^ Fintype.card ι * multinomialProb S p₀ (typeCount τ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
    linarith
  have hnum : (∑ a : Fin j → ι × ι, ∑ b : Fin (S - 2 * j) → ι,
        if A (indepPairCount a) (typeCount b) ∧ indepTotalCount a b = typeCount τ
        then indepPairLaw Qt p₀ a b else 0) ≤
      ∑ a : Fin j → ι × ι, ∑ b : Fin (S - 2 * j) → ι,
        if A (indepPairCount a) (typeCount b) then indepPairLaw Qt p₀ a b else 0 :=
    Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
      by_cases hA : A (indepPairCount a) (typeCount b) <;>
        by_cases hT : indepTotalCount a b = typeCount τ <;> simp [hA, hT, hlaw_nn a b]
  have hnum_nn : 0 ≤ ∑ a : Fin j → ι × ι, ∑ b : Fin (S - 2 * j) → ι,
      if A (indepPairCount a) (typeCount b) then indepPairLaw Qt p₀ a b else 0 :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by
      split_ifs <;> [exact hlaw_nn a b; exact le_rfl]
  rw [div_le_iff₀ hm_pos]
  calc γ₀ ^ j * (∑ a : Fin j → ι × ι, ∑ b : Fin (S - 2 * j) → ι,
          if A (indepPairCount a) (typeCount b) ∧ indepTotalCount a b = typeCount τ
          then indepPairLaw Qt p₀ a b else 0)
      ≤ γ₀ ^ j * (∑ a : Fin j → ι × ι, ∑ b : Fin (S - 2 * j) → ι,
          if A (indepPairCount a) (typeCount b) then indepPairLaw Qt p₀ a b else 0) :=
        mul_le_mul_of_nonneg_left hnum (pow_nonneg hγ_pos.le j)
    _ = 1 * (γ₀ ^ j * (∑ a : Fin j → ι × ι, ∑ b : Fin (S - 2 * j) → ι,
          if A (indepPairCount a) (typeCount b) then indepPairLaw Qt p₀ a b else 0)) := by ring
    _ ≤ (((S : ℝ) + 1) ^ Fintype.card ι * multinomialProb S p₀ (typeCount τ)) *
        (γ₀ ^ j * (∑ a : Fin j → ι × ι, ∑ b : Fin (S - 2 * j) → ι,
          if A (indepPairCount a) (typeCount b) then indepPairLaw Qt p₀ a b else 0)) :=
        mul_le_mul_of_nonneg_right hlb (mul_nonneg (pow_nonneg hγ_pos.le j) hnum_nn)
    _ = ((S : ℝ) + 1) ^ Fintype.card ι * γ₀ ^ j *
        (∑ a : Fin j → ι × ι, ∑ b : Fin (S - 2 * j) → ι,
          if A (indepPairCount a) (typeCount b) then indepPairLaw Qt p₀ a b else 0) *
        multinomialProb S p₀ (typeCount τ) := by ring

/-- If `γ₀ = ∑_{u,v} (T_u / S)(T_v / S) M₀(u, v) = 0` with `M₀ ≥ 0` and `j ≥ 1`, then every
`j`-edge partial pairing has zero weight. -/
theorem pairingWeight_eq_zero_of_gamma_eq_zero {α ι : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι] {S j : ℕ} (hS : Fintype.card α = S) (hj : 1 ≤ j)
    (τ : α → ι) (M₀ : ι → ι → ℝ) (hM₀ : ∀ a b, M₀ a b = M₀ b a) (hM₀_nn : ∀ a b, 0 ≤ M₀ a b)
    (hγ0 : (∑ u : ι, ∑ v : ι,
      ((typeCount τ u : ℝ) / (S : ℝ)) * ((typeCount τ v : ℝ) / (S : ℝ)) * M₀ u v) = 0)
    {g : Equiv.Perm α} (hg : IsPartialPairingJ g j) :
    pairingWeight M₀ hM₀ τ g = 0 := by
  have hEne : (partialPairingEdges g).Nonempty := Finset.card_pos.mp (by rw [hg.card_edges]; omega)
  obtain ⟨e, he⟩ := hEne
  rcases mem_partialPairingEdges_iff.mp he with ⟨x, _, rfl⟩
  have hSpos : 0 < S := hS ▸ Fintype.card_pos_iff.mpr ⟨x⟩
  have htx : 0 < typeCount τ (τ x) := Finset.card_pos.mpr
    ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have htgx : 0 < typeCount τ (τ (g x)) := Finset.card_pos.mpr
    ⟨g x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hterm0 : ((typeCount τ (τ x) : ℝ) / (S : ℝ)) *
      ((typeCount τ (τ (g x)) : ℝ) / (S : ℝ)) * M₀ (τ x) (τ (g x)) = 0 := by
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
      mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) (hM₀_nn u v)).mp hγ0
      (τ x) (Finset.mem_univ _)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun v _ =>
      mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) (hM₀_nn _ v)).mp h1
      (τ (g x)) (Finset.mem_univ _)
  have hp1 : (0 : ℝ) < (typeCount τ (τ x) : ℝ) / (S : ℝ) :=
    div_pos (Nat.cast_pos.mpr htx) (Nat.cast_pos.mpr hSpos)
  have hp2 : (0 : ℝ) < (typeCount τ (τ (g x)) : ℝ) / (S : ℝ) :=
    div_pos (Nat.cast_pos.mpr htgx) (Nat.cast_pos.mpr hSpos)
  have hM0 : M₀ (τ x) (τ (g x)) = 0 := (mul_eq_zero.mp hterm0).resolve_left (mul_pos hp1 hp2).ne'
  exact Finset.prod_eq_zero he (by simp [hM0])

end LemmaE2

end Papers.arxiv_2610_40510
