module

/-
Source paper: Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold",
arXiv:2610.40510v2 (2026), Section 5.1 (Definition 5.2) and Appendix D.1 (spectral positivity and
determinant identity for Lemmas D.1–D.3).
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2610_40510.SpinModels

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Profile Rate Function, Pinsker Inequality, and Local Spectral Positivity (Core)

Core infrastructure for Definition 5.2 (`def:profiles-bethe-rates`) and Appendix D.1
(Lemmas D.1–D.3) of Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
*Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold*
(arXiv:2610.40510v2).

## Main declarations

* `empiricalVertexDist`, `empiricalEdgeDistGraph`, `empiricalEdgeDistPairing`, `IsEdgeMarginal`,
  `IsFeasibleRealProfile`, `finKLDivergence`, `profileBetheRate`, `profileBetheRateEReal`,
  `profileBetheRate_decomposition`: empirical profiles, finite KL divergence (with Pinsker's
  inequality `finKLDivergence_pinsker`), the Bethe profile rate function `Φ(ρ, Q)`, and the
  exact decomposition identity `eq:decomposition` (Definition 5.2).
* `simplexLift`, `headCoords`, `tangentLift`, `zeroExtend`, `simplexJacobian`, `leadingMinor`,
  `saddleVMat`, `saddleHessianMat`, `centeredKernel`, `pairedEdgeMatrix`: reduced simplex
  coordinates and saddle-point matrices (Appendix D.1).
* `LocalSpectrumCond`, `localSpectrumCond_reindex`, `localSpectrumCond_of_strictKS`,
  `localSpectrumCond_paired_of_strictKS`: the local spectral condition `-1 < κ < 1 / (d - 1)`
  for both first-moment and paired (second-moment) kernels.
* `diag_add_P_posDef`, `leadingMinor_V_posDef`, `constrained_hessian_posDef`,
  `leadingMinor_V_mul_J_AP_inv_J`, `det_V_mul_det_H_eq`: positive definiteness of `A + P`, `V'`,
  and the constrained Hessian `H' = Jᵀ H J`, together with `det V' * det H' = det (I - (d - 1) R)`.
-/

public section

noncomputable section

open Complex Filter Matrix Metric Set Topology
open scoped BigOperators Finset Matrix

namespace Papers.arxiv_2610_40510

/-! ### 1. Empirical Profiles, Finite KL Divergence, and Bethe Rate Function (Definition 5.2) -/

section ProfilesAndRate

/-- Empirical vertex spin distribution `ρ_a(σ) = |σ⁻¹(a)| / |V|` (Definition 5.2). -/
@[expose] def empiricalVertexDist {V Ω : Type*} [Fintype V] [DecidableEq Ω]
    (σ : V → Ω) (a : Ω) : ℝ :=
  (#(Finset.univ.filter fun v : V ↦ σ v = a) : ℝ) / (Fintype.card V : ℝ)

/-- Empirical oriented edge-type distribution `Q_{ab}` of `(G, σ)` on a `d`-regular simple graph
`G` (Definition 5.2): oriented edges from `σ⁻¹(a)` to `σ⁻¹(b)` divided by `d * |V|`. -/
@[expose] def empiricalEdgeDistGraph {V Ω : Type*} [Fintype V] [DecidableEq Ω]
    (G : SimpleGraph V) (d : ℕ) (σ : V → Ω) (a b : Ω) : ℝ :=
  letI := Classical.decRel G.Adj
  (#(Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2 ∧ σ p.1 = a ∧ σ p.2 = b) : ℝ) /
    ((d : ℝ) * (Fintype.card V : ℝ))

/-- Empirical oriented edge-type distribution `Q_{ab}` of a `d`-regular configuration-model
pairing `g : RegPairing d n` and spin assignment `σ : Fin n → Ω` (Definition 5.2):
oriented paired half-edges from `σ⁻¹(a)` to `σ⁻¹(b)` divided by `d * n` (each self-loop
contributes two orientations). -/
@[expose] def empiricalEdgeDistPairing {d n : ℕ} {Ω : Type*} [DecidableEq Ω]
    (g : RegPairing d n) (σ : Fin n → Ω) (a b : Ω) : ℝ :=
  (#(Finset.univ.filter fun x : RegHalfEdge d n ↦ σ x.1 = a ∧ σ (g x).1 = b) : ℝ) /
    ((d : ℝ) * (n : ℝ))

/-- A pair `(ρ, Q)` consists of a vertex probability marginal `ρ` on `Ω` and a symmetric
nonnegative edge probability marginal `Q` on `Ω × Ω` with row marginals `ρ`. -/
@[expose] def IsEdgeMarginal {Ω : Type*} [Fintype Ω] (ρ : Ω → ℝ) (Q : Ω → Ω → ℝ) : Prop :=
  (∀ a, 0 ≤ ρ a) ∧ (∑ a : Ω, ρ a = 1) ∧
    (∀ a b, 0 ≤ Q a b) ∧ (∀ a b, Q a b = Q b a) ∧ (∀ a, ∑ b : Ω, Q a b = ρ a)

/-- Feasibility predicate for a real-valued profile `(ρ, Q)` at degree `d` and vertex count `n`
(Definition 5.2): `(ρ, Q)` is an edge marginal with `n ρ_a ∈ ℤ`, `d n Q_{ab} ∈ ℤ` for `a ≠ b`,
and `d n Q_{aa} ∈ 2ℤ`. -/
@[expose] def IsFeasibleRealProfile (d n : ℕ) {Ω : Type*} [Fintype Ω]
    (ρ : Ω → ℝ) (Q : Ω → Ω → ℝ) : Prop :=
  IsEdgeMarginal ρ Q ∧
    (∀ a, ∃ m : ℤ, (n : ℝ) * ρ a = (m : ℝ)) ∧
    (∀ a b, a ≠ b → ∃ m : ℤ, (d : ℝ) * (n : ℝ) * Q a b = (m : ℝ)) ∧
    (∀ a, ∃ m : ℤ, (d : ℝ) * (n : ℝ) * Q a a = 2 * (m : ℝ))

/-- Empirical vertex densities are nonnegative. -/
lemma empiricalVertexDist_nonneg {V Ω : Type*} [Fintype V] [DecidableEq Ω]
    (σ : V → Ω) (a : Ω) : 0 ≤ empiricalVertexDist σ a := by
  unfold empiricalVertexDist; positivity

/-- Empirical vertex densities sum to `1` on any nonempty vertex set. -/
lemma sum_empiricalVertexDist {V Ω : Type*} [Fintype V] [Nonempty V] [Fintype Ω] [DecidableEq Ω]
    (σ : V → Ω) : ∑ a : Ω, empiricalVertexDist σ a = 1 := by
  unfold empiricalVertexDist
  rw [← Finset.sum_div, ← Nat.cast_sum,
    ← Finset.card_eq_sum_card_fiberwise (f := σ) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _),
    Finset.card_univ, div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- Empirical edge densities of a pairing are nonnegative. -/
lemma empiricalEdgeDistPairing_nonneg {d n : ℕ} {Ω : Type*} [DecidableEq Ω]
    (g : RegPairing d n) (σ : Fin n → Ω) (a b : Ω) : 0 ≤ empiricalEdgeDistPairing g σ a b := by
  unfold empiricalEdgeDistPairing; positivity

/-- Empirical edge densities of a valid pairing are symmetric: `Q_{ab} = Q_{ba}`. -/
lemma empiricalEdgeDistPairing_symm {d n : ℕ} {Ω : Type*} [DecidableEq Ω]
    {g : RegPairing d n} (hg : SimpleGraph.IsPairing g) (σ : Fin n → Ω) (a b : Ω) :
    empiricalEdgeDistPairing g σ a b = empiricalEdgeDistPairing g σ b a := by
  unfold empiricalEdgeDistPairing; congr 2
  refine Finset.card_nbij g (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ g.injective h) (fun y hy ↦ ?_)
  · rw [Finset.mem_coe, Finset.mem_filter] at hx ⊢
    exact ⟨Finset.mem_univ _, hx.2.2, by rw [hg.apply_apply]; exact hx.2.1⟩
  · rw [Finset.mem_coe, Finset.mem_filter] at hy
    exact ⟨g y, Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hy.2.2, by rw [hg.apply_apply]; exact hy.2.1⟩), hg.apply_apply y⟩

/-- Row sums of `empiricalEdgeDistPairing g σ` equal `empiricalVertexDist σ` when `d ≠ 0`. -/
lemma empiricalEdgeDistPairing_rowSum {d n : ℕ} (hd : d ≠ 0) {Ω : Type*} [Fintype Ω]
    [DecidableEq Ω] (g : RegPairing d n) (σ : Fin n → Ω) (a : Ω) :
    ∑ b : Ω, empiricalEdgeDistPairing g σ a b = empiricalVertexDist σ a := by
  unfold empiricalEdgeDistPairing empiricalVertexDist
  have hfib : ∑ b : Ω, #(Finset.univ.filter fun x : RegHalfEdge d n ↦ σ x.1 = a ∧ σ (g x).1 = b) =
      #(Finset.univ.filter fun x : RegHalfEdge d n ↦ σ x.1 = a) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun x : RegHalfEdge d n ↦ σ (g x).1)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    exact Finset.sum_congr rfl fun b _ ↦ congrArg Finset.card (by ext x; simp)
  have hdv : #(Finset.univ.filter fun x : RegHalfEdge d n ↦ σ x.1 = a) =
      d * #(Finset.univ.filter fun v : Fin n ↦ σ v = a) := by
    rw [show (Finset.univ.filter fun x : RegHalfEdge d n ↦ σ x.1 = a) =
        (Finset.univ.filter fun v : Fin n ↦ σ v = a).sigma (fun _ ↦ Finset.univ) by
      ext ⟨v, i⟩; simp,
      Finset.card_sigma, Finset.sum_const, smul_eq_mul, Finset.card_fin, mul_comm]
  rw [← Finset.sum_div, ← Nat.cast_sum, hfib, hdv, Nat.cast_mul, Fintype.card_fin]
  by_cases hn : n = 0
  · simp [hn]
  · field_simp [Nat.cast_ne_zero.mpr hd, Nat.cast_ne_zero.mpr hn]

/-- On a simple pairing `g`, `empiricalEdgeDistPairing` agrees with `empiricalEdgeDistGraph`. -/
lemma empiricalEdgeDistPairing_eq_graph {d n : ℕ} {Ω : Type*} [DecidableEq Ω]
    {g : RegPairing d n} (hg : SimpleGraph.IsSimplePairing g) (σ : Fin n → Ω) (a b : Ω) :
    empiricalEdgeDistPairing g σ a b =
      empiricalEdgeDistGraph (SimpleGraph.pairingToSimpleGraph g) d σ a b := by
  unfold empiricalEdgeDistPairing empiricalEdgeDistGraph
  rw [Fintype.card_fin]; congr 2
  refine Finset.card_nbij (fun x : RegHalfEdge d n ↦ (x.1, (g x).1))
    (fun x hx ↦ ?_) (fun x _ y _ hxy ↦ ?_) (fun p hp ↦ ?_)
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨hg.pairingToSimpleGraph_adj.mpr ⟨x.2, rfl⟩, hx⟩
  · exact hg.eq_of_fst_eq (congrArg Prod.fst hxy) (congrArg Prod.snd hxy)
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases hg.pairingToSimpleGraph_adj.mp hp.1 with ⟨h, hh⟩
    refine ⟨⟨p.1, h⟩, ?_, Prod.ext rfl hh⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hp.2.1, by rw [hh]; exact hp.2.2⟩

/-- The empirical profile of a valid `d`-regular pairing (`d ≠ 0`, `n ≠ 0`) is a feasible real
profile (Definition 5.2). -/
lemma isFeasibleRealProfile_empirical_pairing {d n : ℕ} (hd : d ≠ 0) (hn : n ≠ 0)
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {g : RegPairing d n} (hg : SimpleGraph.IsPairing g) (σ : Fin n → Ω) :
    IsFeasibleRealProfile d n (empiricalVertexDist σ) (empiricalEdgeDistPairing g σ) := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hdn : (d : ℝ) * (n : ℝ) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hd) hnR
  refine ⟨⟨empiricalVertexDist_nonneg σ, sum_empiricalVertexDist σ,
      empiricalEdgeDistPairing_nonneg g σ, empiricalEdgeDistPairing_symm hg σ,
      empiricalEdgeDistPairing_rowSum hd g σ⟩,
    fun a ↦ ⟨#(Finset.univ.filter fun v : Fin n ↦ σ v = a), by
      simp [empiricalVertexDist, Fintype.card_fin, mul_div_cancel₀ _ hnR]⟩,
    fun a b _ ↦ ⟨#(Finset.univ.filter fun x : RegHalfEdge d n ↦ σ x.1 = a ∧ σ (g x).1 = b), by
      simp [empiricalEdgeDistPairing, mul_div_cancel₀ _ hdn]⟩, fun a ↦ ?_⟩
  let S : Finset (RegHalfEdge d n) :=
    Finset.univ.filter fun x : RegHalfEdge d n ↦ σ x.1 = a ∧ σ (g x).1 = a
  have heven : Even #S := by
    let E : Finset (Sym2 (RegHalfEdge d n)) := S.image fun x ↦ s(x, g x)
    have hcard : #S = ∑ e ∈ E, #(S.filter fun x ↦ s(x, g x) = e) :=
      Finset.card_eq_sum_card_fiberwise fun x hx ↦ Finset.mem_image_of_mem _ hx
    have h2 : ∀ e ∈ E, #(S.filter fun x ↦ s(x, g x) = e) = 2 := fun e he ↦ by
      rcases Finset.mem_image.mp he with ⟨x, hx, rfl⟩
      have hgx : g x ∈ S := by
        rw [Finset.mem_filter] at hx ⊢
        exact ⟨Finset.mem_univ _, hx.2.2, by rw [hg.apply_apply]; exact hx.2.1⟩
      have hset : S.filter (fun y ↦ s(y, g y) = s(x, g x)) = {x, g x} := by
        ext y; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
        exact ⟨fun h ↦ h.2.elim (fun ⟨h1, _⟩ ↦ .inl h1) (fun ⟨h1, _⟩ ↦ .inr h1),
          fun h ↦ h.elim (fun h1 ↦ ⟨h1 ▸ hx, .inl ⟨h1, by rw [h1]⟩⟩)
            (fun h1 ↦ ⟨h1 ▸ hgx, .inr ⟨h1, by rw [h1, hg.apply_apply]⟩⟩)⟩
      rw [hset, Finset.card_pair (hg.apply_ne x).symm]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm] at hcard
    exact ⟨#E, by omega⟩
  rcases heven with ⟨m, hm⟩
  refine ⟨m, ?_⟩
  simp only [empiricalEdgeDistPairing, mul_div_cancel₀ _ hdn]
  exact_mod_cast (by omega : #S = 2 * m)

/-- Finite Kullback–Leibler divergence `D_KL(p ‖ q) = ∑_a p_a log (p_a / q_a)` (with `0 log 0 = 0`,
finite-valued when `p ≪ q`). -/
@[expose] def finKLDivergence {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  ∑ a : α, p a * Real.log (p a / q a)

/-- Elementary sharp Pinsker scalar inequality: for `x > 0`,
`3 (x - 1)² ≤ (2 x + 4) (x log x - x + 1)`. -/
private lemma scalar_pinsker_ineq {x : ℝ} (hx : 0 < x) :
    3 * (x - 1) ^ 2 ≤ (2 * x + 4) * (x * Real.log x - x + 1) := by
  let h : ℝ → ℝ := fun t ↦ (2 * t + 4) * (t * Real.log t - t + 1) - 3 * (t - 1) ^ 2
  let h' : ℝ → ℝ := fun t ↦ (4 * t + 4) * Real.log t - 8 * (t - 1)
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt h (h' t) t := fun t ht ↦ by
    have ht0 : t ≠ 0 := ht.ne'
    have h1 : HasDerivAt (fun u : ℝ ↦ 2 * u + 4) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul 2).add_const 4
    have h2 : HasDerivAt (fun u : ℝ ↦ u * Real.log u - u + 1) (Real.log t) t := by
      have hm := (((hasDerivAt_id' t).mul (Real.hasDerivAt_log ht0)).sub
        (hasDerivAt_id' t)).add_const 1
      convert hm using 1; field_simp [ht0]; ring
    have h3 : HasDerivAt (fun u : ℝ ↦ 3 * (u - 1) ^ 2) (6 * (t - 1)) t := by
      have hp := (((hasDerivAt_id' t).sub_const 1).pow 2).const_mul 3
      convert hp using 1; ring
    convert (h1.mul h2).sub h3 using 1; simp only [h']; ring
  have hderiv2 : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt h' (4 * (Real.log t + t⁻¹ - 1)) t := fun t ht ↦ by
    have ht0 : t ≠ 0 := ht.ne'
    have h1 : HasDerivAt (fun u : ℝ ↦ 4 * u + 4) 4 t := by
      simpa using ((hasDerivAt_id' t).const_mul 4).add_const 4
    have h2 : HasDerivAt (fun u : ℝ ↦ 8 * (u - 1)) 8 t := by
      simpa using ((hasDerivAt_id' t).sub_const 1).const_mul 8
    convert (h1.mul (Real.hasDerivAt_log ht0)).sub h2 using 1; field_simp [ht0]; ring
  have hmono' : MonotoneOn h' (Set.Ioi (0 : ℝ)) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0)
      (fun t ht ↦ (hderiv2 t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv2 t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ by
        have ht0 : 0 < t := interior_subset ht
        have hlog : Real.log t⁻¹ ≤ t⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr ht0)
        rw [Real.log_inv] at hlog; linarith)
  have hh'1 : h' 1 = 0 := by simp [h']
  have hh1 : h 1 = 0 := by simp [h]
  suffices 0 ≤ h x by linarith
  rcases le_total 1 x with h1x | hx1
  · have hmono : MonotoneOn h (Set.Ici (1 : ℝ)) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1)
        (fun t ht ↦ (hderiv t (lt_of_lt_of_le zero_lt_one ht)).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hderiv t (lt_of_lt_of_le zero_lt_one (interior_subset ht))).hasDerivWithinAt)
        (fun t ht ↦ hh'1 ▸ hmono' (Set.mem_Ioi.mpr zero_lt_one)
          (lt_of_lt_of_le zero_lt_one (interior_subset ht)) (interior_subset ht))
    exact hh1 ▸ hmono (Set.self_mem_Ici) h1x h1x
  · have hanti : AntitoneOn h (Set.Ioc (0 : ℝ) 1) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc 0 1)
        (fun t ht ↦ (hderiv t ht.1).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hderiv t (interior_subset ht).1).hasDerivWithinAt)
        (fun t ht ↦ hh'1 ▸ hmono' (interior_subset ht).1 (Set.mem_Ioi.mpr zero_lt_one)
          (interior_subset ht).2)
    exact hh1 ▸ hanti ⟨hx, hx1⟩ ⟨zero_lt_one, le_rfl⟩ hx1

/-- **Pinsker's inequality** for finite probability distributions:
`(1 / 2) * (∑ a, |p a - q a|)² ≤ D_KL(p ‖ q)`. -/
theorem finKLDivergence_pinsker {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a : α, p a = 1)
    (hq : ∀ a, 0 ≤ q a) (hq1 : ∑ a : α, q a = 1)
    (hsupp : ∀ a, q a = 0 → p a = 0) :
    (1 / 2 : ℝ) * (∑ a : α, |p a - q a|) ^ 2 ≤ finKLDivergence p q := by
  have hpt : ∀ a : α,
      3 * (p a - q a) ^ 2 / (2 * p a + 4 * q a) ≤ p a * Real.log (p a / q a) - p a + q a := by
    intro a
    by_cases hqa : q a = 0
    · simp [hqa, hsupp a hqa]
    have hq_pos : 0 < q a := lt_of_le_of_ne (hq a) (Ne.symm hqa)
    have hden_pos : 0 < 2 * p a + 4 * q a := by linarith [hp a]
    by_cases hpa : p a = 0
    · rw [hpa]; simp only [zero_sub, neg_sq, mul_zero, zero_add, zero_mul, sub_zero]
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have hp_pos : 0 < p a := lt_of_le_of_ne (hp a) (Ne.symm hpa)
    have hsc := scalar_pinsker_ineq (div_pos hp_pos hq_pos)
    have hmul := mul_le_mul_of_nonneg_left hsc (pow_nonneg hq_pos.le 2)
    rw [div_le_iff₀ hden_pos]
    have h1 : q a ^ 2 * (3 * (p a / q a - 1) ^ 2) = 3 * (p a - q a) ^ 2 := by
      field_simp [hq_pos.ne']
    have h2 : q a ^ 2 *
        ((2 * (p a / q a) + 4) * (p a / q a * Real.log (p a / q a) - p a / q a + 1)) =
        (p a * Real.log (p a / q a) - p a + q a) * (2 * p a + 4 * q a) := by
      field_simp [hq_pos.ne']
    linarith
  have hsum_pt : ∑ a : α, 3 * (p a - q a) ^ 2 / (2 * p a + 4 * q a) ≤ finKLDivergence p q := by
    refine (Finset.sum_le_sum fun a _ ↦ hpt a).trans_eq ?_
    simp only [finKLDivergence, Finset.sum_add_distrib, Finset.sum_sub_distrib, hp1, hq1]; ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
    (f := fun a : α ↦ |p a - q a| / Real.sqrt (2 * p a + 4 * q a))
    (g := fun a : α ↦ Real.sqrt (2 * p a + 4 * q a))
  have hlhs : ∑ a : α, (|p a - q a| / Real.sqrt (2 * p a + 4 * q a)) *
      Real.sqrt (2 * p a + 4 * q a) = ∑ a : α, |p a - q a| := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases h0 : 2 * p a + 4 * q a = 0
    · have hqa : q a = 0 := by linarith [hp a, hq a]
      simp [hqa, hsupp a hqa]
    · exact div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr
        (lt_of_le_of_ne (by linarith [hp a, hq a]) (Ne.symm h0)))
  have hrhs1 : ∑ a : α, (|p a - q a| / Real.sqrt (2 * p a + 4 * q a)) ^ 2 =
      ∑ a : α, (p a - q a) ^ 2 / (2 * p a + 4 * q a) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [div_pow, sq_abs, Real.sq_sqrt (by linarith [hp a, hq a])]
  have hrhs2 : ∑ a : α, (Real.sqrt (2 * p a + 4 * q a)) ^ 2 = 6 := by
    have : ∀ a : α, (Real.sqrt (2 * p a + 4 * q a)) ^ 2 = 2 * p a + 4 * q a := fun a ↦
      Real.sq_sqrt (by linarith [hp a, hq a])
    simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, hp1, hq1]; ring
  rw [hlhs, hrhs1, hrhs2] at hcs
  have h3 : ∑ a : α, 3 * (p a - q a) ^ 2 / (2 * p a + 4 * q a) =
      3 * ∑ a : α, (p a - q a) ^ 2 / (2 * p a + 4 * q a) := by
    simp_rw [mul_div_assoc, ← Finset.mul_sum]
  linarith

/-- Nonnegativity of finite KL divergence for probability distributions with `p ≪ q`. -/
lemma finKLDivergence_nonneg {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a : α, p a = 1)
    (hq : ∀ a, 0 ≤ q a) (hq1 : ∑ a : α, q a = 1)
    (hsupp : ∀ a, q a = 0 → p a = 0) : 0 ≤ finKLDivergence p q :=
  (by positivity : (0 : ℝ) ≤ (1 / 2) * (∑ a : α, |p a - q a|) ^ 2).trans
    (finKLDivergence_pinsker hp hp1 hq hq1 hsupp)

/-- Squared `ℓ₂` corollary of Pinsker's inequality: `(1 / 2) * ∑ a, (p a - q a)² ≤ D_KL(p ‖ q)`. -/
lemma finKLDivergence_sq_le {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a : α, p a = 1)
    (hq : ∀ a, 0 ≤ q a) (hq1 : ∑ a : α, q a = 1)
    (hsupp : ∀ a, q a = 0 → p a = 0) :
    (1 / 2 : ℝ) * ∑ a : α, (p a - q a) ^ 2 ≤ finKLDivergence p q := by
  have hle : ∑ a : α, (p a - q a) ^ 2 ≤ (∑ a : α, |p a - q a|) ^ 2 := by
    have h1 : ∀ a : α, (p a - q a) ^ 2 = |p a - q a| ^ 2 := fun a ↦ (sq_abs _).symm
    simp_rw [h1]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun a _ ↦ abs_nonneg _
  linarith [finKLDivergence_pinsker hp hp1 hq hq1 hsupp]

/-- Real-valued Bethe profile rate function (Definition 5.2, Eq. `eq:planted-profile-gap`):
`Φ(ρ, Q) = (d - 1) D_KL(ρ ‖ π) - (d / 2) D_KL(Q ‖ P)` (valid when `Q ≪ P`). -/
@[expose] def profileBetheRate {Ω : Type*} [Fintype Ω] (d : ℕ)
    (π : Ω → ℝ) (P : Ω → Ω → ℝ) (ρ : Ω → ℝ) (Q : Ω → Ω → ℝ) : ℝ :=
  ((d : ℝ) - 1) * finKLDivergence ρ π -
    ((d : ℝ) / 2) * finKLDivergence (Function.uncurry Q) (Function.uncurry P)

/-- Extended-real Bethe profile rate function `Φ(ρ, Q) ∈ EReal`, equal to `⊥` (`-∞`) whenever `Q`
assigns positive weight to a zero entry of `P` (Definition 5.2). -/
@[expose] def profileBetheRateEReal {Ω : Type*} [Fintype Ω] (d : ℕ)
    (π : Ω → ℝ) (P : Ω → Ω → ℝ) (ρ : Ω → ℝ) (Q : Ω → Ω → ℝ) : EReal :=
  open scoped Classical in
  if ∀ a b : Ω, P a b = 0 → Q a b = 0 then (profileBetheRate d π P ρ Q : EReal) else ⊥

/-- **Decomposition identity (Eq. `eq:decomposition`)**: for real `π > 0`, `P ≥ 0`, `s : Ω → ℝ`,
`L = ∑_{a,b} P_{ab} e^{s_a + s_b} > 0`, and `Q^*_{ab} = P_{ab} e^{s_a + s_b} / L`, every edge
marginal `(ρ, Q)` with `Q ≪ P` satisfies
`Φ(ρ, Q) = ((d - 1) D_KL(ρ ‖ π) - d ∑_a ρ_a s_a + (d / 2) log L) - (d / 2) D_KL(Q ‖ Q^*)`. -/
theorem profileBetheRate_decomposition {Ω : Type*} [Fintype Ω] (d : ℕ)
    {π ρ s : Ω → ℝ} {P Q : Ω → Ω → ℝ}
    (hP_nn : ∀ a b, 0 ≤ P a b) (hQ_marg : IsEdgeMarginal ρ Q)
    (hsupp : ∀ a b, P a b = 0 → Q a b = 0)
    (hL_pos : 0 < ∑ a : Ω, ∑ b : Ω, P a b * Real.exp (s a + s b)) :
    let L : ℝ := ∑ a : Ω, ∑ b : Ω, P a b * Real.exp (s a + s b)
    let Qstar : Ω → Ω → ℝ := fun a b ↦ P a b * Real.exp (s a + s b) / L
    profileBetheRate d π P ρ Q =
      (((d : ℝ) - 1) * finKLDivergence ρ π - (d : ℝ) * ∑ a : Ω, ρ a * s a +
          ((d : ℝ) / 2) * Real.log L) -
        ((d : ℝ) / 2) * finKLDivergence (Function.uncurry Q) (Function.uncurry Qstar) := by
  intro L Qstar
  have hQ_tot : ∑ a : Ω, ∑ b : Ω, Q a b = 1 := by
    simp_rw [hQ_marg.2.2.2.2]; exact hQ_marg.2.1
  have hdiff : finKLDivergence (Function.uncurry Q) (Function.uncurry P) -
      finKLDivergence (Function.uncurry Q) (Function.uncurry Qstar) =
      2 * (∑ a : Ω, ρ a * s a) - Real.log L := by
    simp only [finKLDivergence, Fintype.sum_prod_type, Function.uncurry, ← Finset.sum_sub_distrib]
    have hterm : ∀ a b : Ω, Q a b * Real.log (Q a b / P a b) -
        Q a b * Real.log (Q a b / Qstar a b) = Q a b * (s a + s b - Real.log L) := fun a b ↦ by
      by_cases hQab : Q a b = 0
      · simp [hQab]
      have hQpos : 0 < Q a b := lt_of_le_of_ne (hQ_marg.2.2.1 a b) (Ne.symm hQab)
      have hPne : P a b ≠ 0 := fun h ↦ hQab (hsupp a b h)
      have hPpos : 0 < P a b := lt_of_le_of_ne (hP_nn a b) (Ne.symm hPne)
      have hQs_pos : 0 < Qstar a b := div_pos (mul_pos hPpos (Real.exp_pos _)) hL_pos
      rw [← mul_sub, ← Real.log_div (div_pos hQpos hPpos).ne' (div_pos hQpos hQs_pos).ne',
        show (Q a b / P a b) / (Q a b / Qstar a b) = Real.exp (s a + s b) / L by
          simp only [Qstar]; field_simp [hQpos.ne', hPpos.ne', hL_pos.ne'],
        Real.log_div (Real.exp_pos _).ne' hL_pos.ne', Real.log_exp]
    simp_rw [hterm, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : ∑ a : Ω, ∑ b : Ω, Q a b * s a = ∑ a : Ω, ρ a * s a :=
      Finset.sum_congr rfl fun a _ ↦ by rw [← Finset.sum_mul, hQ_marg.2.2.2.2 a]
    have h2 : ∑ a : Ω, ∑ b : Ω, Q a b * s b = ∑ a : Ω, ρ a * s a := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ ↦ by
        simp_rw [hQ_marg.2.2.2.1 _ b, ← Finset.sum_mul, hQ_marg.2.2.2.2 b]
    have h3 : ∑ a : Ω, ∑ b : Ω, Q a b * Real.log L = Real.log L := by
      simp_rw [← Finset.sum_mul, hQ_tot, one_mul]
    linarith
  unfold profileBetheRate; linear_combination -((d : ℝ) / 2) * hdiff

end ProfilesAndRate

/-! ### 2. Simplex Coordinates, Spectral Positivity, and Determinant Identity (Appendix D.1) -/

section SpectralAndMatrices

/-- Lift reduced coordinates `x : Fin k → R` onto the affine hyperplane `∑ a, ρ a = 1`
via `ρ i.castSucc = x i` and `ρ (Fin.last k) = 1 - ∑ i, x i`. -/
@[expose] def simplexLift {k : ℕ} {R : Type*} [Ring R] (x : Fin k → R) : Fin (k + 1) → R :=
  Fin.snoc x (1 - ∑ i : Fin k, x i)

/-- Extract the first `k` coordinates `v ∘ Fin.castSucc` of `v : Fin (k + 1) → α`. -/
@[expose] def headCoords {k : ℕ} {α : Type*} (v : Fin (k + 1) → α) : Fin k → α :=
  fun i ↦ v i.castSucc

/-- Tangent embedding `J h` of `h : Fin k → R` into `{v : Fin (k + 1) → R | ∑ a, v a = 0}`:
`(J h) i.castSucc = h i` and `(J h) (Fin.last k) = -∑ i, h i`. -/
@[expose] def tangentLift {k : ℕ} {R : Type*} [Ring R] (h : Fin k → R) : Fin (k + 1) → R :=
  Fin.snoc h (-∑ i : Fin k, h i)

/-- Zero-extension of `s' : Fin k → R` to `Fin (k + 1) → R` with last coordinate `0`. -/
@[expose] def zeroExtend {k : ℕ} {R : Type*} [Zero R] (s' : Fin k → R) : Fin (k + 1) → R :=
  Fin.snoc s' 0

/-- Simplex tangent Jacobian matrix `J ∈ R^{(k+1) × k}` satisfying `J.mulVec h = tangentLift h`. -/
@[expose] def simplexJacobian (k : ℕ) (R : Type*) [Ring R] : Matrix (Fin (k + 1)) (Fin k) R :=
  Matrix.of fun a j ↦ tangentLift (Pi.single j (1 : R)) a

/-- Leading `k × k` principal submatrix of a `(k + 1) × (k + 1)` matrix. -/
@[expose] def leadingMinor {k : ℕ} {α : Type*} (M : Matrix (Fin (k + 1)) (Fin (k + 1)) α) :
    Matrix (Fin k) (Fin k) α :=
  M.submatrix Fin.castSucc Fin.castSucc

/-- Saddle Jacobian matrix `V(π, P) = diag(π) + P - 2 π πᵀ` (Appendix D.1). -/
@[expose] def saddleVMat {m : ℕ} {R : Type*} [Ring R] (π : Fin m → R)
    (P : Matrix (Fin m) (Fin m) R) : Matrix (Fin m) (Fin m) R :=
  Matrix.diagonal π + P - (2 : R) • Matrix.vecMulVec π π

/-- Unconstrained Hessian matrix `H = d (A + P)⁻¹ - (d - 1) A⁻¹`, `A = diag(π)` (`eq:hessian`). -/
@[expose] noncomputable def saddleHessianMat {m : ℕ} {R : Type*} [CommRing R] (d : ℕ)
    (π : Fin m → R) (P : Matrix (Fin m) (Fin m) R) : Matrix (Fin m) (Fin m) R :=
  (d : R) • (Matrix.diagonal π + P)⁻¹ - ((d : R) - 1) • (Matrix.diagonal π)⁻¹

/-- Centered transition matrix `R = A⁻¹ P - 1 πᵀ` (`R a b = P a b / π a - π b`, Appendix D.1). -/
@[expose] noncomputable def centeredKernel {m : ℕ} {R : Type*} [Field R]
    (π : Fin m → R) (P : Matrix (Fin m) (Fin m) R) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun a b ↦ P a b / π a - π b

/-- Local spectral condition (Eq. `eq:local-spectrum`): `π₀ > 0`, `∑ π₀ = 1`, `P₀` symmetric with
row sums `π₀`, and every nonconstant real eigenvalue `κ` of `K₀ a b = P₀ a b / π₀ a` satisfies
`-1 < κ` and `((d : ℝ) - 1) * κ < 1`. -/
@[expose] def LocalSpectrumCond {Ω : Type*} [Fintype Ω] (d : ℕ) (π₀ : Ω → ℝ)
    (P₀ : Matrix Ω Ω ℝ) : Prop :=
  (∀ a, 0 < π₀ a) ∧ (∑ a : Ω, π₀ a = 1) ∧ P₀.IsSymm ∧ (∀ a, ∑ b : Ω, P₀ a b = π₀ a) ∧
    ∀ (κ : ℝ) (v : Ω → ℝ), v ≠ 0 → (∑ a : Ω, π₀ a * v a = 0) →
      (∀ a : Ω, ∑ b : Ω, (P₀ a b / π₀ a) * v b = κ * v a) → -1 < κ ∧ ((d : ℝ) - 1) * κ < 1

/-- Paired (tensor-product) edge matrix `(P₁ ⊗ P₂)((a₁, a₂), (b₁, b₂)) = P₁ a₁ b₁ * P₂ a₂ b₂`. -/
@[expose] def pairedEdgeMatrix {Ω : Type*} {R : Type*} [Mul R]
    (P₁ P₂ : Matrix Ω Ω R) : Matrix (Ω × Ω) (Ω × Ω) R :=
  Matrix.of fun p q ↦ P₁ p.1 q.1 * P₂ p.2 q.2

/-- Transport `LocalSpectrumCond` along a bijection `e : Ω' ≃ Ω`. -/
theorem localSpectrumCond_reindex {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] {d : ℕ}
    {π₀ : Ω → ℝ} {P₀ : Matrix Ω Ω ℝ} (h : LocalSpectrumCond d π₀ P₀) (e : Ω' ≃ Ω) :
    LocalSpectrumCond d (π₀ ∘ e) (P₀.submatrix e e) := by
  refine ⟨fun a ↦ h.1 (e a), (e.sum_comp π₀).trans h.2.1,
    by ext a b; exact h.2.2.1.apply (e a) (e b),
    fun a ↦ (e.sum_comp (P₀ (e a))).trans (h.2.2.2.1 (e a)), fun κ v hv0 hvorth hveig ↦ ?_⟩
  refine h.2.2.2.2 κ (v ∘ e.symm)
    (fun h0 ↦ hv0 (funext fun a ↦ by simpa using congrFun h0 (e a))) ?_ fun a ↦ ?_
  · simpa [Function.comp] using (e.sum_comp fun b ↦ π₀ b * v (e.symm b)).symm.trans
      (by simpa using hvorth)
  · simpa [Matrix.submatrix_apply, Function.comp] using
      (e.sum_comp fun b ↦ (P₀ a b / π₀ a) * v (e.symm b)).symm.trans
        (by simpa using hveig (e.symm a))

@[simp] lemma sum_simplexLift {k : ℕ} {R : Type*} [CommRing R] (x : Fin k → R) :
    ∑ a : Fin (k + 1), simplexLift x a = 1 := by
  rw [Fin.sum_univ_castSucc]; simp [simplexLift]

@[simp] lemma headCoords_simplexLift {k : ℕ} {R : Type*} [Ring R] (x : Fin k → R) :
    headCoords (simplexLift x) = x := by
  funext i; simp [headCoords, simplexLift]

lemma simplexLift_headCoords {k : ℕ} {R : Type*} [CommRing R] {ρ : Fin (k + 1) → R}
    (hsum : ∑ a : Fin (k + 1), ρ a = 1) : simplexLift (headCoords ρ) = ρ := by
  rw [Fin.sum_univ_castSucc] at hsum
  funext a; refine Fin.lastCases ?_ (fun i ↦ by simp [simplexLift, headCoords]) a
  simp only [simplexLift, Fin.snoc_last, headCoords]; exact (eq_sub_of_add_eq' hsum).symm

@[simp] lemma sum_tangentLift {k : ℕ} {R : Type*} [CommRing R] (h : Fin k → R) :
    ∑ a : Fin (k + 1), tangentLift h a = 0 := by
  rw [Fin.sum_univ_castSucc]; simp [tangentLift]

lemma simplexLift_add {k : ℕ} {R : Type*} [CommRing R] (x h : Fin k → R) :
    simplexLift (x + h) = simplexLift x + tangentLift h := by
  funext a; refine Fin.lastCases ?_ (fun i ↦ by simp [simplexLift, tangentLift]) a
  simp only [simplexLift, tangentLift, Fin.snoc_last, Pi.add_apply, Finset.sum_add_distrib]; ring

lemma simplexJacobian_mulVec {k : ℕ} {R : Type*} [CommRing R] (h : Fin k → R) :
    (simplexJacobian k R).mulVec h = tangentLift h := by
  funext a; refine Fin.lastCases ?_ (fun i ↦ ?_) a
  · simp [simplexJacobian, Matrix.mulVec, dotProduct, tangentLift, Pi.single_apply]
  · simp [simplexJacobian, Matrix.mulVec, dotProduct, tangentLift, Pi.single_apply, eq_comm]

lemma simplexJacobian_transpose_mulVec {k : ℕ} {R : Type*} [CommRing R] (v : Fin (k + 1) → R)
    (i : Fin k) : ((simplexJacobian k R)ᵀ.mulVec v) i = v i.castSucc - v (Fin.last k) := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
  simp [simplexJacobian, tangentLift, Pi.single_apply, sub_eq_add_neg]

lemma zeroExtend_simplexJacobian_transpose_mulVec {k : ℕ} {R : Type*} [CommRing R]
    (v : Fin (k + 1) → R) :
    zeroExtend ((simplexJacobian k R)ᵀ.mulVec v) = v - v (Fin.last k) • fun _ ↦ (1 : R) := by
  funext a; refine Fin.lastCases ?_ (fun i ↦ ?_) a
  · simp [zeroExtend]
  · simp [zeroExtend, simplexJacobian_transpose_mulVec]

lemma leadingMinor_mulVec_apply {k : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin (k + 1)) (Fin (k + 1)) R) (x : Fin k → R) (i : Fin k) :
    ((leadingMinor M).mulVec x) i = (M.mulVec (zeroExtend x)) i.castSucc := by
  simp [leadingMinor, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, zeroExtend]

lemma dotProduct_leadingMinor_mulVec {k : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin (k + 1)) (Fin (k + 1)) R) (x y : Fin k → R) :
    dotProduct x ((leadingMinor M).mulVec y) =
      dotProduct (zeroExtend x) (M.mulVec (zeroExtend y)) := by
  rw [dotProduct, dotProduct, Fin.sum_univ_castSucc]
  simp [zeroExtend, leadingMinor_mulVec_apply]

/-- Symmetrized transition kernel `S₀ a b = P₀ a b / √(π₀ a * π₀ b)`. -/
private noncomputable def symmNormKernel {Ω : Type*} (π₀ : Ω → ℝ) (P₀ : Matrix Ω Ω ℝ) :
    Matrix Ω Ω ℝ :=
  Matrix.of fun a b ↦ P₀ a b / Real.sqrt (π₀ a * π₀ b)

private lemma symmNormKernel_isHermitian {Ω : Type*} (π₀ : Ω → ℝ) {P₀ : Matrix Ω Ω ℝ}
    (hP : P₀.IsSymm) : (symmNormKernel π₀ P₀).IsHermitian := by
  ext a b; simp [symmNormKernel, hP.apply a b, mul_comm]

private lemma isHermitian_dotProduct_mulVec_comm {Ω : Type*} [Fintype Ω]
    {S : Matrix Ω Ω ℝ} (hS : S.IsHermitian) (x y : Ω → ℝ) :
    dotProduct (S.mulVec x) y = dotProduct x (S.mulVec y) := by
  simp only [dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have hab : S b a = S a b := by simpa using congrFun (congrFun hS.eq a) b
  rw [hab]; ring

private lemma symmNormKernel_mulVec_sqrt {Ω : Type*} [Fintype Ω] {π₀ : Ω → ℝ} {P₀ : Matrix Ω Ω ℝ}
    (hπ : ∀ a, 0 < π₀ a) (hrow : ∀ a, ∑ b : Ω, P₀ a b = π₀ a) :
    (symmNormKernel π₀ P₀).mulVec (fun a ↦ Real.sqrt (π₀ a)) = fun a ↦ Real.sqrt (π₀ a) := by
  funext a; simp only [symmNormKernel, Matrix.mulVec, dotProduct, Matrix.of_apply]
  have hterm : ∀ b, P₀ a b / Real.sqrt (π₀ a * π₀ b) * Real.sqrt (π₀ b) =
      P₀ a b / Real.sqrt (π₀ a) := fun b ↦ by
    rw [Real.sqrt_mul (hπ a).le (π₀ b), div_mul_eq_mul_div,
      mul_div_mul_right _ _ (Real.sqrt_ne_zero'.mpr (hπ b))]
  simp_rw [hterm, ← Finset.sum_div, hrow a]
  exact (div_eq_iff (Real.sqrt_ne_zero'.mpr (hπ a))).mpr (Real.mul_self_sqrt (hπ a).le).symm

private lemma orthonormalBasis_sum_sq_dotProduct {Ω : Type*} [Fintype Ω]
    (b : OrthonormalBasis Ω ℝ (EuclideanSpace ℝ Ω)) (w : Ω → ℝ) :
    ∑ j : Ω, (dotProduct (b j).ofLp w) ^ 2 = dotProduct w w := by
  let wE : EuclideanSpace ℝ Ω := WithLp.toLp 2 w
  have hinner : ∀ j : Ω, inner ℝ (b j) wE = dotProduct (b j).ofLp w := fun j ↦ by
    simp [wE, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hnorm : ‖wE‖ ^ 2 = dotProduct w w := by
    rw [EuclideanSpace.norm_sq_eq]; simp [wE, dotProduct, sq]
  simpa only [hinner, hnorm] using b.sum_sq_inner_right wE

private lemma isHermitian_dotProduct_mulVec_eq_sum {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {S : Matrix Ω Ω ℝ} (hS : S.IsHermitian) (w : Ω → ℝ) :
    dotProduct w (S.mulVec w) =
      ∑ j : Ω, hS.eigenvalues j * (dotProduct (hS.eigenvectorBasis j).ofLp w) ^ 2 := by
  let wE : EuclideanSpace ℝ Ω := WithLp.toLp 2 w
  have hw : w = ∑ j : Ω, dotProduct (hS.eigenvectorBasis j).ofLp w •
      (hS.eigenvectorBasis j).ofLp := by
    have hinner : ∀ j, inner ℝ (hS.eigenvectorBasis j) wE =
        dotProduct (hS.eigenvectorBasis j).ofLp w := fun j ↦ by
      simp [wE, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    funext a
    simpa [wE, hinner] using congrArg (fun x : EuclideanSpace ℝ Ω ↦ x.ofLp a)
      (hS.eigenvectorBasis.sum_repr' wE).symm
  have hSw : S.mulVec w = ∑ j : Ω, (hS.eigenvalues j * dotProduct (hS.eigenvectorBasis j).ofLp w) •
      (hS.eigenvectorBasis j).ofLp := by
    conv_lhs => rw [hw]
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, hS.mulVec_eigenvectorBasis, smul_smul,
      mul_comm]
  rw [hSw, dotProduct_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [dotProduct_smul, smul_eq_mul, dotProduct_comm w]; ring

/-- Convert a `u₀`-orthogonal eigenvector of `symmNormKernel π₀ P₀` to a nonconstant eigenvector of
`K₀ a b = P₀ a b / π₀ a`. -/
private lemma symmNormKernel_to_K_eig {Ω : Type*} [Fintype Ω] {π₀ : Ω → ℝ} {P₀ : Matrix Ω Ω ℝ}
    (hπ : ∀ a, 0 < π₀ a) {z : Ω → ℝ} {κ : ℝ} (hz0 : z ≠ 0)
    (hz_orth : dotProduct z (fun a ↦ Real.sqrt (π₀ a)) = 0)
    (hSz : (symmNormKernel π₀ P₀).mulVec z = κ • z) :
    let v : Ω → ℝ := fun a ↦ z a / Real.sqrt (π₀ a)
    v ≠ 0 ∧ (∑ a : Ω, π₀ a * v a = 0) ∧
      ∀ a : Ω, ∑ b : Ω, (P₀ a b / π₀ a) * v b = κ * v a := by
  intro v
  refine ⟨fun hv0 ↦ hz0 (funext fun a ↦ (div_eq_zero_iff.mp (congrFun hv0 a)).resolve_right
      (Real.sqrt_ne_zero'.mpr (hπ a))), ?_, fun a ↦ ?_⟩
  · have hterm : ∀ a, π₀ a * v a = z a * Real.sqrt (π₀ a) := fun a ↦ by
      have hsqa : Real.sqrt (π₀ a) ≠ 0 := Real.sqrt_ne_zero'.mpr (hπ a)
      calc π₀ a * (z a / Real.sqrt (π₀ a))
          = Real.sqrt (π₀ a) * Real.sqrt (π₀ a) * (z a / Real.sqrt (π₀ a)) := by
              rw [Real.mul_self_sqrt (hπ a).le]
        _ = z a * Real.sqrt (π₀ a) := by field_simp [hsqa]
    simpa only [dotProduct, hterm] using hz_orth
  · have ha := congrFun hSz a
    simp only [symmNormKernel, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply,
      smul_eq_mul] at ha
    have hsqa : Real.sqrt (π₀ a) ≠ 0 := Real.sqrt_ne_zero'.mpr (hπ a)
    have hterm : ∀ b, P₀ a b / π₀ a * v b =
        (P₀ a b / Real.sqrt (π₀ a * π₀ b) * z b) / Real.sqrt (π₀ a) := fun b ↦ by
      have hsqb : Real.sqrt (π₀ b) ≠ 0 := Real.sqrt_ne_zero'.mpr (hπ b)
      simp only [v]
      calc P₀ a b / π₀ a * (z b / Real.sqrt (π₀ b))
          = P₀ a b / (Real.sqrt (π₀ a) * Real.sqrt (π₀ a)) * (z b / Real.sqrt (π₀ b)) := by
              rw [Real.mul_self_sqrt (hπ a).le]
        _ = P₀ a b / (Real.sqrt (π₀ a) * Real.sqrt (π₀ b)) * z b / Real.sqrt (π₀ a) := by
              field_simp [hsqa, hsqb]
        _ = P₀ a b / Real.sqrt (π₀ a * π₀ b) * z b / Real.sqrt (π₀ a) := by
              rw [Real.sqrt_mul (hπ a).le]
    simp_rw [hterm, ← Finset.sum_div, ha]; simp only [v]; ring

/-- Any eigenvector of `symmNormKernel π₀ P₀` with eigenvalue `μ ≠ 1` is orthogonal to `u₀` and
induces a nonzero nonconstant eigenvector of `K₀`. -/
private lemma symmNormKernel_eig_ne_one {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {π₀ : Ω → ℝ} {P₀ : Matrix Ω Ω ℝ} (hπ : ∀ a, 0 < π₀ a) (hP : P₀.IsSymm)
    (hrow : ∀ a, ∑ b, P₀ a b = π₀ a) (j : Ω)
    (hμne : (symmNormKernel_isHermitian π₀ hP).eigenvalues j ≠ 1) :
    let hS := symmNormKernel_isHermitian π₀ hP
    let v : Ω → ℝ := fun a ↦ (hS.eigenvectorBasis j).ofLp a / Real.sqrt (π₀ a)
    v ≠ 0 ∧ (∑ a : Ω, π₀ a * v a = 0) ∧
      ∀ a : Ω, ∑ b : Ω, (P₀ a b / π₀ a) * v b = hS.eigenvalues j * v a := by
  set hS := symmNormKernel_isHermitian π₀ hP
  set u₀ : Ω → ℝ := fun a ↦ Real.sqrt (π₀ a)
  have hSu₀ : (symmNormKernel π₀ P₀).mulVec u₀ = u₀ := symmNormKernel_mulVec_sqrt hπ hrow
  have hφ_orth : dotProduct (hS.eigenvectorBasis j).ofLp u₀ = 0 := by
    have h1 : hS.eigenvalues j * dotProduct (hS.eigenvectorBasis j).ofLp u₀ =
        dotProduct (hS.eigenvectorBasis j).ofLp u₀ := by
      calc hS.eigenvalues j * dotProduct (hS.eigenvectorBasis j).ofLp u₀
          = dotProduct ((symmNormKernel π₀ P₀).mulVec (hS.eigenvectorBasis j).ofLp) u₀ := by
              rw [hS.mulVec_eigenvectorBasis j, smul_dotProduct, smul_eq_mul]
        _ = dotProduct (hS.eigenvectorBasis j).ofLp ((symmNormKernel π₀ P₀).mulVec u₀) :=
              isHermitian_dotProduct_mulVec_comm hS _ _
        _ = dotProduct (hS.eigenvectorBasis j).ofLp u₀ := by rw [hSu₀]
    exact (mul_eq_zero.mp (show (hS.eigenvalues j - 1) *
      dotProduct (hS.eigenvectorBasis j).ofLp u₀ = 0 by linarith)).resolve_left
        (sub_ne_zero.mpr hμne)
  have hφ0 : (hS.eigenvectorBasis j).ofLp ≠ 0 := fun h0 ↦ by
    have hE0 : hS.eigenvectorBasis j = 0 := by ext a; exact congrFun h0 a
    have hn : ‖hS.eigenvectorBasis j‖ = 1 := hS.eigenvectorBasis.orthonormal.1 j
    rw [hE0, norm_zero] at hn; exact zero_ne_one hn
  exact symmNormKernel_to_K_eig hπ hφ0 hφ_orth (hS.mulVec_eigenvectorBasis j)

/-- Nonconstant eigenvector dichotomy for `symmNormKernel π₀ P₀` under `LocalSpectrumCond`. -/
private lemma symmNormKernel_eig_props {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {d : ℕ}
    (hd : 2 ≤ d) {π₀ : Ω → ℝ} {P₀ : Matrix Ω Ω ℝ} (hspec : LocalSpectrumCond d π₀ P₀) (j : Ω) :
    let hS := symmNormKernel_isHermitian π₀ hspec.2.2.1
    (hS.eigenvalues j = 1 →
      (hS.eigenvectorBasis j).ofLp =
        dotProduct (hS.eigenvectorBasis j).ofLp (fun a ↦ Real.sqrt (π₀ a)) •
          fun a ↦ Real.sqrt (π₀ a)) ∧
    (hS.eigenvalues j ≠ 1 →
      -1 < hS.eigenvalues j ∧ ((d : ℝ) - 1) * hS.eigenvalues j < 1) := by
  set hS := symmNormKernel_isHermitian π₀ hspec.2.2.1
  set u₀ : Ω → ℝ := fun a ↦ Real.sqrt (π₀ a)
  constructor
  · intro hμ1
    have hu₀ : dotProduct u₀ u₀ = 1 := by
      simp only [u₀, dotProduct, Real.mul_self_sqrt (hspec.1 _).le]; exact hspec.2.1
    have hSu₀ : (symmNormKernel π₀ P₀).mulVec u₀ = u₀ :=
      symmNormKernel_mulVec_sqrt hspec.1 hspec.2.2.2.1
    let r : Ω → ℝ := (hS.eigenvectorBasis j).ofLp -
      dotProduct (hS.eigenvectorBasis j).ofLp u₀ • u₀
    have hr_orth : dotProduct r u₀ = 0 := by simp [r, sub_dotProduct, smul_dotProduct, hu₀]
    have hSr : (symmNormKernel π₀ P₀).mulVec r = (1 : ℝ) • r := by
      simp [r, Matrix.mulVec_sub, Matrix.mulVec_smul, hS.mulVec_eigenvectorBasis j, hμ1, hSu₀]
    have hr0 : r = 0 := by
      by_contra hne
      obtain ⟨hv0, hvorth, hveig⟩ := symmNormKernel_to_K_eig hspec.1 hne hr_orth hSr
      have hlt := (hspec.2.2.2.2 1 _ hv0 hvorth hveig).2
      have : (2 : ℝ) ≤ d := Nat.cast_le.mpr hd; linarith
    exact sub_eq_zero.mp hr0
  · intro hμne
    obtain ⟨hv0, hvorth, hveig⟩ :=
      symmNormKernel_eig_ne_one hspec.1 hspec.2.2.1 hspec.2.2.2.1 j hμne
    exact hspec.2.2.2.2 _ _ hv0 hvorth hveig

/-- Strict positivity of `(1 + S₀)` and `d (1 + S₀) - (d - 1)(1 + S₀)²` on `u₀^⊥ \ {0}`. -/
private lemma symmNormKernel_perp_pos {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {d : ℕ}
    (hd : 2 ≤ d) {π₀ : Ω → ℝ} {P₀ : Matrix Ω Ω ℝ} (hspec : LocalSpectrumCond d π₀ P₀)
    {w : Ω → ℝ} (hw0 : w ≠ 0) (hw_orth : dotProduct w (fun a ↦ Real.sqrt (π₀ a)) = 0) :
    0 < dotProduct w ((1 + symmNormKernel π₀ P₀).mulVec w) ∧
    0 < (d : ℝ) * dotProduct w ((1 + symmNormKernel π₀ P₀).mulVec w) -
      ((d : ℝ) - 1) * dotProduct ((1 + symmNormKernel π₀ P₀).mulVec w)
        ((1 + symmNormKernel π₀ P₀).mulVec w) := by
  set S := symmNormKernel π₀ P₀
  set hS := symmNormKernel_isHermitian π₀ hspec.2.2.1
  let α : Ω → ℝ := fun j ↦ dotProduct (hS.eigenvectorBasis j).ofLp w
  let μ : Ω → ℝ := hS.eigenvalues
  have hparseval : ∑ j : Ω, α j ^ 2 = dotProduct w w :=
    orthonormalBasis_sum_sq_dotProduct hS.eigenvectorBasis w
  have hw_pos : 0 < dotProduct w w := by
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hw0
    exact lt_of_lt_of_le (mul_self_pos.mpr ha)
      (Finset.single_le_sum (f := fun b ↦ w b * w b) (fun b _ ↦ mul_self_nonneg _)
        (Finset.mem_univ a))
  have h1S : dotProduct w ((1 + S).mulVec w) = ∑ j : Ω, (1 + μ j) * α j ^ 2 := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, ← hparseval,
      isHermitian_dotProduct_mulVec_eq_sum hS w, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hS2 : dotProduct (S.mulVec w) (S.mulVec w) = ∑ j : Ω, μ j ^ 2 * α j ^ 2 := by
    rw [← orthonormalBasis_sum_sq_dotProduct hS.eigenvectorBasis (S.mulVec w)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hdot : dotProduct (hS.eigenvectorBasis j).ofLp (S.mulVec w) = μ j * α j := by
      rw [← isHermitian_dotProduct_mulVec_comm hS, hS.mulVec_eigenvectorBasis j, smul_dotProduct,
        smul_eq_mul]
    rw [hdot]; ring
  have hquad2 : (d : ℝ) * dotProduct w ((1 + S).mulVec w) -
      ((d : ℝ) - 1) * dotProduct ((1 + S).mulVec w) ((1 + S).mulVec w) =
      ∑ j : Ω, (1 + μ j) * (1 - ((d : ℝ) - 1) * μ j) * α j ^ 2 := by
    have hexp : dotProduct ((1 + S).mulVec w) ((1 + S).mulVec w) =
        dotProduct w w + 2 * dotProduct w (S.mulVec w) + dotProduct (S.mulVec w) (S.mulVec w) := by
      rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, add_dotProduct, add_dotProduct,
        dotProduct_comm (S.mulVec w) w]; ring
    rw [hexp, h1S, ← hparseval, isHermitian_dotProduct_mulVec_eq_sum hS w, hS2,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [μ, α]; ring
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Ω, α j₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have : ∑ j : Ω, α j ^ 2 = 0 := Finset.sum_eq_zero fun j _ ↦ by simp [hall j]
    linarith [hparseval]
  have hterm : ∀ j : Ω, α j ≠ 0 → 0 < 1 + μ j ∧ 0 < 1 - ((d : ℝ) - 1) * μ j := fun j hj ↦ by
    have hprop := symmNormKernel_eig_props hd hspec j
    have hμne : μ j ≠ 1 := fun h1 ↦ hj (by
      change dotProduct (hS.eigenvectorBasis j).ofLp w = 0
      rw [hprop.1 h1, smul_dotProduct, smul_eq_mul, dotProduct_comm _ w, hw_orth, mul_zero])
    have hb := hprop.2 hμne; exact ⟨by linarith, by linarith⟩
  rw [hquad2, h1S]
  exact ⟨Finset.sum_pos' (fun j _ ↦ by
      by_cases hj : α j = 0; · simp [hj]
      · exact mul_nonneg (hterm j hj).1.le (sq_nonneg _))
      ⟨j₀, Finset.mem_univ j₀, mul_pos (hterm j₀ hj₀).1 (sq_pos_of_ne_zero hj₀)⟩,
    Finset.sum_pos' (fun j _ ↦ by
      by_cases hj : α j = 0; · simp [hj]
      · exact mul_nonneg (mul_nonneg (hterm j hj).1.le (hterm j hj).2.le) (sq_nonneg _))
      ⟨j₀, Finset.mem_univ j₀, mul_pos (mul_pos (hterm j₀ hj₀).1 (hterm j₀ hj₀).2)
        (sq_pos_of_ne_zero hj₀)⟩⟩

/-- Shared quadratic-form decomposition for `A₀ + P₀` via `symmNormKernel π₀ P₀`. -/
private lemma diag_add_P_quadForm {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {π₀ : Ω → ℝ} {P₀ : Matrix Ω Ω ℝ} (hπ : ∀ a, 0 < π₀ a) (hsum : ∑ a, π₀ a = 1)
    (hP : P₀.IsSymm) (hrow : ∀ a, ∑ b, P₀ a b = π₀ a) (v : Ω → ℝ) :
    let c : ℝ := dotProduct π₀ v
    let w : Ω → ℝ := fun a ↦ Real.sqrt (π₀ a) * (v a - c)
    dotProduct w (fun a ↦ Real.sqrt (π₀ a)) = 0 ∧
    dotProduct v ((Matrix.diagonal π₀ + P₀).mulVec v) =
      2 * c ^ 2 + dotProduct w ((1 + symmNormKernel π₀ P₀).mulVec w) := by
  intro c w
  let u₀ : Ω → ℝ := fun a ↦ Real.sqrt (π₀ a)
  have hw_orth : dotProduct w u₀ = 0 := by
    have h1 : dotProduct w u₀ = ∑ a, π₀ a * (v a - c) := Finset.sum_congr rfl fun a _ ↦ by
      simp only [w, u₀]; rw [mul_comm (Real.sqrt (π₀ a)), mul_assoc,
        Real.mul_self_sqrt (hπ a).le]; ring
    rw [h1]; simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
    exact sub_self _
  refine ⟨hw_orth, ?_⟩
  let z : Ω → ℝ := fun a ↦ Real.sqrt (π₀ a) * v a
  have hz_eq : z = c • u₀ + w := by
    funext a; simp only [z, u₀, w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hvz : dotProduct v ((Matrix.diagonal π₀ + P₀).mulVec v) =
      dotProduct z ((1 + symmNormKernel π₀ P₀).mulVec z) := by
    simp only [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]
    congr 1
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Matrix.mulVec_diagonal]; simp only [z]
      rw [show Real.sqrt (π₀ a) * v a * (Real.sqrt (π₀ a) * v a) =
        (Real.sqrt (π₀ a) * Real.sqrt (π₀ a)) * (v a * v a) by ring,
        Real.mul_self_sqrt (hπ a).le]; ring
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [Matrix.mulVec, dotProduct, symmNormKernel, Matrix.of_apply, z]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Real.sqrt_mul (hπ a).le (π₀ b)]
      field_simp [Real.sqrt_ne_zero'.mpr (hπ a), Real.sqrt_ne_zero'.mpr (hπ b)]
  have hSu₀ : (1 + symmNormKernel π₀ P₀).mulVec u₀ = (2 : ℝ) • u₀ := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, symmNormKernel_mulVec_sqrt hπ hrow]
    funext a; simp [u₀, two_mul]
  have hu₀_norm : dotProduct u₀ u₀ = 1 := by
    simp only [u₀, dotProduct, Real.mul_self_sqrt (hπ _).le]; exact hsum
  have hS1_herm : (1 + symmNormKernel π₀ P₀).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      (symmNormKernel_isHermitian π₀ hP).eq]
  have hcross : dotProduct u₀ ((1 + symmNormKernel π₀ P₀).mulVec w) = 0 := by
    rw [← isHermitian_dotProduct_mulVec_comm hS1_herm, hSu₀, smul_dotProduct, smul_eq_mul,
      dotProduct_comm u₀ w, hw_orth, mul_zero]
  rw [hvz, hz_eq, Matrix.mulVec_add, Matrix.mulVec_smul, hSu₀, smul_smul, add_dotProduct,
    dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_dotProduct,
    dotProduct_smul, hu₀_norm, hw_orth, hcross]
  simp only [smul_eq_mul]; ring

/-- Positive definiteness of `A₀ + P₀ = diag(π₀) + P₀` under `LocalSpectrumCond` (`2 ≤ d`). -/
theorem diag_add_P_posDef {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {d : ℕ} (hd : 2 ≤ d)
    {π₀ : Ω → ℝ} {P₀ : Matrix Ω Ω ℝ} (hspec : LocalSpectrumCond d π₀ P₀) :
    (Matrix.diagonal π₀ + P₀).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv0 ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.diagonal_transpose, Matrix.conjTranspose_eq_transpose_of_trivial, hspec.2.2.1.eq]
  · obtain ⟨hw_orth, hquad⟩ := diag_add_P_quadForm hspec.1 hspec.2.1 hspec.2.2.1 hspec.2.2.2.1 v
    rw [star_trivial, hquad]
    by_cases hw : (fun a ↦ Real.sqrt (π₀ a) * (v a - dotProduct π₀ v)) = 0
    · have hc0 : dotProduct π₀ v ≠ 0 := fun hc ↦ hv0 (funext fun a ↦ by
        have hwa := congrFun hw a; simp only [hc, sub_zero, Pi.zero_apply] at hwa
        exact (mul_eq_zero.mp hwa).resolve_left (Real.sqrt_ne_zero'.mpr (hspec.1 a)))
      simp [hw, mul_pos two_pos (sq_pos_of_ne_zero hc0)]
    · nlinarith [(symmNormKernel_perp_pos hd hspec hw hw_orth).1, sq_nonneg (dotProduct π₀ v)]

/-- Positive definiteness of the leading `k × k` minor `V₀'` of `V₀ = diag(π₀) + P₀ - 2 π₀ π₀ᵀ`
under `LocalSpectrumCond` (`2 ≤ d`). -/
theorem leadingMinor_V_posDef {k d : ℕ} (hd : 2 ≤ d)
    {π₀ : Fin (k + 1) → ℝ} {P₀ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    (hspec : LocalSpectrumCond d π₀ P₀) :
    (leadingMinor (saddleVMat π₀ P₀)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx0 ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, leadingMinor, Matrix.submatrix_apply,
      saddleVMat, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.vecMulVec_apply, hspec.2.2.1.apply]
    have hdiag : Matrix.diagonal π₀ j.castSucc i.castSucc =
        Matrix.diagonal π₀ i.castSucc j.castSucc := by
      by_cases hij : i = j <;> simp [Matrix.diagonal, hij, eq_comm]
    rw [hdiag]; ring
  · let v : Fin (k + 1) → ℝ := zeroExtend x
    obtain ⟨hw_orth, hAP⟩ := diag_add_P_quadForm hspec.1 hspec.2.1 hspec.2.2.1 hspec.2.2.2.1 v
    have hw0 : (fun a ↦ Real.sqrt (π₀ a) * (v a - dotProduct π₀ v)) ≠ 0 := fun hw ↦ by
      have hconst : ∀ a, v a = dotProduct π₀ v := fun a ↦ sub_eq_zero.mp
        ((mul_eq_zero.mp (congrFun hw a)).resolve_left (Real.sqrt_ne_zero'.mpr (hspec.1 a)))
      have hc0 : dotProduct π₀ v = 0 := by simpa [v, zeroExtend] using (hconst (Fin.last k)).symm
      exact hx0 (funext fun i ↦ by simpa [v, zeroExtend] using (hconst i.castSucc).trans hc0)
    have hrank1 : dotProduct v (((2 : ℝ) • Matrix.vecMulVec π₀ π₀).mulVec v) =
        2 * (dotProduct π₀ v) ^ 2 := by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.vecMulVec_mulVec,
        dotProduct_smul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
        dotProduct_comm v π₀]; ring
    rw [star_trivial, dotProduct_leadingMinor_mulVec, saddleVMat, Matrix.sub_mulVec,
      dotProduct_sub, hAP, hrank1, add_sub_cancel_left]
    exact (symmNormKernel_perp_pos hd hspec hw0 hw_orth).1

/-- Positive definiteness of the constrained Hessian `Jᵀ H₀ J` under `LocalSpectrumCond` (`2 ≤ d`),
where `H₀ = d (A₀ + P₀)⁻¹ - (d - 1) A₀⁻¹`. -/
theorem constrained_hessian_posDef {k d : ℕ} (hd : 2 ≤ d)
    {π₀ : Fin (k + 1) → ℝ} {P₀ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    (hspec : LocalSpectrumCond d π₀ P₀) :
    ((simplexJacobian k ℝ)ᵀ * saddleHessianMat d π₀ P₀ * simplexJacobian k ℝ).PosDef := by
  set A₀ := Matrix.diagonal π₀; let J := simplexJacobian k ℝ; let H₀ := saddleHessianMat d π₀ P₀
  have hAP_det : IsUnit (A₀ + P₀).det :=
    isUnit_iff_ne_zero.mpr (diag_add_P_posDef hd hspec).det_pos.ne'
  have hA_det : IsUnit A₀.det := isUnit_iff_ne_zero.mpr (by
    rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun a _ ↦ (hspec.1 a).ne')
  have hH₀_symm : H₀.IsSymm := by
    have hAP_s : (A₀ + P₀)ᵀ = A₀ + P₀ := by
      rw [Matrix.transpose_add, Matrix.diagonal_transpose, hspec.2.2.1.eq]
    rw [Matrix.IsSymm, show H₀ = (d : ℝ) • (A₀ + P₀)⁻¹ - ((d : ℝ) - 1) • A₀⁻¹ from rfl,
      Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_smul,
      Matrix.transpose_nonsing_inv, Matrix.transpose_nonsing_inv, hAP_s, Matrix.diagonal_transpose]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun h hh0 ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, hH₀_symm.eq, Matrix.mul_assoc]
  · let u := J.mulVec h; have hu_eq : u = tangentLift h := simplexJacobian_mulVec h
    have hu0 : u ≠ 0 := fun h0 ↦ hh0 (funext fun i ↦ by
      simpa [hu_eq, tangentLift] using congrFun h0 i.castSucc)
    let y := (A₀ + P₀)⁻¹.mulVec u
    have hAPy : (A₀ + P₀).mulVec y = u := by
      simp [y, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hAP_det]
    have hy_orth : ∑ a, π₀ a * y a = 0 := by
      have hsum : ∑ a, ((A₀ + P₀).mulVec y) a = 2 * ∑ a, π₀ a * y a := by
        simp only [A₀, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal,
          Finset.sum_add_distrib]
        have hPsum : ∑ a, (P₀.mulVec y) a = ∑ b, π₀ b * y b := by
          simp only [Matrix.mulVec, dotProduct]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [← Finset.sum_mul]
          have hcol : ∑ a, P₀ a b = π₀ b := by
            simpa only [← hspec.2.2.1.apply b] using hspec.2.2.2.1 b
          rw [hcol]
        rw [hPsum]; ring
      linarith [show ∑ a, ((A₀ + P₀).mulVec y) a = 0 by rw [hAPy, hu_eq]; exact sum_tangentLift h]
    let z : Fin (k + 1) → ℝ := fun a ↦ Real.sqrt (π₀ a) * y a
    have hz0 : z ≠ 0 := fun h0 ↦ hu0 (by
      rw [← hAPy, show y = 0 from funext fun a ↦ (mul_eq_zero.mp (congrFun h0 a)).resolve_left
        (Real.sqrt_ne_zero'.mpr (hspec.1 a))]; simp)
    have hz_orth : dotProduct z (fun a ↦ Real.sqrt (π₀ a)) = 0 := by
      have h1 : dotProduct z (fun a ↦ Real.sqrt (π₀ a)) = ∑ a, π₀ a * y a :=
        Finset.sum_congr rfl fun a _ ↦ by
          simp only [z]; rw [mul_comm (Real.sqrt (π₀ a)), mul_assoc,
            Real.mul_self_sqrt (hspec.1 a).le, mul_comm]
      rw [h1, hy_orth]
    have hu_z : ∀ a, u a = Real.sqrt (π₀ a) * ((1 + symmNormKernel π₀ P₀).mulVec z) a := fun a ↦ by
      rw [← hAPy, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal,
        Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, mul_add]
      congr 1
      · simp only [z]; rw [← mul_assoc, Real.mul_self_sqrt (hspec.1 a).le]
      · simp only [Matrix.mulVec, dotProduct, symmNormKernel, Matrix.of_apply, z, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Real.sqrt_mul (hspec.1 a).le (π₀ b)]
        field_simp [Real.sqrt_ne_zero'.mpr (hspec.1 a), Real.sqrt_ne_zero'.mpr (hspec.1 b)]
    have hAinv_u : ∀ a, (A₀⁻¹.mulVec u) a = u a / π₀ a := fun a ↦ by
      have ha := congrFun (by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA_det,
        Matrix.one_mulVec] : A₀.mulVec (A₀⁻¹.mulVec u) = u) a
      rw [Matrix.mulVec_diagonal] at ha
      exact (eq_div_iff (hspec.1 a).ne').mpr (by linarith)
    have hterm1 : dotProduct u ((A₀ + P₀)⁻¹.mulVec u) =
        dotProduct z ((1 + symmNormKernel π₀ P₀).mulVec z) :=
      Finset.sum_congr rfl fun a _ ↦ by change u a * y a = _; rw [hu_z a]; simp only [z]; ring
    have hterm2 : dotProduct u (A₀⁻¹.mulVec u) =
        dotProduct ((1 + symmNormKernel π₀ P₀).mulVec z)
          ((1 + symmNormKernel π₀ P₀).mulVec z) := Finset.sum_congr rfl fun a _ ↦ by
      rw [hAinv_u a, hu_z a]
      rw [show Real.sqrt (π₀ a) * ((1 + symmNormKernel π₀ P₀).mulVec z) a *
          (Real.sqrt (π₀ a) * ((1 + symmNormKernel π₀ P₀).mulVec z) a / π₀ a) =
          (Real.sqrt (π₀ a) * Real.sqrt (π₀ a) / π₀ a) *
            (((1 + symmNormKernel π₀ P₀).mulVec z) a *
              ((1 + symmNormKernel π₀ P₀).mulVec z) a) by ring,
        Real.mul_self_sqrt (hspec.1 a).le, div_self (hspec.1 a).ne', one_mul]
    have hquad : dotProduct h ((Jᵀ * H₀ * J).mulVec h) =
        (d : ℝ) * dotProduct z ((1 + symmNormKernel π₀ P₀).mulVec z) -
          ((d : ℝ) - 1) * dotProduct ((1 + symmNormKernel π₀ P₀).mulVec z)
            ((1 + symmNormKernel π₀ P₀).mulVec z) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]
      change dotProduct u (H₀.mulVec u) = _
      rw [show H₀ = (d : ℝ) • (A₀ + P₀)⁻¹ - ((d : ℝ) - 1) • A₀⁻¹ from rfl,
        Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_sub,
        dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hterm1, hterm2]
    rw [star_trivial, hquad]
    exact (symmNormKernel_perp_pos hd hspec hz0 hz_orth).2

private lemma saddleVMat_mulVec_one {m : ℕ} {𝕜 : Type*} [Field 𝕜]
    {π : Fin m → 𝕜} {P : Matrix (Fin m) (Fin m) 𝕜}
    (hπ_sum : ∑ a, π a = 1) (hP_row : ∀ a, ∑ b, P a b = π a) :
    (saddleVMat π P).mulVec (fun _ ↦ (1 : 𝕜)) = 0 := by
  funext a
  rw [saddleVMat, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal,
    mul_one, Pi.zero_apply]
  have hP1 : (P.mulVec fun _ ↦ (1 : 𝕜)) a = π a := by simp [Matrix.mulVec, dotProduct, hP_row a]
  have hπ1 : dotProduct π (fun _ ↦ (1 : 𝕜)) = 1 := by simp [dotProduct, hπ_sum]
  rw [hP1, hπ1]; simp; ring

/-- Exact inverse relation `V' * (Jᵀ (A + P)⁻¹ J) = I_k` over any field of characteristic `0`. -/
theorem leadingMinor_V_mul_J_AP_inv_J {k : ℕ} {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    {π : Fin (k + 1) → 𝕜} {P : Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜}
    (hπ_sum : ∑ a, π a = 1) (hP_symm : P.IsSymm) (hP_row : ∀ a, ∑ b, P a b = π a)
    (hAP_unit : IsUnit (Matrix.diagonal π + P).det) :
    leadingMinor (saddleVMat π P) *
      ((simplexJacobian k 𝕜)ᵀ * (Matrix.diagonal π + P)⁻¹ * simplexJacobian k 𝕜) = 1 := by
  set A := Matrix.diagonal π; let V := saddleVMat π P; let J := simplexJacobian k 𝕜
  have hV_one := saddleVMat_mulVec_one hπ_sum hP_row
  have hmul : ∀ h : Fin k → 𝕜, (leadingMinor V * (Jᵀ * (A + P)⁻¹ * J)).mulVec h = h := fun h ↦ by
    let u := J.mulVec h; have hu_eq : u = tangentLift h := simplexJacobian_mulVec h
    let w := (A + P)⁻¹.mulVec u
    have hAPw : (A + P).mulVec w = u := by
      simp [w, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hAP_unit]
    have hπw : dotProduct π w = 0 := by
      have hsum : ∑ a, ((A + P).mulVec w) a = 2 * dotProduct π w := by
        simp only [A, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal,
          Finset.sum_add_distrib]
        have hPsum : ∑ a, (P.mulVec w) a = dotProduct π w := by
          simp only [Matrix.mulVec, dotProduct]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [← Finset.sum_mul]
          have hcol : ∑ a, P a b = π b := by
            simpa only [← hP_symm.apply b] using hP_row b
          rw [hcol]
        rw [hPsum, dotProduct]; ring
      exact (mul_eq_zero.mp (hsum.symm.trans (by rw [hAPw, hu_eq]; exact sum_tangentLift h)))
        |>.resolve_left two_ne_zero
    have hVw : V.mulVec w = u := by
      rw [show V = (A + P) - (2 : 𝕜) • Matrix.vecMulVec π π from rfl, Matrix.sub_mulVec,
        Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, hAPw, hπw]; simp
    funext i
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      leadingMinor_mulVec_apply, zeroExtend_simplexJacobian_transpose_mulVec, Matrix.mulVec_sub,
      Matrix.mulVec_smul, hVw, hV_one, smul_zero, sub_zero]
    simp [u, hu_eq, tangentLift]
  ext i j
  simpa [Matrix.mulVec_single, Pi.single_apply, Matrix.one_apply] using
    congrFun (hmul (Pi.single j (1 : 𝕜))) i

/-- **Determinant identity (Appendix D.2 / Lemma D.3)**:
`det V' * det (Jᵀ H J) = det (I - (d - 1) R)` over any field of characteristic `0` where
`π a ≠ 0`, `∑ π = 1`, `P` is symmetric with row sums `π`, and `A + P` is invertible. -/
theorem det_V_mul_det_H_eq {k d : ℕ} {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    {π : Fin (k + 1) → 𝕜} {P : Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜}
    (hπ_ne : ∀ a, π a ≠ 0) (hπ_sum : ∑ a, π a = 1) (hP_symm : P.IsSymm)
    (hP_row : ∀ a, ∑ b, P a b = π a) (hAP_unit : IsUnit (Matrix.diagonal π + P).det) :
    (leadingMinor (saddleVMat π P)).det *
      ((simplexJacobian k 𝕜)ᵀ * saddleHessianMat d π P * simplexJacobian k 𝕜).det =
      (1 - ((d : 𝕜) - 1) • centeredKernel π P).det := by
  set A := Matrix.diagonal π; let V := saddleVMat π P; let V' := leadingMinor V
  let J := simplexJacobian k 𝕜; let H := saddleHessianMat d π P; let H' := Jᵀ * H * J
  let R := centeredKernel π P
  have hA_unit : IsUnit A.det := isUnit_iff_ne_zero.mpr (by
    rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun a _ ↦ hπ_ne a)
  have hV_one := saddleVMat_mulVec_one hπ_sum hP_row
  have hV_JAP := leadingMinor_V_mul_J_AP_inv_J hπ_sum hP_symm hP_row hAP_unit
  have hAinv_mul : ∀ u : Fin (k + 1) → 𝕜, ∀ a, (A⁻¹.mulVec u) a = u a / π a := fun u a ↦ by
    have ha := congrFun (by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA_unit,
      Matrix.one_mulVec] : A.mulVec (A⁻¹.mulVec u) = u) a
    rw [Matrix.mulVec_diagonal] at ha
    exact (eq_div_iff (hπ_ne a)).mpr (by rw [mul_comm]; exact ha)
  have hR_trans : Rᵀ = Matrix.of (fun a b ↦ P a b / π b - π a) := by
    ext a b; simp [R, centeredKernel, hP_symm.apply a b]
  have hJ_VH : J * (V' * H') = (1 - ((d : 𝕜) - 1) • Rᵀ) * J := by
    have hvec : ∀ h : Fin k → 𝕜,
        (J * (V' * H')).mulVec h = ((1 - ((d : 𝕜) - 1) • Rᵀ) * J).mulVec h := fun h ↦ by
      let u := J.mulVec h; have hu_sum : ∑ a, u a = 0 := by
        rw [show u = tangentLift h from simplexJacobian_mulVec h]; exact sum_tangentLift h
      have hVH_eq : V' * H' = (d : 𝕜) • (1 : Matrix (Fin k) (Fin k) 𝕜) -
          ((d : 𝕜) - 1) • (V' * (Jᵀ * A⁻¹ * J)) := by
        simp only [H', H, saddleHessianMat, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
          Matrix.smul_mul, ← Matrix.mul_assoc]
        rw [show V' * Jᵀ * (A + P)⁻¹ * J = V' * (Jᵀ * (A + P)⁻¹ * J) by simp [Matrix.mul_assoc],
          hV_JAP]
      have hJ_VA : J.mulVec ((V' * (Jᵀ * A⁻¹ * J)).mulVec h) = u + Rᵀ.mulVec u := by
        let y := A⁻¹.mulVec u
        have hπy : dotProduct π y = 0 := by
          have : ∀ a, π a * y a = u a := fun a ↦ by
            simp only [y, hAinv_mul u a, mul_div_cancel₀ _ (hπ_ne a)]
          simpa only [dotProduct, this] using hu_sum
        have hVy : V.mulVec y = u + Rᵀ.mulVec u := by
          funext a
          have hAy : (A.mulVec y) a = u a := by
            rw [Matrix.mulVec_diagonal]; simp only [y, hAinv_mul u a, mul_div_cancel₀ _ (hπ_ne a)]
          have hPy : (P.mulVec y) a = (Rᵀ.mulVec u) a := by
            simp only [Matrix.mulVec, dotProduct, hR_trans, Matrix.of_apply, sub_mul,
              Finset.sum_sub_distrib, ← Finset.mul_sum, hu_sum, mul_zero, sub_zero]
            exact Finset.sum_congr rfl fun b _ ↦ by
              rw [show y b = u b / π b from hAinv_mul u b]; ring
          rw [show V = (A + P) - (2 : 𝕜) • Matrix.vecMulVec π π from rfl, Matrix.sub_mulVec,
            Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, hπy]
          simp [hAy, hPy]
        have hRt_sum : ∑ a, (Rᵀ.mulVec u) a = 0 := by
          simp only [Matrix.mulVec, dotProduct, hR_trans, Matrix.of_apply, sub_mul,
            Finset.sum_sub_distrib, ← Finset.mul_sum, hu_sum, mul_zero, sub_zero]
          rw [Finset.sum_comm]
          have h1 : ∀ b, ∑ a, P a b / π b * u b = u b := fun b ↦ by
            rw [← Finset.sum_mul, ← Finset.sum_div]
            have hcol : ∑ a, P a b = π b := by
              simpa only [← hP_symm.apply b] using hP_row b
            rw [hcol, div_self (hπ_ne b), one_mul]
          simp_rw [h1]; exact hu_sum
        have hfirst : ∀ i : Fin k,
            ((V' * (Jᵀ * A⁻¹ * J)).mulVec h) i = (u + Rᵀ.mulVec u) i.castSucc := fun i ↦ by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            ← Matrix.mulVec_mulVec, leadingMinor_mulVec_apply,
            zeroExtend_simplexJacobian_transpose_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul,
            hVy, hV_one, smul_zero, sub_zero]
        rw [simplexJacobian_mulVec]
        funext a; refine Fin.lastCases ?_ (fun i ↦ by simp [tangentLift, hfirst i]) a
        have htot : ∑ b, (u + Rᵀ.mulVec u) b = 0 := by
          simp [Finset.sum_add_distrib, hu_sum, hRt_sum]
        rw [Fin.sum_univ_castSucc] at htot
        simp only [tangentLift, Fin.snoc_last, hfirst]
        exact (eq_neg_of_add_eq_zero_right htot).symm
      rw [← Matrix.mulVec_mulVec, hVH_eq, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul,
        Matrix.mulVec_smul, hJ_VA, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
        Matrix.smul_mulVec]
      funext a; simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
    ext a j; simpa [Matrix.mulVec_single] using congrFun (hvec (Pi.single j (1 : 𝕜))) a
  have hRt_π : Rᵀ.mulVec π = 0 := by
    funext a; simp only [Matrix.mulVec, dotProduct, hR_trans, Matrix.of_apply, sub_mul,
      Finset.sum_sub_distrib, ← Finset.mul_sum, hπ_sum, mul_one, Pi.zero_apply]
    simp_rw [div_mul_cancel₀ _ (hπ_ne _), hP_row a, sub_self]
  let M_R : Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜 := 1 - ((d : 𝕜) - 1) • Rᵀ
  let T : Matrix (Fin (k + 1)) (Fin k ⊕ Fin 1) 𝕜 :=
    Matrix.of fun a c ↦ Sum.elim (J a) (fun _ ↦ π a) c
  let S : Matrix (Fin k ⊕ Fin 1) (Fin (k + 1)) 𝕜 :=
    Matrix.of fun r b ↦ Sum.elim (fun i ↦ (if i.castSucc = b then 1 else 0) - π i.castSucc)
      (fun _ ↦ 1) r
  have hsumJ : ∀ j : Fin k, ∑ b, J b j = 0 := fun j ↦ sum_tangentLift (Pi.single j (1 : 𝕜))
  have hST : S * T = 1 := by
    ext r c; cases r with
    | inl i => cases c with
      | inl j =>
        simp only [Matrix.mul_apply, S, T, Matrix.of_apply, Sum.elim_inl, sub_mul,
          Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte, ← Finset.mul_sum, hsumJ j, mul_zero, sub_zero, Matrix.one_apply,
          Sum.inl.injEq]
        simp [J, simplexJacobian, tangentLift, Pi.single_apply, eq_comm]
      | inr _ =>
        simp [Matrix.mul_apply, S, T, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hπ_sum]
    | inr i => cases c with
      | inl j =>
        simp only [Matrix.mul_apply, S, T, Matrix.of_apply, Sum.elim_inr, Sum.elim_inl, one_mul,
          Matrix.one_apply, reduceCtorEq, ↓reduceIte]; exact hsumJ j
      | inr j => simp [Matrix.mul_apply, S, T, hπ_sum, Matrix.one_apply, Subsingleton.elim i j]
  have hMT : M_R * T = T * Matrix.fromBlocks (V' * H') 0 0 1 := by
    ext a c; cases c with
    | inl j =>
      have hcol := congrFun (congrFun hJ_VH a) j
      simp only [Matrix.mul_apply, T, Matrix.of_apply, Sum.elim_inl, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₂₁, Fintype.sum_sum_type, Matrix.zero_apply, mul_zero,
        Finset.sum_const_zero, add_zero] at hcol ⊢
      exact hcol.symm
    | inr _ =>
      have hMπ : (M_R.mulVec π) a = π a := by
        simp [M_R, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hRt_π]
      simp only [Matrix.mul_apply, T, Matrix.of_apply, Sum.elim_inr, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero,
        Finset.sum_const_zero, zero_add, Matrix.one_apply, Fin.eq_zero, ↓reduceIte, mul_one,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul]
      exact hMπ
  let e : Fin k ⊕ Fin 1 ≃ Fin (k + 1) := finSumFinEquiv
  let T' := T.submatrix id e.symm; let S' := S.submatrix e.symm id
  have hS'T' : S' * T' = 1 := by
    rw [show S' * T' = (S * T).submatrix e.symm e.symm from
      (Matrix.submatrix_mul_equiv S T e.symm (Equiv.refl _) e.symm).symm, hST]
    ext a b; simp [Matrix.one_apply]
  have hS'M'T' : S' * M_R * T' = (Matrix.fromBlocks (V' * H') 0 0 1).submatrix e.symm e.symm := by
    have h1 : S' * M_R = (S * M_R).submatrix e.symm id :=
      (Matrix.submatrix_mul_equiv S M_R e.symm (Equiv.refl _) id).symm
    rw [h1, show (S * M_R).submatrix e.symm id * T' = (S * M_R * T).submatrix e.symm e.symm from
      (Matrix.submatrix_mul_equiv (S * M_R) T e.symm (Equiv.refl _) e.symm).symm,
      Matrix.mul_assoc, hMT, ← Matrix.mul_assoc, hST, Matrix.one_mul]
  have hdet_eq : M_R.det = V'.det * H'.det := by
    have h1 := congrArg Matrix.det hS'M'T'
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_submatrix_equiv_self e.symm,
      Matrix.det_fromBlocks_zero₂₁, Matrix.det_mul, Matrix.det_one, mul_one] at h1
    have h2 : S'.det * T'.det = 1 := by rw [← Matrix.det_mul, hS'T', Matrix.det_one]
    linear_combination h1 - M_R.det * h2
  have hMR_trans : M_Rᵀ = 1 - ((d : 𝕜) - 1) • R := by
    simp [M_R, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul]
  rw [← hdet_eq, ← Matrix.det_transpose, hMR_trans]

/-- Convert a real nonconstant eigenvector of `(π₀, P₀)` at real `t` into a complex
`IsNonconstantEigenvalue` of `bk`. -/
private lemma isNonconstantEigenvalue_of_real {Ω : Type*} [Fintype Ω] {bk : BetheKernel Ω}
    {t : ℝ} (hPreal : ∀ a b, (bk.P (t : ℂ) a b).im = 0)
    {κ : ℝ} {v : Ω → ℝ} (hv0 : v ≠ 0)
    (hvorth : ∑ a : Ω, (bk.π (t : ℂ) a).re * v a = 0)
    (hveig : ∀ a : Ω, ∑ b : Ω, ((bk.P (t : ℂ) a b).re / (bk.π (t : ℂ) a).re) * v b = κ * v a) :
    IsNonconstantEigenvalue bk (t : ℂ) (κ : ℂ) := by
  have hPC : ∀ a b, bk.P (t : ℂ) a b = ((bk.P (t : ℂ) a b).re : ℂ) := fun a b ↦
    Complex.ext rfl (hPreal a b)
  have hπC : ∀ a, bk.π (t : ℂ) a = ((bk.π (t : ℂ) a).re : ℂ) := fun a ↦
    Complex.ext rfl (by simp [BetheKernel.π, hPreal])
  refine ⟨fun a ↦ (v a : ℂ), fun h0 ↦ hv0 (funext fun a ↦ Complex.ofReal_injective
      (by simpa using congrFun h0 a)), ?_, fun a ↦ ?_⟩
  · calc ∑ a : Ω, bk.π (t : ℂ) a * (v a : ℂ)
        = ∑ a : Ω, (((bk.π (t : ℂ) a).re * v a : ℝ) : ℂ) :=
            Finset.sum_congr rfl fun a _ ↦ by rw [hπC a]; simp
      _ = ((∑ a : Ω, (bk.π (t : ℂ) a).re * v a : ℝ) : ℂ) := (Complex.ofReal_sum _ _).symm
      _ = 0 := by rw [hvorth, Complex.ofReal_zero]
  · have hK : ∀ b, bk.K (t : ℂ) a b = (((bk.P (t : ℂ) a b).re / (bk.π (t : ℂ) a).re : ℝ) : ℂ) :=
      fun b ↦ by rw [BetheKernel.K, hPC a b, hπC a]; simp
    calc ∑ b : Ω, bk.K (t : ℂ) a b * (v b : ℂ)
        = ∑ b : Ω, ((((bk.P (t : ℂ) a b).re / (bk.π (t : ℂ) a).re) * v b : ℝ) : ℂ) :=
            Finset.sum_congr rfl fun b _ ↦ by rw [hK b, Complex.ofReal_mul]
      _ = ((∑ b : Ω, ((bk.P (t : ℂ) a b).re / (bk.π (t : ℂ) a).re) * v b : ℝ) : ℂ) :=
            (Complex.ofReal_sum _ _).symm
      _ = (κ : ℂ) * (v a : ℂ) := by rw [hveig a, Complex.ofReal_mul]

/-- **First-moment spectral bridge**: for any `BetheKernel Ω` at a real point `t` with real
`P(t)`, positive `π(t)` summing to `1`, `2 ≤ d`, `StrictKS bk d t`, and every nonconstant
eigenvalue `κ` satisfying `(d - 1) κ.re < 1`, `LocalSpectrumCond d π₀ P₀` holds. -/
theorem localSpectrumCond_of_strictKS {Ω : Type*} [Fintype Ω] {bk : BetheKernel Ω} {d : ℕ}
    (hd : 2 ≤ d) {t : ℝ}
    (hPreal : ∀ a b : Ω, (bk.P (t : ℂ) a b).im = 0)
    (hπpos : ∀ a : Ω, 0 < (bk.π (t : ℂ) a).re)
    (hπsum : ∑ a : Ω, (bk.π (t : ℂ) a).re = 1)
    (hKS : StrictKS bk d t)
    (hupper : ∀ κ : ℂ, IsNonconstantEigenvalue bk (t : ℂ) κ → ((d : ℝ) - 1) * κ.re < 1) :
    LocalSpectrumCond d (fun a ↦ (bk.π (t : ℂ) a).re)
      (Matrix.of fun a b ↦ (bk.P (t : ℂ) a b).re) := by
  refine ⟨hπpos, hπsum, by ext a b; exact congrArg Complex.re (bk.P_symm (t : ℂ) b a),
    fun a ↦ by simp [BetheKernel.π], fun κ v hv0 hvorth hveig ↦ ?_⟩
  have hne := isNonconstantEigenvalue_of_real hPreal hv0 hvorth hveig
  have hks := hKS (κ : ℂ) hne
  have hup := hupper (κ : ℂ) hne
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.ofReal_re] at hks hup
  have hd1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by have : (2 : ℝ) ≤ d := Nat.cast_le.mpr hd; linarith
  have hsq : κ ^ 2 < 1 := by nlinarith [sq_nonneg κ]
  exact ⟨by nlinarith, hup⟩

/-- **Second-moment (paired) spectral bridge**: under the same `StrictKS` + upper-bound hypotheses
on `bk : BetheKernel Ω` (`2 ≤ d`), the tensor-product kernel `(π₀ ⊗ π₀, P₀ ⊗ P₀)` on `Ω × Ω`
satisfies `LocalSpectrumCond d`. -/
theorem localSpectrumCond_paired_of_strictKS {Ω : Type*} [Fintype Ω]
    {bk : BetheKernel Ω} {d : ℕ} (hd : 2 ≤ d) {t : ℝ}
    (hPreal : ∀ a b : Ω, (bk.P (t : ℂ) a b).im = 0)
    (hπpos : ∀ a : Ω, 0 < (bk.π (t : ℂ) a).re)
    (hπsum : ∑ a : Ω, (bk.π (t : ℂ) a).re = 1)
    (hKS : StrictKS bk d t)
    (hupper : ∀ κ : ℂ, IsNonconstantEigenvalue bk (t : ℂ) κ → ((d : ℝ) - 1) * κ.re < 1) :
    let π₁ : Ω → ℝ := fun a ↦ (bk.π (t : ℂ) a).re
    let P₁ : Matrix Ω Ω ℝ := Matrix.of fun a b ↦ (bk.P (t : ℂ) a b).re
    LocalSpectrumCond d (fun p : Ω × Ω ↦ π₁ p.1 * π₁ p.2) (pairedEdgeMatrix P₁ P₁) := by
  classical
  intro π₁ P₁
  have hspec1 := localSpectrumCond_of_strictKS hd hPreal hπpos hπsum hKS hupper
  set S₁ := symmNormKernel π₁ P₁; set hS₁ := symmNormKernel_isHermitian π₁ hspec1.2.2.1
  let b₁ := hS₁.eigenvectorBasis; let μ₁ := hS₁.eigenvalues
  let π₂ : Ω × Ω → ℝ := fun p ↦ π₁ p.1 * π₁ p.2
  let P₂ : Matrix (Ω × Ω) (Ω × Ω) ℝ := pairedEdgeMatrix P₁ P₁
  have hπ₂_pos : ∀ p, 0 < π₂ p := fun p ↦ mul_pos (hπpos p.1) (hπpos p.2)
  have hπ₂_sum : ∑ p : Ω × Ω, π₂ p = 1 := by
    have hs1 : ∑ a, π₁ a = 1 := hπsum
    rw [Fintype.sum_prod_type]; simp_rw [π₂, ← Finset.mul_sum, hs1, mul_one, hs1]
  have hP₂_symm : P₂.IsSymm := by
    have hP1s : ∀ a b, P₁ a b = P₁ b a := fun a b ↦ hspec1.2.2.1.apply b a
    ext p q; simp only [P₂, pairedEdgeMatrix, Matrix.transpose_apply, Matrix.of_apply]
    rw [hP1s q.1 p.1, hP1s q.2 p.2]
  have hP₂_row : ∀ p, ∑ q : Ω × Ω, P₂ p q = π₂ p := fun p ↦ by
    rw [Fintype.sum_prod_type]
    have hrow1 : ∀ a, ∑ b, P₁ a b = π₁ a := hspec1.2.2.2.1
    simp only [P₂, pairedEdgeMatrix, Matrix.of_apply, ← Finset.mul_sum]
    simp_rw [hrow1]; rw [← Finset.sum_mul, hrow1]
  refine ⟨hπ₂_pos, hπ₂_sum, hP₂_symm, hP₂_row, fun κ v hv0 hvorth hveig ↦ ?_⟩
  let w : Ω × Ω → ℝ := fun p ↦ Real.sqrt (π₂ p) * v p
  let u₂ : Ω × Ω → ℝ := fun p ↦ Real.sqrt (π₂ p)
  have hw0 : w ≠ 0 := fun h0 ↦ hv0 (funext fun p ↦
    (mul_eq_zero.mp (congrFun h0 p)).resolve_left (Real.sqrt_ne_zero'.mpr (hπ₂_pos p)))
  have hw_orth : dotProduct w u₂ = 0 := by
    have : ∀ p, w p * u₂ p = π₂ p * v p := fun p ↦ by
      simp only [w, u₂]; rw [mul_comm (Real.sqrt (π₂ p)), mul_assoc,
        Real.mul_self_sqrt (hπ₂_pos p).le, mul_comm]
    simpa only [dotProduct, this] using hvorth
  set S₂ := symmNormKernel π₂ P₂
  have hS₂_eq : ∀ p q, S₂ p q = S₁ p.1 q.1 * S₁ p.2 q.2 := fun p q ↦ by
    simp only [S₂, S₁, symmNormKernel, Matrix.of_apply, P₂, pairedEdgeMatrix, π₂]
    rw [show π₁ p.1 * π₁ p.2 * (π₁ q.1 * π₁ q.2) = (π₁ p.1 * π₁ q.1) * (π₁ p.2 * π₁ q.2) by ring,
      Real.sqrt_mul (mul_nonneg (hπpos p.1).le (hπpos q.1).le), mul_div_mul_comm]
  have hS₂w : S₂.mulVec w = κ • w := by
    funext p
    have hp := hveig p
    simp only [S₂, symmNormKernel, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply,
      smul_eq_mul, w]
    have hterm : ∀ q, P₂ p q / Real.sqrt (π₂ p * π₂ q) * (Real.sqrt (π₂ q) * v q) =
        Real.sqrt (π₂ p) * (P₂ p q / π₂ p * v q) := fun q ↦ by
      have hsqp : Real.sqrt (π₂ p) ≠ 0 := Real.sqrt_ne_zero'.mpr (hπ₂_pos p)
      have hsqq : Real.sqrt (π₂ q) ≠ 0 := Real.sqrt_ne_zero'.mpr (hπ₂_pos q)
      calc P₂ p q / Real.sqrt (π₂ p * π₂ q) * (Real.sqrt (π₂ q) * v q)
          = P₂ p q / (Real.sqrt (π₂ p) * Real.sqrt (π₂ q)) * (Real.sqrt (π₂ q) * v q) := by
              rw [Real.sqrt_mul (hπ₂_pos p).le]
        _ = Real.sqrt (π₂ p) * (P₂ p q / (Real.sqrt (π₂ p) * Real.sqrt (π₂ p)) * v q) := by
              field_simp [hsqp, hsqq]
        _ = Real.sqrt (π₂ p) * (P₂ p q / π₂ p * v q) := by rw [Real.mul_self_sqrt (hπ₂_pos p).le]
    rw [Finset.sum_congr rfl fun q _ ↦ hterm q, ← Finset.mul_sum, hp]; ring
  let e₂ : Ω → Ω → Ω × Ω → ℝ := fun r s p ↦ (b₁ r).ofLp p.1 * (b₁ s).ofLp p.2
  have hc_sum : ∑ s : Ω, ∑ r : Ω, (dotProduct (e₂ r s) w) ^ 2 = dotProduct w w := by
    have hinner : ∀ s : Ω, ∑ r : Ω, (dotProduct (e₂ r s) w) ^ 2 =
        ∑ a₁ : Ω, (dotProduct (b₁ s).ofLp (fun a₂ ↦ w (a₁, a₂))) ^ 2 := fun s ↦ by
      have heq : ∀ r : Ω, dotProduct (e₂ r s) w =
          dotProduct (b₁ r).ofLp (fun a₁ ↦ dotProduct (b₁ s).ofLp (fun a₂ ↦ w (a₁, a₂))) :=
        fun r ↦ by
          rw [dotProduct, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
          simp only [e₂, dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [heq]
      exact (orthonormalBasis_sum_sq_dotProduct b₁ _).trans
        (Finset.sum_congr rfl fun _ _ ↦ (sq _).symm)
    simp_rw [hinner]; rw [Finset.sum_comm]
    simp_rw [orthonormalBasis_sum_sq_dotProduct b₁]
    simp only [dotProduct]; exact (Fintype.sum_prod_type fun p : Ω × Ω ↦ w p * w p).symm
  have hw_pos : 0 < dotProduct w w := by
    obtain ⟨p, hp⟩ := Function.ne_iff.mp hw0
    exact lt_of_lt_of_le (mul_self_pos.mpr hp)
      (Finset.single_le_sum (f := fun q ↦ w q * w q) (fun q _ ↦ mul_self_nonneg _)
        (Finset.mem_univ p))
  obtain ⟨r, s, hrs⟩ : ∃ r s : Ω, dotProduct (e₂ r s) w ≠ 0 := by
    by_contra hall; push Not at hall
    have : ∑ s : Ω, ∑ r : Ω, (dotProduct (e₂ r s) w) ^ 2 = 0 :=
      Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun r _ ↦ by simp [hall r s]
    linarith
  have hS₂e : S₂.mulVec (e₂ r s) = (μ₁ r * μ₁ s) • e₂ r s := by
    funext p
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, hS₂_eq, e₂, Pi.smul_apply,
      smul_eq_mul]
    have hsplit : ∑ q₁ : Ω, ∑ q₂ : Ω, S₁ p.1 q₁ * S₁ p.2 q₂ * ((b₁ r).ofLp q₁ * (b₁ s).ofLp q₂) =
        (∑ q₁ : Ω, S₁ p.1 q₁ * (b₁ r).ofLp q₁) * (∑ q₂ : Ω, S₁ p.2 q₂ * (b₁ s).ofLp q₂) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q₂ _ ↦ by ring
    rw [hsplit]
    have hr := congrFun (hS₁.mulVec_eigenvectorBasis r) p.1
    have hs := congrFun (hS₁.mulVec_eigenvectorBasis s) p.2
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hr hs
    rw [hr, hs]; ring
  have hκ_eq : κ = μ₁ r * μ₁ s := mul_right_cancel₀ hrs (by
    calc κ * dotProduct (e₂ r s) w = dotProduct (e₂ r s) (S₂.mulVec w) := by
            rw [hS₂w, dotProduct_smul, smul_eq_mul]
      _ = dotProduct (S₂.mulVec (e₂ r s)) w :=
            (isHermitian_dotProduct_mulVec_comm (symmNormKernel_isHermitian π₂ hP₂_symm) _ _).symm
      _ = (μ₁ r * μ₁ s) * dotProduct (e₂ r s) w := by rw [hS₂e, smul_dotProduct, smul_eq_mul])
  have hnot_both : ¬ (μ₁ r = 1 ∧ μ₁ s = 1) := by
    rintro ⟨hr1, hs1⟩
    have hr_eq : (b₁ r).ofLp = dotProduct (b₁ r).ofLp (fun a ↦ Real.sqrt (π₁ a)) •
        fun a ↦ Real.sqrt (π₁ a) := (symmNormKernel_eig_props hd hspec1 r).1 hr1
    have hs_eq : (b₁ s).ofLp = dotProduct (b₁ s).ofLp (fun a ↦ Real.sqrt (π₁ a)) •
        fun a ↦ Real.sqrt (π₁ a) := (symmNormKernel_eig_props hd hspec1 s).1 hs1
    have he2_eq : e₂ r s =
        (dotProduct (b₁ r).ofLp (fun a ↦ Real.sqrt (π₁ a)) *
          dotProduct (b₁ s).ofLp (fun a ↦ Real.sqrt (π₁ a))) • u₂ := by
      funext p
      have hrp := congrFun hr_eq p.1; have hsp := congrFun hs_eq p.2
      simp only [Pi.smul_apply, smul_eq_mul] at hrp hsp
      simp only [e₂, hrp, hsp, u₂, π₂, Pi.smul_apply, smul_eq_mul]
      rw [Real.sqrt_mul (hπpos p.1).le (π₁ p.2)]; ring
    rw [he2_eq, smul_dotProduct, smul_eq_mul, dotProduct_comm u₂ w, hw_orth, mul_zero] at hrs
    exact hrs rfl
  rw [hκ_eq]
  by_cases hr1 : μ₁ r = 1
  · simpa [hr1] using (symmNormKernel_eig_props hd hspec1 s).2 (fun hs1 ↦ hnot_both ⟨hr1, hs1⟩)
  · by_cases hs1 : μ₁ s = 1
    · simpa [hs1] using (symmNormKernel_eig_props hd hspec1 r).2 hr1
    · have hKS_eig : ∀ j : Ω, μ₁ j ≠ 1 → ((d : ℝ) - 1) * μ₁ j ^ 2 < 1 := fun j hjne ↦ by
        obtain ⟨hv0', hvorth', hveig'⟩ :=
          symmNormKernel_eig_ne_one hspec1.1 hspec1.2.2.1 hspec1.2.2.2.1 j hjne
        simpa [Complex.norm_real, Real.norm_eq_abs, sq_abs] using
          hKS (μ₁ j : ℂ) (isNonconstantEigenvalue_of_real hPreal hv0' hvorth' hveig')
      have hkr := hKS_eig r hr1; have hks := hKS_eig s hs1
      have hd1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by have : (2 : ℝ) ≤ d := Nat.cast_le.mpr hd; linarith
      have hr_sq : μ₁ r ^ 2 < 1 := by nlinarith [sq_nonneg (μ₁ r)]
      have hs_sq : μ₁ s ^ 2 < 1 := by nlinarith [sq_nonneg (μ₁ s)]
      have hprod_sq : (μ₁ r * μ₁ s) ^ 2 < 1 := by
        rw [mul_pow]; nlinarith [sq_nonneg (μ₁ r), sq_nonneg (μ₁ s)]
      exact ⟨by nlinarith [sq_nonneg (μ₁ r * μ₁ s + 1)],
        by nlinarith [sq_nonneg (μ₁ r - μ₁ s)]⟩

end SpectralAndMatrices

end Papers.arxiv_2610_40510
