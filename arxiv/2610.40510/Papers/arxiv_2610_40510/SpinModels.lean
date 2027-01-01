module
/- Source paper attribution: Formalization of: Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold",
arXiv:2610.40510v2, https://arxiv.org/abs/2610.40510 (author-contributed under the Google CLA and
Apache-2.0). -/

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.MetricSpace.Polish
public import PaperLib.Probability.Combinatorics.ConfigurationModel.Basic
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Measure.Prokhorov
import PaperLib.Probability.Combinatorics.ConfigurationModel.Concentration
import TauCeti.Analysis.Complex.Conformal.Montel.Precompact
import TauCeti.MeasureTheory.Measure.Prokhorov

/-!
# Spin Models, Configuration Model, Bethe Functional, and Analytical Preliminaries

Formalization of Section 2.4 (Preliminaries), Definition 1.1 (geometric replica symmetry),
Conditions 1–2, and the variational RSB thresholds (Eqs. 32 and 34) of Chen–Wang–Zhang,
*Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold*
(arXiv:2610.40510v2).
-/

public section

namespace Papers.arxiv_2610_40510

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators ENNReal Finset ProbabilityTheory

/-! ### 1. Configuration model and random `d`-regular graphs (Defs. 2.1–2.2, Lemma 2.3) -/

section ConfigModel

/-- A vertex count `n` is *admissible* for `d` if `3 ≤ d`, `d + 1 ≤ n`, and `Even (d * n)`. -/
@[expose] def AdmissibleN (d n : ℕ) : Prop := 3 ≤ d ∧ d + 1 ≤ n ∧ Even (d * n)

/-- The filter of admissible vertex counts `n → ∞` for regular degree `d`. -/
@[expose]
def admissibleFilter (d : ℕ) : Filter ℕ := Filter.atTop ⊓ Filter.principal {n | AdmissibleN d n}

/-- For every `d ≥ 3`, `admissibleFilter d` is nontrivial. -/
theorem neBot_admissibleFilter {d : ℕ} (hd : 3 ≤ d) : (admissibleFilter d).NeBot := by
  rw [admissibleFilter, Filter.inf_principal_neBot_iff]
  intro s hs; rcases Filter.mem_atTop_sets.mp hs with ⟨N, hN⟩
  exact ⟨2 * max N (d + 1), hN _ (by omega), hd, by omega, ⟨d * max N (d + 1), by ring⟩⟩

/-- Convergence along `admissibleFilter d` unpacks to the standard limit over admissible `n`. -/
theorem tendsto_admissibleFilter_iff {α : Type*} [TopologicalSpace α] {f : ℕ → α} {d : ℕ} {a : α} :
    Tendsto f (admissibleFilter d) (𝓝 a) ↔
      ∀ s ∈ 𝓝 a, ∃ N : ℕ, ∀ n ≥ N, AdmissibleN d n → f n ∈ s := by
  rw [admissibleFilter, Filter.tendsto_def]
  simp only [Filter.mem_inf_principal, Filter.mem_atTop_sets, mem_ofPred_eq]; rfl

/-- Labelled half-edges for the `d`-regular configuration model on `Fin n`. -/
abbrev RegHalfEdge (d n : ℕ) : Type := SimpleGraph.HalfEdge (fun _ : Fin n => d)

/-- Permutations of labelled half-edges for the `d`-regular configuration model on `Fin n`. -/
abbrev RegPairing (d n : ℕ) : Type := Equiv.Perm (RegHalfEdge d n)

/-- Discrete measurable space on labelled half-edge pairings for `d`-regular graphs on `Fin n`. -/
scoped instance instMeasurableSpaceRegPairing (d n : ℕ) : MeasurableSpace (RegPairing d n) := ⊤

/-- Singletons are measurable under the discrete `σ`-algebra on regular half-edge pairings. -/
@[expose] scoped instance instDiscreteMeasurableSpaceRegPairing (d n : ℕ) :
    DiscreteMeasurableSpace (RegPairing d n) := ⟨fun _ => trivial⟩

/-- The `d`-regular configuration model `CM_{n,d}` (Definition 2.1). -/
noncomputable abbrev cmMeasure (d n : ℕ) : Measure (RegPairing d n) :=
  SimpleGraph.configPairingMeasure (fun _ : Fin n => d)

/-- The uniform distribution `𝒢_{n,d}` on simple `d`-regular graphs on `Fin n` (Def. 2.2). -/
noncomputable abbrev rrgMeasure (d n : ℕ) : Measure (SimpleGraph (Fin n)) :=
  SimpleGraph.uniformPrescribedDegreeMeasure (fun _ : Fin n => d)

/-- For admissible `(d, n)`, `cmMeasure d n` is a probability measure. -/
theorem isProbabilityMeasure_cmMeasure {d n : ℕ} (hadm : AdmissibleN d n) :
    IsProbabilityMeasure (cmMeasure d n) :=
  SimpleGraph.isProbabilityMeasure_configPairingMeasure (by simpa [mul_comm] using hadm.2.2)

/-- Conditioning `cmMeasure d n` on `IsSimplePairing` yields `rrgMeasure d n` (Definition 2.2). -/
theorem map_cond_isSimplePairing_cmMeasure (d n : ℕ) :
    ((cmMeasure d n)[|{σ | SimpleGraph.IsSimplePairing σ}]).map
        SimpleGraph.pairingToSimpleGraph = rrgMeasure d n :=
  SimpleGraph.map_cond_isSimplePairing_configPairingMeasure (fun _ : Fin n => d)

/-- The finite set of unordered half-edge pairs `{s(x, g x)}` induced by a permutation `g`. -/
@[expose] def pairingEdges {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ}
    (g : Equiv.Perm (SimpleGraph.HalfEdge d)) : Finset (Sym2 (SimpleGraph.HalfEdge d)) :=
  Finset.univ.image fun x => s(x, g x)

/-- Membership characterization for `pairingEdges`. -/
@[simp]
theorem mem_pairingEdges_iff {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ}
    {g : Equiv.Perm (SimpleGraph.HalfEdge d)} {e : Sym2 (SimpleGraph.HalfEdge d)} :
    e ∈ pairingEdges g ↔ ∃ x : SimpleGraph.HalfEdge d, s(x, g x) = e := by simp [pairingEdges]

private lemma filter_sym2_eq_pair {α : Type*} [Fintype α] [DecidableEq α]
    {g : Equiv.Perm α} (hg : SimpleGraph.IsPairing g) (a : α) :
    Finset.univ.filter (fun x : α => s(x, g x) = s(a, g a)) = {a, g a} := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Sym2.eq_iff]
  exact ⟨fun h => h.elim (fun ⟨h, _⟩ => .inl h) (fun ⟨h, _⟩ => .inr h),
    fun h => h.elim (fun h => .inl ⟨h, by rw [h]⟩) (fun h => .inr ⟨h, by rw [h, hg.apply_apply]⟩)⟩

/-- Twice the number of multigraph edges of a pairing `g` equals `∑ v, d v`. -/
theorem two_mul_card_pairingEdges {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ}
    {g : Equiv.Perm (SimpleGraph.HalfEdge d)} (hg : SimpleGraph.IsPairing g) :
    2 * #(pairingEdges g) = ∑ v : V, d v := by
  have hcard : Fintype.card (SimpleGraph.HalfEdge d) =
      ∑ e ∈ pairingEdges g, #(Finset.univ.filter fun x => s(x, g x) = e) := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise fun x _ => Finset.mem_image_of_mem _ (Finset.mem_univ x)
  rw [Finset.sum_congr (g := fun _ => 2) rfl fun e he => by
      rcases mem_pairingEdges_iff.mp he with ⟨a, rfl⟩
      rw [filter_sym2_eq_pair hg a, Finset.card_pair (hg.apply_ne a).symm],
    Finset.sum_const, smul_eq_mul, mul_comm, SimpleGraph.card_halfEdge] at hcard
  exact hcard.symm

/-- For a pairing `g`, `∏_{e ∈ pairingEdges g} f(e₁) f(e₂) = ∏_v f(v)^{d v}`. -/
theorem prod_pairingEdges_endpoints {V M : Type*} [Fintype V] [DecidableEq V] [CommMonoid M]
    {d : V → ℕ} {g : Equiv.Perm (SimpleGraph.HalfEdge d)} (hg : SimpleGraph.IsPairing g)
    (f : V → M) :
    (∏ e ∈ pairingEdges g,
        Sym2.lift ⟨fun x y : SimpleGraph.HalfEdge d => f x.1 * f y.1,
          fun _ _ => mul_comm _ _⟩ e) = ∏ v : V, f v ^ d v := by
  have hfib := (Finset.prod_fiberwise_of_maps_to (s := Finset.univ)
    (g := fun x : SimpleGraph.HalfEdge d => s(x, g x)) (t := pairingEdges g)
    (fun x _ => Finset.mem_image_of_mem _ (Finset.mem_univ x)) (fun x => f x.1)).symm
  rw [Finset.prod_congr (g := Sym2.lift ⟨fun x y : SimpleGraph.HalfEdge d => f x.1 * f y.1,
      fun _ _ => mul_comm _ _⟩) rfl fun e he => by
      rcases mem_pairingEdges_iff.mp he with ⟨a, rfl⟩
      rw [filter_sym2_eq_pair hg a, Finset.prod_pair (hg.apply_ne a).symm]; rfl] at hfib
  rw [← hfib]; change ∏ x : Σ v : V, Fin (d v), f x.1 = _
  rw [Fintype.prod_sigma]; simp [Finset.prod_const]

private lemma pairingEdges_bijOn_edgeFinset {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ}
    {g : Equiv.Perm (SimpleGraph.HalfEdge d)} (hg : SimpleGraph.IsSimplePairing g)
    [Fintype (SimpleGraph.pairingToSimpleGraph g).edgeSet] :
    BijOn (Sym2.map Sigma.fst) (pairingEdges g : Set (Sym2 (SimpleGraph.HalfEdge d)))
      ((SimpleGraph.pairingToSimpleGraph g).edgeFinset : Set (Sym2 V)) := by
  refine ⟨fun e he => ?_, fun e₁ he₁ e₂ he₂ hmap => ?_, fun e he => ?_⟩
  · rcases mem_pairingEdges_iff.mp (Finset.mem_coe.mp he) with ⟨x, rfl⟩
    exact Finset.mem_coe.mpr (SimpleGraph.mem_edgeFinset.mpr
      (hg.pairingToSimpleGraph_adj.mpr ⟨x.2, rfl⟩))
  · rcases mem_pairingEdges_iff.mp (Finset.mem_coe.mp he₁) with ⟨x, rfl⟩
    rcases mem_pairingEdges_iff.mp (Finset.mem_coe.mp he₂) with ⟨y, rfl⟩
    rcases Sym2.eq_iff.mp (show s(x.1, (g x).1) = s(y.1, (g y).1) from hmap) with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hg.eq_of_fst_eq h1 h2]
    · rw [hg.eq_of_fst_eq h1 (by rw [hg.isPairing.apply_apply y]; exact h2),
        hg.isPairing.apply_apply y, Sym2.eq_swap]
  · rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      rcases hg.pairingToSimpleGraph_adj.mp he with ⟨h, hh⟩
      exact ⟨s(⟨u, h⟩, g ⟨u, h⟩), Finset.mem_coe.mpr (mem_pairingEdges_iff.mpr ⟨⟨u, h⟩, rfl⟩),
        by change s(u, (g ⟨u, h⟩).1) = s(u, v); rw [hh]⟩

/-- Edge products over `pairingEdges g` agree with `(pairingToSimpleGraph g).edgeFinset`. -/
theorem prod_pairingEdges_eq_simpleGraph {V M : Type*} [Fintype V] [DecidableEq V] [CommMonoid M]
    {d : V → ℕ} {g : Equiv.Perm (SimpleGraph.HalfEdge d)} (hg : SimpleGraph.IsSimplePairing g)
    [Fintype (SimpleGraph.pairingToSimpleGraph g).edgeSet]
    (w : V → V → M) (hw : ∀ u v, w u v = w v u) :
    (∏ e ∈ pairingEdges g,
        Sym2.lift ⟨fun x y : SimpleGraph.HalfEdge d => w x.1 y.1, fun _ _ => hw _ _⟩ e) =
      ∏ e ∈ (SimpleGraph.pairingToSimpleGraph g).edgeFinset, Sym2.lift ⟨w, hw⟩ e :=
  have hbij := pairingEdges_bijOn_edgeFinset hg
  Finset.prod_nbij (Sym2.map Sigma.fst) (fun _ h => hbij.1 h) hbij.2.1 hbij.2.2 fun _ he => by
    rcases mem_pairingEdges_iff.mp he with ⟨x, rfl⟩; rfl

/-- Additive counterpart of `prod_pairingEdges_eq_simpleGraph` on simple pairings. -/
theorem sum_pairingEdges_eq_simpleGraph {V M : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid M]
    {d : V → ℕ} {g : Equiv.Perm (SimpleGraph.HalfEdge d)} (hg : SimpleGraph.IsSimplePairing g)
    [Fintype (SimpleGraph.pairingToSimpleGraph g).edgeSet]
    (w : V → V → M) (hw : ∀ u v, w u v = w v u) :
    (∑ e ∈ pairingEdges g,
        Sym2.lift ⟨fun x y : SimpleGraph.HalfEdge d => w x.1 y.1, fun _ _ => hw _ _⟩ e) =
      ∑ e ∈ (SimpleGraph.pairingToSimpleGraph g).edgeFinset, Sym2.lift ⟨w, hw⟩ e :=
  have hbij := pairingEdges_bijOn_edgeFinset hg
  Finset.sum_nbij (Sym2.map Sigma.fst) (fun _ h => hbij.1 h) hbij.2.1 hbij.2.2 fun _ he => by
    rcases mem_pairingEdges_iff.mp he with ⟨x, rfl⟩; rfl

/-- Every simple graph with prescribed degree sequence `d` is induced by a simple pairing. -/
theorem exists_simplePairing_of_mem_prescribedDegreeSet {V : Type*} [Finite V]
    {d : V → ℕ} {G : SimpleGraph V} (hG : G ∈ SimpleGraph.prescribedDegreeSet d) :
    ∃ g : Equiv.Perm (SimpleGraph.HalfEdge d),
      SimpleGraph.IsSimplePairing g ∧ SimpleGraph.pairingToSimpleGraph g = G := by
  have := Fintype.ofFinite V
  obtain ⟨g, hg⟩ := Finset.card_pos.mp (by
    rw [SimpleGraph.card_simplePairingFiber hG]
    exact Finset.prod_pos fun _ _ => Nat.factorial_pos _)
  exact ⟨g, SimpleGraph.mem_simplePairingFiber.mp hg⟩

/-- **Lemma 2.3 (Simplicity)**: for `d ≥ 3`, `ℙ_{CM_{n,d}}(simple) ≥ c_d > 0` eventually. -/
theorem simplicity_prob_lower {d : ℕ} (_hd : 3 ≤ d) :
    ∃ c > 0, ∀ᶠ n in Filter.atTop, AdmissibleN d n →
      c ≤ (cmMeasure d n).real {σ | SimpleGraph.IsSimplePairing σ} :=
  ⟨Real.exp (-(d : ℝ) ^ 2 / 4), Real.exp_pos _, Filter.eventually_atTop.mpr
    ⟨10000 * d ^ 3, fun n hn hadm =>
      SimpleGraph.configPairingMeasure_real_isSimplePairing_const_ge (Fin n)
        (by simpa [mul_comm] using hadm.2.2) (by simpa using hn)⟩⟩

end ConfigModel

/-! ### 2. Interaction kernels, Bethe canonical form, and model instantiations (Defs. 2.4–2.5) -/

section BetheKernels

/-- Interaction kernel and Bethe free-energy specification on spin space `Ω` (Defs. 2.4–2.5). -/
structure BetheKernel (Ω : Type*) where
  /-- Symmetric edge-marginal matrix `P(z) ∈ ℂ^{Ω × Ω}`. -/
  P : ℂ → Ω → Ω → ℂ
  /-- Symmetry `P_{ab}(z) = P_{ba}(z)`. -/
  P_symm : ∀ z a b, P z a b = P z b a
  /-- Replica-symmetric Bethe free-energy density `φ(z)`. -/
  φ : ℂ → ℂ

namespace BetheKernel

/-- Vertex marginal `π_a(z) = ∑_b P_{ab}(z)` (Definition 2.4). -/
@[expose]
def π {Ω : Type*} [Fintype Ω] (bk : BetheKernel Ω) (z : ℂ) (a : Ω) : ℂ := ∑ b : Ω, bk.P z a b

/-- Normalized interaction kernel `M_{ab}(z) = P_{ab}(z) / (π_a(z) π_b(z))` (Definition 2.4). -/
@[expose] noncomputable def M {Ω : Type*} [Fintype Ω] (bk : BetheKernel Ω) (z : ℂ) (a b : Ω) : ℂ :=
  bk.P z a b / (bk.π z a * bk.π z b)

/-- Tree broadcasting matrix `K_{ab}(z) = P_{ab}(z) / π_a(z)` (Definition 2.4). -/
@[expose] noncomputable def K {Ω : Type*} [Fintype Ω] (bk : BetheKernel Ω) (z : ℂ) (a b : Ω) : ℂ :=
  bk.P z a b / bk.π z a

/-- Exponential Bethe scaling factor `C(z) = exp(φ(z))` (Definition 2.5). -/
@[expose] noncomputable def C {Ω : Type*} (bk : BetheKernel Ω) (z : ℂ) : ℂ := Complex.exp (bk.φ z)

/-- The normalized interaction kernel `M(z)` is symmetric. -/
theorem M_symm {Ω : Type*} [Fintype Ω] (bk : BetheKernel Ω) (z : ℂ) (a b : Ω) :
    bk.M z a b = bk.M z b a := by simp only [M, bk.P_symm z a b, mul_comm]

/-- Relation `K_{ab}(z) = M_{ab}(z) π_b(z)` whenever `π_b(z) ≠ 0`. -/
theorem K_eq_M_mul_π {Ω : Type*} [Fintype Ω] (bk : BetheKernel Ω) {z : ℂ} {a b : Ω}
    (hπb : bk.π z b ≠ 0) : bk.K z a b = bk.M z a b * bk.π z b := by
  simp only [K, M]; field_simp [hπb]

/-- Row-stochasticity of `K_z`: `∑_b K_{ab}(z) = 1` whenever `π_a(z) ≠ 0`. -/
theorem sum_K_eq_one {Ω : Type*} [Fintype Ω] (bk : BetheKernel Ω) {z : ℂ} {a : Ω}
    (hπa : bk.π z a ≠ 0) : (∑ b : Ω, bk.K z a b) = 1 := by
  simp only [K, ← Finset.sum_div]; exact div_self hπa

/-- Normalized marginal identity `∑_b M_{ab}(z) π_b(z) = 1` when `π(z)` is nowhere zero. -/
theorem sum_M_mul_π {Ω : Type*} [Fintype Ω] (bk : BetheKernel Ω) {z : ℂ} {a : Ω}
    (hπ : ∀ c, bk.π z c ≠ 0) : (∑ b : Ω, bk.M z a b * bk.π z b) = 1 := by
  simp_rw [← bk.K_eq_M_mul_π (hπ _)]; exact bk.sum_K_eq_one (hπ a)

/-- Stationarity `π(z)ᵀ K_z = π(z)ᵀ` when `π(z)` is nowhere zero. -/
theorem sum_π_mul_K {Ω : Type*} [Fintype Ω] (bk : BetheKernel Ω) {z : ℂ} {b : Ω}
    (hπ : ∀ c, bk.π z c ≠ 0) : (∑ a : Ω, bk.π z a * bk.K z a b) = bk.π z b := by
  simp only [K]
  simp_rw [show ∀ a, bk.π z a * (bk.P z a b / bk.π z a) = bk.P z b a from
    fun a => by rw [mul_div_cancel₀ _ (hπ a), bk.P_symm]]; rfl

end BetheKernel

/-- Normalized configuration weight on a simple graph `G`. -/
@[expose] noncomputable def normConfigWeight {V Ω : Type*} [Fintype V] [Fintype Ω]
    (bk : BetheKernel Ω) (G : SimpleGraph V) (z : ℂ) (σ : V → Ω) : ℂ :=
  letI := Classical.decRel G.Adj
  (∏ v : V, bk.π z (σ v)) *
    ∏ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v => bk.M z (σ u) (σ v), fun _ _ => bk.M_symm z _ _⟩ e

/-- Normalized partition function `𝒵_G(z)` on a simple graph `G` (Definition 2.4). -/
@[expose] noncomputable def normPartitionFn {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω]
    (bk : BetheKernel Ω) (G : SimpleGraph V) (z : ℂ) : ℂ := ∑ σ : V → Ω, normConfigWeight bk G z σ

/-- Bethe canonical partition function `Z_G(z) = C(z)^|V| 𝒵_G(z)` on a simple graph `G`. -/
@[expose]
noncomputable def canonicalPartitionFn {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω]
    (bk : BetheKernel Ω) (G : SimpleGraph V) (z : ℂ) : ℂ :=
  bk.C z ^ Fintype.card V * normPartitionFn bk G z

/-- Normalized configuration weight on a configuration-model pairing `g`. -/
@[expose]
noncomputable def normConfigWeightPairing {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω]
    {d : V → ℕ} (bk : BetheKernel Ω) (g : Equiv.Perm (SimpleGraph.HalfEdge d))
    (z : ℂ) (τ : V → Ω) : ℂ :=
  (∏ v : V, bk.π z (τ v)) * ∏ e ∈ pairingEdges g,
    Sym2.lift ⟨fun x y : SimpleGraph.HalfEdge d => bk.M z (τ x.1) (τ y.1),
      fun _ _ => bk.M_symm z _ _⟩ e

/-- Normalized partition function `𝒵_G(z)` on a configuration-model pairing `g` (Def. 2.4). -/
@[expose]
noncomputable def normPartitionFnPairing {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω]
    {d : V → ℕ} (bk : BetheKernel Ω) (g : Equiv.Perm (SimpleGraph.HalfEdge d)) (z : ℂ) : ℂ :=
  ∑ τ : V → Ω, normConfigWeightPairing bk g z τ

/-- Bethe canonical partition function `Z_G(z) = C(z)^|V| 𝒵_G(z)` on a pairing `g` (Def. 2.5). -/
@[expose] noncomputable def canonicalPartitionFnPairing {V Ω : Type*} [Fintype V] [DecidableEq V]
    [Fintype Ω] {d : V → ℕ} (bk : BetheKernel Ω)
    (g : Equiv.Perm (SimpleGraph.HalfEdge d)) (z : ℂ) : ℂ :=
  bk.C z ^ Fintype.card V * normPartitionFnPairing bk g z

/-- On a simple pairing `g`, `normConfigWeightPairing` agrees with `normConfigWeight`. -/
theorem normConfigWeightPairing_eq_of_isSimplePairing {V Ω : Type*} [Fintype V] [DecidableEq V]
    [Fintype Ω] {d : V → ℕ} (bk : BetheKernel Ω) {g : Equiv.Perm (SimpleGraph.HalfEdge d)}
    (hg : SimpleGraph.IsSimplePairing g) (z : ℂ) (τ : V → Ω) :
    normConfigWeightPairing bk g z τ =
      normConfigWeight bk (SimpleGraph.pairingToSimpleGraph g) z τ :=
  congrArg (_ * ·) (by
    convert prod_pairingEdges_eq_simpleGraph hg (fun u v => bk.M z (τ u) (τ v))
      (fun _ _ => bk.M_symm z _ _))

/-- On a simple pairing `g`, `normPartitionFnPairing` agrees with `normPartitionFn`. -/
theorem normPartitionFnPairing_eq_of_isSimplePairing {V Ω : Type*} [Fintype V] [DecidableEq V]
    [Fintype Ω] {d : V → ℕ} (bk : BetheKernel Ω) {g : Equiv.Perm (SimpleGraph.HalfEdge d)}
    (hg : SimpleGraph.IsSimplePairing g) (z : ℂ) :
    normPartitionFnPairing bk g z = normPartitionFn bk (SimpleGraph.pairingToSimpleGraph g) z :=
  Finset.sum_congr rfl fun τ _ => normConfigWeightPairing_eq_of_isSimplePairing bk hg z τ

/-- On a simple pairing `g`, `canonicalPartitionFnPairing` agrees with `canonicalPartitionFn`. -/
theorem canonicalPartitionFnPairing_eq_of_isSimplePairing {V Ω : Type*} [Fintype V] [DecidableEq V]
    [Fintype Ω] {d : V → ℕ} (bk : BetheKernel Ω) {g : Equiv.Perm (SimpleGraph.HalfEdge d)}
    (hg : SimpleGraph.IsSimplePairing g) (z : ℂ) :
    canonicalPartitionFnPairing bk g z =
      canonicalPartitionFn bk (SimpleGraph.pairingToSimpleGraph g) z :=
  congrArg (_ * ·) (normPartitionFnPairing_eq_of_isSimplePairing bk hg z)

/-- **Bethe canonical weight formula (Eq. 8)** on any `d`-regular pairing `g` (`d ≥ 1`). -/
theorem normConfigWeightPairing_eq_div_pow_sub_one {V Ω : Type*} [Fintype V] [DecidableEq V]
    [Fintype Ω] {d : ℕ} (hd : 1 ≤ d) (bk : BetheKernel Ω)
    {g : Equiv.Perm (SimpleGraph.HalfEdge (fun _ : V => d))} (hg : SimpleGraph.IsPairing g)
    {z : ℂ} (hπ : ∀ a : Ω, bk.π z a ≠ 0) (τ : V → Ω) :
    normConfigWeightPairing bk g z τ =
      (∏ e ∈ pairingEdges g, Sym2.lift ⟨fun x y : SimpleGraph.HalfEdge (fun _ : V => d) =>
          bk.P z (τ x.1) (τ y.1), fun _ _ => bk.P_symm z _ _⟩ e) /
        ∏ v : V, bk.π z (τ v) ^ (d - 1) := by
  have hprodM : (∏ e ∈ pairingEdges g, Sym2.lift ⟨fun x y : SimpleGraph.HalfEdge (fun _ : V => d)
        => bk.M z (τ x.1) (τ y.1), fun _ _ => bk.M_symm z _ _⟩ e) =
      (∏ e ∈ pairingEdges g, Sym2.lift ⟨fun x y : SimpleGraph.HalfEdge (fun _ : V => d) =>
        bk.P z (τ x.1) (τ y.1), fun _ _ => bk.P_symm z _ _⟩ e) /
      ∏ e ∈ pairingEdges g, Sym2.lift ⟨fun x y : SimpleGraph.HalfEdge (fun _ : V => d) =>
        bk.π z (τ x.1) * bk.π z (τ y.1), fun _ _ => mul_comm _ _⟩ e := by
    rw [← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun e _ => by induction e using Sym2.ind with | _ _ _ => rfl
  have hpow : (∏ v : V, bk.π z (τ v) ^ d) =
      (∏ v : V, bk.π z (τ v)) * ∏ v : V, bk.π z (τ v) ^ (d - 1) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun v _ => by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ, mul_comm]
  have hne1 : (∏ v : V, bk.π z (τ v)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ => hπ (τ v)
  have hne2 : (∏ v : V, bk.π z (τ v) ^ (d - 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v _ => pow_ne_zero _ (hπ (τ v))
  simp only [normConfigWeightPairing, hprodM]
  rw [prod_pairingEdges_endpoints hg (fun v => bk.π z (τ v)), hpow]; field_simp [hne1, hne2]

/-- Configuration-model first moment `a_n(z) = 𝔼_{CM_{n,d}}[𝒵_G(z)]` (Section 2.4). -/
@[expose] noncomputable def cmFirstMoment (d n : ℕ) {Ω : Type*} [Fintype Ω]
    (bk : BetheKernel Ω) (z : ℂ) : ℂ := ∫ g, normPartitionFnPairing bk g z ∂cmMeasure d n

/-- Canonical Gibbs distribution `μ_G(σ)` at real `t` (uniform fallback when `Re 𝒵_G(t) = 0`). -/
@[expose] noncomputable def gibbsProb {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω]
    (bk : BetheKernel Ω) (G : SimpleGraph V) (t : ℝ) (σ : V → Ω) : ℝ :=
  if (normPartitionFn bk G (t : ℂ)).re = 0 then 1 / (Fintype.card (V → Ω) : ℝ)
  else (normConfigWeight bk G (t : ℂ) σ).re / (normPartitionFn bk G (t : ℂ)).re

/-- Whenever all configuration weights at real `t` have nonnegative real parts, `gibbsProb ≥ 0`. -/
theorem gibbsProb_nonneg {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω]
    (bk : BetheKernel Ω) (G : SimpleGraph V) (t : ℝ)
    (hw : ∀ σ : V → Ω, 0 ≤ (normConfigWeight bk G (t : ℂ) σ).re) (σ : V → Ω) :
    0 ≤ gibbsProb bk G t σ := by
  unfold gibbsProb; split_ifs with h0
  · positivity
  · exact div_nonneg (hw σ)
      (by simpa only [normPartitionFn, Complex.re_sum] using Finset.sum_nonneg fun τ _ => hw τ)

/-- On any nonempty spin space `Ω`, `gibbsProb bk G t` sums to `1`. -/
theorem sum_gibbsProb {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω] [Nonempty Ω]
    (bk : BetheKernel Ω) (G : SimpleGraph V) (t : ℝ) : (∑ σ : V → Ω, gibbsProb bk G t σ) = 1 := by
  unfold gibbsProb; split_ifs with h0
  · simp only [Finset.sum_const, nsmul_eq_mul, one_div]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  · rw [← Finset.sum_div, show (∑ σ : V → Ω, (normConfigWeight bk G (t : ℂ) σ).re) =
        (normPartitionFn bk G (t : ℂ)).re by simp [normPartitionFn], div_self h0]

/-! #### Hardcore model instantiation -/

/-- Tree-density parameterization `λ(α) = α (1 - α)^{d - 1} / (1 - 2α)^d` (Section 1.1). -/
@[expose]
noncomputable def hardcoreFugacity (d : ℕ) (α : ℂ) : ℂ := α * (1 - α) ^ (d - 1) / (1 - 2 * α) ^ d

/-- Hardcore Bethe free-energy density `φ_d(α) = (d - 1) log(1 - α) - (d/2) log(1 - 2α)`. -/
@[expose] noncomputable def hardcorePhi (d : ℕ) (α : ℂ) : ℂ :=
  ((d : ℂ) - 1) * Complex.log (1 - α) - (d : ℂ) / 2 * Complex.log (1 - 2 * α)

/-- Nonconstant broadcasting eigenvalue `κ_2(α) = -α / (1 - α)` of the hardcore model (Eq. 6). -/
@[expose] noncomputable def hardcoreKappa (α : ℂ) : ℂ := -α / (1 - α)

/-- Bethe interaction kernel for the hardcore model on `Ω = Bool` (`false = 0`, `true = 1`). -/
@[expose] noncomputable def hardcoreKernel (d : ℕ) : BetheKernel Bool where
  P α a b := match a, b with | false, false => 1 - 2 * α | true, true => 0 | _, _ => α
  P_symm := fun _ a b => by cases a <;> cases b <;> rfl
  φ := hardcorePhi d

/-- Vertex marginal of `hardcoreKernel d` at `false` is `1 - α`. -/
@[simp]
theorem hardcoreKernel_π_false (d : ℕ) (α : ℂ) : (hardcoreKernel d).π α false = 1 - α := by
  simp only [BetheKernel.π, Fintype.sum_bool, hardcoreKernel]; ring

/-- Vertex marginal of `hardcoreKernel d` at `true` is `α`. -/
@[simp]
theorem hardcoreKernel_π_true (d : ℕ) (α : ℂ) : (hardcoreKernel d).π α true = α := by
  simp only [BetheKernel.π, Fintype.sum_bool, hardcoreKernel]; ring

/-- Hardcore partition function `Z_{G,fug}(λ) = ∑_{I ∈ ℐ(G)} λ^{|I|}` on a simple graph `G`. -/
@[expose] noncomputable def hardcorePartitionFn {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (lam : ℂ) : ℂ :=
  letI := Classical.decRel G.Adj
  ∑ σ : V → Bool,
    (∏ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v => if σ u && σ v then (0 : ℂ) else 1,
      fun _ _ => by dsimp only; rw [Bool.and_comm]⟩ e) *
      lam ^ #(Finset.univ.filter fun v : V => σ v = true)

/-- Hardcore partition function on a configuration-model pairing `g`. -/
@[expose] def hardcorePartitionFnPairing {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ}
    (g : Equiv.Perm (SimpleGraph.HalfEdge d)) (lam : ℂ) : ℂ :=
  ∑ σ : V → Bool,
    (∏ e ∈ pairingEdges g,
      Sym2.lift ⟨fun x y : SimpleGraph.HalfEdge d => if σ x.1 && σ y.1 then (0 : ℂ) else 1,
        fun _ _ => by dsimp only; rw [Bool.and_comm]⟩ e) *
      lam ^ #(Finset.univ.filter fun v : V => σ v = true)

/-- Hardcore partition function `Z_G(α) = Z_{G,fug}(λ(α))` on a simple graph `G`. -/
@[expose] noncomputable def hardcoreZ (d : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (α : ℂ) : ℂ := hardcorePartitionFn G (hardcoreFugacity d α)

/-- Hardcore partition function `Z_G(α) = Z_{G,fug}(λ(α))` on a `d`-regular pairing `g`. -/
@[expose] noncomputable def hardcoreZPairing (d : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
    (g : Equiv.Perm (SimpleGraph.HalfEdge (fun _ : V => d))) (α : ℂ) : ℂ :=
  hardcorePartitionFnPairing g (hardcoreFugacity d α)

/-- On a simple pairing `g`, `hardcorePartitionFnPairing` equals `hardcorePartitionFn`. -/
theorem hardcorePartitionFnPairing_eq_of_isSimplePairing {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℕ} {g : Equiv.Perm (SimpleGraph.HalfEdge d)} (hg : SimpleGraph.IsSimplePairing g)
    (lam : ℂ) :
    hardcorePartitionFnPairing g lam =
      hardcorePartitionFn (SimpleGraph.pairingToSimpleGraph g) lam :=
  Finset.sum_congr rfl fun σ _ => congrArg (· * _) (by
    convert prod_pairingEdges_eq_simpleGraph hg
      (fun u v => if σ u && σ v then (0 : ℂ) else 1) (fun _ _ => by rw [Bool.and_comm]))

private lemma hardcore_indep_edge_card {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    {g : Equiv.Perm (SimpleGraph.HalfEdge (fun _ : V => d))} (hg : SimpleGraph.IsPairing g)
    {τ : V → Bool} (hind : ∀ x : SimpleGraph.HalfEdge (fun _ : V => d),
      ¬ (τ x.1 = true ∧ τ (g x).1 = true)) :
    #((pairingEdges g).filter fun e =>
        Sym2.lift ⟨fun x y : SimpleGraph.HalfEdge (fun _ : V => d) => xor (τ x.1) (τ y.1),
          fun _ _ => Bool.xor_comm _ _⟩ e = true) =
      d * #(Finset.univ.filter fun v : V => τ v = true) := by
  have hE01 : #(Finset.univ.filter
        fun x : SimpleGraph.HalfEdge (fun _ : V => d) => τ x.1 = true) =
      #((pairingEdges g).filter fun e =>
        Sym2.lift ⟨fun x y => xor (τ x.1) (τ y.1), fun _ _ => Bool.xor_comm _ _⟩ e = true) := by
    refine Finset.card_nbij (fun x => s(x, g x)) ?_ ?_ ?_
    · intro x hx; rw [Finset.mem_coe, Finset.mem_filter] at hx ⊢
      refine ⟨mem_pairingEdges_iff.mpr ⟨x, rfl⟩, ?_⟩
      change xor (τ x.1) (τ (g x).1) = true
      cases hgx : τ (g x).1 <;> [simp [hx.2]; exact False.elim (hind x ⟨hx.2, hgx⟩)]
    · intro x hx y hy hxy; rw [Finset.mem_coe, Finset.mem_filter] at hx hy
      exact (Sym2.eq_iff.mp hxy).elim And.left fun ⟨h, _⟩ => False.elim (hind y ⟨hy.2, h ▸ hx.2⟩)
    · intro e he; rw [Finset.mem_coe, Finset.mem_filter] at he
      rcases mem_pairingEdges_iff.mp he.1 with ⟨x, rfl⟩
      have hxor : xor (τ x.1) (τ (g x).1) = true := he.2
      cases hx : τ x.1
      · exact ⟨g x, Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simpa [hx] using hxor⟩), by
            change s(g x, g (g x)) = s(x, g x); rw [hg.apply_apply x, Sym2.eq_swap]⟩
      · exact ⟨x, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩), rfl⟩
  rw [← hE01, show (Finset.univ.filter fun x : SimpleGraph.HalfEdge (fun _ : V => d) => τ x.1 =
      true) = (Finset.univ.filter fun v : V => τ v = true).sigma (fun _ => Finset.univ) by
      ext ⟨v, i⟩; simp,
    Finset.card_sigma, Finset.sum_const, smul_eq_mul, Finset.card_fin, mul_comm]

/-- Bethe canonical identity for hardcore on any `d`-regular pairing `g` (`d ≥ 1`). -/
theorem hardcoreZPairing_eq_canonical {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (hd : 1 ≤ d) {g : Equiv.Perm (SimpleGraph.HalfEdge (fun _ : V => d))}
    (hg : SimpleGraph.IsPairing g) {α : ℂ} (hα : α ≠ 0) (h1α : 1 - α ≠ 0) (h2α : 1 - 2 * α ≠ 0) :
    hardcoreZPairing d g α = canonicalPartitionFnPairing (hardcoreKernel d) g α := by
  have hmC : (2 : ℂ) * (#(pairingEdges g) : ℂ) = (Fintype.card V : ℂ) * (d : ℂ) := by
    exact_mod_cast (by simpa [Finset.sum_const, smul_eq_mul] using two_mul_card_pairingEdges hg :
      2 * #(pairingEdges g) = Fintype.card V * d)
  have hCn : ((hardcoreKernel d).C α) ^ Fintype.card V =
      (1 - α) ^ (Fintype.card V * (d - 1)) / (1 - 2 * α) ^ #(pairingEdges g) := by
    simp only [BetheKernel.C, hardcoreKernel, hardcorePhi, ← Complex.exp_nat_mul]
    rw [show (Fintype.card V : ℂ) * (((d : ℂ) - 1) * Complex.log (1 - α) -
          (d : ℂ) / 2 * Complex.log (1 - 2 * α)) =
        ((Fintype.card V * (d - 1) : ℕ) : ℂ) * Complex.log (1 - α) -
          (#(pairingEdges g) : ℂ) * Complex.log (1 - 2 * α) by
        rw [Nat.cast_mul, Nat.cast_sub hd, Nat.cast_one]
        linear_combination (Complex.log (1 - 2 * α) / 2) * hmC,
      Complex.exp_sub, Complex.exp_nat_mul, Complex.exp_nat_mul,
      Complex.exp_log h1α, Complex.exp_log h2α]
  have hπ : ∀ a : Bool, (hardcoreKernel d).π α a ≠ 0 := fun
    | false => (hardcoreKernel_π_false d α).symm ▸ h1α
    | true => (hardcoreKernel_π_true d α).symm ▸ hα
  rw [canonicalPartitionFnPairing, normPartitionFnPairing, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  by_cases hind : ∀ x : SimpleGraph.HalfEdge (fun _ : V => d), ¬ (τ x.1 = true ∧ τ (g x).1 = true)
  · have hInd : (∏ e ∈ pairingEdges g, Sym2.lift ⟨fun x y : SimpleGraph.HalfEdge (fun _ : V => d)
          => if τ x.1 && τ y.1 then (0 : ℂ) else 1, fun _ _ => by dsimp; rw [Bool.and_comm]⟩ e) =
        1 := Finset.prod_eq_one fun e he => by
      rcases mem_pairingEdges_iff.mp he with ⟨x, rfl⟩
      change (if τ x.1 && τ (g x).1 then (0 : ℂ) else 1) = 1
      cases hx : τ x.1 <;> cases hgx : τ (g x).1 <;>
        first | rfl | exact False.elim (hind x ⟨hx, hgx⟩)
    set p : Sym2 (SimpleGraph.HalfEdge (fun _ : V => d)) → Prop := fun e =>
      Sym2.lift ⟨fun x y => xor (τ x.1) (τ y.1), fun _ _ => Bool.xor_comm _ _⟩ e = true
    set k := #(Finset.univ.filter fun v : V => τ v = true)
    set n0 := #(Finset.univ.filter fun v : V => ¬ (τ v = true))
    have hE01 : #((pairingEdges g).filter p) = d * k := hardcore_indep_edge_card hg hind
    have hPprod : (∏ e ∈ pairingEdges g, Sym2.lift ⟨fun x y : SimpleGraph.HalfEdge
          (fun _ : V => d) => (hardcoreKernel d).P α (τ x.1) (τ y.1),
          fun _ _ => (hardcoreKernel d).P_symm α _ _⟩ e) =
        (1 - 2 * α) ^ #((pairingEdges g).filter fun e => ¬ p e) * α ^ (d * k) := by
      rw [← Finset.prod_filter_mul_prod_filter_not (pairingEdges g) p, mul_comm]; congr 1
      · rw [← Finset.prod_const]; refine Finset.prod_congr rfl fun e he => ?_
        rw [Finset.mem_filter] at he; rcases mem_pairingEdges_iff.mp he.1 with ⟨x, rfl⟩
        have hnp : ¬ (xor (τ x.1) (τ (g x).1) = true) := he.2
        cases hx : τ x.1 <;> cases hgx : τ (g x).1 <;>
          first | exact False.elim (hind x ⟨hx, hgx⟩) | simp [hx, hgx, hardcoreKernel] at hnp ⊢
      · rw [← hE01, ← Finset.prod_const]; refine Finset.prod_congr rfl fun e he => ?_
        rw [Finset.mem_filter] at he; rcases mem_pairingEdges_iff.mp he.1 with ⟨x, rfl⟩
        have hp : xor (τ x.1) (τ (g x).1) = true := he.2
        cases hx : τ x.1 <;> cases hgx : τ (g x).1 <;> simp [hx, hgx, hardcoreKernel] at hp ⊢
    have hVprod : (∏ v : V, (hardcoreKernel d).π α (τ v) ^ (d - 1)) =
        (1 - α) ^ (n0 * (d - 1)) * α ^ (k * (d - 1)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun v : V => τ v = true), mul_comm]
      congr 1
      · rw [Finset.prod_congr rfl fun v hv => by
          rw [Bool.eq_false_iff.mpr (Finset.mem_filter.mp hv).2, hardcoreKernel_π_false],
          Finset.prod_const, ← pow_mul, mul_comm]
      · rw [Finset.prod_congr rfl fun v hv => by
          rw [(Finset.mem_filter.mp hv).2, hardcoreKernel_π_true],
          Finset.prod_const, ← pow_mul, mul_comm]
    rw [normConfigWeightPairing_eq_div_pow_sub_one hd (hardcoreKernel d) hg hπ τ, hInd, one_mul,
      hCn, hPprod, hVprod, hardcoreFugacity,
      show #(pairingEdges g) = #((pairingEdges g).filter fun e => ¬ p e) + #((pairingEdges g).filter
        p) by rw [add_comm, Finset.card_filter_add_card_filter_not p],
      hE01, show Fintype.card V = n0 + k by
        rw [add_comm, ← Finset.card_univ, Finset.card_filter_add_card_filter_not]]
    have hdk : d * k = k + k * (d - 1) := by have := Nat.sub_add_cancel hd; nlinarith
    rw [add_mul, pow_add, pow_add, hdk, pow_add, div_pow, mul_pow, ← pow_mul, ← pow_mul, hdk,
      show (d - 1) * k = k * (d - 1) by ring]
    field_simp [hα, h1α, h2α, show (1 : ℂ) - α * 2 ≠ 0 by rwa [mul_comm]]; ring
  · push Not at hind; rcases hind with ⟨x, hx, hgx⟩
    have hmem : s(x, g x) ∈ pairingEdges g := mem_pairingEdges_iff.mpr ⟨x, rfl⟩
    rw [Finset.prod_eq_zero hmem (by simp [hx, hgx]), zero_mul, normConfigWeightPairing,
      Finset.prod_eq_zero hmem (by simp [BetheKernel.M, hardcoreKernel, hx, hgx]), mul_zero,
      mul_zero]

/-- Bethe canonical identity for hardcore on any simple `d`-regular graph `G` (`d ≥ 1`). -/
theorem hardcoreZ_eq_canonical {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (hd : 1 ≤ d)
    {G : SimpleGraph V} (hG : G ∈ SimpleGraph.prescribedDegreeSet (fun _ : V => d))
    {α : ℂ} (hα : α ≠ 0) (h1α : 1 - α ≠ 0) (h2α : 1 - 2 * α ≠ 0) :
    hardcoreZ d G α = canonicalPartitionFn (hardcoreKernel d) G α := by
  obtain ⟨g, hg, rfl⟩ := exists_simplePairing_of_mem_prescribedDegreeSet hG
  rw [← canonicalPartitionFnPairing_eq_of_isSimplePairing (hardcoreKernel d) hg α,
    ← hardcoreZPairing_eq_canonical hd hg.isPairing hα h1α h2α, hardcoreZ, hardcoreZPairing,
    hardcorePartitionFnPairing_eq_of_isSimplePairing hg]

/-- Exact nonconstant eigenvalue of the hardcore broadcasting matrix (Eq. 6). -/
theorem hardcoreKernel_eigenvalue (d : ℕ) {α : ℂ} (hα : α ≠ 0) (h1α : 1 - α ≠ 0)
    {v : Bool → ℂ} (hv : ∑ a : Bool, (hardcoreKernel d).π α a * v a = 0) (a : Bool) :
    (∑ b : Bool, (hardcoreKernel d).K α a b * v b) = hardcoreKappa α * v a := by
  simp only [Fintype.sum_bool, hardcoreKernel_π_false, hardcoreKernel_π_true] at hv
  simp only [Fintype.sum_bool, BetheKernel.K, hardcoreKappa]
  cases a
  · rw [hardcoreKernel_π_false]
    change α / (1 - α) * v true + (1 - 2 * α) / (1 - α) * v false = -α / (1 - α) * v false
    field_simp [h1α]; linear_combination hv
  · rw [hardcoreKernel_π_true]
    change 0 / α * v true + α / α * v false = -α / (1 - α) * v true
    field_simp [hα, h1α]; linear_combination α * hv

/-! #### Antiferromagnetic Potts model instantiation -/

/-- Number of monochromatic edges `m_G(σ)` of `σ : V → Fin q` on a simple graph `G`. -/
@[expose] noncomputable def pottsMonoCount {V : Type*} [Fintype V] {q : ℕ}
    (G : SimpleGraph V) (σ : V → Fin q) : ℕ :=
  letI := Classical.decRel G.Adj
  ∑ e ∈ G.edgeFinset,
    Sym2.lift ⟨fun u v => if σ u = σ v then (1 : ℕ) else 0, fun _ _ => by simp [eq_comm]⟩ e

/-- Number of monochromatic edges `m_g(σ)` on a configuration-model pairing `g`. -/
@[expose] def pottsMonoCountPairing {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ} {q : ℕ}
    (g : Equiv.Perm (SimpleGraph.HalfEdge d)) (σ : V → Fin q) : ℕ :=
  ∑ e ∈ pairingEdges g, Sym2.lift ⟨fun x y : SimpleGraph.HalfEdge d =>
    if σ x.1 = σ y.1 then (1 : ℕ) else 0, fun _ _ => by simp [eq_comm]⟩ e

/-- Each monochromatic edge contributes twice in the sum over half-edges. -/
theorem two_mul_pottsMonoCountPairing {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℕ} {q : ℕ} {g : Equiv.Perm (SimpleGraph.HalfEdge d)}
    (hg : SimpleGraph.IsPairing g) (σ : V → Fin q) :
    2 * pottsMonoCountPairing g σ =
      ∑ x : SimpleGraph.HalfEdge d, if σ x.1 = σ (g x).1 then (1 : ℕ) else 0 := by
  rw [pottsMonoCountPairing, Finset.mul_sum,
    ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (g := fun x => s(x, g x))
      (t := pairingEdges g) (fun x _ => Finset.mem_image_of_mem _ (Finset.mem_univ x))]
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨x, rfl⟩ := mem_pairingEdges_iff.mp he
  rw [filter_sym2_eq_pair hg x, Finset.sum_pair (hg.apply_ne x).symm, hg.apply_apply]
  by_cases h : σ x.1 = σ (g x).1 <;> simp [h, eq_comm]

/-- Potts partition function `Z_{G,q}(β) = ∑_{σ : V → Fin q} β^{m_G(σ)}` on a simple graph `G`. -/
@[expose] noncomputable def pottsPartitionFn {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (q : ℕ) (β : ℂ) : ℂ := ∑ σ : V → Fin q, β ^ pottsMonoCount G σ

/-- Potts partition function on a configuration-model pairing `g`. -/
@[expose] def pottsPartitionFnPairing {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ}
    (g : Equiv.Perm (SimpleGraph.HalfEdge d)) (q : ℕ) (β : ℂ) : ℂ :=
  ∑ σ : V → Fin q, β ^ pottsMonoCountPairing g σ

/-- Antiferromagnetic Ising partition function (`q = 2` specialization of `pottsPartitionFn`). -/
noncomputable abbrev isingPartitionFn {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (β : ℂ) : ℂ := pottsPartitionFn G 2 β

/-- Potts Bethe free-energy density `φ_{d,q}(β) = log q + (d/2) log((q - 1 + β) / q)`. -/
@[expose] noncomputable def pottsPhi (d q : ℕ) (β : ℂ) : ℂ :=
  Complex.log (q : ℂ) + (d : ℂ) / 2 * Complex.log (((q : ℂ) - 1 + β) / (q : ℂ))

/-- Nonconstant broadcasting eigenvalue `κ_β = -(1 - β) / (q - 1 + β)` of Potts (Eq. 7). -/
@[expose] noncomputable def pottsKappa (q : ℕ) (β : ℂ) : ℂ := -(1 - β) / ((q : ℂ) - 1 + β)

/-- Bethe interaction kernel for the `q`-state Potts model on `Ω = Fin q` (Eq. 7). -/
@[expose] noncomputable def pottsKernel (d q : ℕ) : BetheKernel (Fin q) where
  P β a b := (if a = b then β else 1) / ((q : ℂ) * ((q : ℂ) - 1 + β))
  P_symm := fun _ a b => by by_cases h : a = b <;> simp [h, eq_comm]
  φ := pottsPhi d q

/-- Vertex marginal of `pottsKernel d q` is the uniform distribution `1 / q`. -/
theorem pottsKernel_π (d : ℕ) {q : ℕ} (hq : 1 ≤ q) {β : ℂ} (hβ : (q : ℂ) - 1 + β ≠ 0)
    (a : Fin q) : (pottsKernel d q).π β a = 1 / (q : ℂ) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum : (∑ b : Fin q, if a = b then β else (1 : ℂ)) = (q : ℂ) - 1 + β := by
    rw [show (∑ b : Fin q, if a = b then β else (1 : ℂ)) =
        (∑ b : Fin q, if b = a then β - 1 else 0) + ∑ _b : Fin q, (1 : ℂ) by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => by by_cases h : a = b <;> simp [h, eq_comm]]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, mul_one]; ring
  simp only [BetheKernel.π, pottsKernel, ← Finset.sum_div, hsum]; field_simp [hq0, hβ]

/-- Normalized kernel entry of `pottsKernel d q` is `q * (if a = b then β else 1) / (q - 1 + β)`. -/
theorem pottsKernel_M (d : ℕ) {q : ℕ} (hq : 1 ≤ q) {β : ℂ} (hβ : (q : ℂ) - 1 + β ≠ 0)
    (a b : Fin q) :
    (pottsKernel d q).M β a b = (q : ℂ) * (if a = b then β else 1) / ((q : ℂ) - 1 + β) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [BetheKernel.M, pottsKernel_π d hq hβ]
  change (if a = b then β else 1) / ((q : ℂ) * ((q : ℂ) - 1 + β)) /
    (1 / (q : ℂ) * (1 / (q : ℂ))) = _
  field_simp [hq0, hβ]

/-- On a simple pairing `g`, `pottsMonoCountPairing` agrees with `pottsMonoCount`. -/
theorem pottsMonoCountPairing_eq_of_isSimplePairing {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℕ} {q : ℕ} {g : Equiv.Perm (SimpleGraph.HalfEdge d)}
    (hg : SimpleGraph.IsSimplePairing g) (σ : V → Fin q) :
    pottsMonoCountPairing g σ = pottsMonoCount (SimpleGraph.pairingToSimpleGraph g) σ := by
  simp only [pottsMonoCountPairing, pottsMonoCount]
  convert sum_pairingEdges_eq_simpleGraph hg
    (fun u v => if σ u = σ v then (1 : ℕ) else 0) (fun _ _ => by simp [eq_comm])

/-- On a simple pairing `g`, `pottsPartitionFnPairing` equals `pottsPartitionFn`. -/
theorem pottsPartitionFnPairing_eq_of_isSimplePairing {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℕ} {g : Equiv.Perm (SimpleGraph.HalfEdge d)} (hg : SimpleGraph.IsSimplePairing g)
    (q : ℕ) (β : ℂ) :
    pottsPartitionFnPairing g q β = pottsPartitionFn (SimpleGraph.pairingToSimpleGraph g) q β :=
  Finset.sum_congr rfl fun σ _ => by rw [pottsMonoCountPairing_eq_of_isSimplePairing hg σ]

/-- Zero-temperature (`β = 0`) Potts partition function counts proper `q`-colorings of `G`. -/
theorem pottsPartitionFn_zero_eq_card_colorings {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (q : ℕ) :
    letI := Classical.decRel G.Adj
    pottsPartitionFn G q 0 =
      (#(Finset.univ.filter fun σ : V → Fin q => ∀ u v, G.Adj u v → σ u ≠ σ v) : ℂ) := by
  classical
  rw [pottsPartitionFn, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hiff : pottsMonoCount G σ = 0 ↔ ∀ u v, G.Adj u v → σ u ≠ σ v := by
    rw [pottsMonoCount, Finset.sum_eq_zero_iff]
    exact ⟨fun h u v huv heq => by simpa [heq] using h s(u, v) (SimpleGraph.mem_edgeFinset.mpr huv),
      fun h e he => by
        rw [SimpleGraph.mem_edgeFinset] at he
        induction e using Sym2.ind with | _ u v => simp [h u v he]⟩
  by_cases hc : ∀ u v, G.Adj u v → σ u ≠ σ v
  · rw [hiff.mpr hc, pow_zero, ite_eq_left_iff.mpr (fun h => False.elim (h hc)), Nat.cast_one]
  · simp [hc, zero_pow (mt hiff.mp hc)]

/-- Normalization of each individual Potts spin assignment on a pairing. -/
theorem normConfigWeightPairing_potts {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ}
    (d₀ : ℕ) {q : ℕ} (hq : 1 ≤ q) (g : Equiv.Perm (SimpleGraph.HalfEdge d))
    {β : ℂ} (hβ : (q : ℂ) - 1 + β ≠ 0) (τ : V → Fin q) :
    normConfigWeightPairing (pottsKernel d₀ q) g β τ =
      ((1 / (q : ℂ)) ^ Fintype.card V * ((q : ℂ) / ((q : ℂ) - 1 + β)) ^ #(pairingEdges g)) *
        β ^ pottsMonoCountPairing g τ := by
  simp only [normConfigWeightPairing, pottsKernel_π d₀ hq hβ, Finset.prod_const, Finset.card_univ]
  have hrew : (∏ e ∈ pairingEdges g, Sym2.lift ⟨fun x y : SimpleGraph.HalfEdge d =>
        (pottsKernel d₀ q).M β (τ x.1) (τ y.1), fun _ _ => (pottsKernel d₀ q).M_symm β _ _⟩ e) =
      ∏ e ∈ pairingEdges g, (((q : ℂ) / ((q : ℂ) - 1 + β)) *
        β ^ Sym2.lift ⟨fun x y : SimpleGraph.HalfEdge d =>
          if τ x.1 = τ y.1 then (1 : ℕ) else 0, fun _ _ => by simp [eq_comm]⟩ e) :=
    Finset.prod_congr rfl fun e _ => by
      induction e using Sym2.ind with | _ x y =>
        simp only [Sym2.lift_mk, pottsKernel_M d₀ hq hβ]
        by_cases h : τ x.1 = τ y.1 <;> [ (simp only [h, ↓reduceIte, pow_one]; ring); simp [h] ]
  rw [hrew, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum]
  unfold pottsMonoCountPairing; ring

/-- Normalized Potts partition function on any pairing `g` (Section 2.4). -/
theorem normPartitionFnPairing_potts {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ}
    (d₀ : ℕ) {q : ℕ} (hq : 1 ≤ q) (g : Equiv.Perm (SimpleGraph.HalfEdge d))
    {β : ℂ} (hβ : (q : ℂ) - 1 + β ≠ 0) :
    normPartitionFnPairing (pottsKernel d₀ q) g β =
      ((1 / (q : ℂ)) ^ Fintype.card V * ((q : ℂ) / ((q : ℂ) - 1 + β)) ^ #(pairingEdges g)) *
        pottsPartitionFnPairing g q β := by
  rw [pottsPartitionFnPairing, Finset.mul_sum]
  exact Finset.sum_congr rfl fun τ _ => normConfigWeightPairing_potts d₀ hq g hβ τ

/-- Bethe canonical identity for Potts on any `d`-regular pairing `g`: `Z = C^|V| 𝒵`. -/
theorem pottsPartitionFnPairing_eq_canonical {V : Type*} [Fintype V] [DecidableEq V] {d q : ℕ}
    (hq : 1 ≤ q) {g : Equiv.Perm (SimpleGraph.HalfEdge (fun _ : V => d))}
    (hg : SimpleGraph.IsPairing g) {β : ℂ} (hβ : (q : ℂ) - 1 + β ≠ 0) :
    pottsPartitionFnPairing g q β = canonicalPartitionFnPairing (pottsKernel d q) g β := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmC : (2 : ℂ) * (#(pairingEdges g) : ℂ) = (Fintype.card V : ℂ) * (d : ℂ) := by
    exact_mod_cast (by simpa [Finset.sum_const, smul_eq_mul] using two_mul_card_pairingEdges hg :
      2 * #(pairingEdges g) = Fintype.card V * d)
  have hCn : ((pottsKernel d q).C β) ^ Fintype.card V =
      (q : ℂ) ^ Fintype.card V * (((q : ℂ) - 1 + β) / (q : ℂ)) ^ #(pairingEdges g) := by
    simp only [BetheKernel.C, pottsKernel, pottsPhi, ← Complex.exp_nat_mul]
    rw [show (Fintype.card V : ℂ) * (Complex.log (q : ℂ) +
          (d : ℂ) / 2 * Complex.log (((q : ℂ) - 1 + β) / (q : ℂ))) =
        (Fintype.card V : ℂ) * Complex.log (q : ℂ) +
          (#(pairingEdges g) : ℂ) * Complex.log (((q : ℂ) - 1 + β) / (q : ℂ)) by
        linear_combination -(Complex.log (((q : ℂ) - 1 + β) / (q : ℂ)) / 2) * hmC,
      Complex.exp_add, Complex.exp_nat_mul, Complex.exp_nat_mul,
      Complex.exp_log hq0, Complex.exp_log (div_ne_zero hβ hq0)]
  rw [canonicalPartitionFnPairing, normPartitionFnPairing_potts d hq g hβ, hCn, ← mul_assoc,
    show ((q : ℂ) ^ Fintype.card V * (((q : ℂ) - 1 + β) / (q : ℂ)) ^ #(pairingEdges g)) *
        ((1 / (q : ℂ)) ^ Fintype.card V * ((q : ℂ) / ((q : ℂ) - 1 + β)) ^ #(pairingEdges g)) =
      1 by rw [one_div, inv_pow, div_pow, div_pow]; field_simp [hq0, hβ], one_mul]

/-- Bethe canonical identity for Potts on any simple `d`-regular graph `G`: `Z = C^|V| 𝒵`. -/
theorem pottsPartitionFn_eq_canonical {V : Type*} [Fintype V] [DecidableEq V] {d q : ℕ}
    (hq : 1 ≤ q) {G : SimpleGraph V}
    (hG : G ∈ SimpleGraph.prescribedDegreeSet (fun _ : V => d))
    {β : ℂ} (hβ : (q : ℂ) - 1 + β ≠ 0) :
    pottsPartitionFn G q β = canonicalPartitionFn (pottsKernel d q) G β := by
  obtain ⟨g, hg, rfl⟩ := exists_simplePairing_of_mem_prescribedDegreeSet hG
  rw [← canonicalPartitionFnPairing_eq_of_isSimplePairing (pottsKernel d q) hg β,
    ← pottsPartitionFnPairing_eq_canonical hq hg.isPairing hβ,
    pottsPartitionFnPairing_eq_of_isSimplePairing hg q β]

/-- Exact nonconstant eigenvalue of the Potts broadcasting matrix (Eq. 7). -/
theorem pottsKernel_eigenvalue (d : ℕ) {q : ℕ} (hq : 1 ≤ q) {β : ℂ} (hβ : (q : ℂ) - 1 + β ≠ 0)
    {v : Fin q → ℂ} (hv : ∑ a : Fin q, (pottsKernel d q).π β a * v a = 0) (a : Fin q) :
    (∑ b : Fin q, (pottsKernel d q).K β a b * v b) = pottsKappa q β * v a := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum0 : ∑ b : Fin q, v b = 0 := by
    simp only [pottsKernel_π d hq hβ, ← Finset.mul_sum] at hv
    exact (mul_eq_zero.mp hv).resolve_left (div_ne_zero one_ne_zero hq0)
  have hK : ∀ b : Fin q, (pottsKernel d q).K β a b =
      (if a = b then β else 1) / ((q : ℂ) - 1 + β) := fun b => by
    simp only [BetheKernel.K, pottsKernel_π d hq hβ a]
    change (if a = b then β else 1) / ((q : ℂ) * ((q : ℂ) - 1 + β)) / (1 / (q : ℂ)) = _
    field_simp [hq0, hβ]
  simp_rw [hK, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [show (∑ b : Fin q, (if a = b then β else (1 : ℂ)) * v b) = -(1 - β) * v a by
    rw [show (∑ b : Fin q, (if a = b then β else (1 : ℂ)) * v b) =
        (∑ b : Fin q, if b = a then (β - 1) * v b else 0) + ∑ b : Fin q, v b by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => by
        by_cases h : a = b <;> [ (simp only [h, ↓reduceIte]; ring); simp [h, eq_comm] ]]
    rw [Finset.sum_ite_eq' Finset.univ a, hsum0, add_zero,
      ite_eq_left_iff.mpr (fun h => False.elim (h (Finset.mem_univ a)))]; ring,
    pottsKappa, div_mul_eq_mul_div]

end BetheKernels

/-! ### 3. Replica symmetry, concentration, Bethe functional, Conditions 1–2, and thresholds -/

section ReplicaSymmetryAndBethe

/-- Single-vertex marginal `μ_u(a)` of a spin distribution `μ : (V → Ω) → ℝ`. -/
@[expose] def marginal1 {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω] [DecidableEq Ω]
    (μ : (V → Ω) → ℝ) (u : V) (a : Ω) : ℝ :=
  ∑ σ ∈ Finset.univ.filter (fun σ : V → Ω => σ u = a), μ σ

/-- Two-vertex marginal `μ_{u,v}(a, b)` of a spin distribution `μ : (V → Ω) → ℝ`. -/
@[expose] def marginal2 {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω] [DecidableEq Ω]
    (μ : (V → Ω) → ℝ) (u v : V) (a b : Ω) : ℝ :=
  ∑ σ ∈ Finset.univ.filter (fun σ : V → Ω => σ u = a ∧ σ v = b), μ σ

/-- Total variation distance `d_TV(p, q) = (1/2) ∑_x |p x - q x|` on a finite space. -/
@[expose] noncomputable def tvDist {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : α, |p x - q x|

/-- Pairwise correlation TV distance `d_TV(μ_{u,v}, μ_u ⊗ μ_v)` between two vertices `u, v`. -/
@[expose] noncomputable def pairCorrelationTV {V Ω : Type*} [Fintype V] [DecidableEq V]
    [Fintype Ω] [DecidableEq Ω] (μ : (V → Ω) → ℝ) (u v : V) : ℝ :=
  tvDist (fun p : Ω × Ω => marginal2 μ u v p.1 p.2)
    (fun p : Ω × Ω => marginal1 μ u p.1 * marginal1 μ v p.2)

/-- Average pairwise TV distance `n^{-2} ∑_{u < v} 𝔼[d_TV(μ_{u,v}, μ_u ⊗ μ_v)]` (Eq. 1). -/
@[expose] noncomputable def avgPairTV {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (bk : BetheKernel Ω) (d n : ℕ) (t : ℝ) : ℝ :=
  (1 / ((n : ℝ) ^ 2)) * ∑ u : Fin n, ∑ v ∈ Finset.univ.filter (fun v : Fin n => u < v),
    ∫ G, pairCorrelationTV (gibbsProb bk G t) u v ∂rrgMeasure d n

/-- `Re 𝒵_G(t) > 0` with high probability under `𝒢_{n,d}`, i.e. `gibbsProb bk G t` is the Gibbs
measure `μ_G` rather than its uniform fallback for most graphs. -/
@[expose] def PartitionFnPosWHP {Ω : Type*} [Fintype Ω] (bk : BetheKernel Ω) (d : ℕ) (t : ℝ) :
    Prop :=
  Tendsto (fun n => (rrgMeasure d n).real
    {G : SimpleGraph (Fin n) | 0 < (normPartitionFn bk G (t : ℂ)).re}) (admissibleFilter d) (𝓝 1)

/-- **Geometric replica symmetry (Def. 1.1, Eq. 1)**: `Re 𝒵_G(t) > 0` w.h.p. and
`avgPairTV bk d n t → 0`. The positivity conjunct follows Definition 1.1's requirement that `μ_G`
be defined w.h.p. (colorability w.h.p. for proper colorings), so the predicate cannot hold through
the uniform fallback of `gibbsProb` on graphs with `𝒵_G(t) = 0`. -/
@[expose] def IsReplicaSymmetric {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (bk : BetheKernel Ω) (d : ℕ) (t : ℝ) : Prop :=
  PartitionFnPosWHP bk d t ∧ Tendsto (fun n => avgPairTV bk d n t) (admissibleFilter d) (𝓝 0)

/-- **Thermodynamic replica symmetry (Def. 2.6)**: `n^{-1} log Z_G(t) →_p φ(t)` under `𝒢_{n,d}`. -/
@[expose] def IsThermoRS {Ω : Type*} [Fintype Ω] (bk : BetheKernel Ω) (d : ℕ) (t : ℝ) : Prop :=
  ∀ ε > 0, Tendsto (fun n => (rrgMeasure d n).real {G : SimpleGraph (Fin n) |
    ¬ (0 < (canonicalPartitionFn bk G (t : ℂ)).re ∧
      |Real.log (canonicalPartitionFn bk G (t : ℂ)).re / (n : ℝ) - (bk.φ (t : ℂ)).re| < ε)})
    (admissibleFilter d) (𝓝 0)

/-! #### Switching concentration of `log Z_G` under `CM_{n,d}` (Eq. 9) -/

private lemma pairingEdges_switch {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ}
    {g g' : Equiv.Perm (SimpleGraph.HalfEdge d)}
    (hg : SimpleGraph.IsPairing g) (hadj : SimpleGraph.AreSwitchAdjacent g g') :
    ∃ u₁ u₂ v₁ v₂ : SimpleGraph.HalfEdge d,
      s(u₁, u₂) ∈ pairingEdges g ∧ s(v₁, v₂) ∈ pairingEdges g ∧ s(u₁, u₂) ≠ s(v₁, v₂) ∧
      s(u₁, v₁) ∈ pairingEdges g' ∧ s(u₂, v₂) ∈ pairingEdges g' ∧ s(u₁, v₁) ≠ s(u₂, v₂) ∧
      (pairingEdges g \ {s(u₁, u₂), s(v₁, v₂)}) =
        (pairingEdges g' \ {s(u₁, v₁), s(u₂, v₂)}) := by
  rcases hadj with ⟨u₁, u₂, v₁, v₂, hne1, hne2, hgu, hgv, hgu1, hgv1, hgu2, hgv2, hrest⟩
  have hu12 : u₁ ≠ u₂ := hgu ▸ (hg.apply_ne u₁).symm
  refine ⟨u₁, u₂, v₁, v₂, mem_pairingEdges_iff.mpr ⟨u₁, by rw [hgu]⟩,
    mem_pairingEdges_iff.mpr ⟨v₁, by rw [hgv]⟩,
    fun h => (Sym2.eq_iff.mp h).elim (fun ⟨h, _⟩ => hne1 h) (fun ⟨h, _⟩ => hne2 h),
    mem_pairingEdges_iff.mpr ⟨u₁, by rw [hgu1]⟩, mem_pairingEdges_iff.mpr ⟨u₂, by rw [hgu2]⟩,
    fun h => (Sym2.eq_iff.mp h).elim (fun ⟨h, _⟩ => hu12 h) (fun ⟨h, _⟩ => hne2 h), ?_⟩
  ext e
  simp only [Finset.mem_sdiff, mem_pairingEdges_iff, Finset.mem_insert, Finset.mem_singleton,
    not_or]
  constructor
  · rintro ⟨⟨z, rfl⟩, h1, h2⟩
    have hz1 : z ≠ u₁ := fun h => h1 (by rw [h, hgu])
    have hz2 : z ≠ u₂ := fun h => h1 (by rw [h, ← hgu, hg.apply_apply, Sym2.eq_swap])
    have hz3 : z ≠ v₁ := fun h => h2 (by rw [h, hgv])
    have hz4 : z ≠ v₂ := fun h => h2 (by rw [h, ← hgv, hg.apply_apply, Sym2.eq_swap])
    exact ⟨⟨z, by rw [hrest z hz1 hz2 hz3 hz4]⟩,
      fun h => (Sym2.eq_iff.mp h).elim (fun ⟨h, _⟩ => hz1 h) (fun ⟨h, _⟩ => hz3 h),
      fun h => (Sym2.eq_iff.mp h).elim (fun ⟨h, _⟩ => hz2 h) (fun ⟨h, _⟩ => hz4 h)⟩
  · rintro ⟨⟨z, rfl⟩, h1, h2⟩
    have hz1 : z ≠ u₁ := fun h => h1 (by rw [h, hgu1])
    have hz3 : z ≠ v₁ := fun h => h1 (by rw [h, hgv1, Sym2.eq_swap])
    have hz2 : z ≠ u₂ := fun h => h2 (by rw [h, hgu2])
    have hz4 : z ≠ v₂ := fun h => h2 (by rw [h, hgv2, Sym2.eq_swap])
    exact ⟨⟨z, by rw [hrest z hz1 hz2 hz3 hz4]⟩,
      fun h => (Sym2.eq_iff.mp h).elim (fun ⟨h, _⟩ => hz1 h) (fun ⟨h, _⟩ => hz2 h),
      fun h => (Sym2.eq_iff.mp h).elim (fun ⟨h, _⟩ => hz3 h) (fun ⟨h, _⟩ => hz4 h)⟩

private lemma potts_logz_switch_lip {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ}
    {q : ℕ} (hq : 1 ≤ q) {β : ℝ} (hβ : 0 < β) {g g' : Equiv.Perm (SimpleGraph.HalfEdge d)}
    (hg : SimpleGraph.IsPairing g) (hg' : SimpleGraph.IsPairing g')
    (hadj : SimpleGraph.AreSwitchAdjacent g g') :
    |Real.log (pottsPartitionFnPairing g q (β : ℂ)).re -
      Real.log (pottsPartitionFnPairing g' q (β : ℂ)).re| ≤ 2 * |Real.log β| := by
  have hre : ∀ h : Equiv.Perm (SimpleGraph.HalfEdge d),
      (pottsPartitionFnPairing h q (β : ℂ)).re = ∑ σ : V → Fin q, β ^ pottsMonoCountPairing h σ :=
    fun h => by simp [pottsPartitionFnPairing, Complex.re_sum, ← Complex.ofReal_pow]
  have hpos : ∀ h : Equiv.Perm (SimpleGraph.HalfEdge d),
      0 < (pottsPartitionFnPairing h q (β : ℂ)).re := fun h => by
    rw [hre h]; have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
    exact Finset.sum_pos (fun _ _ => pow_pos hβ _) Finset.univ_nonempty
  have hle : ∀ {h₁ h₂ : Equiv.Perm (SimpleGraph.HalfEdge d)},
      SimpleGraph.IsPairing h₁ → SimpleGraph.AreSwitchAdjacent h₁ h₂ →
      Real.log (pottsPartitionFnPairing h₁ q (β : ℂ)).re -
        Real.log (pottsPartitionFnPairing h₂ q (β : ℂ)).re ≤ 2 * |Real.log β| := by
    intro h₁ h₂ hh₁ ha
    obtain ⟨u₁, u₂, v₁, v₂, hu₁, hv₁, hne₁, hu₂, hv₂, hne₂, hE0⟩ := pairingEdges_switch hh₁ ha
    have hZle : (pottsPartitionFnPairing h₁ q (β : ℂ)).re ≤
        Real.exp (2 * |Real.log β|) * (pottsPartitionFnPairing h₂ q (β : ℂ)).re := by
      rw [hre h₁, hre h₂, Finset.mul_sum]; refine Finset.sum_le_sum fun σ _ => ?_
      let f : Sym2 (SimpleGraph.HalfEdge d) → ℕ :=
        Sym2.lift ⟨fun x y => if σ x.1 = σ y.1 then 1 else 0, fun _ _ => by simp [eq_comm]⟩
      have hf1 : ∀ e, f e ≤ 1 := fun e => by
        induction e using Sym2.ind with | _ x y => simp only [f, Sym2.lift_mk]; split_ifs <;> omega
      have hpair : ∀ {E : Finset (Sym2 (SimpleGraph.HalfEdge d))} {a b},
          a ∈ E → b ∈ E → a ≠ b →
          ∑ e ∈ E \ {a, b}, f e ≤ ∑ e ∈ E, f e ∧ ∑ e ∈ E, f e ≤ ∑ e ∈ E \ {a, b}, f e + 2 := by
        intro E a b ha' hb' hab
        have hsum := Finset.sum_sdiff (Finset.insert_subset ha'
          (Finset.singleton_subset_iff.mpr hb')) (f := f)
        rw [Finset.sum_pair hab] at hsum; have := hf1 a; have := hf1 b; omega
      have h1 := hpair hu₁ hv₁ hne₁; have h2 := hpair hu₂ hv₂ hne₂; rw [hE0] at h1
      have hdiff : |(pottsMonoCountPairing h₁ σ : ℝ) - (pottsMonoCountPairing h₂ σ : ℝ)| ≤ 2 := by
        have h12 : (pottsMonoCountPairing h₁ σ : ℝ) ≤ (pottsMonoCountPairing h₂ σ : ℝ) + 2 := by
          exact_mod_cast (by change ∑ e ∈ pairingEdges h₁, f e ≤ ∑ e ∈ pairingEdges h₂, f e + 2
                             omega : pottsMonoCountPairing h₁ σ ≤ pottsMonoCountPairing h₂ σ + 2)
        have h21 : (pottsMonoCountPairing h₂ σ : ℝ) ≤ (pottsMonoCountPairing h₁ σ : ℝ) + 2 := by
          exact_mod_cast (by change ∑ e ∈ pairingEdges h₂, f e ≤ ∑ e ∈ pairingEdges h₁, f e + 2
                             omega : pottsMonoCountPairing h₂ σ ≤ pottsMonoCountPairing h₁ σ + 2)
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hpow : ∀ k : ℕ, β ^ k = Real.exp ((k : ℝ) * Real.log β) := fun k => by
        rw [← Real.exp_log hβ, ← Real.exp_nat_mul]; simp [Real.exp_log hβ]
      rw [hpow, hpow, ← Real.exp_add]; apply Real.exp_le_exp.mpr
      have hmul : ((pottsMonoCountPairing h₁ σ : ℝ) - (pottsMonoCountPairing h₂ σ : ℝ)) *
          Real.log β ≤ 2 * |Real.log β| :=
        (le_abs_self _).trans ((abs_mul _ _).le.trans
          (mul_le_mul_of_nonneg_right hdiff (abs_nonneg _)))
      linarith
    have hlog := Real.log_le_log (hpos h₁) hZle
    rw [Real.log_mul (Real.exp_ne_zero _) (hpos h₂).ne', Real.log_exp] at hlog; linarith
  exact abs_sub_le_iff.mpr ⟨hle hg hadj, hle hg' (hadj.symm hg)⟩

private def hcEdgeOk {V : Type*} {d : V → ℕ} (σ : V → Bool) :
    Sym2 (SimpleGraph.HalfEdge d) → Bool :=
  Sym2.lift ⟨fun x y => !(σ x.1 && σ y.1), fun _ _ => by dsimp only; rw [Bool.and_comm]⟩

private noncomputable def hcEdgeWeight {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ}
    (E : Finset (Sym2 (SimpleGraph.HalfEdge d))) (lam : ℝ) : ℝ :=
  ∑ σ ∈ Finset.univ.filter (fun σ : V → Bool => ∀ e ∈ E, hcEdgeOk σ e = true),
    lam ^ #(Finset.univ.filter fun v : V => σ v = true)

private lemma hardcore_re_eq_hcEdgeWeight {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ}
    (g : Equiv.Perm (SimpleGraph.HalfEdge d)) (lam : ℝ) :
    (hardcorePartitionFnPairing g (lam : ℂ)).re = hcEdgeWeight (pairingEdges g) lam := by
  rw [hardcorePartitionFnPairing, Complex.re_sum, hcEdgeWeight, Finset.sum_filter]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases h : ∀ e ∈ pairingEdges g, hcEdgeOk σ e = true
  · rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn h)), Finset.prod_eq_one fun e he => by
      have h' := h e he
      induction e using Sym2.ind with | _ x y =>
        simp only [hcEdgeOk, Sym2.lift_mk] at h' ⊢
        cases hx : σ x.1 <;> cases hy : σ y.1 <;> simp_all,
      one_mul, ← Complex.ofReal_pow, Complex.ofReal_re]
  · rw [ite_eq_right_iff.mpr (fun hp => False.elim (h hp))]
    push Not at h; rcases h with ⟨e, he, hbad⟩
    rw [Finset.prod_eq_zero he (by
      induction e using Sym2.ind with | _ x y =>
        simp only [hcEdgeOk, Sym2.lift_mk] at hbad ⊢
        cases hx : σ x.1 <;> cases hy : σ y.1 <;> simp_all),
      zero_mul, Complex.zero_re]

private lemma hcEdgeWeight_pos {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ}
    (E : Finset (Sym2 (SimpleGraph.HalfEdge d))) {lam : ℝ} (hlam : 0 < lam) :
    0 < hcEdgeWeight E lam := by
  have hmem : (fun _ : V => false) ∈ Finset.univ.filter
      (fun σ : V → Bool => ∀ e ∈ E, hcEdgeOk σ e = true) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e _ => by
      induction e using Sym2.ind with | _ _ _ => rfl⟩
  exact lt_of_lt_of_le zero_lt_one (by
    simpa [hcEdgeWeight] using Finset.single_le_sum (f := fun σ : V → Bool =>
      lam ^ #(Finset.univ.filter fun v : V => σ v = true))
      (fun _ _ => pow_nonneg hlam.le _) hmem)

/-- Any positive softening of the forbidden hard-core interaction that retains unit weight
on the allowed spin pairs increases the partition function, including on multigraphs. -/
theorem hardcorePairing_le_soft {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ}
    (g : Equiv.Perm (SimpleGraph.HalfEdge d)) {lam : ℝ} (hlam : 0 < lam)
    (w : (V → Bool) → Sym2 (SimpleGraph.HalfEdge d) → ℝ)
    (hp : ∀ σ e, 0 < w σ e) (ho : ∀ σ (x y : SimpleGraph.HalfEdge d),
      (!(σ x.1 && σ y.1)) = true → w σ s(x, y) = 1) :
    0 < (hardcorePartitionFnPairing g (lam : ℂ)).re ∧
    (hardcorePartitionFnPairing g (lam : ℂ)).re ≤
      ∑ σ : V → Bool, (∏ v, if σ v then lam else 1) * ∏ e ∈ pairingEdges g, w σ e := by
  rw [hardcore_re_eq_hcEdgeWeight]
  refine ⟨hcEdgeWeight_pos _ hlam, ?_⟩
  rw [hcEdgeWeight, Finset.sum_filter]
  refine Finset.sum_le_sum fun σ _ => ?_
  rw [← Finset.prod_filter, Finset.prod_const]
  split
  · next h =>
      rw [Finset.prod_eq_one (s := pairingEdges g) (f := w σ) fun e he => by
        induction e using Sym2.ind with | _ x y => exact ho σ x y (h _ he), mul_one]
  · exact mul_nonneg (pow_nonneg hlam.le _) (Finset.prod_nonneg fun e _ => (hp _ e).le)

private lemma hcEdgeWeight_insert_le {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ}
    (E : Finset (Sym2 (SimpleGraph.HalfEdge d))) (u v : SimpleGraph.HalfEdge d)
    {lam : ℝ} (hlam : 0 < lam) :
    hcEdgeWeight E lam ≤ (1 + lam) * hcEdgeWeight (insert s(u, v) E) lam := by
  let ind (F : Finset (Sym2 (SimpleGraph.HalfEdge d))) :=
    Finset.univ.filter fun σ : V → Bool => ∀ e ∈ F, hcEdgeOk σ e = true
  let w (σ : V → Bool) : ℝ := lam ^ #(Finset.univ.filter fun x : V => σ x = true)
  let I0 := (ind E).filter fun σ => σ u.1 = false; let I1 := (ind E).filter fun σ => σ u.1 = true
  let flip : (V → Bool) → (V → Bool) := fun σ => Function.update σ u.1 false
  have hsplit : hcEdgeWeight E lam = (∑ σ ∈ I0, w σ) + ∑ σ ∈ I1, w σ := by
    rw [hcEdgeWeight, ← Finset.sum_filter_add_sum_filter_not (ind E) (fun σ => σ u.1 = false)]
    congr 1; exact Finset.sum_congr (by ext σ; simp [I1]) fun _ _ => rfl
  have h0 : ∑ σ ∈ I0, w σ ≤ hcEdgeWeight (insert s(u, v) E) lam :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun σ hσ => by
      rcases Finset.mem_filter.mp hσ with ⟨hE, huf⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e he => ?_⟩
      rcases Finset.mem_insert.mp he with rfl | he'
      · change !(σ u.1 && σ v.1) = true; simp [huf]
      · exact (Finset.mem_filter.mp hE).2 e he') (fun _ _ _ => pow_nonneg hlam.le _)
  have hterm : ∀ σ ∈ I1, w σ = lam * w (flip σ) := fun σ hσ => by
    have hut : σ u.1 = true := (Finset.mem_filter.mp hσ).2
    have hEq : Finset.univ.filter (fun x : V => σ x = true) =
        insert u.1 (Finset.univ.filter fun x : V => flip σ x = true) := by
      ext x; by_cases hx : x = u.1 <;> simp [flip, hx, hut]
    have hnot : u.1 ∉ Finset.univ.filter (fun x : V => flip σ x = true) := by simp [flip]
    simp only [w, hEq, Finset.card_insert_of_notMem hnot, pow_succ, mul_comm]
  have hinj : Set.InjOn flip (I1 : Set (V → Bool)) := fun σ₁ h₁ σ₂ h₂ heq => by
    funext x; by_cases hx : x = u.1
    · rw [hx, (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2,
        (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2]
    · simpa [flip, hx] using congrFun heq x
  have hsub : I1.image flip ⊆ ind (insert s(u, v) E) := fun τ hτ => by
    rcases Finset.mem_image.mp hτ with ⟨σ, hσ, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e he => ?_⟩
    rcases Finset.mem_insert.mp he with rfl | he'
    · change !(flip σ u.1 && flip σ v.1) = true; simp [flip]
    · have hok := (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2 e he'
      induction e using Sym2.ind with | _ x y =>
        simp only [hcEdgeOk, Sym2.lift_mk] at hok ⊢
        by_cases hx : x.1 = u.1 <;> by_cases hy : y.1 = u.1 <;> simp_all [flip]
  have h1 : ∑ σ ∈ I1, w σ ≤ lam * hcEdgeWeight (insert s(u, v) E) lam := by
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.sum_image hinj]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun _ _ _ => pow_nonneg hlam.le _) hlam.le
  linarith

private lemma hardcore_logz_switch_lip {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ}
    {lam : ℝ} (hlam : 0 < lam) {g g' : Equiv.Perm (SimpleGraph.HalfEdge d)}
    (hg : SimpleGraph.IsPairing g) (hg' : SimpleGraph.IsPairing g')
    (hadj : SimpleGraph.AreSwitchAdjacent g g') :
    |Real.log (hardcorePartitionFnPairing g (lam : ℂ)).re -
      Real.log (hardcorePartitionFnPairing g' (lam : ℂ)).re| ≤ 2 * Real.log (1 + lam) := by
  have hle : ∀ {h₁ h₂ : Equiv.Perm (SimpleGraph.HalfEdge d)},
      SimpleGraph.IsPairing h₁ → SimpleGraph.AreSwitchAdjacent h₁ h₂ →
      Real.log (hardcorePartitionFnPairing h₁ (lam : ℂ)).re -
        Real.log (hardcorePartitionFnPairing h₂ (lam : ℂ)).re ≤ 2 * Real.log (1 + lam) := by
    intro h₁ h₂ hh₁ ha
    obtain ⟨u₁, u₂, v₁, v₂, _, _, _, hu₂, hv₂, _, hE0⟩ := pairingEdges_switch hh₁ ha
    rw [hardcore_re_eq_hcEdgeWeight, hardcore_re_eq_hcEdgeWeight]
    have hmono : hcEdgeWeight (pairingEdges h₁) lam ≤
        hcEdgeWeight (pairingEdges h₁ \ {s(u₁, u₂), s(v₁, v₂)}) lam :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun σ hσ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun e he => (Finset.mem_filter.mp hσ).2 e (Finset.sdiff_subset he)⟩)
        (fun _ _ _ => pow_nonneg hlam.le _)
    have hEq2 : insert s(u₁, v₁) (insert s(u₂, v₂)
        (pairingEdges h₂ \ {s(u₁, v₁), s(u₂, v₂)})) = pairingEdges h₂ := by
      ext e; by_cases h1 : e = s(u₁, v₁) <;> by_cases h2 : e = s(u₂, v₂) <;> simp_all
    have hA := hcEdgeWeight_insert_le (pairingEdges h₂ \ {s(u₁, v₁), s(u₂, v₂)}) u₂ v₂ hlam
    have hB := hEq2 ▸ hcEdgeWeight_insert_le
      (insert s(u₂, v₂) (pairingEdges h₂ \ {s(u₁, v₁), s(u₂, v₂)})) u₁ v₁ hlam
    have h2step := hA.trans (mul_le_mul_of_nonneg_left hB (by linarith))
    rw [← mul_assoc, ← sq] at h2step
    have hlog := Real.log_le_log (hcEdgeWeight_pos _ hlam) (hmono.trans (hE0 ▸ h2step))
    rw [Real.log_mul (pow_ne_zero 2 (by linarith)) (hcEdgeWeight_pos _ hlam).ne',
      Real.log_pow, Nat.cast_ofNat] at hlog; linarith
  exact abs_sub_le_iff.mpr ⟨hle hg hadj, hle hg' (hadj.symm hg)⟩

private lemma cm_switch_conc {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {X : RegPairing d n → ℝ} {c u : ℝ} (hc : 0 < c) (hu : 0 ≤ u)
    (hLip : ∀ σ σ', SimpleGraph.IsPairing σ → SimpleGraph.IsPairing σ' →
      SimpleGraph.AreSwitchAdjacent σ σ' → |X σ - X σ'| ≤ c) :
    (cmMeasure d n).real {g | u ≤ |X g - ∫ τ, X τ ∂cmMeasure d n|} ≤
      2 * Real.exp (-u ^ 2 / (2 * (n : ℝ) * (d : ℝ) * c ^ 2)) := by
  have : Nonempty (RegHalfEdge d n) :=
    ⟨⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hn⟩, ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hd⟩⟩⟩
  have hcard : (Fintype.card (RegHalfEdge d n) : ℝ) = (n : ℝ) * (d : ℝ) := by simp [RegHalfEdge]
  simpa only [cmMeasure, SimpleGraph.configPairingMeasure_eq_uniformPairingMeasure, hcard,
    mul_assoc] using SimpleGraph.uniformPairingMeasure_real_abs_sub_integral_ge_le
      (RegHalfEdge d n) hc hu hLip

/-- **Switching concentration for hardcore `log Z_G` under `CM_{n,d}` (Eq. 9)**. -/
theorem regular_logz_concentration_hardcore {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {lam u : ℝ} (hlam : 0 < lam) (hu : 0 ≤ u) :
    let X : RegPairing d n → ℝ := fun g => Real.log (hardcorePartitionFnPairing g (lam : ℂ)).re
    (cmMeasure d n).real {g | u ≤ |X g - ∫ τ, X τ ∂cmMeasure d n|} ≤
      2 * Real.exp (-u ^ 2 / (2 * (n : ℝ) * (d : ℝ) * (2 * Real.log (1 + lam)) ^ 2)) :=
  cm_switch_conc hd hn (mul_pos two_pos (Real.log_pos (by linarith))) hu
    (fun _ _ hσ hσ' ha => hardcore_logz_switch_lip hlam hσ hσ' ha)

/-- **Switching concentration for Potts `log Z_{G,q}(β)` under `CM_{n,d}` (Eq. 9)**. -/
theorem regular_logz_concentration_potts {d n q : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (hq : 1 ≤ q)
    {β u : ℝ} (hβ : 0 < β) (hβ1 : β ≠ 1) (hu : 0 ≤ u) :
    let X : RegPairing d n → ℝ := fun g => Real.log (pottsPartitionFnPairing g q (β : ℂ)).re
    (cmMeasure d n).real {g | u ≤ |X g - ∫ τ, X τ ∂cmMeasure d n|} ≤
      2 * Real.exp (-u ^ 2 / (2 * (n : ℝ) * (d : ℝ) * (2 * |Real.log β|) ^ 2)) :=
  cm_switch_conc hd hn (mul_pos two_pos (abs_pos.mpr (Real.log_ne_zero_of_pos_of_ne_one hβ hβ1))) hu
    (fun _ _ hσ hσ' ha => potts_logz_switch_lip hq hβ hσ hσ' ha)

/-- **Unified switching concentration (Eq. 9)**: `ℙ(|log Z - 𝔼 log Z| ≥ u) ≤ 2 exp(-c u²/n)`. -/
theorem regular_logz_concentration {d : ℕ} (hd : 1 ≤ d) {lam β : ℝ} {q : ℕ}
    (hq : 1 ≤ q) (hlam : 0 < lam) (hβ : 0 < β) (hβ1 : β ≠ 1) :
    (∃ c > 0, ∀ n ≥ 1, ∀ u ≥ 0,
      let X : RegPairing d n → ℝ := fun g => Real.log (hardcorePartitionFnPairing g (lam : ℂ)).re
      (cmMeasure d n).real {g | u ≤ |X g - ∫ τ, X τ ∂cmMeasure d n|} ≤
        2 * Real.exp (-c * u ^ 2 / (n : ℝ))) ∧
    (∃ c > 0, ∀ n ≥ 1, ∀ u ≥ 0,
      let X : RegPairing d n → ℝ := fun g => Real.log (pottsPartitionFnPairing g q (β : ℂ)).re
      (cmMeasure d n).real {g | u ≤ |X g - ∫ τ, X τ ∂cmMeasure d n|} ≤
        2 * Real.exp (-c * u ^ 2 / (n : ℝ))) := by
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : 0 < 2 * Real.log (1 + lam) := mul_pos two_pos (Real.log_pos (by linarith))
  have h2 : 0 < 2 * |Real.log β| :=
    mul_pos two_pos (abs_pos.mpr (Real.log_ne_zero_of_pos_of_ne_one hβ hβ1))
  refine ⟨⟨1 / (2 * (d : ℝ) * (2 * Real.log (1 + lam)) ^ 2), by positivity, fun n hn u hu => ?_⟩,
    ⟨1 / (2 * (d : ℝ) * (2 * |Real.log β|) ^ 2), by positivity, fun n hn u hu => ?_⟩⟩
  · rw [show -(1 / (2 * (d : ℝ) * (2 * Real.log (1 + lam)) ^ 2)) * u ^ 2 / (n : ℝ) =
      -u ^ 2 / (2 * (n : ℝ) * (d : ℝ) * (2 * Real.log (1 + lam)) ^ 2) by ring]
    exact regular_logz_concentration_hardcore hd hn hlam hu
  · rw [show -(1 / (2 * (d : ℝ) * (2 * |Real.log β|) ^ 2)) * u ^ 2 / (n : ℝ) =
      -u ^ 2 / (2 * (n : ℝ) * (d : ℝ) * (2 * |Real.log β|) ^ 2) by ring]
    exact regular_logz_concentration_potts hd hn hq hβ hβ1 hu

/-! #### Cavity message distributions, Bethe functional, Conditions 1–2, and thresholds -/

/-- The probability simplex `Δ_Ω = {μ : Ω → ℝ | μ ≥ 0, ∑_a μ_a = 1}` (Section 2.4). -/
abbrev Simplex (Ω : Type*) [Fintype Ω] : Type _ := {μ : Ω → ℝ // (∀ a, 0 ≤ μ a) ∧ ∑ a, μ a = 1}

/-- The space `𝒫_π` of cavity message distributions on `Δ_Ω` with barycenter `π` (Def. 2.7). -/
@[expose]
def CavityMessageDist {Ω : Type*} [Fintype Ω] (π : Ω → ℝ) : Set (ProbabilityMeasure (Simplex Ω)) :=
  {ν | ∀ a : Ω, ∫ μ : Simplex Ω, μ.1 a ∂(ν : Measure (Simplex Ω)) = π a}

/-- The point-mass cavity message distribution `δ_π ∈ 𝒫_π` (Definition 2.7). -/
@[expose] noncomputable def diracMessageDist {Ω : Type*} [Fintype Ω] (π : Simplex Ω) :
    ProbabilityMeasure (Simplex Ω) := ⟨Measure.dirac π, Measure.dirac.isProbabilityMeasure⟩

/-- The point mass `δ_π` belongs to `CavityMessageDist π.1`. -/
theorem diracMessageDist_mem {Ω : Type*} [Fintype Ω] (π : Simplex Ω) :
    diracMessageDist π ∈ CavityMessageDist π.1 := fun a => by simp [diracMessageDist]

/-- Cavity vertex factor `V_{k,t}(μ₁, …, μ_k) = ∑_a π_a(t) ∏_{i=1}^k (M(t) μ_i)_a` (Eq. 10). -/
@[expose] noncomputable def cavityVertexFactor {Ω : Type*} [Fintype Ω] (bk : BetheKernel Ω)
    (k : ℕ) (t : ℝ) (μ : Fin k → Simplex Ω) : ℝ :=
  ∑ a : Ω, (bk.π (t : ℂ) a).re * ∏ i : Fin k, ∑ b : Ω, (bk.M (t : ℂ) a b).re * (μ i).1 b

/-- Cavity edge factor `E_t(μ₁, μ₂) = μ₁ᵀ M(t) μ₂` (Eq. 10). -/
@[expose] noncomputable def cavityEdgeFactor {Ω : Type*} [Fintype Ω] (bk : BetheKernel Ω)
    (t : ℝ) (μ₁ μ₂ : Simplex Ω) : ℝ := ∑ a : Ω, ∑ b : Ω, μ₁.1 a * (bk.M (t : ℂ) a b).re * μ₂.1 b

/-- Integer-degree Bethe functional `ℬ_{k,t}(ν)` (Definition 2.7, Eq. 10). -/
@[expose] noncomputable def betheFunctionalInt {Ω : Type*} [Fintype Ω] (bk : BetheKernel Ω)
    (k : ℕ) (t : ℝ) (ν : ProbabilityMeasure (Simplex Ω)) : ℝ :=
  (∫ μ : Fin k → Simplex Ω, cavityVertexFactor bk k t μ * Real.log (cavityVertexFactor bk k t μ)
      ∂Measure.pi (fun _ : Fin k => (ν : Measure (Simplex Ω)))) -
    ((k : ℝ) / 2) * (∫ p : Simplex Ω × Simplex Ω,
      cavityEdgeFactor bk t p.1 p.2 * Real.log (cavityEdgeFactor bk t p.1 p.2)
      ∂((ν : Measure (Simplex Ω)).prod (ν : Measure (Simplex Ω))))

/-- Piecewise-linear Bethe functional `ℬ_{r,t}(ν)` for real degree `r ≥ 0` (Def. 2.7). -/
@[expose] noncomputable def betheFunctional {Ω : Type*} [Fintype Ω] (bk : BetheKernel Ω)
    (r t : ℝ) (ν : ProbabilityMeasure (Simplex Ω)) : ℝ :=
  let k := Nat.floor r
  (1 - r + (k : ℝ)) * betheFunctionalInt bk k t ν +
    (r - (k : ℝ)) * betheFunctionalInt bk (k + 1) t ν

/-- At integer degrees `r = k`, `betheFunctional` reduces to `betheFunctionalInt`. -/
@[simp]
theorem betheFunctional_natCast {Ω : Type*} [Fintype Ω] (bk : BetheKernel Ω)
    (k : ℕ) (t : ℝ) (ν : ProbabilityMeasure (Simplex Ω)) :
    betheFunctional bk (k : ℝ) t ν = betheFunctionalInt bk k t ν := by simp [betheFunctional]

/-- A finite product of point masses is the point mass at the corresponding tuple. -/
theorem pi_diracMessage {ι α : Type*} [Fintype ι] [MeasurableSpace α] (a : ι → α) :
    Measure.pi (fun i => Measure.dirac (a i)) = Measure.dirac a := by
  refine Measure.pi_eq (μ := fun i => Measure.dirac (a i)) fun s hs => ?_
  classical
  rw [Measure.dirac_apply' a (.univ_pi hs)]
  by_cases h : a ∈ Set.univ.pi s
  · rw [Set.indicator_of_mem h, Pi.one_apply]
    exact (Finset.prod_eq_one fun i _ => by
      simp [Measure.dirac_apply' _ (hs i), h i (Set.mem_univ i)]).symm
  · rw [Set.indicator_of_notMem h]
    obtain ⟨i, hi⟩ := by simpa [Set.mem_univ_pi] using h
    exact (Finset.prod_eq_zero (Finset.mem_univ i)
      (by simp [Measure.dirac_apply' _ (hs i), hi])).symm

/-- At real `t` with real `P(t)` and `π(t) > 0` on the simplex, `ℬ_{r,t}(δ_{π(t)}) = 0`. -/
theorem betheFunctional_dirac {Ω : Type*} [Fintype Ω] (bk : BetheKernel Ω) {t : ℝ}
    (hPreal : ∀ a b : Ω, (bk.P (t : ℂ) a b).im = 0)
    (hπpos : ∀ a : Ω, 0 < (bk.π (t : ℂ) a).re)
    (hπsum : ∑ a : Ω, (bk.π (t : ℂ) a).re = 1) (r : ℝ) :
    let π₀ : Simplex Ω := ⟨fun a => (bk.π (t : ℂ) a).re, fun a => (hπpos a).le, hπsum⟩
    betheFunctional bk r t (diracMessageDist π₀) = 0 := by
  intro π₀
  have hR : ∀ z : ℂ, z.im = 0 → z = (z.re : ℂ) := fun z hz => Complex.ext rfl hz
  have hπim : ∀ a, (bk.π (t : ℂ) a).im = 0 := fun a => by simp [BetheKernel.π, hPreal]
  have hπne : ∀ a, bk.π (t : ℂ) a ≠ 0 := fun a h => (hπpos a).ne' (by simp [h])
  have hMreal : ∀ a b, (bk.M (t : ℂ) a b).im = 0 := fun a b => by
    rw [BetheKernel.M, hR _ (hPreal a b), hR _ (hπim a), hR _ (hπim b),
      ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_im]
  have hMπ : ∀ a, ∑ b : Ω, (bk.M (t : ℂ) a b).re * π₀.1 b = 1 := fun a => by
    have hC := congrArg Complex.re (bk.sum_M_mul_π (z := (t : ℂ)) (a := a) hπne)
    rw [Complex.re_sum, Complex.one_re] at hC
    exact (Finset.sum_congr rfl fun b _ => by
      simp [π₀, Complex.mul_re, hMreal a b, hπim b]).trans hC
  have hInt : ∀ k : ℕ, betheFunctionalInt bk k t (diracMessageDist π₀) = 0 := fun k => by
    have hV : cavityVertexFactor bk k t (fun _ => π₀) = 1 := by
      simp [cavityVertexFactor, hMπ, hπsum]
    have hE : cavityEdgeFactor bk t π₀ π₀ = 1 := by
      simp_rw [cavityEdgeFactor, mul_assoc, ← Finset.mul_sum, hMπ, mul_one]; exact hπsum
    simp only [betheFunctionalInt, diracMessageDist, ProbabilityMeasure.coe_mk]
    rw [pi_diracMessage (fun _ : Fin k => π₀), Measure.dirac_prod_dirac,
      integral_dirac, integral_dirac,
      hV, hE, Real.log_one, mul_zero, mul_zero, sub_self]
  simp [betheFunctional, hInt]

/-- **Variational replica symmetry (Definition 2.7)**: `ℬ_{r,t}(ν) ≤ 0` for all `ν ∈ 𝒫_{π(t)}`. -/
@[expose] def IsVariationalRS {Ω : Type*} [Fintype Ω] (bk : BetheKernel Ω) (r t : ℝ) : Prop :=
  ∀ ν ∈ CavityMessageDist (fun a => (bk.π (t : ℂ) a).re), betheFunctional bk r t ν ≤ 0

/-- **Condition 1 (unique variational maximizer)**: `ℬ_{d,t}(ν) < 0` on `𝒫_{π(t)} \ {δ_{π(t)}}`. -/
@[expose] def UniqueVariationalMaximizer {Ω : Type*} [Fintype Ω] (bk : BetheKernel Ω)
    (d : ℕ) (t : ℝ) : Prop :=
  ∀ ν ∈ CavityMessageDist (fun a => (bk.π (t : ℂ) a).re),
    (∀ π₀ : Simplex Ω, π₀.1 = (fun a => (bk.π (t : ℂ) a).re) → ν ≠ diracMessageDist π₀) →
    betheFunctionalInt bk d t ν < 0

/-- `κ : ℂ` is a nonconstant eigenvalue of `K_z` (orthogonal to `π(z)`) (Definition 2.4). -/
@[expose]
def IsNonconstantEigenvalue {Ω : Type*} [Fintype Ω] (bk : BetheKernel Ω) (z κ : ℂ) : Prop :=
  ∃ v : Ω → ℂ, v ≠ 0 ∧ (∑ a : Ω, bk.π z a * v a = 0) ∧
    ∀ a : Ω, ∑ b : Ω, bk.K z a b * v b = κ * v a

/-- **Condition 2 (strict Kesten–Stigum stability)**: `(d - 1) |κ|² < 1` for nonconstant `κ`. -/
@[expose] def StrictKS {Ω : Type*} [Fintype Ω] (bk : BetheKernel Ω) (d : ℕ) (t : ℝ) : Prop :=
  ∀ κ : ℂ, IsNonconstantEigenvalue bk (t : ℂ) κ → ((d : ℝ) - 1) * ‖κ‖ ^ 2 < 1

/-- Explicit Condition 2 characterization for the hardcore model at `α ∈ (0, 1/2)`. -/
theorem strictKS_hardcore_iff (d : ℕ) {α : ℝ} (hα : 0 < α) (hα2 : α < 1 / 2) :
    StrictKS (hardcoreKernel d) d α ↔ ((d : ℝ) - 1) * (α / (1 - α)) ^ 2 < 1 := by
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have h1αC : (1 : ℂ) - (α : ℂ) ≠ 0 := by exact_mod_cast (show (1 : ℝ) - α ≠ 0 by linarith)
  have hnorm : ‖hardcoreKappa (α : ℂ)‖ = α / (1 - α) := by
    have hEq : hardcoreKappa (α : ℂ) = ((-α / (1 - α) : ℝ) : ℂ) := by simp [hardcoreKappa]
    rw [hEq, Complex.norm_real, Real.norm_eq_abs, neg_div, abs_neg,
      abs_of_pos (div_pos hα (by linarith))]
  constructor
  · intro hKS
    have horth : ∑ a : Bool, (hardcoreKernel d).π (α : ℂ) a *
        (if a then (1 - (α : ℂ)) else -(α : ℂ)) = 0 := by
      simp only [Fintype.sum_bool, hardcoreKernel_π_false, hardcoreKernel_π_true, ↓reduceIte,
        Bool.false_eq_true]; ring
    exact hnorm ▸ hKS _ ⟨fun b => if b then (1 - (α : ℂ)) else -(α : ℂ),
      fun h0 => hαC (neg_eq_zero.mp (by simpa using congrFun h0 false)),
      horth, hardcoreKernel_eigenvalue d hαC h1αC horth⟩
  · intro hlt κ ⟨v, hv0, hvorth, hveig⟩
    obtain ⟨a, ha⟩ : ∃ a : Bool, v a ≠ 0 := by by_contra h; push Not at h; exact hv0 (funext h)
    have hκ : κ = hardcoreKappa (α : ℂ) :=
      mul_right_cancel₀ ha ((hveig a).symm.trans (hardcoreKernel_eigenvalue d hαC h1αC hvorth a))
    simpa [hκ, hnorm] using hlt

/-- Explicit Condition 2 characterization for antiferromagnetic Potts (`q ≥ 2`, `β ∈ [0, 1]`). -/
theorem strictKS_potts_iff (d : ℕ) {q : ℕ} (hq : 2 ≤ q) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    StrictKS (pottsKernel d q) d β ↔
      ((d : ℝ) - 1) * ((1 - β) / ((q : ℝ) - 1 + β)) ^ 2 < 1 := by
  have hdenR : 0 < (q : ℝ) - 1 + β := by have : (2 : ℝ) ≤ q := Nat.cast_le.mpr hq; linarith
  have hdenC : (q : ℂ) - 1 + (β : ℂ) ≠ 0 := by exact_mod_cast hdenR.ne'
  have hnorm : ‖pottsKappa q (β : ℂ)‖ = (1 - β) / ((q : ℝ) - 1 + β) := by
    have hEq : pottsKappa q (β : ℂ) = ((-(1 - β) / ((q : ℝ) - 1 + β) : ℝ) : ℂ) := by
      simp [pottsKappa]
    rw [hEq, Complex.norm_real, Real.norm_eq_abs, neg_div, abs_neg,
      abs_of_nonneg (div_nonneg (by linarith) hdenR.le)]
  constructor
  · intro hKS
    let i0 : Fin q := ⟨0, by omega⟩; let i1 : Fin q := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := fun h => Nat.zero_ne_one (congrArg Fin.val h)
    let v : Fin q → ℂ := fun a => if a = i0 then 1 else if a = i1 then -1 else 0
    have hvorth : ∑ a : Fin q, (pottsKernel d q).π (β : ℂ) a * v a = 0 := by
      simp_rw [pottsKernel_π d (by omega) hdenC, ← Finset.mul_sum]
      have hsum : ∑ a : Fin q, v a = 0 := by
        rw [← Finset.sum_subset (Finset.subset_univ ({i0, i1} : Finset (Fin q)))
          (fun a _ ha => by simp_all [v]), Finset.sum_pair hi01]; simp [v, hi01.symm]
      rw [hsum, mul_zero]
    exact hnorm ▸ hKS _ ⟨v, fun h0 => (one_ne_zero : (1 : ℂ) ≠ 0)
      (by simpa [v] using congrFun h0 i0), hvorth, pottsKernel_eigenvalue d (by omega) hdenC hvorth⟩
  · intro hlt κ ⟨v, hv0, hvorth, hveig⟩
    obtain ⟨a, ha⟩ : ∃ a : Fin q, v a ≠ 0 := by by_contra h; push Not at h; exact hv0 (funext h)
    have hκ : κ = pottsKappa q (β : ℂ) := mul_right_cancel₀ ha
      ((hveig a).symm.trans (pottsKernel_eigenvalue d (by omega) hdenC hvorth a))
    simpa [hκ, hnorm] using hlt

/-- Hardcore positive-witness set `S_d = {α ∈ (0, 1/2) : ∃ ν ∈ 𝒫_{π_α}, ℬ_{d,α}(ν) > 0}`. -/
@[expose] def hardcoreRSBWitnessSet (d : ℕ) : Set ℝ := {α | 0 < α ∧ α < 1 / 2 ∧
  ∃ ν ∈ CavityMessageDist (fun a => ((hardcoreKernel d).π (α : ℂ) a).re),
    0 < betheFunctionalInt (hardcoreKernel d) d α ν}

/-- Hardcore variational RSB threshold `α_RSB(d) = inf S_d` with `inf ∅ = 1/2` (Eq. 32). -/
@[expose] noncomputable def alphaRSB (d : ℕ) : ℝ := open scoped Classical in
  if (hardcoreRSBWitnessSet d).Nonempty then sInf (hardcoreRSBWitnessSet d) else 1 / 2

/-- Potts positive-witness set `T_{d,q} = {β ∈ (0, 1) : ∃ ν ∈ 𝒫_{U_q}, ℬ_{d,β}(ν) > 0}`. -/
@[expose] def pottsRSBWitnessSet (d q : ℕ) : Set ℝ := {β | 0 < β ∧ β < 1 ∧
  ∃ ν ∈ CavityMessageDist (fun a => ((pottsKernel d q).π (β : ℂ) a).re),
    0 < betheFunctionalInt (pottsKernel d q) d β ν}

/-- Potts variational RSB threshold `β_RSB(d, q) = sup T_{d,q}` with `sup ∅ = 0` (Eq. 32). -/
@[expose] noncomputable def betaRSB (d q : ℕ) : ℝ := open scoped Classical in
  if (pottsRSBWitnessSet d q).Nonempty then sSup (pottsRSBWitnessSet d q) else 0

/-- Proper `q`-coloring positive-witness set `𝒰_q = {r ≥ 3 : ∃ ν ∈ 𝒫_{U_q}, ℬ_{r,0}(ν) > 0}`. -/
@[expose] def coloringRSBWitnessSet (q : ℕ) : Set ℝ := {r | 3 ≤ r ∧
  ∃ ν ∈ CavityMessageDist (fun a => ((pottsKernel 3 q).π (0 : ℂ) a).re),
    0 < betheFunctional (pottsKernel 3 q) r 0 ν}

/-- Proper `q`-coloring variational RSB threshold `d_RSB(q) = inf 𝒰_q ∈ EReal` (Eq. 34). -/
@[expose]
noncomputable def dRSB (q : ℕ) : EReal := sInf ((↑· : ℝ → EReal) '' coloringRSBWitnessSet q)

end ReplicaSymmetryAndBethe

/-! ### 4. Complex analysis and probability preliminaries (Propositions 2.8–2.11) -/

section AnalyticAndProbPrelims

/-- **Proposition 2.8 (Identity theorem)**: holomorphic `f, g` agreeing near `z₀ ∈ D` agree. -/
theorem prop_identity {D : Set ℂ} (hD_open : IsOpen D) (hD_conn : IsPreconnected D)
    {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f D) (hg : DifferentiableOn ℂ g D)
    {S : Set ℂ} {z₀ : ℂ} (hz₀ : z₀ ∈ D) (hacc : z₀ ∈ closure (S \ {z₀}))
    (heq : EqOn f g S) : EqOn f g D :=
  (hf.analyticOnNhd hD_open).eqOn_of_preconnected_of_mem_closure (hg.analyticOnNhd hD_open)
    hD_conn hz₀ (closure_mono (s := S \ {z₀}) (t := {z | f z = g z} \ {z₀})
      (fun _ hz => ⟨heq hz.1, hz.2⟩) hacc)

/-- **Proposition 2.9 (Montel's theorem)**: closed locally bounded `ℱ ⊆ H(U)` is compact. -/
theorem prop_montel (U : TopologicalSpace.Opens ℂ)
    {ℱ : Set (TauCeti.holomorphicFunctions U)} (hclosed : IsClosed ℱ)
    (hbdd : ∀ K ⊆ (U : Set ℂ), IsCompact K →
      ∃ C : ℝ, ∀ f ∈ ℱ, ∀ z ∈ K, ‖TauCeti.HolomorphicFunctions.extend f z‖ ≤ C) :
    IsCompact ℱ := by
  have hb : TauCeti.IsLocallyBoundedOn (fun f : ℱ => TauCeti.HolomorphicFunctions.extend f.1)
      (U : Set ℂ) := TauCeti.isLocallyBoundedOn_def.mpr fun K hKU hK =>
    let ⟨C, hC⟩ := hbdd K hKU hK; ⟨C, fun i z hz => hC i.1 i.2 z hz⟩
  have hcpt : IsCompact (closure (Set.range (fun f : ℱ => (f.1.val : C(U, ℂ))))) :=
    TauCeti.isCompact_closure_range_of_isLocallyBoundedOn U.isOpen
      (fun i => TauCeti.HolomorphicFunctions.differentiableOn_extend i.1) hb
      (fun i => by ext z; exact (TauCeti.HolomorphicFunctions.extend_apply i.1 z).symm)
  have hcl : IsClosed (Subtype.val '' ℱ : Set C(U, ℂ)) :=
    (TauCeti.isClosed_holomorphicFunctions U).isClosedEmbedding_subtypeVal.isClosedMap _ hclosed
  rw [show Set.range (fun f : ℱ => (f.1.val : C(U, ℂ))) = Subtype.val '' ℱ by ext; simp,
    hcl.closure_eq] at hcpt
  exact Topology.IsInducing.subtypeVal.isCompact_iff.mpr hcpt

/-- **Proposition 2.10 (Prokhorov)**: tight sequences on Polish spaces converge along subseqs. -/
theorem prop_prokhorov {α : Type*} [TopologicalSpace α] [PolishSpace α]
    [MeasurableSpace α] [BorelSpace α] (μ : ℕ → ProbabilityMeasure α)
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K : Set α, IsCompact K ∧
      ∀ n : ℕ, 1 - ε ≤ (μ n : Measure α).real K) :
    ∃ (μ₀ : ProbabilityMeasure α) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ g : BoundedContinuousFunction α ℝ,
        Tendsto (fun k => ∫ x, g x ∂(μ (φ k) : Measure α)) atTop
          (𝓝 (∫ x, g x ∂(μ₀ : Measure α))) := by
  have hT : IsTightMeasureSet (Set.range fun n => (μ n : Measure α)) := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]; intro ε hε
    by_cases htop : ε = ⊤
    · exact ⟨∅, isCompact_empty, fun _ _ => htop ▸ le_top⟩
    · rcases htight ε.toReal (ENNReal.toReal_pos hε.ne' htop) with ⟨K, hK, hKb⟩
      refine ⟨K, hK, ?_⟩; rintro _ ⟨n, rfl⟩
      refine (ENNReal.toReal_le_toReal (measure_ne_top _ _) htop).mp ?_
      rw [prob_compl_eq_one_sub hK.isClosed.measurableSet,
        ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
      have := hKb n; rw [measureReal_def] at this; linarith
  obtain ⟨μ₀, φ, _, hmono, _, hlim⟩ :=
    TauCeti.finite_measure_subseq_limit (fun n => (μ n : Measure α)) 1 (fun _ => by simp) hT
  have hmass : μ₀ Set.univ = 1 := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ₀ Set.univ), ← measureReal_def,
      (by simpa using hlim (BoundedContinuousFunction.const α (1 : ℝ)) :
        (1 : ℝ) = μ₀.real Set.univ).symm, ENNReal.ofReal_one]
  exact ⟨⟨μ₀, ⟨hmass⟩⟩, φ, hmono, hlim⟩

/-- **Proposition 2.10 (Prokhorov, compactness)**: tight sets have compact closure. -/
theorem prop_prokhorov_compact {α : Type*} [TopologicalSpace α] [T2Space α]
    [MeasurableSpace α] [BorelSpace α] {S : Set (ProbabilityMeasure α)}
    (hS : IsTightMeasureSet {((μ : ProbabilityMeasure α) : Measure α) | μ ∈ S}) :
    IsCompact (closure S) := isCompact_closure_of_isTightMeasureSet hS

/-- **Proposition 2.11 (Tonelli)**: integral and series interchange for nonnegative functions. -/
theorem prop_tonelli {Ω X ι : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [Countable ι]
    {μ : Measure Ω} {ν : Measure X} [SFinite μ] [SFinite ν] {K : Set X}
    {g : Ω → X → ℝ≥0∞} (hg : AEMeasurable (Function.uncurry g) (μ.prod (ν.restrict K)))
    {ζ : ι → Ω → ℝ≥0∞} (hζ : ∀ i, AEMeasurable (ζ i) μ) :
    (∫⁻ ω, ∫⁻ z in K, g ω z ∂ν ∂μ = ∫⁻ z in K, ∫⁻ ω, g ω z ∂μ ∂ν) ∧
      (∫⁻ ω, ∑' i, ζ i ω ∂μ = ∑' i, ∫⁻ ω, ζ i ω ∂μ) :=
  ⟨MeasureTheory.lintegral_lintegral_swap hg, MeasureTheory.lintegral_tsum hζ⟩

end AnalyticAndProbPrelims

end Papers.arxiv_2610_40510
