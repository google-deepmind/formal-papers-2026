module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Explicit Density Bounds for a Single-Source Sandpile on the Infinite
Percolation Cluster", Hexagon 2612.02621v1 (2026),
https://hexagonmath.org/2612.02621v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/sandpile-density/tree/13010f88ea0f0efa326730246503d5b718a3c29c
-/

public import Papers.sandpile_density.PortClusterQuotient

/-!
# Lattice Bernoulli bond percolation model and small-cluster probabilities
-/

namespace Papers.sandpile_density

@[expose] public section

namespace Sandpile.ClusterExpansion

open Filter Topology Finset MeasureTheory Asymptotics

/-!
## Part 2: Lattice `ℤ^d`, Bernoulli bond percolation measure, singleton and pair probabilities
-/

section BernoulliModel

/-- Vertices of `ℤ^d`. -/
abbrev Site (d : ℕ) := Fin d → ℤ

/-- Undirected nearest-neighbor bonds of `ℤ^d`: `(x, i)` connects `x` to `x + e_i`. -/
abbrev Bond (d : ℕ) := Site d × Fin d

/-- Bond percolation configurations (`true` = open, `false` = closed). -/
abbrev Config (d : ℕ) := Bond d → Bool

/-- Directed nearest-neighbor step: `(i, true)` is `+e_i`, `(i, false)` is `-e_i`. -/
abbrev Step (d : ℕ) := Fin d × Bool

/-- Standard basis vector `e_i` in `ℤ^d`. -/
def unitVec {d : ℕ} (i : Fin d) : Site d :=
  fun j => if j = i then 1 else 0

@[simp] lemma unitVec_self {d : ℕ} (i : Fin d) : unitVec i i = 1 := by
  simp [unitVec]

lemma unitVec_ne {d : ℕ} {i j : Fin d} (h : j ≠ i) : unitVec i j = 0 := by
  simp [unitVec, h]

/-- Update coordinate `i` of `x` to `v`. -/
def setCoord {d : ℕ} (x : Site d) (i : Fin d) (v : ℤ) : Site d :=
  fun j => if j = i then v else x j

@[simp] lemma setCoord_self {d : ℕ} (x : Site d) (i : Fin d) (v : ℤ) :
    setCoord x i v i = v := by
  simp [setCoord]

lemma setCoord_ne {d : ℕ} (x : Site d) {i j : Fin d} (v : ℤ) (h : j ≠ i) :
    setCoord x i v j = x j := by
  simp [setCoord, h]

lemma setCoord_setCoord {d : ℕ} (x : Site d) (i : Fin d) (v w : ℤ) :
    setCoord (setCoord x i v) i w = setCoord x i w := by
  funext j
  by_cases h : j = i <;> simp [setCoord, h]

lemma setCoord_add_unitVec {d : ℕ} (x : Site d) (i : Fin d) (v : ℤ) :
    setCoord x i v + unitVec i = setCoord x i (v + 1) := by
  funext j
  by_cases h : j = i <;> simp [setCoord, unitVec, h]

/-- Lower endpoint `x` of the bond `(x, i)`. -/
def bondLo {d : ℕ} (e : Bond d) : Site d := e.1

/-- Upper endpoint `x + e_i` of the bond `(x, i)`. -/
def bondHi {d : ℕ} (e : Bond d) : Site d := e.1 + unitVec e.2

/-- Displacement vector of a directed step. -/
def stepDelta {d : ℕ} (s : Step d) : Site d :=
  if s.2 then unitVec s.1 else -unitVec s.1

/-- Neighbor reached from `x` by step `s`. -/
def stepSite {d : ℕ} (x : Site d) (s : Step d) : Site d :=
  x + stepDelta s

/-- Undirected bond traversed from `x` by step `s`. -/
def stepBond {d : ℕ} (x : Site d) (s : Step d) : Bond d :=
  if s.2 then (x, s.1) else (x - unitVec s.1, s.1)

/-- Reversed step. -/
def oppositeStep {d : ℕ} (s : Step d) : Step d := (s.1, !s.2)

lemma stepSite_ne {d : ℕ} (x : Site d) (s : Step d) : stepSite x s ≠ x := by
  intro h
  have h1 := congrFun h s.1
  cases hs : s.2 <;> simp [stepSite, stepDelta, hs] at h1

lemma stepSite_comm {d : ℕ} (x : Site d) (s₁ s₂ : Step d) :
    stepSite (stepSite x s₁) s₂ = stepSite (stepSite x s₂) s₁ := by
  simp only [stepSite, add_right_comm]

lemma stepSite_opposite {d : ℕ} (x : Site d) (s : Step d) :
    stepSite (stepSite x s) (oppositeStep s) = x := by
  rcases s with ⟨i, b⟩
  cases b <;> simp [stepSite, stepDelta, oppositeStep]

lemma stepBond_opposite {d : ℕ} (x : Site d) (s : Step d) :
    stepBond (stepSite x s) (oppositeStep s) = stepBond x s := by
  rcases s with ⟨i, b⟩
  cases b <;> simp [stepBond, stepSite, stepDelta, oppositeStep, sub_eq_add_neg]

lemma stepSite_injective {d : ℕ} (x : Site d) : Function.Injective (stepSite x) := by
  rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h
  have hδ : stepDelta (i₁, b₁) = stepDelta (i₂, b₂) := add_left_cancel h
  by_cases hi : i₁ = i₂
  · subst hi
    have hval := congrFun hδ i₁
    cases b₁ <;> cases b₂ <;> simp [stepDelta] at hval ⊢
  · have hval := congrFun hδ i₁
    cases b₁ <;> cases b₂ <;> simp [stepDelta, unitVec_ne hi] at hval

lemma stepBond_injective {d : ℕ} (x : Site d) : Function.Injective (stepBond x) := by
  rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h
  have h2 : i₁ = i₂ := by
    have := congrArg Prod.snd h
    cases b₁ <;> cases b₂ <;> simpa [stepBond] using this
  subst h2
  have h1 := congrArg Prod.fst h
  cases b₁ <;> cases b₂
  · rfl
  · simp only [stepBond, Bool.false_eq_true, ↓reduceIte] at h1
    have := congrFun h1 i₁
    simp [unitVec] at this
  · simp only [stepBond, ↓reduceIte, Bool.false_eq_true] at h1
    have := congrFun h1 i₁
    simp [unitVec] at this
    omega
  · rfl

lemma stepBond_endpoints {d : ℕ} (x : Site d) (s : Step d) :
    (bondLo (stepBond x s) = x ∧ bondHi (stepBond x s) = stepSite x s) ∨
    (bondLo (stepBond x s) = stepSite x s ∧ bondHi (stepBond x s) = x) := by
  rcases s with ⟨i, b⟩
  cases b
  · right
    simp [bondLo, bondHi, stepBond, stepSite, stepDelta, sub_eq_add_neg]
  · left
    simp [bondLo, bondHi, stepBond, stepSite, stepDelta]

/-- All `2d` lattice bonds incident to a site `x`. -/
def incidentBonds {d : ℕ} (x : Site d) : Finset (Bond d) :=
  Finset.univ.image (fun s : Step d => stepBond x s)

lemma stepBond_mem_incidentBonds {d : ℕ} (x : Site d) (s : Step d) :
    stepBond x s ∈ incidentBonds x :=
  Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩

lemma card_incidentBonds {d : ℕ} (x : Site d) : (incidentBonds x).card = 2 * d := by
  rw [incidentBonds, Finset.card_image_of_injective _ (stepBond_injective x),
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]

lemma mem_incidentBonds_iff {d : ℕ} (x : Site d) (e : Bond d) :
    e ∈ incidentBonds x ↔ bondLo e = x ∨ bondHi e = x := by
  constructor
  · intro he
    rcases Finset.mem_image.mp he with ⟨s, _, rfl⟩
    rcases stepBond_endpoints x s with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact Or.inl h1
    · exact Or.inr h2
  · rintro (h | h)
    · refine Finset.mem_image.mpr ⟨(e.2, true), Finset.mem_univ _, ?_⟩
      exact Prod.ext h.symm rfl
    · refine Finset.mem_image.mpr ⟨(e.2, false), Finset.mem_univ _, ?_⟩
      have h1 : e.1 = x - unitVec e.2 := by
        simp only [bondHi] at h
        rw [← h, add_sub_cancel_right]
      exact Prod.ext h1.symm rfl

lemma incidentBonds_inter_neighbor {d : ℕ} (x : Site d) (s : Step d) :
    incidentBonds x ∩ incidentBonds (stepSite x s) = {stepBond x s} := by
  ext e
  simp only [Finset.mem_inter, mem_incidentBonds_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨hx, hy⟩
    have hne : stepSite x s ≠ x := stepSite_ne x s
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact absurd (hy.symm.trans hx) hne
    · have hδ : unitVec e.2 = stepDelta s := by
        simp only [bondLo, bondHi] at hx hy
        have : x + unitVec e.2 = x + stepDelta s := by rw [← hx] at hy ⊢; exact hy
        exact add_left_cancel this
      have he2 : e.2 = s.1 := by
        by_contra hne'
        have hv := congrFun hδ e.2
        cases hs : s.2 <;> simp [stepDelta, hs, unitVec_ne hne'] at hv
      have hs2 : s.2 = true := by
        have hv := congrFun hδ e.2
        cases hs : s.2 <;> simp [stepDelta, hs, he2] at hv ⊢
      rcases e with ⟨u, j⟩
      rcases s with ⟨i, b⟩
      simp only at he2 hs2
      subst he2 hs2
      simp only [bondLo] at hx
      simp [stepBond, hx]
    · have hδ : -unitVec e.2 = stepDelta s := by
        simp only [bondLo, bondHi] at hx hy
        have : stepSite x s + unitVec e.2 = x := by rw [← hy]; exact hx
        simp only [stepSite] at this
        have h' : x + (stepDelta s + unitVec e.2) = x + 0 := by
          rw [← add_assoc, this, add_zero]
        have h0 := add_left_cancel h'
        exact (eq_neg_of_add_eq_zero_left h0).symm
      have he2 : e.2 = s.1 := by
        by_contra hne'
        have hv := congrFun hδ e.2
        cases hs : s.2 <;> simp [stepDelta, hs, unitVec_ne hne'] at hv
      have hs2 : s.2 = false := by
        have hv := congrFun hδ e.2
        cases hs : s.2 <;> simp [stepDelta, hs, he2] at hv ⊢
      rcases e with ⟨u, j⟩
      rcases s with ⟨i, b⟩
      simp only at he2 hs2
      subst he2 hs2
      simp only [bondLo, stepSite, stepDelta, Bool.false_eq_true, ↓reduceIte] at hy
      simp [stepBond, hy, sub_eq_add_neg]
    · exact absurd (hy.symm.trans hx) hne
  · rintro rfl
    rcases stepBond_endpoints x s with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨Or.inl h1, Or.inr h2⟩
    · exact ⟨Or.inr h2, Or.inl h1⟩

/-- Nearest-neighbor lattice adjacency on `ℤ^d`. -/
def LatticeAdj {d : ℕ} (x y : Site d) : Prop :=
  ∃ s : Step d, y = stepSite x s

lemma LatticeAdj.symm {d : ℕ} {x y : Site d} (h : LatticeAdj x y) : LatticeAdj y x := by
  rcases h with ⟨s, rfl⟩
  exact ⟨oppositeStep s, (stepSite_opposite x s).symm⟩

lemma LatticeAdj.ne {d : ℕ} {x y : Site d} (h : LatticeAdj x y) : x ≠ y := by
  rcases h with ⟨s, rfl⟩
  exact (stepSite_ne x s).symm

/-- Open-bond adjacency in configuration `ω`. -/
def OpenAdj {d : ℕ} (ω : Config d) (x y : Site d) : Prop :=
  ∃ s : Step d, y = stepSite x s ∧ ω (stepBond x s) = true

lemma OpenAdj.symm {d : ℕ} {ω : Config d} {x y : Site d} (h : OpenAdj ω x y) :
    OpenAdj ω y x := by
  rcases h with ⟨s, rfl, hopen⟩
  exact ⟨oppositeStep s, (stepSite_opposite x s).symm, by rwa [stepBond_opposite]⟩

lemma OpenAdj.latticeAdj {d : ℕ} {ω : Config d} {x y : Site d} (h : OpenAdj ω x y) :
    LatticeAdj x y := by
  rcases h with ⟨s, rfl, _⟩
  exact ⟨s, rfl⟩

/-- The open cluster of the origin `0 ∈ ℤ^d` in configuration `ω`. -/
def OpenCluster {d : ℕ} (ω : Config d) : Set (Site d) :=
  {x | Relation.ReflTransGen (OpenAdj ω) 0 x}

lemma zero_mem_openCluster {d : ℕ} (ω : Config d) : (0 : Site d) ∈ OpenCluster ω :=
  Relation.ReflTransGen.refl

/-- Clamp a real parameter to `[0, 1]` so the Bernoulli family is defined on all of `ℝ`. -/
noncomputable def clampUnit (p : ℝ) : ℝ := max 0 (min 1 p)

lemma clampUnit_nonneg (p : ℝ) : 0 ≤ clampUnit p := le_max_left _ _

lemma clampUnit_le_one (p : ℝ) : clampUnit p ≤ 1 := max_le (by norm_num) (min_le_left _ _)

lemma clampUnit_eq_self {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : clampUnit p = p := by
  unfold clampUnit
  rw [min_eq_right hp1, max_eq_right hp0]

/-- Single-bond Bernoulli(`p`) probability measure on `Bool`. -/
noncomputable def bernBool (p : ℝ) : Measure Bool :=
  ENNReal.ofReal (clampUnit p) • Measure.dirac true +
    ENNReal.ofReal (1 - clampUnit p) • Measure.dirac false

instance isProbabilityMeasure_bernBool (p : ℝ) : IsProbabilityMeasure (bernBool p) := by
  constructor
  simp only [bernBool, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply, Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add (clampUnit_nonneg p) (sub_nonneg.mpr (clampUnit_le_one p)),
    add_sub_cancel, ENNReal.ofReal_one]

lemma bernBool_singleton (p : ℝ) (b : Bool) :
    bernBool p {b} = ENNReal.ofReal (if b then clampUnit p else 1 - clampUnit p) := by
  cases b <;>
    simp [bernBool, smul_eq_mul]

/-- Infinite-product Bernoulli(`p`) bond percolation probability measure on `Config d`. -/
noncomputable def bernoulliPercolation (d : ℕ) (p : ℝ) : Measure (Config d) :=
  Measure.infinitePi (fun _ : Bond d => bernBool p)

instance isProbabilityMeasure_bernoulliPercolation (d : ℕ) (p : ℝ) :
    IsProbabilityMeasure (bernoulliPercolation d p) := by
  unfold bernoulliPercolation
  infer_instance

/-- Abstract characterization of a Bernoulli(`p`) bond percolation probability law on `Config d`. -/
structure BernoulliLaw (d : ℕ) (p : ℝ) (μ : Measure (Config d)) : Prop where
  prob : IsProbabilityMeasure μ
  cyl : ∀ (F : Finset (Bond d)) (val : Bond d → Bool),
    μ {ω : Config d | ∀ e ∈ F, ω e = val e} =
      ∏ e ∈ F, ENNReal.ofReal (if val e then p else 1 - p)

/-- The infinite-product measure `bernoulliPercolation d p` satisfies `BernoulliLaw d p`
for every `p ∈ [0, 1]`. -/
theorem bernoulliPercolation_law {d : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    BernoulliLaw d p (bernoulliPercolation d p) := by
  refine ⟨inferInstance, fun F val => ?_⟩
  have hset : {ω : Config d | ∀ e ∈ F, ω e = val e} =
      Set.pi (F : Set (Bond d)) (fun e => ({val e} : Set Bool)) := by
    ext ω
    simp [Set.mem_pi]
  rw [hset, bernoulliPercolation]
  have hpi : Measure.infinitePi (fun _ : Bond d => bernBool p)
      (Set.pi (F : Set (Bond d)) (fun e => ({val e} : Set Bool))) =
      ∏ e ∈ F, bernBool p {val e} := by
    rw [Measure.infinitePi_pi]
    exact fun _ _ => MeasurableSet.singleton _
  rw [hpi]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [bernBool_singleton, clampUnit_eq_self hp0 hp1]

/-- Probability that all bonds in a finite set `F` are closed is `(1 - p)^(|F|)`. -/
lemma BernoulliLaw.all_closed {d : ℕ} {p : ℝ} {μ : Measure (Config d)}
    (hμ : BernoulliLaw d p μ) (hp1 : p ≤ 1) (F : Finset (Bond d)) :
    μ {ω : Config d | ∀ e ∈ F, ω e = false} = ENNReal.ofReal ((1 - p) ^ F.card) := by
  have h := hμ.cyl F (fun _ => false)
  simp only [Bool.false_eq_true, ↓reduceIte, Finset.prod_const] at h
  rw [h, ← ENNReal.ofReal_pow (sub_nonneg.mpr hp1)]

/-- Probability that one bond `e₀` is open and all bonds in `F` (`e₀ ∉ F`) are closed. -/
lemma BernoulliLaw.one_open_rest_closed {d : ℕ} {p : ℝ} {μ : Measure (Config d)}
    (hμ : BernoulliLaw d p μ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {e₀ : Bond d} {F : Finset (Bond d)} (he₀ : e₀ ∉ F) :
    μ {ω : Config d | ω e₀ = true ∧ ∀ e ∈ F, ω e = false} =
      ENNReal.ofReal (p * (1 - p) ^ F.card) := by
  classical
  let val : Bond d → Bool := fun e => decide (e = e₀)
  have hset : {ω : Config d | ω e₀ = true ∧ ∀ e ∈ F, ω e = false} =
      {ω : Config d | ∀ e ∈ insert e₀ F, ω e = val e} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.mem_insert, val]
    constructor
    · rintro ⟨h0, hF⟩ e (rfl | he)
      · simpa using h0
      · have hne : e ≠ e₀ := fun h => he₀ (h ▸ he)
        simpa [hne] using hF e he
    · intro h
      refine ⟨by simpa using h e₀ (Or.inl rfl), fun e he => ?_⟩
      have hne : e ≠ e₀ := fun h' => he₀ (h' ▸ he)
      simpa [hne] using h e (Or.inr he)
  rw [hset, hμ.cyl, Finset.prod_insert he₀]
  have hprod : (∏ e ∈ F, ENNReal.ofReal (if val e then p else 1 - p)) =
      ENNReal.ofReal ((1 - p) ^ F.card) := by
    have : ∀ e ∈ F, ENNReal.ofReal (if val e then p else 1 - p) = ENNReal.ofReal (1 - p) := by
      intro e he
      have hne : e ≠ e₀ := fun h => he₀ (h ▸ he)
      simp [val, hne]
    rw [Finset.prod_congr rfl this, Finset.prod_const, ← ENNReal.ofReal_pow (sub_nonneg.mpr hp1)]
  rw [hprod]
  simp only [val, decide_true, ↓reduceIte]
  rw [← ENNReal.ofReal_mul hp0]

/-- Single-bond cylinder sets are measurable. -/
lemma measurableSet_cyl {d : ℕ} (F : Finset (Bond d)) (val : Bond d → Bool) :
    MeasurableSet {ω : Config d | ∀ e ∈ F, ω e = val e} := by
  have hset : {ω : Config d | ∀ e ∈ F, ω e = val e} =
      Set.pi (F : Set (Bond d)) (fun e => ({val e} : Set Bool)) := by
    ext ω
    simp [Set.mem_pi]
  rw [hset]
  exact MeasurableSet.pi F.countable_toSet (fun _ _ => MeasurableSet.singleton _)

/-- Any event depending only on finitely many bonds is measurable. -/
lemma measurableSet_of_depends_on {d : ℕ} (F : Finset (Bond d)) (S : Set (Config d))
    (h : ∀ ω₁ ω₂ : Config d, (∀ e ∈ F, ω₁ e = ω₂ e) → (ω₁ ∈ S ↔ ω₂ ∈ S)) :
    MeasurableSet S := by
  classical
  let extend (f : F → Bool) : Config d := fun e => if he : e ∈ F then f ⟨e, he⟩ else false
  have hEq : S = ⋃ (f : F → Bool) (_ : extend f ∈ S),
      {ω : Config d | ∀ e ∈ F, ω e = extend f e} := by
    ext ω
    simp only [Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq]
    constructor
    · intro hω
      let f : F → Bool := fun e => ω e.val
      have hagree : ∀ e ∈ F, ω e = extend f e := fun e he => by simp [extend, f, he]
      exact ⟨f, (h ω (extend f) hagree).mp hω, hagree⟩
    · rintro ⟨f, hf, hagree⟩
      exact (h ω (extend f) hagree).mpr hf
  rw [hEq]
  exact MeasurableSet.iUnion fun f =>
    MeasurableSet.iUnion fun _ => measurableSet_cyl F (extend f)

/-- Event that the open cluster of `0` equals a given finite set `K`. -/
def ClusterEq {d : ℕ} (K : Finset (Site d)) : Set (Config d) :=
  {ω : Config d | OpenCluster ω = (K : Set (Site d))}

/-- Event that `0` has a finite open cluster. -/
def FiniteClusterEvent (d : ℕ) : Set (Config d) :=
  {ω : Config d | (OpenCluster ω).Finite}

/-- Event that `0` belongs to an infinite open cluster (`0 ∈ V`). -/
def InfClusterEvent (d : ℕ) : Set (Config d) :=
  {ω : Config d | (OpenCluster ω).Infinite}

/-- Event that the open cluster of `0` is the singleton `{0}`. -/
def SingletonEvent (d : ℕ) : Set (Config d) :=
  ClusterEq ({0} : Finset (Site d))

/-- Event that the open cluster of `0` is `{0, y}` for a fixed neighbor `y = stepSite 0 s`. -/
def PairAt {d : ℕ} (s : Step d) : Set (Config d) :=
  ClusterEq ({0, stepSite 0 s} : Finset (Site d))

/-- Event that the open cluster of `0` has size 2. -/
def PairEvent (d : ℕ) : Set (Config d) :=
  ⋃ s : Step d, PairAt s

/-- Event that the open cluster of `0` is finite of size at least 3. -/
def LargeFiniteEvent (d : ℕ) : Set (Config d) :=
  ⋃ (K : Finset (Site d)) (_ : 3 ≤ K.card), ClusterEq K

/-- Bonds incident to at least one site of `K`. -/
def touchBonds {d : ℕ} (K : Finset (Site d)) : Finset (Bond d) :=
  K.biUnion incidentBonds

lemma measurableSet_clusterEq {d : ℕ} (K : Finset (Site d)) :
    MeasurableSet (ClusterEq K) := by
  refine measurableSet_of_depends_on (touchBonds K) (ClusterEq K) ?_
  have hdir : ∀ ω₁ ω₂ : Config d, (∀ e ∈ touchBonds K, ω₁ e = ω₂ e) →
      OpenCluster ω₁ = (K : Set (Site d)) → OpenCluster ω₂ = (K : Set (Site d)) := by
    intro ω₁ ω₂ hagree h1
    have hsub12 : OpenCluster ω₁ ⊆ OpenCluster ω₂ := by
      intro x hx
      induction hx with
      | refl => exact Relation.ReflTransGen.refl
      | @tail u v h0u huv ih =>
        have huK : u ∈ K := by
          have : u ∈ OpenCluster ω₁ := h0u
          rw [h1] at this
          exact this
        rcases huv with ⟨s, rfl, hopen⟩
        have hmem : stepBond u s ∈ touchBonds K :=
          Finset.mem_biUnion.mpr ⟨u, huK, stepBond_mem_incidentBonds u s⟩
        exact ih.tail ⟨s, rfl, (hagree _ hmem).symm.trans hopen⟩
    have hsub21 : OpenCluster ω₂ ⊆ OpenCluster ω₁ := by
      intro x hx
      induction hx with
      | refl => exact Relation.ReflTransGen.refl
      | @tail u v h0u huv ih =>
        have huK : u ∈ K := by
          have : u ∈ OpenCluster ω₁ := ih
          rw [h1] at this
          exact this
        rcases huv with ⟨s, rfl, hopen⟩
        have hmem : stepBond u s ∈ touchBonds K :=
          Finset.mem_biUnion.mpr ⟨u, huK, stepBond_mem_incidentBonds u s⟩
        exact ih.tail ⟨s, rfl, (hagree _ hmem).trans hopen⟩
    rw [← h1]
    exact Set.Subset.antisymm hsub21 hsub12
  intro ω₁ ω₂ hagree
  exact ⟨hdir ω₁ ω₂ hagree, hdir ω₂ ω₁ (fun e he => (hagree e he).symm)⟩

lemma finiteClusterEvent_eq_iUnion (d : ℕ) :
    FiniteClusterEvent d = ⋃ K : Finset (Site d), ClusterEq K := by
  ext ω
  simp only [FiniteClusterEvent, ClusterEq, Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · intro h
    exact ⟨h.toFinset, (Set.Finite.coe_toFinset h).symm⟩
  · rintro ⟨K, hK⟩
    rw [hK]
    exact K.finite_toSet

lemma measurableSet_finiteClusterEvent (d : ℕ) : MeasurableSet (FiniteClusterEvent d) := by
  rw [finiteClusterEvent_eq_iUnion]
  exact MeasurableSet.iUnion measurableSet_clusterEq

lemma measurableSet_infClusterEvent (d : ℕ) : MeasurableSet (InfClusterEvent d) :=
  (measurableSet_finiteClusterEvent d).compl

lemma measurableSet_singletonEvent (d : ℕ) : MeasurableSet (SingletonEvent d) :=
  measurableSet_clusterEq _

lemma measurableSet_pairAt {d : ℕ} (s : Step d) : MeasurableSet (PairAt s) :=
  measurableSet_clusterEq _

lemma measurableSet_pairEvent (d : ℕ) : MeasurableSet (PairEvent d) :=
  MeasurableSet.iUnion fun s => measurableSet_pairAt s

lemma measurableSet_largeFiniteEvent (d : ℕ) : MeasurableSet (LargeFiniteEvent d) :=
  MeasurableSet.iUnion fun K => MeasurableSet.iUnion fun _ => measurableSet_clusterEq K

/-- Characterization of the singleton cluster `{0}`: all `2d` bonds at `0` are closed. -/
theorem singletonEvent_eq_all_closed (d : ℕ) :
    SingletonEvent d = {ω : Config d | ∀ e ∈ incidentBonds (0 : Site d), ω e = false} := by
  ext ω
  simp only [SingletonEvent, ClusterEq, Finset.coe_singleton, Set.mem_ofPred_eq]
  constructor
  · intro h e he
    rcases Finset.mem_image.mp he with ⟨s, _, rfl⟩
    cases hval : ω (stepBond 0 s)
    · rfl
    · have hmem : stepSite 0 s ∈ OpenCluster ω :=
        Relation.ReflTransGen.single ⟨s, rfl, hval⟩
      rw [h] at hmem
      exact absurd hmem (stepSite_ne 0 s)
  · intro hclosed
    ext x
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hx
      induction hx with
      | refl => rfl
      | @tail u v _ huv ih =>
        subst ih
        rcases huv with ⟨s, rfl, hopen⟩
        have hfalse := hclosed (stepBond 0 s) (stepBond_mem_incidentBonds 0 s)
        rw [hfalse] at hopen
        exact absurd hopen (by decide)
    · rintro rfl
      exact zero_mem_openCluster ω

/-- Exact singleton cluster probability `ℙ(C₀ = {0}) = (1 - p)^(2d)`. -/
theorem mu_singletonEvent {d : ℕ} {p : ℝ} {μ : Measure (Config d)}
    (hμ : BernoulliLaw d p μ) (hp1 : p ≤ 1) :
    μ (SingletonEvent d) = ENNReal.ofReal ((1 - p) ^ (2 * d)) := by
  rw [singletonEvent_eq_all_closed, hμ.all_closed hp1, card_incidentBonds]

/-- The `4d - 2` closed boundary bonds around the two-site cluster `{0, stepSite 0 s}`. -/
def pairBoundary {d : ℕ} (s : Step d) : Finset (Bond d) :=
  (incidentBonds (0 : Site d) ∪ incidentBonds (stepSite 0 s)).erase (stepBond 0 s)

lemma stepBond_notMem_pairBoundary {d : ℕ} (s : Step d) :
    stepBond (0 : Site d) s ∉ pairBoundary s := by
  simp [pairBoundary]

private lemma reflTransGen_cases_head {α : Type*} {r : α → α → Prop} {a b : α}
    (h : Relation.ReflTransGen r a b) :
    a = b ∨ ∃ c, r a c ∧ Relation.ReflTransGen r c b := by
  induction h with
  | refl => exact Or.inl rfl
  | @tail c d _ hcd ih =>
    rcases ih with rfl | ⟨e, hae, hec⟩
    · exact Or.inr ⟨d, hcd, Relation.ReflTransGen.refl⟩
    · exact Or.inr ⟨e, hae, hec.tail hcd⟩

lemma card_pairBoundary {d : ℕ} (hd : 1 ≤ d) (s : Step d) :
    (pairBoundary s).card = 4 * d - 2 := by
  have hmem : stepBond (0 : Site d) s ∈ incidentBonds (0 : Site d) ∪ incidentBonds (stepSite 0 s) :=
    Finset.mem_union_left _ (stepBond_mem_incidentBonds 0 s)
  have hunion : (incidentBonds (0 : Site d) ∪ incidentBonds (stepSite 0 s)).card + 1 = 4 * d := by
    have h := Finset.card_union_add_card_inter
      (incidentBonds (0 : Site d)) (incidentBonds (stepSite 0 s))
    rw [incidentBonds_inter_neighbor, Finset.card_singleton, card_incidentBonds,
      card_incidentBonds] at h
    omega
  rw [pairBoundary, Finset.card_erase_of_mem hmem]
  omega

/-- Characterization of a specified two-site cluster `{0, y}`: `0y` is open and the
other `4d - 2` bonds touching `{0, y}` are closed. -/
theorem pairAt_eq_cyl {d : ℕ} (s : Step d) :
    PairAt s = {ω : Config d | ω (stepBond 0 s) = true ∧ ∀ e ∈ pairBoundary s, ω e = false} := by
  ext ω
  simp only [PairAt, ClusterEq, Finset.coe_insert, Finset.coe_singleton, Set.mem_ofPred_eq]
  set y := stepSite (0 : Site d) s
  constructor
  · intro h
    have hy : y ∈ OpenCluster ω := by rw [h]; simp
    have hopen : ω (stepBond 0 s) = true := by
      have hne : (0 : Site d) ≠ y := (stepSite_ne 0 s).symm
      have hex : ∃ z, OpenAdj ω 0 z ∧ Relation.ReflTransGen (OpenAdj ω) z y :=
        (reflTransGen_cases_head hy).resolve_left hne
      rcases hex with ⟨z, ⟨s', rfl, hsz⟩, _⟩
      have hzmem : stepSite 0 s' ∈ OpenCluster ω :=
        Relation.ReflTransGen.single ⟨s', rfl, hsz⟩
      rw [h] at hzmem
      rcases Set.mem_insert_iff.mp hzmem with h0 | hsy
      · exact absurd h0 (stepSite_ne 0 s')
      · have hs' : s' = s := stepSite_injective 0 (Set.mem_singleton_iff.mp hsy)
        rwa [← hs']
    refine ⟨hopen, fun e he => ?_⟩
    cases hval : ω e
    · rfl
    · have hne_e : e ≠ stepBond 0 s := Finset.ne_of_mem_erase he
      have hmem_u := Finset.mem_of_mem_erase he
      have hexit : ∃ u ∈ ({0, y} : Set (Site d)), ∃ s' : Step d,
          e = stepBond u s' ∧ stepSite u s' ∉ ({0, y} : Set (Site d)) := by
        rcases Finset.mem_union.mp hmem_u with h0 | hy'
        · rcases Finset.mem_image.mp h0 with ⟨s', _, rfl⟩
          refine ⟨0, Set.mem_insert _ _, s', rfl, ?_⟩
          intro hbad
          rcases Set.mem_insert_iff.mp hbad with h' | h'
          · exact stepSite_ne 0 s' h'
          · have hs' : s' = s := stepSite_injective 0 (Set.mem_singleton_iff.mp h')
            exact hne_e (congrArg (stepBond 0) hs')
        · rcases Finset.mem_image.mp hy' with ⟨s', _, rfl⟩
          refine ⟨y, Set.mem_insert_of_mem _ rfl, s', rfl, ?_⟩
          intro hbad
          rcases Set.mem_insert_iff.mp hbad with h' | h'
          · have hs' : s' = oppositeStep s :=
              stepSite_injective y (h'.trans (stepSite_opposite 0 s).symm)
            rw [hs', stepBond_opposite] at hne_e
            exact hne_e rfl
          · exact stepSite_ne y s' (Set.mem_singleton_iff.mp h')
      rcases hexit with ⟨u, hu, s', rfl, hout⟩
      have huC : u ∈ OpenCluster ω := by rw [h]; exact hu
      have hvC : stepSite u s' ∈ OpenCluster ω := huC.tail ⟨s', rfl, hval⟩
      rw [h] at hvC
      exact absurd hvC hout
  · rintro ⟨hopen, hclosed⟩
    ext x
    constructor
    · intro hx
      induction hx with
      | refl => exact Set.mem_insert _ _
      | @tail u v _ huv ih =>
        rcases huv with ⟨s', rfl, hs'⟩
        have hmem_u : stepBond u s' ∈ incidentBonds (0 : Site d) ∪ incidentBonds y := by
          rcases ih with rfl | hvy
          · exact Finset.mem_union_left _ (stepBond_mem_incidentBonds 0 s')
          · rw [Set.mem_singleton_iff.mp hvy]
            exact Finset.mem_union_right _ (stepBond_mem_incidentBonds y s')
        have heq : stepBond u s' = stepBond 0 s := by
          by_contra hne
          have hmem_pb : stepBond u s' ∈ pairBoundary s :=
            Finset.mem_erase.mpr ⟨hne, hmem_u⟩
          have hf := hclosed _ hmem_pb
          rw [hf] at hs'
          exact absurd hs' (by decide)
        have hpts := stepBond_endpoints u s'
        rw [heq] at hpts
        have hpts0 := stepBond_endpoints (0 : Site d) s
        rcases hpts with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hpts0 with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · rw [← h2, h4]; exact Set.mem_insert_of_mem _ rfl
        · rw [← h2, h4]; exact Set.mem_insert _ _
        · rw [← h1, h3]; exact Set.mem_insert _ _
        · rw [← h1, h3]; exact Set.mem_insert_of_mem _ rfl
    · rintro (rfl | hx)
      · exact zero_mem_openCluster ω
      · rw [Set.mem_singleton_iff.mp hx]
        exact Relation.ReflTransGen.single ⟨s, rfl, hopen⟩

lemma pairwiseDisjoint_pairAt (d : ℕ) :
    (↑(Finset.univ : Finset (Step d)) : Set (Step d)).PairwiseDisjoint (PairAt (d := d)) := by
  intro s₁ _ s₂ _ hne
  refine Set.disjoint_left.mpr fun ω h1 h2 => ?_
  have hEq : ({0, stepSite 0 s₁} : Finset (Site d)) = {0, stepSite 0 s₂} :=
    Finset.coe_injective (h1.symm.trans h2)
  have hmem : stepSite 0 s₁ ∈ ({0, stepSite 0 s₂} : Finset (Site d)) := by
    rw [← hEq]; simp
  rcases Finset.mem_insert.mp hmem with h0 | h2'
  · exact stepSite_ne 0 s₁ h0
  · exact hne (stepSite_injective 0 (Finset.mem_singleton.mp h2'))

/-- Exact two-site cluster probability `ℙ(|C₀| = 2) = 2 d p (1 - p)^(4d - 2)`. -/
theorem mu_pairEvent {d : ℕ} (hd : 1 ≤ d) {p : ℝ} {μ : Measure (Config d)}
    (hμ : BernoulliLaw d p μ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    μ (PairEvent d) = ENNReal.ofReal (2 * (d : ℝ) * p * (1 - p) ^ (4 * d - 2)) := by
  have hunion : PairEvent d = ⋃ s ∈ (Finset.univ : Finset (Step d)), PairAt s := by
    ext ω; simp [PairEvent]
  rw [hunion, measure_biUnion_finset (pairwiseDisjoint_pairAt d)
    (fun s _ => measurableSet_pairAt s)]
  have hterm : ∀ s ∈ (Finset.univ : Finset (Step d)),
      μ (PairAt s) = ENNReal.ofReal (p * (1 - p) ^ (4 * d - 2)) := by
    intro s _
    rw [pairAt_eq_cyl, hμ.one_open_rest_closed hp0 hp1 (stepBond_notMem_pairBoundary s),
      card_pairBoundary hd s]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  push_cast
  ring

/-- The four events `InfClusterEvent`, `SingletonEvent`, `PairEvent`, `LargeFiniteEvent`
partition `Config d`. -/
lemma four_events_cover (d : ℕ) :
    InfClusterEvent d ∪ SingletonEvent d ∪ PairEvent d ∪ LargeFiniteEvent d = Set.univ := by
  ext ω
  simp only [Set.mem_union, Set.mem_univ, iff_true]
  by_cases hfin : (OpenCluster ω).Finite
  · let K := hfin.toFinset
    have hK : OpenCluster ω = (K : Set (Site d)) := (Set.Finite.coe_toFinset hfin).symm
    have h0K : (0 : Site d) ∈ K := by
      have : (0 : Site d) ∈ OpenCluster ω := zero_mem_openCluster ω
      rwa [hK] at this
    by_cases hc3 : 3 ≤ K.card
    · exact Or.inr (Set.mem_iUnion.mpr ⟨K, Set.mem_iUnion.mpr ⟨hc3, hK⟩⟩)
    · have hpos : 1 ≤ K.card := Finset.one_le_card.mpr ⟨0, h0K⟩
      have hcases : K.card = 1 ∨ K.card = 2 := by omega
      rcases hcases with h1 | h2
      · have hK0 : K = {0} := by
          rcases Finset.card_eq_one.mp h1 with ⟨a, ha⟩
          rw [ha] at h0K ⊢
          have : (0 : Site d) = a := Finset.mem_singleton.mp h0K
          rw [this]
        left; left; right
        simpa [SingletonEvent, ClusterEq, hK0] using hK
      · left; right
        have herase : (K.erase 0).card = 1 := by
          rw [Finset.card_erase_of_mem h0K, h2]
        rcases Finset.card_eq_one.mp herase with ⟨y, hy⟩
        have hyK : y ∈ K := Finset.mem_of_mem_erase (by rw [hy]; simp)
        have hne : y ≠ 0 := Finset.ne_of_mem_erase (by rw [hy]; simp)
        have hK0y : K = {0, y} := by
          ext z
          by_cases hz : z = 0
          · subst hz; simp [h0K]
          · constructor
            · intro hzK
              have : z ∈ K.erase 0 := Finset.mem_erase.mpr ⟨hz, hzK⟩
              rw [hy, Finset.mem_singleton] at this
              simp [this]
            · intro hzm
              rcases Finset.mem_insert.mp hzm with rfl | hzy
              · exact h0K
              · rw [Finset.mem_singleton.mp hzy]; exact hyK
        have hyC : y ∈ OpenCluster ω := by rw [hK]; exact hyK
        have hex : ∃ z, OpenAdj ω 0 z ∧ Relation.ReflTransGen (OpenAdj ω) z y :=
          (reflTransGen_cases_head hyC).resolve_left hne.symm
        rcases hex with ⟨z, ⟨s, rfl, hopen⟩, _⟩
        have hzK : stepSite 0 s ∈ K := by
          have : stepSite 0 s ∈ OpenCluster ω := Relation.ReflTransGen.single ⟨s, rfl, hopen⟩
          rwa [hK] at this
        rw [hK0y] at hzK
        rcases Finset.mem_insert.mp hzK with h0' | hy'
        · exact absurd h0' (stepSite_ne 0 s)
        · have hyEq : y = stepSite 0 s := (Finset.mem_singleton.mp hy').symm
          refine Set.mem_iUnion.mpr ⟨s, ?_⟩
          simpa [PairAt, ClusterEq, hK0y, hyEq] using hK
  · exact Or.inl (Or.inl (Or.inl hfin))

private lemma clusterEq_card_of_mem {d : ℕ} {ω : Config d} {K₁ K₂ : Finset (Site d)}
    (h1 : ω ∈ ClusterEq K₁) (h2 : ω ∈ ClusterEq K₂) : K₁ = K₂ :=
  Finset.coe_injective (h1.symm.trans h2)

lemma disjoint_inf_singleton (d : ℕ) : Disjoint (InfClusterEvent d) (SingletonEvent d) :=
  Set.disjoint_left.mpr fun ω hinf hsing =>
    hinf (by rw [hsing]; exact ({0} : Finset (Site d)).finite_toSet)

lemma disjoint_inf_pair (d : ℕ) : Disjoint (InfClusterEvent d) (PairEvent d) :=
  Set.disjoint_left.mpr fun ω hinf hpair => by
    rcases Set.mem_iUnion.mp hpair with ⟨s, hs⟩
    exact hinf (by rw [hs]; exact ({0, stepSite 0 s} : Finset (Site d)).finite_toSet)

lemma disjoint_inf_large (d : ℕ) : Disjoint (InfClusterEvent d) (LargeFiniteEvent d) :=
  Set.disjoint_left.mpr fun ω hinf hlarge => by
    rcases Set.mem_iUnion.mp hlarge with ⟨K, hK⟩
    rcases Set.mem_iUnion.mp hK with ⟨_, hEq⟩
    exact hinf (by rw [hEq]; exact K.finite_toSet)

lemma disjoint_singleton_pair (d : ℕ) : Disjoint (SingletonEvent d) (PairEvent d) :=
  Set.disjoint_left.mpr fun ω h1 h2 => by
    rcases Set.mem_iUnion.mp h2 with ⟨s, hs⟩
    have hEq := clusterEq_card_of_mem h1 hs
    have hcard := congrArg Finset.card hEq
    rw [Finset.card_singleton, Finset.card_pair (stepSite_ne 0 s).symm] at hcard
    omega

lemma disjoint_singleton_large (d : ℕ) : Disjoint (SingletonEvent d) (LargeFiniteEvent d) :=
  Set.disjoint_left.mpr fun ω h1 h2 => by
    rcases Set.mem_iUnion.mp h2 with ⟨K, hK⟩
    rcases Set.mem_iUnion.mp hK with ⟨hc3, hEq⟩
    have := congrArg Finset.card (clusterEq_card_of_mem h1 hEq)
    rw [Finset.card_singleton] at this
    omega

lemma disjoint_pair_large (d : ℕ) : Disjoint (PairEvent d) (LargeFiniteEvent d) :=
  Set.disjoint_left.mpr fun ω h1 h2 => by
    rcases Set.mem_iUnion.mp h1 with ⟨s, hs⟩
    rcases Set.mem_iUnion.mp h2 with ⟨K, hK⟩
    rcases Set.mem_iUnion.mp hK with ⟨hc3, hEq⟩
    have := congrArg Finset.card (clusterEq_card_of_mem hs hEq)
    rw [Finset.card_pair (stepSite_ne 0 s).symm] at this
    omega

/-- Open degree of the origin `0` as a real-valued random variable. -/
noncomputable def degZeroR {d : ℕ} (ω : Config d) : ℝ :=
  ∑ e ∈ incidentBonds (0 : Site d), if ω e then (1 : ℝ) else 0

/-- Percolation probability `θ(p) = ℙ(|C₀| = ∞)` under measure `μ`. -/
noncomputable def thetaOf (d : ℕ) (μ : Measure (Config d)) : ℝ :=
  (μ (InfClusterEvent d)).toReal

/-- Quantity `θ(p) * m(p) = (1/2) 𝔼[deg(0) 1_{|C₀| = ∞}]` under measure `μ`. -/
noncomputable def thetaMulMOf (d : ℕ) (μ : Measure (Config d)) : ℝ :=
  (1 / 2 : ℝ) * ∫ ω in InfClusterEvent d, degZeroR ω ∂μ

/-- Percolation probability `θ(p) = ℙ_p(|C₀| = ∞)` under `bernoulliPercolation d p`. -/
noncomputable def theta (d : ℕ) (p : ℝ) : ℝ :=
  thetaOf d (bernoulliPercolation d p)

/-- Mean half-degree `m(p)` on the infinite open cluster under `bernoulliPercolation d p`. -/
noncomputable def meanHalfDeg (d : ℕ) (p : ℝ) : ℝ :=
  thetaMulMOf d (bernoulliPercolation d p) / theta d p

/-- Exact decomposition of `θ(p)` into singleton, pair, and `|C₀| ≥ 3` finite terms. -/
theorem thetaOf_eq {d : ℕ} (hd : 1 ≤ d) {p : ℝ} {μ : Measure (Config d)}
    (hμ : BernoulliLaw d p μ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    thetaOf d μ = thetaApprox d p - (μ (LargeFiniteEvent d)).toReal := by
  have hprob := hμ.prob
  have hd1 := disjoint_inf_singleton d
  have hd2 : Disjoint (InfClusterEvent d ∪ SingletonEvent d) (PairEvent d) :=
    Disjoint.union_left (disjoint_inf_pair d) (disjoint_singleton_pair d)
  have hd3 : Disjoint (InfClusterEvent d ∪ SingletonEvent d ∪ PairEvent d) (LargeFiniteEvent d) :=
    Disjoint.union_left (Disjoint.union_left (disjoint_inf_large d) (disjoint_singleton_large d))
      (disjoint_pair_large d)
  have hsum : μ (InfClusterEvent d) + μ (SingletonEvent d) + μ (PairEvent d) +
      μ (LargeFiniteEvent d) = 1 := by
    rw [← measure_union hd1 (measurableSet_singletonEvent d),
      ← measure_union hd2 (measurableSet_pairEvent d),
      ← measure_union hd3 (measurableSet_largeFiniteEvent d),
      four_events_cover, measure_univ]
  have hreal := congrArg ENNReal.toReal hsum
  have hne : ∀ s : Set (Config d), μ s ≠ ⊤ := fun s => measure_ne_top μ s
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hne _, hne _⟩, hne _⟩)
      (hne _),
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hne _, hne _⟩) (hne _),
    ENNReal.toReal_add (hne _) (hne _),
    ENNReal.toReal_one, mu_singletonEvent hμ hp1, mu_pairEvent hd hμ hp0 hp1,
    ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr hp1) _),
    ENNReal.toReal_ofReal (by
      have hq0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
      positivity)] at hreal
  unfold thetaOf thetaApprox
  linarith

private lemma bondOpen_eq_cyl {d : ℕ} (e : Bond d) :
    {ω : Config d | ω e = true} = {ω : Config d | ∀ b ∈ ({e} : Finset (Bond d)), ω b = true} := by
  ext ω; simp

private lemma measurableSet_bondOpen {d : ℕ} (e : Bond d) :
    MeasurableSet {ω : Config d | ω e = true} := by
  rw [bondOpen_eq_cyl]
  exact measurableSet_cyl {e} (fun _ => true)

private lemma degZeroR_term_eq_indicator {d : ℕ} (e : Bond d) :
    (fun ω : Config d => if ω e then (1 : ℝ) else 0) =
      Set.indicator {ω : Config d | ω e = true} (fun _ => (1 : ℝ)) := by
  funext ω
  by_cases h : ω e = true <;> simp [Set.indicator, h]

private lemma integrable_degZeroR {d : ℕ} (μ : Measure (Config d)) [IsProbabilityMeasure μ] :
    Integrable (degZeroR (d := d)) μ := by
  unfold degZeroR
  refine integrable_finsetSum _ fun e _ => ?_
  rw [degZeroR_term_eq_indicator]
  exact (integrable_const (1 : ℝ)).indicator (measurableSet_bondOpen e)

private lemma degZeroR_bounds {d : ℕ} (ω : Config d) :
    0 ≤ degZeroR ω ∧ degZeroR ω ≤ 2 * (d : ℝ) := by
  unfold degZeroR
  constructor
  · exact Finset.sum_nonneg fun e _ => by split <;> norm_num
  · calc
      _ ≤ ∑ _e ∈ incidentBonds (0 : Site d), (1 : ℝ) :=
        Finset.sum_le_sum fun e _ => by split <;> norm_num
      _ = ((incidentBonds (0 : Site d)).card : ℝ) := by simp
      _ = 2 * (d : ℝ) := by rw [card_incidentBonds]; push_cast; ring

/-- Expected degree of the origin: `𝔼[deg(0)] = 2 d p`. -/
theorem integral_degZeroR {d : ℕ} {p : ℝ} {μ : Measure (Config d)}
    (hμ : BernoulliLaw d p μ) (hp0 : 0 ≤ p) :
    ∫ ω, degZeroR ω ∂μ = 2 * (d : ℝ) * p := by
  have hprob := hμ.prob
  unfold degZeroR
  rw [integral_finsetSum]
  · have hterm : ∀ e ∈ incidentBonds (0 : Site d),
        ∫ ω, (if ω e then (1 : ℝ) else 0) ∂μ = p := by
      intro e _
      rw [degZeroR_term_eq_indicator, integral_indicator (measurableSet_bondOpen e),
        setIntegral_const, smul_eq_mul, mul_one]
      change (μ {ω : Config d | ω e = true}).toReal = p
      rw [bondOpen_eq_cyl, hμ.cyl]
      simp [ENNReal.toReal_ofReal hp0]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_incidentBonds, nsmul_eq_mul]
    push_cast
    ring
  · intro e _
    rw [degZeroR_term_eq_indicator]
    exact (integrable_const (1 : ℝ)).indicator (measurableSet_bondOpen e)

/-- Exact decomposition of `θ(p) * m(p)` and bound on the `|C₀| ≥ 3` finite remainder. -/
theorem thetaMulMOf_eq {d : ℕ} (hd : 1 ≤ d) {p : ℝ} {μ : Measure (Config d)}
    (hμ : BernoulliLaw d p μ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    thetaMulMOf d μ =
      thetaMApprox d p - (1 / 2 : ℝ) * ∫ ω in LargeFiniteEvent d, degZeroR ω ∂μ ∧
    0 ≤ (1 / 2 : ℝ) * ∫ ω in LargeFiniteEvent d, degZeroR ω ∂μ ∧
    (1 / 2 : ℝ) * ∫ ω in LargeFiniteEvent d, degZeroR ω ∂μ ≤
      (d : ℝ) * (μ (LargeFiniteEvent d)).toReal := by
  have hprob := hμ.prob
  have hint := integrable_degZeroR (d := d) μ
  have hd1 := disjoint_inf_singleton d
  have hd2 : Disjoint (InfClusterEvent d ∪ SingletonEvent d) (PairEvent d) :=
    Disjoint.union_left (disjoint_inf_pair d) (disjoint_singleton_pair d)
  have hd3 : Disjoint (InfClusterEvent d ∪ SingletonEvent d ∪ PairEvent d) (LargeFiniteEvent d) :=
    Disjoint.union_left (Disjoint.union_left (disjoint_inf_large d) (disjoint_singleton_large d))
      (disjoint_pair_large d)
  have hsplit : ∫ ω, degZeroR ω ∂μ =
      (∫ ω in InfClusterEvent d, degZeroR ω ∂μ) +
      (∫ ω in SingletonEvent d, degZeroR ω ∂μ) +
      (∫ ω in PairEvent d, degZeroR ω ∂μ) +
      (∫ ω in LargeFiniteEvent d, degZeroR ω ∂μ) := by
    rw [← setIntegral_univ, ← four_events_cover,
      setIntegral_union hd3 (measurableSet_largeFiniteEvent d) hint.integrableOn hint.integrableOn,
      setIntegral_union hd2 (measurableSet_pairEvent d) hint.integrableOn hint.integrableOn,
      setIntegral_union hd1 (measurableSet_singletonEvent d) hint.integrableOn hint.integrableOn]
  have hsing : ∫ ω in SingletonEvent d, degZeroR ω ∂μ = 0 := by
    have heq : Set.EqOn (degZeroR (d := d)) (fun _ => (0 : ℝ)) (SingletonEvent d) := by
      intro ω hω
      rw [singletonEvent_eq_all_closed] at hω
      unfold degZeroR
      exact Finset.sum_eq_zero fun e he => by simp [hω e he]
    rw [setIntegral_congr_fun (measurableSet_singletonEvent d) heq, integral_zero]
  have hpair : ∫ ω in PairEvent d, degZeroR ω ∂μ =
      2 * (d : ℝ) * p * (1 - p) ^ (4 * d - 2) := by
    have heq : Set.EqOn (degZeroR (d := d)) (fun _ => (1 : ℝ)) (PairEvent d) := by
      intro ω hω
      rcases Set.mem_iUnion.mp hω with ⟨s, hs⟩
      rw [pairAt_eq_cyl] at hs
      unfold degZeroR
      rw [Finset.sum_eq_single (stepBond 0 s)]
      · simp [hs.1]
      · intro e he hne
        have hmem : e ∈ pairBoundary s :=
          Finset.mem_erase.mpr ⟨hne, Finset.mem_union_left _ he⟩
        simp [hs.2 e hmem]
      · intro hnot
        exact absurd (stepBond_mem_incidentBonds 0 s) hnot
    rw [setIntegral_congr_fun (measurableSet_pairEvent d) heq, setIntegral_const,
      smul_eq_mul, mul_one]
    change (μ (PairEvent d)).toReal = _
    rw [mu_pairEvent hd hμ hp0 hp1, ENNReal.toReal_ofReal (by
      have hq0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
      positivity)]
  have hnn : 0 ≤ ∫ ω in LargeFiniteEvent d, degZeroR ω ∂μ :=
    setIntegral_nonneg (measurableSet_largeFiniteEvent d) (fun ω _ => (degZeroR_bounds ω).1)
  have hup : ∫ ω in LargeFiniteEvent d, degZeroR ω ∂μ ≤
      (μ (LargeFiniteEvent d)).toReal * (2 * (d : ℝ)) := by
    calc
      ∫ ω in LargeFiniteEvent d, degZeroR ω ∂μ
        ≤ ∫ _ in LargeFiniteEvent d, (2 * (d : ℝ)) ∂μ :=
          setIntegral_mono_on hint.integrableOn (integrable_const _).integrableOn
            (measurableSet_largeFiniteEvent d) (fun ω _ => (degZeroR_bounds ω).2)
      _ = (μ (LargeFiniteEvent d)).toReal * (2 * (d : ℝ)) := by
          rw [setIntegral_const, smul_eq_mul]; rfl
  have htot := integral_degZeroR hμ hp0
  unfold thetaMulMOf thetaMApprox
  refine ⟨by linarith, by linarith, by linarith⟩

end BernoulliModel

end Sandpile.ClusterExpansion

end

end Papers.sandpile_density
