module

/-
Copyright (c) 2026 Ahmed Bou-Rabee, Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ahmed Bou-Rabee, Samuil Petkov
-/

/- Source paper attribution (adapted work):
Foundational lattice, bond percolation, ergodicity, and Abelian sandpile definitions
and lemmas adapted from Ahmed Bou-Rabee, "The sandpile on the supercritical percolation
cluster" (Apache-2.0),
https://github.com/nitromannitol/Sandpile-Percolation-Ball/tree/bdd562e88db5bf18f57a774aa02834962936cec7,
for the standalone formalization of Samuil Petkov, "Explicit Density Bounds for a
Single-Source Sandpile on the Infinite Percolation Cluster",
Hexagon 2612.02621v1 (2026), https://hexagonmath.org/2612.02621v1, CC BY 4.0.
-/

public import Papers.sandpile_density.Foundations.PercolationBasic

/-!
# Local events and translation invariance of bond percolation

An event is local when it is determined by the states of the bonds of a finite set, and local
events are measurable. Whether a cube is pre-good depends only on the bonds inside the cube,
and whether it is good depends only on the bonds inside the cube with the same center and three
times the size. By the estimate of Dario and Gu on good cubes and the Borel–Cantelli lemma,
almost surely all large cubes of a fixed center are good.

The shift `shiftConfig v` along `v ∈ ℤ^d` preserves the percolation measure, and
`x ∈ C∞(shiftConfig v ω) ↔ x + v ∈ C∞(ω)`. Hence `ℙ_p(x ∈ C∞) = θ(p)` for every site `x`.
-/

namespace Papers.sandpile_density

@[expose] public section

open MeasureTheory ProbabilityTheory Filter

namespace SandpileBall

variable {d : ℕ}

instance isProbabilityMeasure_percolation (p : unitInterval) :
    IsProbabilityMeasure (percolation d p) := by
  unfold percolation
  infer_instance

/-! ### Local events -/

/-- An event determined by the states of the bonds of a finite set `S` is measurable. -/
theorem measurableSet_of_local {A : Set (Config d)} {S : Set (Bond d)} (hS : S.Finite)
    (hA : ∀ ω ω' : Config d, (∀ b ∈ S, ω b = ω' b) → (ω ∈ A ↔ ω' ∈ A)) :
    MeasurableSet A := by
  have hA' : A = hS.toFinset.restrict ⁻¹' (hS.toFinset.restrict '' A) := by
    refine Set.Subset.antisymm (Set.subset_preimage_image _ _) ?_
    rintro ω ⟨ω', hω', heq⟩
    refine (hA ω' ω fun b hb => ?_).1 hω'
    simpa using congrFun heq ⟨b, hS.mem_toFinset.2 hb⟩
  rw [hA']
  exact Finset.measurable_restrict _ (Set.toFinite _).measurableSet

lemma latticeCube_eq_pi (z : Site d) (N : ℕ) :
    latticeCube z N = Set.univ.pi fun i => Set.Icc (z i - N) (z i + N) := by
  ext x
  simp only [latticeCube, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc,
    abs_le]
  exact forall_congr' fun i => by constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

lemma finite_latticeCube (z : Site d) (N : ℕ) : (latticeCube z N).Finite := by
  rw [latticeCube_eq_pi]
  exact Set.Finite.pi fun i => Set.finite_Icc _ _

lemma center_mem_latticeCube (z : Site d) (N : ℕ) : z ∈ latticeCube z N := fun i => by simp

lemma latticeCube_mono {z : Site d} {N N' : ℕ} (h : N ≤ N') :
    latticeCube z N ⊆ latticeCube z N' :=
  fun _ hx i => (hx i).trans (by exact_mod_cast h)

/-- A cube of size `N' ≤ N` meeting the cube of center `z` and size `N` lies in the cube of
center `z` and size `3N`. -/
lemma latticeCube_subset_of_inter_nonempty {z z' : Site d} {N N' : ℕ} (hN : N' ≤ N)
    (h : (latticeCube z' N' ∩ latticeCube z N).Nonempty) :
    latticeCube z' N' ⊆ latticeCube z (3 * N) := by
  obtain ⟨w, hw', hw⟩ := h
  intro x hx i
  have h₁ := hx i
  have h₂ := hw' i
  have h₃ := hw i
  rw [abs_le] at h₁ h₂ h₃ ⊢
  push_cast
  omega

lemma openGraphIn_le_openGraph (ω : Config d) (Q : Set (Site d)) :
    openGraphIn ω Q ≤ openGraph ω :=
  fun _ _ h => h.1

lemma openGraphIn_mono (ω : Config d) {Q Q' : Set (Site d)} (h : Q ⊆ Q') :
    openGraphIn ω Q ≤ openGraphIn ω Q' :=
  fun _ _ hxy => ⟨hxy.1, h hxy.2.1, h hxy.2.2⟩

/-- The graph `openGraphIn ω Q` only depends on the states of the bonds with lower endpoint
in `Q`. -/
lemma openGraphIn_congr {ω ω' : Config d} {Q : Set (Site d)}
    (h : ∀ x ∈ Q, ∀ i, ω (x, i) = ω' (x, i)) : openGraphIn ω Q = openGraphIn ω' Q := by
  have key : ∀ x ∈ Q, ∀ y ∈ Q, (OpenAdj ω x y ↔ OpenAdj ω' x y) := fun x hx y hy =>
    exists_congr fun i => or_congr (and_congr_right fun _ => by rw [h x hx i])
      (and_congr_right fun _ => by rw [h y hy i])
  ext x y
  exact ⟨fun ⟨hxy, hx, hy⟩ => ⟨(key x hx y hy).1 hxy, hx, hy⟩,
    fun ⟨hxy, hx, hy⟩ => ⟨(key x hx y hy).2 hxy, hx, hy⟩⟩

/-! ### Translation invariance -/

/-- The configuration `ω` shifted by `-v`: the bond `(x, i)` has the state of the bond
`(x + v, i)` of `ω`. -/
def shiftConfig (v : Site d) (ω : Config d) : Config d := fun b => ω (b.1 + v, b.2)

/-- `shiftConfig v` as a measurable equivalence, obtained by reindexing the bonds along
`(x, i) ↦ (x - v, i)`. -/
def shiftConfigEquiv (v : Site d) : Config d ≃ᵐ Config d :=
  MeasurableEquiv.piCongrLeft (fun _ => Bool) ((Equiv.subRight v).prodCongr (Equiv.refl _))

@[simp]
lemma coe_shiftConfigEquiv (v : Site d) : ⇑(shiftConfigEquiv v) = shiftConfig v := by
  funext ω b
  rw [shiftConfigEquiv, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, eq_rec_constant]
  rfl

/-- The shift of configurations preserves bond percolation. -/
theorem measurePreserving_shiftConfig (p : unitInterval) (v : Site d) :
    MeasurePreserving (shiftConfig v) (percolation d p) (percolation d p) := by
  rw [← coe_shiftConfigEquiv]
  exact ⟨(shiftConfigEquiv v).measurable, Measure.infinitePi_map_piCongrLeft
    (fun _ : Bond d => bernoulliMeasure true false p) ((Equiv.subRight v).prodCongr (Equiv.refl _))⟩

lemma openAdj_shiftConfig {v x y : Site d} {ω : Config d} :
    OpenAdj (shiftConfig v ω) x y ↔ OpenAdj ω (x + v) (y + v) := by
  refine exists_congr fun i => ?_
  simp only [shiftConfig, add_right_comm x v (unitVec i), add_right_comm y v (unitVec i),
    add_left_inj]

/-- Translation by `v` is an isomorphism from the open graph of `shiftConfig v ω` onto the open
graph of `ω`. -/
def openGraphShiftIso (v : Site d) (ω : Config d) :
    openGraph (shiftConfig v ω) ≃g openGraph ω where
  toEquiv := Equiv.addRight v
  map_rel_iff' := openAdj_shiftConfig.symm

lemma reachable_shiftConfig {v x y : Site d} {ω : Config d} :
    (openGraph (shiftConfig v ω)).Reachable x y ↔ (openGraph ω).Reachable (x + v) (y + v) :=
  (SimpleGraph.Iso.reachable_iff (φ := openGraphShiftIso v ω)).symm

lemma cluster_shiftConfig (v x : Site d) (ω : Config d) :
    cluster (shiftConfig v ω) x = (· + v) ⁻¹' cluster ω (x + v) := by
  ext y
  exact reachable_shiftConfig

theorem mem_infiniteCluster_shiftConfig {v x : Site d} {ω : Config d} :
    x ∈ infiniteCluster (shiftConfig v ω) ↔ x + v ∈ infiniteCluster ω := by
  change (cluster _ x).Infinite ↔ (cluster ω (x + v)).Infinite
  rw [cluster_shiftConfig]
  exact not_congr ⟨fun h => h.of_preimage (Equiv.addRight v).surjective,
    fun h => h.preimage (add_left_injective v).injOn⟩

/-- `ℙ_p(x ∈ C∞) = θ(p)` for every site `x`. -/
theorem measureReal_mem_infiniteCluster (p : unitInterval) (x : Site d) :
    (percolation d p).real {ω | x ∈ infiniteCluster ω} = percolationProbability d p := by
  have hpre : {ω : Config d | x ∈ infiniteCluster ω} =
      shiftConfigEquiv x ⁻¹' {ω | (0 : Site d) ∈ infiniteCluster ω} := by
    ext ω
    simp [mem_infiniteCluster_shiftConfig]
  have hmp : MeasurePreserving (shiftConfigEquiv x) (percolation d p) (percolation d p) := by
    simpa using measurePreserving_shiftConfig p x
  rw [hpre, percolationProbability, measureReal_def, measureReal_def,
    hmp.measure_preimage_equiv]

/-- The degree of `x` in the shifted configuration `shiftConfig v ω` is the degree of `x + v`
for `ω`. -/
theorem degree_shiftConfig (v : Site d) (ω : Config d) (x : Site d) :
    degree (shiftConfig v ω) x = degree ω (x + v) := by
  unfold degree bondIndicator shiftConfig
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [sub_add_eq_add_sub]

/-- A finite set of vertices lies in a lattice cube of any given center. -/
lemma exists_subset_latticeCube {F : Set (Site d)} (hF : F.Finite) (x : Site d) :
    ∃ N : ℕ, F ⊆ latticeCube x N := by
  obtain ⟨u, hu⟩ := hF.bddAbove
  obtain ⟨l, hl⟩ := hF.bddBelow
  refine ⟨Finset.univ.sup fun i => (u i - x i).toNat ⊔ (x i - l i).toNat, fun y hy i => ?_⟩
  have h₁ : (u i - x i).toNat ⊔ (x i - l i).toNat ≤
      Finset.univ.sup fun i => (u i - x i).toNat ⊔ (x i - l i).toNat :=
    Finset.le_sup (f := fun i => (u i - x i).toNat ⊔ (x i - l i).toNat) (Finset.mem_univ i)
  have h₂ : y i ≤ u i := hu hy i
  have h₃ : l i ≤ y i := hl hy i
  have h₄ := Int.self_le_toNat (u i - x i)
  have h₅ := Int.self_le_toNat (x i - l i)
  have h₆ : (u i - x i).toNat ≤ (u i - x i).toNat ⊔ (x i - l i).toNat := le_sup_left
  have h₇ : (x i - l i).toNat ≤ (u i - x i).toNat ⊔ (x i - l i).toNat := le_sup_right
  rw [abs_le]
  constructor <;> omega

/-- The cluster of `x` is infinite iff for every `N`, an open path in the cube of size `N + 1`
joins `x` to a vertex outside the cube of size `N`. -/
lemma mem_infiniteCluster_iff {ω : Config d} {x : Site d} :
    x ∈ infiniteCluster ω ↔
      ∀ N : ℕ, ∃ y ∉ latticeCube x N, (openGraphIn ω (latticeCube x (N + 1))).Reachable x y := by
  constructor
  · intro hx N
    obtain ⟨u, hu, huQ⟩ := (Set.Infinite.sdiff hx (finite_latticeCube x N)).nonempty
    obtain ⟨w, hwQ, hxw, w', hw'Q, hww'⟩ :=
      exists_exit_of_reachable (center_mem_latticeCube x N) huQ hu
    have hsub := latticeCube_mono (z := x) N.le_succ
    have hw' : w' ∈ latticeCube x (N + 1) := fun i => by
      have h₁ := hwQ i
      have h₂ := hww'.abs_sub_apply_le i
      rw [abs_le] at h₁ h₂ ⊢
      push_cast
      omega
    refine ⟨w', hw'Q, (hxw.mono (openGraphIn_mono ω hsub)).trans ?_⟩
    exact SimpleGraph.Adj.reachable (G := openGraphIn ω (latticeCube x (N + 1)))
      ⟨hww', hsub hwQ, hw'⟩
  · intro h
    by_contra hfin
    obtain ⟨N, hN⟩ := exists_subset_latticeCube (Set.not_infinite.1 hfin) x
    obtain ⟨y, hyN, hy⟩ := h N
    exact hyN (hN (hy.mono (openGraphIn_le_openGraph ω _)))

/-- The event `{x ∈ C∞}` is measurable. -/
theorem measurableSet_mem_infiniteCluster (x : Site d) :
    MeasurableSet {ω : Config d | x ∈ infiniteCluster ω} := by
  have h : {ω : Config d | x ∈ infiniteCluster ω} = ⋂ N : ℕ, {ω | ∃ y ∉ latticeCube x N,
      (openGraphIn ω (latticeCube x (N + 1))).Reachable x y} := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    exact mem_infiniteCluster_iff
  rw [h]
  refine MeasurableSet.iInter fun N => measurableSet_of_local
    ((finite_latticeCube x (N + 1)).prod Set.finite_univ) fun ω ω' hωω' => ?_
  simp only [Set.mem_ofPred_eq]
  rw [openGraphIn_congr fun y hy i => hωω' (y, i) ⟨hy, Set.mem_univ i⟩]

end SandpileBall

end

end Papers.sandpile_density
