module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Lü and Yu Wang, "From Continuous to
   Fully Discrete Carleman Estimates: A Transfer Principle for Parabolic Schemes",
   arXiv:2610.02983v2, https://arxiv.org/abs/2610.02983v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Copyright (c) 2026 Yu Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yu Wang
-/

public import Papers.arxiv_2610_02983.Spatial.StretchedNodalNorm
public import Papers.arxiv_2610_02983.Spatial.Observation
import Mathlib.Topology.MetricSpace.Thickening

/-! The actual regional observation on a stretched tensor grid. -/
public noncomputable section

open MeasureTheory Finset Set
namespace Papers.arxiv_2610_02983.StretchedCartesian
variable {d : ℕ}

namespace TensorGrid
variable (G : TensorGrid d)
attribute [local instance] Classical.propDecidable

/-- The physical interior nodes which lie in the observation region. -/
abbrev ObservedIndex (ω : Set (SpatialCoordinates d)) :=
  {i : CartesianInteriorIndex G.count // G.node (cartesianInteriorLatticeIndex G.count i) ∈ ω}

/-- Restriction of the state to the observed nodes. -/
@[expose] def observe (ω : Set (SpatialCoordinates d)) :
    (CartesianInteriorIndex G.count → ℝ) →ₗ[ℝ] (G.ObservedIndex ω → ℝ) where
  toFun f i := f i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The corresponding zero extension of a regional control. -/
@[expose] def extendControl (ω : Set (SpatialCoordinates d)) :
    (G.ObservedIndex ω → ℝ) →ₗ[ℝ] (CartesianInteriorIndex G.count → ℝ) := by
  classical
  exact {
    toFun := fun v i => if hi : G.node (cartesianInteriorLatticeIndex G.count i) ∈ ω
      then v ⟨i,hi⟩ else 0
    map_add' := by
      intro f g
      funext i
      by_cases hi : G.node (cartesianInteriorLatticeIndex G.count i) ∈ ω <;> simp [hi]
    map_smul' := by
      intro c f
      funext i
      by_cases hi : G.node (cartesianInteriorLatticeIndex G.count i) ∈ ω <;> simp [hi] }

/-- The physical observation norm with restricted diagonal dual-cell masses. -/
@[expose] def observedNorm (ω : Set (SpatialCoordinates d)) (w : SpatialCoordinates d → ℝ)
    (v : G.ObservedIndex ω → ℝ) : ℝ := by
  classical
  exact Real.sqrt (∑ i : G.ObservedIndex ω, G.mass (cartesianInteriorLatticeIndex G.count i.val) *
    (w (G.node (cartesianInteriorLatticeIndex G.count i.val)) * v i)^2)

/-- Zero extension and physical nodal restriction are adjoints in the prescribed masses. -/
theorem extendControl_pairing (ω : Set (SpatialCoordinates d)) (v : G.ObservedIndex ω → ℝ)
    (f : CartesianInteriorIndex G.count → ℝ) :
    (∑ i, G.mass (cartesianInteriorLatticeIndex G.count i) * G.extendControl ω v i * f i) =
      ∑ j : G.ObservedIndex ω, G.mass (cartesianInteriorLatticeIndex G.count j.val) *
        v j * G.observe ω f j := by
  classical
  let s := Finset.univ.filter (fun i : CartesianInteriorIndex G.count =>
    G.node (cartesianInteriorLatticeIndex G.count i) ∈ ω)
  let g (i : CartesianInteriorIndex G.count) :=
    G.mass (cartesianInteriorLatticeIndex G.count i) * G.extendControl ω v i * f i
  change (∑ i, g i) = _
  calc
    _ = ∑ i ∈ s, g i := by
      symm
      apply sum_subset (filter_subset _ _)
      intro i _ hn
      have hi : G.node (cartesianInteriorLatticeIndex G.count i) ∉ ω := by simpa [s] using hn
      simp [g, extendControl, hi]
    _ = ∑ i : G.ObservedIndex ω, g i.val := sum_subtype s (by simp [s]) _
    _ = _ := sum_congr rfl fun i _ => by simp [g, extendControl, observe, i.property]

/-- Zero extension preserves exactly the weighted norm of the regional control. -/
theorem nodalNorm_extendControl (ω : Set (SpatialCoordinates d)) (w : SpatialCoordinates d → ℝ)
    (v : G.ObservedIndex ω → ℝ) :
    G.nodalNorm w (G.extendControl ω v) = G.observedNorm ω w v := by
  classical
  let s := Finset.univ.filter (fun i : CartesianInteriorIndex G.count =>
    G.node (cartesianInteriorLatticeIndex G.count i) ∈ ω)
  let g (i : CartesianInteriorIndex G.count) := G.mass (cartesianInteriorLatticeIndex G.count i) *
    (w (G.node (cartesianInteriorLatticeIndex G.count i)) * G.extendControl ω v i)^2
  apply congrArg Real.sqrt
  change (∑ i, g i) = _
  calc
    _ = ∑ i ∈ s, g i := by
      symm
      apply sum_subset (filter_subset _ _)
      intro i _ hn
      have hi : G.node (cartesianInteriorLatticeIndex G.count i) ∉ ω := by simpa [s] using hn
      simp [g, extendControl, hi]
    _ = ∑ i : G.ObservedIndex ω, g i.val := sum_subtype s (by simp [s]) _
    _ = _ := sum_congr rfl fun i _ => by simp [g, extendControl, i.property]

private theorem same_cell_values (ω : Set (SpatialCoordinates d))
    (f : CartesianInteriorIndex G.count → ℝ)
    (b : ∀ j, Fin (G.count j)) (p : Equiv.Perm (Fin d)) (k : Fin (d + 1))
    (hv : (G.cell b p).points k ∈ ω) :
    G.cellValues (G.extendControl ω (G.observe ω f)) b p k = G.cellValues f b p k := by
  classical
  rw [G.cell_vertex] at hv
  unfold cellValues nodalValue
  apply sum_congr rfl
  intro i _
  split_ifs with hi
  · have hn : G.node (cartesianInteriorLatticeIndex G.count i) ∈ ω := hi ▸ hv
    simp [extendControl, observe, hn]
  · rfl

private theorem cutoff_reconstruction_eq (ω₀ ω : Set (SpatialCoordinates d))
    (hω₀ : MeasurableSet ω₀)
    (hnear : ∀ (l : CartesianCellIndex G.count), ∀ x ∈ G.partition.cell l, x ∈ ω₀ →
      ∀ k, (G.partition.simplex l).points k ∈ ω) (f : CartesianInteriorIndex G.count → ℝ) :
    (BoundedMultiplier.cutoff ω₀ hω₀).map (G.reconstruction f) =
      (BoundedMultiplier.cutoff ω₀ hω₀).map
        (G.reconstruction (G.extendControl ω (G.observe ω f))) := by
  let g := G.extendControl ω (G.observe ω f)
  let μ := volume.restrict G.domain
  let C : BoundedMultiplier μ := BoundedMultiplier.cutoff ω₀ hω₀
  have rep (z : CartesianInteriorIndex G.count → ℝ) :
      G.reconstruction z =ᵐ[μ] G.partition.nodalFunction (G.pointValues z) :=
    G.partition.nodalLp_ae (openCoordinateBox_isOpen _ _).measurableSet G.partition_faceMatching _
  apply Lp.ext
  filter_upwards [C.map_ae (G.reconstruction f), C.map_ae (G.reconstruction g),
    rep f, rep g, G.partition.ae_partition (openCoordinateBox_isOpen _ _).measurableSet]
    with x hf hg hfv hgv hp
  change C.map (G.reconstruction f) x = C.map (G.reconstruction g) x
  rw [hf,hg,hfv,hgv]
  by_cases hx : x ∈ ω₀
  · obtain ⟨⟨b,p⟩,hc,_⟩ := hp
    congr 1
    rw [G.partition.nodalFunction_on_cell G.partition_faceMatching _ (b,p) hc,
      G.partition.nodalFunction_on_cell G.partition_faceMatching _ (b,p) hc]
    change simplexNodalInterpolant (G.cell b p)
      (fun k => G.pointValues f ((G.cell b p).points k)) x =
      simplexNodalInterpolant (G.cell b p) (fun k => G.pointValues g ((G.cell b p).points k)) x
    simp only [G.pointValues_at_vertex]
    exact congrArg (fun z => simplexNodalInterpolant (G.cell b p) z x)
      (funext fun k => (G.same_cell_values ω f b p k (hnear _ x hc hx k)).symm)
  · simp [C, BoundedMultiplier.cutoff, hx]

end TensorGrid

namespace ChartFamily
variable (F : ChartFamily d)

/-- On sufficiently fine physical grids the observation on the inner region is controlled
by the weighted norm of the genuine restricted nodal state. -/
theorem physical_observation {L : ℝ} (hL : 0 ≤ L) (ω₀ ω : Set (SpatialCoordinates d))
    (hω₀ : MeasurableSet ω₀) (hcompact : IsCompact (closure ω₀)) (hω : IsOpen ω)
    (hinc : closure ω₀ ⊆ ω) :
    ∃ h₀ > (0:ℝ), ∃ C > (0:ℝ), ∀ (N : Fin d → ℕ) (h : ℝ), 0 < h → h ≤ h₀ →
      (∀ j (k : Fin (N j)), step (F.coord j) (N j) k.val ≤ h) →
      let G := F.grid N
      ∀ (ρ : SpatialProfile (volume.restrict G.domain)),
      (∀ x ∈ closure G.domain, ∀ y ∈ closure G.domain, |ρ.value x-ρ.value y| ≤ L*dist x y) →
      ∀ (w : TimeWeight) (τ t η : ℝ), |η| = 1 → h*w.q t ≤ 1 →
      let σ := (ρ.scaled η).multiplier w τ t
      ∀ f : CartesianInteriorIndex N → ℝ,
        σ.observation ω₀ hω₀ (G.reconstruction f) ≤
          C * G.observedNorm ω σ.value (G.observe ω f) := by
  obtain ⟨r,hr,hbuffer⟩ := hcompact.exists_cthickening_subset_open hω hinc
  obtain ⟨C,hC,HC⟩ := F.physical_mass_comparison hL
  refine ⟨r/(d+1:ℝ), by positivity, C, zero_lt_one.trans_le hC, ?_⟩
  intro N h hh hsmall hmesh G ρ hρ w τ t η hη hm σ f
  let g := G.extendControl ω (G.observe ω f)
  have hnear (l : CartesianCellIndex G.count) (x : SpatialCoordinates d)
      (hc : x ∈ G.partition.cell l) (hx : x ∈ ω₀) (k : Fin (d+1)) :
      (G.partition.simplex l).points k ∈ ω := by
    obtain ⟨b,p⟩ := l
    have hmax (j : Fin d) : G.width j (G.cellIndex b j) ≤ h := by
      rw [F.width_nat]
      exact hmesh j (b j)
    have hv : (G.cell b p).points k ∈ simplicialCell (G.cell b p).points :=
      subset_convexHull ℝ _ (mem_range_self k)
    have hd := cartesianKuhnSimplex_dist_le (fun j => G.coord j (G.cellIndex b j))
      (fun j => G.width j (G.cellIndex b j)) (G.width_cell_pos b) 0 p.symm h hh hmax hv hc
    apply hbuffer
    apply Metric.mem_cthickening_of_dist_le _ x r _ (subset_closure hx)
    have hs := (le_div_iff₀ (by positivity : (0:ℝ)<d+1)).mp hsmall
    change dist ((G.cell b p).points k) x ≤ r
    exact hd.trans (by linarith)
  have he := congrArg (σ.seminorm (E := ℝ)) (G.cutoff_reconstruction_eq ω₀ ω hω₀ hnear f)
  calc
    _ = σ.observation ω₀ hω₀ (G.reconstruction g) := he
    _ ≤ σ.seminorm (G.reconstruction g) := σ.observation_le _ _ _
    _ ≤ C * G.nodalNorm σ.value g := (HC N h hh hmesh ρ hρ w τ t η hη hm g).2
    _ = _ := congrArg (C*·) (G.nodalNorm_extendControl ω σ.value (G.observe ω f))

end ChartFamily
end Papers.arxiv_2610_02983.StretchedCartesian
