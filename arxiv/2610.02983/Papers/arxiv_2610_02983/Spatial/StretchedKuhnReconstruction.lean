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

public import Papers.arxiv_2610_02983.Geometry.StretchedKuhnPartition
public import Papers.arxiv_2610_02983.Spatial.StretchedStiffnessDefect
public import Papers.arxiv_2610_02983.Spatial.CartesianKuhnCellStiffness

/-! Continuous Dirichlet reconstruction and its actual global weak gradient on the
physical stretched mesh. -/
public noncomputable section

open MeasureTheory Finset Set
namespace Papers.arxiv_2610_02983.StretchedCartesian.TensorGrid
variable {d : ℕ} (G : TensorGrid d)

private theorem index_bounds (b : ∀ j, Fin (G.count j)) (p : Equiv.Perm (Fin d))
    (k : Fin (d + 1)) (j : Fin d) :
    0 ≤ kuhnVertexIndex (G.cellIndex b) p.symm k j ∧
      kuhnVertexIndex (G.cellIndex b) p.symm k j ≤ G.count j := by
  have hi := (b j).isLt
  simp only [kuhnVertexIndex, cellIndex]
  split_ifs <;> omega

private theorem interior_bounds (i : CartesianInteriorIndex G.count) (j : Fin d) :
    0 < cartesianInteriorLatticeIndex G.count i j ∧
      cartesianInteriorLatticeIndex G.count i j < G.count j := by
  have hi := (i j).isLt
  simp only [cartesianInteriorLatticeIndex]
  omega

private theorem node_injective_on_box {a b : Fin d → ℤ}
    (ha : ∀ j, 0 ≤ a j ∧ a j ≤ G.count j) (hb : ∀ j, 0 ≤ b j ∧ b j ≤ G.count j)
    (he : G.node a = G.node b) : a = b := by
  funext j
  let A : Fin (G.count j + 1) := ⟨(a j).toNat, by have := ha j; omega⟩
  let B : Fin (G.count j + 1) := ⟨(b j).toNat, by have := hb j; omega⟩
  have hco := congrArg (fun x : SpatialCoordinates d => x j) he
  change G.coord j (a j) = G.coord j (b j) at hco
  have hp : A = B := (G.coord_strictMono j).injective (by
    simpa only [A, B, Int.toNat_of_nonneg (ha j).1, Int.toNat_of_nonneg (hb j).1] using hco)
  have hh := congrArg Fin.val hp
  dsimp [A, B] at hh
  have := ha j
  have := hb j
  omega

private theorem interior_node_mem (i : CartesianInteriorIndex G.count) :
    G.node (cartesianInteriorLatticeIndex G.count i) ∈ G.domain := by
  intro j
  let n : Fin (G.count j+1) := ⟨(i j).val+1, by have := (i j).isLt; omega⟩
  have ha := G.coord_strictMono j (a := 0) (b := n) (by
    change 0 < (i j).val+1
    omega)
  have hb := G.coord_strictMono j (a := n) (b := Fin.last _) (by
    change (i j).val+1 < G.count j
    have := (i j).isLt
    omega)
  change G.coord j 0 < G.coord j ((i j).val+1) ∧ G.coord j ((i j).val+1) < G.coord j (G.count j)
  simpa [n] using And.intro ha hb

/-- Values on the genuine physical vertices; all boundary values vanish. -/
@[expose] def pointValues (f : CartesianInteriorIndex G.count → ℝ) (x : SpatialCoordinates d) : ℝ :=
  ∑ i : CartesianInteriorIndex G.count, if G.node (cartesianInteriorLatticeIndex G.count i) = x
    then f i else 0

theorem pointValues_at_vertex (f : CartesianInteriorIndex G.count → ℝ)
    (b : ∀ j, Fin (G.count j)) (p : Equiv.Perm (Fin d)) (k : Fin (d + 1)) :
    G.pointValues f ((G.cell b p).points k) = G.cellValues f b p k := by
  rw [G.cell_vertex]
  apply sum_congr rfl
  intro i _
  have hi (j : Fin d) := G.interior_bounds i j
  have he : G.node (cartesianInteriorLatticeIndex G.count i) =
      G.node (kuhnVertexIndex (G.cellIndex b) p.symm k) ↔
      cartesianInteriorLatticeIndex G.count i = kuhnVertexIndex (G.cellIndex b) p.symm k :=
    ⟨G.node_injective_on_box (fun j => ⟨(hi j).1.le, (hi j).2.le⟩) (G.index_bounds b p k),
      congrArg G.node⟩
  simp only [he]

theorem pointValues_zero_boundary (f : CartesianInteriorIndex G.count → ℝ)
    {x : SpatialCoordinates d} (hx : x ∈ frontier G.domain) : G.pointValues f x = 0 := by
  apply sum_eq_zero
  intro i _
  apply ite_eq_right
  rintro rfl
  exact hx.2 ((openCoordinateBox_isOpen _ _).interior_eq.symm ▸ G.interior_node_mem i)

instance : IsFiniteMeasure (volume.restrict G.domain) :=
  openCoordinateBox_finite _ _

/-- The physical continuous P1 function viewed in the domain's L² space. -/
@[expose] def reconstruction (f : CartesianInteriorIndex G.count → ℝ) :
    Lp ℝ 2 (volume.restrict G.domain) :=
  G.partition.nodalLp (openCoordinateBox_isOpen _ _).measurableSet
    G.partition_faceMatching (G.pointValues f)

theorem reconstruction_mem_dirichlet (f : CartesianInteriorIndex G.count → ℝ) :
    G.reconstruction f ∈ dirichletSubspace G.domain := by
  apply G.partition.nodalLp_mem_dirichletSubspace (openCoordinateBox_isOpen _ _)
    (openCoordinateBox_convex _ _) G.partition_faceMatching G.partition_boundaryFitted
  exact fun _ _ hx => G.pointValues_zero_boundary f hx

/-- The actual first Sobolev jet with these Dirichlet values. -/
@[expose] def reconstructionJet (f : CartesianInteriorIndex G.count → ℝ) :
    WeakSobolevJet d 1 (volume.restrict G.domain) G.domain :=
  (G.reconstruction_mem_dirichlet f).choose

theorem reconstructionJet_value (f : CartesianInteriorIndex G.count → ℝ) :
    WeakSobolevJet.value (G.reconstructionJet f) = G.reconstruction f :=
  (G.reconstruction_mem_dirichlet f).choose_spec.2

theorem reconstructionJet_gradient (f : CartesianInteriorIndex G.count → ℝ)
    (b : ∀ j, Fin (G.count j)) (p : Equiv.Perm (Fin d)) :
    WeakSobolevJet.field 1 (G.reconstructionJet f) =ᵐ[volume.restrict
        (simplicialCell (G.cell b p).points)]
      (fun x => derivativeOneFiber (fderiv ℝ (simplexNodalInterpolant (G.cell b p)
        (G.cellValues f b p)) x)) := by
  apply G.partition.gradient_on_cell (openCoordinateBox_isOpen _ _)
    (openCoordinateBox_convex _ _) (G.reconstructionJet f) (b,p)
    (simplexNodalInterpolant (G.cell b p) (G.cellValues f b p))
  rw [G.reconstructionJet_value]
  filter_upwards [G.partition.nodalLp_ae (openCoordinateBox_isOpen _ _).measurableSet
    G.partition_faceMatching (G.pointValues f)] with x hx
  intro hi
  change G.reconstruction f x = G.partition.nodalFunction (G.pointValues f) x at hx
  rw [hx, G.partition.nodalFunction_on_cell G.partition_faceMatching _ (b,p) hi]
  change simplexNodalInterpolant (G.cell b p)
    (fun k => G.pointValues f ((G.cell b p).points k)) x = _
  simp only [G.pointValues_at_vertex]

/-- The physical global weak gradient pairing equals the finite cellwise pairing exactly. -/
theorem reconstruction_gradient_pairing (f g : CartesianInteriorIndex G.count → ℝ) :
    weakGradientPairing (G.reconstructionJet f) (G.reconstructionJet g) =
      ∑ b : ∀ j, Fin (G.count j), ∑ p : Equiv.Perm (Fin d),
        inner ℝ (simplexNodalGradientLp (G.cell b p) (G.cellValues f b p))
          (simplexNodalGradientLp (G.cell b p) (G.cellValues g b p)) := by
  rw [weakGradientPairing_apply, L2.inner_def,
    G.partition.integral_eq_sum_cells (openCoordinateBox_isOpen _ _) (openCoordinateBox_convex _ _)
      _ (L2.integrable_inner _ _), Fintype.sum_prod_type]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro p _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [G.reconstructionJet_gradient f b p, G.reconstructionJet_gradient g b p,
    simplexNodalGradientLp_ae (G.cell b p) (G.cellValues f b p),
    simplexNodalGradientLp_ae (G.cell b p) (G.cellValues g b p)] with x hf hg hF hG
  rw [hf, hg, hF, hG]


theorem reconstruction_injective : Function.Injective G.reconstruction := by
  intro f g he
  let P (u : CartesianInteriorIndex G.count → ℝ) := G.partition.nodalFunction (G.pointValues u)
  have hae (u : CartesianInteriorIndex G.count → ℝ) :
      G.reconstruction u =ᵐ[volume.restrict G.domain] P u :=
    G.partition.nodalLp_ae (openCoordinateBox_isOpen _ _).measurableSet
      G.partition_faceMatching (G.pointValues u)
  have hcont (u : CartesianInteriorIndex G.count → ℝ) : ContinuousOn (P u) G.domain :=
    (G.partition.nodalFunction_continuousOn G.partition_faceMatching (G.pointValues u)).mono
      subset_closure
  have hopen : IsOpen G.domain := openCoordinateBox_isOpen _ _
  have hfg := Measure.eqOn_of_ae_eq ((hae f).symm.trans (he ▸ hae g)) (hcont f) (hcont g)
    (by rw [hopen.interior_eq]; exact subset_closure)
  funext i
  let b := cartesianInteriorToBox G.count i
  let p := Equiv.refl (Fin d)
  have hidx : kuhnVertexIndex (G.cellIndex b) p.symm 0 =
      cartesianInteriorLatticeIndex G.count i := by
    funext j
    simp [b, kuhnVertexIndex, cellIndex, cartesianInteriorToBox, cartesianInteriorLatticeIndex]
  have hvertex : (G.cell b p).points 0 = G.node (cartesianInteriorLatticeIndex G.count i) := by
    rw [G.cell_vertex, hidx]
  have hv (u : CartesianInteriorIndex G.count → ℝ) : P u ((G.cell b p).points 0) = u i := by
    have hp := G.partition.nodalFunction_vertex G.partition_faceMatching (G.pointValues u) (b,p) 0
    change P u ((G.cell b p).points 0) = G.pointValues u ((G.cell b p).points 0) at hp
    rw [hp, G.pointValues_at_vertex, cellValues, hidx, G.nodalValue_at_node]
  have h := hfg (hvertex.symm ▸ G.interior_node_mem i)
  exact (hv f).symm.trans (h.trans (hv g))

/-- The domain form of the original Dirichlet Laplacian is this global weak pairing. -/
theorem reconstruction_scalarForm (hd : 0 < d) (f g : CartesianInteriorIndex G.count → ℝ) :
    (boundedDirichletOriginalForm (openCoordinateBox_isOpen _ _) hd
      (openCoordinateBox_isBounded _ _)).scalarForm
      ⟨G.reconstruction f, G.reconstruction_mem_dirichlet f⟩
      ⟨G.reconstruction g, G.reconstruction_mem_dirichlet g⟩ =
    weakGradientPairing (G.reconstructionJet f) (G.reconstructionJet g) :=
  dirichlet_scalarForm_eq (openCoordinateBox_isOpen _ _) hd (openCoordinateBox_isBounded _ _)
    _ _ _ _ (G.reconstructionJet_value f) (G.reconstructionJet_value g)

end Papers.arxiv_2610_02983.StretchedCartesian.TensorGrid
