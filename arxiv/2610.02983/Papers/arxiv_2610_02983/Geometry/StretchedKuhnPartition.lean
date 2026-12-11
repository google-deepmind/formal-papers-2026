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

public import Papers.arxiv_2610_02983.Spatial.StretchedKuhnAssembly
public import Papers.arxiv_2610_02983.Spatial.CartesianKuhnNodal

/-! Coverage and interior separation of the physical Kuhn mesh on a finite stretched grid. -/
public noncomputable section

open Set
namespace Papers.arxiv_2610_02983.StretchedCartesian.TensorGrid
variable {d : ℕ} (G : TensorGrid d)

/-- The physical open rectangular domain spanned by the finite grid. -/
@[expose] def domain : Set (SpatialCoordinates d) :=
  openCoordinateBox (fun j => G.coord j 0) (fun j => G.coord j (G.count j))

theorem coord_strictMono (j : Fin d) :
    StrictMono (fun i : Fin (G.count j + 1) => G.coord j (i.val : ℤ)) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  simpa only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    using G.increasing j i

private theorem cell_bounds (b : ∀ j, Fin (G.count j)) (p : Equiv.Perm (Fin d))
    {x : SpatialCoordinates d} (hx : x ∈ simplicialCell (G.cell b p).points) (j : Fin d) :
    G.coord j (G.cellIndex b j) ≤ x j ∧ x j ≤ G.coord j (G.cellIndex b j + 1) := by
  have h := cartesianKuhnSimplex_cell_subset_box (fun j => G.coord j (G.cellIndex b j))
    (fun j => G.width j (G.cellIndex b j)) (G.width_cell_pos b) 0 p.symm hx j
  simpa [width] using h

private theorem cell_open_bounds (b : ∀ j, Fin (G.count j)) (p : Equiv.Perm (Fin d))
    {x : SpatialCoordinates d} (hx : x ∈ interior (simplicialCell (G.cell b p).points))
    (j : Fin d) :
    G.coord j (G.cellIndex b j) < x j ∧ x j < G.coord j (G.cellIndex b j + 1) := by
  have h := cartesianKuhnSimplex_interior_box (fun j => G.coord j (G.cellIndex b j))
    (fun j => G.width j (G.cellIndex b j)) (G.width_cell_pos b) 0 p.symm hx j
  simpa [width] using h

theorem cell_inside (i : CartesianCellIndex G.count) :
    simplicialCell (G.cell i.1 i.2).points ⊆ closure G.domain := by
  have h0 (j : Fin d) : G.coord j 0 < G.coord j (G.count j) := by
    apply G.coord_strictMono j (a := 0) (b := Fin.last _)
    change 0 < G.count j
    have := (i.1 j).isLt
    omega
  rw [domain, closure_openCoordinateBox _ _ h0]
  intro x hx j
  have hj := G.cell_bounds i.1 i.2 hx j
  have hm := (G.coord_strictMono j).monotone
  have hlow := hm (show (0 : Fin (G.count j + 1)) ≤ (i.1 j).castSucc from Fin.zero_le _)
  have hhi := hm (Fin.le_last (i.1 j).succ)
  exact ⟨hlow.trans hj.1, hj.2.trans (by simpa using hhi)⟩

private theorem locate (j : Fin d) {x : ℝ} (hx : G.coord j 0 < x)
    (hx' : x < G.coord j (G.count j)) :
    ∃ b : Fin (G.count j), G.coord j b.val ≤ x ∧ x ≤ G.coord j (b.val + 1) := by
  classical
  have hex : ∃ k : ℕ, k ≤ G.count j ∧ x ≤ G.coord j (k : ℤ) := ⟨G.count j, le_rfl, hx'.le⟩
  let n := Nat.find hex
  have hspec : n ≤ G.count j ∧ x ≤ G.coord j (n : ℤ) := Nat.find_spec hex
  have hn : 0 < n := by
    by_contra! hz
    have he : n = 0 := by omega
    have hh := hspec.2
    rw [he, Nat.cast_zero] at hh
    exact hx.not_ge hh
  let b : Fin (G.count j) := ⟨n-1, by omega⟩
  have hpre : ¬ ((n-1) ≤ G.count j ∧ x ≤ G.coord j ((n-1:ℕ) : ℤ)) :=
    Nat.find_min hex (show n-1 < n by omega)
  have hlt : G.coord j (b.val : ℤ) < x := lt_of_not_ge fun h => hpre ⟨by omega, h⟩
  have he : (b.val : ℤ) + 1 = (n : ℤ) := by dsimp [b]; omega
  exact ⟨b, hlt.le, he ▸ hspec.2⟩

theorem cells_cover : G.domain ⊆ ⋃ i : CartesianCellIndex G.count,
    simplicialCell (G.cell i.1 i.2).points := by
  intro x hx
  choose b hb using fun j => G.locate j (hx j).1 (hx j).2
  have hbox : x ∈ closedCoordinateBox
      (fun j => G.coord j (G.cellIndex b j) +
        ((0 : Fin d → ℤ) j : ℝ) * G.width j (G.cellIndex b j))
      (fun j => G.coord j (G.cellIndex b j) + (((0 : Fin d → ℤ) j : ℝ) + 1) *
        G.width j (G.cellIndex b j)) := by
    intro j
    simpa [width] using hb j
  have hc := cartesianKuhnSimplex_cover_box (fun j => G.coord j (G.cellIndex b j))
    (fun j => G.width j (G.cellIndex b j)) (G.width_cell_pos b) 0 hbox
  obtain ⟨p, hp⟩ := mem_iUnion.mp hc
  exact mem_iUnion.mpr ⟨(b, p.symm), hp⟩

theorem interiors_disjoint : Pairwise fun i k : CartesianCellIndex G.count =>
    Disjoint (interior (simplicialCell (G.cell i.1 i.2).points))
      (interior (simplicialCell (G.cell k.1 k.2).points)) := by
  rintro ⟨b,p⟩ ⟨c,q⟩ hne
  apply disjoint_left.mpr
  intro x hx hy
  have hidx : b = c := by
    funext j
    have hleft := G.cell_open_bounds b p hx j
    have hright := G.cell_open_bounds c q hy j
    have hsep {u v : Fin (G.count j)} (hu : u < v) :
        G.coord j ((u.val : ℤ)+1) ≤ G.coord j (v.val : ℤ) := by
      have h := (G.coord_strictMono j).monotone
        (show u.succ ≤ v.castSucc by exact hu)
      simpa only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one] using h
    apply le_antisymm
    · by_contra! h
      exact (hsep h).not_gt (hright.2.trans' hleft.1)
    · by_contra! h
      exact (hsep h).not_gt (hleft.2.trans' hright.1)
  subst c
  have hpq : ((0 : Fin d → ℤ),p.symm) ≠ (0,q.symm) := by
    intro h
    have hsymm := congrArg (fun y : (Fin d → ℤ) × Equiv.Perm (Fin d) => y.2.symm) h
    exact hne (Prod.ext rfl hsymm)
  exact disjoint_left.mp (cartesianKuhnSimplex_interiors_disjoint
    (fun j => G.coord j (G.cellIndex b j)) (fun j => G.width j (G.cellIndex b j))
    (G.width_cell_pos b) hpq) hx hy

/-- The complete finite collection is a genuine partition of the original rectangular domain. -/
@[expose] def partition : SimplicialPartition G.domain (CartesianCellIndex G.count) where
  simplex := fun i => G.cell i.1 i.2
  inside := G.cell_inside
  cover := G.cells_cover
  disjoint := G.interiors_disjoint

theorem partition_boundaryFitted : G.partition.BoundaryFitted := by
  intro i x hx
  apply simplex_mem_convexHull_positive_support _ hx.1
  intro k hk
  refine ⟨mem_range_self k, ?_⟩
  apply simplex_coordinateBox_boundary_support _ _ ?_
    (G.cell i.1 i.2) (G.partition.inside i) hx.1 hx.2 k hk
  intro j
  apply G.coord_strictMono j (a := 0) (b := Fin.last _)
  change 0 < G.count j
  have := (i.1 j).isLt
  omega

/-- Each stretched box has an affine chart from its corresponding integer unit box. -/
@[expose] def boxChart (b : ∀ j, Fin (G.count j)) :
    SpatialCoordinates d ≃ᵃ[ℝ] SpatialCoordinates d :=
  affineChangeEquiv (coordinateDilation (fun j => G.width j (G.cellIndex b j)) (G.width_cell_pos b))
    (WithLp.toLp 2 (fun j => G.coord j (G.cellIndex b j) -
      G.width j (G.cellIndex b j) * (G.cellIndex b j : ℝ)))

theorem boxChart_apply (b : ∀ j, Fin (G.count j)) (y : SpatialCoordinates d) (j : Fin d) :
    G.boxChart b y j = G.coord j (G.cellIndex b j) +
      (y j - (G.cellIndex b j : ℝ)) * G.width j (G.cellIndex b j) := by
  rw [boxChart, affineChangeEquiv_apply, affineChange_apply]
  change G.width j (G.cellIndex b j) * y j +
    (G.coord j (G.cellIndex b j) - G.width j (G.cellIndex b j) * (G.cellIndex b j : ℝ)) = _
  ring

theorem boxChart_symm_apply (b : ∀ j, Fin (G.count j)) (x : SpatialCoordinates d) (j : Fin d) :
    (G.boxChart b).symm x j = (G.cellIndex b j : ℝ) +
      (x j - G.coord j (G.cellIndex b j)) / G.width j (G.cellIndex b j) := by
  have he := congrArg (fun y : SpatialCoordinates d => y j) ((G.boxChart b).apply_symm_apply x)
  rw [G.boxChart_apply] at he
  have h := (eq_div_iff (G.width_cell_pos b j).ne').mpr
    (show ((G.boxChart b).symm x j - (G.cellIndex b j : ℝ)) * G.width j (G.cellIndex b j) =
      x j - G.coord j (G.cellIndex b j) by linarith only [he])
  linarith only [h]

private theorem inverse_adjacent (j : Fin d) (u v : Fin (G.count j)) (hu : u < v) (x : ℝ)
    (hlo : G.coord j (v.val : ℤ) ≤ x) (hhi : x ≤ G.coord j ((u.val : ℤ) + 1)) :
    (u.val : ℝ) + (x - G.coord j u.val) / G.width j u.val =
      (v.val : ℝ) + (x - G.coord j v.val) / G.width j v.val := by
  let L (k : Fin (G.count j+1)) := G.coord j (k.val : ℤ)
  have hm : L u.succ ≤ L v.castSucc :=
    (G.coord_strictMono j).monotone (show u.succ ≤ v.castSucc from hu)
  have hum : L u.succ = G.coord j ((u.val : ℤ)+1) := by simp [L]
  have hvm : L v.castSucc = G.coord j (v.val : ℤ) := rfl
  have he := le_antisymm hm (by rw [hum,hvm]; exact hlo.trans hhi)
  have hidx := (G.coord_strictMono j).injective he
  have hval : (u.val : ℝ)+1 = (v.val : ℝ) := by
    exact_mod_cast (show u.val+1 = v.val from congrArg Fin.val hidx)
  have hupper : x = G.coord j ((u.val : ℤ)+1) := le_antisymm hhi
    (by rw [← hum, he, hvm]; exact hlo)
  have hlower : x = G.coord j (v.val : ℤ) := hupper.trans (hum.symm.trans (he.trans hvm))
  have hw : (x-G.coord j (u.val : ℤ)) / G.width j u.val = 1 := by
    rw [hupper]
    exact div_self (sub_pos.mpr (G.increasing j u)).ne'
  rw [hw, hlower, sub_self, zero_div, add_zero, hval]

private theorem inverse_agree (b c : ∀ j, Fin (G.count j)) (p q : Equiv.Perm (Fin d))
    {x : SpatialCoordinates d} (hx : x ∈ simplicialCell (G.cell b p).points)
    (hy : x ∈ simplicialCell (G.cell c q).points) :
    (G.boxChart b).symm x = (G.boxChart c).symm x := by
  apply PiLp.ext
  intro j
  rw [G.boxChart_symm_apply, G.boxChart_symm_apply]
  have hb := G.cell_bounds b p hx j
  have hc := G.cell_bounds c q hy j
  rcases lt_trichotomy (b j) (c j) with hl | he | hr
  · exact G.inverse_adjacent j _ _ hl (x j) hc.1 hb.2
  · simp only [cellIndex, he]
  · exact (G.inverse_adjacent j _ _ hr (x j) hb.1 hc.2).symm

private def unitSimplex (b : ∀ j, Fin (G.count j)) (p : Equiv.Perm (Fin d)) :=
  cartesianKuhnSimplex (fun _ => 0) (fun _ => 1) (fun _ => zero_lt_one) (G.cellIndex b) p.symm

private theorem chart_vertex (b : ∀ j, Fin (G.count j)) (p : Equiv.Perm (Fin d)) (k : Fin (d + 1)) :
    G.boxChart b ((G.unitSimplex b p).points k) = (G.cell b p).points k := by
  apply PiLp.ext
  intro j
  rw [G.boxChart_apply, unitSimplex, cartesianKuhnSimplex_points, G.cell_vertex]
  change _ = G.coord j (G.cellIndex b j + if (p.symm.symm j).val < k.val then 1 else 0)
  split_ifs <;> simp [width]

private theorem chart_cell (b : ∀ j, Fin (G.count j)) (p : Equiv.Perm (Fin d)) :
    G.boxChart b '' simplicialCell (G.unitSimplex b p).points =
      simplicialCell (G.cell b p).points :=
  simplex_cell_affine_relabel _ _ _ (Equiv.refl _) (G.chart_vertex b p)

theorem partition_faceMatching : G.partition.FaceMatching := by
  rintro ⟨b,p⟩ ⟨c,q⟩ x ⟨hx,hy⟩
  change x ∈ simplicialCell (G.cell b p).points at hx
  change x ∈ simplicialCell (G.cell c q).points at hy
  let U := G.unitSimplex b p
  let V := G.unitSimplex c q
  let y := (G.boxChart b).symm x
  have hu : y ∈ simplicialCell U.points := by
    obtain ⟨y',hy',he⟩ := (G.chart_cell b p).symm ▸ hx
    simpa only [y, ← he, AffineEquiv.symm_apply_apply] using hy'
  have hv : y ∈ simplicialCell V.points := by
    have hs : y = (G.boxChart c).symm x := G.inverse_agree b c p q hx hy
    obtain ⟨y',hy',he⟩ := (G.chart_cell c q).symm ▸ hy
    simpa only [hs, ← he, AffineEquiv.symm_apply_apply] using hy'
  have hface := cartesianKuhn_cells_common_face (fun _ => 0) (fun _ => 1) (fun _ => zero_lt_one)
    (G.cellIndex b) (G.cellIndex c) p.symm q.symm ⟨hu, hv⟩
  let S := range U.points ∩ range V.points
  have him : x ∈ (G.boxChart b).toAffineMap '' convexHull ℝ S :=
    ⟨y, hface, (G.boxChart b).apply_symm_apply x⟩
  rw [(G.boxChart b).toAffineMap.image_convexHull] at him
  apply convexHull_mono _ him
  rintro _ ⟨z,⟨⟨k,hk⟩,⟨l,hl⟩⟩,rfl⟩
  have hkb := G.chart_vertex b p k
  have hix : kuhnVertexIndex (G.cellIndex b) p.symm k =
      kuhnVertexIndex (G.cellIndex c) q.symm l := by
    funext j
    have he := congrArg (fun w : SpatialCoordinates d => w j) (hk.trans hl.symm)
    change (cartesianKuhnSimplex _ _ _ _ _).points _ j =
      (cartesianKuhnSimplex _ _ _ _ _).points _ j at he
    rw [cartesianKuhnSimplex_points_eq_gridPoint, cartesianKuhnSimplex_points_eq_gridPoint] at he
    simpa [cartesianGridPoint] using he
  refine ⟨⟨k, ?_⟩, ⟨l, ?_⟩⟩
  · exact hkb.symm.trans (congrArg (G.boxChart b) hk)
  · change (G.cell c q).points l = G.boxChart b z
    rw [← hk]
    change (G.cell c q).points l = G.boxChart b ((G.unitSimplex b p).points k)
    rw [hkb, G.cell_vertex, G.cell_vertex, hix]

end Papers.arxiv_2610_02983.StretchedCartesian.TensorGrid
