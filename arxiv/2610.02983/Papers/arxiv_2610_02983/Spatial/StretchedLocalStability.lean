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
public import Papers.arxiv_2610_02983.Spatial.RealL2Integral
public import Papers.arxiv_2610_02983.Spatial.CartesianKuhnWeakInverse

/-! Local estimates for the actual normalized L² moment and weak P1 reconstruction. -/
public noncomputable section

open MeasureTheory Finset Set
namespace Papers.arxiv_2610_02983.StretchedCartesian.TensorGrid
variable {d : ℕ} (G : TensorGrid d)

/-- Almost-everywhere local polynomial representative of the global H¹₀ reconstruction. -/
theorem reconstruction_on_cell (f : CartesianInteriorIndex G.count → ℝ)
    (b : ∀ j, Fin (G.count j)) (p : Equiv.Perm (Fin d)) :
    (G.reconstruction f : SpatialCoordinates d → ℝ) =ᵐ[volume.restrict
      (simplicialCell (G.cell b p).points)]
        simplexNodalInterpolant (G.cell b p) (G.cellValues f b p) := by
  let T := G.cell b p
  have hdom := G.partition.cell_measure_le_domain (openCoordinateBox_isOpen _ _)
    (openCoordinateBox_convex _ _) (b,p)
  have he := (G.partition.nodalLp_ae (openCoordinateBox_isOpen _ _).measurableSet
    G.partition_faceMatching (G.pointValues f)).filter_mono (ae_mono hdom)
  filter_upwards [he, ae_restrict_mem (simplicialCell_measurable T.points)] with x hx hc
  change G.reconstruction f x = _ at hx
  rw [hx, G.partition.nodalFunction_on_cell G.partition_faceMatching (G.pointValues f) (b,p) hc]
  change simplexNodalInterpolant T (fun k => G.pointValues f (T.points k)) x = _
  simp only [T, G.pointValues_at_vertex]

/-- The global reconstructed value has the true local polynomial norm. -/
theorem reconstruction_cell_value_norm (f : CartesianInteriorIndex G.count → ℝ)
    (l : CartesianCellIndex G.count) :
    bochnerL2Norm (volume.restrict (simplicialCell (G.cell l.1 l.2).points))
      (G.reconstruction f) = ‖simplexNodalLp (G.cell l.1 l.2) (G.cellValues f l.1 l.2)‖ :=
  (bochnerL2Norm_congr_ae ((G.reconstruction_on_cell f l.1 l.2).trans
    (simplexNodalLp_ae _ _).symm)).trans (bochnerL2Norm_coe _)

/-- The global weak gradient has the local P1 gradient norm. -/
theorem reconstruction_cell_gradient_norm (f : CartesianInteriorIndex G.count → ℝ)
    (l : CartesianCellIndex G.count) :
    bochnerL2Norm (volume.restrict (simplicialCell (G.cell l.1 l.2).points))
      (WeakSobolevJet.field 1 (G.reconstructionJet f)) =
        ‖simplexNodalGradientLp (G.cell l.1 l.2) (G.cellValues f l.1 l.2)‖ :=
  (bochnerL2Norm_congr_ae ((G.reconstructionJet_gradient f l.1 l.2).trans
    (simplexNodalGradientLp_ae _ _).symm)).trans (bochnerL2Norm_coe _)

private theorem hat_coeff (i : CartesianInteriorIndex G.count)
    (b : ∀ j, Fin (G.count j)) (p : Equiv.Perm (Fin d)) (k : Fin (d + 1)) :
    G.cellValues (fun j => if i = j then 1 else 0) b p k =
      if b = G.starOrigin i p k then 1 else 0 := by
  classical
  unfold cellValues nodalValue
  rw [sum_eq_single i]
  · simp [G.starOrigin_iff]
  · intro j _ hji
    simp [Ne.symm hji]
  · simp

/-- The actual continuous P1 hat takes values in the unit interval almost everywhere. -/
theorem hat_range (i : CartesianInteriorIndex G.count) :
    ∀ᵐ x ∂volume.restrict G.domain,
      G.reconstruction (fun j => if i = j then 1 else 0) x ∈ Set.Icc (0:ℝ) 1 := by
  let f (j : CartesianInteriorIndex G.count) : ℝ := if i = j then 1 else 0
  apply G.partition.ae_of_cells (openCoordinateBox_isOpen _ _) (openCoordinateBox_convex _ _)
  rintro ⟨b,p⟩
  let T := G.cell b p
  have hc (k) : G.cellValues f b p k ∈ Set.Icc (0:ℝ) 1 := by
    rw [show G.cellValues f b p k = _ from G.hat_coeff i b p k]
    split <;> simp
  filter_upwards [G.reconstruction_on_cell f b p,
    ae_restrict_mem (simplicialCell_measurable T.points)]
    with x hx hT
  change G.reconstruction f x ∈ _
  rw [hx, simplexNodalInterpolant_apply]
  constructor
  · exact sum_nonneg fun k _ => mul_nonneg (hc k).1 (simplexBarycentric_nonneg T hT k)
  · calc
      _ ≤ ∑ k, 1*simplexBarycentric T k x := sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_right (hc k).2 (simplexBarycentric_nonneg T hT k)
      _ = 1 := by simp only [one_mul, simplexBarycentric_sum]

/-- On a set carrying the entire hat, the normalized nodal moment is L² stable
after multiplication by its genuine dual-cell mass, uniformly in the mesh. -/
theorem moment_local_l2_sq (i : CartesianInteriorIndex G.count) (U : Set (SpatialCoordinates d))
    (hU : MeasurableSet U) (hUD : U ⊆ G.domain)
    (hφ : ∀ᵐ x ∂volume.restrict G.domain, x ∉ U →
      G.reconstruction (fun j => if i = j then 1 else 0) x = 0)
    (u : Lp ℝ 2 (volume.restrict G.domain)) :
    G.mass (cartesianInteriorLatticeIndex G.count i) * (G.moment u i)^2 ≤
      2^d*(bochnerL2Norm (volume.restrict U) u)^2 := by
  let φ := G.reconstruction (fun j => if i = j then 1 else 0)
  let m := G.mass (cartesianInteriorLatticeIndex G.count i)
  have hm : 0 < m := G.mass_pos i
  have hμ : volume.restrict U ≤ volume.restrict G.domain := Measure.restrict_mono hUD le_rfl
  have hφU : MemLp φ 2 (volume.restrict U) := (Lp.memLp φ).mono_measure hμ
  have huU := (Lp.memLp u).mono_measure hμ
  have hlocal : inner ℝ u φ = ∫ x in U, u x*φ x := by
    rw [L2.inner_def, ← Measure.restrict_restrict_of_subset (μ := volume) hUD,
      ← integral_indicator hU]
    apply integral_congr_ae
    filter_upwards [hφ] with x hx
    by_cases h : x ∈ U
    · simp [indicator_of_mem h, RCLike.inner_apply, mul_comm]
    · simp [indicator_of_notMem h, show φ x = 0 from hx h]
  have hφD : Integrable φ (volume.restrict G.domain) := (Lp.memLp φ).integrable (by norm_num)
  have hφ2 : (∫ x in U, (φ x)^2) ≤ G.hatMass i := by
    calc
      _ ≤ ∫ x in U, φ x := by
        apply integral_mono_ae (by simpa only [sq, Pi.mul_def] using hφU.integrable_mul hφU)
          (hφD.mono_measure hμ)
        filter_upwards [(G.hat_range i).filter_mono (ae_mono hμ)] with x hx
        change (φ x)^2 ≤ φ x
        have hlo : 0 ≤ φ x := hx.1
        have hhi : φ x ≤ 1 := hx.2
        nlinarith only [mul_le_mul_of_nonneg_left hhi hlo]
      _ ≤ ∫ x in G.domain, φ x :=
        integral_mono_measure hμ ((G.hat_range i).mono (fun _ hx => hx.1)) hφD
      _ = _ := rfl
  have hcs := integral_mul_sq_le huU hφU
  rw [← hlocal, integral_sq_eq_bochnerL2Norm_sq huU] at hcs
  have hp := hcs.trans (mul_le_mul_of_nonneg_left (hφ2.trans (G.hatMass_le_dualMass i))
    (sq_nonneg _))
  change m*(m⁻¹*inner ℝ u φ)^2 ≤ _
  apply (mul_le_mul_iff_right₀ hm).mp
  calc
    m*(m*(m⁻¹*inner ℝ u φ)^2) = (inner ℝ u φ)^2 := by field_simp [hm.ne']
    _ ≤ _ := hp
    _ = _ := by ring

/-- The volume share of each incident simplex is at most the actual full hat mass. -/
theorem cell_share_le_hatMass (i : CartesianInteriorIndex G.count)
    (b : ∀ j, Fin (G.count j)) (p : Equiv.Perm (Fin d)) (k : Fin (d + 1))
    (hi : cartesianInteriorLatticeIndex G.count i = kuhnVertexIndex (G.cellIndex b) p.symm k) :
    volume.real (simplicialCell (G.cell b p).points)/(d+1:ℝ) ≤ G.hatMass i := by
  rw [G.hatMass_assembly, (G.starOrigin_iff i p k b).mp hi]
  let V (π : Equiv.Perm (Fin d)) (l : Fin (d+1)) :=
    volume.real (simplicialCell (G.cell (G.starOrigin i π l) π).points)/(d+1:ℝ)
  have hV π l : 0 ≤ V π l := div_nonneg measureReal_nonneg (by positivity)
  exact (single_le_sum (fun l _ => hV p l) (Finset.mem_univ k)).trans
    (single_le_sum (fun π _ => sum_nonneg fun l _ => hV π l) (Finset.mem_univ p))

/-- The local mass inequality in terms of the true simplex volume and its vertex values. -/
theorem simplex_value_norm_sq_le (T : Affine.Simplex ℝ (SpatialCoordinates d) d)
    (c : Fin (d + 1) → ℝ) :
    ‖simplexNodalLp T c‖^2 ≤
      (volume.real (simplicialCell T.points)/(d+1:ℝ)) * ∑ k, (c k)^2 := by
  rw [simplexNodalLp_norm_sq]
  simp only [Real.norm_eq_abs, sq_abs]
  apply (integral_simplexNodalInterpolant_sq_bounds T c).2.trans_eq
  field_simp [(show (d:ℝ)+2 ≠ 0 by positivity)]

/-- Moment projection on a single physical simplex only uses the enlarged patch carrying
the stars of its interior vertices. The bound is independent of mesh size and counts. -/
theorem projection_local_l2 (l : CartesianCellIndex G.count) (U : Set (SpatialCoordinates d))
    (hU : MeasurableSet U) (hUD : U ⊆ G.domain)
    (hstar : ∀ i k, cartesianInteriorLatticeIndex G.count i =
      kuhnVertexIndex (G.cellIndex l.1) l.2.symm k →
      ∀ᵐ x ∂volume.restrict G.domain, x ∉ U →
        G.reconstruction (fun j => if i = j then 1 else 0) x = 0)
    (u : Lp ℝ 2 (volume.restrict G.domain)) :
    ‖simplexNodalLp (G.cell l.1 l.2) (G.cellValues (G.moment u) l.1 l.2)‖ ≤
      Real.sqrt ((d+1:ℝ)*(2^d)^2) * bochnerL2Norm (volume.restrict U) u := by
  let V := volume.real (simplicialCell (G.cell l.1 l.2).points)/(d+1:ℝ)
  let E := bochnerL2Norm (volume.restrict U) u
  let f := G.moment u
  let c := G.cellValues f l.1 l.2
  have hE : 0 ≤ E := bochnerL2Norm_nonneg _
  have hp (k : Fin (d+1)) : V*(c k)^2 ≤ (2^d)^2*E^2 := by
    let a := kuhnVertexIndex (G.cellIndex l.1) l.2.symm k
    by_cases ha : ∃ i, cartesianInteriorLatticeIndex G.count i = a
    · obtain ⟨i,hi⟩ := ha
      have he : c k = f i := by
        change G.nodalValue f a = _
        rw [← hi, G.nodalValue_at_node]
      have hv := (G.cell_share_le_hatMass i l.1 l.2 k hi).trans (G.hatMass_le_dualMass i)
      have hm := G.moment_local_l2_sq i U hU hUD (hstar i k hi) u
      rw [he]
      apply (mul_le_mul_of_nonneg_right hv (sq_nonneg (f i))).trans
      calc
        _ = 2^d * (G.mass (cartesianInteriorLatticeIndex G.count i)*(f i)^2) := by ring
        _ ≤ 2^d * (2^d*E^2) := mul_le_mul_of_nonneg_left hm (by positivity)
        _ = _ := by ring
    · have he : c k = 0 := by
        change G.nodalValue f a = 0
        apply sum_eq_zero
        intro i _
        simp [show ¬ cartesianInteriorLatticeIndex G.count i = a from fun h => ha ⟨i,h⟩]
      rw [he,zero_pow (by decide : 2 ≠ 0),mul_zero]
      positivity
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hE)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  apply (simplex_value_norm_sq_le (G.cell l.1 l.2) c).trans
  change V*∑ k, (c k)^2 ≤ _
  rw [mul_sum]
  exact (sum_le_sum (fun k _ => hp k)).trans_eq (by simp [mul_assoc, E])

/-- The physical P1 inverse inequality on a single actual cell, uniformly in all
axis-wise nonuniform meshes with the given lower step ratio. -/
theorem cell_inverse_estimate (κ : ℝ) (hκ : 0 < κ) :
    ∃ C > (0:ℝ), ∀ (G : TensorGrid d) (l : CartesianCellIndex G.count) (h : ℝ), 0 < h →
      (∀ j (k : Fin (G.count j)), h/κ ≤ G.width j (k.val : ℤ)) →
      ∀ c : Fin (d+1) → ℝ, ‖simplexNodalGradientLp (G.cell l.1 l.2) c‖ ≤
        (C/h)*‖simplexNodalLp (G.cell l.1 l.2) c‖ := by
  obtain ⟨C,hC,HC⟩ := cartesianKuhn_uniform_inverse d κ hκ
  exact ⟨C,hC,fun G l h hh hlo c => HC (fun j => G.coord j (G.cellIndex l.1 j))
    (fun j => G.width j (G.cellIndex l.1 j)) (G.width_cell_pos l.1) 0 l.2.symm h hh
    (fun j => hlo j (l.1 j)) c⟩

end Papers.arxiv_2610_02983.StretchedCartesian.TensorGrid
