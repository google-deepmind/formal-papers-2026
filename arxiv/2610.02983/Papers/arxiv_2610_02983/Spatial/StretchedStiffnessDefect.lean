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

public import Papers.arxiv_2610_02983.Spatial.StretchedConservativeForm

/-! A fixed family of smooth coordinate charts gives a quadratic stiffness defect
between the conservative difference operator and the cellwise physical Kuhn gradients. -/
public noncomputable section

open Finset
namespace Papers.arxiv_2610_02983.StretchedCartesian
variable {d : ℕ}

/-- A fixed family of one-dimensional coordinate charts, independent of the mesh. -/
structure ChartFamily (d : ℕ) where
  /-- The chart for each coordinate axis, sending a reference coordinate to its physical
  position. -/
  coord : Fin d → ℝ → ℝ
  /-- A common positive lower bound for the derivatives of the coordinate charts on the open
  unit interval. -/
  lower : ℝ
  lower_pos : 0 < lower
  smooth : ∀ j, ContDiffOn ℝ 2 (coord j) (Set.Icc 0 1)
  lower_bound : ∀ j x, x ∈ Set.Ioo 0 1 → lower ≤ deriv (coord j) x

namespace TensorGrid
variable (G : TensorGrid d)

/-- A forward edge is indexed by its lower node and one coordinate axis. -/
structure Edges where
  /-- Lower node of the forward difference. -/
  lowerNode : ∀ j, Fin (G.count j)
  /-- Axis of the forward difference. -/
  axis : Fin d
  deriving DecidableEq

/-- Enumerate edges by first choosing their lower node and then their axis. -/
@[expose] def edgeEquiv : ((∀ j, Fin (G.count j)) × Fin d) ≃ G.Edges where
  toFun p := ⟨p.fst, p.snd⟩
  invFun e := (e.lowerNode, e.axis)
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype G.Edges := Fintype.ofEquiv _ G.edgeEquiv

theorem sum_edges (f : G.Edges → ℝ) :
    ∑ e, f e = ∑ b : ∀ j, Fin (G.count j), ∑ r : Fin d, f ⟨b, r⟩ := by
  rw [← G.edgeEquiv.sum_comp f, Fintype.sum_prod_type]
  rfl

/-- Physical weighted difference norm, measured with the conservative edge conductances. -/
@[expose] def edgeNorm (w : G.Edges → ℝ) (f : CartesianInteriorIndex G.count → ℝ) : ℝ :=
  Real.sqrt (∑ e : G.Edges, G.conservativeCoefficient (G.cellIndex e.lowerNode) e.axis *
    (w e * G.jump f (G.cellIndex e.lowerNode) e.axis)^2)

private def weightedJump (w : G.Edges → ℝ) (f : CartesianInteriorIndex G.count → ℝ)
    (e : G.Edges) : ℝ :=
  Real.sqrt (G.conservativeCoefficient (G.cellIndex e.lowerNode) e.axis) *
    |w e * G.jump f (G.cellIndex e.lowerNode) e.axis|

private theorem weightedJump_sq (w : G.Edges → ℝ) (f : CartesianInteriorIndex G.count → ℝ)
    (e : G.Edges) :
    (G.weightedJump w f e)^2 = G.conservativeCoefficient (G.cellIndex e.lowerNode) e.axis *
      (w e * G.jump f (G.cellIndex e.lowerNode) e.axis)^2 := by
  by_cases hb : ∀ j ≠ e.axis, 0 < (e.lowerNode j).val
  · rw [weightedJump, mul_pow, Real.sq_sqrt (G.conservativeCoefficient_nonneg
      e.lowerNode e.axis hb), sq_abs]
  · simp [weightedJump, G.jump_zero_transverse_face f e.lowerNode e.axis hb]

private theorem energy_defect_sum (f g : CartesianInteriorIndex G.count → ℝ) :
    (∑ i : CartesianInteriorIndex G.count, G.mass (cartesianInteriorLatticeIndex G.count i) *
      G.conservativeOperator f i * g i) -
      (∑ b : ∀ j, Fin (G.count j), ∑ p : Equiv.Perm (Fin d),
        inner ℝ (simplexNodalGradientLp (G.cell b p) (G.cellValues f b p))
          (simplexNodalGradientLp (G.cell b p) (G.cellValues g b p))) =
    ∑ e : G.Edges, (G.conservativeCoefficient (G.cellIndex e.lowerNode) e.axis -
      G.edgeCoefficient (G.cellIndex e.lowerNode) e.axis) *
      G.jump f (G.cellIndex e.lowerNode) e.axis *
        G.jump g (G.cellIndex e.lowerNode) e.axis := by
  rw [G.conservative_summation_by_parts, G.assembled_gradient_pairing, G.sum_edges,
    ← sum_sub_distrib]
  apply sum_congr rfl
  intro b _
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

/-- A relative conductance defect on the active stars uniformly bounds the full
finite-grid stiffness pairing in reciprocally weighted conservative edge energies. -/
theorem stiffness_defect_of_edge_bound {B : ℝ} (hB : 0 ≤ B)
    (H : ∀ (b : ∀ j, Fin (G.count j)) (r : Fin d), (∀ j ≠ r, 0 < (b j).val) →
      |G.edgeCoefficient (G.cellIndex b) r - G.conservativeCoefficient (G.cellIndex b) r| ≤
        B * G.conservativeCoefficient (G.cellIndex b) r)
    (w : G.Edges → ℝ) (hw : ∀ e, 0 < w e) (f g : CartesianInteriorIndex G.count → ℝ) :
    |(∑ i : CartesianInteriorIndex G.count, G.mass (cartesianInteriorLatticeIndex G.count i) *
      G.conservativeOperator f i * g i) -
      (∑ b : ∀ j, Fin (G.count j), ∑ p : Equiv.Perm (Fin d),
        inner ℝ (simplexNodalGradientLp (G.cell b p) (G.cellValues f b p))
          (simplexNodalGradientLp (G.cell b p) (G.cellValues g b p)))| ≤
      B * (G.edgeNorm w f * G.edgeNorm (fun e => (w e)⁻¹) g) := by
  classical
  let T (e : G.Edges) := (G.conservativeCoefficient (G.cellIndex e.lowerNode) e.axis -
    G.edgeCoefficient (G.cellIndex e.lowerNode) e.axis) *
      G.jump f (G.cellIndex e.lowerNode) e.axis *
      G.jump g (G.cellIndex e.lowerNode) e.axis
  let X := G.weightedJump w f
  let Y := G.weightedJump (fun e => (w e)⁻¹) g
  have hterm (e : G.Edges) : |T e| ≤ B * (X e * Y e) := by
    by_cases hb : ∀ j ≠ e.axis, 0 < (e.lowerNode j).val
    · let c := G.conservativeCoefficient (G.cellIndex e.lowerNode) e.axis
      let u := G.jump f (G.cellIndex e.lowerNode) e.axis
      let v := G.jump g (G.cellIndex e.lowerNode) e.axis
      have hc : 0 ≤ c := G.conservativeCoefficient_nonneg e.lowerNode e.axis hb
      have he : X e * Y e = c * |u| * |v| := by
        change (Real.sqrt c * |w e * u|) * (Real.sqrt c * |(w e)⁻¹ * v|) = _
        rw [abs_mul, abs_mul, abs_of_pos (hw e), abs_of_pos (inv_pos.mpr (hw e))]
        calc
          _ = (Real.sqrt c)^2 * (w e * (w e)⁻¹) * |u| * |v| := by ring
          _ = _ := by rw [Real.sq_sqrt hc, mul_inv_cancel₀ (hw e).ne', mul_one]
      have hh := H e.lowerNode e.axis hb
      rw [abs_sub_comm] at hh
      rw [he]
      dsimp only [T]
      rw [abs_mul, abs_mul]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hh (abs_nonneg u)) (abs_nonneg v)).trans_eq (by ring)
    · simp [T, X, Y, weightedJump, G.jump_zero_transverse_face f e.lowerNode e.axis hb]
  rw [G.energy_defect_sum]
  change |∑ e, T e| ≤ _
  calc
    _ ≤ ∑ e, |T e| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ e, B * (X e * Y e) := sum_le_sum fun e _ => hterm e
    _ = B * ∑ e, X e * Y e := (mul_sum _ _ _).symm
    _ ≤ B * (Real.sqrt (∑ e, (X e)^2) * Real.sqrt (∑ e, (Y e)^2)) :=
      mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt univ X Y) hB
    _ = _ := by simp only [X, Y, G.weightedJump_sq, edgeNorm]

end TensorGrid

namespace ChartFamily
variable (F : ChartFamily d)

/-- The actual finite grid with physical vertices at Fⱼ(k/Nⱼ). -/
@[expose] def grid (N : Fin d → ℕ) : TensorGrid d where
  count := N
  coord := fun j k => F.coord j ((k:ℝ) / N j)
  increasing := by
    intro j b
    have hn : 0 < (N j : ℝ) := by exact_mod_cast (by have := b.isLt; omega : 0 < N j)
    have h := (div_pos F.lower_pos hn).trans_le (step_lower (F.smooth j) (F.lower_bound j) b.isLt)
    change 0 < F.coord j _ - F.coord j _ at h
    apply sub_pos.mp
    simpa only [Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_natCast, Int.cast_one] using h

theorem width_nat (N : Fin d → ℕ) (j : Fin d) (k : ℕ) :
    (F.grid N).width j (k : ℤ) = step (F.coord j) (N j) k := by
  simp [TensorGrid.width, grid, step]

private theorem coeff_congr (r : Fin d) (L R L' R' : Fin d → ℝ) (s : ℝ)
    (hL : ∀ j ≠ r, L j = L' j) (hR : ∀ j ≠ r, R j = R' j) :
    kuhnEdgeCoefficient r L R s = kuhnEdgeCoefficient r L' R' s ∧
    conservativeEdgeCoefficient r L R s = conservativeEdgeCoefficient r L' R' s := by
  constructor
  · unfold kuhnEdgeCoefficient
    congr 2
    apply sum_congr rfl
    intro p _
    exact prod_congr rfl fun j hj => by
      rw [hL j (mem_erase.mp hj).1, hR j (mem_erase.mp hj).1]
  · unfold conservativeEdgeCoefficient
    congr 1
    exact prod_congr rfl fun j hj => by
      rw [hL j (mem_erase.mp hj).1, hR j (mem_erase.mp hj).1]

/-- A single constant controls all active edges of every chart-generated grid. -/
theorem active_edge_defect :
    ∃ C ≥ (0:ℝ), ∀ (N : Fin d → ℕ) (h : ℝ),
      (∀ j (k : Fin (N j)), step (F.coord j) (N j) k.val ≤ h) →
      ∀ (b : ∀ j, Fin (N j)) (r : Fin d), (∀ j ≠ r, 0 < (b j).val) →
      let G := F.grid N
      |G.edgeCoefficient (G.cellIndex b) r - G.conservativeCoefficient (G.cellIndex b) r| ≤
        C*h^2*G.conservativeCoefficient (G.cellIndex b) r := by
  obtain ⟨C, hC, H⟩ := chart_edge_coefficient_bound F.coord F.lower_pos F.smooth F.lower_bound
  refine ⟨C, hC, ?_⟩
  intro N h hmesh b r hb G
  let k (j : Fin d) := if j = r then (b j).val else (b j).val-1
  have hk (j : Fin d) : k j < N j := by
    have := (b j).isLt
    dsimp [k]; split <;> omega
  have hn (j : Fin d) (hj : j ≠ r) : k j + 2 ≤ N j := by
    have := (b j).isLt
    have := hb j hj
    simp only [hj, ↓reduceIte, ge_iff_le, k]
    omega
  have hs := H r N k (hk r) hn h (fun j => hmesh j ⟨k j, hk j⟩)
  let L (j : Fin d) := G.width j (G.cellIndex b j - 1)
  let R (j : Fin d) := G.width j (G.cellIndex b j)
  have hlen : G.width r (G.cellIndex b r) = step (F.coord r) (N r) (k r) := by
    simp [G, k, F.width_nat]
  have he := coeff_congr r L R (fun j => step (F.coord j) (N j) (k j))
    (fun j => step (F.coord j) (N j) (k j+1)) (G.width r (G.cellIndex b r)) (by
      intro j hj
      have hbj := hb j hj
      have hz : G.cellIndex b j - 1 = ((k j : ℕ) : ℤ) := by
        simp only [TensorGrid.cellIndex, k, ite_eq_right hj]
        omega
      change G.width j (G.cellIndex b j - 1) = _
      rw [hz, F.width_nat]) (by
      intro j hj
      have hbj := hb j hj
      have hz : k j + 1 = (b j).val := by simp only [k, ite_eq_right hj]; omega
      change G.width j (G.cellIndex b j) = _
      rw [hz, F.width_nat])
  change |kuhnEdgeCoefficient r L R _ - conservativeEdgeCoefficient r L R _| ≤
    C*h^2*conservativeEdgeCoefficient r L R _
  rw [he.left, he.right, hlen]
  exact hs


/-- The smooth coordinate charts fix the constant before the mesh, positive edge weights,
and both arbitrary nodal data. The error compares the two actual physical stiffness forms. -/
theorem stiffness_defect :
    ∃ C ≥ (0:ℝ), ∀ (N : Fin d → ℕ) (h : ℝ),
      (∀ j (k : Fin (N j)), step (F.coord j) (N j) k.val ≤ h) →
      let G := F.grid N
      ∀ (w : G.Edges → ℝ), (∀ e, 0 < w e) → ∀ (f g : CartesianInteriorIndex N → ℝ),
      |(∑ i : CartesianInteriorIndex N, G.mass (cartesianInteriorLatticeIndex N i) *
        G.conservativeOperator f i * g i) -
        (∑ b : ∀ j, Fin (N j), ∑ p : Equiv.Perm (Fin d),
          inner ℝ (simplexNodalGradientLp (G.cell b p) (G.cellValues f b p))
            (simplexNodalGradientLp (G.cell b p) (G.cellValues g b p)))| ≤
        C*h^2 * (G.edgeNorm w f * G.edgeNorm (fun e => (w e)⁻¹) g) := by
  obtain ⟨C, hC, H⟩ := F.active_edge_defect
  refine ⟨C, hC, ?_⟩
  intro N h hmax G w hw f g
  exact G.stiffness_defect_of_edge_bound (mul_nonneg hC (sq_nonneg h)) (H N h hmax) w hw f g

end ChartFamily
end Papers.arxiv_2610_02983.StretchedCartesian
