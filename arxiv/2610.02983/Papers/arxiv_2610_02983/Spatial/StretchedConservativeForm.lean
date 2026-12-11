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
public import Papers.arxiv_2610_02983.Spatial.CartesianSummationByParts
public import Papers.arxiv_2610_02983.Geometry.FiniteCartesianInteriorSum

/-! Exact summation by parts for the conservative difference operator on a stretched grid. -/
public noncomputable section

open Finset
namespace Papers.arxiv_2610_02983.StretchedCartesian.TensorGrid
variable {d : ℕ} (G : TensorGrid d)

/-- The width of the nodal dual cell in one coordinate. -/
@[expose] def meanWidth (a : Fin d → ℤ) (j : Fin d) : ℝ :=
  (G.width j (a j - 1) + G.width j (a j)) / 2

/-- Physical mass of the rectangular dual cell of an interior node. -/
@[expose] def mass (a : Fin d → ℤ) : ℝ := ∏ j, G.meanWidth a j

/-- Physical edge conductance of the conservative stencil. -/
@[expose] def conservativeCoefficient (a : Fin d → ℤ) (r : Fin d) : ℝ :=
  conservativeEdgeCoefficient r (fun j => G.width j (a j - 1))
    (fun j => G.width j (a j)) (G.width r (a r))

/-- One coordinate of the negative discrete Laplacian, obtained as a flux difference
divided by the local dual width. -/
@[expose] def axisOperator (f : CartesianInteriorIndex G.count → ℝ) (a : Fin d → ℤ)
    (r : Fin d) : ℝ :=
  (G.jump f (cartesianLatticePredecessor a r) r / G.width r (a r - 1) -
    G.jump f a r / G.width r (a r)) / G.meanWidth a r

/-- Positive conservative discrete Laplacian on the given nodal data. -/
@[expose] def conservativeOperator (f : CartesianInteriorIndex G.count → ℝ)
    (i : CartesianInteriorIndex G.count) : ℝ :=
  ∑ r, G.axisOperator f (cartesianInteriorLatticeIndex G.count i) r

theorem meanWidth_pos (i : CartesianInteriorIndex G.count) (j : Fin d) :
    0 < G.meanWidth (cartesianInteriorLatticeIndex G.count i) j := by
  have hi := (i j).isLt
  let a : Fin (G.count j) := ⟨(i j).val, by omega⟩
  let b : Fin (G.count j) := ⟨(i j).val+1, by omega⟩
  have hl : 0 < G.width j (a.val : ℤ) := sub_pos.mpr (G.increasing j a)
  have hr : 0 < G.width j (b.val : ℤ) := sub_pos.mpr (G.increasing j b)
  change 0 < (G.width j (((i j).val : ℤ)+1-1) + G.width j (((i j).val : ℤ)+1)) / 2
  simp only [add_sub_cancel_right]
  exact div_pos (add_pos hl (by simpa [b] using hr)) (by norm_num)

theorem mass_pos (i : CartesianInteriorIndex G.count) :
    0 < G.mass (cartesianInteriorLatticeIndex G.count i) :=
  prod_pos fun j _ => G.meanWidth_pos i j

private def flux (f : CartesianInteriorIndex G.count → ℝ) (a : Fin d → ℤ) (r : Fin d) : ℝ :=
  G.conservativeCoefficient a r * G.jump f a r

private theorem flux_difference (f : CartesianInteriorIndex G.count → ℝ)
    (i : CartesianInteriorIndex G.count) (r : Fin d) :
    let a := cartesianInteriorLatticeIndex G.count i
    G.flux f (cartesianLatticePredecessor a r) r - G.flux f a r =
      G.mass a * G.axisOperator f a r := by
  intro a
  have hp : (∏ j ∈ univ.erase r, G.meanWidth (cartesianLatticePredecessor a r) j) =
      ∏ j ∈ univ.erase r, G.meanWidth a j := by
    apply prod_congr rfl
    intro j hj
    simp [meanWidth, cartesianLatticePredecessor, (mem_erase.mp hj).1]
  have hpr : cartesianLatticePredecessor a r r = a r - 1 := by simp [cartesianLatticePredecessor]
  change (∏ j ∈ univ.erase r, G.meanWidth (cartesianLatticePredecessor a r) j) /
      G.width r (cartesianLatticePredecessor a r r) * G.jump f (cartesianLatticePredecessor a r) r -
    (∏ j ∈ univ.erase r, G.meanWidth a j) / G.width r (a r) * G.jump f a r = _
  rw [hp, hpr, axisOperator, mass, ← mul_prod_erase univ (G.meanWidth a) (mem_univ r)]
  have hn : G.meanWidth a r ≠ 0 := (G.meanWidth_pos i r).ne'
  field_simp [hn]

private theorem weighted_axis_sbp (f g : CartesianInteriorIndex G.count → ℝ) (r : Fin d) :
    (∑ b : ∀ j, Fin (G.count j),
      G.flux f (G.cellIndex b) r * G.jump g (G.cellIndex b) r) =
    ∑ i : CartesianInteriorIndex G.count, G.mass (cartesianInteriorLatticeIndex G.count i) *
      G.axisOperator f (cartesianInteriorLatticeIndex G.count i) r * g i := by
  let F a := (G.flux f (cartesianLatticePredecessor a r) r - G.flux f a r) * G.nodalValue g a
  have hs := cartesian_sum_axis_shift G.count r
    (fun a => G.flux f (cartesianLatticePredecessor a r) r * G.nodalValue g a)
    (fun a ha => by rw [G.nodalValue_face g a r ha, mul_zero])
  simp only [cartesianLatticePredecessor_successor] at hs
  have hbox : (∑ b : ∀ j, Fin (G.count j), G.flux f (G.cellIndex b) r * G.jump g (G.cellIndex b) r)
      = ∑ b : ∀ j, Fin (G.count j), F (G.cellIndex b) := by
    simp only [F, jump, mul_sub, sub_mul, sum_sub_distrib]
    rw [hs]
  rw [hbox, cartesian_sum_zero_faces_to_interior G.count F]
  · exact sum_congr rfl fun i _ => by
      dsimp only [F]
      rw [G.flux_difference f i r, G.nodalValue_at_node]
  · intro b hb
    obtain ⟨j, hj⟩ := hb
    dsimp only [F]
    rw [G.nodalValue_face g _ j (Or.inl (by exact_mod_cast hj)), mul_zero]

/-- The actual physical diagonal-mass pairing of the conservative operator is exactly
the sum of the conservative conductances times the two jumps, including boundary edges. -/
theorem conservative_summation_by_parts (f g : CartesianInteriorIndex G.count → ℝ) :
    (∑ i : CartesianInteriorIndex G.count, G.mass (cartesianInteriorLatticeIndex G.count i) *
      G.conservativeOperator f i * g i) =
    ∑ b : ∀ j, Fin (G.count j), ∑ r : Fin d,
      G.conservativeCoefficient (G.cellIndex b) r * G.jump f (G.cellIndex b) r *
        G.jump g (G.cellIndex b) r := by
  symm
  change (∑ b : ∀ j, Fin (G.count j), ∑ r : Fin d, G.flux f (G.cellIndex b) r *
    G.jump g (G.cellIndex b) r) = _
  rw [sum_comm]
  simp_rw [G.weighted_axis_sbp f g]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [conservativeOperator, mul_sum, sum_mul]


theorem conservative_symmetric (f g : CartesianInteriorIndex G.count → ℝ) :
    (∑ i : CartesianInteriorIndex G.count, G.mass (cartesianInteriorLatticeIndex G.count i) *
      G.conservativeOperator f i * g i) =
    ∑ i : CartesianInteriorIndex G.count, G.mass (cartesianInteriorLatticeIndex G.count i) *
      G.conservativeOperator g i * f i := by
  rw [G.conservative_summation_by_parts f g, G.conservative_summation_by_parts g f]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem conservativeCoefficient_nonneg (b : ∀ j, Fin (G.count j)) (r : Fin d)
    (hb : ∀ j ≠ r, 0 < (b j).val) : 0 ≤ G.conservativeCoefficient (G.cellIndex b) r := by
  apply div_nonneg _ (G.width_cell_pos b r).le
  apply prod_nonneg
  intro j hj
  have hlt := (b j).isLt
  have hpos := hb j (mem_erase.mp hj).1
  let k : Fin (G.count j) := ⟨(b j).val - 1, by omega⟩
  have he : G.cellIndex b j - 1 = (k.val : ℤ) := by
    dsimp [cellIndex, k]
    omega
  have hl : 0 < G.width j (k.val : ℤ) := sub_pos.mpr (G.increasing j k)
  change 0 ≤ (G.width j (G.cellIndex b j - 1) + G.width j (G.cellIndex b j)) / 2
  rw [he]
  exact div_nonneg (add_pos hl (G.width_cell_pos b j)).le (by norm_num)

theorem jump_zero_transverse_face (f : CartesianInteriorIndex G.count → ℝ)
    (b : ∀ j, Fin (G.count j)) (r : Fin d) (hb : ¬ ∀ j ≠ r, 0 < (b j).val) :
    G.jump f (G.cellIndex b) r = 0 := by
  push Not at hb
  obtain ⟨j, hj, hzero⟩ := hb
  have h : G.cellIndex b j = 0 := by exact_mod_cast (Nat.le_zero.mp hzero)
  have h' : cartesianLatticeSuccessor (G.cellIndex b) r j = 0 := by
    simp [cartesianLatticeSuccessor, hj, h]
  rw [jump, G.nodalValue_face f _ j (Or.inl h'), G.nodalValue_face f _ j (Or.inl h), sub_self]

theorem conservative_nonneg (f : CartesianInteriorIndex G.count → ℝ) :
    0 ≤ ∑ i : CartesianInteriorIndex G.count, G.mass (cartesianInteriorLatticeIndex G.count i) *
      G.conservativeOperator f i * f i := by
  rw [G.conservative_summation_by_parts]
  apply sum_nonneg
  intro b _
  apply sum_nonneg
  intro r _
  by_cases hb : ∀ j ≠ r, 0 < (b j).val
  · rw [mul_assoc]
    exact mul_nonneg (G.conservativeCoefficient_nonneg b r hb) (mul_self_nonneg _)
  · simp [G.jump_zero_transverse_face f b r hb]

end Papers.arxiv_2610_02983.StretchedCartesian.TensorGrid
