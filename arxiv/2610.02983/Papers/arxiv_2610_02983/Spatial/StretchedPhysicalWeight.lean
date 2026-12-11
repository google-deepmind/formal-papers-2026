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

public import Papers.arxiv_2610_02983.Spatial.StretchedKuhnReconstruction
public import Papers.arxiv_2610_02983.Geometry.KuhnAllowedWeightComparison
public import Papers.arxiv_2610_02983.Spatial.WeightedSobolevNorm

/-! Comparison of the conservative edge energy with the physical weighted H¹ gradient.
One physical simplex starting along each edge suffices. -/
public noncomputable section

open MeasureTheory Finset Set
namespace Papers.arxiv_2610_02983.StretchedCartesian
variable {d : ℕ}

namespace TensorGrid
variable (G : TensorGrid d)

/-- An ordering whose first coordinate direction is the selected forward edge. -/
private def firstOrder (r : Fin d) : Equiv.Perm (Fin d) :=
  Equiv.swap r ⟨0, by have := r.isLt; omega⟩

private theorem firstOrder_zero (r : Fin d) : ((firstOrder r) r).val = 0 := by
  simp [firstOrder]

private theorem leading_gradient (f : CartesianInteriorIndex G.count → ℝ)
    (b : ∀ j, Fin (G.count j)) (r : Fin d) :
    ∀ᵐ x ∂volume.restrict (simplicialCell (G.cell b (firstOrder r)).points),
      |G.jump f (G.cellIndex b) r / G.width r (G.cellIndex b r)| ≤
        ‖WeakSobolevJet.field 1 (G.reconstructionJet f) x‖ := by
  let p := firstOrder r
  have hbase : kuhnVertexIndex (G.cellIndex b) p.symm (p r).castSucc = G.cellIndex b := by
    funext j
    simp [kuhnVertexIndex, p, firstOrder_zero]
  filter_upwards [G.reconstructionJet_gradient f b p] with x hx
  let g := WeakSobolevJet.field 1 (G.reconstructionJet f) x
  have hg : g (Sym.oneEquiv r) = G.jump f (G.cellIndex b) r / G.width r (G.cellIndex b r) := by
    dsimp only [g]
    rw [hx]
    change fderiv ℝ (simplexNodalInterpolant (G.cell b p) (G.cellValues f b p)) x
      (EuclideanSpace.basisFun (Fin d) ℝ (Sym.oneEquiv.symm (Sym.oneEquiv r))) = _
    rw [Equiv.symm_apply_apply]
    have he := cartesianKuhnNodalDerivative_basis (fun j => G.coord j (G.cellIndex b j))
      (fun j => G.width j (G.cellIndex b j)) (G.width_cell_pos b) 0 p.symm
      (G.cellValues f b p) x (p r)
    simpa only [cell, p.symm_apply_apply, cellValues, kuhnVertexIndex_succ_eq_axis, hbase, jump]
      using he
  rw [← hg, ← Real.norm_eq_abs]
  exact PiLp.norm_apply_le g (Sym.oneEquiv r)

private theorem volume_controls_conductance (b : ∀ j, Fin (G.count j)) (r : Fin d)
    {Q : ℝ} (hQ : 1 ≤ Q)
    (H : ∀ j ≠ r, G.meanWidth (G.cellIndex b) j ≤ Q * G.width j (G.cellIndex b j))
    (hactive : ∀ j ≠ r, 0 < (b j).val) :
    G.conservativeCoefficient (G.cellIndex b) r ≤
      ((Fintype.card (Equiv.Perm (Fin d)) : ℝ)*Q^d) *
        (volume.real (simplicialCell (G.cell b (firstOrder r)).points) /
          G.width r (G.cellIndex b r)^2) := by
  let a := G.cellIndex b
  let L := G.width r (a r)
  let n : ℝ := Fintype.card (Equiv.Perm (Fin d))
  have hn : n ≠ 0 := by
    dsimp only [n]
    exact_mod_cast (Fintype.card_pos (α := Equiv.Perm (Fin d))).ne'
  have hL : 0 < L := G.width_cell_pos b r
  have hpos (j : Fin d) (hj : j ∈ univ.erase r) : 0 ≤ G.meanWidth a j := by
    have hbj := hactive j (mem_erase.mp hj).1
    let k : Fin (G.count j) := ⟨(b j).val-1, by have := (b j).isLt; omega⟩
    have he : a j - 1 = (k.val : ℤ) := by dsimp [a, cellIndex, k]; omega
    have hp : 0 < G.width j k.val := sub_pos.mpr (G.increasing j k)
    rw [meanWidth, he]
    exact div_nonneg (add_nonneg hp.le (G.width_cell_pos b j).le) (by norm_num)
  have hprod := prod_le_prod₀ hpos (fun j hj => H j (mem_erase.mp hj).1)
  rw [prod_mul_distrib, prod_const] at hprod
  have hcard : (univ.erase r).card ≤ d :=
    (Finset.card_le_card (erase_subset r univ)).trans_eq (by simp)
  have hp := (hprod.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hQ hcard)
    (prod_nonneg fun j _ => (G.width_cell_pos b j).le)))
  change (∏ j ∈ univ.erase r, G.meanWidth a j) / L ≤ _
  apply (div_le_div_of_nonneg_right hp hL.le).trans_eq
  rw [cell, cartesianKuhnSimplex_volume, ← mul_prod_erase univ _ (mem_univ r)]
  change _ = (n*Q^d) * ((L*(∏ j ∈ univ.erase r, G.width j (a j))/n)/L^2)
  field_simp [hL.ne', hn]
  rfl

private theorem local_weighted_energy (f : CartesianInteriorIndex G.count → ℝ)
    (σ : BoundedMultiplier (volume.restrict G.domain)) (w : G.Edges → ℝ)
    {K Q : ℝ} (hK : 0 ≤ K) (hQ : 1 ≤ Q)
    (b : ∀ j, Fin (G.count j)) (r : Fin d)
    (H : ∀ j ≠ r, G.meanWidth (G.cellIndex b) j ≤ Q * G.width j (G.cellIndex b j))
    (hactive : ∀ j ≠ r, 0 < (b j).val)
    (hσ : ∀ x ∈ simplicialCell (G.cell b (firstOrder r)).points, |w ⟨b, r⟩| ≤ K * |σ.value x|) :
    G.conservativeCoefficient (G.cellIndex b) r * (w ⟨b, r⟩*G.jump f (G.cellIndex b) r)^2 ≤
      ((Fintype.card (Equiv.Perm (Fin d)) : ℝ)*Q^d*K^2) *
        ∫ x in simplicialCell (G.cell b (firstOrder r)).points,
          |σ.value x|^2 * ‖WeakSobolevJet.field 1 (G.reconstructionJet f) x‖^2 := by
  let U := simplicialCell (G.cell b (firstOrder r)).points
  let V := volume.real U
  let L := G.width r (G.cellIndex b r)
  let C := (Fintype.card (Equiv.Perm (Fin d)) : ℝ)*Q^d
  let D := G.jump f (G.cellIndex b) r
  let g := WeakSobolevJet.field 1 (G.reconstructionJet f)
  have hC : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans hQ) _)
  have hcoef := G.volume_controls_conductance b r hQ H hactive
  have hint : Integrable (fun x => |σ.value x|^2 * ‖g x‖^2) (volume.restrict U) :=
    (σ.integrable_density g).mono_measure
      (G.partition.cell_measure_le_domain (openCoordinateBox_isOpen _ _)
        (openCoordinateBox_convex _ _) (b,firstOrder r))
  have hpoint : V * (w ⟨b, r⟩*(D/L))^2 ≤ K^2 * ∫ x in U, |σ.value x|^2 * ‖g x‖^2 := by
    rw [← integral_const_mul]
    have hle : (∫ _x in U, (w ⟨b, r⟩*(D/L))^2) ≤
        ∫ x in U, K^2 * (|σ.value x|^2 * ‖g x‖^2) := by
      apply integral_mono_ae (integrable_const _) (hint.const_mul _)
      filter_upwards [G.leading_gradient f b r, ae_restrict_mem (simplicialCell_measurable
          (G.cell b (firstOrder r)).points)] with x hg hx
      have h := mul_le_mul (hσ x hx) hg (abs_nonneg _) (mul_nonneg hK (abs_nonneg _))
      rw [← abs_mul] at h
      have hsq := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (mul_nonneg hK (abs_nonneg _))
        (norm_nonneg _))).mpr h
      simpa only [sq_abs, mul_pow, mul_assoc] using hsq
    simpa only [integral_const, measureReal_restrict_apply_univ, smul_eq_mul] using hle
  calc
    _ ≤ (C*(V/L^2)) * (w ⟨b, r⟩*D)^2 := mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
    _ = C*(V*(w ⟨b, r⟩*(D/L))^2) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hpoint hC).trans_eq (mul_assoc _ _ _).symm


/-- The conservative edge norm is bounded by the physical weighted gradient. The
comparison factor is uniform in the number of grid cells. -/
theorem edgeNorm_le_gradient (σ : BoundedMultiplier (volume.restrict G.domain))
    (w : G.Edges → ℝ) {Q K : ℝ} (hQ : 1 ≤ Q) (hK : 0 ≤ K)
    (hwidth : ∀ (b : ∀ j, Fin (G.count j)) (j : Fin d), 0 < (b j).val →
      G.meanWidth (G.cellIndex b) j ≤ Q * G.width j (G.cellIndex b j))
    (hσ : ∀ (b : ∀ j, Fin (G.count j)) (p : Equiv.Perm (Fin d)) (r : Fin d),
      ∀ x ∈ simplicialCell (G.cell b p).points, |w ⟨b, r⟩| ≤ K * |σ.value x|)
    (f : CartesianInteriorIndex G.count → ℝ) :
    G.edgeNorm w f ≤ Real.sqrt ((d:ℝ)*Fintype.card (Equiv.Perm (Fin d))*Q^d*K^2) *
      σ.seminorm (WeakSobolevJet.field 1 (G.reconstructionJet f)) := by
  classical
  let g := WeakSobolevJet.field 1 (G.reconstructionJet f)
  let C := (Fintype.card (Equiv.Perm (Fin d)) : ℝ)*Q^d*K^2
  let E (b : ∀ j, Fin (G.count j)) (p : Equiv.Perm (Fin d)) :=
    ∫ x in simplicialCell (G.cell b p).points, |σ.value x|^2 * ‖g x‖^2
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (pow_nonneg (zero_le_one.trans hQ) _)) (sq_nonneg K)
  have hE (b p) : 0 ≤ E b p := integral_nonneg fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hlocal (b : ∀ j, Fin (G.count j)) (r : Fin d) :
      G.conservativeCoefficient (G.cellIndex b) r * (w ⟨b, r⟩*G.jump f (G.cellIndex b) r)^2 ≤
        C * ∑ p, E b p := by
    by_cases hb : ∀ j ≠ r, 0 < (b j).val
    · apply (G.local_weighted_energy f σ w hK hQ b r
        (fun j hj => hwidth b j (hb j hj)) hb (hσ b (firstOrder r) r)).trans
      exact mul_le_mul_of_nonneg_left (single_le_sum (fun p _ => hE b p) (mem_univ _)) hC
    · simp only [G.jump_zero_transverse_face f b r hb, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]
      exact mul_nonneg hC (sum_nonneg fun p _ => hE b p)
  have hsum : (∑ b, ∑ p, E b p) = (σ.seminorm g)^2 := by
    rw [σ.seminorm_sq_integral,
      G.partition.integral_eq_sum_cells (openCoordinateBox_isOpen _ _)
        (openCoordinateBox_convex _ _)
        _ (σ.integrable_density g), Fintype.sum_prod_type]
    rfl
  have bound : (∑ e : G.Edges, G.conservativeCoefficient (G.cellIndex e.lowerNode) e.axis *
      (w e * G.jump f (G.cellIndex e.lowerNode) e.axis)^2) ≤ ((d:ℝ)*C) * (σ.seminorm g)^2 := by
    rw [G.sum_edges, ← hsum]
    calc
      _ ≤ ∑ b, ∑ _r : Fin d, C*∑ p, E b p := sum_le_sum fun b _ => sum_le_sum fun r _ =>
        hlocal b r
      _ = _ := by simp [sum_const, nsmul_eq_mul, ← mul_assoc, mul_sum]
  rw [edgeNorm]
  apply (Real.sqrt_le_sqrt bound).trans_eq
  rw [Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg _) hC), Real.sqrt_sq (apply_nonneg _ _)]
  congr 2
  dsimp only [C]
  ring

end TensorGrid

namespace ChartFamily
variable (F : ChartFamily d)

private theorem step_upper {f : ℝ → ℝ} {K : NNReal} (hK : LipschitzOnWith K f (Set.Icc 0 1))
    {N k : ℕ} (hk : k < N) : step f N k ≤ (K : ℝ) / N := by
  have hn : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have ha : (k:ℝ)/N ∈ Set.Icc 0 1 :=
    ⟨by positivity, (div_le_one hn).mpr (by exact_mod_cast hk.le)⟩
  have hb : ((k+1:ℕ):ℝ)/N ∈ Set.Icc 0 1 :=
    ⟨by positivity, (div_le_one hn).mpr (by exact_mod_cast hk)⟩
  have hab : ((k+1:ℕ):ℝ)/N-(k:ℝ)/N = 1/N := by push_cast; ring
  have h := hK.dist_le_mul _ hb _ ha
  rw [Real.dist_eq, Real.dist_eq, hab, abs_of_nonneg (div_nonneg zero_le_one hn.le)] at h
  calc
    _ ≤ |f (((k+1:ℕ):ℝ)/N) - f ((k:ℝ)/N)| := le_abs_self _
    _ ≤ _ := h.trans_eq (by ring)

/-- Lower and upper chart derivative bounds make adjacent physical dual widths
uniformly comparable to the forward physical widths, before any mesh is chosen. -/
theorem meanWidth_bound :
    ∃ Q ≥ (1:ℝ), ∀ (N : Fin d → ℕ) (b : ∀ j, Fin (N j)) (j : Fin d), 0 < (b j).val →
      (F.grid N).meanWidth ((F.grid N).cellIndex b) j ≤ Q*(F.grid N).width j ((b j).val : ℤ) := by
  choose K hK using fun j => (F.smooth j).exists_lipschitzOnWith (by norm_num)
    (convex_Icc (0:ℝ) 1) isCompact_Icc
  let M := ∑ j, (K j : ℝ)
  have hM : 0 ≤ M := sum_nonneg fun j _ => (K j).property
  let Q := 1 + M/F.lower
  have hQ : 1 ≤ Q := le_add_of_nonneg_right (div_nonneg hM F.lower_pos.le)
  refine ⟨Q, hQ, ?_⟩
  intro N b j hj
  let k := (b j).val
  have hk : k < N j := (b j).isLt
  have hn : (0:ℝ) < N j := by exact_mod_cast (by omega : 0 < N j)
  have hm : (K j : ℝ) ≤ M := single_le_sum (fun i _ => (K i).property) (mem_univ j)
  have hw : (F.grid N).cellIndex b j - 1 = ((k-1:ℕ) : ℤ) := by
    dsimp [TensorGrid.cellIndex, k]
    omega
  have hr : 0 < step (F.coord j) (N j) k := (div_pos F.lower_pos hn).trans_le
    (step_lower (F.smooth j) (F.lower_bound j) hk)
  have hl : step (F.coord j) (N j) (k-1) ≤ (M/F.lower)*step (F.coord j) (N j) k := by
    calc
      _ ≤ (K j : ℝ)/N j := step_upper (hK j) (by omega)
      _ ≤ M/N j := div_le_div_of_nonneg_right hm hn.le
      _ = (M/F.lower) * (F.lower / N j) := by field_simp [F.lower_pos.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (step_lower (F.smooth j) (F.lower_bound j) hk)
        (div_nonneg hM F.lower_pos.le)
  rw [TensorGrid.meanWidth, hw, F.width_nat, F.width_nat]
  change (step (F.coord j) (N j) (k-1) + step (F.coord j) (N j) k)/2 ≤ Q*step (F.coord j) (N j) k
  have h := add_le_add_right hl (step (F.coord j) (N j) k)
  dsimp only [Q]
  nlinarith only [h, mul_nonneg (div_nonneg hM F.lower_pos.le) hr.le, hr.le]

private theorem allowed_cell_comparison (G : TensorGrid d)
    (ρ : SpatialProfile (volume.restrict G.domain)) {L h : ℝ} (hL : 0 ≤ L)
    (hρ : ∀ x ∈ closure G.domain, ∀ y ∈ closure G.domain, |ρ.value x - ρ.value y| ≤ L * dist x y)
    (hh : 0 < h) (hmax : ∀ j (k : Fin (G.count j)), G.width j (k.val : ℤ) ≤ h)
    (w : TimeWeight) (τ t η : ℝ) (hη : |η| = 1) (hm : h * w.q t ≤ 1)
    (b : ∀ j, Fin (G.count j)) (p : Equiv.Perm (Fin d)) {x : SpatialCoordinates d}
    (hx : x ∈ simplicialCell (G.cell b p).points) :
    |((ρ.scaled η).multiplier w τ t).value (G.node (G.cellIndex b))| ≤
      Real.exp (L*(d:ℝ)) * |((ρ.scaled η).multiplier w τ t).value x| := by
  let y := G.node (G.cellIndex b)
  have hv : (G.cell b p).points 0 = y := by
    rw [G.cell_vertex]
    apply congrArg G.node
    funext j
    simp [kuhnVertexIndex]
  have hy : y ∈ simplicialCell (G.cell b p).points := hv ▸
    subset_convexHull ℝ _ (mem_range_self 0)
  have hd := cartesianKuhnSimplex_dist_le (fun j => G.coord j (G.cellIndex b j))
    (fun j => G.width j (G.cellIndex b j)) (G.width_cell_pos b) 0 p.symm h hh
    (fun j => hmax j (b j)) hy hx
  have hb := (hρ y (G.cell_inside (b,p) hy) x (G.cell_inside (b,p) hx)).trans
    (mul_le_mul_of_nonneg_left hd hL)
  have he : Real.exp ((L*((d:ℝ)*h))*w.q t) ≤ Real.exp (L*(d:ℝ)) := by
    apply Real.exp_le_exp.mpr
    calc
      _ = (L*(d:ℝ))*(h*w.q t) := by ring
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hm (mul_nonneg hL (Nat.cast_nonneg d))
  rw [abs_of_pos (ρ.scaled_multiplier_pos η w τ t _),
    abs_of_pos (ρ.scaled_multiplier_pos η w τ t _)]
  exact (ρ.scaled_multiplier_spatial_le η hη w τ t hb).trans
    (mul_le_mul_of_nonneg_right he (ρ.scaled_multiplier_pos η w τ t x).le)

/-- Under the original cell-weight comparability condition, the physical global
Dirichlet stiffness defect is quadratically small in the two reciprocal continuous norms. -/
theorem physical_stiffness_defect {L : ℝ} (hL : 0 ≤ L) :
    ∃ C ≥ (0:ℝ), ∀ (N : Fin d → ℕ) (h : ℝ), 0 < h →
      (∀ j (k : Fin (N j)), step (F.coord j) (N j) k.val ≤ h) →
      let G := F.grid N
      ∀ (ρ : SpatialProfile (volume.restrict G.domain)),
      (∀ x ∈ closure G.domain, ∀ y ∈ closure G.domain, |ρ.value x-ρ.value y| ≤ L*dist x y) →
      ∀ (w : TimeWeight) (τ t η : ℝ), |η| = 1 → h*w.q t ≤ 1 →
      ∀ (f g : CartesianInteriorIndex N → ℝ),
      |(∑ i : CartesianInteriorIndex N, G.mass (cartesianInteriorLatticeIndex N i) *
        G.conservativeOperator f i * g i) -
        weakGradientPairing (G.reconstructionJet f) (G.reconstructionJet g)| ≤
        C*h^2 * (WeakSobolevJet.weightedNorm (w.q t) ((ρ.scaled η).multiplier w τ t)
          (G.reconstructionJet f) *
          WeakSobolevJet.weightedNorm (w.q t) ((ρ.scaled (-η)).multiplier w (-τ) t)
            (G.reconstructionJet g)) := by
  obtain ⟨Q,hQ,HQ⟩ := F.meanWidth_bound
  obtain ⟨C,hC,HC⟩ := F.stiffness_defect
  let K := Real.exp (L*(d:ℝ))
  let A := Real.sqrt ((d:ℝ)*Fintype.card (Equiv.Perm (Fin d))*Q^d*K^2)
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  refine ⟨C*(A*A), mul_nonneg hC (mul_self_nonneg A), ?_⟩
  intro N h hh hmesh G ρ hρ w τ t η hη hm f g
  let S (η' τ' : ℝ) := (ρ.scaled η').multiplier w τ' t
  let W (η' τ' : ℝ) (e : G.Edges) := (S η' τ').value (G.node (G.cellIndex e.lowerNode))
  have hmax (j) (k : Fin (G.count j)) : G.width j (k.val : ℤ) ≤ h := by
    rw [F.width_nat]
    exact hmesh j k
  have hnorm (u : CartesianInteriorIndex N → ℝ) (η' τ' : ℝ) (hη' : |η'| = 1) :
      G.edgeNorm (W η' τ') u ≤
        A * WeakSobolevJet.weightedNorm (w.q t) (S η' τ') (G.reconstructionJet u) := by
    apply (G.edgeNorm_le_gradient (S η' τ') (W η' τ') hQ (Real.exp_nonneg _)
      (HQ N) (fun b p _ _ hx => allowed_cell_comparison G ρ hL hρ hh hmax w τ' t η' hη' hm b p hx)
      u).trans
    apply mul_le_mul_of_nonneg_left _ hA
    simpa only [Fin.val_one, Nat.sub_self, pow_zero, one_mul] using
      WeakSobolevJet.weighted_component_le (w.nonneg t) (S η' τ') (G.reconstructionJet u)
        (1 : Fin 2)
  have hinv : (fun e => (W η τ e)⁻¹) = W (-η) (-τ) := by
    funext e
    change (w.q t^τ * Real.exp ((η * ρ.value _) * w.q t))⁻¹ =
      w.q t^(-τ) * Real.exp (((-η) * ρ.value _) * w.q t)
    rw [Real.rpow_neg (w.nonneg t)]
    rw [neg_mul, neg_mul, Real.exp_neg, mul_inv_rev, mul_comm]
  have herr := HC N h hmesh (W η τ)
    (fun e => ρ.scaled_multiplier_pos η w τ t (G.node (G.cellIndex e.lowerNode))) f g
  rw [hinv] at herr
  rw [G.reconstruction_gradient_pairing f g]
  apply herr.trans
  have hg := hnorm g (-η) (-τ) (by rwa [abs_neg])
  have hf := hnorm f η τ hη
  apply (mul_le_mul_of_nonneg_left (mul_le_mul hf hg (Real.sqrt_nonneg _)
    (mul_nonneg hA (WeakSobolevJet.weightedNorm_nonneg _ _ _)))
      (mul_nonneg hC (sq_nonneg h))).trans_eq
  ring

end ChartFamily

end Papers.arxiv_2610_02983.StretchedCartesian
