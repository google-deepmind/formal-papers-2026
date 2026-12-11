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
public import Papers.arxiv_2610_02983.Spatial.StretchedStiffnessDefect
public import Papers.arxiv_2610_02983.Geometry.CartesianKuhnShape

/-! Physical domain, cell diameters and shape regularity for stretched tensor grids. -/
public noncomputable section

open MeasureTheory Finset Set
namespace Papers.arxiv_2610_02983.StretchedCartesian
variable {d : ℕ}

namespace TensorGrid
variable (G : TensorGrid d)

/-- The actual diameter of each simplex is bounded by the largest physical step. -/
theorem diameter_bound (h : ℝ) (hh : 0 < h)
    (hup : ∀ j (k : Fin (G.count j)), G.width j (k.val : ℤ) ≤ h)
    (l : CartesianCellIndex G.count) : G.partition.cellDiameter l ≤ (d+1:ℝ)*h := by
  obtain ⟨b,p⟩ := l
  apply Metric.diam_le_of_forall_dist_le (by positivity)
  intro x hx y hy
  have hd := cartesianKuhnSimplex_dist_le (fun j => G.coord j (G.cellIndex b j))
    (fun j => G.width j (G.cellIndex b j)) (G.width_cell_pos b) 0 p.symm h hh
    (fun j => hup j (b j)) hx hy
  exact hd.trans (by linarith)

/-- The global maximum diameter of the full finite physical simplicial partition. -/
theorem maxDiameter_bound (h : ℝ) (hh : 0 < h)
    (hup : ∀ j (k : Fin (G.count j)), G.width j (k.val : ℤ) ≤ h) :
    G.partition.maxDiameter ≤ (d+1:ℝ)*h := by
  let D (l : CartesianCellIndex G.count) : NNReal :=
    ⟨G.partition.cellDiameter l,G.partition.cellDiameter_nonneg l⟩
  have HD : Finset.univ.sup D ≤ (⟨(d+1:ℝ)*h,by positivity⟩ : NNReal) := by
    apply Finset.sup_le
    intro l _
    exact G.diameter_bound h hh hup l
  exact HD

/-- A ball in every physical pulled-back simplex with radius uniformly proportional to h. -/
theorem uniform_inballs (κ : ℝ) (hκ : 0 < κ) :
    ∃ K > (0:ℝ), ∀ (G : TensorGrid d) (h : ℝ), 0 < h →
      (∀ j (b : Fin (G.count j)), h/κ ≤ G.width j (b.val : ℤ)) →
      (∀ j (b : Fin (G.count j)), G.width j (b.val : ℤ) ≤ h) →
      ∃ (a : CartesianCellIndex G.count → SpatialCoordinates d) (r : ℝ), 0 < r ∧
        (∀ l, Metric.ball (a l) r ⊆ G.partition.cell l) ∧
        (∀ l, G.partition.cellDiameter l ≤ K*r) := by
  obtain ⟨a₀,r₀,hr₀,hball⟩ := simplex_exists_inball (kuhnReferenceSimplex d)
  refine ⟨(d+1:ℝ)*κ/r₀,by positivity,?_⟩
  intro G h hh hlo hup
  let W (b : ∀ j, Fin (G.count j)) (j : Fin d) := G.width j (G.cellIndex b j)
  let o (b : ∀ j, Fin (G.count j)) (j : Fin d) := G.coord j (G.cellIndex b j)
  let a (l : CartesianCellIndex G.count) := affineChange
    ((coordinatePermutation l.2.symm).trans (coordinateDilation (W l.1) (G.width_cell_pos l.1)))
      (cartesianGridPoint (o l.1) (W l.1) 0) a₀
  refine ⟨a, r₀*h/κ, by positivity, ?_, ?_⟩
  · rintro ⟨b,p⟩
    have hs := affineSimplex_contains_ball (kuhnReferenceSimplex d) a₀ r₀ hball
      ((coordinatePermutation p.symm).trans (coordinateDilation (W b) (G.width_cell_pos b)))
      (cartesianGridPoint (o b) (W b) 0) (κ/h) (div_pos hκ hh)
      (cartesianKuhn_inverse_map_bound (W b) (G.width_cell_pos b) p.symm κ h hκ hh
        (fun j => hlo j (b j)))
    rwa [show r₀/(κ/h) = r₀*h/κ by field_simp] at hs
  · intro l
    rw [show (d+1:ℝ)*κ/r₀*(r₀*h/κ) = (d+1:ℝ)*h by field_simp]
    exact G.diameter_bound h hh hup l

end TensorGrid

namespace ChartFamily
variable (F : ChartFamily d)

/-- The interior physical box is the same for all positive axis counts. -/
theorem grid_domain (N : Fin d → ℕ) (hN : ∀ j, 0 < N j) :
    (F.grid N).domain = openCoordinateBox (fun j => F.coord j 0) (fun j => F.coord j 1) := by
  dsimp only [TensorGrid.domain, grid]
  congr 1
  · funext j
    simp
  · funext j
    simp [(hN j).ne']

/-- The largest physical width, including anisotropic finite counts. -/
@[expose] def meshSize (N : Fin d → ℕ) : ℝ :=
  (Finset.univ.sup (fun s : (j : Fin d) × Fin (N j) =>
    Real.toNNReal (step (F.coord s.1) (N s.1) s.2.val)) : NNReal)

theorem step_le_meshSize (N : Fin d → ℕ) (j : Fin d) (b : Fin (N j)) :
    step (F.coord j) (N j) b.val ≤ F.meshSize N := by
  apply (Real.le_coe_toNNReal _).trans
  exact_mod_cast Finset.le_sup (f := fun s : (j : Fin d) × Fin (N j) =>
    Real.toNNReal (step (F.coord s.1) (N s.1) s.2.val)) (Finset.mem_univ ⟨j,b⟩)

/-- Comparable reciprocal axis counts and fixed C² charts imply the required
physical step comparability, including at the boundary. -/
theorem physical_step_comparability {γ : ℝ} (hγ : 0 < γ) :
    ∃ κ > (0:ℝ), ∀ N : Fin d → ℕ, (∀ j, 0 < N j) →
      (∀ j k, (N j:ℝ) ≤ γ*N k) →
      ∀ j (b : Fin (N j)), F.meshSize N / κ ≤ step (F.coord j) (N j) b.val := by
  choose K hK using fun j => (F.smooth j).exists_lipschitzOnWith (by norm_num)
    (convex_Icc (0:ℝ) 1) isCompact_Icc
  let M := 1 + ∑ j, (K j : ℝ)
  have hM : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun j _ => (K j).property)
  refine ⟨M*γ/F.lower, by positivity [F.lower_pos], ?_⟩
  intro N hN hratio j b
  have hn (l) : 0 < (N l : ℝ) := by exact_mod_cast hN l
  have hs (l) (s : Fin (N l)) : step (F.coord l) (N l) s.val ≤ (K l : ℝ)/N l := by
    have ha : (s.val:ℝ)/N l ∈ Set.Icc 0 1 :=
      ⟨by positivity,(div_le_one (hn l)).mpr (by exact_mod_cast s.isLt.le)⟩
    have hb : ((s.val+1:ℕ):ℝ)/N l ∈ Set.Icc 0 1 :=
      ⟨by positivity,(div_le_one (hn l)).mpr (by exact_mod_cast s.isLt)⟩
    have hab : ((s.val+1:ℕ):ℝ)/N l-s.val/N l = 1/N l := by push_cast; ring
    have ht := (hK l).dist_le_mul _ hb _ ha
    rw [Real.dist_eq,Real.dist_eq,hab,abs_of_nonneg (div_nonneg zero_le_one (hn l).le)] at ht
    exact (le_abs_self _).trans (ht.trans_eq (by ring))
  have hmax : F.meshSize N ≤ M*γ/N j := by
    let bound : NNReal := ⟨M*γ/N j, by positivity⟩
    have hsup : Finset.univ.sup (fun s : (l : Fin d) × Fin (N l) =>
        Real.toNNReal (step (F.coord s.1) (N s.1) s.2.val)) ≤ bound := by
      apply Finset.sup_le
      rintro ⟨l,s⟩ _
      apply Real.toNNReal_le_iff_le_coe.mpr
      change _ ≤ M*γ/N j
      apply (hs l s).trans
      have hKM : (K l : ℝ) ≤ M :=
        (single_le_sum (fun i _ => (K i).property) (Finset.mem_univ l)).trans
          (le_add_of_nonneg_left zero_le_one)
      apply (div_le_div_iff₀ (hn l) (hn j)).mpr
      calc
        _ ≤ M*(N j:ℝ) := mul_le_mul_of_nonneg_right hKM (hn j).le
        _ ≤ M*(γ*N l) := mul_le_mul_of_nonneg_left (hratio j l) hM.le
        _ = _ := by ring
    exact hsup
  apply (div_le_iff₀ (by positivity [F.lower_pos] : 0 < M*γ/F.lower)).mpr
  apply hmax.trans
  calc
    _ = (F.lower/N j)*(M*γ/F.lower) := by field_simp [F.lower_pos.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right (step_lower (F.smooth j) (F.lower_bound j) b.isLt)
      (by positivity [F.lower_pos])

end ChartFamily
end Papers.arxiv_2610_02983.StretchedCartesian
