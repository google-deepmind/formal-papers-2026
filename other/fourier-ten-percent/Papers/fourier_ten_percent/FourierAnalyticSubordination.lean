/-
Copyright (c) 2026 Muhammad Nadir Shah Khan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Muhammad Nadir Shah Khan
-/
module

/- Source paper attribution (adapted work):
Adapted from Muhammad Nadir Shah Khan's “A Lean-verified norm limit for a random
principal Fourier submatrix” (CC BY 4.0). The proof code is licensed under Apache 2.0.
Source: https://claude.ai/artifact/CGCA72AQ9DErRmjm2F6Jqw
Source license: https://creativecommons.org/licenses/by/4.0/
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The weighted line of alternating words for two equal Bernoulli marginals. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierAnalyticSubordination

open Finset
open scoped ComplexConjugate InnerProductSpace

/-- Square-summable complex sequences on the integer line. -/
abbrev Line := lp (fun _ : ℤ => ℂ) 2

private theorem square_sum (x : Line) : Summable (fun i => ‖x i‖ ^ 2) := by
  simpa using ((lp.memℓp x).summable (by norm_num : 0 < (2 : ENNReal).toReal))

private theorem square_norm (x : Line) : ‖x‖ ^ 2 = ∑' i, ‖x i‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) x

private theorem mul_bound (w : ℤ → ℝ) {C : ℝ} (hw : ∀ i, |w i| ≤ C) (x : Line) (i : ℤ) :
    ‖(w i : ℂ) * x i‖ ^ 2 ≤ C ^ 2 * ‖x i‖ ^ 2 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hw i) _) (sq_nonneg _)

/-- Pointwise multiplication by a bounded real sequence on the word line. -/
@[expose] def diagonal (w : ℤ → ℝ) {C : ℝ} (hw : ∀ i, |w i| ≤ C) : Line →L[ℂ] Line :=
  let L : Line →ₗ[ℂ] Line := {
    toFun := fun x => ⟨fun i => (w i : ℂ) * x i, by
      apply memℓp_gen
      simpa using Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (mul_bound w hw x)
        ((square_sum x).mul_left (C ^ 2))⟩
    map_add' := by intro x y; apply lp.ext; funext i; exact mul_add _ _ _
    map_smul' := by intro r x; apply lp.ext; funext i; change _ * (r * _) = r * (_ * _); ring }
  L.mkContinuous C (by
    intro x
    have hC : 0 ≤ C := (abs_nonneg _).trans (hw 0)
    have bound := (Summable.tsum_le_tsum (mul_bound w hw x) (square_sum (L x))
      ((square_sum x).mul_left (C ^ 2)))
    rw [tsum_mul_left, ←square_norm] at bound
    change (∑' i, ‖L x i‖ ^ 2) ≤ _ at bound
    rw [← square_norm] at bound
    nlinarith [norm_nonneg (L x), mul_nonneg hC (norm_nonneg x)])

@[simp] theorem diagonal_apply (w : ℤ → ℝ) {C : ℝ} (hw : ∀ i, |w i| ≤ C) (x : Line) (i : ℤ) :
    diagonal w hw x i = (w i : ℂ) * x i := rfl

/-- Relabel the coordinates of the word Hilbert space by a permutation. -/
@[expose] def reindex (e : ℤ ≃ ℤ) : Line →ₗᵢ[ℂ] Line where
  toFun x := ⟨fun i => x (e i), by
    apply memℓp_gen
    simpa [Function.comp_def] using e.summable_iff.mpr (square_sum x)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    let y : Line := ⟨fun i => x (e i), by
      apply memℓp_gen
      simpa [Function.comp_def] using e.summable_iff.mpr (square_sum x)⟩
    change ‖y‖ = ‖x‖
    have h : ‖y‖^2 = ‖x‖^2 := by
      rw [square_norm, square_norm]
      exact e.tsum_eq (fun i => ‖x i‖^2)
    nlinarith [norm_nonneg y, norm_nonneg x]

/-- The overlap between consecutive matchings on the alternating-word line.
Each edge has weight `c`, apart from the central overlap of weight `r`. -/
@[expose] def overlap (r c : ℝ) : Line →L[ℂ] Line :=
  diagonal (fun i => if i = 0 then r else c) (C := max |r| |c|)
    (by intro i; split_ifs <;> simp) +
  (c : ℂ) • (reindex (Equiv.addRight (1 : ℤ))).toContinuousLinearMap

@[simp] theorem overlap_apply (r c : ℝ) (x : Line) (i : ℤ) :
    overlap r c x i = ((if i = 0 then r else c : ℝ) : ℂ) * x i + c * x (i + 1) := rfl

private theorem diagonal_norm_le (w : ℤ → ℝ) {C : ℝ} (hw : ∀ i, |w i| ≤ C) :
    ‖diagonal w hw‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ ((abs_nonneg _).trans (hw 0))
  intro x
  have hC : 0 ≤ C := (abs_nonneg _).trans (hw 0)
  have h := Summable.tsum_le_tsum (mul_bound w hw x) (square_sum (diagonal w hw x))
    ((square_sum x).mul_left (C ^ 2))
  rw [tsum_mul_left, ← square_norm] at h
  change (∑' i, ‖diagonal w hw x i‖ ^ 2) ≤ _ at h
  rw [← square_norm] at h
  nlinarith [norm_nonneg (diagonal w hw x), mul_nonneg hC (norm_nonneg x)]

/-- A constant segment well away from the central defect. -/
private def segment (n : ℕ) : Line :=
  ∑ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), lp.single 2 i 1

private theorem segment_value (n : ℕ) (i : ℤ) :
    segment n i = if 1 ≤ i ∧ i ≤ n then 1 else 0 := by
  change lp.evalₗ (𝕜 := ℂ) (fun _ : ℤ => ℂ) 2 i (segment n) = _
  simp only [segment, map_sum, lp.evalₗ_apply, lp.single_apply]
  simp [Pi.single_apply, eq_comm (a := i)]

private theorem segment_norm (n : ℕ) : ‖segment n‖^2 = n := by
  have h := lp.norm_sum_single (E := fun _ : ℤ => ℂ) (by norm_num : 0 < (2 : ENNReal).toReal)
    (fun _ => (1 : ℂ)) (Finset.Icc (1 : ℤ) n)
  simpa [segment, Int.card_Icc] using h

/-- The isolated central defect does not change the norm when its strength is
at most the common tail weight. -/
theorem overlap_norm {r c : ℝ} (hr : |r| ≤ c) : ‖overlap r c‖ = 2*c := by
  classical
  have hc : 0 ≤ c := (abs_nonneg _).trans hr
  apply le_antisymm
  · let w (i : ℤ) := if i = 0 then r else c
    have hw (i : ℤ) : |w i| ≤ max |r| |c| := by simp [w]; split_ifs <;> simp
    have d := diagonal_norm_le w hw
    have t := (reindex (Equiv.addRight (1 : ℤ))).norm_toContinuousLinearMap_le
    calc
      ‖overlap r c‖ ≤ ‖diagonal w hw‖ +
          ‖(c : ℂ) • (reindex (Equiv.addRight (1 : ℤ))).toContinuousLinearMap‖ := norm_add_le _ _
      _ ≤ c+c := by
        apply add_le_add (d.trans (by simp [abs_of_nonneg hc, hr]))
        refine (norm_smul_le (c : ℂ)
            ((reindex (Equiv.addRight (1 : ℤ))).toContinuousLinearMap)).trans ?_
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
        nlinarith
      _ = _ := by ring
  · apply le_of_not_gt
    intro h
    let T := overlap r c
    have gap : 0 < (2*c)^2 - ‖T‖^2 := by
      exact sub_pos.mpr (pow_lt_pow_left₀ h (norm_nonneg _) (by decide))
    obtain ⟨n, hn⟩ := exists_nat_gt (‖T‖^2 / ((2*c)^2 - ‖T‖^2))
    have large := (div_lt_iff₀ gap).mp hn
    let x := segment (n+1)
    have coeff (i : ℤ) (hi : i ∈ Finset.Icc (1 : ℤ) n) : T x i = (2*c : ℝ) := by
      obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hi
      simp only [T, x, overlap_apply, segment_value, Complex.ofReal_mul, Complex.ofReal_ofNat]
      split_ifs <;> first | (exfalso; omega) | ring
    have lower := lp.sum_rpow_le_norm_rpow (by norm_num : 0 < (2 : ENNReal).toReal) (T x)
      (Finset.Icc (1 : ℤ) n)
    have lo : (n : ℝ) * (2*c)^2 ≤ ‖T x‖^2 := by
      simpa +contextual [coeff, Int.card_Icc, abs_of_nonneg hc,
          abs_of_nonneg (show 0 ≤ 2*c by positivity)] using lower
    have hi := pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm x) 2
    rw [mul_pow, show ‖x‖^2 = (n : ℝ)+1 by simp [x, segment_norm]] at hi
    nlinarith


/-- Hilbert direct sum of the even and odd vertex spaces. -/
abbrev Vertices := WithLp 2 (Line × Line)

/-- One weighted matching. Index `i` belongs to even channel `i` and odd
channel `k.symm i`. The two amplitudes are real numbers with squared sum one. -/
structure Matching where
  /-- Sends an odd vertex index to the index of its matched even vertex. -/
  k : ℤ ≃ ℤ
  /-- The real amplitude at the even endpoint of each edge. -/
  u : ℤ → ℝ
  /-- The real amplitude at the odd endpoint of each edge, indexed by its even endpoint. -/
  v : ℤ → ℝ
  unit (i : ℤ) : (u i)^2 + (v i)^2 = 1

theorem Matching.u_bound (m : Matching) (i : ℤ) : |m.u i| ≤ 1 := by
  rw [abs_le]; constructor <;> nlinarith [m.unit i, sq_nonneg (m.v i)]

theorem Matching.v_bound (m : Matching) (i : ℤ) : |m.v i| ≤ 1 := by
  rw [abs_le]; constructor <;> nlinarith [m.unit i, sq_nonneg (m.u i)]

/-- The two line coordinates give the isometric inclusion of the range of a
matching projection in the vertex Hilbert space. -/
@[expose] def Matching.inclusion (m : Matching) : Line →ₗᵢ[ℂ] Vertices where
  toFun x := WithLp.toLp 2
    (diagonal m.u m.u_bound x, reindex m.k (diagonal m.v m.v_bound x))
  map_add' x y := by
    apply WithLp.ofLp_injective
    apply Prod.ext
    · exact map_add _ _ _
    · change reindex m.k (diagonal m.v _ (x+y)) = _
      rw [map_add, map_add]; rfl
  map_smul' r x := by
    apply WithLp.ofLp_injective
    apply Prod.ext
    · exact map_smul _ _ _
    · change reindex m.k (diagonal m.v _ (r • x)) = _
      rw [map_smul, map_smul]; rfl
  norm_map' x := by
    let a := diagonal m.u m.u_bound x
    let b := diagonal m.v m.v_bound x
    let z : Vertices := WithLp.toLp 2 (a, reindex m.k b)
    change ‖z‖ = ‖x‖
    have h : ‖z‖^2 = ‖x‖^2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖a‖^2 + ‖reindex m.k b‖^2 = ‖x‖^2
      rw [LinearIsometry.norm_map, square_norm, square_norm, square_norm,
        ← (square_sum a).tsum_add (square_sum b)]
      apply tsum_congr
      intro i
      simp only [a, b, diagonal_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          mul_pow, sq_abs]
      rw [← add_mul, m.unit, one_mul]
    nlinarith [norm_nonneg z, norm_nonneg x]

/-- Orthogonal projection onto the matching range. -/
@[expose] def Matching.projection (m : Matching) : Vertices →L[ℂ] Vertices :=
  m.inclusion.toContinuousLinearMap ∘L m.inclusion.toContinuousLinearMap.adjoint

private abbrev atom (i : ℤ) (a : ℂ) : Line := lp.single 2 i a

private theorem diagonal_atom (w : ℤ → ℝ) {C : ℝ} (hw : ∀ i, |w i| ≤ C) (i : ℤ) (a : ℂ) :
    diagonal w hw (atom i a) = atom i (w i * a) := by
  apply lp.ext; funext j
  by_cases h : j = i
  · subst j; simp
  · simp [atom, Pi.single_eq_of_ne h]

private theorem reindex_atom (e : ℤ ≃ ℤ) (i : ℤ) (a : ℂ) :
    reindex e (atom i a) = atom (e.symm i) a := by
  apply lp.ext; funext j
  change atom i a (e j) = _
  by_cases h : e j = i
  · have hj := e.symm_apply_eq.mpr h.symm
    subst i; simp [atom]
  · have h' : j ≠ e.symm i := fun h' => h (e.eq_symm_apply.mp h')
    simp [atom, Pi.single_eq_of_ne h, Pi.single_eq_of_ne h']

theorem Matching.adjoint_apply (m : Matching) (z : Vertices) (i : ℤ) :
    m.inclusion.toContinuousLinearMap.adjoint z i =
      m.u i * z.fst i + m.v i * z.snd (m.k.symm i) := by
  have innerId := m.inclusion.toContinuousLinearMap.adjoint_inner_right (atom i 1) z
  change inner ℂ (atom i 1) _ =
    inner ℂ (diagonal m.u m.u_bound (atom i 1)) z.fst +
    inner ℂ (reindex m.k (diagonal m.v m.v_bound (atom i 1))) z.snd at innerId
  simpa [diagonal_atom, reindex_atom, atom, lp.inner_single_left, RCLike.inner_apply, mul_comm]
    using innerId

/-- Alternate edges of the two-colored word line, oriented away from the root. -/
@[expose] def leftMatching (s t : ℝ) (h : s ^ 2 + t ^ 2 = 1) : Matching where
  k := Equiv.refl ℤ
  u i := if 0 ≤ i then s else t
  v i := if 0 ≤ i then t else s
  unit i := by split_ifs <;> linarith

/-- The matching connecting each even vertex to the preceding odd vertex. -/
@[expose] def rightMatching (s t : ℝ) (h : s ^ 2 + t ^ 2 = 1) : Matching where
  k := Equiv.addRight 1
  u i := if i ≤ 0 then s else t
  v i := if i ≤ 0 then t else s
  unit i := by split_ifs <;> linarith

theorem matching_overlap (s t : ℝ) (h : s ^ 2 + t ^ 2 = 1) :
    (leftMatching s t h).inclusion.toContinuousLinearMap.adjoint ∘L
    (rightMatching s t h).inclusion.toContinuousLinearMap = overlap (s^2) (s*t) := by
  apply ContinuousLinearMap.ext; intro x; apply lp.ext; funext i
  rw [ContinuousLinearMap.comp_apply, Matching.adjoint_apply, overlap_apply]
  change (((if 0 ≤ i then s else t : ℝ) : ℂ) * (↑(if i ≤ 0 then s else t : ℝ) * x i) +
    ↑(if 0 ≤ i then t else s : ℝ) * (↑(if i+1 ≤ 0 then t else s : ℝ) * x (i+1))) = _
  rcases lt_trichotomy i 0 with hi | rfl | hi
  · simp [hi.ne, not_le_of_gt hi, hi.le, show i+1 ≤ 0 by omega]; ring
  · norm_num; ring
  · simp [hi.ne', hi.le, not_le_of_gt hi, show ¬i+1 ≤ 0 by omega]; ring

private theorem comp_contractions {A B C D : Type*}
    [NormedAddCommGroup A] [NormedAddCommGroup B] [NormedAddCommGroup C] [NormedAddCommGroup D]
    [NormedSpace ℂ A] [NormedSpace ℂ B] [NormedSpace ℂ C] [NormedSpace ℂ D]
    (L : C →L[ℂ] D) (T : B →L[ℂ] C) (R : A →L[ℂ] B)
    (hL : ‖L‖ ≤ 1) (hR : ‖R‖ ≤ 1) : ‖L ∘L (T ∘L R)‖ ≤ ‖T‖ := by
  calc
    _ ≤ ‖L‖ * ‖T ∘L R‖ := L.opNorm_comp_le _
    _ ≤ 1 * (‖T‖ * 1) := mul_le_mul hL ((T.opNorm_comp_le R).trans
      (mul_le_mul_of_nonneg_left hR (norm_nonneg _))) (norm_nonneg _) zero_le_one
    _ = _ := by ring

/-- Product norms of range projections are exactly the norms of the overlaps
of their isometric inclusions, also in infinite dimension. -/
theorem projection_product_norm (l r : Matching) :
    ‖l.projection ∘L r.projection‖ =
      ‖l.inclusion.toContinuousLinearMap.adjoint ∘L r.inclusion.toContinuousLinearMap‖ := by
  let L := l.inclusion.toContinuousLinearMap
  let R := r.inclusion.toContinuousLinearMap
  let T := L.adjoint ∘L R
  let P := l.projection ∘L r.projection
  have hL : ‖L‖ ≤ 1 := l.inclusion.norm_toContinuousLinearMap_le
  have hR : ‖R‖ ≤ 1 := r.inclusion.norm_toContinuousLinearMap_le
  have hL' : ‖L.adjoint‖ ≤ 1 := (ContinuousLinearMap.adjoint.norm_map _).le.trans hL
  have hR' : ‖R.adjoint‖ ≤ 1 := (ContinuousLinearMap.adjoint.norm_map _).le.trans hR
  have full : P = L ∘L (T ∘L R.adjoint) := ContinuousLinearMap.ext (fun x => rfl)
  have invL := L.norm_map_iff_adjoint_comp_self.mp l.inclusion.norm_map
  have invR := R.norm_map_iff_adjoint_comp_self.mp r.inclusion.norm_map
  have small : L.adjoint ∘L (P ∘L R) = T := by
    rw [full]
    calc
      _ = (L.adjoint ∘L L) ∘L (T ∘L (R.adjoint ∘L R)) := ContinuousLinearMap.ext (fun x => rfl)
      _ = T := by rw [invL, invR]; exact ContinuousLinearMap.ext (fun x => rfl)
  change ‖P‖ = ‖T‖
  apply le_antisymm
  · rw [full]; exact comp_contractions L T R.adjoint hL hR'
  · exact (congrArg norm small).symm.le.trans (comp_contractions L.adjoint P R hL' hR)

/-- The exact product norm for the two Bernoulli matchings at every density
up to one half. -/
theorem low_density_projection_edge (ρ : ℝ) (hρ : 0 ≤ ρ) (hhalf : ρ ≤ 1 / 2) :
    let s := Real.sqrt ρ
    let t := Real.sqrt (1-ρ)
    let h : s^2+t^2=1 := by
      dsimp [s,t]; rw [Real.sq_sqrt hρ, Real.sq_sqrt (by linarith : 0 ≤ 1-ρ)]; ring
    ‖(leftMatching s t h).projection ∘L (rightMatching s t h).projection‖ =
      2 * Real.sqrt (ρ*(1-ρ)) := by
  dsimp only
  rw [projection_product_norm, matching_overlap, overlap_norm, Real.sqrt_mul hρ]
  rw [abs_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _)

end FourierAnalyticSubordination

end

end Papers.fourier_ten_percent
