/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SphericalDysonScalar
public import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.Tactic

/-! # The Dyson stability matrix and the scalar witness in Lemma B.2 -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix SphericalPath
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- Equation (performance-stability). The product of the two copies of F is entrywise. -/
noncomputable def dysonStability (g k t u v : ℝ) : Two :=
  let F := dysonTraceMatrix t u v
  diagonal ![g/u^2,k/v^2] - F.hadamard F

/-- Equation (separation-witness-matrix) for general aspect ratios and ridge penalties. -/
noncomputable def scalarStability (g k x y w : ℝ) : Two :=
  let zx := z g x w
  let zy := z k y w
  let b := w/(1+w)*(1-zx)*(1-zy)
  !![g-zx^2,-b; -b,k-zy^2]

/-- The scalar matrix is positive definite at w=0, the endpoint corresponding
to an infinite spectral parameter. No finite trace scales are needed there. -/
theorem scalarStability_zero_posDef {g k x y : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hx : 0 < x) (hy : 0 < y) : (scalarStability g k x y 0).PosDef := by
  have diag_pos {γ l : ℝ} (hγ : 0 < γ) (hl : 0 < l) : 0 < γ-(z γ l 0)^2 := by
    obtain ⟨hξ,_,hz⟩ := scalarXi_spec hγ hl (le_refl 0)
    have hz₀ : 0 < z γ l 0 := by rw [← hz, sub_zero]; positivity
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (scalar_root_spec hγ hl (le_refl 0)).2.1
    have hsq : (z γ l 0)^2 < z γ l 0 := by
      simpa only [sq,mul_one] using mul_lt_mul_of_pos_left h₁ hz₀
    exact sub_pos.mpr (hsq.trans h₂)
  have heq : scalarStability g k x y 0 = diagonal ![g-(z g x 0)^2,k-(z k y 0)^2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [scalarStability]
  rw [heq, posDef_diagonal_iff]
  intro i
  fin_cases i
  · exact diag_pos hg hx
  · exact diag_pos hk hy

/-- The three scaled entries of the bulk trace matrix used in the proof of Lemma B.2. -/
theorem BulkDysonEquations.stability_entries {g k x y t u v w : ℝ}
    (h : BulkDysonEquations g k x y t u v) (hp : dysonParameter t u v = w)
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (ht : 0 < t) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    let F := dysonTraceMatrix t u v
    u*F 0 0 = z g x w ∧ v*F 1 1 = z k y w ∧ F 1 0 = F 0 1 ∧
    u*v*(F 0 1)^2 = w/(1+w)*(1-z g x w)*(1-z k y w) := by
  intro F
  obtain ⟨_,ha,hb⟩ := (bulkDyson_iff_scalar hg hk hx hy ht hu hv hw).mp ⟨h,hp⟩
  have hD : dysonDenom t u v ≠ 0 := by
    intro he
    exact hw.ne' (by rw [← hp]; simp [dysonParameter,he])
  have huv : u*v = w*dysonDenom t u v := (div_eq_iff hD).mp hp
  have hprod : (1+t*u)*(1+t*v) = (1+w)*dysonDenom t u v := by
    calc (1+t*u)*(1+t*v) = dysonDenom t u v + u*v := by unfold dysonDenom; ring
      _ = _ := by rw [huv]; ring
  have complement {γ l a : ℝ} (hγ : 0 < γ) (hl : 0 < l) (hpos : 0 < a)
      (he : a = scalarXi γ l w) : 1-z γ l w = (1+w)/(1+a) := by
    have hz := (scalarXi_spec hγ hl hw.le).2.2
    rw [← he] at hz
    have hne : 1+a ≠ 0 := by positivity
    apply (eq_div_iff hne).mpr
    linear_combination (div_eq_iff hne).mp hz
  have hxy : (1-z g x w)*(1-z k y w) = (1+w)/dysonDenom t u v := by
    rw [complement hg hx (mul_pos ht hu) ha,complement hk hy (mul_pos ht hv) hb,
      div_mul_div_comm,hprod]
    field_simp
  have hmatrix := dysonTraceMatrix_entries hD
  change F = _ at hmatrix
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination -(div_eq_iff hu.ne').mp h.first - (eq_div_iff hx.ne').mp ha
  · linear_combination -(div_eq_iff hv.ne').mp h.second - (eq_div_iff hy.ne').mp hb
  · rw [hmatrix]
    rfl
  · rw [mul_assoc (w/(1+w)),hxy,hmatrix]
    change u*v*(-1/dysonDenom t u v)^2 = _
    rw [huv]
    field_simp

/-- The scalar stability matrix is the congruence of J by the two positive trace scales. -/
theorem BulkDysonEquations.stability_congruence {g k x y t u v w : ℝ}
    (h : BulkDysonEquations g k x y t u v) (hp : dysonParameter t u v = w)
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (ht : 0 < t) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    scalarStability g k x y w =
      diagonal ![u,v] * dysonStability g k t u v * diagonal ![u,v] := by
  let F := dysonTraceMatrix t u v
  obtain ⟨h₁,h₂,hs,ho⟩ := h.stability_entries hp hg hk hx hy ht hu hv hw
  have diag_entry (r a c : ℝ) (hn : a ≠ 0) : a*(r/a^2-c*c)*a = r-(a*c)^2 := by
    field_simp
  ext i j
  rw [mul_diagonal,diagonal_mul]
  fin_cases i <;> fin_cases j
  · change g-(z g x w)^2 = u*(g/u^2-F 0 0*F 0 0)*u
    rw [diag_entry _ _ _ hu.ne',← h₁]
  · change -(w/(1+w)*(1-z g x w)*(1-z k y w)) = u*(0-F 0 1*F 0 1)*v
    rw [← ho]
    ring
  · change -(w/(1+w)*(1-z g x w)*(1-z k y w)) = v*(0-F 1 0*F 1 0)*u
    change F 1 0 = F 0 1 at hs
    rw [← ho,hs]
    ring
  · change k-(z k y w)^2 = v*(k/v^2-F 1 1*F 1 1)*v
    rw [diag_entry _ _ _ hv.ne',← h₂]

private theorem scale_det (u v : ℝ) : (diagonal ![u,v]).det = u*v := by
  simp

/-- Positive definiteness is equivalent in the two coordinate systems. -/
theorem BulkDysonEquations.stability_posDef_iff {g k x y t u v w : ℝ}
    (h : BulkDysonEquations g k x y t u v) (hp : dysonParameter t u v = w)
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (ht : 0 < t) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    (scalarStability g k x y w).PosDef ↔ (dysonStability g k t u v).PosDef := by
  have hU : IsUnit (diagonal ![u,v]) := (isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr ((scale_det u v) ▸ (mul_ne_zero hu.ne' hv.ne')))
  rw [h.stability_congruence hp hg hk hx hy ht hu hv hw]
  simpa only [star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial,diagonal_transpose]
    using hU.posDef_star_left_conjugate_iff (x := dysonStability g k t u v)

/-- The determinant scale factor is exactly (uv)². -/
theorem BulkDysonEquations.stability_det {g k x y t u v w : ℝ}
    (h : BulkDysonEquations g k x y t u v) (hp : dysonParameter t u v = w)
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (ht : 0 < t) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    (scalarStability g k x y w).det = (u*v)^2 * (dysonStability g k t u v).det := by
  rw [h.stability_congruence hp hg hk hx hy ht hu hv hw,det_mul,det_mul,scale_det]
  ring

/-- The two determinants vanish at exactly the same positive solution parameters. -/
theorem BulkDysonEquations.stability_det_zero_iff {g k x y t u v w : ℝ}
    (h : BulkDysonEquations g k x y t u v) (hp : dysonParameter t u v = w)
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (ht : 0 < t) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    (scalarStability g k x y w).det = 0 ↔ (dysonStability g k t u v).det = 0 := by
  rw [h.stability_det hp hg hk hx hy ht hu hv hw,mul_eq_zero,
    or_iff_right (pow_ne_zero 2 (mul_ne_zero hu.ne' hv.ne'))]

/-- On the spherical example this is J evaluated at the traces and spectral parameter
already used for the Schur determinant. -/
noncomputable def sphericalPathStability (a w : ℝ) : Two :=
  dysonStability (1/5) (3/5) (spectralValue a w) (schurScales a w).1 (schurScales a w).2

/-- The existing path certificate and the Dyson stability matrix have the same
positive-definiteness test and the stated determinant relation at every positive w. -/
theorem sphericalPath_stability {a w : ℝ} (ha : 0 < a) (hw : 0 < w) :
    ((stabilityAt a w).PosDef ↔ (sphericalPathStability a w).PosDef) ∧
    (stabilityAt a w).det =
      ((schurScales a w).1*(schurScales a w).2)^2 * (sphericalPathStability a w).det := by
  obtain ⟨ht,hu,hv,h,hp,_⟩ := sphericalPath_dyson ha hw
  have hx : 0 < (SphericalPath.penalty a).1 := by change 0 < a/5; positivity
  have hy : 0 < (SphericalPath.penalty a).2 := by change 0 < 3*a/5; positivity
  exact ⟨h.stability_posDef_iff hp (by norm_num) (by norm_num) hx hy ht hu hv hw,
    h.stability_det hp (by norm_num) (by norm_num) hx hy ht hu hv hw⟩

/-- On every penalty of the certified path, J is positive definite at the witness.
Its determinant stays strictly positive up to and including that point. -/
theorem sphericalPath_witness_stability {a : ℝ} (ha : a ∈ Set.Icc (1/10 : ℝ) 3) :
    (sphericalPathStability a (witness a)).PosDef ∧
    ∀ w, 0 < w → w ≤ witness a → 0 < (sphericalPathStability a w).det := by
  have ha' : 0 < a := by linarith only [ha.1]
  refine ⟨(sphericalPath_stability ha' (witness_regular.2 a ha)).1.mp
    (path_witness_condition ha).1,?_⟩
  intro w hw hle
  have hd := det_pos_before_witness ha hw.le hle
  rw [(sphericalPath_stability ha' hw).2] at hd
  exact pos_of_mul_pos_right hd (sq_nonneg _)

end Papers.arxiv_2612_50207.SphericalDesign
