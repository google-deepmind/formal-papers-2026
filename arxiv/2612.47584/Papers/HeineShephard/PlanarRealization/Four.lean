/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.HeineShephard.Three.Closure

namespace Papers.HeineShephard

/-! # Future-pointing cyclic Gram data -/

@[expose] public section Cyclic
noncomputable section
open Matrix Finset
namespace Planar

theorem gram_pair {n m : ℕ} (B : Mat n) (W : Fin m → Vec n) (x y : Vec m) :
    (gram B W).toBilin'Aux x y = B.toBilin'Aux ((Matrix.of W)ᵀ *ᵥ x) ((Matrix.of W)ᵀ *ᵥ y) := by
  rw [gram_eq]
  simpa only [transpose_transpose] using pairing_congr (B := B) (Matrix.of W)ᵀ x y

namespace Reflections

variable {B : Mat 4}

theorem future_pos (hb : B.IsSymm) (hn : Nonnegative B) (hi : IndexOne B)
    (hp : ∀ i, 0 < B i i) {x : Vec 4} (hx : B.toBilin'Aux x x = 0) {i : Fin 4}
    (hi' : 0 < B.toBilin'Aux (unitVec i) x) (j : Fin 4) :
    0 < B.toBilin'Aux (unitVec j) x := by
  have he (k : Fin 4) : 0 < B.toBilin'Aux (unitVec k) (unitVec k) := by
    rw [pairing_unitVec]
    exact hp _
  refine lt_of_le_of_ne (hi.future_pair hb (he i) (hn.units i j) ⟨hx.ge,hi'.le⟩) ?_
  intro h
  exact hi'.ne' ((pairing_symm hb _ _).trans (hi.radical hb (he j) hx.ge h.symm _))

/-- Four cyclic sums of coordinate vectors with a parameter on the closing pair. -/
def cyclic (t : ℝ) : Fin 4 → Vec 4 :=
  ![unitVec 0 + unitVec 1, unitVec 1 + unitVec 2, unitVec 2 + unitVec 3, unitVec 3 + t • unitVec 0]

theorem cyclic_nonneg {t : ℝ} (ht : 0 ≤ t) (i j : Fin 4) : 0 ≤ cyclic t i j := by
  fin_cases i
  · exact add_nonneg (unitVec_nonneg 0 j) (unitVec_nonneg 1 j)
  · exact add_nonneg (unitVec_nonneg 1 j) (unitVec_nonneg 2 j)
  · exact add_nonneg (unitVec_nonneg 2 j) (unitVec_nonneg 3 j)
  · exact add_nonneg (unitVec_nonneg 3 j) (mul_nonneg ht (unitVec_nonneg 0 j))

namespace Cycle

variable (P : Cycle B)

/-- The four vectors of the configuration indexed by Fin 4. -/
def W (i : Fin 4) := P.w i.val
/-- Gram matrix of the four configuration vectors for the form B. -/
def G := gram B P.W

theorem positive (hb : B.IsSymm) (hn : Nonnegative B) (hi : IndexOne B)
    (hp : ∀ i, 0 < B i i) (h0 : 0 < B.toBilin'Aux (unitVec 0) (P.w 0))
    (k : ℕ) (hk : k ≤ 4) (i : Fin 4) : 0 < B.toBilin'Aux (unitVec i) (P.w k) := by
  induction k generalizing i with
  | zero => exact future_pos hb hn hi hp (P.null hb _ hk) h0 i
  | succ k ih =>
    let j : Fin 4 := ⟨k,hk⟩
    have hstep := congrArg (B.toBilin'Aux (unitVec j)) (P.step j)
    rw [map_add, map_smul, smul_eq_mul, pairing_unitVec, ← P.height] at hstep
    have hp' := ih (by omega) j
    have h : 0 < B.toBilin'Aux (unitVec j) (P.w (k+1)) := by
      change 0 < B.toBilin'Aux (unitVec j) (P.w (j.val+1))
      change 0 < B.toBilin'Aux (unitVec j) (P.w j.val) at hp'
      linarith only [hstep, hp']
    exact future_pos hb hn hi hp (P.null hb _ hk) h i

theorem coefficients_pos (hb : B.IsSymm) (hn : Nonnegative B) (hi : IndexOne B)
    (hp : ∀ i, 0 < B i i) (h0 : 0 < B.toBilin'Aux (unitVec 0) (P.w 0))
    (i : Fin 4) : 0 < P.c i := by
  have h := P.positive hb hn hi hp h0 i.val i.isLt.le i
  exact pos_of_mul_pos_left (by rw [← P.height]; exact mul_pos (by norm_num) h) (hp i).le

theorem G_null (hb : B.IsSymm) (i : Fin 4) : P.G i i = 0 :=
  P.null hb i.val i.isLt.le

theorem G_nonneg (hb : B.IsSymm) (hn : Nonnegative B) (hi : IndexOne B)
    (hp : ∀ i, 0 < B i i) (h0 : 0 < B.toBilin'Aux (unitVec 0) (P.w 0)) :
    Nonnegative P.G := by
  have he : 0 < B.toBilin'Aux (unitVec 0) (unitVec 0) := by rw [pairing_unitVec]; exact hp _
  have hf (i : Fin 4) : Future B (unitVec 0) (P.W i) :=
    ⟨(P.G_null hb i).ge, (P.positive hb hn hi hp h0 i.val i.isLt.le 0).le⟩
  exact fun i j => hi.future_pair hb he (hf i) (hf j)

theorem G_pos (hb : B.IsSymm) (hn : Nonnegative B) (hi : IndexOne B)
    (hp : ∀ i, 0 < B i i) (h0 : 0 < B.toBilin'Aux (unitVec 0) (P.w 0)) :
    0 < P.G 0 1 := by
  have hw : P.w 1 = P.c 0 • unitVec 0 - P.w 0 := eq_sub_of_add_eq' (P.step 0)
  change 0 < B.toBilin'Aux (P.w 0) (P.w 1)
  rw [hw, map_sub, map_smul, smul_eq_mul, P.null hb 0 (by omega), sub_zero, pairing_symm hb]
  exact mul_pos (P.coefficients_pos hb hn hi hp h0 _) h0

theorem W_mul_cyclic (i : Fin 4) : (Matrix.of P.W)ᵀ *ᵥ cyclic P.t i = P.c i • unitVec i := by
  have he (k : Fin 4) : (Matrix.of P.W)ᵀ *ᵥ unitVec k = P.W k := by
    rw [unitVec, mulVec_single_one]
    rfl
  rw [← P.step]
  fin_cases i
  · change (Matrix.of P.W)ᵀ *ᵥ (unitVec 0 + unitVec 1) = _
    rw [mulVec_add, he, he]
    rfl
  · change (Matrix.of P.W)ᵀ *ᵥ (unitVec 1 + unitVec 2) = _
    rw [mulVec_add, he, he]
    rfl
  · change (Matrix.of P.W)ᵀ *ᵥ (unitVec 2 + unitVec 3) = _
    rw [mulVec_add, he, he]
    rfl
  · change (Matrix.of P.W)ᵀ *ᵥ (unitVec 3 + P.t • unitVec 0) = P.w 3 + P.w 4
    rw [mulVec_add, he, mulVec_smul, he, P.last]
    rfl

theorem cyclic_gram (i j : Fin 4) :
    gram P.G (cyclic P.t) i j = P.c i * P.c j * B i j := by
  rw [gram_apply, G, gram_pair, P.W_mul_cyclic, P.W_mul_cyclic]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, pairing_unitVec, mul_assoc, mul_left_comm]

end Cycle
end Reflections
end Planar

end
end Cyclic

/-! # Realization on a product-equality stratum away from the boundary -/

@[expose] public section CyclicEquality
noncomputable section
open Matrix Finset
namespace Planar.Reflections

variable {B : Mat 4}

/-- Alternating sum of the three opposite-entry products. -/
def pf (A : Mat 4) := X A - Y A + Z A

theorem pf_zero : pf B = 0 ↔ Y B = X B + Z B := by unfold pf; constructor <;> intro h <;> linarith

theorem pf_cyclic (hb : B.IsSymm) (hz : ∀ i, B i i = 0) (t : ℝ) :
    pf (gram B (cyclic t)) = (1+t) * pf B := by
  simp only [pf, X, Y, Z, gram_apply,
    show cyclic t 0 = unitVec 0 + unitVec 1 from rfl,
    show cyclic t 1 = unitVec 1 + unitVec 2 from rfl,
    show cyclic t 2 = unitVec 2 + unitVec 3 from rfl,
    show cyclic t 3 = unitVec 3 + t • unitVec 0 from rfl,
    map_add, map_smul, LinearMap.add_apply, smul_eq_mul,
    pairing_unitVec, hz, symm_entry hb 1 0, symm_entry hb 2 0, symm_entry hb 3 0]
  ring

theorem Cycle.pf_transfer (P : Cycle B) :
    pf (gram P.G (cyclic P.t)) = P.c 0 * P.c 1 * P.c 2 * P.c 3 * pf B := by
  simp only [pf, X, Y, Z, P.cyclic_gram]
  ring

theorem Cycle.realized (P : Cycle B) (hb : B.IsSymm) (hn : Nonnegative B) (hi : IndexOne B)
    (hp : ∀ i, 0 < B i i) (h0 : 0 < B.toBilin'Aux (unitVec 0) (P.w 0))
    (he : Y B = X B + Z B) : FourDirections B := by
  have hg : P.G.IsSymm := gram_symm hb _
  have hf := P.pf_transfer
  rw [pf_cyclic hg (P.G_null hb), pf_zero.mpr he, mul_zero] at hf
  have hpf := (mul_eq_zero.mp hf).resolve_left (add_pos zero_lt_one P.pos).ne'
  have hseg := hollow_equality hg (P.G_nonneg hb hn hi hp h0) (P.G_null hb)
    (P.G_pos hb hn hi hp h0) (pf_zero.mp hpf)
  have hr := FourDirections.of_hollow hseg (P.G_null hb)
  have hc := P.coefficients_pos hb hn hi hp h0
  apply (hr.pullback (cyclic P.t) (cyclic_nonneg P.pos.le)).of_gram
    (fun i => (P.c i)⁻¹ • unitVec i)
  · exact fun i j => mul_nonneg (inv_nonneg.mpr (hc i).le) (unitVec_nonneg _ _)
  · intro i j
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, pairing_unitVec, P.cyclic_gram]
    have hi' := (hc i).ne'
    have hj' := (hc j).ne'
    field_simp

theorem nonsingular_positive (hb : B.IsSymm) (hn : Nonnegative B) (hi : IndexOne B)
    (hne : B.det ≠ 0) (hp : ∀ i, 0 < B i i) (he : TriangleEquality B) : FourDirections B := by
  obtain ⟨φ,hφ⟩ := equality_relabel hb he
  have hd : (B.submatrix φ φ).det ≠ 0 := by rwa [det_submatrix_equiv_self]
  have hp' (i) : 0 < (B.submatrix φ φ) i i := hp _
  obtain ⟨P⟩ := cycle_exists (symm_reindex hb φ) (hn.reindex φ) (hi.reindex φ) hd hp'
  obtain ⟨Q,hq⟩ := P.orient (symm_reindex hb φ) (hi.reindex φ) hd hp'
  exact FourDirections.of_reindex φ
    (Q.realized (symm_reindex hb φ) (hn.reindex φ) (hi.reindex φ) hp' hq hφ)

end Planar.Reflections

end
end CyclicEquality

/-! # Closedness and index-preserving scalar perturbations -/

@[expose] public section Shift
noncomputable section
open Matrix Finset Filter Topology
namespace Planar

variable {n : ℕ} {B : Mat n}

theorem IndexOne.shift (hb : B.IsHermitian) (hi : IndexOne B) {s : ℝ}
    (hs : ∀ i, hb.eigenvalues i + s ≠ 0 ∧ (0 < hb.eigenvalues i + s → 0 < hb.eigenvalues i)) :
    IndexOne (B + s • 1) ∧ (B + s • 1).det ≠ 0 := by
  let U : Mat n := hb.eigenvectorUnitary
  let d : Vec n := fun i => hb.eigenvalues i + s
  have hu : U * Uᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose, U] using Unitary.coe_mul_star_self hb.eigenvectorUnitary
  have hspec : U * Matrix.diagonal hb.eigenvalues * Uᵀ = B := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, U] using
      hb.spectral_theorem.symm
  have hdiag : Matrix.diagonal d = Matrix.diagonal hb.eigenvalues + s • (1 : Mat n) := by
    ext i j
    by_cases he : i = j
    · subst j
      simp [d]
    · simp [he]
  have he : U * Matrix.diagonal d * Uᵀ = B + s • 1 := by
    rw [hdiag, mul_add, add_mul, hspec, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hu]
  have hd : IndexOne (Matrix.diagonal d) := by
    rw [IndexOne.diagonal]
    refine le_trans (card_le_card ?_) ((IndexOne.iff_eigenvalues hb).mp hi)
    intro i h
    exact mem_filter.mpr ⟨mem_univ _, (hs i).2 (mem_filter.mp h).2⟩
  constructor
  · have hh := hd.congr Uᵀ
    rwa [transpose_transpose, he] at hh
  · have hu' : U.det * Uᵀ.det = 1 := by rw [← det_mul, hu, det_one]
    rw [← he, det_mul, det_mul, mul_right_comm, hu', one_mul, det_diagonal]
    exact prod_ne_zero_iff.mpr fun i _ => (hs i).1

theorem eventually_indexOne_shift (hb : B.IsSymm) (hn : Nonnegative B) (hi : IndexOne B)
    (hp : B.det = 0 → ∀ i, 0 < B i i) :
    ∃ c : ℝ, ∀ᶠ ε in 𝓝[>] (0:ℝ), let A := B + (c*ε) • 1
      A.IsSymm ∧ Nonnegative A ∧ IndexOne A ∧ A.det ≠ 0 ∧ ∀ i, 0 < A i i := by
  classical
  let c : ℝ := if B.det = 0 then -1 else 1
  let h := Matrix.isHermitian_iff_isSymm.mpr hb
  have he (i) : ∀ᶠ ε in 𝓝[>] (0:ℝ), h.eigenvalues i + c*ε ≠ 0 ∧
      (0 < h.eigenvalues i + c*ε → 0 < h.eigenvalues i) := by
    rcases lt_trichotomy (h.eigenvalues i) 0 with hneg | hz | hpos
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (neg_pos.mpr hneg)),
        self_mem_nhdsWithin] with ε hε hε'
      change ε < -h.eigenvalues i at hε
      change 0 < ε at hε'
      have hh : h.eigenvalues i + c*ε < 0 := by unfold c; split <;> linarith
      exact ⟨hh.ne, fun hh' => False.elim (hh'.not_ge hh.le)⟩
    · have hd : B.det = 0 := by rw [← eigen_prod h]; exact prod_eq_zero (mem_univ _) hz
      filter_upwards [self_mem_nhdsWithin] with ε hε
      change 0 < ε at hε
      simp [c, hd, hz, hε.ne', hε.not_gt]
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hpos),
        self_mem_nhdsWithin] with ε hε hε'
      change ε < h.eigenvalues i at hε
      change 0 < ε at hε'
      have hh : 0 < h.eigenvalues i + c*ε := by unfold c; split <;> linarith
      exact ⟨hh.ne', fun _ => hpos⟩
  have hdiag (i) : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < (B + (c*ε) • 1) i i := by
    by_cases hd : B.det = 0
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (hp hd i))] with ε hε
      change ε < B i i at hε
      simp [c, hd]
      linarith
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      change 0 < ε at hε
      simpa [c, hd] using add_pos_of_nonneg_of_pos (hn i i) hε
  refine ⟨c, ?_⟩
  filter_upwards [eventually_all.mpr he, eventually_all.mpr hdiag] with ε hs hd
  obtain ⟨hi', hne⟩ := hi.shift h hs
  refine ⟨?_, ?_, hi', hne, hd⟩
  · simp [Matrix.IsSymm, hb.eq]
  · intro i j
    by_cases hij : i = j
    · subst j
      exact (hd i).le
    · simpa [Matrix.one_apply, hij] using hn i j

end Planar

end
end Shift

/-! # Null coordinates for a singular four-body matrix

The two-dimensional space spanned by a null pair has a nonpositive
orthogonal complement. The determinant assumption makes the Gram form
on this complement have rank at most one. We obtain the coordinates
`h z' + z h' - x x'` directly, even if more than one dimension is lost.
-/

@[expose] public section NullFrame
noncomputable section
open Matrix Finset
namespace Planar

variable {B : Mat 4}

/-- Normalized pair of null vectors for a symmetric index-one form. -/
structure NullFrame (B : Mat 4) where
  /-- First null vector of the frame. -/
  w : Vec 4
  /-- Second null vector paired to one with the first. -/
  v : Vec 4
  ww : B.toBilin'Aux w w = 0
  vv : B.toBilin'Aux v v = 0
  wv : B.toBilin'Aux w v = 1
  symm : B.IsSymm
  index : IndexOne B

namespace NullFrame
variable (P : NullFrame B)

theorem vw : B.toBilin'Aux P.v P.w = 1 := (pairing_symm P.symm _ _).trans P.wv

/-- Simultaneous orthogonality to both vectors of the null frame. -/
def perp (x : Vec 4) : Prop := B.toBilin'Aux P.w x = 0 ∧ B.toBilin'Aux P.v x = 0

/-- Component remaining after removing both null-frame coordinates. -/
def residual (x : Vec 4) :=
  x - B.toBilin'Aux P.v x • P.w - B.toBilin'Aux P.w x • P.v

theorem residual_perp (x : Vec 4) : P.perp (P.residual x) := by
  simp only [perp, residual, map_sub, map_smul, smul_eq_mul, P.ww, P.vv, P.wv, P.vw]
  simp

theorem residual_pair (x y : Vec 4) :
    B.toBilin'Aux (P.residual x) (P.residual y) = B.toBilin'Aux x y -
      (B.toBilin'Aux P.v x * B.toBilin'Aux P.w y +
        B.toBilin'Aux P.w x * B.toBilin'Aux P.v y) := by
  simp only [residual, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, pairing_symm P.symm x P.w, pairing_symm P.symm x P.v, P.ww, P.vv, P.wv, P.vw]
  ring

theorem nonpos {x : Vec 4} (hx : P.perp x) : B.toBilin'Aux x x ≤ 0 := by
  apply P.index.orth P.symm (x := P.w + P.v)
  · simp only [map_add, LinearMap.add_apply, P.ww, P.vv, P.wv, P.vw]
    norm_num
  · rw [map_add, LinearMap.add_apply, hx.1, hx.2, zero_add]

theorem dependent (hd : B.det = 0) {x y : Vec 4} (hx : P.perp x) (hy : P.perp y) :
    B.toBilin'Aux x x * B.toBilin'Aux y y = B.toBilin'Aux x y ^ 2 := by
  have hz : (gram B ![P.w,P.v,x,y]).det = 0 := by
    rw [gram_eq, det_mul, det_mul, hd, mul_zero, zero_mul]
  rw [Matrix.det_succ_row_zero] at hz
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.det_fin_three, submatrix_apply,
    gram_apply, Matrix.cons_val_zero, Matrix.cons_val_succ, P.ww, P.wv, hx.1, hy.1, zero_mul,
    mul_zero, add_zero, zero_add] at hz
  norm_num [-Matrix.toBilin'Aux_eq, show (1 : Fin 4).succAbove 2 = 3 from rfl, P.vw, hx.2, hy.2,
    pairing_symm P.symm y x] at hz
  linarith

theorem negative_factor (hd : B.det = 0) :
    ∃ d : Vec 4 → ℝ, ∀ x y, P.perp x → P.perp y → B.toBilin'Aux x y = -(d x * d y) := by
  by_cases hn : ∃ u, P.perp u ∧ B.toBilin'Aux u u < 0
  · obtain ⟨u,hu,hu'⟩ := hn
    let a := Real.sqrt (-(B.toBilin'Aux u u))
    have ha : a ^ 2 = -(B.toBilin'Aux u u) := Real.sq_sqrt (neg_nonneg.mpr hu'.le)
    have hap : 0 < a := Real.sqrt_pos.mpr (neg_pos.mpr hu')
    refine ⟨fun x => B.toBilin'Aux u x / a, fun x y hx hy => ?_⟩
    have hs : P.perp (x+y) := by simp only [perp, map_add, hx.1, hx.2, hy.1, hy.2, zero_add,
      and_self]
    have he := P.dependent hd hu hs
    simp only [map_add, LinearMap.add_apply, pairing_symm P.symm y x] at he
    field_simp
    rw [ha]
    linarith only [he, P.dependent hd hu hx, P.dependent hd hu hy]
  · push Not at hn
    refine ⟨fun _ => 0, fun x y hx hy => ?_⟩
    have hx' := le_antisymm (P.nonpos hx) (hn x hx)
    have hxy := P.dependent hd hx hy
    rw [hx', zero_mul] at hxy
    rw [eq_zero_of_pow_eq_zero hxy.symm]
    simp

end NullFrame

theorem null_coordinates (hb : B.IsSymm) (hi : IndexOne B) (hd : B.det = 0)
    (s j : Fin 4) (hs : B s s = 0) (hp : 0 < B s j) :
    ∃ z d : Vec 4, ∀ k l, B k l = B s k * z l + z k * B s l - d k * d l := by
  let v := (B s j)⁻¹ • unitVec j - (B j j / (2 * (B s j)^2)) • unitVec s
  have hv : B.toBilin'Aux v v = 0 := by
    simp only [v, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      pairing_unitVec, symm_entry hb j s, hs]
    field_simp
    ring
  have hvs : B.toBilin'Aux (unitVec s) v = 1 := by
    simp only [v, map_sub, map_smul, smul_eq_mul, pairing_unitVec, hs]
    field_simp
    ring
  let P : NullFrame B := ⟨unitVec s,v,(pairing_unitVec _ _).trans hs,hv,hvs,hb,hi⟩
  obtain ⟨d,hd'⟩ := P.negative_factor hd
  refine ⟨fun k => B.toBilin'Aux P.v (unitVec k), fun k => d (P.residual (unitVec k)),
    fun k l => ?_⟩
  have h := hd' _ _ (P.residual_perp (unitVec k)) (P.residual_perp (unitVec l))
  rw [P.residual_pair, show P.w = unitVec s from rfl, pairing_unitVec, pairing_unitVec,
    pairing_unitVec] at h
  linarith only [h]

end Planar

end
end NullFrame

/-! # Interpolation between two null directions

In the coordinates of `NullFrame`, the normalized null curve is
(1, x, x²/2). Two points of this curve and the distinguished vertical
null vector give a three-segment realization of every vector above
their chord.
-/

@[expose] public section Chord
noncomputable section
open Matrix Finset
namespace Planar

variable {n : ℕ} {B : Mat n}

theorem interpolate {l r h d : ℝ} (hh : 0 ≤ h) (hl : l * h ≤ d) (hr : d ≤ r * h) :
    ∃ p q : ℝ, 0 ≤ p ∧ 0 ≤ q ∧ p + q = h ∧ l*p + r*q = d := by
  rcases lt_or_ge l r with hlt | hle
  · have hpos := sub_pos.mpr hlt
    refine ⟨(r * h-d)/(r-l), (d-l*h)/(r-l), div_nonneg (sub_nonneg.mpr hr) hpos.le,
      div_nonneg (sub_nonneg.mpr hl) hpos.le, ?_, ?_⟩ <;> field_simp <;> ring
  · exact ⟨h,0,hh,le_rfl,add_zero _, by linarith [mul_le_mul_of_nonneg_right hle hh]⟩

theorem chord_realize (h z d : Vec n) (l r : ℝ)
    (he : ∀ i j, B i j = h i * z j + z i * h j - d i * d j)
    (hh : ∀ i, 0 ≤ h i) (hl : ∀ i, l * h i ≤ d i) (hr : ∀ i, d i ≤ r * h i)
    (hc : ∀ i, 0 ≤ 2 * z i - (l + r) * d i + l * r * h i) : FourDirections B := by
  choose p q hp hq hs hd using fun i => interpolate (hh i) (hl i) (hr i)
  let w (i : Fin n) := z i - ((l+r)*d i - l*r * h i)/2
  let t := (r-l)^2/2
  have ht : 0 ≤ t := by unfold t; positivity
  let A : Mat 3 := !![0,1,1;1,0,t;1,t,0]
  have hA : FourDirections A := by
    apply ThreeForms.fourDirections
    apply ThreeForms.hollow
    · ext i j
      fin_cases i <;> fin_cases j <;> rfl
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [A, ht]
    · intro i
      fin_cases i <;> rfl
  apply hA.of_gram (fun i => ![w i,p i,q i])
  · intro i j
    fin_cases j
    · change 0 ≤ w i
      unfold w
      linarith only [hc i]
    · exact hp _
    · exact hq _
  · intro i j
    rw [pairing_sum, he]
    simp [Fin.sum_univ_three, A, w, t, ← hs i, ← hs j, ← hd i, ← hd j]
    ring

variable {A : Mat 4} {s : Fin 4}

theorem chord_bound (hb : A.IsSymm) (hn : Nonnegative A) (ht : Triangle A)
    (hs : A s s = 0) (z d : Vec 4)
    (he : ∀ i j, A i j = A s i * z j + z i * A s j - d i * d j)
    (a b : Fin 4) (ha : 0 < A s a) (hb' : 0 < A s b)
    (l r : ℝ) (hl : d a = l * A s a) (hr : d b = r * A s b) (hlt : l < r) (i : Fin 4) :
    0 ≤ 2*z i - (l+r)*d i + l*r*A s i := by
  have has : a ≠ s := fun hh => ha.ne (hs.symm.trans (congrArg (A s) hh.symm))
  have hbs : b ≠ s := fun hh => hb'.ne (hs.symm.trans (congrArg (A s) hh.symm))
  have hab : a ≠ b := by
    rintro rfl
    exact hlt.ne (mul_right_cancel₀ ha.ne' (hl.symm.trans hr))
  have htri : A s i * A a b ≤ A s a * A i b + A s b * A i a := by
    by_cases hsi : s = i
    · subst i
      rw [hs,zero_mul]
      exact add_nonneg (mul_nonneg ha.le hb'.le) (mul_nonneg hb'.le ha.le)
    by_cases hia : i = a
    · subst i
      exact le_add_of_nonneg_right (mul_nonneg hb'.le (hn _ _))
    by_cases hib : i = b
    · subst i
      rw [symm_entry hb b a]
      exact le_add_of_nonneg_left (mul_nonneg ha.le (hn _ _))
    exact ht.distinct hb hsi (Ne.symm has) (Ne.symm hbs) hia hib hab
  rw [he a b, he i b, he i a, hl, hr] at htri
  apply nonneg_of_mul_nonneg_right _ (mul_pos ha hb')
  linarith only [htri]

end Planar

end
end Chord

/-! # Singular four-body matrices with a null diagonal entry -/

@[expose] public section SingularNull
noncomputable section
open Matrix Finset
open VolumePolynomials.PlanarMixedForm
namespace Planar

variable {B : Mat 4} {s : Fin 4}

theorem four_zero_row (hb : B.IsSymm) (hn : Nonnegative B) (hi : IndexOne B)
    (hz : ∀ i, B s i = 0) : FourDirections B := by
  have hf := ThreeForms.index_one (symm_reindex hb s.succAbove)
    (hn.reindex _) (hi.reindex _)
  apply hf.fourDirections.of_gram (s.insertNth 0 (fun i : Fin 3 => unitVec i))
  · intro i j
    cases i using Fin.succAboveCases s
    · simp
    · simpa only [Fin.insertNth_apply_succAbove] using unitVec_nonneg _ j
  · intro i j
    have hz' (i) : B i s = 0 := (symm_entry hb _ _).trans (hz i)
    cases i using Fin.succAboveCases s <;> cases j using Fin.succAboveCases s
    · simp [hz]
    · simp [hz]
    · simp [hz']
    · simp only [Fin.insertNth_apply_succAbove, pairing_unitVec, submatrix_apply]

theorem singular_null (hb : B.IsSymm) (hn : Nonnegative B) (hi : IndexOne B)
    (hd : B.det = 0) (ht : Triangle B) (hs : B s s = 0) : FourDirections B := by
  classical
  by_cases h0 : ∀ j, B s j = 0
  · exact four_zero_row hb hn hi h0
  obtain ⟨j, hj⟩ := not_forall.mp h0
  have hp : 0 < B s j := (hn s j).lt_of_ne (Ne.symm hj)
  obtain ⟨z,d,he⟩ := null_coordinates hb hi hd s j hs hp
  have hz (i : Fin 4) (h : B s i = 0) : d i = 0 ∧ 0 ≤ z i := by
    have hii := hn i i
    rw [he i i, h, zero_mul, mul_zero, zero_add, zero_sub] at hii
    have hd' : d i = 0 := by nlinarith only [hii]
    have hij := hn i j
    rw [he i j, h, hd', zero_mul, zero_mul, zero_add, sub_zero] at hij
    exact ⟨hd', nonneg_of_mul_nonneg_left hij hp⟩
  let S := univ.filter fun k => 0 < B s k
  have hS : S.Nonempty := ⟨j, mem_filter.mpr ⟨mem_univ _,hp⟩⟩
  let x i := d i / B s i
  obtain ⟨a,haS,hmin⟩ := S.exists_min_image x hS
  obtain ⟨b,hbS,hmax⟩ := S.exists_max_image x hS
  have ha := (mem_filter.mp haS).2
  have hb' := (mem_filter.mp hbS).2
  have hl (i : Fin 4) : x a * B s i ≤ d i := by
    rcases (hn s i).eq_or_lt with h | h
    · rw [← h, (hz i h.symm).1, mul_zero]
    · exact (le_div_iff₀ h).mp (hmin i (mem_filter.mpr ⟨mem_univ _,h⟩))
  have hr (i : Fin 4) : d i ≤ x b * B s i := by
    rcases (hn s i).eq_or_lt with h | h
    · rw [← h, (hz i h.symm).1, mul_zero]
    · exact (div_le_iff₀ h).mp (hmax i (mem_filter.mpr ⟨mem_univ _,h⟩))
  apply chord_realize (B s) z d (x a) (x b) he (hn s) hl hr
  rcases (hmin b hbS).eq_or_lt with h | h
  · intro i
    have hdi : d i = x a * B s i := le_antisymm ((hr i).trans_eq (by rw [h])) (hl i)
    rcases (hn s i).eq_or_lt with hsi | hsi
    · rw [(hz i hsi.symm).1, ← hsi]
      linarith only [(hz i hsi.symm).2]
    have hii := hn i i
    rw [he i i, hdi] at hii
    rw [← h, hdi]
    apply nonneg_of_mul_nonneg_right _ hsi
    linarith only [hii]
  · exact chord_bound hb hn ht hs z d he a b ha hb' _ _
      (div_mul_cancel₀ _ ha.ne').symm (div_mul_cancel₀ _ hb'.ne').symm h

end Planar

end
end SingularNull

/-! # Four-body realization on the triangle equalities -/

@[expose] public section Equality
noncomputable section
open Matrix Finset Filter Topology
namespace Planar

variable {B : Mat 4}

theorem TriangleEquality.triangle (he : TriangleEquality B) (hn : Nonnegative B) :
    Triangle B := by
  have hx : 0 ≤ X B := mul_nonneg (hn _ _) (hn _ _)
  have hy : 0 ≤ Y B := mul_nonneg (hn _ _) (hn _ _)
  have hz : 0 ≤ Z B := mul_nonneg (hn _ _) (hn _ _)
  rcases he with h | h | h <;> unfold Triangle <;> constructor <;>
    first | linarith | (constructor <;> linarith)

theorem TriangleEquality.shift (he : TriangleEquality B) (s : ℝ) :
    TriangleEquality (B + s • 1) := by
  norm_num [TriangleEquality, X, Y, Z, Matrix.one_apply] at he ⊢
  exact he

theorem TriangleEquality.realize (he : TriangleEquality B) (hb : B.IsSymm)
    (hn : Nonnegative B) (hi : IndexOne B) : FourDirections B := by
  by_cases hp : B.det = 0 → ∀ i, 0 < B i i
  · obtain ⟨c,hc⟩ := eventually_indexOne_shift hb hn hi hp
    have hlim : Tendsto (fun ε : ℝ => B + (c*ε) • 1) (𝓝[>] 0) (𝓝 B) := by
      have ht : Continuous (fun ε : ℝ => B + (c*ε) • 1) := by fun_prop
      simpa using (ht.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
    apply FourDirections.of_tendsto hlim
    filter_upwards [hc] with ε hε
    obtain ⟨hs, hn', hi', hd, hp'⟩ := hε
    exact Reflections.nonsingular_positive hs hn' hi' hd hp' (he.shift _)
  · push Not at hp
    obtain ⟨hd, i, hi'⟩ := hp
    exact singular_null hb hn hi hd (he.triangle hn) (le_antisymm hi' (hn i i))

/-- Proposition 3.5, equality case. -/
theorem four_equality (hb : B.IsSymm) (hn : Nonnegative B) (he : TriangleEquality B) :
    IsMixedArea B ↔ AtMostOnePositive B :=
  ⟨fun h => h.one_positive hb (by decide),
    fun h => (he.realize hb hn ((indexOne_iff hb).mpr h)).isMixed⟩

end Planar

end
end Equality

/-! # The singular four-body stratum

We use a shear of a single column, keeping the determinant zero. Stop at
the first null vector or at a product equality. The inverse shear uses
nonnegative coefficients, so it lifts any realization at the endpoint.
-/

@[expose] public section Four
noncomputable section
open Matrix Finset
namespace Planar

variable {B : Mat 4}

theorem triangle_path {C : ℝ → Mat 4} {a : ℝ} (ha : 0 ≤ a)
    (hc : ∀ i j, Continuous fun t => C t i j)
    (h0 : Triangle (C 0)) (he : ¬ Triangle (C a)) :
    ∃ t ∈ Set.Icc (0:ℝ) a, TriangleEquality (C t) := by
  have haux (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
      (hl : f 0 ≤ g 0) (hr : g a < f a) : ∃ t ∈ Set.Icc (0:ℝ) a, f t = g t := by
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc ha (hf.sub hg).continuousOn
      (show (0:ℝ) ∈ Set.Icc _ _ from ⟨sub_nonpos.mpr hl, sub_nonneg.mpr hr.le⟩)
    exact ⟨t, ht, sub_eq_zero.mp he⟩
  have hx : Continuous fun t => X (C t) := (hc _ _).mul (hc _ _)
  have hy : Continuous fun t => Y (C t) := (hc _ _).mul (hc _ _)
  have hz : Continuous fun t => Z (C t) := (hc _ _).mul (hc _ _)
  rcases le_or_gt (X (C a)) (Y (C a) + Z (C a)) with hx' | hx'
  · rcases le_or_gt (Y (C a)) (X (C a) + Z (C a)) with hy' | hy'
    · have hz' : X (C a) + Y (C a) < Z (C a) :=
        lt_of_not_ge fun h => he ⟨hx', hy', h⟩
      obtain ⟨t, ht, hh⟩ := haux _ _ hz (hx.add hy) h0.2.2 hz'
      exact ⟨t,ht,Or.inr (Or.inr hh)⟩
    · obtain ⟨t, ht, hh⟩ := haux _ _ hy (hx.add hz) h0.2.1 hy'
      exact ⟨t,ht,Or.inr (Or.inl hh)⟩
  · obtain ⟨t, ht, hh⟩ := haux _ _ hx (hy.add hz) h0.1 hx'
    exact ⟨t,ht,Or.inl hh⟩

theorem singular_positive (hb : B.IsSymm) (hn : Nonnegative B) (hi : IndexOne B)
    (hd : B.det = 0) (ht : Triangle B) (hp : ∀ i, 0 < B i i) :
    FourDirections B := by
  have hp' : 0 < B 0 1 := by
    rcases (hn 0 1).eq_or_lt with h | h
    · have hh := hi.minor hb hn 0 1
      rw [← h, zero_pow (by decide)] at hh
      exact False.elim ((mul_pos (hp _) (hp _)).not_ge hh)
    · exact h
  obtain ⟨a, ha, hz, hpos⟩ := hi.null_step hb hn 0 1 (hp _) hp'
  let r (t : ℝ) (k : Fin 4) := if k = 0 then t else 0
  let V (t : ℝ) (k : Fin 4) := unitVec k - r t k • unitVec 1
  let C (t : ℝ) := gram B (V t)
  have hs (t) : (C t).IsSymm := gram_symm hb _
  have hc (k l) : Continuous fun t => C t k l := by
    simp only [C, gram_apply, V, r, map_sub, map_smul, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, pairing_unitVec]
    split_ifs <;> fun_prop
  have hc0 : C 0 = B := by
    ext i j
    simp only [C, gram_apply, V, r, ite_self, zero_smul, sub_zero, pairing_unitVec]
  have hca : C a 0 0 = 0 := by simpa [C, gram_apply, V, r] using hz
  have hnn (t : ℝ) (hle : t ≤ a) : Nonnegative (C t) := by
    have hv : V t 0 = V a 0 + (a-t) • unitVec 1 := by simp [V,r]; module
    have hrow (j : Fin 4) : 0 ≤ B.toBilin'Aux (V t 0) (unitVec j) := by
      rw [hv, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
        smul_eq_mul, pairing_unitVec]
      exact add_nonneg (by simpa [V,r] using hpos j) (mul_nonneg (sub_nonneg.mpr hle) (hn _ _))
    have hr (j : Fin 4) : 0 ≤ C t 0 j := by
      by_cases hj : j = 0
      · subst j
        rw [show C t 0 0 = B.toBilin'Aux (V t 0) (V t 0) from rfl, hv]
        have hp1 : 0 ≤ B.toBilin'Aux (V a 0) (unitVec 1) := by simpa [V,r] using hpos 1
        have hp0 : B.toBilin'Aux (V a 0) (V a 0) = 0 := hca
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          smul_eq_mul, hp0, pairing_symm hb (unitVec 1) (V a 0), pairing_unitVec]
        have h1 := hn 1 1
        have h2 := sub_nonneg.mpr hle
        positivity
      · simpa [C, gram_apply, V, r, hj] using hrow j
    intro k l
    by_cases hk : k = 0
    · rw [hk]; exact hr _
    by_cases hl : l = 0
    · rw [hl, symm_entry (hs t)]; exact hr _
    simpa only [C, gram_apply, V, r, ite_eq_right hk, ite_eq_right hl, zero_smul, sub_zero,
      pairing_unitVec] using hn k l
  have hr (t : ℝ) (ht' : 0 ≤ t) (h : FourDirections (C t)) : FourDirections B := by
    apply h.of_gram (fun k => unitVec k + r t k • unitVec 1)
    · intro k l
      exact add_nonneg (unitVec_nonneg _ _) (mul_nonneg
        (show 0 ≤ r t k by unfold r; split <;> first | exact ht' | exact le_rfl)
          (unitVec_nonneg _ _))
    · intro k l
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        pairing_unitVec, C, gram_apply, V, show r t 1 = 0 by simp [r], zero_smul, sub_zero,
        map_sub, LinearMap.sub_apply]
      ring
  by_cases he : Triangle (C a)
  · have hd' : (C a).det = 0 := by rw [show C a = gram B (V a) from rfl, gram_eq,
      det_mul, det_mul, hd, mul_zero, zero_mul]
    exact hr a ha.le (singular_null (hs a) (hnn a le_rfl) (hi.pullback _) hd' he hca)
  · obtain ⟨t, ht', hh⟩ := triangle_path ha.le hc (by rwa [hc0]) he
    exact hr t ht'.1 (hh.realize (hs t) (hnn t ht'.2) (hi.pullback _))

theorem singular_realize (hb : B.IsSymm) (hn : Nonnegative B) (hi : IndexOne B)
    (hd : B.det = 0) (ht : Triangle B) : FourDirections B := by
  by_cases hp : ∀ i, 0 < B i i
  · exact singular_positive hb hn hi hd ht hp
  · push Not at hp
    obtain ⟨i,hi'⟩ := hp
    exact singular_null hb hn hi hd ht (le_antisymm hi' (hn i i))

/-- Proposition 3.5, singular case. -/
theorem four_singular (hb : B.IsSymm) (hn : Nonnegative B) (hd : B.det = 0) :
    IsMixedArea B ↔ AtMostOnePositive B ∧ Triangle B := by
  constructor
  · intro h
    exact ⟨h.one_positive hb (by decide), Realized.triangle ((isMixedArea_iff_matrix hb).mp h)⟩
  · rintro ⟨hi,ht⟩
    exact (singular_realize hb hn ((indexOne_iff hb).mpr hi) hd ht).isMixed

/-- Proposition 3.5. In either of the two cases, the index and the triangle
inequalities together characterize mixed-area matrices. -/
theorem four_criterion (hb : B.IsSymm) (hn : Nonnegative B)
    (hcase : B.det = 0 ∨ TriangleEquality B) :
    IsMixedArea B ↔ AtMostOnePositive B ∧ Triangle B := by
  rcases hcase with hd | he
  · exact four_singular hb hn hd
  · rw [four_equality hb hn he, and_iff_left (he.triangle hn)]

open VolumePolynomials.PlanarExtrusion VolumePolynomials.PlanarCorner

/-- Proposition 3.5, last sentence. The four segment generators are shared
by all four bodies. Each row gives the coefficients for a single body. -/
theorem four_directions (hb : B.IsSymm) (hn : Nonnegative B)
    (hcase : B.det = 0 ∨ TriangleEquality B) (h : IsMixedArea B) :
    ∃ (u : Fin 4 → Point) (V : Mat 4), (∀ i j, 0 ≤ V i j) ∧
      mixedMatrix (fun i => ∑ j, V i j • segmentBody (u j)) = B := by
  obtain ⟨hi, ht⟩ := (four_criterion hb hn hcase).mp h
  have hidx := (indexOne_iff hb).mpr hi
  apply FourDirections.sums
  rcases hcase with hd | he
  · exact singular_realize hb hn hidx hd ht
  · exact he.realize hb hn hidx

end Planar

end
end Four

end Papers.HeineShephard
