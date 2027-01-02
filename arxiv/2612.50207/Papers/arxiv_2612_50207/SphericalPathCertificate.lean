/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # A rational interval certificate for the spherical ridge path (Appendix B)

Each arithmetic expression has a real meaning and a computable rational enclosure.
The Boolean checks record all sign conditions used by interval multiplication and
division, and check each proposed square-root enclosure by squaring its endpoints.
-/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalPath

open Matrix Set

/-- Rational interval with a flag recording whether the enclosure is valid. -/
structure Box where
  /-- Lower endpoint. -/
  lo : ℚ
  /-- Upper endpoint. -/
  hi : ℚ
  /-- Validity flag for the interval calculation. -/
  ok : Bool := true

/-- Scalar expressions used in the interval computation. -/
inductive Expr where
  | arg
  | const (a : ℚ)
  | add (x y : Expr)
  | sub (x y : Expr)
  | mul (x y : Expr)
  | div (x y : Expr)
  | half (x : Expr)
  | sq (x : Expr)
  | sqrt (x : Expr)

/-- Real value of an expression at t. -/
noncomputable def Expr.value (t : ℝ) : Expr → ℝ
  | .arg => t
  | .const a => a
  | .add x y => x.value t + y.value t
  | .sub x y => x.value t - y.value t
  | .mul x y => x.value t * y.value t
  | .div x y => x.value t / y.value t
  | .half x => x.value t / 2
  | .sq x => (x.value t)^2
  | .sqrt x => Real.sqrt (x.value t)

/-- Rational lower approximation to the square root. -/
def sqrtFloor (a : ℚ) : ℚ :=
  (Nat.sqrt (a.num.toNat * 10^24 / a.den) : ℚ) / 10^12

/-- Interval evaluation of an expression. -/
def Expr.box (i : Box) : Expr → Box
  | .arg => i
  | .const a => ⟨a,a,true⟩
  | .add x y =>
    let u := x.box i; let v := y.box i
    ⟨u.lo+v.lo, u.hi+v.hi, u.ok && v.ok⟩
  | .sub x y =>
    let u := x.box i; let v := y.box i
    ⟨u.lo-v.hi, u.hi-v.lo, u.ok && v.ok⟩
  | .mul x y =>
    let u := x.box i; let v := y.box i
    ⟨u.lo*v.lo, u.hi*v.hi, u.ok && v.ok && decide (0 ≤ u.lo) && decide (0 ≤ v.lo)⟩
  | .div x y =>
    let u := x.box i; let v := y.box i
    ⟨u.lo/v.hi, u.hi/v.lo, u.ok && v.ok && decide (0 ≤ u.lo) && decide (0 < v.lo)⟩
  | .half x =>
    let u := x.box i
    ⟨u.lo/2, u.hi/2, u.ok⟩
  | .sq x =>
    let u := x.box i
    ⟨0, max (u.lo^2) (u.hi^2), u.ok⟩
  | .sqrt x =>
    let u := x.box i
    let l := sqrtFloor u.lo; let h := sqrtFloor u.hi + 1/10^12
    ⟨l,h,u.ok && decide (0 ≤ l) && decide (l^2 ≤ u.lo) &&
      decide (0 ≤ h) && decide (u.hi ≤ h^2)⟩

/-- Membership of a real value in the closed interval. -/
def Box.Contains (i : Box) (v : ℝ) : Prop := (i.lo : ℝ) ≤ v ∧ v ≤ (i.hi : ℝ)

theorem encloses (e : Expr) (i : Box) {t : ℝ} (ht : i.Contains t)
    (hok : (e.box i).ok = true) : (e.box i).Contains (e.value t) := by
  induction e with
  | arg => exact ht
  | const a => exact ⟨le_rfl, le_rfl⟩
  | add x y ix iy =>
    simp only [Expr.box, Bool.and_eq_true] at hok
    obtain ⟨xl,xh⟩ := ix hok.1
    obtain ⟨yl,yh⟩ := iy hok.2
    simpa only [Expr.box, Box.Contains, Expr.value, Rat.cast_add] using
      And.intro (add_le_add xl yl) (add_le_add xh yh)
  | sub x y ix iy =>
    simp only [Expr.box, Bool.and_eq_true] at hok
    obtain ⟨xl,xh⟩ := ix hok.1
    obtain ⟨yl,yh⟩ := iy hok.2
    simpa only [Expr.box, Box.Contains, Expr.value, Rat.cast_sub] using
      And.intro (sub_le_sub xl yh) (sub_le_sub xh yl)
  | mul x y ix iy =>
    simp only [Expr.box, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨hx,hy⟩,px⟩,py⟩ := hok
    obtain ⟨xl,xh⟩ := ix hx
    obtain ⟨yl,yh⟩ := iy hy
    have px' : 0 ≤ (((x.box i).lo : ℚ) : ℝ) := by exact_mod_cast px
    have py' : 0 ≤ (((y.box i).lo : ℚ) : ℝ) := by exact_mod_cast py
    simpa only [Expr.box, Box.Contains, Expr.value, Rat.cast_mul] using
      And.intro (mul_le_mul xl yl py' (px'.trans xl))
        (mul_le_mul xh yh (py'.trans yl) (px'.trans (xl.trans xh)))
  | div x y ix iy =>
    simp only [Expr.box, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨hx,hy⟩,px⟩,py⟩ := hok
    obtain ⟨xl,xh⟩ := ix hx
    obtain ⟨yl,yh⟩ := iy hy
    have px' : 0 ≤ (((x.box i).lo : ℚ) : ℝ) := by exact_mod_cast px
    have py' : 0 < (((y.box i).lo : ℚ) : ℝ) := by exact_mod_cast py
    simpa only [Expr.box, Box.Contains, Expr.value, Rat.cast_div] using
      And.intro (div_le_div₀ (px'.trans xl) xl (py'.trans_le yl) yh)
        (div_le_div₀ (px'.trans (xl.trans xh)) xh py' yl)
  | half x ix =>
    obtain ⟨xl,xh⟩ := ix hok
    simpa only [Expr.box, Box.Contains, Expr.value, Rat.cast_div, Rat.cast_ofNat] using
      And.intro (div_le_div_of_nonneg_right xl (by norm_num : (0:ℝ) ≤ 2))
        (div_le_div_of_nonneg_right xh (by norm_num : (0:ℝ) ≤ 2))
  | sq x ix =>
    obtain ⟨xl,xh⟩ := ix hok
    simp only [Expr.box, Box.Contains, Expr.value, Rat.cast_zero, Rat.cast_max, Rat.cast_pow]
    refine ⟨sq_nonneg _, ?_⟩
    by_cases h : 0 ≤ x.value t
    · exact (sq_le_sq' (by linarith) xh).trans (le_max_right _ _)
    · apply le_trans _ (le_max_left _ _)
      nlinarith [mul_nonneg (sub_nonneg.mpr xl) (show 0 ≤ -((x.box i).lo : ℝ) - x.value t by linarith)]
  | sqrt x ix =>
    simp only [Expr.box, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨hx,pl⟩,sl⟩,ph⟩,sh⟩ := hok
    obtain ⟨xl,xh⟩ := ix hx
    let l := sqrtFloor (x.box i).lo
    let h := sqrtFloor (x.box i).hi + 1/10^12
    have hl : (l : ℝ)^2 ≤ ((x.box i).lo : ℝ) := by exact_mod_cast sl
    have hh : ((x.box i).hi : ℝ) ≤ (h : ℝ)^2 := by exact_mod_cast sh
    have hp : 0 ≤ (h : ℝ) := by exact_mod_cast ph
    exact ⟨Real.le_sqrt_of_sq_le (hl.trans xl), (Real.sqrt_le_iff.mpr ⟨hp,xh.trans hh⟩)⟩

/-- The penalty pair and comparison point from Proposition B.1. -/
noncomputable def penalty (t : ℝ) : ℝ × ℝ := (t/5, 3*t/5)
/-- Trial value of the scalar coordinate along the path. -/
noncomputable def witness (t : ℝ) : ℝ := 1/(1+3*t/5)

/-- Smaller quadratic root in the scalar population equations. -/
noncomputable def z (γ l w : ℝ) : ℝ :=
  let a := 1+γ+l
  (a - Real.sqrt (a^2 - 4*γ + 4*l*w))/2

/-- Stability matrix at path parameter t and coordinate w. -/
noncomputable def stabilityAt (t w : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let x := z (1/5) (penalty t).1 w
  let y := z (3/5) (penalty t).2 w
  let b := w/(1+w)*(1-x)*(1-y)
  !![1/5-x^2, -b; -b, 3/5-y^2]

/-- Stability matrix evaluated at the trial coordinate. -/
noncomputable def stability (t : ℝ) := stabilityAt t (witness t)

/-- Critical squared correlation at the specified coordinate. -/
noncomputable def criticalAt (t w : ℝ) : ℝ :=
  let x := z (1/5) (penalty t).1 w
  let y := z (3/5) (penalty t).2 w
  (3/25)*(1+w)/(w*(1-x)*(1-y))

/-- Critical squared correlation evaluated at the trial coordinate. -/
noncomputable def critical (t : ℝ) := criticalAt t (witness t)

/-- Rational constant as a scalar expression. -/
abbrev c := Expr.const
/-- Expression for the trial coordinate. -/
def wExpr := (c 1).div ((c 1).add ((c (3/5)).mul .arg))
/-- Expression for the marginal solution at the trial coordinate. -/
def zExpr (g : ℚ) :=
  let l := (c g).mul .arg
  let a := ((c 1).add (c g)).add l
  let d := ((a.mul a).sub (c (4*g))).add (((c 4).mul l).mul wExpr)
  (a.sub d.sqrt).half

/-- First diagonal term in the determinant test. -/
def hxExpr := (c (1/5)).sub (zExpr (1/5)).sq
/-- Second diagonal term in the determinant test. -/
def hyExpr := (c (3/5)).sub (zExpr (3/5)).sq
/-- One minus the first marginal solution. -/
def ux := (c 1).sub (zExpr (1/5))
/-- One minus the second marginal solution. -/
def uy := (c 1).sub (zExpr (3/5))
/-- Expression for the off-diagonal factor in the determinant test. -/
def bExpr := (((wExpr.div ((c 1).add wExpr)).mul ux).mul uy)
/-- Expression for the determinant in the stability test. -/
def detExpr := (hxExpr.mul hyExpr).sub bExpr.sq
/-- Expression for the critical squared correlation. -/
def rcExpr := ((c (3/25)).mul ((c 1).add wExpr)).div ((wExpr.mul ux).mul uy)

/-- Closed interval between successive hundredths starting at k / 100. -/
def cell (k : ℕ) : Box := ⟨k/100, (k+1)/100, true⟩

/-- Boolean test of the interval bounds on a single cell. -/
def good (k : ℕ) : Bool :=
  let i := cell k
  let a := hxExpr.box i; let d := hyExpr.box i
  let h := detExpr.box i; let r := rcExpr.box i
  a.ok && d.ok && h.ok && r.ok &&
    decide (1696/10000 < a.lo) && decide (3957/10000 < d.lo) &&
    decide (72/10000 < h.lo) && decide (r.hi < 5493/10000)

theorem all_cells : (List.range 290).all (fun j ↦ good (10+j)) = true := by
  decide +kernel

theorem w_value (t : ℝ) : wExpr.value t = witness t := by
  norm_num [wExpr, Expr.value, witness]
  ring_nf

theorem z_value (g : ℚ) (t : ℝ) :
    (zExpr g).value t = z g (g*t) (witness t) := by
  simp only [zExpr, Expr.value, w_value, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_one, z, sq]

theorem values (t : ℝ) :
    hxExpr.value t = stability t 0 0 ∧ hyExpr.value t = stability t 1 1 ∧
    detExpr.value t = (stability t).det ∧ rcExpr.value t = critical t := by
  have hx : ((1/5 : ℚ) : ℝ)*t = t/5 := by push_cast; ring
  have hy : ((3/5 : ℚ) : ℝ)*t = 3*t/5 := by push_cast; ring
  simp only [detExpr, bExpr, rcExpr, hxExpr, hyExpr, ux, uy, Expr.value, w_value,
    z_value, hx, hy, stability, critical, stabilityAt, criticalAt, penalty, Matrix.det_fin_two]
  push_cast
  simp
  ring

/-- Strict rational bounds for every real parameter in each of the 290 closed cells. -/
theorem cell_bounds {k : ℕ} (hk : 10 ≤ k) (hk' : k < 300) {t : ℝ}
    (hl : (k : ℝ)/100 ≤ t) (hu : t ≤ ((k : ℝ)+1)/100) :
    1696/10000 < stability t 0 0 ∧ 3957/10000 < stability t 1 1 ∧
    72/10000 < (stability t).det ∧ critical t < 5493/10000 := by
  have h := List.all_eq_true.mp all_cells (k-10) (List.mem_range.mpr (by omega))
  have he : 10+(k-10) = k := by omega
  rw [he] at h
  simp only [good, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨ha,hd⟩,hh⟩,hr⟩,la⟩,ld⟩,lh⟩,ur⟩ := h
  have ht : (cell k).Contains t := by simpa [Box.Contains, cell] using And.intro hl hu
  obtain ⟨a,d,h,r⟩ := values t
  rw [← a, ← d, ← h, ← r]
  refine ⟨lt_of_lt_of_le ?_ (encloses hxExpr _ ht ha).1,
    lt_of_lt_of_le ?_ (encloses hyExpr _ ht hd).1,
    lt_of_lt_of_le ?_ (encloses detExpr _ ht hh).1,
    lt_of_le_of_lt (encloses rcExpr _ ht hr).2 ?_⟩
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using
      (show ((1696/10000 : ℚ) : ℝ) < ((hxExpr.box (cell k)).lo : ℝ) by exact_mod_cast la)
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using
      (show ((3957/10000 : ℚ) : ℝ) < ((hyExpr.box (cell k)).lo : ℝ) by exact_mod_cast ld)
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using
      (show ((72/10000 : ℚ) : ℝ) < ((detExpr.box (cell k)).lo : ℝ) by exact_mod_cast lh)
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using
      (show ((rcExpr.box (cell k)).hi : ℝ) < ((5493/10000 : ℚ) : ℝ) by exact_mod_cast ur)

/-- The cells cover the full path, including the right endpoint t = 3. -/
theorem path_bounds {t : ℝ} (ht : t ∈ Icc (1/10 : ℝ) 3) :
    1696/10000 < stability t 0 0 ∧ 3957/10000 < stability t 1 1 ∧
    72/10000 < (stability t).det ∧ critical t < 5493/10000 := by
  obtain ⟨htl,htu⟩ := ht
  by_cases h : t = 3
  · subst t
    exact cell_bounds (k := 299) (by decide) (by decide) (by norm_num) (by norm_num)
  · have hl : (10:ℝ) ≤ 100*t := by linarith
    have hu : 100*t < (300:ℝ) := by linarith [lt_of_le_of_ne htu h]
    have h₁ : 10 ≤ ⌊100*t⌋₊ := Nat.le_floor (by simpa using hl)
    have h₂ : ⌊100*t⌋₊ < 300 := (Nat.floor_lt (by linarith)).mpr (by simpa using hu)
    apply cell_bounds h₁ h₂
    · linarith [Nat.floor_le (show 0 ≤ 100*t by linarith)]
    · linarith [Nat.lt_floor_add_one (100*t)]

theorem symmetric_two_posDef (a b d : ℝ) (ha : 0 < a) (hh : 0 < a*d-b^2) :
    (!![a,b;b,d] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos
  · apply IsHermitian.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  intro v hv
  simp [dotProduct, mulVec, Fin.sum_univ_two]
  have hquad : 0 < (a*v 0+b*v 1)^2 + (a*d-b^2)*(v 1)^2 := by
    by_cases hy : v 1 = 0
    · have hx : v 0 ≠ 0 := by
        intro h
        apply hv
        ext i
        fin_cases i <;> assumption
      simpa [hy] using sq_pos_of_ne_zero (mul_ne_zero ha.ne' hx)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hh (sq_pos_of_ne_zero hy))
  apply pos_of_mul_pos_right (a := a) _ ha.le
  linarith only [show a*(v 0*(a*v 0+b*v 1)+v 1*(b*v 0+d*v 1)) =
    (a*v 0+b*v 1)^2+(a*d-b^2)*(v 1)^2 by ring, hquad]

/-- The certificate gives both strict inequalities in Lemma B.2 at the witness. -/
theorem path_witness_condition {t : ℝ} (ht : t ∈ Icc (1/10 : ℝ) 3) :
    (stability t).PosDef ∧ critical t < (4/5:ℝ)^2 := by
  obtain ⟨ha,_,hd,hr⟩ := path_bounds ht
  refine ⟨?_, by linarith only [hr]⟩
  apply symmetric_two_posDef
  · exact lt_trans (by norm_num : (0:ℝ) < 1696/10000) ha
  · have hh := lt_trans (by norm_num : (0:ℝ) < 72/10000) hd
    simpa [stability, stabilityAt, Matrix.det_fin_two, sq] using hh

/-- The witness is continuous and strictly positive on the entire parameter interval. -/
theorem witness_regular :
    ContinuousOn witness (Icc (1/10 : ℝ) 3) ∧
    ∀ t ∈ Icc (1/10 : ℝ) 3, 0 < witness t := by
  have hp (t : ℝ) (ht : t ∈ Icc (1/10 : ℝ) 3) : 0 < 1+3*t/5 := by linarith [ht.1]
  constructor
  · unfold witness
    exact continuousOn_const.div (by fun_prop) (fun t h ↦ (hp t h).ne')
  · exact fun t h ↦ one_div_pos.mpr (hp t h)

end Papers.arxiv_2612_50207.SphericalPath
