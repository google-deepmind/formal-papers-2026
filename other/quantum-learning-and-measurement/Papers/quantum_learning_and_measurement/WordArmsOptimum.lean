/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.WordArmsMinimum
public import Papers.quantum_learning_and_measurement.FisherQuotient

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# An attained joint cost and a family of measured phases

The same velocity attains the primal minimum against all testers, and
the same signed pair witnesses the dual threshold against all gauges.
The private quadratic supremum is attained by a rescaled difference of
gauges. Consequently both K and d are chosen before the alignment angle.
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.WordArms
open WordContour

variable {n k : Type} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
  {S : Submodule ℝ (Mat n)} {H D X X' : Mat n} {V W : Matrix n k ℂ}
  {r K d s l : ℝ}

/-- `dualValues` is given by `{v | ∃ h : Mat k, h.IsHermitian ∧ v = 2*rp (privateState V D) h - rp
(privateState V H) (h*h)}`. -/
def dualValues (V : Matrix n k ℂ) (H D : Mat n) : Set ℝ :=
  {v | ∃ h : Mat k, h.IsHermitian ∧
    v = 2*rp (privateState V D) h - rp (privateState V H) (h*h)}

omit [DecidableEq k] [DecidableEq n] in
/-- The exact quadratic maximum, including a witness on the full
private space when its seminorm is degenerate. -/
theorem dual_maximum (hr : 0 < r) (hp : H.PosSemidef)
    {g f : Mat k} (hg : g.IsHermitian) (hf : f.IsHermitian)
    (hh : ((twist V W f)ᴴ * H * V).IsHermitian)
    (hmin : joint V (twist V W g) r H D = K)
    (he : K = joint V (twist V W f) r H D - d ^ 2) (hb : DualBound V H D d) :
    IsGreatest (dualValues V H D) (d^2) := by
  have ha := (hg.sub hf).smul (IsSelfAdjoint.all r)
  have hq := square_completion hp hh hr ha D
  rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul, twist_twice, add_sub_cancel, hmin] at hq
  refine ⟨⟨_,ha,by linarith only [he,hq]⟩,?_⟩
  rintro _ ⟨h,hh',rfl⟩
  exact hb h hh'

omit [DecidableEq k] in
/-- Both extremizers and the resulting decomposition of the optimum. -/
theorem joint_optimum [Nonempty n] (hv : traceless S) (hr : 0 < r) (V W : Matrix n k ℂ) :
    ∃ (g f : Mat k) (H D : Mat n) (w K d : ℝ),
      g.IsHermitian ∧ f.IsHermitian ∧ Signed S H D w ∧ (H,D) ∈ pairs S ∧
      0 ≤ K ∧ 0 ≤ d ∧
      (∀ F, tester S F → charge V (twist V W g) r F ≤ K) ∧
      (∀ h : Mat k, h.IsHermitian → K ≤ joint V (twist V W h) r H D) ∧
      joint V (twist V W g) r H D = K ∧
      ((twist V W f)ᴴ*H*V).IsHermitian ∧
      K = joint V (twist V W f) r H D - d^2 ∧ IsGreatest (dualValues V H D) (d^2) := by
  classical
  obtain ⟨g,K,hg,hK,hu,ht⟩ := minimum hv hr V W
  obtain ⟨H,D,w,h,hm,hb⟩ := joint_saddle hv ht
  have he := le_antisymm (joint_le hr.le hm hu) (hb _ hg)
  obtain ⟨f,hf,hh⟩ := horizontal_gauge h.total.1 V W
  have hl (a : Mat k) (ha : a.IsHermitian) :
      K ≤ joint V (twist V (twist V W f) a) r H D := by
    rw [twist_twice]
    exact hb _ (hf.add ha)
  obtain ⟨d,hd,hq,hdual⟩ := defect_of_threshold h.total.1 hh hr hl
  exact ⟨g,f,H,D,w,K,d,hg,hf,h,hm,hK,hd,hu,hb,he,hh,hq,
    dual_maximum hr h.total.1 hg hf hh he hq hdual⟩

omit [DecidableEq k] in
/-- A common minimizing derivative and alignment for every angle,
given an initial derivative whose tester norms are bounded by s. -/
theorem optimal_phase [Nonempty n] (hv : traceless S) (hx : proc S (V * Vᴴ))
    (hr : 0 < r) (hs : 0 ≤ s) (hw : ∀ F, tester S F → ampSq F W ≤ s ^ 2) :
    ∃ (g : Mat k) (K d : ℝ), g.IsHermitian ∧ 0 ≤ K ∧ 0 ≤ d ∧
      (∀ F, tester S F → charge V (twist V W g) r F ≤ K) ∧
      (∀ h : Mat k, h.IsHermitian → ∃ F, tester S F ∧ K ≤ charge V (twist V W h) r F) ∧
      ∀ l, 0 < l → l < 1 → Recovered S (V*Vᴴ) (W*Vᴴ+V*Wᴴ) r s K d l := by
  classical
  obtain ⟨g,f,H,D,w,K,d,hg,hf,h,hm,hK,hd,hu,hb,_,hh,hq,ht⟩ := joint_optimum hv hr V W
  refine ⟨g,K,d,hg,hK,hd,hu,?_,?_⟩
  · intro a ha
    obtain ⟨F,hF,hmax⟩ := worst_tester hv V (twist V W a) r
    exact ⟨F,hF,(hb _ ha).trans (joint_le hr.le hm hmax)⟩
  · intro l hl hl'
    have hb' : DualBound V H D d := fun a ha => ht.2 ⟨a,ha,rfl⟩
    have hs' := (horizontal_min h.total.1 hf hh).trans (hw _ h.total)
    have h' := recover hx h hh hr.le hs hd hs' hq hb' hl hl'
    rwa [twist_tangent V W hf] at h'

/-- Choose the orientation of the cross block with nonnegative slope. -/
theorem orient (hx : X.IsHermitian) (hx' : X'.IsHermitian)
    (h : Recovered S X X' r s K d l) :
    ∃ (Z : Mat n) (y : ℝ), cross S Z ∧ (X*Z).trace = ((1-y : ℝ) : ℂ) ∧
      0 ≤ y ∧ y ≤ loss l*d^2 ∧ 0 ≤ (X'*Z).trace.im ∧
      K ≤ r^2*s^2 + r/l*(X'*Z).trace.im + 2*r*s*(ratio l)^2*d - d^2 := by
  obtain ⟨Z,y,hZ,he,h0,h1,h2⟩ := h
  rcases le_total 0 (X'*Z).trace.im with hp|hp
  · rw [abs_of_nonneg hp] at h2
    exact ⟨Z,y,hZ,he,h0,h1,hp,h2⟩
  · obtain ⟨F,G,hf,hg,hb⟩ := hZ
    rw [abs_of_nonpos hp] at h2
    refine ⟨Zᴴ,y,⟨G,F,hg,hf,block_flip hb⟩,?_,h0,h1,?_,?_⟩
    · rw [trace_adj hx, he, Complex.conj_ofReal]
    · rw [trace_adj hx', Complex.conj_im]
      exact neg_nonneg.mpr hp
    · rwa [trace_adj hx', Complex.conj_im]

omit [DecidableEq k] in
/-- One-copy score to a common velocity, a common defect, and actual
tester cross blocks for every alignment parameter. No inverse of the
process, tester, or nominal Gram matrix is assumed. -/
theorem measured_phase [Nonempty n] (hv : traceless S) (hx : proc S X) (hV : X = V * Vᴴ)
    (had : ∃ W : Matrix n k ℂ, X' = W * Vᴴ + V * Wᴴ) (hr : 0 < r) :
    ∃ (U : Matrix n k ℂ) (K d : ℝ), X' = U*Vᴴ+V*Uᴴ ∧ 0 ≤ K ∧ 0 ≤ d ∧
      (∀ F, tester S F → charge V U r F ≤ K) ∧
      ∀ l, 0 < l → l < 1 →
      ∃ (Z : Mat n) (y : ℝ), cross S Z ∧ (X*Z).trace = ((1-y : ℝ) : ℂ) ∧
        0 ≤ y ∧ y ≤ loss l*d^2 ∧ 0 ≤ (X'*Z).trace.im ∧
        K ≤ r^2*(Real.sqrt (jOne S X X')/2)^2 + r/l*(X'*Z).trace.im +
          2*r*(Real.sqrt (jOne S X X')/2)*(ratio l)^2*d - d^2 := by
  classical
  obtain ⟨W,s,hW,hs,hw,he⟩ := optimal_amplitude hv hV had
  have hx' : proc S (V*Vᴴ) := hV ▸ hx
  obtain ⟨g,K,d,hg,hK,hd,hu,_,ha⟩ := optimal_phase hv hx' hr hs (W := W) hw
  have hU := hW.trans (twist_tangent V W hg).symm
  have hD : X'.IsHermitian := hW.symm ▸ gram_derivative_hermitian V W
  have hscale : Real.sqrt (jOne S X X')/2 = s := by
    rw [← he, show 4*s^2 = (2*s)^2 by ring, Real.sqrt_sq (by positivity)]
    ring
  refine ⟨_,K,d,hU,hK,hd,hu,fun l hl hl' => ?_⟩
  rw [hscale]
  apply orient hx.1.isHermitian hD
  rw [hW,hV]
  exact ha l hl hl'

end QuantumLearning.WordArms

end

end Papers.quantum_learning_and_measurement
