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

public import Papers.quantum_learning_and_measurement.BandMask
public import Mathlib.Tactic.GCongr

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! A dual bound on a complete frequency scan, first for finite step functions. -/

noncomputable section
open Complex Real Filter Set Metric Topology Asymptotics
namespace QuantumLearning.Band

theorem Regular.add {f g : ℂ → ℂ} (hf : Regular f) (hg : Regular g) :
    Regular (fun z => f z + g z) := by
  obtain ⟨B,hB⟩ := hf.bound
  obtain ⟨C,hC⟩ := hg.bound
  exact ⟨fun z h => (hf.diff z h).add (hg.diff z h),
    fun z h => (hf.cont z h).add (hg.cont z h),B+C,fun z h =>
      (norm_add_le _ _).trans (add_le_add (hB z h) (hC z h))⟩

theorem Regular.const (c : ℂ) : Regular (fun _ => c) :=
  ⟨fun _ _ => differentiableAt_const _,fun _ _ => continuousAt_const,
     ‖c‖,fun _ _ => le_rfl⟩

theorem Regular.sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (h : ∀ i : ι, Regular (f i)) : Regular (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Regular.const 0
  | @insert i s hi ih => simpa [hi] using (h i).add ih

/-- Fields of `Strip` for the companion construction: `a`, `b`, `lt`, `c`. -/
structure Strip where
  /-- `Strip.a` has type `ℝ`. -/
  a : ℝ
  /-- `Strip.b` has type `ℝ`. -/
  b : ℝ
  /-- `Strip.lt` has type `a < b`. -/
  lt : a < b
  /-- `Strip.c` has type `ℝ`. -/
  c : ℝ

/-- `level` is given by `if x ∈ Ioo s.a s.b then s.c else 0`. -/
def level (s : Strip) (x : ℝ) := if x ∈ Ioo s.a s.b then s.c else 0

/-- `maskList` in the companion construction. -/
def maskList (ε : ℝ) : List Strip → ℂ → ℂ
  | [],_ => 1
  | s::q,z => mask s.a s.b s.c ε z * maskList ε q z

/-- `gain` in the companion construction. -/
def gain : List Strip → ℝ → ℝ
  | [],_ => 0
  | s::q,x => level s x + gain q x

/-- `area` in the companion construction. -/
def area : List Strip → ℝ
  | [] => 0
  | s::q => (s.c/π)*(s.b-s.a) + area q

theorem maskList_regular (q : List Strip) {ε : ℝ} (he : 0 < ε) :
    Regular (maskList ε q) := by
  induction q with
  | nil => exact Regular.const 1
  | cons s q ih => exact (mask_regular s.a s.b s.c he).mul ih

theorem maskList_boundary (q : List Strip) (x : ℝ) {ε : ℝ} (he : 0 < ε) :
    ‖maskList ε q (edge x)‖ ≤ Real.exp (gain q x) := by
  induction q with
  | nil => simp [maskList,gain]
  | cons s q ih =>
    rw [maskList, norm_mul, gain, Real.exp_add]
    exact mul_le_mul (mask_boundary s.c x s.lt he) ih (norm_nonneg _) (Real.exp_pos _).le

/-- `originList` in the companion construction. -/
def originList (ε : ℝ) : List Strip → ℂ → ℂ
  | [],_ => 1
  | s::q,z => zeroMask s.a s.b s.c ε z * originList ε q z

@[simp] lemma originList_zero (ε : ℝ) (q : List Strip) : originList ε q 0 = 1 := by
  induction q with
  | nil => rfl
  | cons _ _ ih => simp [originList, ih]

lemma list_radial (q : List Strip) (ε : ℝ) {t : ℝ} (ht : 0 < t) :
    maskList ε q (↑(t⁻¹)) = originList ε q ↑t := by
  induction q with
  | nil => rfl
  | cons _ _ ih => rw [maskList, ih, mask_radial _ _ _ ε ht, originList]

lemma originList_deriv (q : List Strip) (ε : ℝ) :
    HasDerivAt (originList ε q) ((area q - 2*ε*q.length : ℝ):ℂ) 0 := by
  induction q with
  | nil =>
    have eq : originList ε [] = (fun _ => (1:ℂ)) := rfl
    rw [eq]
    simp only [area,List.length_nil,Nat.cast_zero,mul_zero,sub_zero,ofReal_zero]
    exact hasDerivAt_const _ _
  | cons s q ih =>
    have hh : originList ε (s::q) = zeroMask s.a s.b s.c ε * originList ε q := rfl
    rw [hh]
    convert (zeroMask_deriv s.a s.b s.c ε).mul ih using 1
    simp [area]
    ring

lemma maskList_slope (q : List Strip) (ε : ℝ) :
    Tendsto (fun t : ℝ => (↑(t⁻¹) : ℂ) * (maskList ε q (↑(t⁻¹)) - 1)) (𝓝[>] 0)
         (𝓝 ((area q - 2*ε*q.length : ℝ):ℂ)) := by
  have h := originList_deriv q ε
  rw [← Complex.ofReal_zero] at h
  apply h.comp_ofReal.tendsto_slope_zero_right.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [list_radial q ε (show (0:ℝ) < t from ht)]
  simp [Complex.real_smul]

variable {ι : Type*} [Fintype ι]

/-- The right half-plane variable is i times angular frequency.
The unnormalized scalar functions are projections of the output onto
the reference in each measurement subspace. -/
structure Readout (f : ι → ℂ → ℂ) (p : ι → ℝ) (E : ℝ) : Prop where
  /-- `Readout.regular` has type `∀ i, Regular (f i)`. -/
  regular : ∀ i, Regular (f i)
  /-- `Readout.radial` has type `∀ i, Tendsto (fun y : ℝ => f i ↑y) atTop (𝓝 (↑(p i) : ℂ))`. -/
  radial : ∀ i, Tendsto (fun y : ℝ => f i ↑y) atTop (𝓝 (↑(p i) : ℂ))
  /-- `Readout.budget` has type `∀ y : ℝ, 0 < y → y * (1 - (∑ i, f i ↑y).re) ≤ E`. -/
  budget : ∀ y : ℝ, 0 < y → y * (1 - (∑ i, f i ↑y).re) ≤ E

/-- The boundary hypothesis is simultaneous over all frequencies.
No sign restriction on the logarithmic test levels is needed. -/
theorem support_step {f : ι → ℂ → ℂ} {p : ι → ℝ} {E : ℝ}
    (R : Readout f p E) (q : ι → List Strip)
    (h : ∀ x : ℝ, ∑ i, Real.exp (gain (q i) x) * ‖f i (edge x)‖ ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∑ i, (area (q i) - 2*ε*(q i).length) * p i ≤ E := by
  let F (z : ℂ) : ℂ := ∑ i, maskList ε (q i) z * f i z
  have reg : Regular F := Regular.sum Finset.univ
    (fun i z => maskList ε (q i) z * f i z)
    (fun i => (maskList_regular (q i) hε).mul (R.regular i))
  have ax : ∀ x : ℝ, ‖F (edge x)‖ ≤ 1 := by
    intro x
    refine (norm_sum_le _ _).trans (le_trans ?_ (h x))
    apply Finset.sum_le_sum
    intro i _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (maskList_boundary (q i) x hε) (norm_nonneg _)
  have conv (i : ι) :
      Tendsto (fun t : ℝ => ((↑(t⁻¹) : ℂ) * (maskList ε (q i) (↑(t⁻¹)) - 1)) * f i ↑(t⁻¹))
        (𝓝[>] 0) (𝓝 (↑((area (q i) - 2*ε*(q i).length) * p i) : ℂ)) := by
    rw [ofReal_mul]
    exact (maskList_slope (q i) ε).mul ((R.radial i).comp tendsto_inv_nhdsGT_zero)
  have lim := (Complex.continuous_re.tendsto _).comp (tendsto_finsetSum Finset.univ
    (fun i _ => conv i))
  rw [← ofReal_sum, ofReal_re] at lim
  refine le_of_tendsto lim ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t⁻¹ := inv_pos.mpr ht
  have hr := (Complex.re_le_norm (F ↑(t⁻¹))).trans
      (reg.axis_bound ax (z := ↑(t⁻¹)) ht'.le)
  have eq : (∑ i, ((↑(t⁻¹) : ℂ) * (maskList ε (q i) (↑(t⁻¹)) - 1)) * f i ↑(t⁻¹)) =
      ↑(t⁻¹) * (F ↑(t⁻¹) - ∑ i, f i ↑(t⁻¹)) := by
    simp only [F,← Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc, sub_mul, one_mul]
  simp only [Function.comp_apply,eq,re_ofReal_mul,sub_re]
  exact (mul_le_mul_of_nonneg_left (sub_le_sub hr (le_refl _)) ht'.le).trans
    (R.budget _ ht')

theorem support {f : ι → ℂ → ℂ} {p : ι → ℝ} {E : ℝ}
    (R : Readout f p E) (q : ι → List Strip)
    (h : ∀ x : ℝ, ∑ i, Real.exp (gain (q i) x) * ‖f i (edge x)‖ ≤ 1) :
    ∑ i, area (q i) * p i ≤ E := by
  have hc : Continuous (fun ε : ℝ => ∑ i, (area (q i) - 2*ε*(q i).length) * p i) := by
    fun_prop
  have hh := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hl := le_of_tendsto hh
    (show ∀ᶠ ε : ℝ in 𝓝[>] 0, ∑ i, (area (q i) - 2*ε*(q i).length) * p i ≤ E from by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact support_step R q h hε)
  simpa using hl

/-- Rectangular certificate valid for a single aggregate amplitude. -/
theorem one_interval {f : ℂ → ℂ} {a b v E : ℝ} (hab : a < b) (hf : Regular f)
    (hinf : Tendsto (fun y : ℝ => f ↑y) atTop (𝓝 1))
    (hE : ∀ y : ℝ, 0 < y → y * (1 - (f ↑y).re) ≤ E)
    (hall : ∀ x : ℝ, ‖f (edge x)‖ ≤ 1)
    (hin : ∀ x ∈ Ioo a b, ‖f (edge x)‖ ≤ Real.exp (-v)) :
    (b-a)*v ≤ π*E := by
  have R : Readout (fun _ : Unit => f) (fun _ => 1) E :=
    ⟨fun _ => hf,fun _ => by simpa using hinf,fun y hy => by simpa using hE y hy⟩
  let strip : Strip := ⟨a,b,hab,v⟩
  have ub : ∀ x : ℝ, ∑ _i : Unit, Real.exp (gain [strip] x) * ‖f (edge x)‖ ≤ 1 := by
    intro x
    simp only [gain, level, strip, add_zero, Fintype.sum_unique]
    by_cases hx : x ∈ Ioo a b
    · rw [ite_eq_left hx]
      have he := mul_le_mul_of_nonneg_left (hin x hx) (Real.exp_pos v).le
      simpa [← Real.exp_add] using he
    · simpa [hx] using hall x
  have h := support R (fun _ => [strip]) ub
  simp only [Fintype.sum_unique, area, strip,add_zero,mul_one] at h
  convert (mul_le_mul_of_nonneg_left h Real.pi_pos.le) using 1
  have hπ := Real.pi_pos
  field_simp
  
/-- Exact leading constant in the rectangular, zero-false-alarm bound.
The amplitude only needs to be dominated by the square root of miss risk. -/
theorem scan_lower {f : ℂ → ℂ} {a b δ E : ℝ} (hab : a < b) (hf : Regular f)
    (hinf : Tendsto (fun y : ℝ => f ↑y) atTop (𝓝 1))
    (hE : ∀ y : ℝ, 0 < y → y * (1 - (f ↑y).re) ≤ E)
    (hall : ∀ x : ℝ, ‖f (edge x)‖ ≤ 1)
    (hd : 0 < δ) (hin : ∀ x ∈ Ioo a b, ‖f (edge x)‖^2 ≤ δ) :
    (b-a)*Real.log (1/δ) ≤ 2*π*E := by
  have h : ∀ x ∈ Ioo a b, ‖f (edge x)‖ ≤ Real.exp (-(Real.log (1/δ)/2)) := by
    intro x hx
    rw [← sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le, sq (Real.exp _), ← Real.exp_add,one_div,
        Real.log_inv, show -(-Real.log δ / 2) + -(-Real.log δ/2) = Real.log δ by ring,
        Real.exp_log hd]
    exact hin x hx
  linarith only [one_interval hab hf hinf hE hall h]

end QuantumLearning.Band
end

end Papers.quantum_learning_and_measurement
