/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Three distances at prescribed rates (v1, December 2026).
   Ryan Duff, research direction. OpenAI Codex developed the arguments, proofs and text.
   https://github.com/flyryan/three-body-lean/releases/tag/prescribed-rates-v1
   Source text under CC BY 4.0 where applicable, without warranties.
   https://creativecommons.org/licenses/by/4.0/
   Changes: Lean 4 formalization, including adaptation of the companion proof
   in flyryan/three-body-lean at 8f22ebf4. See README.md. No endorsement implied.
-/

public import Papers.PrescribedRates.Motion

/-! # Finite comparisons of derivatives -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

namespace Papers.PrescribedRates.Space.Sides

/-- A scalar function of physical time. -/
abbrev Trace := ℝ → ℝ

variable {a b c d : Trace} {m n : ℕ}

/-- Derivatives below order n are differentiable in a neighbourhood of zero. -/
def Regular (n : ℕ) (a : Trace) : Prop :=
  ∀ k < n, ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ (iteratedDeriv k a) t

/-- Equality of derivatives in physical time up to and including n.
The regularity fields justify every use of the derivative. -/
structure Same (n : ℕ) (a b : Trace) : Prop where
  left : Regular n a
  right : Regular n b
  jets : ∀ k ≤ n, iteratedDeriv k a 0 = iteratedDeriv k b 0

lemma Regular.lower (h : Regular n a) (hm : m ≤ n) : Regular m a :=
  fun i hi => h i (hi.trans_le hm)

lemma Regular.diff (h : Regular (n + 1) a) : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ a t := by
  simpa using h 0 (Nat.zero_lt_succ _)

lemma Regular.shift (h : Regular (n + 1) a) : Regular n (deriv a) := by
  intro k hk
  simpa only [iteratedDeriv_succ'] using h (k + 1) (Nat.succ_lt_succ hk)

lemma Regular.up (h : Regular n (deriv a))
    (hd : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ a t) : Regular (n + 1) a := by
  intro k hk
  cases k with
  | zero => simpa using hd
  | succ k => rw [iteratedDeriv_succ']; exact h k (Nat.lt_of_succ_lt_succ hk)

theorem Same.lower (h : Same n a b) (hm : m ≤ n) : Same m a b :=
  ⟨h.left.lower hm, h.right.lower hm, fun i hi => h.jets i (hi.trans hm)⟩

lemma Same.value (h : Same n a b) : a 0 = b 0 := by simpa using h.jets 0 (Nat.zero_le _)

lemma Same.drop (h : Same (n + 1) a b) : Same n a b := h.lower (Nat.le_succ _)

lemma Same.shift (h : Same (n + 1) a b) : Same n (deriv a) (deriv b) := by
  refine ⟨h.left.shift, h.right.shift, fun k hk => ?_⟩
  simpa only [iteratedDeriv_succ'] using h.jets (k + 1) (Nat.succ_le_succ hk)

lemma Same.up (h : Same n (deriv a) (deriv b)) (he : a 0 = b 0)
    (ha : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ a t)
    (hb : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ b t) : Same (n + 1) a b := by
  refine ⟨h.left.up ha, h.right.up hb,?_⟩
  intro k hk
  cases k with
  | zero => simpa using he
  | succ k => simpa only [iteratedDeriv_succ'] using h.jets k (Nat.le_of_succ_le_succ hk)

lemma Same.zero (h : a 0 = b 0) : Same 0 a b := by
  refine ⟨fun _ hi => (Nat.not_lt_zero _ hi).elim, fun _ hi => (Nat.not_lt_zero _ hi).elim,?_⟩
  intro k hk
  simpa [Nat.eq_zero_of_le_zero hk] using h

lemma Regular.congr (h : Regular n a) (he : a =ᶠ[𝓝 0] b) : Regular n b := by
  intro i hi
  filter_upwards [h i hi, eventually_eventually_nhds.mpr (he.iteratedDeriv i)] with t ht ht'
  exact ht.congr_of_eventuallyEq (EventuallyEq.symm ht')

lemma Regular.same (h : Regular n a) : Same n a a :=
  ⟨h, h, fun _ _ => rfl⟩

lemma Same.symm (h : Same n a b) : Same n b a :=
  ⟨h.right, h.left, fun i hi => (h.jets i hi).symm⟩

lemma Same.trans (h : Same n a b) (k : Same n b c) : Same n a c :=
  ⟨h.left, k.right, fun i hi => (h.jets i hi).trans (k.jets i hi)⟩

theorem Same.congr (h : Same n a b) (ha : a =ᶠ[𝓝 0] c) (hb : b =ᶠ[𝓝 0] d) :
    Same n c d :=
  ⟨h.left.congr ha, h.right.congr hb, fun i hi =>
    (ha.iteratedDeriv_eq i).symm.trans ((h.jets i hi).trans (hb.iteratedDeriv_eq i))⟩

lemma Same.const (n : ℕ) (k : ℝ) : Same n (fun _ => k) (fun _ => k) := by
  induction n generalizing k with
  | zero => exact Same.zero rfl
  | succ n ih =>
    have hh : deriv (fun _ : ℝ => k) = fun _ => 0 :=
      funext (fun x => (hasDerivAt_const x k).deriv)
    apply Same.up _ rfl (Eventually.of_forall fun _ => differentiableAt_const _)
      (Eventually.of_forall fun _ => differentiableAt_const _)
    rw [hh]
    exact ih 0

/-- The second function gives the derivative of the first near the observation. -/
def Rate (a b : Trace) : Prop := ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt a (b t) t

lemma Rate.eq (h : Rate a b) : deriv a =ᶠ[𝓝 0] b :=
  h.mono (fun _ ht => ht.deriv)

lemma Rate.diff (h : Rate a b) : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ a t :=
  h.mono (fun _ ht => ht.differentiableAt)

lemma Same.next (h : Same (n + 1) a b) (ha : Rate a c) (hb : Rate b d) : Same n c d :=
  h.shift.congr ha.eq hb.eq

lemma Same.rise (h : Same n c d) (h₀ : a 0 = b 0) (ha : Rate a c) (hb : Rate b d) :
    Same (n + 1) a b := (h.congr ha.eq.symm hb.eq.symm).up h₀ ha.diff hb.diff

lemma Same.add (h : Same n a b) (k : Same n c d) :
    Same n (fun t => a t + c t) (fun t => b t + d t) := by
  induction n generalizing a b c d with
  | zero => exact Same.zero (by rw [h.value, k.value])
  | succ n ih =>
    have hs := ih h.shift k.shift
    refine hs.rise (by rw [h.value, k.value]) ?_ ?_
    · filter_upwards [h.left.diff, k.left.diff] with t ha hc
      exact ha.hasDerivAt.add hc.hasDerivAt
    filter_upwards [h.right.diff, k.right.diff] with t hb hd
    exact hb.hasDerivAt.add hd.hasDerivAt

lemma Same.sub (h : Same n a b) (k : Same n c d) :
    Same n (fun t => a t - c t) (fun t => b t - d t) := by
  induction n generalizing a b c d with
  | zero => exact Same.zero (by rw [h.value, k.value])
  | succ n ih =>
    have hs := ih h.shift k.shift
    refine hs.rise (by rw [h.value, k.value]) ?_ ?_
    · filter_upwards [h.left.diff, k.left.diff] with t ha hc
      exact ha.hasDerivAt.sub hc.hasDerivAt
    filter_upwards [h.right.diff, k.right.diff] with t hb hd
    exact hb.hasDerivAt.sub hd.hasDerivAt

lemma Same.mul (h : Same n a b) (k : Same n c d) :
    Same n (fun t => a t * c t) (fun t => b t * d t) := by
  induction n generalizing a b c d with
  | zero => exact Same.zero (by rw [h.value, k.value])
  | succ n ih =>
    have hs := (ih h.shift k.drop).add (ih h.drop k.shift)
    refine hs.rise (by rw [h.value, k.value]) ?_ ?_
    · filter_upwards [h.left.diff, k.left.diff] with t ha hc
      exact ha.hasDerivAt.mul hc.hasDerivAt
    filter_upwards [h.right.diff, k.right.diff] with t hb hd
    exact hb.hasDerivAt.mul hd.hasDerivAt

lemma Same.scale (r : ℝ) (h : Same n a b) : Same n (fun t => r * a t) (fun t => r * b t) :=
  (Same.const _ _).mul h

lemma Same.sq (h : Same n a b) : Same n (fun t => a t ^ 2) (fun t => b t ^ 2) := by
  simpa only [pow_two] using h.mul h

lemma Same.cube (h : Same n a b) : Same n (fun t => a t ^ 3) (fun t => b t ^ 3) := by
  simpa only [pow_succ] using h.sq.mul h

lemma Regular.ne (h : Regular (n + 1) a) (ha : a 0 ≠ 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), a t ≠ 0 := h.diff.self_of_nhds.continuousAt.eventually_ne ha

lemma Regular.inv_rate (h : Regular (n + 1) a) (ha : a 0 ≠ 0) :
    Rate (fun t => (a t)⁻¹) (fun t => (-1) * deriv a t * ((a t)⁻¹) ^ 2) := by
  filter_upwards [h.diff, h.ne ha] with t ht hp
  rw [inv_pow, neg_one_mul, ←div_eq_mul_inv]
  exact ht.hasDerivAt.inv hp

lemma Same.inv (h : Same n a b) (ha : a 0 ≠ 0) :
    Same n (fun t => (a t)⁻¹) (fun t => (b t)⁻¹) := by
  induction n generalizing a b with
  | zero => exact Same.zero (by rw [h.value])
  | succ n ih =>
    have hb : b 0 ≠ 0 := h.value ▸ ha
    exact ((h.shift.scale (-1)).mul (ih h.drop ha).sq).rise
      (by rw [h.value]) (h.left.inv_rate ha) (h.right.inv_rate hb)

lemma Regular.sqrt_rate (h : Regular (n + 1) a) (ha : a 0 ≠ 0) :
    Rate (fun t => Real.sqrt (a t)) (fun t => deriv a t * (2 * Real.sqrt (a t))⁻¹) := by
  filter_upwards [h.diff, h.ne ha] with t ht hp
  simpa only [div_eq_mul_inv] using ht.hasDerivAt.sqrt hp

lemma Same.root (h : Same n a b) (ha : 0 < a 0) :
    Same n (fun t => Real.sqrt (a t)) (fun t => Real.sqrt (b t)) := by
  induction n generalizing a b with
  | zero => exact Same.zero (by rw [h.value])
  | succ n ih =>
    have hb : 0 < b 0 := h.value ▸ ha
    have hh := ((ih h.drop ha).scale 2).inv (by positivity)
    exact (h.shift.mul hh).rise (by rw [h.value])
      (h.left.sqrt_rate ha.ne') (h.right.sqrt_rate hb.ne')

/-- The inverse cube of the length, used where its square is positive. -/
def factor (a : Trace) (t : ℝ) := (Real.sqrt (a t))⁻¹ ^ 3

lemma Same.gravity (h : Same n a b) (ha : 0 < a 0) : Same n (factor a) (factor b) :=
  ((h.root ha).inv (Real.sqrt_pos.mpr ha).ne').cube

lemma extract (hb : Regular n b)
    (h : Same n (fun t => a t - b t) (fun _ => 0)) : Same n a b := by
  apply (h.add hb.same).congr <;> filter_upwards with t <;> ring

lemma cancel (h : Same n (fun t => a t * b t) (fun _ => 0)) (hb : Regular (n + 1) b)
    (hp : b 0 ≠ 0) : Same n a (fun _ => 0) := by
  apply (h.mul ((hb.same.drop).inv hp)).congr
  · filter_upwards [hb.ne hp] with t ht
    exact mul_inv_cancel_right₀ ht _
  filter_upwards with t
  simp

lemma eliminate (h : Same n (fun t => a t * c t) (fun t => b t * d t))
    (hab : Same n a b) (hc : Regular (n + 1) c) (hd : Regular (n + 1) d)
    (hne : c 0 ≠ d 0) : Same n a (fun _ => 0) := by
  refine cancel (b:=fun t => c t - d t) ?_ (hc.same.sub hd.same).left (sub_ne_zero.mpr hne)
  apply (h.sub (hab.mul hd.same.drop)).congr <;> filter_upwards with t <;> ring

lemma remove_cube (ha : Regular (n + 1) a) (hb : Regular (n + 1) b)
    (pa : 0 < a 0) (pb : 0 < b 0)
    (h : Same n (fun t => a t ^ 3) (fun t => b t ^ 3)) : Same n a b := by
  have hf := ((ha.same.sq.add (ha.same.mul hb.same)).add hb.same.sq).left
  apply extract hb.same.drop.left
  refine cancel ?_ hf (by positivity)
  apply (h.sub h.right.same).congr <;> filter_upwards with t <;> ring

lemma remove_factor (ha : Regular (n + 1) a) (hb : Regular (n + 1) b)
    (pa : 0 < a 0) (pb : 0 < b 0)
    (h : Same n (factor a) (factor b)) : Same n a b := by
  have hs := h.sq.inv (by unfold factor; positivity)
  have hc (x : ℝ) (hx : 0 < x) : (((Real.sqrt x)⁻¹ ^ 3) ^ 2)⁻¹ = x ^ 3 := by
    rw [inv_pow, inv_pow, inv_inv, ←pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt hx.le]
  apply remove_cube ha hb pa pb
  apply hs.congr
  · filter_upwards [ha.diff.self_of_nhds.continuousAt.eventually (lt_mem_nhds pa)] with t ht
    exact hc _ ht
  filter_upwards [hb.diff.self_of_nhds.continuousAt.eventually (lt_mem_nhds pb)] with t ht
  exact hc _ ht

end Papers.PrescribedRates.Space.Sides

end
end
