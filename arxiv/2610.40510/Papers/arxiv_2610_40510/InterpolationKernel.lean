module

/-
Formalization of:
  Zejia Chen, Chunyang Wang, Xinyuan Zhang,
  "Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold"
  (arXiv:2610.40510v2, 2026), https://arxiv.org/abs/2610.40510.
Source sections: Sections 4.1, 4.2 and 4.4 (input to Lemmas 4.13 and 4.25).
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# The Positive-Semidefinite Inequality behind the Interpolation Bound

`interpolation_kernel_inequality` is the algebraic core of the one-step replica-symmetry-breaking
interpolation bound: for an average of Gram kernels with entries in `[0, ρ]`, `ρ < 1`, on sites `I`
and field values `Θ`, the averaged logarithmic `m`-th moments of the site-site, site-field and
field-field interactions satisfy `A - 2 B + C ≤ 0`. Since `1 - (1 - x) ^ m` and `-log (1 - y)` have
nonnegative Taylor coefficients, the Schur product theorem makes the relevant kernel positive
semidefinite, and the inequality is its value on one test vector.
-/

public section
namespace Papers.arxiv_2610_40510
open scoped BigOperators Finset

section PSD
variable {X : Type*} [Fintype X]

/-- Symmetric positive-semidefinite real kernels on a finite type. -/
@[expose] def PSDKernel (K : X → X → ℝ) : Prop :=
  (∀ x y, K x y = K y x) ∧ ∀ v : X → ℝ, 0 ≤ ∑ x, ∑ y, v x * v y * K x y

private lemma psdKernel_iff {K : X → X → ℝ} : PSDKernel K ↔ (Matrix.of K).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have h : ∀ v : X → ℝ, star v ⬝ᵥ (Matrix.of K).mulVec v = ∑ x, ∑ y, v x * v y * K x y := by
    intro v
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  constructor
  · rintro ⟨hs, hv⟩
    exact ⟨Matrix.IsHermitian.ext fun x y => by simp [hs x y], fun v => by rw [h]; exact hv v⟩
  · rintro ⟨hs, hv⟩
    exact ⟨fun x y => by simpa using (hs.apply x y).symm, fun v => by rw [← h]; exact hv v⟩

/-- Weighted Gram kernels are positive semidefinite. -/
lemma PSDKernel.gram {E : Type*} [Fintype E] {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) (u : X → E → ℝ) :
    PSDKernel fun x y => ∑ e, w e * (u x e * u y e) := by
  refine ⟨fun x y => Finset.sum_congr rfl fun e _ => by ring, fun v => ?_⟩
  have h : ∑ x, ∑ y, v x * v y * ∑ e, w e * (u x e * u y e) =
      ∑ e, w e * (∑ x, v x * u x e) ^ 2 := by
    have h1 : ∀ e, w e * (∑ x, v x * u x e) ^ 2 =
        ∑ x, ∑ y, v x * v y * (w e * (u x e * u y e)) := fun e => by
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    simp only [h1, Finset.mul_sum]
    rw [Finset.sum_comm (s := (Finset.univ : Finset E))]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
  rw [h]
  exact Finset.sum_nonneg fun e _ => mul_nonneg (hw e) (sq_nonneg _)

private lemma PSDKernel.mul {K L : X → X → ℝ} (hK : PSDKernel K) (hL : PSDKernel L) :
    PSDKernel fun x y => K x y * L x y :=
  psdKernel_iff.mpr ((psdKernel_iff.mp hK).hadamard (psdKernel_iff.mp hL))

private lemma PSDKernel.pow_succ {K : X → X → ℝ} (hK : PSDKernel K) (n : ℕ) :
    PSDKernel fun x y => K x y ^ (n + 1) := by
  induction n with
  | zero => simpa using hK
  | succ n ih =>
    have h := ih.mul hK
    simp only [← _root_.pow_succ] at h
    exact h

private lemma PSDKernel.const_mul {K : X → X → ℝ} (hK : PSDKernel K) {c : ℝ} (hc : 0 ≤ c) :
    PSDKernel fun x y => c * K x y := by
  refine ⟨fun x y => congrArg (c * ·) (hK.1 x y), fun v => ?_⟩
  have : ∑ x, ∑ y, v x * v y * (c * K x y) = c * ∑ x, ∑ y, v x * v y * K x y := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [this]; exact mul_nonneg hc (hK.2 v)

private lemma PSDKernel.sum {ι : Type*} (s : Finset ι) {K : ι → X → X → ℝ}
    (hK : ∀ i ∈ s, PSDKernel (K i)) : PSDKernel fun x y => ∑ i ∈ s, K i x y := by
  refine ⟨fun x y => Finset.sum_congr rfl fun i hi => (hK i hi).1 x y, fun v => ?_⟩
  have : ∑ x, ∑ y, v x * v y * ∑ i ∈ s, K i x y = ∑ i ∈ s, ∑ x, ∑ y, v x * v y * K i x y := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm (s := s)]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
  rw [this]; exact Finset.sum_nonneg fun i hi => (hK i hi).2 v

private lemma PSDKernel.of_hasSum {K : ℕ → X → X → ℝ} {L : X → X → ℝ}
    (hK : ∀ n, PSDKernel (K n)) (hL : ∀ x y, HasSum (fun n => K n x y) (L x y)) :
    PSDKernel L := by
  refine ⟨fun x y => (hL x y).unique (by simpa only [(hK _).1 x y] using hL y x), fun v => ?_⟩
  have h : HasSum (fun n => ∑ x, ∑ y, v x * v y * K n x y) (∑ x, ∑ y, v x * v y * L x y) :=
    hasSum_sum fun x _ => hasSum_sum fun y _ => (hL x y).mul_left _
  exact h.nonneg fun n => (hK n).2 v

end PSD

/-! ### Power series with nonnegative coefficients -/

private lemma rpow_coeff_nonneg {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (n : ℕ) :
    0 ≤ (-1) ^ n * Ring.choose m (n + 1) := by
  have hfac : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * Ring.choose m (n + 1) = (m - n) * Ring.choose m n := by
    intro n
    have h1 := Ring.descPochhammer_eq_factorial_smul_choose m (n + 1)
    have h0 := Ring.descPochhammer_eq_factorial_smul_choose m n
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, h0] at h1
    simp only [Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast, pow_one,
      pow_zero, nsmul_eq_mul, mul_one, Nat.factorial_succ] at h1
    have hn : ((n.factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    apply mul_left_cancel₀ hn
    push_cast at h1 ⊢
    linarith
  induction n with
  | zero => simpa using hm0.le
  | succ n ih =>
    have h := hfac (n + 1)
    have hpos : (0 : ℝ) < ((n + 1 + 1 : ℕ) : ℝ) := by positivity
    have : Ring.choose m (n + 1 + 1) = (m - (n + 1 : ℕ)) * Ring.choose m (n + 1) /
        ((n + 1 + 1 : ℕ) : ℝ) := by rw [eq_div_iff hpos.ne', mul_comm, h]
    rw [this, show (-1 : ℝ) ^ (n + 1) * ((m - (n + 1 : ℕ)) * Ring.choose m (n + 1) /
        ((n + 1 + 1 : ℕ) : ℝ)) = (((n + 1 : ℕ) : ℝ) - m) * ((-1) ^ n * Ring.choose m (n + 1)) /
        ((n + 1 + 1 : ℕ) : ℝ) by ring]
    have : 0 ≤ ((n + 1 : ℕ) : ℝ) - m := by push_cast; have := n.cast_nonneg (α := ℝ); linarith
    positivity

private lemma hasSum_one_sub_rpow {m x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ => ((-1) ^ n * Ring.choose m (n + 1)) * x ^ (n + 1)) (1 - (1 - x) ^ m) := by
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := m)).hasSum
    (y := -x) (by simpa [Metric.mem_eball, edist_dist, Real.dist_eq] using hx)
  simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, zero_add,
    smul_eq_mul] at h
  have h1 := (hasSum_nat_add_iff' 1).mpr h
  simp only [Finset.range_one, Finset.sum_singleton, Ring.choose_zero_right, pow_zero,
    mul_one] at h1
  have h2 := h1.neg
  rw [show -((1 + -x) ^ m - 1) = 1 - (1 - x) ^ m by ring_nf] at h2
  convert h2 using 2 with n
  rw [neg_pow x]; ring

section Kernel
variable {X : Type*} [Fintype X]

private lemma PSDKernel.one_sub_rpow {K : X → X → ℝ} (hK : PSDKernel K) {m : ℝ} (hm0 : 0 < m)
    (hm1 : m < 1) (h : ∀ x y, |K x y| < 1) : PSDKernel fun x y => 1 - (1 - K x y) ^ m :=
  .of_hasSum (fun n => (hK.pow_succ n).const_mul (rpow_coeff_nonneg hm0 hm1 n))
    fun x y => hasSum_one_sub_rpow (h x y)

private lemma PSDKernel.neg_log {K : X → X → ℝ} (hK : PSDKernel K) (h : ∀ x y, |K x y| < 1) :
    PSDKernel fun x y => -Real.log (1 - K x y) :=
  .of_hasSum (K := fun n x y => (n + 1 : ℝ)⁻¹ * K x y ^ (n + 1))
    (fun n => (hK.pow_succ n).const_mul (by positivity))
    fun x y => by simpa only [div_eq_inv_mul] using Real.hasSum_pow_div_log_of_abs_lt_one (h x y)

/-- Compressing a kernel along a matrix `M` keeps it positive semidefinite. -/
private lemma PSDKernel.compress {Y : Type*} [Fintype Y] {K : X → X → ℝ} (hK : PSDKernel K)
    (M : Y → X → ℝ) : PSDKernel fun a b => ∑ x, ∑ y, M a x * M b y * K x y := by
  refine ⟨fun a b => ?_, fun v => ?_⟩
  · dsimp only
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hK.1 x y]; ring
  · have h := hK.2 fun x => ∑ a, v a * M a x
    have e : ∑ x, ∑ y, (∑ a, v a * M a x) * (∑ b, v b * M b y) * K x y =
        ∑ a, ∑ b, v a * v b * ∑ x, ∑ y, M a x * M b y * K x y := by
      simp only [Finset.sum_mul_sum]
      simp only [Finset.sum_mul, Finset.mul_sum]
      calc _ = ∑ x, ∑ a, ∑ y, ∑ b, v a * M a x * (v b * M b y) * K x y :=
            Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = ∑ a, ∑ x, ∑ b, ∑ y, v a * M a x * (v b * M b y) * K x y := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = ∑ a, ∑ b, ∑ x, ∑ y, v a * M a x * (v b * M b y) * K x y :=
            Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    rwa [e] at h

end Kernel

/-- **Kernel inequality behind the interpolation bound.** Average positive-semidefinite kernels
`x t` with entries in `[0, ρ]`, `ρ < 1`, over `t` with weights `P` and over field values with
weights `p`. Then the logarithmic `m`-th moments satisfy `A - 2 B + C ≤ 0`, here multiplied by
`|I| ^ 2`. -/
theorem interpolation_kernel_inequality {T I Θ : Type*} [Fintype T] [Fintype I] [Fintype Θ]
    {m ρ : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (hρ : ρ < 1)
    {P : T → ℝ} (hP : ∀ t, 0 ≤ P t) (hP1 : ∑ t, P t = 1)
    {p : Θ → ℝ} (hp : ∀ θ, 0 ≤ p θ) (hp1 : ∑ θ, p θ = 1)
    {x : T → I ⊕ Θ → I ⊕ Θ → ℝ} (hx : ∀ t, PSDKernel (x t))
    (hx0 : ∀ t z z', 0 ≤ x t z z') (hxρ : ∀ t z z', x t z z' ≤ ρ) :
    ∑ i, ∑ j, Real.log (∑ t, P t * (1 - x t (.inl i) (.inl j)) ^ m) +
      (Fintype.card I : ℝ) ^ 2 *
        Real.log (∑ t, P t * ∑ θ, ∑ θ', p θ * p θ' * (1 - x t (.inr θ) (.inr θ')) ^ m) ≤
      2 * (Fintype.card I : ℝ) *
        ∑ i, Real.log (∑ t, P t * ∑ θ, p θ * (1 - x t (.inl i) (.inr θ)) ^ m) := by
  classical
  let Y : I ⊕ Θ → I ⊕ Θ → ℝ := fun z z' => ∑ t, P t * (1 - (1 - x t z z') ^ m)
  have hY : PSDKernel Y := .sum _ fun t _ =>
    ((hx t).one_sub_rpow hm0 hm1 fun z z' => by
      rw [abs_of_nonneg (hx0 t z z')]; exact (hxρ t z z').trans_lt hρ).const_mul (hP t)
  let M : Option I → I ⊕ Θ → ℝ := fun a z => match a, z with
    | some i, .inl j => if i = j then 1 else 0
    | some _, .inr _ => 0
    | none, .inl _ => 0
    | none, .inr θ => p θ
  let c : ℝ := (1 - ρ) ^ m
  have hc : 0 < c := Real.rpow_pos_of_pos (by linarith) m
  have hYbd : ∀ z z', 0 ≤ Y z z' ∧ Y z z' ≤ 1 - c := fun z z' => by
    have h1 : ∀ t, 0 ≤ 1 - (1 - x t z z') ^ m := fun t => sub_nonneg.mpr
      (Real.rpow_le_one (by linarith [hxρ t z z']) (by linarith [hx0 t z z']) hm0.le)
    have h2 : ∀ t, 1 - (1 - x t z z') ^ m ≤ 1 - c := fun t => sub_le_sub_left
      (Real.rpow_le_rpow (by linarith) (by linarith [hxρ t z z']) hm0.le) _
    refine ⟨Finset.sum_nonneg fun t _ => mul_nonneg (hP t) (h1 t), ?_⟩
    calc Y z z' ≤ ∑ t, P t * (1 - c) :=
          Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (h2 t) (hP t)
      _ = 1 - c := by rw [← Finset.sum_mul, hP1, one_mul]
  let D : Option I → Option I → ℝ := fun a b => ∑ z, ∑ z', M a z * M b z' * Y z z'
  have hD : PSDKernel D := hY.compress M
  have hM0 : ∀ a z, 0 ≤ M a z := by
    rintro (_ | i) (j | θ) <;> simp only [M, le_refl, hp]
    split_ifs <;> norm_num
  have hM1 : ∀ a, ∑ z, M a z = 1 := by
    rintro (_ | i) <;> simp [M, Fintype.sum_sum_type, hp1]
  have hDbd : ∀ a b, |D a b| < 1 := fun a b => by
    have h0 : 0 ≤ D a b := Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun z' _ =>
      mul_nonneg (mul_nonneg (hM0 a z) (hM0 b z')) (hYbd z z').1
    rw [abs_of_nonneg h0]
    calc D a b ≤ ∑ z, ∑ z', M a z * M b z' * (1 - c) :=
          Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun z' _ =>
            mul_le_mul_of_nonneg_left (hYbd z z').2 (mul_nonneg (hM0 a z) (hM0 b z'))
      _ = 1 - c := by
          simp only [← Finset.sum_mul, ← Finset.mul_sum, hM1, one_mul]
      _ < 1 := by linarith
  have key := (hD.neg_log hDbd).2 fun a => a.elim (-(Fintype.card I : ℝ)) fun _ => 1
  have hsub : ∀ z z', 1 - Y z z' = ∑ t, P t * (1 - x t z z') ^ m := fun z z' => by
    simp only [Y, mul_sub, mul_one, Finset.sum_sub_distrib, hP1]; ring
  have hij : ∀ i j, 1 - D (some i) (some j) =
      ∑ t, P t * (1 - x t (.inl i) (.inl j)) ^ m := fun i j => by
    rw [← hsub]; simp [D, M, Fintype.sum_sum_type]
  have hi : ∀ i, 1 - D (some i) none =
      ∑ t, P t * ∑ θ, p θ * (1 - x t (.inl i) (.inr θ)) ^ m := fun i => by
    have h1 : D (some i) none = ∑ θ, p θ * Y (.inl i) (.inr θ) := by
      simp [D, M, Fintype.sum_sum_type]
    have h2 : 1 - ∑ θ, p θ * Y (.inl i) (.inr θ) =
        ∑ θ, p θ * (1 - Y (.inl i) (.inr θ)) := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hp1]
    rw [h1, h2]
    simp only [hsub, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun θ _ => by ring
  have hi' : ∀ i, D none (some i) = D (some i) none := fun i => hD.1 _ _
  have hn : 1 - D none none =
      ∑ t, P t * ∑ θ, ∑ θ', p θ * p θ' * (1 - x t (.inr θ) (.inr θ')) ^ m := by
    have h1 : D none none = ∑ θ, ∑ θ', p θ * p θ' * Y (.inr θ) (.inr θ') := by
      simp [D, M, Fintype.sum_sum_type]
    have h2 : 1 - ∑ θ, ∑ θ', p θ * p θ' * Y (.inr θ) (.inr θ') =
        ∑ θ, ∑ θ', p θ * p θ' * (1 - Y (.inr θ) (.inr θ')) := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, ← Finset.mul_sum, hp1]
    rw [h1, h2]
    simp only [hsub, Finset.mul_sum]
    rw [Finset.sum_comm (s := (Finset.univ : Finset T))]
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun θ' _ => by ring
  simp only [Fintype.sum_option, Option.elim, hi', hij, hi, hn] at key
  simp only [one_mul, mul_one, Finset.sum_add_distrib, Finset.sum_neg_distrib, mul_neg,
    neg_mul, neg_neg, ← Finset.mul_sum] at key
  nlinarith [key]

end Papers.arxiv_2610_40510
