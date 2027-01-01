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

public import Papers.quantum_learning_and_measurement.PulseSpectral
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.Compactification.OnePoint.Basic

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Uniform rational approximation on the compactified frequency axis

We use Stone–Weierstrass on the one-point compactification. The separating
coordinates 1/(1+x²) and x/(1+x²) generate functions with a common
denominator of the form (1+x²)^n. This gives exactly the class treated by
the polynomial synthesis theorem.
-/

noncomputable section
namespace QuantumLearning.Pulse
open Polynomial Filter Topology
open scoped OnePoint
open Complex (I normSq)

/-- `weight` is given by `1 / (1 + x ^ 2)`. -/
def weight (x : ℝ) : ℝ := 1 / (1 + x ^ 2)

lemma weight_pos (x : ℝ) : 0 < weight x := by unfold weight; positivity

lemma weight_le_one (x : ℝ) : weight x ≤ 1 := by
  rw [weight, div_le_iff₀ (by positivity), one_mul]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma weight_continuous : Continuous weight :=
  continuous_const.div (show Continuous (fun x : ℝ => 1 + x ^ 2) by fun_prop)
    (fun x => (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg x)).ne')

lemma weight_limit : Tendsto weight (cocompact ℝ) (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => x⁻¹) (cocompact ℝ) (𝓝 0) := by
    rw [cocompact_eq_atBot_atTop]
    exact tendsto_inv_atBot_zero.sup tendsto_inv_atTop_zero
  have hn : ∀ᶠ x : ℝ in cocompact ℝ, x ≠ 0 :=
    isCompact_singleton.compl_mem_cocompact
  have hk := (h.pow 2).div ((h.pow 2).add_const 1) (by norm_num)
  simp only [zero_pow (by decide : 2 ≠ 0), zero_div] at hk
  refine hk.congr' ?_
  filter_upwards [hn] with x hx
  simp only [Pi.div_apply, weight]
  field_simp

lemma weighted_id_limit : Tendsto (fun x => x * weight x) (cocompact ℝ) (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => x⁻¹) (cocompact ℝ) (𝓝 0) := by
    rw [cocompact_eq_atBot_atTop]
    exact tendsto_inv_atBot_zero.sup tendsto_inv_atTop_zero
  have hn : ∀ᶠ x : ℝ in cocompact ℝ, x ≠ 0 :=
    isCompact_singleton.compl_mem_cocompact
  have hk := h.div ((h.pow 2).add_const 1) (by norm_num)
  simp only [zero_pow (by decide : 2 ≠ 0), zero_div] at hk
  refine hk.congr' ?_
  filter_upwards [hn] with x hx
  simp only [Pi.div_apply, weight]
  field_simp

/-- `RationalDegree` is given by `∃ p : ℂ[X], p.natDegree ≤ 2 * n ∧ ∀ x : ℝ, p.eval (x : ℂ) = ((f
x * (1 + x ^ 2) ^ n : ℝ) : ℂ)`. -/
def RationalDegree (n : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ p : ℂ[X], p.natDegree ≤ 2 * n ∧
    ∀ x : ℝ, p.eval (x : ℂ) = ((f x * (1 + x ^ 2) ^ n : ℝ) : ℂ)

/-- `RationalLine` is given by `∃ n, RationalDegree n f`. -/
def RationalLine (f : ℝ → ℝ) : Prop := ∃ n, RationalDegree n f

lemma degree_weight_pow (n : ℕ) :
    ((1 + X ^ 2 : ℂ[X]) ^ n).natDegree ≤ 2 * n := by
  apply natDegree_pow_le.trans
  rw [mul_comm 2 n]
  apply Nat.mul_le_mul_left
  exact natDegree_add_le_of_degree_le (by simp) (by simp)

lemma eval_weight_pow (n : ℕ) (x : ℝ) :
    eval (x : ℂ) ((1 + X ^ 2 : ℂ[X]) ^ n) = (((1 + x ^ 2) ^ n : ℝ) : ℂ) := by
  simp

lemma RationalDegree.mono {f : ℝ → ℝ} {m n : ℕ} (h : RationalDegree m f)
    (hm : m ≤ n) : RationalDegree n f := by
  obtain ⟨p, hp, he⟩ := h
  refine ⟨p * (1 + X ^ 2) ^ (n - m),
    natDegree_mul_le.trans ((Nat.add_le_add hp (degree_weight_pow _)).trans (by omega)), ?_⟩
  intro x
  rw [eval_mul, he, eval_weight_pow, ← Complex.ofReal_mul, mul_assoc, ← pow_add,
    Nat.add_sub_of_le hm]

namespace RationalLine
variable {f g : ℝ → ℝ}

lemma const (c : ℝ) : RationalLine (fun _ => c) :=
  ⟨0, C (c : ℂ), by simp, fun _ => by simp⟩

lemma add (hf : RationalLine f) (hg : RationalLine g) :
    RationalLine (fun x => f x + g x) := by
  obtain ⟨m, hm⟩ := hf
  obtain ⟨n, hn⟩ := hg
  obtain ⟨p, hp, ep⟩ := hm.mono (le_max_left m n)
  obtain ⟨q, hq, eq⟩ := hn.mono (le_max_right m n)
  exact ⟨_, p + q, natDegree_add_le_of_degree_le hp hq, fun x => by
    rw [eval_add, ep, eq, ← Complex.ofReal_add, add_mul]⟩

lemma mul (hf : RationalLine f) (hg : RationalLine g) :
    RationalLine (fun x => f x * g x) := by
  obtain ⟨m, p, hp, ep⟩ := hf
  obtain ⟨n, q, hq, eq⟩ := hg
  refine ⟨m + n, p * q, natDegree_mul_le.trans (by omega), fun x => ?_⟩
  rw [eval_mul, ep, eq, ← Complex.ofReal_mul, pow_add]
  congr 1
  ring

lemma sub (hf : RationalLine f) (hg : RationalLine g) :
    RationalLine (fun x => f x - g x) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hf.add ((const (-1)).mul hg)

lemma sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (hf : ∀ j, RationalLine (f j)) :
    RationalLine (fun x => ∑ j ∈ s, f j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | @insert j s hj ih => simpa only [Finset.sum_insert hj] using (hf j).add ih

lemma weight_mem : RationalLine weight := by
  refine ⟨1, 1, by simp, fun x => ?_⟩
  rw [weight, pow_one, div_mul_cancel₀ _ (by positivity), Complex.ofReal_one, eval_one]

lemma weighted_id_mem : RationalLine (fun x => x * weight x) := by
  refine ⟨1, X, by simp, fun x => ?_⟩
  dsimp only
  rw [weight, pow_one, mul_assoc, div_mul_cancel₀ _ (by positivity), mul_one, eval_X]

end RationalLine

/-- `rationalAlgebra` in uniform rational approximation on the compactified frequency axis. -/
def rationalAlgebra : Subalgebra ℝ C(OnePoint ℝ, ℝ) where
  carrier := {f | RationalLine (fun x : ℝ => f x)}
  mul_mem' hf hg := RationalLine.mul hf hg
  add_mem' hf hg := RationalLine.add hf hg
  algebraMap_mem' c := by
    change RationalLine (fun x : ℝ => (algebraMap ℝ C(OnePoint ℝ, ℝ) c) x)
    simp only [_root_.algebraMap_apply]
    exact RationalLine.const _
  zero_mem' := RationalLine.const 0
  one_mem' := RationalLine.const 1

/-- `atInfinity` has type `C(OnePoint ℝ, ℝ)` in uniform rational approximation on the compactified
frequency axis. -/
def atInfinity (f : ℝ → ℝ) (hc : Continuous f) (ht : Tendsto f (cocompact ℝ) (𝓝 0)) :
    C(OnePoint ℝ, ℝ) :=
  OnePoint.continuousMapMk ⟨f, hc⟩ 0 (by rw [coclosedCompact_eq_cocompact]; exact ht)

lemma rational_separates : rationalAlgebra.SeparatesPoints := by
  let u := atInfinity weight weight_continuous weight_limit
  let v := atInfinity _ (continuous_id'.mul weight_continuous) weighted_id_limit
  have hu : u ∈ rationalAlgebra := RationalLine.weight_mem
  have hv : v ∈ rationalAlgebra := RationalLine.weighted_id_mem
  intro x y hxy
  by_cases h : u x = u y
  · refine ⟨v, ⟨v, hv, rfl⟩, fun he => hxy ?_⟩
    induction x using OnePoint.rec with
    | infty =>
      induction y using OnePoint.rec with
      | infty => rfl
      | coe y => exact ((weight_pos y).ne h).elim
    | coe x =>
      induction y using OnePoint.rec with
      | infty => exact ((weight_pos x).ne' h).elim
      | coe y =>
        change weight x = weight y at h
        change x * weight x = y * weight y at he
        rw [h] at he
        exact congrArg OnePoint.some (mul_right_cancel₀ (weight_pos y).ne' he)
  · exact ⟨u, ⟨u, hu, rfl⟩, h⟩

theorem rational_approximation (f : ℝ → ℝ) (hc : Continuous f)
    (ht : Tendsto f (cocompact ℝ) (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : ℝ → ℝ, Continuous g ∧ RationalLine g ∧ ∀ x, |g x - f x| < δ := by
  obtain ⟨g, hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
    rationalAlgebra rational_separates (atInfinity f hc ht) δ hδ
  refine ⟨fun x => g.val x, g.val.continuous.comp OnePoint.continuous_coe, g.property, ?_⟩
  intro x
  have he := (ContinuousMap.dist_apply_le_dist (f := g.val) (g := atInfinity f hc ht)
    (x : OnePoint ℝ)).trans_lt (by rwa [dist_eq_norm])
  rw [Real.dist_eq] at he
  exact he

/-- `unitPole` has type `Pole` in uniform rational approximation on the compactified frequency
axis. -/
def unitPole : Pole := ⟨I, by simp⟩

lemma repeat_denominator (n : ℕ) (x : ℝ) :
    normSq ((denominator (List.replicate n unitPole)).eval (x : ℂ)) = (1 + x ^ 2) ^ n := by
  induction n with
  | zero => simp [denominator]
  | succ n ih =>
    have h : normSq ((x : ℂ) - (unitPole : ℂ)) = 1 + x ^ 2 := by
      simpa [unitPole, add_comm] using normSq_minus_I x 1
    rw [List.replicate_succ, denominator_cons, Complex.normSq_mul, ih, h, pow_succ' (1 + x ^ 2) n]

theorem rational_line_synthesis {ι : Type*} [Fintype ι] {p : ι → ℝ} {q : ℝ → ι → ℝ}
    (hq : ∀ x, IsLaw (q x)) (ht : ∀ j, Tendsto (fun x => q x j) atTop (𝓝 (p j)))
    (hp : ∀ j, RationalLine (fun x => q x j)) : Synthesized p q := by
  choose n hn using hp
  let N := Finset.univ.sup n
  apply polynomial_law_synthesis (List.replicate N unitPole) p q hq ht
  intro j
  simp only [List.length_replicate, repeat_denominator]
  exact (hn j).mono (Finset.le_sup (Finset.mem_univ j))

end QuantumLearning.Pulse


end

end Papers.quantum_learning_and_measurement
