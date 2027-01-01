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

public import Papers.quantum_learning_and_measurement.PulsePolynomial

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Rational isometry synthesis by finitely many cyclic pulses

We work directly in frequency coordinates. The common monic denominator
is given as a list of upper-half-plane roots with repetitions. Numerators
may have degree at most the length of this list. No minimality, genericity
or full-rank assumption about a residue is needed.

The proof extends the Gram identity from the real axis as a polynomial
identity. For each pole a, project onto the range of the numerator at a.
That projection annihilates the numerator at the reflected point. Dividing
in complementary subspaces removes the pole and reduces the degree budget.
The same projections work for all inputs, including a rectangular isometry.
-/

noncomputable section
namespace QuantumLearning.Pulse
open Submodule Polynomial
open scoped ComplexConjugate InnerProductSpace
open Complex (I normSq)

/-- A center plus i times a strictly positive width. -/
abbrev Pole := {z : ℂ // 0 < z.im}

/-- `denominator` in rational isometry synthesis by finitely many cyclic pulses. -/
def denominator : List Pole → ℂ[X]
  | [] => 1
  | a :: l => (X - C (a : ℂ)) * denominator l

/-- `allpass` is given by `(z - conj (a : ℂ)) / (z - (a : ℂ))`. -/
def allpass (a : Pole) (z : ℂ) : ℂ := (z - conj (a : ℂ)) / (z - (a : ℂ))

theorem pole_ne_real (a : Pole) (x : ℝ) : (x : ℂ) - (a : ℂ) ≠ 0 := by
  intro h
  have e := congrArg Complex.im (sub_eq_zero.mp h)
  exact a.property.ne e

theorem denominator_cons (a : Pole) (l : List Pole) (z : ℂ) :
    (denominator (a :: l)).eval z = (z - (a : ℂ)) * (denominator l).eval z := by
  rw [denominator, eval_mul, eval_sub, eval_X, eval_C]

theorem denominator_ne (l : List Pole) (x : ℝ) : (denominator l).eval (x : ℂ) ≠ 0 := by
  induction l with
  | nil => simp [denominator]
  | cons a l ih => rw [denominator_cons]; exact mul_ne_zero (pole_ne_real a x) ih

/-- The transfer factor is exactly the phase of the time-domain solution. -/
theorem allpass_real (a : Pole) (x : ℝ) :
    allpass a x = phase a.val.im (x - a.val.re) := by
  have e : conj a.val = (a.val.re : ℂ) - I * a.val.im := by
    apply Complex.ext <;> simp
  rw [allpass, phase, Complex.ofReal_sub, e]
  congr 1
  · ring
  · linear_combination Complex.re_add_im a.val

theorem allpass_unit (a : Pole) (x : ℝ) : normSq (allpass a x) = 1 := by
  rw [allpass_real]
  exact phase_normSq a.property _

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- The head of a pulse list acts last. -/
abbrev Train (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :=
  List (Pole × Submodule ℂ E)

/-- `run` in rational isometry synthesis by finitely many cyclic pulses. -/
def run : Train E → ℂ → E → E
  | [], _, x => x
  | (a, K) :: l, z, x => gate K (allpass a z) (run l z x)

theorem run_inner (l : Train E) (x : ℝ) (v w : E) :
    ⟪run l x v, run l x w⟫_ℂ = ⟪v, w⟫_ℂ := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    obtain ⟨a, K⟩ := b
    rw [run, run, gate_inner K (allpass_unit a x), ih]

lemma clear_gate (a : Pole) (K : Submodule ℂ E) {z : ℂ} (hz : z - (a : ℂ) ≠ 0) (v : E) :
    (z - (a : ℂ)) • gate K (allpass a z) v =
      (z - (a : ℂ)) • v + ((a : ℂ) - conj (a : ℂ)) • K.starProjection v := by
  rw [gate, smul_add, smul_smul]
  have h : (z - (a : ℂ)) * (allpass a z - 1) = (a : ℂ) - conj (a : ℂ) := by
    rw [allpass]
    field_simp
    ring
  rw [h]

section Gram
variable {A : Type*}

/-- A common Gram matrix after dividing out the common scalar denominator. -/
def HasGram (l : List Pole) (V : ℂ → A → E) (G : A → A → ℂ) : Prop :=
  ∀ (x : ℝ) (i j : A), ⟪V x i, V x j⟫_ℂ =
    conj ((denominator l).eval (x : ℂ)) * (denominator l).eval (x : ℂ) * G i j

variable {G : A → A → ℂ} {V : ℂ → A → E}

lemma gram_step {a : Pole} {l : List Pole}
    (hp : ∀ i, PolyVec (l.length + 1) (fun z => V z i))
    (hg : HasGram (a :: l) V G) :
    ∃ (K : Submodule ℂ E) (W : ℂ → A → E),
      (∀ i, PolyVec l.length (fun z => W z i)) ∧ HasGram l W G ∧
      ∀ z : ℂ, z - (a : ℂ) ≠ 0 → ∀ i,
        V z i = (z - (a : ℂ)) • gate K (allpass a z) (W z i) := by
  let K := span ℂ (Set.range (V a))
  have hmem (j) : V a j ∈ K := subset_span ⟨j, rfl⟩
  have horth (i) : V (conj (a : ℂ)) i ∈ Kᗮ := by
    have hle : K ≤ (ℂ ∙ V (conj (a : ℂ)) i)ᗮ := by
      apply span_le.mpr
      rintro _ ⟨j, rfl⟩
      apply mem_orthogonal_singleton_iff_inner_right.mpr
      have h := (hp i).reflected_identity (hp j) (q := denominator (a :: l))
        (c := G i j) (fun x => hg x i j) a
      rwa [denominator_cons, denominator_cons, sub_self, zero_mul, mul_zero, zero_mul] at h
    rw [Submodule.mem_orthogonal']
    exact fun _ hy => mem_orthogonal_singleton_iff_inner_right.mp (hle hy)
  choose U hU eU using fun i => cancel_pair (hp i) (a : ℂ) K (hmem i) (horth i)
  let W := fun z i => U i z
  have e (z : ℂ) (hz : z - (a : ℂ) ≠ 0) (i) :
      V z i = (z - (a : ℂ)) • gate K (allpass a z) (W z i) := by
    rw [clear_gate _ _ hz]
    exact eU i z
  refine ⟨K, W, hU, ?_, e⟩
  intro x i j
  have h := hg x i j
  have hz := pole_ne_real a x
  have hn : conj ((x : ℂ) - (a : ℂ)) ≠ 0 := by
    intro he
    exact hz (by simpa only [map_zero, Complex.conj_conj] using congrArg (conj : ℂ → ℂ) he)
  rw [e _ hz i, e _ hz j, inner_smul_left, inner_smul_right, gate_inner _ (allpass_unit _ _),
    denominator_cons, map_mul] at h
  apply mul_left_cancel₀ hn
  apply mul_left_cancel₀ hz
  linear_combination h

/-- Simultaneous factorization for all columns, with one projection per
denominator factor. The identity holds at every complex frequency away
from the given poles, even at the reflected zeros. -/
theorem factor_gram (l : List Pole) (hp : ∀ i, PolyVec l.length (fun z => V z i))
    (hg : HasGram l V G) :
    ∃ (b : A → E) (p : Train E), p.map Prod.fst = l ∧
      (∀ i j, ⟪b i, b j⟫_ℂ = G i j) ∧
      ∀ z : ℂ, (denominator l).eval z ≠ 0 → ∀ i,
        V z i = (denominator l).eval z • run p z (b i) := by
  induction l generalizing V with
  | nil =>
    refine ⟨V 0, [], rfl, ?_, ?_⟩
    · intro i j
      simpa [denominator] using hg 0 i j
    · intro z _ i
      simpa [denominator, run] using (hp i).const_of_degree_zero z
  | cons a l ih =>
    obtain ⟨K, W, hw, hgw, e⟩ := gram_step hp hg
    obtain ⟨b, p, hpl, hb, he⟩ := ih hw hgw
    refine ⟨b, (a, K) :: p, by simp [hpl], hb, ?_⟩
    intro z hz i
    rw [denominator_cons, mul_ne_zero_iff] at hz
    rw [e z hz.1, he z hz.2, gate_smul, smul_smul, denominator_cons, run]

end Gram

omit [FiniteDimensional ℂ E] in
/-- No assumption of linearity is needed beyond preserving every pairing. -/
theorem linear_of_inner {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    (b : A → E) (h : ∀ i j, ⟪b i, b j⟫_ℂ = ⟪i, j⟫_ℂ) :
    ∃ U : A →ₗᵢ[ℂ] E, ∀ i, U i = b i := by
  have ha : ∀ i j, b (i + j) = b i + b j := by
    intro i j
    rw [← sub_eq_zero, ← @inner_self_eq_zero ℂ]
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, h]
    ring
  have hs : ∀ c : ℂ, ∀ i, b (c • i) = c • b i := by
    intro c i
    rw [← sub_eq_zero, ← @inner_self_eq_zero ℂ]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, h]
    ring
  let T : A →ₗ[ℂ] E := { toFun := b, map_add' := ha, map_smul' := hs }
  exact ⟨T.isometryOfInner h, fun _ => rfl⟩

/-- The isometry version, with a fixed initial linear isometry. -/
theorem factor_isometry {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    (l : List Pole) (V : ℂ → A → E)
    (hp : ∀ i, PolyVec l.length (fun z => V z i))
    (hi : ∀ (x : ℝ) (i j : A),
      ⟪((denominator l).eval (x : ℂ))⁻¹ • V x i,
        ((denominator l).eval (x : ℂ))⁻¹ • V x j⟫_ℂ = ⟪i, j⟫_ℂ) :
    ∃ (B : A →ₗᵢ[ℂ] E) (p : Train E), p.map Prod.fst = l ∧
      ∀ z : ℂ, (denominator l).eval z ≠ 0 → ∀ i,
        ((denominator l).eval z)⁻¹ • V z i = run p z (B i) := by
  have hg : HasGram l V (fun i j => ⟪i, j⟫_ℂ) := by
    intro x i j
    dsimp only
    have hn := denominator_ne l x
    rw [← hi x i j, inner_smul_left, inner_smul_right, map_inv₀]
    have hc : conj ((denominator l).eval (x : ℂ)) ≠ 0 := by
      intro he
      exact hn (by simpa only [map_zero, Complex.conj_conj] using congrArg (conj : ℂ → ℂ) he)
    field_simp
  obtain ⟨b, p, hpl, hb, he⟩ := factor_gram l hp hg
  obtain ⟨B, hB⟩ := linear_of_inner b hb
  refine ⟨B, p, hpl, fun z hz i => ?_⟩
  rw [hB, he z hz, inv_smul_smul₀ hz]

/-- A normalized vector response suffices in the classical-outcome problem. -/
theorem factor_column (l : List Pole) (v : ℂ → E) (hp : PolyVec l.length v)
    (hn : ∀ x : ℝ, ‖v x‖ ^ 2 = ‖(denominator l).eval (x : ℂ)‖ ^ 2) :
    ∃ (b : E) (p : Train E), p.map Prod.fst = l ∧ ‖b‖ ^ 2 = 1 ∧
      ∀ z : ℂ, (denominator l).eval z ≠ 0 →
        ((denominator l).eval z)⁻¹ • v z = run p z b := by
  have hg : HasGram l (fun z (_ : Unit) => v z) (fun _ _ => 1) := by
    intro x _ _
    rw [inner_self_eq_norm_sq_to_K, Complex.conj_mul', mul_one]
    simpa only [Complex.ofReal_pow] using! congrArg Complex.ofReal (hn x)
  obtain ⟨b, p, hpl, hb, he⟩ := factor_gram l (fun _ => hp) hg
  refine ⟨b (), p, hpl, ?_, fun z hz => ?_⟩
  · have h := hb () ()
    rw [inner_self_eq_norm_sq_to_K] at h
    exact Complex.ofReal_injective (by simpa only [Complex.ofReal_one, Complex.ofReal_pow] using! h)
  · exact (inv_smul_eq_iff₀ hz).mpr (he z hz ())

end QuantumLearning.Pulse


end

end Papers.quantum_learning_and_measurement
