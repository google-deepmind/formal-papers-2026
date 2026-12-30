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

public import Papers.quantum_learning_and_measurement.WordFamilyBase
public import Papers.quantum_learning_and_measurement.WordBinaryGrid

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# One common assignment across the family

For each slot we bound the geometric mean of its two dual multipliers
by their arithmetic mean. The deterministic completions are then shared
by every word containing the slot. No branch is normalized separately.
-/

open Matrix Phase
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.WordBinary
open WordFamily

private theorem average_bound {x y a b r z : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : 0 ≤ r) (hab : a * b ≤ r ^ 2)
    (hz : z ^ 2 ≤ a * x * (b * y)) : z ≤ r * (x + y) / 2 := by
  apply le_of_sq_le_sq _ (by positivity)
  have he := mul_le_mul_of_nonneg_right hab (mul_nonneg hx hy)
  linarith only [hz, he, sq_nonneg (r * (x - y))]

section OneWord
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → Type}
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]

omit [∀ i, DecidableEq (n i)] in
theorem word_bound {E : Mat (∀ i, n i)} {P Q J : ∀ i, Mat (n i)} {a b c : ι → ℝ}
    (he : E.PosSemidef) (hp : ∀ i, (P i).PosSemidef) (hq : ∀ i, (Q i).PosSemidef)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, (a i + b i) / 2 = c i)
    (hd : ∀ i, (fromBlocks (a i • P i) (J i) (J i)ᴴ (b i • Q i)).PosSemidef)
    {r : ℝ} (hr : 0 ≤ r) (hbound : ∏ i, c i ≤ r) :
    ‖(E * Stream.tensor J).trace‖ ≤
      r * (rp E (Stream.tensor P) + rp E (Stream.tensor Q)) / 2 := by
  classical
  have hz := block_cauchy he (Stream.block_psd
    (A := fun i => a i • P i) (B := fun i => b i • Q i) (Z := J) hd)
  rw [Stream.tensor_smul, Stream.tensor_smul, rp_smul, rp_smul] at hz
  apply average_bound (rp_nonneg he (Stream.tensor_psd hp))
    (rp_nonneg he (Stream.tensor_psd hq)) hr _ hz
  have hc' (i : ι) : 0 ≤ c i := by
    rw [← hc i]
    exact div_nonneg (add_nonneg (ha i) (hb i)) (by norm_num)
  apply le_trans _ (pow_le_pow_left₀ (Finset.prod_nonneg fun i _ => hc' i) hbound 2)
  rw [← Finset.prod_mul_distrib, ← Finset.prod_pow]
  refine Finset.prod_le_prod₀ (fun i _ => mul_nonneg (ha i) (hb i)) fun i _ => ?_
  rw [← hc i]
  linarith only [sq_nonneg (a i - b i)]

end OneWord

variable {ι Ω : Type} {n : ι → Type} {R : Ω → Type} [Fintype Ω] [∀ w, Fintype (R w)]
  [∀ i, Fintype (n i)] [DecidableEq ι] [∀ i, DecidableEq (n i)]
  {slots : Ω → Finset ι} {S : Stream.Spaces n}
  {H : ∀ w, R w → Mat (Row n (slots w))}
  {X Y J : ∀ i, Mat (n i)}

theorem common (h : Test slots S H) {c : ι → ℝ} (hd : ∀ i, dual (S i) (J i) (c i))
    {r : ℝ} (hr : 0 ≤ r) (hmax : ∀ w, (∏ i : slots w, c i) ≤ r) :
    (∑ w, ∑ y, ‖(H w y * Stream.tensor (onWord (slots w) J)).trace‖) ≤ r := by
  unfold dual at hd
  choose a b P Q ha hb hp hq hblock hc using hd
  have total (V : ∀ i, Mat (n i)) (hv : ∀ i, proc (S i) (V i)) :
      ∑ w, ∑ y, rp (H w y) (Stream.tensor (onWord (slots w) V)) = 1 := by
    simpa only [rp, Complex.re_sum, Complex.one_re] using congrArg Complex.re (h.normalized V hv)
  calc
    _ ≤ ∑ w, ∑ y, (r / 2) * (rp (H w y) (Stream.tensor (onWord (slots w) P)) +
        rp (H w y) (Stream.tensor (onWord (slots w) Q))) := by
      refine Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun y _ => ?_
      rw [div_mul_eq_mul_div]
      exact word_bound (J := onWord (slots w) J) (P := onWord (slots w) P)
        (Q := onWord (slots w) Q) (a := onWord (slots w) a) (b := onWord (slots w) b)
        (c := onWord (slots w) c) (h.positive w y) (fun i => (hp i).1) (fun i => (hq i).1)
        (fun i => ha i) (fun i => hb i) (fun i => hc i) (fun i => hblock i) hr (hmax w)
    _ = _ := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, total P hp, total Q hq]
      ring

/-- `wordK` is given by `Stream.kappa (onWord I S) (onWord I X) (onWord I Y)`. -/
def wordK (S : Stream.Spaces n) (X Y : ∀ i, Mat (n i)) (I : Finset ι) : ℝ :=
  Stream.kappa (onWord I S) (onWord I X) (onWord I Y)

variable [∀ i, Nonempty (n i)]

theorem disk (h : Test slots S H) (hv : ∀ i, traceless (S i))
    (hx : ∀ i, proc (S i) (X i)) (hy : ∀ i, proc (S i) (Y i))
    {κ : ℝ} (hk : 0 < κ) (hm : ∀ w, wordK S X Y (slots w) ≤ κ)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (∑ w, ∑ y, ‖(H w y * Stream.tensor
      (onWord (slots w) (fun i => line (X i) (Y i) κ z))).trace‖) ≤ Real.exp (11/32) := by
  let J := fun i => line (X i) (Y i) κ z
  let c := fun i => support (S i) (J i)
  have hd (i : ι) : dual (S i) (J i) (c i) := (support_duality (hv i) _).2.1
  have hc (i : ι) : 0 ≤ c i := by
    obtain ⟨a, b, _, _, ha, hb, _, _, _, he⟩ := hd i
    rw [← he]
    positivity
  refine common h hd (Real.exp_pos _).le fun w => ?_
  have hs : (∑ i : slots w, (c i - 1)) ≤ 11/32 :=
    Stream.support_sum (V := onWord (slots w) S)
      (X := onWord (slots w) X) (Y := onWord (slots w) Y)
      (fun i => hv i) (fun i => hx i) (fun i => hy i) hk
      (fun _ hw => (Stream.binaryScore_le_kappa
        (V := onWord (slots w) S) (X := onWord (slots w) X) (Y := onWord (slots w) Y)
        (fun i => hv i) (fun i => hx i) (fun i => hy i) hw).trans (hm w)) hz
  apply le_trans _ (Real.exp_le_exp.mpr hs)
  rw [Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun i _ => hc i)
    fun i _ => by simpa only [sub_add_cancel] using Real.add_one_le_exp (c i - 1)


end QuantumLearning.WordBinary
end

end Papers.quantum_learning_and_measurement
