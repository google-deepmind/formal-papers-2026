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

public import Papers.quantum_learning_and_measurement.ResetBridgeDerivative

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Summing centered and residual costs on all instructions
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset

open scoped Kronecker
namespace Archive

variable {n α β γ ι : Type} [Fintype n] [DecidableEq n]
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ] [Fintype ι]
variable {V : Submodule ℝ (Mat n)} {X Y E R : Mat n} {M : ℕ}

/-- `bill` is given by `Real.sqrt p * Real.sqrt (4*e+p*q) + 2*p*m*r`. -/
def bill (p e q m r : ℝ) : ℝ := Real.sqrt p * Real.sqrt (4*e+p*q) + 2*p*m*r

lemma extend_bill {p e q m r u v b d x y : ℝ}
    (hp : 0 ≤ p) (hu : 4 * u ≤ b ^ 2)
    (h₁ : |d - (x + y)| ≤ bill p (e + p * u) (q - b ^ 2) (m - v) r)
    (h₂ : |y| ≤ 2 * p * v * r) :
    |d-x| ≤ bill p e q m r := by
  have hs := mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (show 4*(e+p*u)+p*(q-b^2) ≤ 4*e+p*q by
      linarith only [mul_le_mul_of_nonneg_left hu hp])) (Real.sqrt_nonneg p)
  have he : |d-x| ≤ |d-(x+y)| + |y| :=
    (show d-x = d-(x+y)+y by ring) ▸ abs_add_le (d-(x+y)) y
  unfold bill at *
  linarith only [he,hs,h₁,h₂]

lemma sum_bill {p e d x : ι → ℝ} {q m r : ℝ}
    (hp : ∀ i, 0 ≤ p i) (he : ∀ i, 0 ≤ e i) (hq : 0 ≤ q)
    (h : ∀ i, |d i - x i| ≤ bill (p i) (e i) q m r) :
    |(∑ i, d i) - ∑ i, x i| ≤ bill (∑ i, p i) (∑ i, e i) q m r := by
  have hs := Real.sum_sqrt_mul_sqrt_le Finset.univ hp
    (show ∀ i, 0 ≤ 4*e i + p i*q from fun i =>
      add_nonneg (mul_nonneg (by norm_num) (he i)) (mul_nonneg (hp i) hq))
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul] at hs
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ => h i).trans ?_)
  unfold bill
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,← Finset.mul_sum]
  exact add_le_add hs le_rfl

/-- `squaredSum` is given by `(l.map fun i => (b i)^2).sum`. -/
def squaredSum (b : ℕ → ℝ) (l : List ℕ) : ℝ := (l.map fun i => (b i)^2).sum

@[simp] lemma squaredSum_nil (b : ℕ → ℝ) : squaredSum b [] = 0 := rfl

@[simp] lemma squaredSum_cons (b : ℕ → ℝ) (i : ℕ) (l : List ℕ) :
    squaredSum b (i::l) = (b i)^2 + squaredSum b l := by simp [squaredSum]

lemma squaredSum_nonneg (b : ℕ → ℝ) (l : List ℕ) : 0 ≤ squaredSum b l := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih => rw [squaredSum_cons];exact add_nonneg (sq_nonneg _) ih

/-- `Budget` is given by `∀ l ∈ L, squaredSum b l ≤ q ∧ (l.sum : ℝ) ≤ m`. -/
def Budget (L : Set (List ℕ)) (b : ℕ → ℝ) (q m : ℝ) : Prop :=
  ∀ l ∈ L, squaredSum b l ≤ q ∧ (l.sum : ℝ) ≤ m

lemma Budget.tail {L : Set (List ℕ)} {b : ℕ → ℝ} {q m : ℝ} (i : ℕ)
    (h : Budget L b q m) :
    Budget {l | i::l ∈ L} b (q-(b i)^2) (m-i) := by
  intro l hl
  have hh := h (i::l) hl
  rw [squaredSum_cons,List.sum_cons,Nat.cast_add] at hh
  constructor <;> linarith only [hh.1,hh.2]

/-- `BlockBounds` is given by `∀ l ∈ L, ∀ i ∈ l, ∀ {ω : Type} [Fintype ω] (H : ω → Mat (Fin i →
n)), (∀ y, (H y).PosSemidef) → normalized V (∑ y, H y) → Real.sqrt (fisher H X E) ≤ b i`. -/
def BlockBounds (V : Submodule ℝ (Mat n)) (X E : Mat n) (L : Set (List ℕ)) (b : ℕ → ℝ) :
    Prop :=
  ∀ l ∈ L, ∀ i ∈ l, ∀ {ω : Type} [Fintype ω] (H : ω → Mat (Fin i → n)),
    (∀ y, (H y).PosSemidef) → normalized V (∑ y, H y) → Real.sqrt (fisher H X E) ≤ b i

lemma BlockBounds.tail {L : Set (List ℕ)} {b : ℕ → ℝ} (i : ℕ)
    (h : BlockBounds V X E L b) : BlockBounds V X E {l | i::l ∈ L} b := by
  intro l hl j hj
  exact h (i::l) hl j (List.mem_cons_of_mem _ hj)

/-- `Sensitive` has type `Prop` in summing centered and residual costs on all instructions. -/
def Sensitive (P : Mat n → Mat α → ℝ) (f : ℝ → Mat n) (t r : ℝ)
    (L : Set (List ℕ)) (b : ℕ → ℝ) : Prop :=
  ∀ {κ : Type} [Fintype κ] {U W : Matrix α κ ℂ} {Z : Mat α} {ρ : ℝ → Mat α} {q m : ℝ},
    ρ t = U*Uᴴ → HasDerivAt ρ (velocityOf U W + Z) t → Budget L b q m →
      ∃ d, HasDerivAt (fun u => P (f u) (ρ u)) d t ∧
        |d - P (f t) Z| ≤ bill (mass U) (mass W) q m r

omit [Fintype n] [DecidableEq n] in
lemma end_sensitive {P : Mat α → ℝ} (hp : Readout P) (f : ℝ → Mat n) (t : ℝ)
    {r : ℝ} (hr : 0 ≤ r) {L : Set (List ℕ)} (hd : [] ∈ L) (b : ℕ → ℝ) :
    Sensitive (fun _ => P) f t r L b := by
  intro κ _ U W Z ρ q m _ h hq
  refine ⟨P (velocityOf U W + Z),?_,?_⟩
  · obtain ⟨H,K,_,_,_,he⟩ := hp
    simp only [he]
    exact (hasDerivAt_rp h H).sub (hasDerivAt_rp h K)
  rw [hp.add,add_sub_cancel_right]
  obtain ⟨h₁,h₂⟩ := hq [] hd
  simp only [squaredSum_nil,List.sum_nil,Nat.cast_zero] at h₁ h₂
  have hu := mass_nonneg U
  refine (observed U W hp).trans ?_
  unfold bill
  exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (le_add_of_nonneg_right (mul_nonneg hu h₁))) (Real.sqrt_nonneg _)).trans
      (le_add_of_nonneg_right (by positivity))

end Archive
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
