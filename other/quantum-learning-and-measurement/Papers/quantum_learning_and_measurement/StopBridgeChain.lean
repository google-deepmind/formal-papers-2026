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

public import Papers.quantum_learning_and_measurement.StopBridgeBenchmark

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Information in a sequence of classical records

The second experiment may be selected on seeing any first record.
The score cross term cancels separately for each first record, including
records of zero probability at the operating point.
-/

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type} [Fintype ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
  {Q : ι → E → ℝ} {P : ∀ i, Ω i → E → ℝ} {F G : E → ℝ}

/-- `chain` is given by `Q z.1 x * P z.1 z.2 x`. -/
def chain {E : Type} (Q : ι → E → ℝ) (P : ∀ i, Ω i → E → ℝ) (z : Σ i, Ω i) (x : E) :=
  Q z.1 x * P z.1 z.2 x

theorem Law.chain_diff (hq : Law Q) (hp : ∀ i, Law (P i)) (v : E) (z : Σ i, Ω i) :
    HasDerivAt (line v (chain Q P z))
      (deriv (line v (Q z.1)) 0 * P z.1 z.2 0 + Q z.1 0 * deriv (line v (P z.1 z.2)) 0) 0 := by
  have hd := ((hq.smooth v).diff z.1).hasDerivAt.fun_mul
    (((hp z.1).smooth v).diff z.2).hasDerivAt
  simp only [observe,line,zero_smul] at hd
  exact hd

theorem Law.chain (hq : Law Q) (hp : ∀ i, Law (P i)) : Law (chain Q P) := by
  constructor
  · intro v
    exact ⟨fun z t => mul_nonneg ((hq.smooth v).nonneg z.1 t)
        (((hp z.1).smooth v).nonneg z.2 t),
      fun z => (hq.chain_diff hp v z).differentiableAt⟩
  · intro x
    rw [Fintype.sum_sigma]
    simp only [StopBridge.chain, ← Finset.mul_sum, fun i => (hp i).total, mul_one,hq.total]

theorem chain_identity {a b x y : ℝ} (ha : a = 0 → x = 0) (hb : b = 0 → y = 0) :
    (x * b + a * y)^2 / (a * b) = x ^ 2 / a * b + 2 * x * y + a * (y^2 / b) := by
  by_cases h : a = 0
  · simp [h,ha h]
  by_cases k : b = 0
  · simp [k,hb k]
  field_simp
  ring

theorem Law.info_chain (hq : Law Q) (hp : ∀ i, Law (P i)) (v : E) :
    StopFilter.information (observe v (StopBridge.chain Q P)) =
      StopFilter.information (observe v Q) +
        ∑ i, Q i 0 * StopFilter.information (observe v (P i)) := by
  have hz (i) : Q i 0 = 0 → deriv (line v (Q i)) 0 = 0 :=
    fun he => (hq.smooth v).null i (by simpa only [observe,line,zero_smul] using he)
  have hz' (i) (y) : P i y 0 = 0 → deriv (line v (P i y)) 0 = 0 :=
    fun he => ((hp i).smooth v).null y (by simpa only [observe,line,zero_smul] using he)
  rw [((hq.chain hp).smooth v).information,(hq.smooth v).information,
    Fintype.sum_sigma, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [((hp i).smooth v).information]
  have he (y : Ω i) :
      deriv (observe v (StopBridge.chain Q P) ⟨i,y⟩) 0 ^ 2 /
        observe v (StopBridge.chain Q P) ⟨i,y⟩ 0 =
      deriv (line v (Q i)) 0 ^ 2 / Q i 0 * P i y 0 +
        2 * deriv (line v (Q i)) 0 * deriv (line v (P i y)) 0 +
        Q i 0 * (deriv (line v (P i y)) 0 ^ 2 / P i y 0) := by
    rw [show deriv (observe v (StopBridge.chain Q P) ⟨i,y⟩) 0 = _ from
      (hq.chain_diff hp v ⟨i,y⟩).deriv]
    simpa only [observe, line, StopBridge.chain, zero_smul] using chain_identity (hz i) (hz' i y)
  simp only [he, sum_add_distrib, ← Finset.mul_sum, (hp i).total, (hp i).stationary,
    mul_zero, add_zero, mul_one]
  simp only [observe, line, zero_smul]

theorem LawBound.chain (hq : LawBound Q G) (hp : ∀ i, LawBound (P i) F) :
    LawBound (StopBridge.chain Q P) (fun v => G v + F v) := by
  have hl := fun i => (hp i).toLaw
  refine ⟨hq.toLaw.chain hl, fun v => ?_⟩
  rw [hq.info_chain hl]
  refine add_le_add (hq.info v) ?_
  calc
    _ ≤ ∑ i, Q i 0 * F v := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left ((hp i).info v)
        (by simpa only [observe,line,zero_smul] using (hq.smooth v).nonneg i 0)
    _ = _ := by rw [← sum_mul, hq.total, one_mul]

theorem LawBound.mix {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (hp : ∀ i, LawBound (P i) F) : LawBound (mixed w P) F := by
  have hh : LawBound (fun i (_ : E) => w i) (fun _ => 0) := by
    have hl : Law (fun i (_ : E) => w i) :=
      ⟨fun _ => ⟨fun i _ => hw i, fun _ => differentiableAt_const _⟩, fun _ => ht⟩
    refine ⟨hl, fun v => ?_⟩
    rw [(hl.smooth v).information]
    have hz (i) : deriv (observe v (fun i (_ : E) => w i) i) 0 = 0 :=
      (hasDerivAt_const 0 (w i)).deriv
    simp only [hz, zero_pow (by decide : 2 ≠ 0),zero_div,sum_const_zero, le_refl]
  have hb := hh.chain hp
  simp only [zero_add] at hb
  exact hb

end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
