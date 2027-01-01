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

public import Papers.quantum_learning_and_measurement.PaperAuditJensenEndpoints
public import Papers.quantum_learning_and_measurement.PaperAuditFHarmonics
public import Papers.quantum_learning_and_measurement.LearnBridgeProduct

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The product estimate by averaging the first measurement
-/

open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace QuantumLearning.ProductTest.Averaging


theorem cube_base {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {c : ℝ} {Y : Fin 2 →
    Type*} [∀ i, Fintype (Y i)] {Q : ∀ i, Law (Y i)}
    {F : (∀ i, Y i) → ℝ} {a : Y 0 → E} {b : (∀ i : Fin 1, Y i.succ) → E}
    (ht : Tested Q F c) (h : ∀ x y, F (Fin.cons x y) = ⟪a x,b y⟫)
    (ha : ∀ x, ‖a x‖ ≤ 1) (hb : ∀ y, ‖b y‖ ≤ 1) :
    (cube Q).avg (fun z => (F z)^2) ≤ 2 * c := by
  rw [split_energy Q h]
  apply Harmonics.bilinear_two _ _ ha hb
  intro f g hf hg
  obtain ⟨g', hg', rfl⟩ := one_test hg
  have hh := ht.cons hf hg'
  simp_rw [h] at hh
  exact hh

/-- `price` is given by `4 * ∏ j ∈ Ico 2 m, (2 * Real.exp 1) ^ j`. -/
def price (m : ℕ) : ℝ := 4 * ∏ j ∈ Ico 2 m, (2 * Real.exp 1) ^ j

theorem price_step {m : ℕ} (hm : 2 ≤ m) :
    price (m+1) = (2 * Real.exp 1)^m * price m := by
  rw [price,price,prod_Ico_succ_top hm]
  ring

theorem price_pos (m : ℕ) : 0 < price m := by
  exact mul_pos (by norm_num) (prod_pos fun _ _ => by positivity)

theorem price_le {m : ℕ} (hm : 2 ≤ m) : price m ≤ loss m := by
  induction m, hm using Nat.le_induction with
  | base =>
    have he : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    have hb : (2:ℝ)^2 ≤ (2 * Real.exp 1)^2 := pow_le_pow_left₀ (by norm_num) (by linarith) _
    simp only [price,Ico_self,prod_empty,mul_one,loss]
    norm_num at hb
    refine le_trans ?_ (pow_le_pow_right₀ (by linarith : 1 ≤ 2*Real.exp 1) (by decide : 2 ≤ 2*2))
    nlinarith
  | succ m hm ih =>
    rw [price_step hm]
    exact le_trans (mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith [Real.exp_pos 1]) _)
      ih (price_pos _).le (by positivity)) (loss_step _)

variable {n : ℕ} {X : Fin n → Type*}
  {E : ℕ → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, CompleteSpace (E i)]
  [∀ i, Fintype (X i)] {P : ∀ i, Law (X i)}
  {A : Chain X E} {v : E 0} {w : E n} {c : ℝ}

theorem by_averaging (hn : 2 ≤ n) (ha : Contracts A)
    (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) (ht : Tested P (coefficient A v w) c) :
    ((cube P).avg (fun x => coefficient A v w x ^ 2))^n ≤ price n * c^2 := by
  induction n, hn using Nat.le_induction generalizing E c with
  | base =>
    have hb := cube_base ht (coefficient_cons A v w) (first_small ha hv)
      (run_bound (A := rest A) (fun i => ha i.succ) hw)
    refine (pow_le_pow_left₀ (Law.nonneg _ (fun _ => sq_nonneg _)) hb 2).trans_eq ?_
    rw [mul_pow,price,Ico_self,prod_empty]
    ring
  | succ n hn ih =>
    let Q := cube (fun i : Fin n => P i.succ)
    let a : X 0 → E (0+1) := first A v
    let b := run (rest A) w
    let r := (cube P).avg (fun x => coefficient A v w x ^ 2)
    have he : energy (P 0) Q a b = r := (split_energy P (coefficient_cons A v w)).symm
    have hr : 0 ≤ r := Law.nonneg _ (fun _ => sq_nonneg _)
    rcases hr.eq_or_lt with hz | hr
    · change r^(n+1) ≤ _
      rw [← hz, zero_pow (by omega : n+1 ≠ 0)]
      exact mul_nonneg (price_pos _).le (sq_nonneg _)
    have hA : Contracts (rest A) := fun i => ha i.succ
    obtain ⟨k,R,g,hg,hU,hK⟩ := ensemble (first_small ha hv) (run_bound hA hw) hr he
    let U := fun i => ‖vector (P 0) a (g i)‖^2
    let K := fun i => Q.avg (fun y => ⟪vector (P 0) a (g i), b y⟫^2)
    have hd := mul_nonneg (price_pos n).le (sq_nonneg c)
    change r^(n+1) ≤ price (n+1) * c^2
    rw [price_step hn, mul_assoc, ← Real.sq_sqrt hd]
    apply powered (K:=K) (U:=U) R hn (Real.sqrt_nonneg _) hr (fun i => sq_nonneg _) hU hK
    intro i
    rw [Real.sq_sqrt hd]
    let f := g i
    have hf := hg i
    apply at_zero_or_unit (Q:=Q) (b:=b) (u:=vector (P 0) a f) hn
    intro hp
    let u : E (0+1) := vector (P 0) a f
    let z : E (0+1) := ‖u‖⁻¹ • u
    have hz : ‖z‖ ≤ 1 := by
      have hu : 0 < ‖u‖ := hp
      rw [show z = ‖u‖⁻¹ • u from rfl, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ ‖u‖⁻¹),
        inv_mul_cancel₀ hu.ne']
    have ht' : Tested (fun i : Fin n => P i.succ) (coefficient (rest A) z w)
        (‖u‖⁻¹ * c) := by
      intro g hg
      unfold coefficient
      simp_rw [show z = ‖u‖⁻¹ • u from rfl, real_inner_smul_left]
      exact ((ht.peel (coefficient_cons A v w) hf).smul
        (inv_nonneg.mpr (norm_nonneg _))) g hg
    have hi := ih hA hz hw ht'
    unfold coefficient at hi
    simp_rw [show z = ‖u‖⁻¹ • u from rfl, real_inner_smul_left, mul_pow, Law.left] at hi
    rw [mul_pow _ c]
    exact hi

end QuantumLearning.ProductTest.Averaging

end

end Papers.quantum_learning_and_measurement
