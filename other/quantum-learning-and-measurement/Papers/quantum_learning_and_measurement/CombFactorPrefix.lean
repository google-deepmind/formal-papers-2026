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

public import Papers.quantum_learning_and_measurement.CombFactorCoercive

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Passing the polynomial and positivity hypotheses to every prefix

This isolates the exact matrix Fejér–Riesz input. The only data tested
for polynomiality and positivity below are the final response. The
partial-trace equations recover those properties for all earlier stages.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Polynomial Finset
open scoped Matrix Kronecker ComplexOrder

variable {I A B H : Type}

/-- `TrigMatrix` is given by `∀ i j, Trig (fun z : boundary => (J z i j).re) ∧ Trig (fun z :
boundary => (J z i j).im)`. -/
def TrigMatrix (J : ℂ → Matrix I I ℂ) : Prop :=
  ∀ i j, Trig (fun z : boundary => (J z i j).re) ∧
         Trig (fun z : boundary => (J z i j).im)

theorem trig_const (M : Matrix I I ℂ) : TrigMatrix (fun _ => M) :=
  fun _ _ => ⟨Trig.const _, Trig.const _⟩

theorem TrigMatrix.add {J K : ℂ → Matrix I I ℂ} (hj : TrigMatrix J) (hk : TrigMatrix K) :
    TrigMatrix (fun z => J z + K z) := by
  intro i j
  simp only [Matrix.add_apply, Complex.add_re, Complex.add_im]
  exact ⟨(hj i j).1.add (hk i j).1, (hj i j).2.add (hk i j).2⟩

theorem TrigMatrix.smul {J : ℂ → Matrix I I ℂ} (hj : TrigMatrix J) {g : ℂ → ℝ}
    (hg : Trig (fun z : boundary => g z)) :
    TrigMatrix (fun z => g z • J z) := by
  intro i j
  simp only [Matrix.smul_apply, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  exact ⟨hg.mul (hj i j).1, hg.mul (hj i j).2⟩

theorem TrigMatrix.congr {J K : ℂ → Matrix I I ℂ} (hj : TrigMatrix J)
    (he : Set.EqOn J K boundary) : TrigMatrix K := by
  have h : (fun z : boundary => J z) = (fun z : boundary => K z) :=
    funext (fun z => he z.property)
  intro i j
  have hh := hj i j
  simp_rw [show ∀ z : boundary, J z = K z from fun z => congrFun h z] at hh
  exact hh

theorem trig_sum {ι : Type} (s : Finset ι) (M : ι → ℂ → Matrix I I ℂ)
    (h : ∀ i, TrigMatrix (M i)) : TrigMatrix (fun z => ∑ i ∈ s, M i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using (trig_const (0 : Matrix I I ℂ))
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i).add ih

/-- `slice` is given by `J.submatrix (fun i => (b, a, i)) (fun i => (b, a, i))`. -/
def slice (a : A) (b : B) (J : Matrix (B × A × H) (B × A × H) ℂ) : Matrix H H ℂ :=
  J.submatrix (fun i => (b, a, i)) (fun i => (b, a, i))

theorem trace_slices [Fintype B] [DecidableEq A]
    {J : Matrix (B × A × H) (B × A × H) ℂ} {K : Matrix H H ℂ}
    (ht : traceOut J = carry A K) (a : A) : (∑ b, slice a b J) = K := by
  ext i j
  have h := congrArg (fun M => M (a, i) (a, j)) ht
  simpa only [Matrix.sum_apply, slice, submatrix_apply, traceOut, of_apply, carry,
    kronecker_apply, Matrix.one_apply, ite_true, one_mul] using h

theorem prefix_pos [Fintype B] [Nonempty B] [DecidableEq A]
    {J : Matrix (B × A × H) (B × A × H) ℂ} {K : Matrix H H ℂ}
    (ht : traceOut J = carry A K) (a : A) (hj : J.PosDef) : K.PosDef := by
  rw [← trace_slices ht a]
  apply Matrix.posDef_sum Finset.univ_nonempty
  intro b _
  exact hj.submatrix (by intro i j h; exact congrArg (fun x => x.2.2) h)

theorem prefix_trig [Fintype B] [DecidableEq A]
    {J : ℂ → Matrix (B × A × H) (B × A × H) ℂ} {K : ℂ → Matrix H H ℂ}
    (ht : ∀ z : ℂ, ‖z‖ = 1 → traceOut (J z) = carry A (K z)) (a : A)
    (hj : TrigMatrix J) : TrigMatrix K := by
  have h (b : B) : TrigMatrix (fun z => slice a b (J z)) :=
    fun i j => hj (b, a, i) (b, a, j)
  exact (trig_sum univ _ h).congr fun _ hz => trace_slices (ht _ (mem_boundary.mp hz)) a

/-- Matrix Fejér–Riesz in the left-factor orientation needed for the
device. This is an explicit external hypothesis of the existence results. -/
def MatrixFejerRiesz : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (M : ℂ → Matrix I I ℂ),
    TrigMatrix M → (∀ z ∈ boundary, (M z).PosDef) →
    ∃ Q : Matrix I I ℂ[X], Outer Q ∧
      ∀ z : ℂ, ‖z‖ = 1 → value Q z * (value Q z)ᴴ = M z

theorem all_factors (fr : MatrixFejerRiesz) {P : List Port} (J : Response P)
    (ha : inputDim P ≠ 0) (hb : outputDim P ≠ 0)
    (hc : J.Causal) (ht : TrigMatrix J.top) (hp : ∀ z ∈ boundary, (J.top z).PosDef) :
    Nonempty (Factors J) := by
  induction J with
  | start => exact ⟨Factors.start⟩
  | @add P p pre M ih =>
    change Fintype.card p.input * inputDim P ≠ 0 at ha
    change Fintype.card p.output * outputDim P ≠ 0 at hb
    obtain ⟨hai, ha'⟩ := mul_ne_zero_iff.mp ha
    obtain ⟨hbi, hb'⟩ := mul_ne_zero_iff.mp hb
    obtain ⟨a⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hai)
    let _ : Nonempty p.output := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hbi)
    rw [Response.Causal] at hc
    obtain ⟨old⟩ := ih ha' hb' hc.1 (prefix_trig hc.2 a ht)
      (fun z hz => prefix_pos (hc.2 z (mem_boundary.mp hz)) a (hp z hz))
    obtain ⟨Q, hq, hg⟩ := fr _ M ht hp
    exact ⟨Factors.add old Q hq hg⟩

end QuantumLearning.CombFactor


end

end Papers.quantum_learning_and_measurement
