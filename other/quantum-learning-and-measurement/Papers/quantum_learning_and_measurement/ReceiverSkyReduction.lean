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

public import Papers.quantum_learning_and_measurement.ReceiverSkyPure
public import Papers.quantum_learning_and_measurement.ReceiverSkyHidden
public import Papers.quantum_learning_and_measurement.ReceiverSkyEquivalence

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# No positive lower bound on the observed share follows even from the reduced quantum state
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

variable {A B : Type*} [Fintype A] [Fintype B]

/-- `density` is given by `v a * conj (v a')`. -/
def density (v : EuclideanSpace ℂ A) (a a' : A) := v a * conj (v a')

/-- `reduce` is given by `∑ b, density v (a,b) (a',b)`. -/
def reduce (v : EuclideanSpace ℂ (A × B)) (a a' : A) :=
  ∑ b, density v (a,b) (a',b)

theorem unchanged_state {p : A → ℝ} {q : B → ℝ} (hp : Law p) (hq : Law q) :
    reduce (encode (joint p q)) = density (encode p) := by
  funext i j
  have entry (b : B) :
      density (encode (joint p q)) (i,b) (j,b) =
      density (encode p) i j * (q b:ℂ) := by
    change (Real.sqrt (p i*q b):ℂ)*conj (Real.sqrt (p j*q b):ℂ) =
      (Real.sqrt (p i):ℂ)*conj (Real.sqrt (p j):ℂ)*(q b:ℂ)
    rw [Complex.conj_ofReal,Complex.conj_ofReal,Real.sqrt_mul (hp.1 i),Real.sqrt_mul (hp.1 j),
      ← Complex.ofReal_mul,← Complex.ofReal_mul,← Complex.ofReal_mul]
    congr 1
    rw [mul_mul_mul_comm,Real.mul_self_sqrt (hq.1 b)]
  simp only [reduce,entry,← Finset.mul_sum,← Complex.ofReal_sum,hq.2,Complex.ofReal_one,mul_one]

/-- `Achieves` in no positive lower bound on the observed share follows even from the reduced
quantum state. -/
def Achieves (p : ℝ → A → ℝ) (φ I : ℝ) :=
  (∀ x, ‖encode (p x)‖ = 1) ∧
  Info (fun x => outcome basis (encode (p x))) φ I ∧
  ∀ (n m : ℕ) (M : Instrument (EuclideanSpace ℂ A) (EuclideanSpace ℂ (Fin n)) (Fin m))
    (J : ℝ), Info (fun x => outcome M (encode (p x))) φ J → J ≤ I

theorem attainable {p : ℝ → A → ℝ} (hp : ∀ x, Law (p x)) {φ I : ℝ}
    (h : Info p φ I) : Achieves p φ I := by
  refine ⟨fun x => encoded_unit (hp x),?_,fun _ _ M _ g => quantum_upper M h g⟩
  simpa only [encoded_outcome (hp _)] using h

theorem share_nonidentifiable (φ r : ℝ) (hr : 0 < r) (hr' : r ≤ 100) :
    Achieves observed φ (phaseInfo φ) ∧
    ∃ k I : ℝ, 0 < I ∧ Achieves (extended φ k) φ I ∧
      (∀ x, reduce (encode (extended φ k x)) = density (encode (observed x))) ∧
      100 * phaseInfo φ / I = r := by
  obtain ⟨k,I,hi,h,_,e⟩ := any_share φ r hr hr'
  exact ⟨attainable observed_law (record_rate φ),k,I,hi,attainable (extended_law _ _) h,
    fun x => unchanged_state (observed_law x) (hidden_law _ _ _),e⟩

theorem no_positive_floor (φ ε : ℝ) (he : 0 < ε) :
    ∃ k I : ℝ, 0 < I ∧ Achieves (extended φ k) φ I ∧
      (∀ x, reduce (encode (extended φ k x)) = density (encode (observed x))) ∧
      100 * phaseInfo φ / I < ε := by
  obtain ⟨_,k,I,hi,h,g,e⟩ := share_nonidentifiable φ (min (ε/2) 100)
    (lt_min (by positivity) (by norm_num)) (min_le_right _ _)
  exact ⟨k,I,hi,h,g,e.trans_lt ((min_le_left _ _).trans_lt (by linarith))⟩

end QuantumLearning.Receiver.Decision.Sky


end

end Papers.quantum_learning_and_measurement
