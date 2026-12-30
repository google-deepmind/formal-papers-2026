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

public import Papers.quantum_learning_and_measurement.VectorOptimal
public import Papers.quantum_learning_and_measurement.PaperAuditSeveralUniversal

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Information retained from one jointly attainable matrix at finite memory
-/

noncomputable section
namespace QuantumLearning.Several.Fisher

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology Matrix WordFamily Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate


open StopBridge Reset.Precision CombFactor RepeatedReadout WordBinary WordDistance Reset.Ports

open _root_.Papers.quantum_learning_and_measurement.Phase.VectorMemory

variable {p d m : ℕ}

/-- `achievableFraction` is given by `{c | ∃ (A : Type) (_ : Fintype A) (Q : A → Params p → ℝ),
Achieved p d m Q ∧ c • G ≤ infoMatrix Q}`. -/
def achievableFraction (G : Matrix (Fin p) (Fin p) ℝ) (d m : ℕ) : Set ℝ :=
  {c | ∃ (A : Type) (_ : Fintype A) (Q : A → Params p → ℝ),
    Achieved p d m Q ∧ c • G ≤ infoMatrix Q}

/-- `fraction` is given by `f p (min p (d-1)) m / (p * (m:ℝ)^2)`. -/
def fraction (p d m : ℕ) : ℝ := f p (min p (d-1)) m / (p * (m:ℝ)^2)

theorem exact_loss (hp : 0 < p) (hd : 0 < d) (hm : 0 < m) :
    ∃ (A : Type) (_ : Fintype A) (P : A → Params p → ℝ),
      Achieved p (p+1) m P ∧ infoMatrix P = (4 * (m:ℝ)^2) • 1 ∧
      IsGreatest (achievableFraction (infoMatrix P) d m) (fraction p d m) := by
  obtain ⟨A,_,P,_,ha,_,_,he,ht,_⟩ := optimal_experiment hp (Nat.succ_pos p) hm
  simp only [Nat.succ_sub_one,min_self,f_full] at he ht
  have he' : infoMatrix P = (4 * (m:ℝ)^2) • (1 : Matrix (Fin p) (Fin p) ℝ) := by
    rw [he]
    congr 1
    field_simp
  refine ⟨A,_,P,ha,he',?_,?_⟩
  · obtain ⟨B,_,Q,_,hb,_,_,hh,_,_⟩ := optimal_experiment hp hd hm
    refine ⟨B,_,Q,hb,le_of_eq ?_⟩
    rw [he',hh,smul_smul,fraction]
    congr 1
    field_simp
  rintro c ⟨B,_,Q,hq,hc⟩
  have hx := (Matrix.le_iff.mp hc).trace_nonneg
  rw [Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul] at hx
  have hu : c * traceFI P ≤ traceFI Q := sub_nonneg.mp hx
  rw [ht] at hu
  rw [fraction,le_div_iff₀ (by positivity)]
  linarith only [hu,hq.bound.2]

end QuantumLearning.Several.Fisher
end

end Papers.quantum_learning_and_measurement
