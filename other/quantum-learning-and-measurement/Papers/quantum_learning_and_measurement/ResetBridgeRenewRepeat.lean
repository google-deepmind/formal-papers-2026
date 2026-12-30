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

public import Papers.quantum_learning_and_measurement.ResetBridgeRenewCredit

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Renewal
open QuantumLearning.StopBridge
open Precision Dyadic

variable {A Ω : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype Ω]
  {V : Submodule ℝ (Mat A)} {k n b m : ℕ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → Mat A}
  {D : E →L[ℝ] Mat A} {v : E}
variable {depth : Ω → ℕ} {H : ∀ z, Mat (Fin (depth z) → A)}

theorem fill (h : Readout V depth H) (s : Surface V f D)
    (hl : ∀ z, 0 < depth z) (hk : ∀ z, depth z ≤ k) (v : E) (b : ℕ) :
    ∃ (Γ : Type) (_ : Fintype Γ) (P : Γ → E → ℝ), tests V f b Γ P ∧
      ((b:ℝ)-k+1) * earned (record H f) v ≤ mean (base H (f 0)) depth * earned P v := by
  have hq := record_law h s
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    by_cases hb : k ≤ b
    · have hrec (z : Ω) := ih (b-depth z) (by have := hl z; have := hk z; omega)
      choose Γ γ P hp hh using hrec
      let _ : ∀ z, Fintype (Γ z) := γ
      have hc (z : Ω) : depth z ≤ b := (hk z).trans hb
      refine ⟨_,_,_,append h hc s Γ P hp,?_⟩
      unfold earned
      rw [hq.info_chain (fun i => test_law s (hp i))]
      exact credit (fun z => record H f z 0) (fun z => earned (P z) v)
        (h.nonneg s) (hq.total 0) hc (earned (record H f) v) hh
    obtain ⟨_,_,G,hg,ht,_⟩ := jointValues_nonempty s.proper b (f 0) (f 0)
    refine ⟨_,_,outcomes G f,⟨G,hg,ht,rfl⟩,?_⟩
    have he : (b:ℝ)+1 ≤ k := by exact_mod_cast (by omega : b+1 ≤ k)
    exact (mul_nonpos_of_nonpos_of_nonneg (by linarith only [he]) (earned_nonneg hq v)).trans
      (mul_nonneg (mean_nonneg (h.nonneg s) depth) (earned_nonneg (s.outcome_law hg ht) v))

theorem repeat_bound (h : Readout V depth H) (s : Surface V f D)
    (hl : ∀ z, 0 < depth z) (hk : ∀ z, depth z ≤ k) (v : E) (b : ℕ) :
    ((b:ℝ)-k+1) * earned (record H f) v ≤ mean (base H (f 0)) depth * allInfo V f D v b := by
  obtain ⟨_,_,_,⟨_,hp,ht,rfl⟩,he⟩ := fill h s hl hk v b
  exact he.trans (mul_le_mul_of_nonneg_left (s.outcome_bound hp ht v)
    (mean_nonneg (h.nonneg s) depth))

end QuantumLearning.Reset.Renewal

end

end Papers.quantum_learning_and_measurement
