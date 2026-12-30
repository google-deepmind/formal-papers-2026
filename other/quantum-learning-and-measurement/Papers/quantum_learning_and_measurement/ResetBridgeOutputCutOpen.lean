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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputCutEstimate

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module MeasureTheory Filter
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Output
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory
    _root_.Papers.quantum_learning_and_measurement.Phase.Operations
  _root_.Papers.quantum_learning_and_measurement.Phase.EchoMemory

variable {n a b d h e r ω ι κ : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype d] [DecidableEq d] [Fintype h] [DecidableEq h] [Fintype e] [DecidableEq e]
  [Fintype r] [DecidableEq r] [Fintype ω] [Fintype ι] [Fintype κ]
  {m p budget : ℕ} {f : (Fin p → ℝ) → Mat n} {A : Axis p → Mat n}
  {N : Matrix (b × e) a ℂ} {D : Fin p → Operation a b} {Φ : Operation n a}
  {Y : Images p a (b × e)} {K : Matrix (b × h) (Slots m n × a) ℂ}
variable {R : Paths n a b ω m} {Q : Fin m → Mat n}
variable {cap : ℕ → ℕ}
open EchoMemory.Probes
variable {C : Mat n} {H : ι → Mat n} {u : ι ↪ Fin p}
variable {S : Schedule n a (a × n × n) m}

theorem open_cuts [DecidableEq ι] (hs : Suitable C H) (u : ι ↪ Fin p)
    (a : Type) [Fintype a] [DecidableEq a] [Nonempty a] (m : ℕ) :
    ∃ V : Set (Jet a (a × n × n) ι), IsOpen V ∧ jet u (desired a m C u H) ∈ V ∧
      ∀ (cap : ℕ → ℕ) (S : Schedule n a (a × n × n) m),
        Broad n (a × n × n) cap S → jet u (responseAt S (sensor u H)) ∈ V →
          Enough (Fintype.card a * (Fintype.card ι+1)) m cap := by
  let P := attach a C
  let W := Probes.directions a C H
  let t := Fintype.card ι
  let c := 1 / (2 * (Fintype.card a : ℝ))
  let V := {X : Jet a (a × n × n) ι | margin m t (evaluation P P X.1) c < statistic P W X.2}
  have hv : IsOpen V := by
    refine isOpen_lt ?_ ((continuous_statistic P W).comp continuous_snd)
    have hx : Continuous (fun x : Jet a (a × n × n) ι => evaluation P P x.1) :=
      (continuous_evaluation P P).comp continuous_fst
    unfold margin
    fun_prop
  refine ⟨V,hv,?_,?_⟩
  · obtain ⟨hp,hw⟩ := hs.target_test u m a
    change margin m t (evaluation P P (desired a m C u H 0)) c <
      localScore P W u (desired a m C u H)
    rw [hp,hw]
    have hc : 0 < c := by unfold c; positivity
    simp only [margin,sub_self,zero_div,add_zero,mul_zero,zero_mul,Real.sqrt_zero,
      one_mul,t]
    exact sub_lt_self _ (by positivity)
  intro cap S hS hV j hj
  by_contra! h
  obtain ⟨hr,hτ,ht⟩ := cut_robust hs u hS ⟨j,by omega⟩ hj
  have hp : (1:ℝ) ≤ ((Fintype.card a * (Fintype.card ι+1) - cap j : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt h
  have he := le_trans (div_le_div_of_nonneg_right hp (by positivity)) hτ
  exact not_lt_of_ge (ht.trans (margin_mono hr.1 he _ _)) hV

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
