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

public import Papers.quantum_learning_and_measurement.StopBridgeDesign

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Directional optimality for physical stopping experiments

One coherent qubit, one sign per completed block at most, and feedback
on the sequence of durations attain the upper bound for the class with
arbitrary prefix instruments and a jointly processed quantum archive.
-/

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge

variable {ι : Type} [Fintype ι]

theorem normalize_weights {a : ℝ} {x : ι → ℝ} {z : ℝ}
    (hz : 0 ≤ z) (he : z ^ 2 = a ^ 2 + ∑ i, x i ^ 2) :
    ∃ (r : ℝ) (c : ι → ℝ), r^2 + ∑ i, c i ^ 2 ≤ 1 ∧ r * a + ∑ i, x i * c i = z := by
  rcases hz.eq_or_lt with h | h
  · exact ⟨0,fun _ => 0,by simp,by simp [← h]⟩
  refine ⟨a/z,fun i => x i / z,?_,?_⟩
  · simp only [div_pow,← Finset.sum_div,← add_div,← he,div_self (pow_ne_zero 2 h.ne'),le_refl]
  calc
    _ = (a^2 + ∑ i, x i ^ 2) / z := by
      rw [add_div,Finset.sum_div]
      exact congrArg₂ (· + ·) (by ring) (sum_congr rfl fun _ _ => by ring)
    _ = z := by rw [← he]; field_simp

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem Design.support (T : Layout E) (v : E) :
    ∃ G, Design T G ∧ G v = √(T.value v) := by
  induction T with
  | done => exact ⟨0,.done,by simp [Layout.value]⟩
  | node b child ih =>
    choose G hg he using ih
    let q := Layout.choice b child v
    have hq : StopTail.IsLaw b.count q := Layout.chosen b child v
    obtain ⟨u,hu⟩ := b.extremes q v
    let x := fun i : Fin b.count => √(q i) * G i v
    have hx (i : Fin b.count) : x i ^ 2 = q i * (child i).value v := by
      rw [show x i = _ from rfl,mul_pow,Real.sq_sqrt (hq.nonneg i i.isLt),he,
        Real.sq_sqrt ((child i).nonnegative v)]
    have hn : √((Layout.node b child).value v) ^ 2 = b.gain u q v ^ 2 + ∑ i, x i ^ 2 := by
      rw [Real.sq_sqrt ((Layout.node b child).nonnegative v),Layout.bellman,hu]
      simp only [hx,q]
    obtain ⟨r,c,hw,hc⟩ := normalize_weights (Real.sqrt_nonneg _) hn
    refine ⟨_,.node u hq r c hw hg,?_⟩
    rw [b.combineGain_apply,← hc]
    exact congrArg (_ + ·) (sum_congr rfl fun i _ => mul_right_comm _ _ _)

theorem Layout.attain (T : Layout E) (v : E) :
    ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → E → ℝ), QubitTree T P ∧ Physical T P ∧
      StopFilter.information (observe v P) = T.value v := by
  obtain ⟨G,hg,he⟩ := Design.support T v
  obtain ⟨Ω,f,P,Y,hp,hm⟩ := hg.realized
  refine ⟨Ω,f,P,hp,hp.physical,le_antisymm (hp.physical.upper v).2.2 ?_⟩
  have hb := hm.score hp.starts v
  rwa [he,Real.sq_sqrt (T.nonnegative v)] at hb

/-- Exact Bellman optimum over finite outcome spaces of arbitrary size. -/
theorem Layout.optimal (T : Layout E) (v : E) :
    IsGreatest {z : ℝ | ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → E → ℝ),
      Physical T P ∧ StopFilter.information (observe v P) = z} (T.value v) := by
  obtain ⟨Ω,f,P,_,hp,he⟩ := T.attain v
  refine ⟨⟨Ω,f,P,hp,he⟩,?_⟩
  rintro _ ⟨_,_,_,hh,rfl⟩
  exact (hh.upper v).2.2


end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
