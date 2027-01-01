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

public import Papers.quantum_learning_and_measurement.PaperAuditNineCap
public import Papers.quantum_learning_and_measurement.WordSelectionAnswer

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A selection query for the factor nine
-/

noncomputable section
namespace QuantumLearning.Nine

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology Matrix WordArms WordContour
    WordSelection WordFamily Set Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder ComplexConjugate


variable {ι Ω : Type} {n : ι → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    [∀ i, Nonempty (n i)] {slots : Ω → Finset ι} {S : Stream.Spaces n}
    {X Y D : ∀ i, Mat (n i)} {α : ℝ} {s m : ℕ}

variable {V U : ∀ i, Mat (n i)}
    (hv : ∀ i, traceless (S i)) {f : ℝ → ∀ i, Mat (n i)} {t l u : ℝ}
    (ht : t ∈ Set.Ioo l u) (hp : ∀ x ∈ Set.Ioo l u, ∀ i, proc (S i) (f x i))
    (hf : ∀ i, HasDerivAt (fun x => f x i) (D i) t)
    (hV : ∀ i, f t i = V i * (V i)ᴴ)
    (hU : ∀ i, Base (S i) (f t i) (D i) (V i) (U i))
    (hr : ∀ i F, tester (S i) F → rp F (D i) = 0)
    {M : ℝ}

variable [Fintype Ω] [DecidableEq ι] (O : Scheduler slots α)

/-- `testNine` has type `Query Ω` in A selection query for the factor nine. -/
def testNine (S : Stream.Spaces n) (V U : ∀ i, Mat (n i)) : Query Ω :=
  fun q =>
    if 0 < q then
      let a := costs S V U (Real.sqrt q)
      let w := O.pick a
      if 1.706 < ∑ i ∈ slots w, a i then some w else none
    else none

include hv ht hp hf hV hU hr in
theorem new_answer : Answers (α^2 * optimum slots S f t / (8.982))
    (fun w => WordFamily.score S (f t) D (slots w)) (testNine O S V U) := by
  intro q hq
  have hr' := Real.sqrt_pos.mpr hq
  have he := Real.sq_sqrt hq.le
  simp only [testNine, ite_eq_left hq]
  by_cases h : 1.706 < ∑ i ∈ slots (O.pick (costs S V U (Real.sqrt q))), costs S V U (Real.sqrt q) i
  · rw [ite_eq_left h]
    by_contra! hh
    exact (not_le.mpr h) (low_cost hv (hp t ht) hV hU hr _ hr' (hh.le.trans_eq he.symm))
  · rw [ite_eq_right h]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 8.982),mul_comm q]
    by_cases ha : α = 0
    · rw [ha,zero_pow (by decide : 2 ≠ 0),zero_mul]
      positivity
    have hs : 0 < α^2 := sq_pos_of_ne_zero ha
    rw [mul_comm, ← le_div_iff₀ hs]
    apply Real.sSup_le _ (by positivity)
    rintro _ ⟨A,inst,H,hH,rfl⟩
    rw [le_div_iff₀ hs,mul_comm,hH.information_eq (hp t ht) hf,← he]
    exact cap_nine hv (hp t ht) hV hU hr hH O.range hr' fun w =>
      (O.works _ (costs_nonneg hv (hp t ht) hV hU hr') w).trans (le_of_not_gt h)

end QuantumLearning.Nine
end

end Papers.quantum_learning_and_measurement
