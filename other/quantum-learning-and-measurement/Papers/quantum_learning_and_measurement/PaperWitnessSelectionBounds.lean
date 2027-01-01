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

public import Papers.quantum_learning_and_measurement.PaperWitnessSelection
public import Papers.quantum_learning_and_measurement.PaperAuditFifthWinner
public import Papers.quantum_learning_and_measurement.PaperAuditNineSchedule
public import Papers.quantum_learning_and_measurement.ListExamples

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! S7 and S8 on two different pairs drawn from three devices. The two
binary assignments are interior points of the estimation family. -/

open Matrix Phase Phase.Metrology
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.PaperWitness.Devices
open CombFactor WordFamily WordBinary WordSelection

/-- Contrast on the selected pair, in both circuit arrangements. -/
def pairContrast (w : Bool) (q : ℝ) : Prop :=
  let A := fun i : words w => P i
  let z := fun _ : words w => (1 : ℂ)
  ∃ (a b : ∀ i, Arm (A i)) (u : ℂ) (c₀ c₁ : ∀ i, Circuit (A i)),
    u * conj u = 1 ∧ realizes A (onWord (words w) X) c₀ z ∧
    realizes A (onWord (words w) Y) c₁ z ∧
    q ≤ sequential (order w) a b c₁ z u - sequential (order w) a b c₀ z u ∧
    q ≤ parallel (order w) a b c₁ z u - parallel (order w) a b c₀ z u

lemma apply_fifth (w : Bool) {t q : ℝ} (hq : q ≤ t / 5)
    (h : Fifth.PhysicalFifth (fun i : words w => P i)
        (onWord (words w) X) (onWord (words w) Y) t ∧
      (∃ c : ∀ i : words w, Circuit (P i), ∀ z,
        realizes (fun i : words w => P i) (onWord (words w) X) c z) ∧
      ∃ c : ∀ i : words w, Circuit (P i), ∀ z,
        realizes (fun i : words w => P i) (onWord (words w) Y) c z) :
    pairContrast w q := by
  obtain ⟨⟨a,b,u,hu,_,h⟩,⟨c,hc⟩,⟨d,hd⟩⟩ := h
  let z := fun _ : words w => (1 : ℂ)
  obtain ⟨hs,hp⟩ := h 2 (order w) c d z z (hc z) (hd z)
  exact ⟨a,b,u,c,d,hu,hc z,hd z,hq.trans hs,hq.trans hp⟩

/-- S7 gives one fifth on this menu, with strictly positive contrast. -/
theorem example_fixed_fifth :
    0 < T / 5 ∧ ∃ w, pairContrast w (T / 5) := by
  obtain ⟨w,h⟩ := Fifth.network_fifth (P := P) (X := X) (Y := Y)
    words input output (physical (-(1/2))) (physical (1/2))
  exact ⟨div_pos binary_pos (by norm_num),w,apply_fifth w (t := T) le_rfl h⟩

/-- The half-approximate scheduler can choose a strictly suboptimal pair.
Giving its factor to the search yields a tenth of the original benchmark. -/
theorem example_scheduled_fifth :
    (∃ z : Fin 3 → ℝ, (∀ i, 0 < z i) ∧
      (∑ i ∈ words (half.pick z), z i) < ∑ i ∈ words false, z i) ∧
    0 < (1/2) * T / 5 ∧ ∃ w, pairContrast w ((1/2) * T / 5) := by
  have hx := physical (-(1/2))
  have hy := physical (1/2)
  let F := fun j => Classical.choice (FifthSearch.available traceFree hx hy j)
  obtain ⟨_,j,_,⟨ht,_⟩,h⟩ := FifthSearch.scale_search (P := P) (X := X) (Y := Y)
    (m := 2) (l := 4) half (by norm_num) (fun w => (size w).le) (by norm_num)
    input output hx hy F
  let w := FifthSearch.word (F j) half (FifthSearch.depth 4)
  refine ⟨imperfect,div_pos (mul_pos (by norm_num) binary_pos) (by norm_num),w,?_⟩
  exact apply_fifth w (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ht (by norm_num : (0 : ℝ) ≤ 1 / 2)) (by norm_num)) h

/-- A fixed two-call experiment with Fisher information at least one ninth of the optimum. -/
theorem example_fixed_ninth :
    0 < J / 9 ∧ ∃ (w : Bool) (v : ℝ),
      RepeatedReadout.Frozen (fun i : words w => P i)
        (fun x => onWord (words w) (state x)) (-1) 0 1 v ∧ J / 9 ≤ v := by
  obtain ⟨w,v,_,hf,_,_,_,hv⟩ := RepeatedReadout.fixed_ninth
    (P := P) (f := state) (D := D) input output
    (show (0 : ℝ) ∈ Set.Ioo (-1) 1 by norm_num) (fun x _ => physical x) tangent words
  exact ⟨div_pos fisher_pos (by norm_num),w,v,hf,hv⟩

/-- S8 gives the square of the scheduler fraction, times the fixed one-ninth guarantee. -/
theorem example_scheduled_ninth :
    0 < (1/2)^2 * J / 9 ∧ ∃ (w : Bool) (v : ℝ),
      RepeatedReadout.Frozen (fun i : words w => P i)
        (fun x => onWord (words w) (state x)) (-1) 0 1 v ∧ (1/2)^2 * J / 9 ≤ v := by
  obtain ⟨V,U,_,_,_,_,v,_,_,hf,_,hv⟩ := RepeatedReadout.scheduled_ninth
    (P := P) (f := state) (D := D) (b := 2) input output
    (show (0 : ℝ) ∈ Set.Ioo (-1) 1 by norm_num) (fun x _ => physical x) tangent half
    (fun w => (size w).le)
  exact ⟨div_pos (mul_pos (by norm_num) fisher_pos) (by norm_num),
    Nine.scheduleNine half S (state 0) D V U 2,v,hf,hv⟩

/-- The two pairs compete over all 32 angles. The winning ray has a positive
scale, and the resulting design gives a strictly positive lower bound. -/
theorem example_winning_ray :
    ∃ w j u W, Fifth.Maximizes words S X Y w j u W ∧ 0 < u ∧
      ∃ t : ℝ, t = Fifth.target (Fifth.returned words X Y w j u W) ∧
        0 < T ∧ T ≤ t ∧ t ≤ 1 ∧
        Fifth.realizesGap (onWord (words w) S) (onWord (words w) X)
          (onWord (words w) Y) (t/5) := by
  have hx := physical (-(1/2))
  have hy := physical (1/2)
  obtain ⟨w,j,u,W,h⟩ := Fifth.optimum_exists (S := S) (X := X) (Y := Y)
    words traceFree hx hy
  obtain ⟨ht,hu,hg⟩ := Fifth.grid_design traceFree hx hy h
  exact ⟨w,j,u,W,h,h.1.positive,_,rfl,binary_pos,ht,hu,hg⟩

/-- At the threshold 4/5, the two contrast bounds give the two stated success rates. -/
theorem example_selection_rates :
    56/100 ≤ (1 + (3/25 : ℝ))/2 ∧
    554/1000 ≤ (1 + (27/250 : ℝ))/2 ∧
    (1000000:ℝ) ≤ 9/10 * 1200000 ∧
    32 * (FifthSearch.depth 1200000 + 1) ≤ 512 := by
  have h := FifthSearch.examples (4/5) (3/25) le_rfl
  have k := FifthSearch.examples (4/5) (27/250) le_rfl
  exact ⟨h.1 (by norm_num),k.2.1 (by norm_num),h.2.2⟩

end QuantumLearning.PaperWitness.Devices
end

end Papers.quantum_learning_and_measurement
