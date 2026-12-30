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

public import Papers.quantum_learning_and_measurement.LearnBridgeSimulateBatch

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Finite simultaneous calibration probabilities, preserving both caps
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Info
open ProductTest Samples

variable {X Y J O I U : Type} [Fintype J] [Fintype U]
    {x : J → X} {y : J → Y} {S : Menu X} {T : Menu Y} {r N k : ℕ}
    {f : I → O → ℝ} {K : X → I → ℝ}

omit [Fintype J] in
theorem Simulates.policy [Finite J] (h : Simulates S T x y) (P : Policy S f r N K) (e : J → I) :
    ∃ Q, Policy T (fun j => f (e j)) r N Q ∧ ∀ j, Q (y j) j = K (x j) (e j) := by
  let _ := Fintype.ofFinite J
  induction P with
  | finish o => exact ⟨_,.finish o,fun _ => rfl⟩
  | cap hr hn _ ih =>
    obtain ⟨_,P,he⟩ := ih
    exact ⟨_,.cap hr hn P,he⟩
  | @lottery Z _ ν _ r N K hi _ ih =>
    let q (z : Z) (j : J) := K z (x j) (e j)
    obtain ⟨m,b,w,hw,hs,he⟩ := Block.Cubature.simultaneous
      (integrable_const (μ := ν) (1:ℝ)) (q := q) (fun j => hi _ _)
    have ht : ∑ i, w i = 1 := by simpa [smul_eq_mul] using hs
    let W : Law (Fin m) := ⟨w,hw,ht⟩
    choose Q hQ hg using ih
    refine ⟨_,Policy.random W (Q := fun i => Q (b i)) (fun i => hQ _),fun j => ?_⟩
    exact (sum_congr rfl (fun i _ => congrArg (w i * ·) (hg (b i) j))).trans (he j)
  | @step r N k D K _ ih =>
    obtain ⟨V,g,w,L,hL,he⟩ := h.batch D
    let E (v : V) : Batch T k := ⟨D.Ω,D.finite,L v,hL v⟩
    choose Q hQ hg using ih
    let R (v : V) (z : Y) (j : J) := ((E v).run z).avg (fun a => Q a z j)
    have hr (v : V) : Policy T (fun j => f (e j)) (r+1) (k+N) (R v) := .step (E v) Q hQ
    refine ⟨_,Policy.finiteChoice w hr,fun j => ?_⟩
    unfold R
    change w.avg (fun v => ∑ a : D.Record, ((E v).run (y j)).p a * Q a (y j) j) = _
    rw [Law.sum_avg]
    refine sum_congr rfl fun a _ => ?_
    rw [Law.right,hg,he]
    rfl

theorem Policy.changeOutput {A : Type} (h : Policy S f r N K) (g : I → A → ℝ)
    (decode : O → A) (he : ∀ i o, f i o = g i (decode o)) : Policy S g r N K := by
  induction h with
  | finish o => simp_rw [he]; exact .finish _
  | lottery ν K hi _ ih => exact .lottery ν K hi ih
  | step D K _ ih => exact .step D K ih
  | cap hr hn _ ih => exact .cap hr hn ih


end Info
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
