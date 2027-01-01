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

public import Papers.quantum_learning_and_measurement.LearnBridgeIdealSettings

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# One arbitrary-record policy approximated on any finite selection of lines
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}
namespace Operational
open Info ProductTest Calibration Bands Spectrum Wick

variable {X Y J O I U : Type} [Fintype J] [Fintype U]
    {D : X → Spectrum ι M} {G ε p β : ℝ} {B : BinaryDevice}
    {r N k : ℕ} {i : ι} {P : Spectrum ι M}
open Lines
open Lines.Visible (Restricted Hit)
open Dark (Hardware Achievable mark)
variable {f : I → O → ℝ} {K : X → I → ℝ}
    {x : J → X} {u : J → {q // admissible M s q}} {δ : ℝ}

open scoped Classical in
omit [Fintype J] in
theorem Plan.simulate [Finite J] (h : Plan G D f r N K) (hf : ∀ j o, f j o ∈ Set.Icc (0 : ℝ) 1)
    (i : ι) (hu : ∀ j, D (x j) = spike i (u j).property) (a : J → I) (hd : 0 < δ) :
    ∃ Q, Policy (Physical G none) (fun j => f (a j)) r N Q ∧
      ∀ j, K (x j) (a j) ≤ Q (u j).val j + δ := by
  let _ := Fintype.ofFinite J
  induction h generalizing δ with
  | bits P =>
    obtain ⟨K,hK,he⟩ := (Noisy.simulate (v := u) G clean hu).policy P a
    obtain ⟨Q,hQ,hq⟩ := (clean_simulates G (fun j => (u j).val)).policy hK id
    exact ⟨Q,hQ,fun j => ((hq j).trans (he j)).symm.trans_le
      (le_add_of_nonneg_right hd.le)⟩
  | cap hr hn _ ih =>
    obtain ⟨Q,hQ,hq⟩ := ih hd
    exact ⟨Q,hQ.cap hr hn,hq⟩
  | @lottery Y _ ν _ r N K hi _ ih =>
    let q (y : Y) (j : J) := K y (x j) (a j)
    obtain ⟨m,b,w,hw,hs,he⟩ := Block.Cubature.simultaneous
      (integrable_const (μ := ν) (1:ℝ)) (q := q) (fun j => hi _ _)
    have ht : ∑ i, w i = 1 := by simpa [smul_eq_mul] using hs
    let W : Law (Fin m) := ⟨w,hw,ht⟩
    choose Q hQ hg using fun t => ih (b t) hd
    refine ⟨_,Policy.random W hQ,fun j => ?_⟩
    refine (he j).symm.trans_le ((W.mono (fun t => hg t j)).trans_eq ?_)
    rw [Law.add,Law.const]
  | trial h K hi tail ih =>
    obtain ⟨Q,hQ,hq⟩ := approximate_step (f := f) (g := fun j y => K y (x j) (a j))
      (u := u) h i hu (fun j => hi _ _) (fun j y => (tail y).unit hf _ _)
      (half_pos hd) a (fun y => ih y (half_pos hd))
    rw [add_halves] at hq
    exact ⟨Q,hQ,hq⟩


end Operational
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
