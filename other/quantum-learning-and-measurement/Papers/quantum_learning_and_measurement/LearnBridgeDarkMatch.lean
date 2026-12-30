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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkTailPrice
public import Papers.quantum_learning_and_measurement.LearnBridgeModeFit

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Finite positive line models matching a measured table and its anchor
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Dark
open Calibration ProductTest Samples

variable {I X : Type} [Fintype I] [Fintype X] {Y : I → Type} [∀ i, Fintype (Y i)]
  {L : Law X} {f : X → ℝ} {p : Set.Icc (0 : ℝ) 1} {k j r : ℕ}
  {B : BinaryDevice} {q a b c d h δ ε : ℝ}

variable {R u A : ℝ}

open Wick.Readout
variable {G D : ℝ} {T : Tuning M G} {P Q : Spectrum ι M}

open Bands Spectrum
variable {J ℓ l : ℕ} {S : Finset ℤ} {σ α β C : ℝ}

variable {K N p₀ : ℕ} {η : ℝ}

variable {F : ℤ → Feature ι}

variable {H : ℤ → Feature ι}

open scoped Classical in
/-- `loss` is given by `∑ n ∈ frame J, near (H n) (target P n) ^ p`. -/
def loss (P : Spectrum ι M) (p J : ℕ) (H : ℤ → Feature ι) :=
  ∑ n ∈ frame J, near (H n) (target P n) ^ p

open scoped Classical in
theorem loss_nonneg (P : Spectrum ι M) (p J : ℕ) (H : ℤ → Feature ι) :
    0 ≤ loss P p J H := sum_nonneg fun _ _ => pow_nonneg (near_pos _ _) _

open scoped Classical in
theorem signed_frame (hn : n ∈ frame J) (e : Bool) : signed n e ∈ frame J := by
  cases e <;> simp [signed,frame_iff.mp hn,frame_iff]

open scoped Classical in
theorem exact_frame (hp : Moment P s) (J : ℕ) :
    ∃ Q : Model ι M s, ∀ n ∈ frame J, target Q.val n = target P n := by
  obtain ⟨Q,hd,hq,_,_,hm⟩ := hp.discretize (frame J)
  refine ⟨⟨Q,hq,hd⟩,fun n hn => ?_⟩
  funext i
  exact hm _ (signed_frame hn i.1) _ _

open scoped Classical in
theorem anchor_match (hh : ∀ n ∈ frame K, target Q n = target P n)
    (ha : Anchor P s δ A K F) : Anchor Q s δ A K F := by
  intro hs
  refine le_trans (le_of_eq ?_) (ha hs)
  exact sum_congr rfl fun n hn => by rw [hh n (frame_iff.mpr (shell_iff.mp hn).1)]

open scoped Classical in
/-- `chooseAnchor` is given by `if h : ∃ Q : Model ι M s, Anchor Q.val s δ A K F then h.choose
else blank ι hm s`. -/
def chooseAnchor (hm : 0 ≤ M) (s δ A : ℝ) (K : ℕ) (F : ℤ → Feature ι) : Model ι M s :=
  if h : ∃ Q : Model ι M s, Anchor Q.val s δ A K F then h.choose else blank ι hm s

open scoped Classical in
theorem chooseAnchor_good (hm : 0 ≤ M) (hp : Moment P s)
    (ha : Anchor P s δ A K F) :
    Anchor (chooseAnchor hm s δ A K F).val s δ A K F := by
  obtain ⟨Q,hQ⟩ := exact_frame hp K
  have h : ∃ Q : Model ι M s, Anchor Q.val s δ A K F := ⟨Q,anchor_match hQ ha⟩
  rw [chooseAnchor,dite_eq_left h]
  exact h.choose_spec

open scoped Classical in
/-- `matchModel` is given by `if h : ∃ Q : Model ι M s, Anchor Q.val s δ A K F ∧ loss Q.val p J H
≤ C*δ^p then h.choose else blank ι hm s`. -/
def matchModel (hm : 0 ≤ M) (s δ A C : ℝ) (K J p : ℕ) (F H : ℤ → Feature ι) :
    Model ι M s :=
  if h : ∃ Q : Model ι M s, Anchor Q.val s δ A K F ∧ loss Q.val p J H ≤ C*δ^p
  then h.choose else blank ι hm s

open scoped Classical in
theorem matchModel_good (hm : 0 ≤ M) (hp : Moment P s) (hd : Layout s δ K J)
    (ha : Anchor P s δ A K F) (hc : loss P p₀ J H ≤ C * δ ^ p₀) :
    let Q := matchModel hm s δ A C K J p₀ F H
    Anchor Q.val s δ A K F ∧ loss Q.val p₀ J H ≤ C*δ^p₀ := by
  obtain ⟨Q,hQ⟩ := exact_frame hp J
  have h : ∃ Q : Model ι M s, Anchor Q.val s δ A K F ∧ loss Q.val p₀ J H ≤ C*δ^p₀ := by
    refine ⟨Q,anchor_match (fun n hn => hQ n (frame_mono hd.le hn)) ha,?_⟩
    exact le_trans (le_of_eq (sum_congr rfl (fun n hn => by rw [hQ n hn]))) hc
  dsimp only
  rw [matchModel,dite_eq_left h]
  exact h.choose_spec


end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
