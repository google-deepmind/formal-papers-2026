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

public import Papers.quantum_learning_and_measurement.ResetBridgeObstructSecond

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Reuse
open QuantumLearning.StopBridge

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y D C Z : Mat n}
variable {t w : ℝ} {m k b : ℕ}


namespace Compete

open Fit
variable {α β ι Ω : Type} [Fintype Ω] {R N M : ℕ}
variable {p q s r ξ ε u v θ : ℝ}

variable {P : Eval n α} {d : α → ℝ}
variable {G : Batch n k → Ω → ℝ} {c : Ω → ℕ}

variable {A B : Mat n}
variable {F : ℝ → Mat n} {a x y z : ℝ}
open Real
open Precision
open scoped Kronecker
variable {L : Set (List ℕ)} {l : List ℕ} {U : Ω → Mat n → ℝ}
variable {ι' ζ : Type} [Fintype ι'] [DecidableEq ι'] [Fintype ζ]

/-- `Preset` is given by `∀ l ∈ L, ∀ {Ω : Type} [Fintype Ω] {U : Ω → Mat n → ℝ}, Run (tests V id)
l U → ∀ d : Ω → ℝ, (∀ i, d i ∈ Set.Icc (0:ℝ) 1) → |expect U d Y - expect U d X| ≤ ε`. -/
def Preset (V : Submodule ℝ (Mat n)) (L : Set (List ℕ)) (X Y : Mat n) (ε : ℝ) : Prop :=
  ∀ l ∈ L, ∀ {Ω : Type} [Fintype Ω] {U : Ω → Mat n → ℝ},
    Run (tests V id) l U → ∀ d : Ω → ℝ, (∀ i, d i ∈ Set.Icc (0:ℝ) 1) →
      |expect U d Y - expect U d X| ≤ ε

/-- `ClassicalFit` is given by `∀ X, proc V X → P X (miss (fun W => Preset V L X W.val ε)) ≤ ξ`.
-/
def ClassicalFit (V : Submodule ℝ (Mat n)) (L : Set (List ℕ)) (ε ξ : ℝ)
    (P : Eval n (Model V)) : Prop :=
  ∀ X, proc V X → P X (miss (fun W => Preset V L X W.val ε)) ≤ ξ

omit [Nonempty n] in
lemma preset_of_distance (hx : proc V X) (hy : proc V Y) (h : distance V L X Y ≤ ε) :
    Preset V L X Y ε :=
  fun _ hl _ _ _ hu _ hd => (run_bound hu hl hx hy hd).trans h

omit [Nonempty n] in
lemma classical_of_success {P : Eval n (Model V)} (hp : Strategy V R (Model V) N P)
    (h : Success V L ε ξ P) : ClassicalFit V L ε ξ P := by
  intro X hx
  refine (hp.monotone hx ?_).trans (h X hx)
  intro W
  by_cases he : distance V L X W.val ≤ ε
  · simp [miss,he,preset_of_distance hx W.prop he]
  · exact (miss_le _ _).trans_eq (by simp [miss,he])

omit [Nonempty n] in
theorem Preset.triangle (hx : Preset V L X Z ε) (hy : Preset V L Y Z ε) :
    Preset V L X Y (2*ε) := by
  intro l hl Ω _ U hu d hd
  have ha := hx l hl hu d hd
  have hb := hy l hl hu d hd
  exact (abs_sub_le (expect U d Y) (expect U d Z) (expect U d X)).trans
    (by rw [abs_sub_comm (expect U d Y)]; linarith only [ha,hb])

omit [Nonempty n] in
theorem classical_test {P : Eval n (Model V)} (hp : Strategy V R (Model V) N P)
    (hs : ClassicalFit V L ε ξ P) (hx : proc V X) (hy : proc V Y)
    (h : ¬ Preset V L X Y (2*ε)) (hξ : ξ ≤ 1 / 2) :
    ∃ d : Model V → ℝ, (∀ y, d y ∈ Set.Icc (0:ℝ) 1) ∧
      (1-2*ξ)^2 ≤ (P X d - P Y d)^2 := by
  let d := miss (fun W : Model V => Preset V L X W.val ε)
  refine ⟨d,fun W => ⟨miss_nonneg _ _,miss_le _ _⟩,?_⟩
  have hn (W : Model V) : 1 - d W ≤ miss (fun A : Model V => Preset V L Y A.val ε) W := by
    by_cases hh : Preset V L X W.val ε
    · have hg : ¬ Preset V L Y W.val ε := fun hu => h (hh.triangle hu)
      simp [d,miss,hh,hg]
    · simp only [d,miss,ite_eq_right hh,sub_self]
      split <;> norm_num
  have ha : P X d ≤ ξ := hs X hx
  have hb := (hp.monotone hy hn).trans (hs Y hy)
  rw [hp.complement hy d] at hb
  rw [sub_sq_comm (P X d)]
  exact pow_le_pow_left₀ (by linarith) (by linarith) _

end Compete
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
