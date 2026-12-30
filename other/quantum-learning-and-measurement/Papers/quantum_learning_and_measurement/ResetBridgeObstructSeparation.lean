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

public import Papers.quantum_learning_and_measurement.ResetBridgeObstructClassical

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

omit [Nonempty n] in
theorem Preset.trial {p₀ p₁ : ℕ → ℝ} (hs : Preset V L X Y ε)
    (h : ∀ m ∈ l, Paired V X Y m (p₀ m) (p₁ m)) (hl : l ∈ L)
    {d : Word l.length → ℝ} (hd : ∀ i, d i ∈ Set.Icc (0 : ℝ) 1) :
    |Compete.average (Compete.trial l p₁) d - Compete.average (Compete.trial l p₀) d| ≤ ε := by
  obtain ⟨Ω,_,U,e,hU,hX,hY⟩ := paired_run h
  have hu := hs l hl hU (d ∘ e) (fun i => hd (e i))
  have ha : expect U (d ∘ e) X = Compete.average (Compete.trial l p₀) d :=
    Fintype.sum_equiv e _ _ fun i => by rw [hX,mul_comm]; rfl
  have hb : expect U (d ∘ e) Y = Compete.average (Compete.trial l p₁) d :=
    Fintype.sum_equiv e _ _ fun i => by rw [hY,mul_comm]; rfl
  rwa [ha,hb] at hu

omit [Nonempty n] in
theorem Flag.separate (h : Flag V A B) (hl : l ∈ L) (hm : 0 < l.sum)
    (hu : u ∈ Set.Icc (0 : ℝ) (1 / 4)) (he : 2 * ε < u / 2) :
    ¬ Preset V L (blend A B (rate l.sum 0)) (blend A B (rate l.sum u)) (2*ε) := by
  classical
  intro hs
  have hm' : (1:ℝ) ≤ l.sum := by exact_mod_cast hm
  have hp := rate_zero hm'
  have hq := rate_mem hm' hu
  have hb := hs.trial (p₀ := fun m => (1-rate l.sum 0)^m)
    (p₁ := fun m => (1-rate l.sum u)^m)
    (fun m _ => h.paired m ⟨hp.1.le,hp.2.le⟩ ⟨hq.1.le,hq.2.le⟩) hl
    (d := fun x => if x = (fun _ => true) then 1 else 0) (fun x => by split <;> simp)
  simp only [Compete.average,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,↓reduceIte,trial_all] at hb
  rw [abs_sub_comm] at hb
  exact he.not_ge ((rate_gap hm hu).trans ((le_abs_self _).trans hb))

omit [Nonempty n] in
theorem Rotor.separate (h : Rotor V F) (hl : l ∈ L) (ht : squares l * θ ^ 2 ≤ 1 / 128)
    (he : 2 * ε < √(squares l) * |θ| / 10) :
    ¬ Preset V L (F 0) (F θ) (2*ε) := by
  intro hs
  have hb : Compete.gain (signal (durations l) θ) ≤ 2*ε := by
    rw [← gain_identity]
    exact (le_abs_self _).trans (hs.trial (p₀ := fun _ => 1/2)
      (p₁ := fun m => (1+sin (m*θ))/2) (fun m _ => h.paired m θ) hl
      (detect_unit (signal (durations l) θ)))
  rw [← durations_energy] at ht he
  exact he.not_ge ((gain_sine ht).trans hb)

end Compete
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
