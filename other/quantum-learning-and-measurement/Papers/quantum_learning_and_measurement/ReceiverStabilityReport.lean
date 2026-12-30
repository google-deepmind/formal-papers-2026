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

public import Papers.quantum_learning_and_measurement.ReceiverStabilityInput

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The experiment with variable visibility and arbitrary processing of its signs
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust


/-- `transmission` is given by `(ps.map Sample.v).prod`. -/
def transmission (ps : List Sample) := (ps.map Sample.v).prod

/-- `ratio` is given by `transmission ps / visibility ps.length`. -/
def ratio (ps : List Sample) := transmission ps / visibility ps.length

/-- `permitted` is given by `∀ p ∈ ps, admissible ε p`. -/
def permitted (ε : ℝ) (ps : List Sample) := ∀ p ∈ ps, admissible ε p

/-- Program in the experiment with variable visibility and arbitrary processing of its signs. -/
inductive Program (law : Rule) (q : Fit) : List Sample → (Direction → ℝ) → Prop
  | nil : Program law q [] (fun _ => 0)
  | cons {p : Sample} {ps : List Sample} {y : Direction → ℝ}
      (z : Orientation) (hz : law p.old z) (tail : Program law q ps y) :
      Program law q (p :: ps) (fun d => rate q z p d + y d)

/-- Survey in the experiment with variable visibility and arbitrary processing of its signs. -/
inductive Survey (law : Rule) (q : Fit) :
    List (List Sample) → (Direction → ℝ → ℝ) → ℝ → Prop
  | done (a : ℝ) : Survey law q [] (fun _ _ => a) (a^2)
  | coin {groups : List (List Sample)} {f g : Direction → ℝ → ℝ} {s t w : ℝ}
      (hw : 0 ≤ w) (hw' : w ≤ 1) (left : Survey law q groups f s)
      (right : Survey law q groups g t) :
      Survey law q groups (fun d => mix w (f d) (g d)) (w*s+(1-w)*t)
  | read {pre : List Sample} {tail : List (List Sample)} {y : Direction → ℝ}
      {f g : Direction → ℝ → ℝ} {s t : ℝ} (hn : pre ≠ []) (sett : Program law q pre y)
      (left : Survey law q tail f s) (right : Survey law q tail g t) :
      Survey law q (pre::tail)
        (fun d => signMean (transmission pre) (y d) (f d) (g d)) ((s+t)/2)

variable {law : Rule} {q : Fit} {ps : List Sample} {gs : List (List Sample)} {ε : ℝ}
variable {f g : Direction → ℝ → ℝ} {s t : ℝ}

theorem Survey.intercept (h : Survey law q gs f s) (d e : Direction) : f d 0 = f e 0 := by
  induction h with
  | done => rfl
  | coin _ _ _ _ ih jh => simp only [mix,ih,jh]
  | read _ _ _ _ ih jh => simp only [signMean,mul_zero,Real.sin_zero,ih,jh]

theorem permitted_tail {p : Sample} (h : permitted ε (p::ps)) : permitted ε ps :=
  fun u hu => h u (List.mem_cons_of_mem p hu)

theorem Program.approximate {y : Direction → ℝ} (h : Program law q ps y)
    (hp : permitted ε ps) :
    ∃ y₀ e, Settings (old ps) y₀ ∧ |e| ≤ (ps.length:ℝ)*(6*ε) ∧
      ∀ d, y d = y₀ (shift q d) + d.signal*e := by
  induction h with
  | nil =>
    refine ⟨fun _ => 0,0,.nil,by simp,fun d => by simp⟩
  | @cons p ps y z _ _ ih =>
    obtain ⟨y₀,e,hy,he,hd⟩ := ih (permitted_tail hp)
    refine ⟨_,delta z p + e,.cons z hy,?_,?_⟩
    · rw [List.length_cons,Nat.cast_add,Nat.cast_one]
      exact (abs_add_le _ _).trans ((add_le_add (rate_error (hp p List.mem_cons_self) z)
        he).trans_eq (by ring))
    · intro d
      simp only [split_rate,hd]
      ring

end QuantumLearning.Receiver.Robust


end

end Papers.quantum_learning_and_measurement
