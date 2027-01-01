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

public import Papers.quantum_learning_and_measurement.ReceiverStabilityNoise

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Retaining the nominal orientation at every one of the three sample times
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust


variable {law : Rule} {q : Fit} {ps : List Sample} {gs : List (List Sample)} {ε : ℝ}
variable {f g : Direction → ℝ → ℝ} {s t : ℝ}

/-- `drift` is given by `(ps.map fun p => delta (directions w p.old) p).sum`. -/
def drift (w : Fit) (ps : List Sample) := (ps.map fun p => delta (directions w p.old) p).sum

/-- `adjusted` is given by `alignedRate w (shift q d) (old ps) + d.signal * drift w ps`. -/
def adjusted (w q : Fit) (ps : List Sample) (d : Direction) :=
  alignedRate w (shift q d) (old ps) + d.signal * drift w ps

/-- `offset` is given by `(gs.map fun ps => original w ps * (visibility ps.length * drift w
ps)).sum`. -/
def offset (w : Fit) (gs : List (List Sample)) :=
  (gs.map fun ps => original w ps * (visibility ps.length * drift w ps)).sum

/-- `slope` is given by `influence w (shift q d) (grouped gs) + d.signal * offset w gs`. -/
def slope (w q : Fit) (gs : List (List Sample)) (d : Direction) :=
  influence w (shift q d) (grouped gs) + d.signal * offset w gs

theorem retained (w q : Fit) (ps : List Sample) :
    Program (prescribed w) q ps (adjusted w q ps) := by
  induction ps with
  | nil =>
    have he : adjusted w q [] = fun _ => 0 := by
      funext d
      simp [adjusted,alignedRate,drift,old]
    rw [he]
    exact .nil
  | cons p ps ih =>
    have he : adjusted w q (p::ps) = fun d =>
        rate q (directions w p.old) p d + adjusted w q ps d := by
      funext d
      simp only [adjusted,drift,old,alignedRate,responseAt,List.map_cons,List.sum_cons,
        split_rate]
      ring
    rw [he]
    exact .cons _ rfl ih

theorem drift_bound (w : Fit) (h : permitted ε ps) :
    |drift w ps| ≤ (ps.length:ℝ)*(6*ε) := by
  induction ps with
  | nil => simp [drift]
  | cons p ps ih =>
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,drift,List.map_cons,List.sum_cons]
    exact (abs_add_le _ _).trans ((add_le_add (rate_error (h p List.mem_cons_self) _)
      (ih (permitted_tail h))).trans_eq (by ring))

theorem slope_step (w q : Fit) (d : Direction) (ps : List Sample) (h : permitted ε ps)
    (gs : List (List Sample)) :
    slope w q (ps::gs) d = coeff w ps * (transmission ps * adjusted w q ps d) +
      slope w q gs d := by
  rw [← mul_assoc,reweight h]
  simp only [slope,offset,grouped,influence,List.map_cons,List.sum_cons,old_length,original,
      adjusted]
  ring

end QuantumLearning.Receiver.Robust


end

end Papers.quantum_learning_and_measurement
