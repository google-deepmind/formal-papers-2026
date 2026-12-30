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

public import Papers.quantum_learning_and_measurement.ReceiverJacobiReport

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Both descriptions of the alternative waveform give the same instrument
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust.Jacobi



/-- `Mark.sum` is given by `⟨t.x.x+t.d.x,t.x.y+t.d.y⟩`. -/
def Mark.sum (t : Mark) : Point := ⟨t.x.x+t.d.x,t.x.y+t.d.y⟩
/-- `Frame.sum` is given by `⟨f.a.sum,f.b.sum,f.c.sum⟩`. -/
def Frame.sum (f : Frame) : Panel := ⟨f.a.sum,f.b.sum,f.c.sum⟩
/-- `actual` is given by `frames.map Frame.sum`. -/
def actual := frames.map Frame.sum

theorem axis_value (t : Mark) (z : Axis) (d : Direction) :
    projection z (perturbed t.x common t.change) d = z.rate t.sum d := by
  rw [changed_sample,projection,Axis.rate,Mark.sum]
  push_cast
  rfl

theorem same_phase (f : Frame) (z : Orientation) (v : ℝ) (d : Direction) :
    rate common z (f.sample v) d = z.rate f.sum d := by
  simp only [rate,Frame.sample,Frame.panel,axis_value,Orientation.rate,Frame.sum]

theorem same_setting {fs : List Frame} {v : ℝ} {y : Direction → ℝ} {law : Rule}
    (h : Program law common (series v fs) y) : Settings (fs.map Frame.sum) y := by
  induction fs generalizing y with
  | nil => cases h; exact .nil
  | cons f fs ih =>
    change Program law common (f.sample v :: series v fs) y at h
    cases h with
    | @cons _ _ x z _ ht =>
      simp only [same_phase,List.map_cons]
      exact .cons z (ih ht)

/-- `blocks` is given by `experiment (99/100) ls`. -/
def blocks (ls : List (List Frame)) := experiment (99/100) ls

theorem same_report {ls : List (List Frame)} {f : Direction → ℝ → ℝ} {s : ℝ} {law : Rule}
    (h : Survey law common (blocks ls) f s) :
    Report (ls.flatten.map Frame.sum) f s := by
  generalize e : blocks ls = gs at h
  induction h generalizing ls with
  | done a =>
    exact .done _ _
  | coin ha hb _ _ il ir =>
    exact .coin ha hb (il e) (ir e)
  | @read pre tail y f g r t hn hz _ _ il ir =>
    cases ls with
    | nil => contradiction
    | cons fs ls =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj (show series (99/100) fs :: blocks ls = pre::tail from e)
      have hf : fs.map Frame.sum ≠ [] := by
        intro hfs
        have he := List.map_eq_nil_iff.mp hfs
        rw [he] at hn
        exact hn rfl
      have hv : transmission (series (99/100) fs) = visibility (fs.map Frame.sum).length := by
        rw [transmit_const,series,List.length_map,List.length_map]
        intro p hp
        obtain ⟨x,_,rfl⟩ := List.mem_map.mp hp
        rfl
      rw [hv,List.flatten_cons,List.map_append]
      exact .read hf (same_setting hz) (il rfl) (ir rfl)

theorem report {f : Direction → ℝ → ℝ} {s : ℝ} {law : Rule}
    (h : Survey law common source f s) : Report actual f s := by
  have hh := same_report (ls:=split) h
  rw [split_flat] at hh
  exact hh

end QuantumLearning.Receiver.Robust.Jacobi


end

end Papers.quantum_learning_and_measurement
