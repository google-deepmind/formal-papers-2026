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

public import Papers.quantum_learning_and_measurement.ReceiverJacobiRange

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The Simpson sums of a change in attribution
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust.Jacobi



/-- Fields of `Frame` for the Simpson sums of a change in attribution: `a`, `b`, `c`. -/
structure Frame where
  /-- `Frame.a` has type `Mark`. -/
  a : Mark
  /-- `Frame.b` has type `Mark`. -/
  b : Mark
  /-- `Frame.c` has type `Mark`. -/
  c : Mark

/-- `Frame.panel` is given by `Panel.mk f.a.x f.b.x f.c.x`. -/
def Frame.panel (f : Frame) := Panel.mk f.a.x f.b.x f.c.x
/-- `Frame.sample` is given by `⟨f.panel,f.a.change,f.b.change,f.c.change,v⟩`. -/
def Frame.sample (f : Frame) (v : ℝ) : Sample :=
  ⟨f.panel,f.a.change,f.b.change,f.c.change,v⟩
/-- `Frame.ok` is given by `f.a.support && f.b.support && f.c.support`. -/
def Frame.ok (f : Frame) := f.a.support && f.b.support && f.c.support
/-- `Frame.low` is given by `f.a.l + 4*f.b.l + f.c.l`. -/
def Frame.low (f : Frame) := f.a.l + 4*f.b.l + f.c.l
/-- `Frame.high` is given by `f.a.u + 4*f.b.u + f.c.u`. -/
def Frame.high (f : Frame) := f.a.u + 4*f.b.u + f.c.u
/-- `Frame.list` is given by `[f.a,f.b,f.c]`. -/
def Frame.list (f : Frame) : List Mark := [f.a,f.b,f.c]

/-- `series` is given by `fs.map fun f => f.sample v`. -/
def series (v : ℝ) (fs : List Frame) := fs.map fun f => f.sample v
/-- `experiment` is given by `ls.map (series v)`. -/
def experiment (v : ℝ) (ls : List (List Frame)) := ls.map (series v)
/-- `bottom` is given by `(fs.map Frame.low).sum`. -/
def bottom (fs : List Frame) := (fs.map Frame.low).sum
/-- `ceiling` is given by `(fs.map Frame.high).sum`. -/
def ceiling (fs : List Frame) := (fs.map Frame.high).sum

variable {w : Fit} {f : Frame} {fs : List Frame}

theorem read (hw : Window storeFit.center storedRadius w) (h : f.ok = true) (v : ℝ) :
    f.low * unit * reference ≤ delta (directions w (f.sample v).old) (f.sample v) ∧
    delta (directions w (f.sample v).old) (f.sample v) ≤ f.high * unit * reference := by
  simp only [Frame.ok,Bool.and_eq_true] at h
  obtain ⟨ha,hb⟩ := measured hw h.1.1
  obtain ⟨hc,hd⟩ := measured hw h.1.2
  obtain ⟨he,hf⟩ := measured hw h.2
  simp only [Frame.low,Frame.high,Frame.sample,Frame.panel,directions,delta]
  push_cast
  constructor <;> linarith only [ha,hb,hc,hd,he,hf]

theorem block_read (hw : Window storeFit.center storedRadius w)
    (h : fs.all Frame.ok = true) (v : ℝ) :
    bottom fs * unit * reference ≤ drift w (series v fs) ∧
    drift w (series v fs) ≤ ceiling fs * unit * reference := by
  induction fs with
  | nil => simp [bottom,ceiling,series,drift]
  | cons f fs ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    obtain ⟨a,b⟩ := read hw h.1 v
    obtain ⟨c,d⟩ := ih h.2
    simp only [bottom,ceiling,drift,series,List.map_cons,List.sum_cons,Int.cast_add] at *
    constructor <;> linarith only [a,b,c,d]

theorem flat (ls : List (List Frame)) (v : ℝ) :
    (experiment v ls).flatten = series v ls.flatten :=
  List.map_flatten.symm

end QuantumLearning.Receiver.Robust.Jacobi


end

end Papers.quantum_learning_and_measurement
