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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionDriftColumns

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Pointwise upper and lower bounds using only integer witnesses
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Drift

open Set Filter Topology
open scoped RealInnerProductSpace Real


open scoped ComplexConjugate

/-- Fields of `Mask` for pointwise upper and lower bounds using only integer witnesses: `dc`,
`slope`, `bend`, `other`. -/
structure Mask where
  /-- `Mask.dc` has type `Bool`. -/
  dc : Bool
  /-- `Mask.slope` has type `Bool`. -/
  slope : Bool
  /-- `Mask.bend` has type `Bool`. -/
  bend : Bool
  /-- `Mask.other` has type `Bool`. -/
  other : Bool

/-- `knownOnly` is given by `⟨false,false,false,false⟩`. -/
def knownOnly : Mask := ⟨false,false,false,false⟩
/-- `foreground` is given by `⟨false,false,false,true⟩`. -/
def foreground : Mask := ⟨false,false,false,true⟩
/-- `offset` is given by `⟨true,false,false,false⟩`. -/
def offset : Mask := ⟨true,false,false,false⟩
/-- `drift` is given by `⟨true,true,false,false⟩`. -/
def drift : Mask := ⟨true,true,false,false⟩
/-- `combined` is given by `⟨true,true,false,true⟩`. -/
def combined : Mask := ⟨true,true,false,true⟩
/-- `curvature` is given by `⟨true,true,true,true⟩`. -/
def curvature : Mask := ⟨true,true,true,true⟩

/-- Fields of `Sample` for pointwise upper and lower bounds using only integer witnesses: `w`,
`t`, `e`, `f`, `r`. -/
structure Sample where
  /-- `Sample.w` has type `ℕ`. -/
  w : ℕ
  /-- `Sample.t` has type `ℤ`. -/
  t : ℤ
  /-- `Sample.e` has type `Point`. -/
  e : Point
  /-- `Sample.f` has type `Point`. -/
  f : Point
  /-- `Sample.r` has type `ℕ`. -/
  r : ℕ

/-- `basis` is given by `⟨if m.dc then realPoint 1 else zero, if m.slope then realPoint a.t else
zero, if m.bend then realPoint (a.t^2) else zero, if m.other then a.f else zero⟩`. -/
def basis (m : Mask) (a : Sample) : Four Point :=
  ⟨if m.dc then realPoint 1 else zero,
   if m.slope then realPoint a.t else zero,
   if m.bend then realPoint (a.t^2) else zero,
   if m.other then a.f else zero⟩

/-- Fields of `Test` for pointwise upper and lower bounds using only integer witnesses: `y`, `up`.
-/
structure Test where
  /-- `Test.y` has type `Point`. -/
  y : Point
  /-- `Test.up` has type `ℕ`. -/
  up : ℕ

/-- Fields of `FitData` for pointwise upper and lower bounds using only integer witnesses: `m`,
`b`, `d`, `u`. -/
structure FitData where
  /-- `FitData.m` has type `Mask`. -/
  m : Mask
  /-- `FitData.b` has type `Four Point`. -/
  b : Four Point
  /-- `FitData.d` has type `ℕ`. -/
  d : ℕ
  /-- `FitData.u` has type `ℕ`. -/
  u : ℕ

/-- `residual` is given by `coord a.e - eval (basis m a) z`. -/
def residual (m : Mask) (a : Sample) (z : Four ℂ) : ℂ :=
  coord a.e - eval (basis m a) z

/-- `passes` is given by `decide (g.y.power ≤ p.u^2) && decide ((minus (scale p.d a.e) (calcI
(basis p.m a) p.b)).power ≤ g.up^2) && decide (a.r^2 ≤ a.e.power) && decide (a.e.power ≤
(a.r+1)^2)`. -/
def passes (p : FitData) (a : Sample) (g : Test) : Bool :=
  decide (g.y.power ≤ p.u^2) &&
  decide ((minus (scale p.d a.e) (calcI (basis p.m a) p.b)).power ≤ g.up^2) &&
  decide (a.r^2 ≤ a.e.power) && decide (a.e.power ≤ (a.r+1)^2)

theorem fit_bound {p : FitData} {a : Sample} {g : Test} (hd : 0 < p.d)
    (h : passes p a g = true) : (p.d:ℝ) * ‖residual p.m a (trial p.b p.d)‖ ≤ (g.up : ℝ) := by
  simp only [passes,Bool.and_eq_true,decide_eq_true_eq] at h
  have hh := shorter _ _ h.1.1.2
  rw [coord_minus,coord_scale,eval_trial _ _ _ hd,← mul_sub,norm_mul,Complex.norm_natCast] at hh
  exact hh

theorem base_bound {p : FitData} {a : Sample} {g : Test} (h : passes p a g = true) :
    (a.r:ℝ) ≤ ‖coord a.e‖ ∧ ‖coord a.e‖ ≤ (a.r:ℝ)+1 := by
  simp only [passes,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨longer _ _ h.1.2,by simpa using shorter _ _ h.2⟩

theorem support_bound {p : FitData} {a : Sample} {g : Test} (h : passes p a g = true)
    (v : ℂ) : (conj (coord g.y) * v).re ≤ (p.u:ℝ) * ‖v‖ := by
  simp only [passes,Bool.and_eq_true,decide_eq_true_eq] at h
  apply (Complex.re_le_norm _).trans
  rw [norm_mul,RCLike.norm_conj]
  exact mul_le_mul_of_nonneg_right (shorter _ _ h.1.1.1) (norm_nonneg _)

end QuantumLearning.Receiver.Decision.Drift


end

end Papers.quantum_learning_and_measurement
