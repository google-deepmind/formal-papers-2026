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

public import Papers.quantum_learning_and_measurement.ResetBridgeFiniteLate

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Integer checks for the reported settings and both decision formulas
-/

noncomputable section
namespace QuantumLearning.GatePair.Three.FiniteTest

open Set Filter Topology

/-- Integers encode decimals in units of 10⁻¹⁸. The two saved columns are
independent of the integer witnesses for the four square roots in each expression. -/
structure Row where
  /-- `Row.p` has type `ℕ`. -/
  p : ℕ
  /-- `Row.a` has type `ℕ`. -/
  a : ℕ
  /-- `Row.t` has type `ℕ`. -/
  t : ℕ
  /-- `Row.u` has type `ℕ`. -/
  u : ℕ
  /-- `Row.reportedLimit` has type `ℕ`. -/
  reportedLimit : ℕ
  /-- `Row.reportedDirect` has type `ℕ`. -/
  reportedDirect : ℕ
  /-- `Row.dLo` has type `ℕ`. -/
  dLo : ℕ
  /-- `Row.dHi` has type `ℕ`. -/
  dHi : ℕ
  /-- `Row.eLo` has type `ℕ`. -/
  eLo : ℕ
  /-- `Row.eHi` has type `ℕ`. -/
  eHi : ℕ
  /-- `Row.lLo` has type `ℕ`. -/
  lLo : ℕ
  /-- `Row.lHi` has type `ℕ`. -/
  lHi : ℕ
  /-- `Row.jLo` has type `ℕ`. -/
  jLo : ℕ
  /-- `Row.jHi` has type `ℕ`. -/
  jHi : ℕ
  /-- `Row.aLo` has type `ℕ`. -/
  aLo : ℕ
  /-- `Row.aHi` has type `ℕ`. -/
  aHi : ℕ
  /-- `Row.bLo` has type `ℕ`. -/
  bLo : ℕ
  /-- `Row.bHi` has type `ℕ`. -/
  bHi : ℕ

/-- `q` is given by `1000000000000000000`. -/
def q : ℕ := 1000000000000000000
/-- `atScale` is given by `(n:ℝ) / 1000000000000000000`. -/
def atScale (n : ℕ) := (n:ℝ) / 1000000000000000000

/-- `cost` is given by `d*(p*q+u*k)+s*r*q`. -/
def cost (d p u k s r : ℕ) := d*(p*q+u*k)+s*r*q

/-- `lowerCost` is given by `cost 499999999583333333 w.p w.u 999999995000000000 999999998333333333
w.dLo`. -/
def lowerCost (w : Row) := cost 499999999583333333 w.p w.u
  999999995000000000 999999998333333333 w.dLo
/-- `upperCost` is given by `cost 499999999583333335 w.p w.u 999999995000000005 999999998333333335
w.dHi`. -/
def upperCost (w : Row) := cost 499999999583333335 w.p w.u
  999999995000000005 999999998333333335 w.dHi

/-- `domainOK` is given by `decide (w.a+w.p = q) && decide (w.u+w.t = q) && decide (5000000000*w.t
≤ w.a*q) && decide (5000000000*w.u ≤ w.p*q)`. -/
def domainOK (w : Row) : Bool :=
  decide (w.a+w.p = q) &&
  decide (w.u+w.t = q) &&
  decide (5000000000*w.t ≤ w.a*q) &&
  decide (5000000000*w.u ≤ w.p*q)

/-- `insideOK` has type `Bool` in integer checks for the reported settings and both decision
formulas. -/
def insideOK (w : Row) : Bool :=
  decide (w.dLo^2*q^2+499999999583333333*w.u*(5000000000*w.u) ≤ 499999999583333333*w.u*(2*w.p*q)) &&
  decide (499999999583333335*w.u*(2*w.p*q) ≤ w.dHi^2*q^2+499999999583333335*w.u*(4999999995*w.u))

/-- `earlyOK` has type `Bool` in integer checks for the reported settings and both decision
formulas. -/
def earlyOK (w : Row) : Bool :=
  decide (w.eLo^2*q^4+999999980000000000^2*499999999583333333*w.t*(5000000000*w.t) ≤
      w.a^2*1999999986666666666^2*q^2+999999980000000000^2*499999999583333333*w.t*(2*w.a*q)) &&
  decide (w.a^2*1999999986666666700^2*q^2+999999980000000068^2*499999999583333335*w.t*(2*w.a*q) ≤
      w.eHi^2*q^4+999999980000000068^2*499999999583333335*w.t*(4999999995*w.t))

/-- `lateOK` has type `Bool` in integer checks for the reported settings and both decision
formulas. -/
def lateOK (w : Row) : Bool :=
  decide (10000000000 * upperCost w ≤ w.p*q^3) &&
  decide (w.lLo^2*q^7+999999995000000000^2*lowerCost w*(10000000000*upperCost w) ≤
      w.p^2*999999998333333333^2*q^5+999999995000000000^2*lowerCost w*(2*w.p*q^3)) &&
  decide (w.p^2*999999998333333335^2*q^5+999999995000000005^2*upperCost w*(2*w.p*q^3) ≤
      w.lHi^2*q^7+999999995000000005^2*upperCost w*(10000000000*lowerCost w))

/-- `limitOK` has type `Bool` in integer checks for the reported settings and both decision
formulas. -/
def limitOK (w : Row) : Bool :=
  decide (w.jLo^2 ≤ w.p*w.u) &&
  decide (w.p*w.u ≤ w.jHi^2) &&
  decide (w.aLo^2 ≤ 4*w.a^2+w.a*w.t) &&
  decide (4*w.a^2+w.a*w.t ≤ w.aHi^2) &&
  decide (w.bLo^2 ≤ w.p^2+w.p*(w.p+w.u+2*w.jLo)) &&
  decide (w.p^2+w.p*(w.p+w.u+2*w.jHi) ≤ w.bHi^2)

/-- `columnsOK` has type `Bool` in integer checks for the reported settings and both decision
formulas. -/
def columnsOK (w : Row) : Bool :=
  decide (w.reportedLimit ≤ w.aLo+w.bLo+600) &&
  decide (w.aHi+w.bHi ≤ w.reportedLimit+600) &&
  decide (w.reportedDirect ≤ w.eLo+w.lLo+1200) &&
  decide (w.eHi+w.lHi ≤ w.reportedDirect+1200) &&
  decide (w.reportedDirect ≤ w.reportedLimit) &&
  decide (w.reportedLimit ≤ w.reportedDirect+23683058300)

/-- `gapOK` is given by `decide (w.eHi+w.lHi ≤ w.aLo+w.bLo) && decide (w.aHi+w.bHi ≤
w.eLo+w.lLo+23683059170)`. -/
def gapOK (w : Row) : Bool :=
  decide (w.eHi+w.lHi ≤ w.aLo+w.bLo) &&
  decide (w.aHi+w.bHi ≤ w.eLo+w.lLo+23683059170)

/-- `restOK` is given by `decide (w.aHi+w.bHi ≤ w.eLo+w.lLo+23676200000)`. -/
def restOK (w : Row) : Bool :=
  decide (w.aHi+w.bHi ≤ w.eLo+w.lLo+23676200000)

/-- `peakOK` is given by `decide (w.p = 280000000000000000) && decide (w.t = 0) && decide
(w.eHi+w.lHi+23683059136 ≤ w.aLo+w.bLo) && decide (w.reportedDirect+23683058300 =
w.reportedLimit)`. -/
def peakOK (w : Row) : Bool :=
  decide (w.p = 280000000000000000) &&
  decide (w.t = 0) &&
  decide (w.eHi+w.lHi+23683059136 ≤ w.aLo+w.bLo) &&
  decide (w.reportedDirect+23683058300 = w.reportedLimit)

/-- `pass` is given by `domainOK w && insideOK w && earlyOK w && lateOK w && limitOK w &&
columnsOK w && gapOK w && (restOK w || peakOK w)`. -/
def pass (w : Row) : Bool :=
  domainOK w && insideOK w && earlyOK w && lateOK w && limitOK w &&
    columnsOK w && gapOK w && (restOK w || peakOK w)

lemma scaled_nonneg (n : ℕ) : 0 ≤ atScale n := by unfold atScale; positivity

end QuantumLearning.GatePair.Three.FiniteTest


end

end Papers.quantum_learning_and_measurement
