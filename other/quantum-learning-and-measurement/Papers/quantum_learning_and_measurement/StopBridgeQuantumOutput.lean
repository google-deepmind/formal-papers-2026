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

public import Papers.quantum_learning_and_measurement.StopBridgeDecode

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix QuantumLearning.CombFactor Finset Module
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Operations
open Phase.UnitaryMemory

variable {n a b e h k s d r : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
  [Fintype h] [DecidableEq h] [Fintype k] [DecidableEq k] [Fintype s] [DecidableEq s]
  [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r]
  {m p : ℕ} {f : (Fin p → ℝ) → Mat n} {A : Option (Fin p) → Mat n}
variable {N : Matrix (b × e) a ℂ} {D : Fin p → Operation a b} {Φ : Operation n a}
  {Y : Images p a (b × e)} {K : Matrix (b × h) (Slots m n × a) ℂ}

/-- In this realization no classical outcome is retained. The circuit
recurses on one density matrix on the register, tracing all reset labels
out locally. The slot test and circuit agree on every inserted matrix. -/
def LabelFree (m : ℕ) (f : (Fin p → ℝ) → Mat n) (A : Axis p → Mat n)
    (N : Matrix (b × e) a ℂ) (D : Fin p → Operation a b) (Y : Images p a (b × e))
    (d r : Type) [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r] :=
  ∃ (c : Encoding A Y d r) (R : c.Decoder) (q : Type) (_ : Fintype q)
      (K : Matrix (b × q) (Slots m n × a) ℂ),
    Performs K f N D ∧ ∀ V X, returned K V X = c.deliver R.o R.z R.complement m V X

theorem LabelFree.realizes (h : LabelFree m f A N D Y d r) : Realizes m f N D := by
  obtain ⟨_,_,_,_,_,ht,_⟩ := h
  exact ⟨_,_,_,ht⟩

theorem Program.implementation [Nonempty a] (hf : Sensor f A) (hm : 0 < m) (hn : Nᴴ * N = 1)
    (hp : Program m A N D Φ Y) :
    LabelFree m f A N D Y (Fin (bundle Y).rank) (n × a) ∧
    (bundle Y).rank ≤ Fintype.card a * finrank ℂ (directions A) ∧
    Fintype.card a * finrank ℂ (directions A) ≤
      Fintype.card a * min (p+1) (Fintype.card n ^ 2) := by
  obtain ⟨⟨c⟩,hr⟩ := hp.encoding hf.nominal_unitary hn
  obtain ⟨R⟩ := c.decoder_exists (by rw [hp.nominal,hn])
  exact ⟨⟨c,R,c.realized hf hm hn hp.nominal hp.changes R⟩,hr⟩

theorem Admissible.realizes [Nonempty a] (hf : Sensor f A) (hm : 0 < m) (hn : Nᴴ * N = 1)
    (h : Admissible m A N D) : Realizes m f N D := by
  obtain ⟨_,_,hp⟩ := h
  exact (hp.implementation hf hm hn).1.realizes

theorem operation_iff [Nonempty a] (hf : Sensor f A) (hm : 0 < m)
    (hn : Nᴴ * N = 1) (hmin : Minimal N) :
    Realizes m f N D ↔ Admissible m A N D :=
  ⟨necessity hf hm hmin,Admissible.realizes hf hm hn⟩

theorem operation_register [Nonempty a] (hf : Sensor f A) (hm : 0 < m)
    (hn : Nᴴ * N = 1) (hmin : Minimal N) :
    Realizes m f N D ↔ ∃ Y, LabelFree m f A N D Y (Fin (bundle Y).rank) (n × a) ∧
      (bundle Y).rank ≤ Fintype.card a * min (p+1) (Fintype.card n ^ 2) := by
  constructor
  · intro h
    obtain ⟨_,Y,hp⟩ := (operation_iff hf hm hn hmin).mp h
    obtain ⟨hc,hr,hd⟩ := hp.implementation hf hm hn
    exact ⟨Y,hc,hr.trans hd⟩
  rintro ⟨_,h,_⟩
  exact h.realizes

end Phase.Operations
end

end Papers.quantum_learning_and_measurement
