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

public import Papers.quantum_learning_and_measurement.ReceiverInstrument
public import Papers.quantum_learning_and_measurement.ReceiverFunds
public import Papers.quantum_learning_and_measurement.ReceiverSchedule

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A recursive law for the protected sensor with arbitrary readout times
-/

noncomputable section
namespace QuantumLearning.Receiver

/-- The block size, settings, two arms, and measurement are chosen before
the first call of each block. The continuation may depend on the full
outcome and on finite independent randomization. -/
inductive Protocol (limit : ℕ) : List Panel → (Direction → ℝ → ℝ) → ℝ → Prop
  | done (ps : List Panel) (a : ℝ) : Protocol limit ps (fun _ _ => a) (a^2)
  | coin {ps : List Panel} {f g : Direction → ℝ → ℝ} {s t w : ℝ}
      (hw : 0 ≤ w) (hw' : w ≤ 1) (left : Protocol limit ps f s)
      (right : Protocol limit ps g t) :
      Protocol limit ps (fun d => mix w (f d) (g d)) (w*s+(1-w)*t)
  | measure {n m : ℕ} {ps : List Panel} (B : Instrument n m)
      (hn : 0 < n) (hs : n ≤ limit)
      {f : Fin m → Direction → ℝ → ℝ} {s : Fin m → ℝ}
      (cont : ∀ y, Protocol limit ps (f y) (s y)) :
      Protocol limit (List.ofFn B.panel ++ ps)
        (fun d t => ∑ y, B.law d y t * f y d t) (∑ y, B.nominal y * s y)

variable {limit M : ℕ} {q : ℝ} {ds v past future : List ℕ}
    {ps : List Panel} {f : Direction → ℝ → ℝ} {s : ℝ} {fit : Point}

theorem Protocol.inductive_bound (h : Protocol limit ps f s) (he : Endpoints ds v M)
    (hq : (M : ℝ) ≤ q) (hfull : ds.length ≤ limit → PriceBound ds q)
    (hd : ds = past ++ future) (hr : Covers fit ps future) :
    Certified (funds v M q past future) (f (residual fit)) s := by
  induction h generalizing past future with
  | done _ a =>
    exact ⟨by dsimp; linarith,0,hasDerivAt_const _ _,by simp⟩
  | coin hw hw' _ _ il ir =>
    exact (il hd hr).mix (ir hd hr) (he.funds_nonneg hq hd) hw hw'
  | @measure n m ps B hn hs f s _ ih =>
    obtain ⟨x,y,rfl,hx,hy⟩ := hr.divide
    have hlen : x.length = n := hx.length.symm.trans List.length_ofFn
    have hne : x ≠ [] := List.ne_nil_of_length_pos (hlen.symm ▸ hn)
    have hsplit : ds = past ++ x ++ y := by rw [List.append_assoc]; exact hd
    have hprice : PriceBound x (funds v M q past (x ++ y) - funds v M q (past ++ x) y) :=
      he.step hq hsplit hne (by
        intro h
        exact hfull (by rw [← h,hlen]; exact hs))
    have hb := B.admissible hx hprice
    have ht := hb.follow (f := fun z => f z (residual fit)) (s := s)
      (he.funds_nonneg hq hsplit) (fun z => ih z hsplit hy)
    simp only [sub_add_cancel,Instrument.zero] at ht
    exact ht

theorem Protocol.bound (h : Protocol limit ps f s) (he : Endpoints ds v M)
    (hq : (M : ℝ) ≤ q) (hfull : ds.length ≤ limit → PriceBound ds q)
    (hr : Covers fit ps ds) (hc : Selective f 1) :
    1 ≤ (s - f (residual fit) 0 ^ 2) * q := by
  obtain ⟨_,r,hd,ht⟩ := h.inductive_bound he hq hfull (List.nil_append ds).symm hr
  have hv : r = 1 := by simpa [residual] using hd.unique (hc (residual fit))
  simpa [hv,funds] using ht

end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
