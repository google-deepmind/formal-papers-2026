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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionDriftBounds

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# From the integer tests to a certified interval for the retained signal
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Drift

open Set Filter Topology
open scoped RealInnerProductSpace Real


/-- `places` is given by `10^15`. -/
def places : ℕ := 10^15
/-- `frac` is given by `(n:ℝ)/places`. -/
def frac (n : ℕ) : ℝ := (n:ℝ)/places

/-- `canceled` is given by `decide (v.c.power ≤ 0) && decide (v.l.power ≤ 0) && decide (v.q.power
≤ 0) && decide (v.f.power ≤ 0)`. -/
def canceled (v : Four Point) :=
  decide (v.c.power ≤ 0) && decide (v.l.power ≤ 0) &&
    decide (v.q.power ≤ 0) && decide (v.f.power ≤ 0)

/-- `verify` is given by `s.ok && canceled s.moments && decide (0 < p.u) && decide (0 < p.d) &&
decide (0 < s.baseLo) && decide ((lo:ℤ)*s.baseHi*p.u ≤ s.lo*places) && decide (s.hi*places ≤
hi*s.baseLo*p.d)`. -/
def verify (p : FitData) (s : Stats) (lo hi : ℕ) : Bool :=
  s.ok && canceled s.moments && decide (0 < p.u) && decide (0 < p.d) &&
    decide (0 < s.baseLo) &&
    decide ((lo:ℤ)*s.baseHi*p.u ≤ s.lo*places) &&
    decide (s.hi*places ≤ hi*s.baseLo*p.d)

/-- `Bracket` is given by `0 < base xs ∧ (∀ z, frac lo * base xs ≤ cost m xs z) ∧ ∃ z, cost m xs z
≤ frac hi * base xs`. -/
def Bracket (m : Mask) (xs : List Sample) (lo hi : ℕ) : Prop :=
  0 < base xs ∧ (∀ z, frac lo * base xs ≤ cost m xs z) ∧
    ∃ z, cost m xs z ≤ frac hi * base xs

theorem gone (p : Point) (h : p.power ≤ 0) : coord p = 0 := by
  apply norm_le_zero_iff.mp
  simpa only [Nat.cast_zero] using shorter p 0 (by simpa using h)

theorem annihilated (v : Four Point) (h : canceled v = true) (z : Four ℂ) :
    eval v z = 0 := by
  simp only [canceled,Bool.and_eq_true,decide_eq_true_eq] at h
  simp only [eval,gone _ h.1.1.1,gone _ h.1.1.2,gone _ h.1.2,gone _ h.2,zero_mul,add_zero]

theorem checked {p : FitData} {xs : List Sample} {gs : List Test} {lo hi : ℕ}
    (h : verify p (run p xs gs) lo hi = true) : Bracket p.m xs lo hi := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hok,hc⟩,hu⟩,hd⟩,hb⟩,hl⟩,hh⟩ := h
  have r := run_valid hd hok
  let s := run p xs gs
  have h₁ : (0:ℝ) < places := by norm_num [places]
  have h₂ : (0:ℝ) < p.u := by exact_mod_cast hu
  have h₃ : (0:ℝ) < p.d := by exact_mod_cast hd
  refine ⟨lt_of_lt_of_le (by exact_mod_cast hb) r.baseLo,?_,trial p.b p.d,?_⟩
  · intro z
    have hz := r.lower z
    rw [annihilated _ hc,Complex.zero_re,sub_zero] at hz
    refine le_trans (mul_le_mul_of_nonneg_left r.baseHi (show 0 ≤ frac lo by
      unfold frac; positivity)) ?_
    apply le_of_mul_le_mul_left _ h₂
    apply le_trans _ hz
    rw [frac,div_mul_eq_mul_div,← mul_div_assoc,div_le_iff₀ h₁,mul_comm (p.u:ℝ)]
    exact_mod_cast hl
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left r.baseLo (show 0 ≤ frac hi by
      unfold frac; positivity))
    apply le_of_mul_le_mul_left _ h₃
    apply le_trans r.upper
    rw [frac,div_mul_eq_mul_div,← mul_div_assoc,le_div_iff₀ h₁,mul_comm (p.d:ℝ)]
    exact_mod_cast hh

end QuantumLearning.Receiver.Decision.Drift


end

end Papers.quantum_learning_and_measurement
