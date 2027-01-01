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

public import Papers.quantum_learning_and_measurement.ResetBridgeRowReturns

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Choosing the order of the two marker durations from an archive split
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


namespace Gap

variable {G H P : Gram} {γ : Angle} {t : Tree}


namespace Check


variable {x y z K a b r : ℝ} {A B : Tree}

theorem Achieves.series (h : Achieves t x a) (l : List ℕ) (hd : G.bias = 0)
    (hx : Tree.product pulse l * G.link ≤ G.mass * x) :
    G.mass*a ≤ (Tree.series pulse l t).value true false G := by
  refine le_trans ?_ (Tree.series_carry pulse l t false G)
  apply h (G.reduce (Tree.product_range pulse l)) hd
  change 2*(G.c*Tree.product pulse l) ≤ G.mass*x
  rw [show 2*(G.c*Tree.product pulse l) = Tree.product pulse l*G.link by
    unfold Gram.link
    ring]
  exact hx

theorem Achieves.swap_order (h : Achieves t x a) (i j : ℕ)
    (hk : pulse.ks i * pulse.ks j * y ≤ x) (hd : G.bias = 0) (hx : G.link ≤ G.mass * y) :
    G.mass*a ≤ (Tree.delay pulse j t).value true false
      (G.schur (Gram.fresh.calls pulse i)) := by
  refine le_trans ?_ (Tree.delay_carry pulse j t false _)
  have hg : G.Represents G.mass 0 G.link := ⟨rfl,hd,rfl⟩
  have he := (hg.fresh pulse i).fresh pulse j
  rw [← he.1]
  apply h _ he.2.1
  rw [he.1,he.2.2]
  have hp := mul_nonneg (pulse.ks_nonneg i) (pulse.ks_nonneg j)
  linarith only [mul_le_mul_of_nonneg_left hk G.mass_nonneg,mul_le_mul_of_nonneg_left hx hp]

theorem Achieves.marker_first (h : Achieves A x a) (B : Tree)
    (hk : pulse.k * pulse.ks 2 * y ≤ x) : Achieves (marker pulse A B) y a := by
  intro G hd hx
  have hh := h.swap_order 1 2 (by rwa [Angle.ks_one]) hd hx
  have hl := (Three.window pulse).lower (Tree.delay pulse 2 A) (Tree.delay pulse 1 B) true G
    (split_zero _)
  exact hh.trans ((le_add_of_nonneg_right (Tree.nonnegative _ _ _ _)).trans hl)

theorem Achieves.marker_last (h : Achieves B x b) (A : Tree)
    (hk : pulse.k * pulse.ks 2 * y ≤ x) : Achieves (marker pulse A B) y b := by
  intro G hd hx
  have hh := h.swap_order 2 1 (by rwa [Angle.ks_one,mul_comm (pulse.ks 2)]) hd hx
  have hl := (Three.window pulse).lower (Tree.delay pulse 2 A) (Tree.delay pulse 1 B) true G
    (zero_split _)
  exact hh.trans ((le_add_of_nonneg_left (Tree.nonnegative _ _ _ _)).trans hl)

lemma unbiased {m x : ℝ} (hm : 0 ≤ m) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ G : Gram, G.Represents m 0 (m*x) := by
  have he := pow_le_pow_left₀ (mul_nonneg hm hx.1) (mul_le_of_le_one_right hm hx.2) 2
  exact Gram.make hm (mul_nonneg hm hx.1) (by simpa only [zero_pow (by decide : 2 ≠ 0),
      zero_add] using he)

theorem blend {w : Window} (ha : Achieves (w.tree A B) x a) (hb : Achieves (w.tree A B) y b)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) (hz : z ≤ r * x + (1 - r) * y) :
    Achieves (w.tree A B) z (r*a+(1-r)*b) := by
  intro G hd hg
  obtain ⟨P,hP⟩ := unbiased (mul_nonneg G.mass_nonneg hr.1) hx
  obtain ⟨R,hR⟩ := unbiased (mul_nonneg G.mass_nonneg (sub_nonneg.mpr hr.2)) hy
  have h : (w.tree A B).value true false P + (w.tree A B).value true false R ≤
      (w.tree A B).value true false G := by
    apply Tree.bisect
    · rw [hP.1,hR.1]
      ring
    · rw [hd,hP.2.1,hR.2.1,add_zero]
    · rw [hP.2.2,hR.2.2]
      linarith only [hg,mul_le_mul_of_nonneg_left hz G.mass_nonneg]
  have hh := add_le_add (ha P hP.2.1 (by rw [hP.2.2,hP.1]))
    (hb R hR.2.1 (by rw [hR.2.2,hR.1]))
  rw [hP.1,hR.1] at hh
  exact (le_of_eq (by ring)).trans (hh.trans h)

theorem marker_mix (ha : Achieves A x a) (hb : Achieves B y b)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) K)
    (hy : y ∈ Set.Icc (0 : ℝ) K) (hk : K = pulse.k * pulse.ks 2) (hp : 0 < K)
    (hz : z * K ≤ r * x + (1 - r) * y) :
    Achieves (marker pulse A B) z (r*a+(1-r)*b) := by
  have hu {t : ℝ} (h : t ∈ Set.Icc (0:ℝ) K) : t/K ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg h.1 hp.le,(div_le_one hp).mpr h.2⟩
  apply blend (ha.marker_first B (y := x/K) (by rw [← hk,mul_div_cancel₀ _ hp.ne']))
    (hb.marker_last A (y := y/K) (by rw [← hk,mul_div_cancel₀ _ hp.ne'])) hr (hu hx) (hu hy)
  rwa [← mul_div_assoc,← mul_div_assoc,← add_div,le_div_iff₀ hp]

end Check
end Gap
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
