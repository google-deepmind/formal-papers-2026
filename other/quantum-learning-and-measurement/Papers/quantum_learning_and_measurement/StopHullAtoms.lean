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

public import Papers.quantum_learning_and_measurement.StopHullSparse

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Positive atoms and linear work on a node

The sparse distribution is in strictly decreasing endpoint order. No
zero-probability child is emitted. We count visits to the deletion stack,
the backward scan and the emission pass, independently of bit lengths.
-/

namespace QuantumLearning.StopHull

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {A B : ℕ → K} {n i j : ℕ} {xs : List ℕ} {H r z : K}

/-- `Listed` is given by `(∀ a ∈ p, 0 < a.1 ∧ a.1 ≤ n ∧ 0 < a.2) ∧ p.Pairwise (fun a b => b.1 <
a.1)`. -/
def Listed (n : ℕ) (p : Atoms K) : Prop :=
  (∀ a ∈ p, 0 < a.1 ∧ a.1 ≤ n ∧ 0 < a.2) ∧
    p.Pairwise (fun a b => b.1 < a.1)

omit [IsStrictOrderedRing K] in
theorem Listed.weaken {p : Atoms K} (h : Listed i p) (hij : i ≤ j) : Listed j p :=
  ⟨fun a ha => ⟨(h.1 a ha).1, (h.1 a ha).2.1.trans hij, (h.1 a ha).2.2⟩,h.2⟩

omit [IsStrictOrderedRing K] in
theorem listed_one (hi : 0 < i) (hj : i ≤ j) (hp : 0 < r) : Listed j [(i,r)] := by
  constructor
  · intro a ha
    rw [List.mem_singleton.mp ha]
    exact ⟨hi,hj,hp⟩
  · simp

theorem emit_listed (hc : Chain A B j xs) (hh : H < 1) (hr : 0 < r) (hz : 0 ≤ z)
    (hf : z < r / front A j H)
    (hn : ∀ i ys, xs = i :: ys → 0 < edge A B i j → z < r / edge A B i j) :
    Listed j (emit A B r z j H xs) := by
  induction xs generalizing j H z with
  | nil =>
    exact listed_one hc.head.1 le_rfl
      (sub_pos.mpr ((sq_lt_sq₀ hz (hz.trans hf.le)).mpr hf))
  | cons i xs ih =>
    obtain ⟨hj,_,hij,hw,hprev,hc'⟩ := hc
    rw [emit]
    dsimp only
    split
    next ht =>
      obtain ⟨hp,_,hh',hd⟩ := advance hc'.head.2 hw hh ht
      have hlt := hn i xs rfl hp
      have hq : 0 < (r / edge A B i j)^2 - z^2 :=
        sub_pos.mpr ((sq_lt_sq₀ hz (hz.trans hlt.le)).mpr hlt)
      have hff := div_lt_div_of_pos_left hr (front_pos hc'.head.2 hh') (hd.trans ht)
      have ht' : ∀ k ys, xs = k :: ys → 0 < edge A B k i →
          r / edge A B i j < r / edge A B k i := by
        rintro k ys rfl hk
        exact div_lt_div_of_pos_left hr hk hprev
      have hl := ih hc' hh' (div_pos hr hp).le hff ht'
      constructor
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact ⟨hj,le_rfl,hq⟩
        exact (hl.weaken hij.le).1 a ha
      · exact List.pairwise_cons.mpr ⟨fun a ha => (hl.1 a ha).2.1.trans_lt hij,hl.2⟩
    next =>
      exact listed_one hj le_rfl
        (sub_pos.mpr ((sq_lt_sq₀ hz (hz.trans hf.le)).mpr hf))

theorem pack_listed (h₀ : A 0 = 0) (ha : Monotone A) (B : ℕ → K) (hn : 0 < n) :
    Listed n (pack A B n).2 := by
  have hh := hull_spec h₀ ha B n
  obtain ⟨hk,hk',_⟩ := best_spec B hn
  unfold pack
  cases he : hull A B n with
  | nil => exact listed_one hk hk' zero_lt_one
  | cons j xs =>
    rw [he] at hh
    have hc : Chain A B j xs := hh.proper
    have hr := (scan_spec h₀ (H := 0) zero_lt_one hc).positive 0
    dsimp only
    split
    · exact listed_one hk hk' zero_lt_one
    · refine Listed.weaken ?_ (hh.indices _ List.mem_cons_self).2
      exact emit_listed hc zero_lt_one hr le_rfl (div_pos hr (front_pos hc.head.2 zero_lt_one))
        fun _ _ _ hp => div_pos hr hp

omit [IsStrictOrderedRing K] in
theorem visit_bound (A B : ℕ → K) (n : ℕ) :
    buildVisits A B n + (hull A B n).length + (pack A B n).2.length ≤ 4 * n + 1 := by
  have hb := build_cost A B n
  unfold pack
  cases he : hull A B n with
  | nil =>
    rw [he] at hb
    simp only [he,List.length_nil,List.length_cons] at *
    omega
  | cons j xs =>
    rw [he, List.length_cons] at hb
    dsimp only
    split
    · simp only [List.length_cons,List.length_nil]
      omega
    · rw [emit_length]
      have hh := scan_cost A B j 0 xs
      simp only [List.length_cons]
      omega


end QuantumLearning.StopHull

end Papers.quantum_learning_and_measurement
