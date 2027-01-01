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

public import Papers.quantum_learning_and_measurement.ResetBridgeFiniteChecks

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Transferring the bounds for the limiting experiment and the two saved columns
-/

noncomputable section
namespace QuantumLearning.GatePair.Three.FiniteTest

open Set Filter Topology

theorem limit_transfer (w : Row) (h : limitOK w = true) :
    atScale w.jLo ^ 2 ≤ atScale w.p * atScale w.u ∧
    atScale w.p * atScale w.u ≤ atScale w.jHi ^ 2 ∧
    atScale w.aLo ^ 2 ≤ 4 * atScale w.a ^ 2 + atScale w.a * atScale w.t ∧
    4 * atScale w.a ^ 2 + atScale w.a * atScale w.t ≤ atScale w.aHi ^ 2 ∧
    atScale w.bLo ^ 2 ≤ atScale w.p ^ 2 + atScale w.p * (atScale w.p + atScale w.u + 2 *
        atScale w.jLo) ∧
    atScale w.p ^ 2 + atScale w.p * (atScale w.p + atScale w.u + 2 * atScale w.jHi) ≤
        atScale w.bHi ^ 2 := by
  simp only [limitOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩ := h
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · have hh := (Nat.cast_le (α:=ℝ)).mpr h0
    norm_num [atScale] at hh ⊢
    linarith only [hh]
  · have hh := (Nat.cast_le (α:=ℝ)).mpr h1
    norm_num [atScale] at hh ⊢
    linarith only [hh]
  · have hh := (Nat.cast_le (α:=ℝ)).mpr h2
    norm_num [atScale] at hh ⊢
    linarith only [hh]
  · have hh := (Nat.cast_le (α:=ℝ)).mpr h3
    norm_num [atScale] at hh ⊢
    linarith only [hh]
  · have hh := (Nat.cast_le (α:=ℝ)).mpr h4
    norm_num [atScale] at hh ⊢
    linarith only [hh]
  · have hh := (Nat.cast_le (α:=ℝ)).mpr h5
    norm_num [atScale] at hh ⊢
    linarith only [hh]

theorem columns_transfer (w : Row) (h : columnsOK w = true) :
    atScale w.reportedLimit ≤ atScale w.aLo + atScale w.bLo + 0.0000000000000006 ∧
    atScale w.aHi + atScale w.bHi ≤ atScale w.reportedLimit + 0.0000000000000006 ∧
    atScale w.reportedDirect ≤ atScale w.eLo + atScale w.lLo + 0.0000000000000012 ∧
    atScale w.eHi + atScale w.lHi ≤ atScale w.reportedDirect + 0.0000000000000012 ∧
    atScale w.reportedDirect ≤ atScale w.reportedLimit ∧
    atScale w.reportedLimit ≤ atScale w.reportedDirect + 0.000000023683058300 := by
  simp only [columnsOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩ := h
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · have hh := (Nat.cast_le (α:=ℝ)).mpr h0
    norm_num [atScale] at hh ⊢
    linarith only [hh]
  · have hh := (Nat.cast_le (α:=ℝ)).mpr h1
    norm_num [atScale] at hh ⊢
    linarith only [hh]
  · have hh := (Nat.cast_le (α:=ℝ)).mpr h2
    norm_num [atScale] at hh ⊢
    linarith only [hh]
  · have hh := (Nat.cast_le (α:=ℝ)).mpr h3
    norm_num [atScale] at hh ⊢
    linarith only [hh]
  · exact div_le_div_of_nonneg_right ((Nat.cast_le (α:=ℝ)).mpr h4) (by norm_num : (0:ℝ) ≤
      1000000000000000000)
  · have hh := (Nat.cast_le (α:=ℝ)).mpr h5
    norm_num [atScale] at hh ⊢
    linarith only [hh]

theorem gap_transfer (w : Row) (h : gapOK w = true) :
    atScale w.eHi + atScale w.lHi ≤ atScale w.aLo + atScale w.bLo ∧
    atScale w.aHi + atScale w.bHi ≤ atScale w.eLo + atScale w.lLo + 0.000000023683059170 := by
  simp only [gapOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h0,h1⟩ := h
  refine ⟨?_,?_⟩
  · have hh := (Nat.cast_le (α:=ℝ)).mpr h0
    norm_num [atScale] at hh ⊢
    linarith only [hh]
  · have hh := (Nat.cast_le (α:=ℝ)).mpr h1
    norm_num [atScale] at hh ⊢
    linarith only [hh]

theorem rest_transfer (w : Row) (h : restOK w = true) :
    atScale w.aHi + atScale w.bHi ≤ atScale w.eLo + atScale w.lLo + 0.000000023676200000 := by
  simp only [restOK, decide_eq_true_eq] at h
  have h0 := h
  have hh := (Nat.cast_le (α:=ℝ)).mpr h0
  norm_num [atScale] at hh ⊢
  linarith only [hh]

theorem peak_transfer (w : Row) (h : peakOK w = true) :
    atScale w.p = 0.28 ∧
    atScale w.t = 0 ∧
    atScale w.eHi + atScale w.lHi + 0.000000023683059136 ≤ atScale w.aLo + atScale w.bLo ∧
    atScale w.reportedDirect + 0.000000023683058300 = atScale w.reportedLimit := by
  simp only [peakOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h0,h1⟩,h2⟩,h3⟩ := h
  refine ⟨?_,?_,?_,?_⟩
  · have hh := congrArg (fun n : ℕ => (n:ℝ)) h0
    norm_num [atScale] at hh ⊢
    linarith only [hh]
  · have hh := congrArg (fun n : ℕ => (n:ℝ)) h1
    norm_num [atScale] at hh ⊢
    linarith only [hh]
  · have hh := (Nat.cast_le (α:=ℝ)).mpr h2
    norm_num [atScale] at hh ⊢
    linarith only [hh]
  · have hh := congrArg (fun n : ℕ => (n:ℝ)) h3
    norm_num [atScale] at hh ⊢
    linarith only [hh]

end QuantumLearning.GatePair.Three.FiniteTest


end

end Papers.quantum_learning_and_measurement
