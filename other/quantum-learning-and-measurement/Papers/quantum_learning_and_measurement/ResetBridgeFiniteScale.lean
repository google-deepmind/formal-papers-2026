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
# Decoding the integer bounds for the first and second branches
-/

noncomputable section
namespace QuantumLearning.GatePair.Three.FiniteTest

open Set Filter Topology

theorem domain_transfer (w : Row) (h : domainOK w = true) :
    atScale w.a + atScale w.p = 1 ∧
    atScale w.u + atScale w.t = 1 ∧
    hiE * atScale w.t ≤ atScale w.a ∧
    hiE * atScale w.u ≤ atScale w.p := by
  simp only [domainOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h0,h1⟩,h2⟩,h3⟩ := h
  refine ⟨?_,?_,?_,?_⟩
  · have hh := congrArg (fun n : ℕ => (n:ℝ)) h0
    norm_num [q,atScale] at hh ⊢
    linarith only [hh]
  · have hh := congrArg (fun n : ℕ => (n:ℝ)) h1
    norm_num [q,atScale] at hh ⊢
    linarith only [hh]
  · have hh := (Nat.cast_le (α:=ℝ)).mpr h2
    norm_num [q,hiE,atScale] at hh ⊢
    linarith only [hh]
  · have hh := (Nat.cast_le (α:=ℝ)).mpr h3
    norm_num [q,hiE,atScale] at hh ⊢
    linarith only [hh]

theorem inside_transfer (w : Row) (h : insideOK w = true) :
    atScale w.dLo ^ 2 ≤ loD * atScale w.u * (2 * atScale w.p - hiE * atScale w.u) ∧
    hiD * atScale w.u * (2 * atScale w.p - loE * atScale w.u) ≤ atScale w.dHi ^ 2 := by
  simp only [insideOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h0,h1⟩ := h
  refine ⟨?_,?_⟩
  · have hh := (Nat.cast_le (α:=ℝ)).mpr h0
    norm_num [q,atScale,loD,hiE] at hh ⊢
    linarith only [hh]
  · have hh := (Nat.cast_le (α:=ℝ)).mpr h1
    norm_num [q,hiD,atScale,loE] at hh ⊢
    linarith only [hh]

theorem early_transfer (w : Row) (h : earlyOK w = true) :
    atScale w.eLo ^ 2 ≤ atScale w.a ^ 2 * loS2^2 + loK2^2 * loD * atScale w.t * (2 *
        atScale w.a - hiE * atScale w.t) ∧
    atScale w.a ^ 2 * hiS2^2 + hiK2^2 * hiD * atScale w.t * (2 * atScale w.a - loE * atScale w.t) ≤
        atScale w.eHi ^ 2 := by
  simp only [earlyOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h0,h1⟩ := h
  refine ⟨?_,?_⟩
  · have hh := (Nat.cast_le (α:=ℝ)).mpr h0
    norm_num [q,atScale,loS2,loK2,loD,hiE] at hh ⊢
    linarith only [hh]
  · have hh := (Nat.cast_le (α:=ℝ)).mpr h1
    norm_num [q,atScale,hiS2,hiK2,hiD,loE] at hh ⊢
    linarith only [hh]

theorem late_transfer (w : Row) (h : lateOK w = true) :
    hsq * (hiD * (atScale w.p + atScale w.u * hiK) + hiS * atScale w.dHi) ≤ atScale w.p ∧
    atScale w.lLo ^ 2 ≤ atScale w.p ^ 2 * loS^2 + loK^2 * (loD * (atScale w.p + atScale w.u *
        loK) + loS * atScale w.dLo) * (2 * atScale w.p - hsq * (hiD * (atScale w.p + atScale w.u *
        hiK) + hiS * atScale w.dHi)) ∧
    atScale w.p ^ 2 * hiS^2 + hiK^2 * (hiD * (atScale w.p + atScale w.u * hiK) + hiS *
        atScale w.dHi) * (2 * atScale w.p - hsq * (loD * (atScale w.p + atScale w.u * loK) + loS *
        atScale w.dLo)) ≤ atScale w.lHi ^ 2 := by
  simp only [lateOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h0,h1⟩,h2⟩ := h
  refine ⟨?_,?_,?_⟩
  · have hh := (Nat.cast_le (α:=ℝ)).mpr h0
    norm_num [upperCost,q,hsq,hiD,atScale,hiK,hiS,cost] at hh ⊢
    linarith only [hh]
  · have hh := (Nat.cast_le (α:=ℝ)).mpr h1
    norm_num [q,lowerCost,upperCost,atScale,loS,loK,loD,hsq,hiD,hiK,hiS,cost] at hh ⊢
    linarith only [hh]
  · have hh := (Nat.cast_le (α:=ℝ)).mpr h2
    norm_num [q,upperCost,lowerCost,atScale,hiS,hiK,hiD,hsq,loD,loK,loS,cost] at hh ⊢
    linarith only [hh]

end QuantumLearning.GatePair.Three.FiniteTest


end

end Papers.quantum_learning_and_measurement
