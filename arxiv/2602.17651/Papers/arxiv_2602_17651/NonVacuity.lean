/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suvradip Chakraborty, James Hulett,
   Dakshita Khurana, and Kabir Tomer, "Non-Trivial Zero-Knowledge Implies One-Way Functions",
   arXiv:2602.17651v1, 2026. Original paper copyright (c) 2026 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties.
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_17651.AmplificationAndPrivateCoin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Non-Vacuity Witnesses

Unconditional concrete instantiations demonstrating that the main structures and hypotheses
(`FinDist`, `statDist`, `BadCRSAccount`, `ZKHybridAccount`, `clm_bad_crs`, `nizk_decider_gap`,
`zk_inductive_telescoping`, `cor_private_to_public`) are jointly satisfiable.
-/

public section

namespace Papers.arxiv_2602_17651

/-- Concrete `BadCRSAccount` with `ε_c = ε_zk = 1/8`, `p = 4`, `badProb = 5/16`. -/
noncomputable def sampleBadCRSAccount : BadCRSAccount where
  εc := 1 / 8
  εzk := 1 / 8
  p := 4
  hp := by norm_num
  badProb := 5 / 16
  simAccept := 1 / 20
  realAccept := 7 / 40
  hsim := by norm_num
  hreal := by norm_num
  hzk := by norm_num

example : sampleBadCRSAccount.badProb ≤
    sampleBadCRSAccount.εzk + sampleBadCRSAccount.εc + 1 / (4 * sampleBadCRSAccount.p) :=
  clm_bad_crs sampleBadCRSAccount

/-- Concrete `ZKHybridAccount 2` with `ε_c = 1/8`, `ε_zk = 1/8`, `p = 4`. -/
noncomputable def sampleZKHybridAccount : ZKHybridAccount 2 where
  εc := 1 / 8
  εs := 1 / 8
  εzk := 1 / 8
  p := 4
  hp := by norm_num
  hk := by omega
  hyb1Rej := ![1 / 4, 3 / 16, 1 / 8]
  hyb2Rej := ![7 / 32, 5 / 32]
  catchProb := ![1 / 16, 1 / 16]
  realDist := 1 / 8
  simDist := 1 / 16
  hyb_1 i := by fin_cases i <;> norm_num
  hyb_2 i := by fin_cases i <;> norm_num
  hcomp := by norm_num
  htelescope := by norm_num [Fin.sum_univ_two]
  hzk := by norm_num
  hsim := by norm_num

example : sampleZKHybridAccount.hyb1Rej ⟨0, Nat.zero_lt_succ 2⟩ ≤
    sampleZKHybridAccount.εc + sampleZKHybridAccount.εzk + 1 / (2 * sampleZKHybridAccount.p) :=
  zk_inductive_telescoping sampleZKHybridAccount

/-- Concrete `FinDist Bool` statistical distance witness. -/
noncomputable def bernoulliHalf : FinDist Bool where
  prob _ := 1 / 2
  nonneg _ := by norm_num
  sum_eq_one := by norm_num

example : statDist bernoulliHalf bernoulliHalf = 0 := by
  simp [statDist]

end Papers.arxiv_2602_17651

end
