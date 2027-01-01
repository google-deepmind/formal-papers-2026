module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Sharp Spectral Moments for Absolutely PPT Qutrit-Qudit States",
Hexagon 2612.05292v1 (2026), https://hexagonmath.org/2612.05292v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/appt-spectral-moments/tree/dbaa12c30323a2c845c8b9e7432143196b185ff9
-/

public import Papers.appt_spectral_moments.ConeGenData

/-!
# ConeGen

Part of the Lean 4 formalization of `other/appt-spectral-moments` (Hexagon `2612.05292v1`).
-/

namespace Papers.appt_spectral_moments

@[expose] public section

namespace APPTAllP

open ConeGenData

/-! ### Complete Machine-Checked 6-Stage Cone Generation (`C₀ → C₅ [85 rays] → C₆ [131 rays]`)
Every stage is certified purely by Lean 4 kernel `decide` (no untrusted primitives)! -/

theorem cutZ9_1_eq : cutZ9R1.toZVec = cut1 := by decide
theorem cutZ9_2_eq : cutZ9R2.toZVec = cut2 := by decide
theorem cutZ9_3_eq : cutZ9R3.toZVec = cut3 := by decide
theorem cutZ9_4_eq : cutZ9R4.toZVec = cut4 := by decide
theorem cutZ9_5_eq : cutZ9R5.toZVec = cut5 := by decide
theorem cutZ9_6_eq : cutZ9R6.toZVec = cut6 := by decide

theorem rays5_length : rays5.length = 85 := by rw [rays5, Z9Tree.length_toList]; decide
theorem rays6_length : rays6.length = 131 := by rw [rays6, Z9Tree.length_toList]; decide

/-- Base cone `C₀`: every nonnegative vector in `ℝ^9` lies in `listCone rays0`. -/
theorem nonneg_mem_listCone_rays0 (x : RVec) (hx : ∀ j : Fin 9, 0 ≤ x j) :
    x ∈ listCone rays0 := by
  refine ⟨fun i => x ⟨i.val, i.isLt⟩, fun i => hx ⟨i.val, i.isLt⟩, ?_⟩
  ext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change x j = ∑ i : Fin 9, x i * (rays0.get ⟨i.val, i.isLt⟩).toRVec j
  fin_cases j <;>
    simp [rays0, Z9.toRVec, zToR, Z9.toZVec, Fin.sum_univ_succ]

private theorem stage1_keep_ok : checkKeepStream cutZ9R1 tree1 rays0 keep1 = true := by decide
private theorem stage1_pair_ok : checkPairStream cutZ9R1 tree1 rays0 rays0 pairRows1 = true :=
  by decide

theorem stage1_clip (x : RVec) (hx : x ∈ listCone rays0) (hc : 0 ≤ cutEval cut1 x) :
    x ∈ listCone rays1 := by
  rw [← cutZ9_1_eq] at hc
  exact listCone_clip_of_stream rays0 tree1 cutZ9R1 keep1 pairRows1 stage1_keep_ok stage1_pair_ok
    x hx hc

private theorem stage2_keep_ok : checkKeepStream cutZ9R2 tree2 rays1 keep2 = true := by decide
private theorem stage2_pair_ok : checkPairStream cutZ9R2 tree2 rays1 rays1 pairRows2 = true :=
  by decide

theorem stage2_clip (x : RVec) (hx : x ∈ listCone rays1) (hc : 0 ≤ cutEval cut2 x) :
    x ∈ listCone rays2 := by
  rw [← cutZ9_2_eq] at hc
  exact listCone_clip_of_stream rays1 tree2 cutZ9R2 keep2 pairRows2 stage2_keep_ok stage2_pair_ok
    x hx hc

private theorem stage3_keep_ok : checkKeepStream cutZ9R3 tree3 rays2 keep3 = true := by decide
private theorem stage3_pair_ok : checkPairStream cutZ9R3 tree3 rays2 rays2 pairRows3 = true :=
  by decide

theorem stage3_clip (x : RVec) (hx : x ∈ listCone rays2) (hc : 0 ≤ cutEval cut3 x) :
    x ∈ listCone rays3 := by
  rw [← cutZ9_3_eq] at hc
  exact listCone_clip_of_stream rays2 tree3 cutZ9R3 keep3 pairRows3 stage3_keep_ok stage3_pair_ok
    x hx hc

private theorem stage4_keep_ok : checkKeepStream cutZ9R4 tree4 rays3 keep4 = true := by decide
private theorem stage4_cover : stage4Chunks.flatMap Prod.fst = rays3 := by decide
private theorem stage4_c0_ok : checkPairStream cutZ9R4 tree4 rays3 stage4Chunk0Rays
  stage4Chunk0Rows = true := by decide
private theorem stage4_c1_ok : checkPairStream cutZ9R4 tree4 rays3 stage4Chunk1Rays
  stage4Chunk1Rows = true := by decide
private theorem stage4_c2_ok : checkPairStream cutZ9R4 tree4 rays3 stage4Chunk2Rays
  stage4Chunk2Rows = true := by decide
private theorem stage4_c3_ok : checkPairStream cutZ9R4 tree4 rays3 stage4Chunk3Rays
  stage4Chunk3Rows = true := by decide
private theorem stage4_chunks_ok : ∀ p ∈ stage4Chunks,
  checkPairStream cutZ9R4 tree4 rays3 p.1 p.2 = true := by
  intro p hp
  simp only [stage4Chunks, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact stage4_c0_ok
  · exact stage4_c1_ok
  · exact stage4_c2_ok
  · exact stage4_c3_ok

theorem stage4_clip (x : RVec) (hx : x ∈ listCone rays3) (hc : 0 ≤ cutEval cut4 x) :
    x ∈ listCone rays4 := by
  rw [← cutZ9_4_eq] at hc
  exact listCone_clip_of_chunks rays3 tree4 cutZ9R4 keep4 stage4Chunks stage4_cover stage4_keep_ok
    stage4_chunks_ok x hx hc

private theorem stage5_keep_ok : checkKeepStream cutZ9R5 tree5 rays4 keep5 = true := by decide
private theorem stage5_cover : stage5Chunks.flatMap Prod.fst = rays4 := by decide
private theorem stage5_c0_ok : checkPairStream cutZ9R5 tree5 rays4 stage5Chunk0Rays
  stage5Chunk0Rows = true := by decide
private theorem stage5_c1_ok : checkPairStream cutZ9R5 tree5 rays4 stage5Chunk1Rays
  stage5Chunk1Rows = true := by decide
private theorem stage5_c2_ok : checkPairStream cutZ9R5 tree5 rays4 stage5Chunk2Rays
  stage5Chunk2Rows = true := by decide
private theorem stage5_c3_ok : checkPairStream cutZ9R5 tree5 rays4 stage5Chunk3Rays
  stage5Chunk3Rows = true := by decide
private theorem stage5_chunks_ok : ∀ p ∈ stage5Chunks,
  checkPairStream cutZ9R5 tree5 rays4 p.1 p.2 = true := by
  intro p hp
  simp only [stage5Chunks, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact stage5_c0_ok
  · exact stage5_c1_ok
  · exact stage5_c2_ok
  · exact stage5_c3_ok

theorem stage5_clip (x : RVec) (hx : x ∈ listCone rays4) (hc : 0 ≤ cutEval cut5 x) :
    x ∈ listCone rays5 := by
  rw [← cutZ9_5_eq] at hc
  exact listCone_clip_of_chunks rays4 tree5 cutZ9R5 keep5 stage5Chunks stage5_cover stage5_keep_ok
    stage5_chunks_ok x hx hc

private theorem stage6_keep_ok : checkKeepStream cutZ9R6 tree6 rays5 keep6 = true := by decide
private theorem stage6_cover : stage6Chunks.flatMap Prod.fst = rays5 := by decide
private theorem stage6_c0_ok : checkPairStream cutZ9R6 tree6 rays5 stage6Chunk0Rays
  stage6Chunk0Rows = true := by decide
private theorem stage6_c1_ok : checkPairStream cutZ9R6 tree6 rays5 stage6Chunk1Rays
  stage6Chunk1Rows = true := by decide
private theorem stage6_c2_ok : checkPairStream cutZ9R6 tree6 rays5 stage6Chunk2Rays
  stage6Chunk2Rows = true := by decide
private theorem stage6_c3_ok : checkPairStream cutZ9R6 tree6 rays5 stage6Chunk3Rays
  stage6Chunk3Rows = true := by decide
private theorem stage6_c4_ok : checkPairStream cutZ9R6 tree6 rays5 stage6Chunk4Rays
  stage6Chunk4Rows = true := by decide
private theorem stage6_c5_ok : checkPairStream cutZ9R6 tree6 rays5 stage6Chunk5Rays
  stage6Chunk5Rows = true := by decide
private theorem stage6_chunks_ok : ∀ p ∈ stage6Chunks,
  checkPairStream cutZ9R6 tree6 rays5 p.1 p.2 = true := by
  intro p hp
  simp only [stage6Chunks, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact stage6_c0_ok
  · exact stage6_c1_ok
  · exact stage6_c2_ok
  · exact stage6_c3_ok
  · exact stage6_c4_ok
  · exact stage6_c5_ok

theorem stage6_clip (x : RVec) (hx : x ∈ listCone rays5) (hc : 0 ≤ cutEval cut6 x) :
    x ∈ listCone rays6 := by
  rw [← cutZ9_6_eq] at hc
  exact listCone_clip_of_chunks rays5 tree6 cutZ9R6 keep6 stage6Chunks stage6_cover stage6_keep_ok
    stage6_chunks_ok x hx hc

/-- **Five-Cut Cone Generation Theorem (85 Extreme Rays, reproducing Song's `C₅`):**
Every nonnegative `x ∈ ℝ^9` satisfying cuts `1..5` lies in the conic hull of the 85 rays `rays5`. -/
theorem five_cut_cone_generated (x : RVec) (hx : ∀ j : Fin 9, 0 ≤ x j)
    (h1 : 0 ≤ cutEval cut1 x) (h2 : 0 ≤ cutEval cut2 x) (h3 : 0 ≤ cutEval cut3 x)
    (h4 : 0 ≤ cutEval cut4 x) (h5 : 0 ≤ cutEval cut5 x) :
    x ∈ listCone rays5 :=
  stage5_clip x (stage4_clip x (stage3_clip x (stage2_clip x (stage1_clip x
    (nonneg_mem_listCone_rays0 x hx) h1) h2) h3) h4) h5

/-- **Six-Cut Cone Generation Theorem (131 Extreme Rays, Sharp on ALL of `[2, ∞)`):**
Every nonnegative `x ∈ ℝ^9` satisfying cuts `1..6` (in particular, `nineDiff b` for any
ordered spectrum with `L₁(b) ≽ 0`) lies in the conic hull of the 131 rays `rays6`. -/
theorem six_cut_cone_generated (x : RVec) (hx : ∀ j : Fin 9, 0 ≤ x j)
    (h1 : 0 ≤ cutEval cut1 x) (h2 : 0 ≤ cutEval cut2 x) (h3 : 0 ≤ cutEval cut3 x)
    (h4 : 0 ≤ cutEval cut4 x) (h5 : 0 ≤ cutEval cut5 x) (h6 : 0 ≤ cutEval cut6 x) :
    x ∈ listCone rays6 :=
  stage6_clip x (five_cut_cone_generated x hx h1 h2 h3 h4 h5) h6

end APPTAllP

end

end Papers.appt_spectral_moments
