/-
Copyright 2026 Duo-Lei Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Duo-Lei Wang, Anti-Ramsey Numbers of Linear Forests with Even-Order Paths,
arXiv:2612.35802v1, https://arxiv.org/abs/2612.35802v1
CC BY 4.0, https://creativecommons.org/licenses/by/4.0/.
Lean adaptation of the author's companion formalization for the Formal Papers module system.
https://github.com/linmuidanya/even-forest-lean/tree/9a969f527ebd725c7401e3369b31a91b4520e416
-/

public import Papers.arxiv_2612_35802.CycleUpper

@[expose] public section

/-! The cycle anti-Ramsey formula, four evaluations and Suzuki's forest criterion.
    These results are proved independently of their use as citations in the paper.
    The proof of Theorem 1.1 in Papers.arxiv_2612_35802.Theorem does not import this module. -/
namespace Papers.arxiv_2612_35802

variable {n k q r : Nat}

-- Montellano-Ballesteros and Neumann-Lara, An Anti-Ramsey Theorem on Cycles
-- (2005), doi 10.1007/s00373-005-0619-y. Their forcing threshold is one
-- more than the maximum number of colors in an avoiding coloring here.
theorem cycleFormula (hk : 3 ≤ k) (hn : k ≤ n) (hd : n = q*(k-1)+r) (hr : r < k-1) :
    cycleAR n k = q*chooseTwo (k-1)+chooseTwo r + (n+k-2)/(k-1) - 1 := by
  exact (CycleBound.exactValue n hk).trans (CycleBound.valFormula hk hn hd hr)

-- Exceptional orders in Section 3.
theorem cycleSmallValues :
    cycleAR 11 8 = 28 ∧ cycleAR 14 10 = 47 ∧ cycleAR 17 12 = 71 ∧ cycleAR 22 16 = 127 := by
  constructor
  · rw [cycleFormula (q := 1) (r := 4) (by decide) (by decide) (by decide) (by decide)];decide
  constructor
  · rw [cycleFormula (q := 1) (r := 5) (by decide) (by decide) (by decide) (by decide)];decide
  constructor
  · rw [cycleFormula (q := 1) (r := 6) (by decide) (by decide) (by decide) (by decide)];decide
  rw [cycleFormula (q := 1) (r := 7) (by decide) (by decide) (by decide) (by decide)]
  decide

-- Suzuki's color deletion criterion follows from the partition minimum.
-- The proof of (3.2) itself uses partition uncrossing directly.
theorem suzukiForest (c : Coloring n) : n - rankColors c = colorDefect c := by
  classical
  obtain ⟨⟨P,hp,he⟩,hl⟩ := partitionFormula c
  obtain ⟨G,hf,hr,hm⟩ := rankAttained c
  let feasible := fun j => ∃ (I : List Nat) (Q : Parts n), I.Nodup ∧
    componentsOf (discard c (complete n) I) Q ∧ j + I.length = Q.length
  have bound (b : Nat) : colorDefect c ≤ b ↔
      0 ≤ b ∧ ∀ j ∈ List.range (n+1), feasible j → j ≤ b :=
    scanBound feasible _ _ _
  apply Nat.le_antisymm
  · -- Removing the crossing colors of a tight partition leaves its
    -- classes connected, witnessed by the internal representative R.
    obtain ⟨R,hi,_⟩ := (tightPartition hp he hf hr hm).2.2
    let I := colors c (crossing P)
    apply ((bound _).mp (Nat.le_refl _)).2 _ (List.mem_range.mpr (by omega))
    refine ⟨I,P,distinctErase _,⟨hp,?_⟩,?_⟩
    · intro S hs
      refine ⟨fun _ _ => trivial,connectedEnlarge (hi.2.2.1 S hs)
        (fun e h _ => ⟨trivial,(hi.2.2.2.1 e h).2⟩),?_⟩
      rintro x y hx _ ⟨e,hxy,_,hn⟩
      have hin : ¬ crossing P e := fun h => hn ((memColors _).mpr ⟨e,h,rfl⟩)
      obtain ⟨T,ht,ht'⟩ := Classical.not_not.mp hin
      have htxy : T x ∧ T y := by
        have := pairVertices hxy
        unfold endsIn at ht'
        grind
      exact (uncrossUnique hp hs ht hx htxy.1).symm ▸ htxy.2
    · have hu : rankColors c ≤ n := by
        unfold rankColors maxUpTo
        exact (scanBound _ _ _ _).mpr ⟨Nat.zero_le _,fun j hj _ =>
          Nat.le_of_lt_succ (List.mem_range.mp hj)⟩
      have := (forestPartitionCount hp hf).1
      change n - rankColors c + crossCount c P = P.length
      unfold cost at he
      omega
  · -- For every deletion set, all colors crossing its component
    -- partition must have been deleted.
    apply (bound _).mpr
    refine ⟨Nat.zero_le _,?_⟩
    rintro j _ ⟨I,Q,_,⟨hq,hcomp⟩,hj⟩
    have hle : crossCount c Q ≤ I.length := by
      apply lenSubset (show (colors c (crossing Q)).Nodup from distinctErase _)
      intro i hi
      obtain ⟨e,hx,rfl⟩ := (memColors _).mp hi
      apply Classical.byContradiction
      intro hn
      obtain ⟨S,hs,hu⟩ := hq.2.2.1 e.val.1
      have h : discard c (complete n) I e := ⟨trivial,hn⟩
      exact hx ⟨S,hs,hu,(hcomp S hs).2.2 _ _ hu trivial (edgeAdj h)⟩
    have := (forestPartitionCount hq hf).1
    have hcost := hl Q hq
    unfold cost at hcost
    omega

end Papers.arxiv_2612_35802
