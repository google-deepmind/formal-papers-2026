module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.CavityWeight
public import Papers.arxiv_2611_05981.PinUniform

/-!
# Restoring the root and counting extensions of each pin value
-/

namespace Papers.arxiv_2611_05981.Ordinary

public section

noncomputable section

open Finset Real Pinning TreeUpdate

variable {n N d u : ℕ} {S : Finset (Assignment (n + 1))} {T : Finset (Assignment n)}
  {v : Fin (n + 1)} {I : Fin (N * d) → Fin n} {s : Fin N → Signs d}
  {q : Fin N → Fin d → ℝ}

/-- Extend the cavity assignment by the indicated root bit. -/
@[expose] def insertBit (v : Fin (n + 1)) (b : Bool) (x : Assignment n) : Assignment (n + 1) :=
  Fin.insertNthEquiv (fun _ ↦ Bool) v (b, x)

/-- Delete the root coordinate, preserving the order of all other coordinates. -/
@[expose] def dropBit (v : Fin (n + 1)) (x : Assignment (n + 1)) : Assignment n :=
  x ∘ v.succAbove

theorem insert_drop (v : Fin (n + 1)) (x : Assignment (n + 1)) :
    insertBit v (x v) (dropBit v x) = x :=
  (Fin.insertNthEquiv (fun _ ↦ Bool) v).apply_symm_apply x

theorem insert_root (v : Fin (n + 1)) (b : Bool) (x : Assignment n) :
    insertBit v b x v = b := Fin.insertNth_apply_same (α := fun _ ↦ Bool) v b x

theorem drop_insert (v : Fin (n + 1)) (b : Bool) (x : Assignment n) :
    dropBit v (insertBit v b x) = x :=
  funext fun i ↦ Fin.insertNth_apply_succAbove (α := fun _ ↦ Bool) v b x i

/-- Description of all extensions by one root and its incident clauses. -/
@[expose] def Extension (S : Finset (Assignment (n + 1))) (T : Finset (Assignment n))
    (v : Fin (n + 1)) (I : Fin (N * d) → Fin n) (s : Fin N → Signs d) : Prop :=
  ∀ b x, insertBit v b x ∈ S ↔ x ∈ T ∧ accepts s b (project I x)

open scoped Classical in
theorem Extension.count (he : Extension S T v I s) (J : Fin u → Fin n) (a : Assignment u)
    (b : Bool) :
    (S.filter (fun x ↦ project (v.succAbove ∘ J) x = a ∧ bit v x = b)).card =
      (T.filter (fun x ↦ project J x = a ∧ accepts s b (project I x))).card := by
  refine card_bij' (fun x _ ↦ dropBit v x) (fun y _ ↦ insertBit v b y) ?_ ?_ ?_
    (fun x _ ↦ drop_insert v b x)
  · intro x hx
    obtain ⟨hx, ha, hb⟩ := mem_filter.mp hx
    have ht := (he b (dropBit v x)).mp (by rw [← hb]; exact (insert_drop v x).symm ▸ hx)
    exact mem_filter.mpr ⟨ht.1, ha, ht.2⟩
  · intro x hx
    obtain ⟨hx, ha, hb⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨(he b x).mpr ⟨hx, hb⟩, ?_, insert_root _ _ _⟩
    change project J (dropBit v (insertBit v b x)) = a
    rw [drop_insert, ha]
  · intro x hx
    rw [← (mem_filter.mp hx).2.2]
    exact insert_drop v x

theorem Extension.cavity (he : Extension S T v I s) (hS : S.Nonempty) (hT : T.Nonempty)
    (J : Fin u → Fin n) :
    Cavity (uniformSet S) (uniformSet T) (S.card / (T.card : ℝ)) (bit v)
      (project (v.succAbove ∘ J)) (project J) I s := by
  classical
  intro a b
  rw [uniform_pr hS, uniform_pr hT, div_mul_div_comm, mul_comm (S.card : ℝ),
    mul_div_mul_right _ _ (by exact_mod_cast (card_pos.mpr hS).ne' : (S.card : ℝ) ≠ 0)]
  congr 2
  convert! he.count J a b using 2 <;> congr 1

theorem Extension.transfer (he : Extension S T v I s) (hS : S.Nonempty) (hT : T.Nonempty)
    (J : Fin u → Fin n) (hq : ∀ j i, q j i ∈ Set.Icc (0 : ℝ) 1) :
    normalizer q s * E (uniformSet S) (fun x ↦
      hd (marg (pin (uniformSet S) (project (v.succAbove ∘ J)) x) v) (posterior q s)) ≤
      8 * E (uniformSet T) (fun x ↦
        2 * defect I (pin (uniformSet T) (project J) x) +
        weightGap (children (pin (uniformSet T) (project J) x) I) q s) :=
  finite_transfer (he.cavity hS hT J) (by positivity) hq

end

end

end Papers.arxiv_2611_05981.Ordinary
