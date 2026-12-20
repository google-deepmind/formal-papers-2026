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

public import Papers.arxiv_2611_05981.LocalTilt

/-!
# The graph experiment on tuples with two adjacent radii
-/

namespace Papers.arxiv_2611_05981.LocalLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary GraphLaw

open Augmentation

variable {n k l b m d N r : ℕ} {C : ℝ}

/-- The first b coordinates have radius r+1 and the remaining ones radius r. -/
@[expose] def radii (l r b : ℕ) (i : Fin l) : ℕ := if i.val < b then r + 1 else r

/-- Hidden region for the two radii. -/
@[expose] def concealed (F : Instance n k) (r b : ℕ) (J : Fin l → Fin n) :=
  GraphLaw.region F J (radii l r b)

theorem concealed_cons (F : Instance n k) (r b : ℕ) (v : Fin n) (J : Fin l → Fin n) :
    concealed F r (b + 1) (Fin.cons v J) = hidden F (r + 1) v ∪ concealed F r b J := by
  ext i
  simp only [concealed, GraphLaw.mem_region, mem_union, Fin.exists_fin_succ,
    Fin.cons_zero, Fin.cons_succ, radii, Fin.val_zero, Fin.val_succ, Nat.succ_lt_succ_iff,
    Nat.succ_pos, ↓reduceIte]

theorem concealed_append (F : Instance n k) (r : ℕ) (hb : b ≤ l)
    (J : Fin l → Fin n) (I : Fin m → Fin n) :
    concealed F r b (Fin.append J I) =
      GraphLaw.region F I (fun _ ↦ r) ∪ concealed F r b J := by
  ext i
  simp only [concealed, GraphLaw.mem_region, mem_union]
  constructor
  · rintro ⟨a, ha⟩
    cases a using Fin.addCases
    · next a =>
      exact Or.inr ⟨a, by simpa only [Fin.append_left, radii, Fin.val_castAdd] using ha⟩
    · next a =>
      have he : ¬ l + a.val < b := by omega
      refine Or.inl ⟨a, ?_⟩
      simpa only [Fin.append_right, radii, Fin.val_natAdd, ite_eq_right he] using ha
  rintro (⟨a, ha⟩ | ⟨a, ha⟩)
  · refine ⟨Fin.natAdd l a, ?_⟩
    have he : ¬ l + a.val < b := by omega
    simpa only [Fin.append_right, radii, Fin.val_natAdd, ite_eq_right he] using ha
  exact ⟨Fin.castAdd m a, by simpa only [Fin.append_left, radii, Fin.val_castAdd] using ha⟩

theorem concealed_rebuild (v : Fin (n + 1)) (y : FormulaDraw n (d + 1) m)
    (x : Fin N → Ordered n d) (r : ℕ) (hb : b ≤ l) (J : Fin l → Fin n) :
    concealed (rebuild v y x) r (b + 1) (prependRoot v J) =
      insert v ((concealed (bag y) r b (Fin.append J (partners x))).map (skip v)) := by
  rw [prependRoot, concealed_cons, concealed_append _ _ hb]
  exact region_restore v y x J (radii l r b) (fun i ↦ by unfold radii; split <;> omega)

/-- Joint prior and posterior at selected vertices with the entire exterior observed. -/
@[expose] def view (F : Instance n (d + 1)) (r b : ℕ) (I : Fin l → Fin n) (f : Test l) :=
  trial (models F) I (see (concealed F r b I)) f

theorem view_abs (F : Instance n (d + 1)) (r b : ℕ) (I : Fin l → Fin n)
    {f : Test l} (hf : Controls C f) : |view F r b I f| ≤ C :=
  trial_bound _ _ _ hf.pos hf.bound

theorem view_rebuild (v : Fin (n + 1)) (y : FormulaDraw n (d + 1) m)
    (x : Fin N → Ordered n d) (r : ℕ) (hb : b ≤ l) (J : Fin l → Fin n) (f : Test (l + 1)) :
    view (rebuild v y x) r (b + 1) (prependRoot v J) f =
      view (bag y) r b (Fin.append J (partners x)) (pull l (pattern ∘ x) f) := by
  rw [view, concealed_rebuild v y x r hb]
  exact trial_restore (extension v y x) _ J f

/-- The cavity experiment with any ordered tuple, allowing repeated labels. -/
theorem view_pull_abs (F : Instance n (d + 1)) (r b : ℕ)
    (J : Fin l → Fin n) (I : Fin (N * d) → Fin n) (s : Fin N → Signs d)
    {f : Test (l + 1)} (hf : Controls C f) :
    |view F r b (Fin.append J I) (pull l s f)| ≤ C := by
  classical
  let v : Fin (n + 1) := 0
  let S : Finset (Assignment (n + 1)) := univ.filter fun x ↦
    dropBit v x ∈ models F ∧ accepts s (x v) (project I (dropBit v x))
  have he : Extension S (models F) v I s := by
    intro u x
    simp only [S, mem_filter, mem_univ, true_and, drop_insert, insert_root]
  rw [view, ← trial_restore he _ J]
  exact trial_bound _ _ _ hf.pos hf.bound

end

end

end Papers.arxiv_2611_05981.LocalLaw
