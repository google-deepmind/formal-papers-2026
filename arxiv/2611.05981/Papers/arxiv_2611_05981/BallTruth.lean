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

public import Papers.arxiv_2611_05981.BallRead

/-!
# Literal signs and truth values on rooted marked balls

A planted literal agrees with the spin precisely when its truth mark is set. Keeping
the spin therefore permits the conversion to signs on isomorphism classes. In the
ordinary model the recorded marks are the complements of the signs. Erasing the
auxiliary spins gives the observable in the ordinary and fixed-assignment models.
-/

namespace Papers.arxiv_2611_05981.BallLimit

public section

noncomputable section

open Finset GraphLaw Augmentation TreeUpdate PoissonTree

variable {n m d : ℕ} {M : Type}

/-- Assign each literal the variable's spin if marked true, and its opposite otherwise. -/
@[expose] def Shape.withSigns (A : Shape) : Shape :=
  { A with mark := fun j u ↦ if A.mark j u then A.spin u else !A.spin u }

/-- Retain spins and turn truth marks into literal signs. -/
@[expose] def asSigns : Kind → Kind :=
  Quotient.map Shape.withSigns fun A B ⟨e⟩ ↦ ⟨{
    var := e.var
    row := e.row
    root := e.root
    spin := e.spin
    inc := e.inc
    mark := by
      intro j u h
      change (if B.mark (e.row j) (e.var u) then B.spin (e.var u) else !B.spin (e.var u)) =
        if A.mark j u then A.spin u else !A.spin u
      rw [e.mark j u h, e.spin u] }⟩

theorem asSigns_kind (A : Shape) : asSigns (kind A) = kind A.withSigns := rfl

private theorem recode_sign (x : Assignment n) (c : RandomClause n (d + 1)) (u : Fin n)
    (hu : u ∈ c.1.val) :
    (drawClause (recode x c)).sign u = if wrong c u then x u else !x u := by
  have he : x u = (drawClause (recode x c)).sign u ↔ wrong c u = true := by
    have h := recode_truth x c u
    rw [mem_sat, and_iff_right hu] at h
    exact (and_iff_right hu).symm.trans h
  cases hx : x u <;> cases hs : (drawClause (recode x c)).sign u <;>
    cases hw : wrong c u <;> simp_all

/-- In the joint planted model, the spins determine signs from the truth values. -/
theorem read_signed (r : ℕ) (v : Fin n) (F : FormulaDraw n (d + 1) m) (x : Assignment n) :
    asSigns (readBall r v (bag F) x) =
      kind (formulaBall (drawFormula (recode x ∘ F)) x
        (fun j ↦ (drawClause (recode x (F j))).sign) r v) := by
  rw [readBall_bag, asSigns_kind]
  exact kind_eq.mpr ⟨{
    var := .refl _
    row := .refl _
    root := rfl
    spin := fun _ ↦ rfl
    inc := fun _ _ ↦ Iff.rfl
    mark := fun j u hu ↦ recode_sign x (F j.val) u.val hu }⟩

/-- In the ordinary model, discard the auxiliary spins and read the actual signs. -/
theorem read_ordinary (r : ℕ) (v : Fin n) (F : FormulaDraw n (d + 1) m) (x : Assignment n) :
    relabel (fun _ ↦ false) Bool.not (readBall r v (bag F) x) =
      kind (formulaBall (drawFormula F) (off n) (fun j ↦ (drawClause (F j)).sign) r v) := by
  rw [readBall_bag, relabel_kind]
  exact kind_eq.mpr ⟨{
    var := .refl _
    row := .refl _
    root := rfl
    spin := fun _ ↦ rfl
    inc := fun _ _ ↦ Iff.rfl
    mark := fun j u _ ↦ (Bool.not_not ((drawClause (F j.val)).sign u.val)).symm }⟩

/-- For any fixed assignment, the truth marks of the signed draw are independent
of the auxiliary spins. This applies to both the planted and one-true models. -/
theorem read_truth (r : ℕ) (v : Fin n) (F : FormulaDraw n (d + 1) m) (x y : Assignment n) :
    relabel (fun _ ↦ false) id (readBall r v (bag F) y) =
      kind (formulaBall (drawFormula (recode x ∘ F)) (off n)
        (fun j u ↦ decide (u ∈ sat (drawClause (recode x (F j))) x)) r v) := by
  rw [readBall_bag, relabel_kind]
  refine kind_eq.mpr ⟨{
    var := .refl _
    row := .refl _
    root := rfl
    spin := fun _ ↦ rfl
    inc := fun _ _ ↦ Iff.rfl
    mark := ?_ }⟩
  intro j u hu
  change decide (u.val ∈ sat (drawClause (recode x (F j.val))) x) = wrong (F j.val) u.val
  rw [Bool.eq_iff_iff, decide_eq_true_iff, recode_truth]
  exact and_iff_right hu

/-- Reading a tree code commutes with erasing spins and changing each incidence bit. -/
theorem see_relabel (r : ℕ) (x : Node d → Bool) (ω : Sample d M) (f : M → Signs d)
    (q : Bool → Bool) :
    relabel (fun _ ↦ false) q (seeTree r (code r x (mapMarks f ω))) =
      kind (treeBall (fun _ ↦ false) (fun m i ↦ q (flatten d (f m) i)) ω r) := by
  rw [seeTree_code, ← treeBall_map, relabel_kind]
  refine kind_eq.mpr ⟨{
    var := .refl _
    row := .refl _
    root := rfl
    spin := fun _ ↦ rfl
    inc := fun _ _ ↦ Iff.rfl
    mark := ?_ }⟩
  rintro c u ⟨i, hi⟩
  exact (treeBall_mark (fun _ ↦ false) (fun m i ↦ q (flatten d (f m) i)) ω r c u i hi).trans
    (congrArg q (treeBall_mark x (flatten d ∘ f) ω r c u i hi)).symm

/-- Starting from ordinary signs, encode falsifying bits and recover the signed tree. -/
theorem see_ordinary (r : ℕ) (x : Node d → Bool) (ω : Sample d (Fin (d + 1) → Bool)) :
    relabel (fun _ ↦ false) Bool.not (seeTree r
      (code r x (mapMarks (fun a ↦ (flatten d).symm (Bool.not ∘ a)) ω))) =
      kind (treeBall (fun _ ↦ false) id ω r) := by
  rw [see_relabel]
  simp only [Equiv.apply_symm_apply, Function.comp_apply, Bool.not_not]
  rfl

private theorem flatten_positions (s : Finset (Fin (d + 1))) (i : Fin (d + 1)) :
    flatten d ((positions d).symm s) i = decide (i ∈ s) := by
  change flatten d ((flatten d).symm (fun j ↦ decide (j ∈ s))) i = _
  rw [Equiv.apply_symm_apply]

/-- The planted tree with each incidence marked by its truth value. -/
theorem see_planted_truth (r : ℕ) (x : Node d → Bool) (ω : Sample d (PlantedMark d)) :
    relabel (fun _ ↦ false) id (seeTree r
      (code r x (mapMarks (fun m : PlantedMark d ↦ (positions d).symm m.val) ω))) =
      kind (treeBall (fun _ ↦ false) (fun m i ↦ decide (i ∈ m.val)) ω r) := by
  rw [see_relabel]
  simp only [id_eq, flatten_positions]

/-- The one-true tree marks exactly the selected position in each clause. -/
theorem see_one_truth (r : ℕ) (x : Node d → Bool) (ω : Sample d (Fin (d + 1))) :
    relabel (fun _ ↦ false) id (seeTree r
      (code r x (mapMarks (fun i ↦ (positions d).symm {i}) ω))) =
      kind (treeBall (fun _ ↦ false) (fun j i ↦ decide (i = j)) ω r) := by
  rw [see_relabel]
  simp only [id_eq, flatten_positions, mem_singleton]

/-- Sign the tree using the chosen spin at each variable and the sets of true positions. -/
@[expose] def signedTreeBall (x : Node d → Bool) (truth : M → Finset (Fin (d + 1)))
    (ω : Sample d M) (r : ℕ) : Shape :=
  { treeBall x (fun m i ↦ decide (i ∈ truth m)) ω r with
    mark := fun c u ↦ decide (∃ i, scope c.val.1 c.val.2 i = u.val ∧
      signs x c.val.1 c.val.2 (truth ((ω c.val.1).2 c.val.2)) i = true) }

private theorem signed_mark (x : Node d → Bool) (truth : M → Finset (Fin (d + 1)))
    (ω : Sample d M) (r : ℕ) (c : ↥(clauses ω r)) (u : ↥(ball ω r)) (i : Fin (d + 1))
    (h : scope c.val.1 c.val.2 i = u.val) :
    (signedTreeBall x truth ω r).mark c u =
      signs x c.val.1 c.val.2 (truth ((ω c.val.1).2 c.val.2)) i := by
  change decide _ = _
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  constructor
  · rintro ⟨j, hj, hb⟩
    rwa [← scope_injective _ _ (hj.trans h.symm)]
  exact fun hb ↦ ⟨i, h, hb⟩

/-- The joint planted tree recovers the literal signs of Definition 2.3. -/
theorem see_planted (r : ℕ) (x : Node d → Bool) (ω : Sample d (PlantedMark d)) :
    asSigns (seeTree r
      (code r x (mapMarks (fun m : PlantedMark d ↦ (positions d).symm m.val) ω))) =
      kind (signedTreeBall x Subtype.val ω r) := by
  rw [seeTree_code, ← treeBall_map, asSigns_kind]
  refine kind_eq.mpr ⟨{
    var := .refl _
    row := .refl _
    root := rfl
    spin := fun _ ↦ rfl
    inc := fun _ _ ↦ Iff.rfl
    mark := ?_ }⟩
  rintro c u ⟨i, hi⟩
  have he := treeBall_mark x
    (flatten d ∘ fun m : PlantedMark d ↦ (positions d).symm m.val) ω r c u i hi
  refine (signed_mark x Subtype.val ω r c u i hi).trans ?_
  change _ = if (treeBall _ _ _ _).mark _ _ then x u.val else !x u.val
  rw [he, Function.comp_apply, flatten_positions, ← hi]
  generalize ((ω c.val.1).2 c.val.2).val = s
  have hs := signs_spec x c.val.1 c.val.2 s i
  simp only [decide_eq_true_iff]
  split
  · exact (hs.mpr ‹i ∈ s›).symm
  exact Bool.eq_not_iff.mpr (Ne.symm (mt hs.mp ‹i ∉ s›))

end

end

end Papers.arxiv_2611_05981.BallLimit
