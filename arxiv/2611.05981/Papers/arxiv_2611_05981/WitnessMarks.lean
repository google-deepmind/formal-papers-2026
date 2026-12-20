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

public import Papers.arxiv_2611_05981.WitnessPair
public import Papers.arxiv_2611_05981.WitnessMatrix

/-!
# The information recorded for a proposed witness pair
-/

namespace Papers.arxiv_2611_05981.Witness

public section

noncomputable section

open Finset Real SoftField

open AuxiliaryCore

variable {n k m j q r : ℕ} {U W S R V A L B : Finset (Fin n)} {v w : Fin n}
  {x y : Assignment n} {c : RandomClause n k} {d : FormulaDraw n k j}
  {ε κ N u ξ T ρ : ℝ}

/-- A fixed unforced set U and a forced set S determine W. L retains S and
the active unforced columns. -/
structure Admissible (U S L : Finset (Fin n)) : Prop where
  separate : Disjoint S U
  left : S ⊆ L
  right : L ⊆ U ∪ S

/-- Counts for variables outside W and for the rows and columns of the matrix. -/
abbrev Record (W S L : Finset (Fin n)) := (↥(Wᶜ) → ℕ) × Degrees (↥S) (↥L)

/-- The variable outside W is forced by this occurrence. -/
@[expose] def externally (x : Assignment n) (W : Finset (Fin n))
    (c : RandomClause n k) (i : ↥(Wᶜ)) := Forces (drawClause c) x i.val

/-- One directed edge of the proposed matrix. -/
@[expose] def link (x : Assignment n) (W S L : Finset (Fin n)) (c : RandomClause n k)
    (i : ↥S × ↥L) := Edge x W i.1.val i.2.val c

instance (x : Assignment n) (W : Finset (Fin n)) (c : RandomClause n k) :
    DecidablePred (externally x W c) := fun _ ↦ by unfold externally; infer_instance

instance (x : Assignment n) (W S L : Finset (Fin n)) (c : RandomClause n k) :
    DecidablePred (link x W S L c) := fun _ ↦ by unfold link; infer_instance

/-- Add the two kinds of marks. At most one summand is nonzero. -/
@[expose] def record (x : Assignment n) (W S L : Finset (Fin n)) (c : RandomClause n k) :
    Record W S L :=
  ((∑ i, if externally x W c i then tick i else 0),
    ∑ i, if link x W S L c i then endpoints i else 0)

theorem force_unique (hf : Forces (drawClause c) x v) (hg : Forces (drawClause c) x w) :
    v = w := Finset.singleton_inj.mp (hf.symm.trans hg)

theorem link_unique {i j : ↥S × ↥L} (hi : link x W S L c i) (hj : link x W S L c j) :
    i = j := by
  have he := force_unique hi.1 hj.1
  refine Prod.ext (Subtype.ext he) (Subtype.ext (Finset.singleton_inj.mp ?_))
  exact hi.2.symm.trans (by rw [he, hj.2])

theorem external_not_link (hs : S ⊆ W) {i : ↥(Wᶜ)} (hi : externally x W c i)
    (j : ↥S × ↥L) : ¬link x W S L c j := by
  intro hj
  exact mem_compl.mp i.property (by rw [force_unique hi hj.1]; exact hs j.1.property)

theorem record_external (hs : S ⊆ W) {i : ↥(Wᶜ)} (hi : externally x W c i) :
    record x W S L c = (tick i, 0) := by
  rw [record, sum_eq_single_of_mem i (mem_univ _), ite_eq_left hi]
  · exact Prod.ext rfl (sum_eq_zero fun j _ ↦ ite_eq_right (external_not_link hs hi j))
  · exact fun j _ h ↦ ite_eq_right fun hj ↦ h (Subtype.ext (force_unique hj hi))

theorem record_edge (hs : S ⊆ W) {i : ↥S × ↥L} (hi : link x W S L c i) :
    record x W S L c = (0, endpoints i) := by
  refine Prod.ext (sum_eq_zero fun j _ ↦
    ite_eq_right fun hj ↦ external_not_link hs hj i hi) ?_
  change (∑ j, if link x W S L c j then endpoints j else 0) = _
  rw [sum_eq_single_of_mem i (mem_univ _), ite_eq_left hi]
  exact fun j _ h ↦ ite_eq_right fun hj ↦ h (link_unique hj hi)

theorem record_zero (ho : ¬∃ i, externally x W c i) (he : ¬∃ j, link x W S L c j) :
    record x W S L c = 0 :=
  Prod.ext (sum_eq_zero fun i _ ↦ ite_eq_right (not_exists.mp ho i))
    (sum_eq_zero fun j _ ↦ ite_eq_right (not_exists.mp he j))

end

end

end Papers.arxiv_2611_05981.Witness
