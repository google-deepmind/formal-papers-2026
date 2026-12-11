module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jake Brukhman, "An elementary proof of Thomassé's directed path conjecture", arXiv:2612.09406
(v1), https://arxiv.org/abs/2612.09406. Original paper copyright (c) 2026 Jake Brukhman,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2612_09406.Endpoints
public import Papers.arxiv_2612_09406.Setting

/-!
# Auxiliary list and interval counting for Lemma 6.1

These helpers isolate the finite-index bookkeeping used to apply the endpoint window estimate to
the path portions of witnesses in Section 6.
-/

public section

namespace Papers.arxiv_2612_09406

open Finset

theorem local_card_idx_image {V : Type*} [DecidableEq V] (L : List V) (S : Finset V)
    (hS : S ⊆ L.toFinset) :
    (S.image (fun x => L.idxOf x + 1)).card = S.card := by
  rw [Finset.card_image_iff]
  intro x hx y hy hxy
  have hx' : x ∈ L := List.mem_toFinset.mp (hS hx)
  have hxy' : L.idxOf x = L.idxOf y := by
    change L.idxOf x + 1 = L.idxOf y + 1 at hxy
    exact Nat.add_right_cancel hxy
  exact (List.idxOf_inj hx').mp hxy'

theorem local_idxOf_ge_drop {V : Type*} [DecidableEq V] {L : List V} (hL : L.Nodup)
    {j : ℕ} {x : V} (hx : x ∈ L.drop j) : j ≤ L.idxOf x := by
  have hxL : x ∈ L := List.mem_of_mem_drop hx
  by_contra hn
  have hlt : L.idxOf x < j := Nat.lt_of_not_ge hn
  have hxtake : x ∈ L.take j := (List.mem_take_iff_idxOf_lt hxL).2 hlt
  have hdis : (L.take j).Disjoint (L.drop j) := List.disjoint_take_drop hL le_rfl
  exact hdis hxtake hx

theorem local_path_window_bound {V : Type*} [DecidableEq V] (L : List V) (hL : L.Nodup)
    (E Z : Finset V) (dflt : V)
    {lo hi : ℕ} (hlo : 1 ≤ lo) (hE : E ⊆ L.toFinset)
    (hloE : ∀ x ∈ E, lo ≤ L.idxOf x + 1)
    (hhiE : ∀ x ∈ E, L.idxOf x + 1 ≤ hi)
    (hoverlap : ∀ x y, x ∈ E → y ∈ E → L.idxOf y = L.idxOf x + 1 → x ∈ Z) :
    2 * E.card ≤ (hi + 2 - lo) + Z.card := by
  let X : Finset ℕ := E.image (fun x => L.idxOf x + 1)
  have hXcard : X.card = E.card := local_card_idx_image L E hE
  have hXsub : X ⊆ Finset.Icc lo hi := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨x, hx, rfl⟩
    exact Finset.mem_Icc.mpr ⟨hloE x hx, hhiE x hx⟩
  have hwindow := two_mul_card_le_window X hlo (by simpa [X] using hXsub)
  have hOsub : X.filter (fun j => j + 1 ∈ X) ⊆ X := by
    intro j hj
    exact (Finset.mem_filter.mp hj).1
  let f : ℕ → V := fun j => (L[j - 1]?).getD dflt
  have hf_inj : Set.InjOn f (↑(X.filter (fun j => j + 1 ∈ X)) : Set ℕ) := by
    intro j hj k hk heq
    have hjX : j ∈ X := hOsub hj
    have hkX : k ∈ X := hOsub hk
    rcases Finset.mem_image.mp hjX with ⟨x, hx, hJ⟩
    rcases Finset.mem_image.mp hkX with ⟨y, hy, hK⟩
    have hjpos : 1 ≤ j := by
      rw [← hJ]
      omega
    have hkpos : 1 ≤ k := by
      rw [← hK]
      omega
    have hxL : x ∈ L := List.mem_toFinset.mp (hE hx)
    have hyL : y ∈ L := List.mem_toFinset.mp (hE hy)
    have hjlt : j - 1 < L.length := by
      rw [← hJ]
      have := List.idxOf_lt_length_of_mem hxL
      omega
    have hklt : k - 1 < L.length := by
      rw [← hK]
      have := List.idxOf_lt_length_of_mem hyL
      omega
    have heq' : L[j - 1] = L[k - 1] := by
      simpa [f, List.getElem?_eq_getElem hjlt, List.getElem?_eq_getElem hklt] using heq
    have hidx : j - 1 = k - 1 := by
      exact (hL.getElem_inj).mp heq'
    omega
  have hOcard :
      (X.filter (fun j => j + 1 ∈ X)).card =
        ((X.filter (fun j => j + 1 ∈ X)).image f).card := by
    symm
    rw [Finset.card_image_iff]
    exact hf_inj
  have hOfin : (X.filter (fun j => j + 1 ∈ X)).image f ⊆ Z := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
    have hjX : j ∈ X := hOsub hj
    have hnext : j + 1 ∈ X := (Finset.mem_filter.mp hj).2
    rcases Finset.mem_image.mp hjX with ⟨x, hx, hJ⟩
    rcases Finset.mem_image.mp hnext with ⟨y, hy, hK⟩
    have hxL : x ∈ L := List.mem_toFinset.mp (hE hx)
    have hjpos : 1 ≤ j := by
      rw [← hJ]
      omega
    have hjlt : j - 1 < L.length := by
      rw [← hJ]
      have := List.idxOf_lt_length_of_mem hxL
      omega
    have hfx : f j = x := by
      simp only [f, List.getElem?_eq_getElem hjlt, Option.getD_some]
      have hidx : L.idxOf x < L.length := List.idxOf_lt_length_of_mem hxL
      have hsame : L[j - 1] = L[L.idxOf x] := by
        apply (hL.getElem_inj).mpr
        omega
      exact hsame.trans (List.getElem_idxOf hidx)
    rw [hfx]
    apply hoverlap x y hx hy
    omega
  rw [← hXcard]
  calc
    2 * X.card ≤ (hi + 2 - lo) + (X.filter (fun j => j + 1 ∈ X)).card := hwindow
    _ ≤ (hi + 2 - lo) + Z.card := by
      rw [hOcard]
      exact Nat.add_le_add_left (Finset.card_le_card hOfin) _

theorem local_pair_at {V : Type*} {L : List V} {j : ℕ} (hj0 : 1 ≤ j) (hj : j < L.length) :
    [L[j - 1], L[j]] <:+: L := by
  classical
  apply (List.infix_iff_getElem?).2
  refine ⟨j - 1, ?_, ?_⟩
  · simp
    omega
  · intro i hi
    have hi' : i < 2 := by simpa using hi
    have hi0 : i = 0 ∨ i = 1 := by omega
    rcases hi0 with rfl | rfl
    · simp
    · have hEq : 1 + (j - 1) = j := by omega
      simp [hEq]

end Papers.arxiv_2612_09406
