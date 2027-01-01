/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "A Calculator for Twin-Prime Bounds". Copyright (c) 2026 Brian Mingus.
DOI 10.83249/0a6k-8r10, https://zenodo.org/records/25637759
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The source is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: Selected results were formalized in Lean 4 and reorganized into modules
under Papers.twin_prime_sieve_bounds. The companion proofs were adapted from
https://github.com/mingusb/twin-primes-palomar and https://github.com/mingusb/twin-primes.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Packing a modulus into three factors

Logarithms turn a product of factors into a list of real exponents.
An admissible list can be distributed over three groups under the stated
capacity inequalities. Permutation counts equal factors with multiplicity.
These are deterministic inequalities used by the sieve, with all margins
and input bounds explicit. No distribution theorem for primes is assumed.
-/


namespace Papers.twin_prime_sieve_bounds

@[expose] public section

namespace Calculator.Switching
noncomputable section

variable {L V W : List ℝ} {a b c s t u z r e h k : ℝ}

/-- An exponent list, read left to right. At every entry its double,
plus the sum of earlier entries, fits within the physical cap. -/
def Squares : List ℝ → ℝ → Prop
  | [], a => 0 ≤ a
  | s :: L, a => 0 ≤ s ∧ 2 * s ≤ a ∧ Squares L (a - s)

theorem Squares.weaken (g : Squares L a) (h : a ≤ b) : Squares L b := by
  induction L generalizing a b with
  | nil => exact le_trans g h
  | cons s L ih =>
    rw [Squares] at g ⊢
    exact ⟨g.1,g.2.1.trans h,ih g.2.2 (by linarith)⟩

/-- Every occurrence is used once. Enough even if two entries have
identical sizes. Products are represented by sums of their logarithms. -/
def Packed (L : List ℝ) (a b c : ℝ) :=
  ∃ A B C : List ℝ, L.Perm (A ++ B ++ C) ∧ A.sum ≤ a ∧ B.sum ≤ b ∧ C.sum ≤ c

theorem empty (f : 0 ≤ a) (g : 0 ≤ b) (i : 0 ≤ c) : Packed [] a b c :=
  ⟨[],[],[],.rfl,f,g,i⟩

theorem Packed.cap (d : Packed L a b c) (f : a ≤ t) (g : b ≤ u) (i : c ≤ z) : Packed L t u z := by
  obtain ⟨A,B,C,p,q,r,w⟩ := d
  exact ⟨A,B,C,p,q.trans f,r.trans g,w.trans i⟩

theorem Packed.left (v : Packed L (a - s) b c) : Packed (s::L) a b c := by
  obtain ⟨A,B,C,p,q,r,w⟩ := v
  exact ⟨s::A,B,C,p.cons _, by rw [List.sum_cons];linarith,r,w⟩

theorem Packed.middle (v : Packed L a (b - s) c) : Packed (s::L) a b c := by
  obtain ⟨A,B,C,p,q,r,w⟩ := v
  refine ⟨A,s::B,C,?_,q,by rw [List.sum_cons];linarith,w⟩
  exact (p.cons _).trans (List.perm_middle.symm.append_right _)

theorem Packed.right (v : Packed L a b (c - s)) : Packed (s::L) a b c := by
  obtain ⟨A,B,C,p,q,r,w⟩ := v
  exact ⟨A,B,s::C,(p.cons _).trans List.perm_middle.symm,q,r,by rw [List.sum_cons];linarith⟩

theorem fill (v : Squares L (a + c)) (f : 0 ≤ a) (g : 0 ≤ b) (i : 0 ≤ c) : Packed L a b c := by
  induction L generalizing a c with
  | nil => exact empty f g i
  | cons s L ih =>
    rw [Squares] at v
    by_cases y : s ≤ a
    · apply Packed.left
      exact ih (v.2.2.weaken (by linarith)) (by linarith) i
    · apply Packed.right
      exact ih (v.2.2.weaken (by linarith)) f (by linarith [v.2.1])

theorem fillAB (v : Squares L (a + b)) (f : 0 ≤ a) (g : 0 ≤ b) : Packed L a b 0 := by
  obtain ⟨A,B,C,p,q,r,w⟩ := fill v f (show 0 ≤ (0 : ℝ) from le_rfl) g
  refine ⟨A ++ B,C,[],?_,?_,w,le_rfl⟩
  · simpa using p
  · rw [List.sum_append]; linarith

theorem selected (perm : L.Perm (V ++ W)) (q : Squares W (a + c)) (t : V.sum ≤ b)
    (f : 0 ≤ a) (i : 0 ≤ c) : Packed L a b c := by
  obtain ⟨A,B,C,p,y,w,r⟩ := fill q f (show 0 ≤ (0 : ℝ) from le_rfl) i
  refine ⟨A ++ B,V,C,?_,by rw [List.sum_append]; linarith,t,r⟩
  apply perm.trans
  have m := p.append_left V
  rw [← List.append_assoc] at m
  exact m.trans (List.perm_append_comm.append_right C)

end
end Calculator.Switching

namespace Calculator.Switching
noncomputable section

variable {L V W : List ℝ} {a b c s t u z r e h k : ℝ}

/-! The delayed branch of Wei's packing argument. The variable b is
the remaining exponent in the middle group. A failed slot transfers
just the missing amount from the third capacity, once. -/

/-- Existence of a small slot transfer yielding a valid packing. -/
def Flex (L : List ℝ) (a b c t : ℝ) :=
  ∃ x : ℝ, 0 ≤ x ∧ x ≤ t ∧ x ≤ c ∧ Packed L a (b + x) (c - x)

theorem flexible (h : 0 ≤ t) (v : Squares L (a + b + c)) (small : ∀ x ∈ L, x ≤ t)
    (fa : 0 ≤ a) (fb : 0 ≤ b) (fc : 0 ≤ c) : Flex L a b c t := by
  induction L generalizing a b c with
  | nil => exact ⟨0,le_rfl,h,fc,empty fa (by linarith) (by linarith)⟩
  | cons s L ih =>
    rw [Squares] at v
    have k : s ≤ t := small s (by simp)
    have j : ∀ x ∈ L, x ≤ t := fun x y => small x (List.mem_cons_of_mem s y)
    by_cases r : s ≤ a
    · obtain ⟨x,d,e,f,z⟩ := ih (a:=a - s) (b:=b) (c:=c)
        (v.2.2.weaken (by linarith)) j (by linarith) fb fc
      exact ⟨x,d,e,f,z.left⟩
    by_cases i : s ≤ b
    · obtain ⟨x,d,e,f,z⟩ := ih (a:=a) (b:=b - s) (c:=c)
        (v.2.2.weaken (by linarith)) j fa (by linarith) fc
      refine ⟨x,d,e,f,Packed.middle ?_⟩
      exact z.cap le_rfl (by linarith) le_rfl
    by_cases y : s ≤ c
    · obtain ⟨x,d,e,f,z⟩ := ih (a:=a) (b:=b) (c:=c - s)
        (v.2.2.weaken (by linarith)) j fa fb (by linarith)
      refine ⟨x,d,e,by linarith [v.1],Packed.right ?_⟩
      exact z.cap le_rfl le_rfl (by linarith)
    · have f : s - b ≤ c := by linarith [v.2.1]
      refine ⟨s - b,by linarith,by linarith,f,Packed.middle ?_⟩
      exact fill (v.2.2.weaken (by linarith)) fa (by linarith) (by linarith)

/-- A short fixed prefix goes into groups one and three before the
flexible algorithm starts. Only this prefix needs extra square guards. -/
theorem head_start (h : 0 ≤ t) (v : Squares (V ++ W) (a + b + c))
    (early : Squares V (a + c)) (small : ∀ x ∈ W, x ≤ t)
    (fa : 0 ≤ a) (fb : 0 ≤ b) (fc : 0 ≤ c) : Flex (V ++ W) a b c t := by
  induction V generalizing a c with
  | nil => exact flexible h v small fa fb fc
  | cons s L ih =>
    rw [List.cons_append,Squares] at v
    rw [Squares] at early
    rw [List.cons_append]
    by_cases r : s ≤ a
    · obtain ⟨x,d,e,f,z⟩ := ih (a:=a - s) (c:=c)
        (v.2.2.weaken (by linarith)) (early.2.2.weaken (by linarith)) (by linarith) fc
      exact ⟨x,d,e,f,z.left⟩
    · obtain ⟨x,d,e,f,z⟩ := ih (a:=a) (c:=c - s)
        (v.2.2.weaken (by linarith)) (early.2.2.weaken (by linarith)) fa (by linarith [early.2.1])
      refine ⟨x,d,e,by linarith [early.1],Packed.right ?_⟩
      exact z.cap le_rfl le_rfl (by linarith)

theorem delayed (h : 0 ≤ t) (v : Squares (s::(V ++ W)) (a + b + c))
    (first : s ≤ b) (early : Squares V (a + c)) (small : ∀ x ∈ W, x ≤ t)
    (fa : 0 ≤ a) (fc : 0 ≤ c) : Flex (s::(V ++ W)) a b c t := by
  rw [Squares] at v
  obtain ⟨x,d,e,f,z⟩ := head_start (b:=b - s) h (v.2.2.weaken (by linarith)) early small
    fa (by linarith) fc
  refine ⟨x,d,e,f,Packed.middle ?_⟩
  exact z.cap le_rfl (by linarith) le_rfl


end
end Calculator.Switching

namespace Calculator.Switching
noncomputable section

variable {L V W : List ℝ} {a b c s t u z r e h k : ℝ}

/-! All quantities are logarithms to base X. Capacities below leave
room for the small - prime factor and a subsequent dyadic subdivision. -/

/-- Admissible `(u, z)` parameter box for medium-scale switching. -/
def Medium (u z : ℝ) := 0 < z ∧ z ≤ 1 / 100000 ∧ 2 * z ≤ u ∧ u ≤ 1 / 3 + z / 2

/-- Wei-style packing feasibility predicate after attaching a small prime. -/
def CanUse (L : List ℝ) (u ε : ℝ) :=
  ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ Packed L a b c ∧
     a ≤ u - ε ∧ 2 * u + b + 2 * c ≤ 1 - 15 * ε ∧ 2 * u + 5 * b + 2 * c ≤ 2 - 40 * ε

/-- Base packing feasibility predicate prior to attaching `r`. -/
def Fits (L : List ℝ) (u z : ℝ) :=
  ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ Packed L a b c ∧
     a ≤ u - z ∧ 2 * u + b + 2 * c ≤ 1 - 2 * z ∧ 2 * u + 5 * b + 2 * c ≤ 2 - 2 * z

theorem attach (v : Fits L u z) (f : 0 ≤ r) (g : r ≤ z / 2) :
    CanUse (r::L) u (z / 40) := by
  obtain ⟨a,b,c,p,q,w,slots,i,j,k⟩ := v
  refine ⟨a,b,c + r,p,q,by linarith,Packed.right ?_,by linarith,by linarith,by linarith⟩
  exact slots.cap le_rfl le_rfl (by linarith)

/-- Wei's two monomial inequalities, allowing either boundary. -/
theorem main_case (m : Medium u z) (lo : 2 * e - 1 ≤ b) (hi : 3 * b ≤ 2 - 2 * e)
    (cap : u - z + b + c ≤ e - 2 * z) (p : 0 ≤ b) (q : 0 ≤ c)
    (v : Packed L (u - z) b c) : Fits L u z := by
  obtain ⟨x,y,d,f⟩ := m
  exact ⟨_,_,_,by linarith,p,q,v,le_rfl,by linarith,by linarith⟩

theorem repair (m : Medium u z) (d : 1 / 2 ≤ e) (h : e ≤ 5 / 8)
    (hi : 3 * b ≤ 2 - 2 * e) (short : e - 2 * z - (u - z) ≤ b)
    (full : Squares L (e - 2 * z)) : Fits L u z := by
  obtain ⟨x,y,g,f⟩ := m
  have p : 0 ≤ u - z := by linarith
  have q : 0 ≤ e - 2 * z - (u - z) := by linarith
  have v := fillAB (full.weaken (show e - 2 * z ≤ u - z + (e - 2 * z - (u - z)) by linarith)) p q
  exact ⟨_,_,_,p,q,le_rfl,v,le_rfl,by linarith,by linarith⟩

theorem fixed_branch (m : Medium u z) (d : 1 / 2 ≤ e) (h : e ≤ 5 / 8)
    (lo : 2 * e - 1 ≤ b) (hi : 3 * b ≤ 2 - 2 * e) (full : Squares L (e - 2 * z))
    (perm : L.Perm (V ++ W)) (size : V.sum ≤ b) (other : Squares W (e - 2 * z - b)) :
    Fits L u z := by
  by_cases r : e - 2 * z - (u - z) ≤ b
  · exact repair m d h hi r full
  let c := e - 2 * z - (u - z) - b
  have qc : 0 ≤ c := by unfold c; linarith
  have qa : 0 ≤ u - z := by linarith [m.1,m.2.2.1]
  apply main_case (e:=e) (c:=c) (b:=b) m lo hi (by unfold c; linarith) (by linarith) qc
  exact selected perm (other.weaken (by unfold c; linarith)) size qa qc

theorem delayed_branch (m : Medium u z) (d : 1 / 2 ≤ e) (ht : 0 ≤ t) (h : 8 * e + 3 * t ≤ 5)
    (full : Squares (s::(V ++ W)) (e - 2 * z)) (first : s ≤ 2 * e - 1)
    (prefixFit : Squares V (1 - e - 2 * z)) (tailSmall : ∀ i ∈ W, i ≤ t) :
    Fits (s::(V ++ W)) u z := by
  let b := 2 * e - 1
  have hi : 3 * (b + t) ≤ 2 - 2 * e := by unfold b; linarith
  by_cases r : e - 2 * z - (u - z) ≤ b
  · exact repair m d (by linarith) (by linarith : 3 * b ≤ 2 - 2 * e) r full
  let c := e - 2 * z - (u - z) - b
  have qc : 0 ≤ c := by unfold c; linarith
  have qa : 0 ≤ u - z := by linarith [m.1,m.2.2.1]
  obtain ⟨x,i,j,l,v⟩ := delayed (a:=u - z) (b:=b) (c:=c) ht
    (full.weaken (by unfold c;linarith)) first (prefixFit.weaken (by unfold c b;linarith))
    tailSmall qa qc
  exact main_case (e:=e) m (by unfold b; linarith) (by linarith)
    (by unfold c;linarith) (by unfold b;linarith) (by linarith) v


/-- A fixed group of size 1/5 leaves two positive exponents to distribute. -/
theorem fixed_branch_witness : Fits [1 / 5, 3 / 20, 1 / 10] (1 / 4) (1 / 100000) := by
  refine fixed_branch (e := 4 / 7) (b := 1 / 5) (V := [1 / 5]) (W := [3 / 20, 1 / 10])
    ?_ ?_ ?_ ?_ ?_ ?_ .rfl ?_ ?_ <;> norm_num [Medium, Squares]

/-- The delayed branch uses a positive first slot, a nonempty prefix and a two-entry tail. -/
theorem delayed_branch_witness :
    Fits [1 / 10, 1 / 5, 1 / 10, 1 / 20] (1 / 4) (1 / 100000) := by
  refine delayed_branch (e := 9 / 16) (t := 1 / 10) (s := 1 / 10)
    (V := [1 / 5]) (W := [1 / 10, 1 / 20]) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [Medium, Squares, or_imp, forall_and]

/-- Attach a positive factor at the permitted endpoint `r = z / 2`. -/
theorem attach_witness :
    CanUse [1 / 200000, 1 / 10, 1 / 5, 1 / 10, 1 / 20] (1 / 4) (1 / 100000 / 40) :=
  attach delayed_branch_witness (by norm_num) (by norm_num)

end
end Calculator.Switching

end

end Papers.twin_prime_sieve_bounds
