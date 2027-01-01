/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.HeineShephard.Effective.RepresentedSearch
public import Papers.HeineShephard.VolumePolynomial.MainQuadraticCharacterization

namespace Papers.HeineShephard

section EffectiveElimination

/-! Uniform rational list algorithms for Fourier--Motzkin elimination.

The elimination coordinate is an ordinary natural-number input. In particular,
the number of vertices and barycentric variables is not fixed or bounded,
even when the ambient dimension is fixed.
The geometric identification with the typed halfspace algorithm is proved
separately, so these computability proofs need no convex-geometric imports.
-/

@[expose] public section
open scoped BigOperators

namespace MixedVolume.EffectiveElimination
open Represented Represented.Primitive

/-- Rational coefficient list and upper bound for a linear inequality. -/
abbrev Inequality := List ℚ × ℚ

/-- Coefficient of variable j, with zero padding for shorter rows. -/
def coefficient (p : Inequality) (j : ℕ) : ℚ := p.1.getD j 0

/-- Keep the first j coefficients and the original right-hand side. -/
def tail (j : ℕ) (p : Inequality) : Inequality := (p.1.take j,p.2)

/-- Combine a lower and upper inequality to eliminate the variable at position j. -/
def combine (j : ℕ) (l u : Inequality) : Inequality :=
  ((List.range j).map (fun i => coefficient u j * coefficient l i -
    coefficient l j * coefficient u i),
    coefficient u j * l.2 - coefficient l j * u.2)

/-- One Fourier–Motzkin elimination step on a finite system of rational inequalities. -/
def eliminate (j : ℕ) (S : List Inequality) : List Inequality :=
  ((S.filter fun p => coefficient p j = 0).map (tail j)) ++
    (S.filter fun p => coefficient p j < 0).flatMap (fun l =>
      (S.filter fun p => 0 < coefficient p j).map (combine j l))

/-- Eliminate the final block of variables from last to first. -/
def eliminateSuffix (n : ℕ) : ℕ → List Inequality → List Inequality
  | 0,S => S
  | m+1,S => eliminateSuffix n m (eliminate (n+m) S)

/-- Negate the coefficients and right-hand side to encode the opposite inequality. -/
def negative (p : Inequality) : Inequality := (p.1.map (fun q => -q),-p.2)

/-- Encode one equality as two opposite weak inequalities. -/
def equality (a : List ℚ) (b : ℚ) : List Inequality := [(a,b),negative (a,b)]

/-- Linear constraints expressing a point as a convex combination of the listed vertices. -/
def barycentricSystem (n : ℕ) (L : List (Fin n → ℚ)) : List Inequality :=
  (List.range L.length).map (fun j =>
    ((List.range (n+L.length)).map (fun i => if i=n+j then -1 else 0),0)) ++
  equality ((List.range (n+L.length)).map (fun i => if i<n then 0 else 1)) 1 ++
  (List.ofFn fun i : Fin n =>
    equality ((List.ofFn fun k : Fin n => if k=i then 1 else 0) ++
      L.map (fun v => -v i)) 0).flatten

/-- Halfspace representation after elimination of the barycentric variables. -/
def hullHalfspaces (n : ℕ) (L : List (Fin n → ℚ)) : List Inequality :=
  eliminateSuffix n L.length (barycentricSystem n L)

theorem coefficient_primitive :
    Primitive (fun p : Inequality × ℕ => coefficient p.1 p.2) :=
  list_getD 0 (fst.comp fst) snd

theorem tail_primitive : Primitive (fun p : ℕ × Inequality => tail p.1 p.2) :=
  (list_take (fst.comp snd) fst).pair (snd.comp snd)

theorem combine_primitive :
    Primitive (fun p : ℕ × (Inequality × Inequality) => combine p.1 p.2.1 p.2.2) := by
  have hj : Primitive (fun p : ℕ × (Inequality × Inequality) => p.1) := fst
  have hl : Primitive (fun p : ℕ × (Inequality × Inequality) => p.2.1) := fst.comp snd
  have hu : Primitive (fun p : ℕ × (Inequality × Inequality) => p.2.2) := snd.comp snd
  have hlj := coefficient_primitive.comp (hl.pair hj)
  have huj := coefficient_primitive.comp (hu.pair hj)
  apply pair
  · apply list_map (g := fun p : (ℕ × (Inequality × Inequality)) × ℕ =>
      coefficient p.1.2.2 p.1.1 * coefficient p.1.2.1 p.2 -
        coefficient p.1.2.1 p.1.1 * coefficient p.1.2.2 p.2) (list_range hj)
    exact ((huj.comp fst).mul
      (coefficient_primitive.comp ((hl.comp fst).pair snd))).sub
      ((hlj.comp fst).mul
        (coefficient_primitive.comp ((hu.comp fst).pair snd)))
  · exact (huj.mul (snd.comp hl)).sub (hlj.mul (snd.comp hu))

theorem eliminate_primitive :
    Primitive (fun p : ℕ × List Inequality => eliminate p.1 p.2) := by
  let H : (ℕ × List Inequality) × Inequality → ℚ :=
    fun p => coefficient p.2 p.1.1
  have hH : Primitive H := coefficient_primitive.comp (snd.pair (fst.comp fst))
  have hz : Primitive (fun p : ℕ × List Inequality =>
      p.2.filter (fun q => coefficient q p.1=0)) :=
    list_filter snd (PrimitivePred.eq hH (const 0))
  have hn : Primitive (fun p : ℕ × List Inequality =>
      p.2.filter (fun q => coefficient q p.1<0)) :=
    list_filter snd (PrimitivePred.lt hH (const 0))
  have hp : Primitive (fun p : ℕ × List Inequality =>
      p.2.filter (fun q => 0<coefficient q p.1)) :=
    list_filter snd (PrimitivePred.lt (const 0) hH)
  apply list_append
  · exact list_map hz (tail_primitive.comp ((fst.comp fst).pair snd))
  · apply list_flatMap (g := fun p : (ℕ × List Inequality) × Inequality =>
      (p.1.2.filter (fun q => 0 < coefficient q p.1.1)).map (combine p.1.1 p.2)) hn
    apply list_map (g := fun p : ((ℕ × List Inequality) × Inequality) × Inequality =>
      combine p.1.1.1 p.1.2 p.2) (hp.comp fst)
    exact combine_primitive.comp
      ((fst.comp (fst.comp fst)).pair ((snd.comp fst).pair snd))

private def eliminationStep (n : ℕ) (p : ℕ × List Inequality) : ℕ × List Inequality :=
  (p.1-1,eliminate (n+(p.1-1)) p.2)

private theorem iterate_eliminationStep (n m : ℕ) (S : List Inequality) :
    (eliminationStep n)^[m] (m,S) = (0,eliminateSuffix n m S) := by
  induction m generalizing S with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    simpa only [eliminationStep,Nat.add_sub_cancel,eliminateSuffix] using
      ih (eliminate (n+m) S)

theorem eliminateSuffix_primitive (n : ℕ) :
    Primitive (fun p : ℕ × List Inequality => eliminateSuffix n p.1 p.2) := by
  have hstep : Primitive (eliminationStep n) :=
    (nat_sub fst (const 1)).pair
      (eliminate_primitive.comp
        ((nat_add (const n) (nat_sub fst (const 1))).pair snd))
  have h := nat_rec (f := fun p : ℕ × List Inequality => p.1) fst id
    (hstep.comp (snd.comp snd))
  have hi : Primitive (fun p : ℕ × List Inequality =>
      (eliminationStep n)^[p.1] p) := h.of_eq fun p => by
    induction p.1 with
    | zero => rfl
    | succ k ih => simp only [Function.iterate_succ_apply',ih]
  exact (snd.comp hi).of_eq fun p => congrArg Prod.snd (iterate_eliminationStep n p.1 p.2)

theorem negative_primitive : Primitive negative :=
  (list_map fst (snd.neg)).pair snd.neg

theorem equality_primitive :
    Primitive (fun p : List ℚ × ℚ => equality p.1 p.2) :=
  list_cons id (list_cons negative_primitive (const []))

theorem barycentricSystem_primitive (n : ℕ) : Primitive (barycentricSystem n) := by
  have hlen : Primitive (fun L : List (Fin n → ℚ) => L.length) := list_length id
  have hfirst : Primitive (fun L : List (Fin n → ℚ) =>
      (List.range L.length).map (fun j =>
        ((List.range (n+L.length)).map (fun i => if i=n+j then (-1 : ℚ) else 0),
          (0 : ℚ)))) := by
    apply list_map (g := fun p : List (Fin n → ℚ) × ℕ =>
      ((List.range (n+p.1.length)).map (fun i => if i=n+p.2 then (-1 : ℚ) else 0),
        (0 : ℚ))) (list_range hlen)
    apply pair
    · apply list_map (g := fun p : (List (Fin n → ℚ) × ℕ) × ℕ =>
        if p.2=n+p.1.2 then (-1 : ℚ) else 0)
        (list_range ((nat_add (const n) hlen).comp fst))
      apply Primitive.ite
      · apply ((PrimitivePred.nat_le snd
            ((nat_add (const n) snd).comp fst)).and
          (PrimitivePred.nat_le ((nat_add (const n) snd).comp fst) snd)).of_eq
        intro x
        exact le_antisymm_iff.symm
      · exact const (-1)
      · exact const 0
    · exact const 0
  have hsum : Primitive (fun L : List (Fin n → ℚ) =>
      equality ((List.range (n+L.length)).map (fun i => if i<n then 0 else 1)) 1) := by
    apply equality_primitive.comp (g := fun L : List (Fin n → ℚ) =>
      ((List.range (n+L.length)).map (fun i => if i<n then 0 else 1),1))
    apply pair
    · apply list_map (g := fun p : List (Fin n → ℚ) × ℕ =>
        if p.2<n then (0 : ℚ) else 1) (list_range (nat_add (const n) hlen))
      exact Primitive.ite (PrimitivePred.nat_lt snd (const n)) (const 0) (const 1)
    · exact const 1
  have hcoords : Primitive (fun L : List (Fin n → ℚ) => List.ofFn fun i : Fin n =>
      equality ((List.ofFn fun k : Fin n => if k=i then 1 else 0) ++
        L.map (fun v => -v i)) 0) := by
    apply list_ofFn
    intro i
    apply equality_primitive.comp (g := fun L : List (Fin n → ℚ) =>
      ((List.ofFn fun k : Fin n => if k=i then 1 else 0) ++
        L.map (fun v => -v i),0))
    apply pair
    · apply list_append (const _)
      exact list_map id ((fin_app.comp (snd.pair (const i))).neg)
    · exact const 0
  have hlast := (list_flatMap hcoords snd).of_eq fun _ => List.flatMap_id
  exact (hfirst.list_append hsum).list_append hlast

theorem hullHalfspaces_primitive (n : ℕ) : Primitive (hullHalfspaces n) :=
  (eliminateSuffix_primitive n).comp ((list_length id).pair (barycentricSystem_primitive n))

end MixedVolume.EffectiveElimination

end

end EffectiveElimination

section EliminationCorrectness

/-! Equality of the uniform list program and the geometric halfspace algorithm.
These are equalities of the actual rational lists, including all degenerate,
inconsistent and empty inputs, rather than a restriction to generic polytopes.
-/

@[expose] public section

namespace MixedVolume.EliminationCorrectness
open VolumePolynomials

/-- Encode a rational halfspace as a coefficient list with its upper bound. -/
def pack {n : ℕ} (p : RationalElimination.Inequality n) : EffectiveElimination.Inequality :=
  (List.ofFn p.coefficient,p.bound)

theorem range_map {α : Type} (n : ℕ) (f : ℕ → α) :
    (List.range n).map f = List.ofFn (fun i : Fin n => f i) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

@[simp] theorem coefficient_pack {n : ℕ} (p : RationalElimination.Inequality n) (i : Fin n) :
    EffectiveElimination.coefficient (pack p) i = p.coefficient i := by
  simp [EffectiveElimination.coefficient,pack,List.getD_eq_getElem?_getD,i.isLt]

@[simp] theorem tail_pack {n : ℕ} (p : RationalElimination.Inequality (n + 1)) :
    EffectiveElimination.tail n (pack p) = pack p.tail := by
  apply Prod.ext
  · change (List.ofFn p.coefficient).take n = List.ofFn (fun i : Fin n => p.coefficient i.castSucc)
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.getElem_take, List.getElem_ofFn]
      exact congrArg p.coefficient (Fin.ext rfl)
  · rfl

@[simp] theorem combine_pack {n : ℕ} (l u : RationalElimination.Inequality (n + 1)) :
    EffectiveElimination.combine n (pack l) (pack u) =
      pack (RationalElimination.Inequality.combine l u) := by
  have hlast (p : RationalElimination.Inequality (n+1)) :
      EffectiveElimination.coefficient (pack p) n = p.last :=
    coefficient_pack p (Fin.last n)
  apply Prod.ext
  · change (List.range n).map (fun i =>
      EffectiveElimination.coefficient (pack u) n * EffectiveElimination.coefficient (pack l) i -
      EffectiveElimination.coefficient (pack l) n * EffectiveElimination.coefficient (pack u) i) =
        List.ofFn (fun i : Fin n => u.last * l.coefficient i.castSucc - l.last *
          u.coefficient i.castSucc)
    rw [range_map]
    congr 1
    funext i
    have hli : EffectiveElimination.coefficient (pack l) (i : ℕ) = l.coefficient i.castSucc :=
      coefficient_pack l i.castSucc
    have hui : EffectiveElimination.coefficient (pack u) (i : ℕ) = u.coefficient i.castSucc :=
      coefficient_pack u i.castSucc
    rw [hlast u, hlast l, hli, hui]
  · change EffectiveElimination.coefficient (pack u) n * l.bound -
      EffectiveElimination.coefficient (pack l) n * u.bound = u.last * l.bound - l.last * u.bound
    rw [hlast u, hlast l]

@[simp] theorem negative_pack {n : ℕ} (p : RationalElimination.Inequality n) :
    EffectiveElimination.negative (pack p) = pack (RationalElimination.negative p) := by
  simp [EffectiveElimination.negative,pack,RationalElimination.negative,List.map_ofFn,
    Function.comp_def]

theorem equality_pack {n : ℕ} (a : Fin n → ℚ) (b : ℚ) :
    EffectiveElimination.equality (List.ofFn a) b =
      (RationalElimination.equality a b).map pack := by
  simp [EffectiveElimination.equality, RationalElimination.equality,
    EffectiveElimination.negative, RationalElimination.negative, pack,
    List.map_ofFn, Function.comp_def]

theorem eliminate_pack {n : ℕ} (S : List (RationalElimination.Inequality (n + 1))) :
    EffectiveElimination.eliminate n (S.map pack) = (RationalElimination.eliminate S).map pack := by
  have hlast (p : RationalElimination.Inequality (n+1)) :
      EffectiveElimination.coefficient (pack p) n=p.last := coefficient_pack p (Fin.last n)
  have hz : (S.map pack).filter (fun p => EffectiveElimination.coefficient p n=0) =
      (S.filter (fun p => p.last=0)).map pack := by
    simp only [List.filter_map,Function.comp_def,hlast]
  have hn : (S.map pack).filter (fun p => EffectiveElimination.coefficient p n<0) =
      (S.filter (fun p => p.last<0)).map pack := by
    simp only [List.filter_map,Function.comp_def,hlast]
  have hp : (S.map pack).filter (fun p => 0<EffectiveElimination.coefficient p n) =
      (S.filter (fun p => 0<p.last)).map pack := by
    simp only [List.filter_map,Function.comp_def,hlast]
  simp only [EffectiveElimination.eliminate,hz,hn,hp,RationalElimination.eliminate,
    List.map_append,List.map_map,
    List.map_flatMap,List.flatMap_map,Function.comp_def]
  congr 1
  · congr 1
    exact funext fun p => tail_pack p
  · apply List.flatMap_congr
    intro l hl
    congr 1
    exact funext fun u => combine_pack l u

theorem eliminateSuffix_pack (n m : ℕ) (S : List (RationalElimination.Inequality (n + m))) :
    EffectiveElimination.eliminateSuffix n m (S.map pack) =
      (RationalElimination.eliminateSuffix n m S).map pack := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [EffectiveElimination.eliminateSuffix,eliminate_pack,RationalElimination.eliminateSuffix]
    exact ih (RationalElimination.eliminate S)

theorem ofFn_append {α : Type} {n m : ℕ} (a : Fin n → α) (b : Fin m → α) :
    List.ofFn (Fin.append a b) = List.ofFn a ++ List.ofFn b := by
  rw [List.ofFn_add]
  simp

private theorem nonnegative_coefficients (n m : ℕ) (j : Fin m) :
    (List.range (n+m)).map (fun i => if i=n+j then (-1 : ℚ) else 0) =
      List.ofFn (RationalElimination.nonnegativeConstraint n j).coefficient := by
  rw [range_map]
  congr 1
  funext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · simp only [RationalElimination.nonnegativeConstraint,Fin.append_left]
    have h : (a : ℕ) ≠ n+j := by omega
    simp [h]
  · simp only [RationalElimination.nonnegativeConstraint,Fin.append_right]
    by_cases h : b = j
    · subst b
      simp
    · have hval : (b : ℕ) ≠ (j : ℕ) := fun he => h (Fin.ext he)
      simp [h,hval]

private theorem sum_coefficients (n m : ℕ) :
    (List.range (n+m)).map (fun i => if i<n then (0 : ℚ) else 1) =
      List.ofFn (Fin.append (fun _ : Fin n => (0 : ℚ)) (fun _ : Fin m => 1)) := by
  rw [range_map]
  congr 1
  funext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · simp [a.isLt]
  · simp

theorem barycentricSystem_pack (n : ℕ) (L : List (Fin n → ℚ)) :
    EffectiveElimination.barycentricSystem n L =
      (RationalElimination.barycentricSystem L.get).map pack := by
  have hfirst :
      (List.range L.length).map (fun j =>
        ((List.range (n+L.length)).map (fun i => if i=n+j then (-1 : ℚ) else 0),0)) =
      (List.ofFn (RationalElimination.nonnegativeConstraint n (m := L.length))).map pack := by
    rw [range_map,List.map_ofFn]
    congr 1
    funext j
    exact Prod.ext (nonnegative_coefficients n L.length j) rfl
  have hlast (i : Fin n) :
      EffectiveElimination.equality ((List.ofFn (fun k : Fin n => if k=i then (1 : ℚ) else 0)) ++
        L.map (fun v => -v i)) 0 =
      (RationalElimination.equality (Fin.append (fun k => if k=i then 1 else 0)
        (fun j => -L.get j i)) 0).map pack := by
    rw [←equality_pack,ofFn_append]
    congr 2
    simpa only [List.get_eq_getElem] using (List.ofFn_getElem_eq_map L (fun v => -v i)).symm
  have hcoordinates :
      (List.ofFn (fun i : Fin n =>
        EffectiveElimination.equality
          ((List.ofFn (fun k : Fin n => if k=i then (1 : ℚ) else 0)) ++
            L.map (fun v => -v i)) 0)).flatten =
      ((List.ofFn (fun i : Fin n =>
        RationalElimination.equality
          (Fin.append (fun k => if k=i then 1 else 0)
            (fun j => -L.get j i)) 0)).flatten).map pack := by
    rw [List.map_flatten,List.map_ofFn]
    exact congrArg List.flatten (congrArg List.ofFn (funext hlast))
  simp only [EffectiveElimination.barycentricSystem,RationalElimination.barycentricSystem,
    List.map_append,hfirst,sum_coefficients,equality_pack,hcoordinates]

theorem hullHalfspaces_pack (n : ℕ) (L : List (Fin n → ℚ)) :
    EffectiveElimination.hullHalfspaces n L =
      (RationalElimination.hullHalfspaces L.get).map pack := by
  rw [EffectiveElimination.hullHalfspaces,barycentricSystem_pack,eliminateSuffix_pack,
    RationalElimination.hullHalfspaces]

end MixedVolume.EliminationCorrectness

end

end EliminationCorrectness

section EffectiveGrids

@[expose] public section
open scoped BigOperators

namespace MixedVolume.EffectiveGrids
open Represented Represented.Primitive
open EffectiveElimination

/-- Enumerate tuples by independently choosing an entry from each indexed list. -/
def selections {α : Type} : {n : ℕ} → (Fin n → List α) → List (Fin n → α)
  | 0,_ => [Fin.elim0]
  | _n+1,L => (L 0).flatMap (fun a => (selections (Fin.tail L)).map (Fin.cons a))

theorem fin_cons_primitive {α : Type} [Representation α] (n : ℕ) :
    Primitive (fun p : α × (Fin n → α) => Fin.cons p.1 p.2) := by
  apply fin_function
  intro i
  induction i using Fin.cases with
  | zero => exact fst
  | succ j => exact fin_app.comp (snd.pair (const j))

theorem selections_primitive {α : Type} [Representation α] (n : ℕ) :
    Primitive (@selections α n) := by
  induction n with
  | zero => exact const _
  | succ n ih =>
    have ht : Primitive (fun L : Fin (n+1) → List α => Fin.tail L) :=
      fin_function fun i => fin_app.comp (id.pair (const i.succ))
    apply list_flatMap (g := fun p : (Fin (n+1) → List α) × α =>
      (selections (Fin.tail p.1)).map (Fin.cons p.2))
      (fin_app.comp (id.pair (const 0)))
    apply list_map (g := fun p : ((Fin (n+1) → List α) × α) × (Fin n → α) =>
      Fin.cons p.1.2 p.2) ((ih.comp ht).comp fst)
    exact (fin_cons_primitive n).comp ((snd.comp fst).pair snd)

/-- One-dimensional rational mesh of step 1/(k+1) between −R and R. -/
def coordinateGrid (R k : ℕ) : List ℚ :=
  (List.range (2*R*(k+1)+1)).map (fun j : ℕ =>
    ((j : ℚ)-(R : ℚ)*((k : ℚ)+1))/((k : ℚ)+1))

/-- All d-dimensional vertices of the rational mesh. -/
def vertexGrid (d R k : ℕ) : List (Fin d → ℚ) :=
  selections (fun _ : Fin d => coordinateGrid R k)

/-- Lists of grid vertices containing the origin for the candidate convex hulls. -/
def candidates (d R k : ℕ) : List (List (Fin d → ℚ)) :=
  (vertexGrid d R k).sublists.filter (fun L => 0 ∈ L)

/-- Tuples of n independently chosen candidate vertex lists. -/
def candidateTuples (n d R k : ℕ) : List (Fin n → List (Fin d → ℚ)) :=
  selections (fun _ : Fin n => candidates d R k)

/-- Indices of the mesh boxes in the enlarged bounding cube. -/
def indexList (d R k : ℕ) : List (Fin d → ℕ) :=
  selections (fun _ : Fin d => List.range (2*(R+1)*(k+1)))

/-- Corner minimizing the linear form for the outer test or maximizing it for the inner test. -/
def corner (d : ℕ) (outer : Bool) (p : Inequality) (R k : ℕ)
    (v : Fin d → ℕ) : Fin d → ℚ :=
  fun i => (((v i : ℚ)-((R+1)*(k+1) : ℕ)) +
    if (if outer then coefficient p i ≤ 0 else 0 ≤ coefficient p i)
      then 1 else 0) / ((k : ℚ)+1)

/-- Linear form of an inequality evaluated on a rational point. -/
def value (d : ℕ) (p : Inequality) (x : Fin d → ℚ) : ℚ :=
  ∑ i : Fin d, coefficient p i * x i

/-- Every inequality holds at its selected extremal corner of the mesh box. -/
def Test (d : ℕ) (outer : Bool) (S : List Inequality) (R k : ℕ)
    (v : Fin d → ℕ) : Prop :=
  ∀ p ∈ S, value d p (corner d outer p R k v) ≤ p.2

instance (d : ℕ) (outer : Bool) (S : List Inequality) (R k : ℕ) (v : Fin d → ℕ) :
    Decidable (Test d outer S R k v) := inferInstanceAs (Decidable (∀ p ∈ S, _))

/-- Total volume of boxes passing the indicated inner or outer test. -/
def boxVolume (d : ℕ) (outer : Bool) (S : List Inequality) (R k : ℕ) : ℚ :=
  (((indexList d R k).filter (fun v => Test d outer S R k v)).length : ℚ) /
    ((k : ℚ)+1)^d

theorem coordinateGrid_primitive (R : ℕ) : Primitive (coordinateGrid R) := by
  unfold coordinateGrid
  apply list_map (g := fun p : ℕ × ℕ =>
    ((p.2 : ℚ)-(R : ℚ)*((p.1 : ℚ)+1))/((p.1 : ℚ)+1))
    (list_range (nat_add (nat_mul (const (2*R)) (nat_add id (const 1))) (const 1)))
  exact (snd.nat.sub ((const (R : ℚ)).mul ((fst.nat).add (const 1)))).div
    (fst.nat.add (const 1))

theorem vertexGrid_primitive (d R : ℕ) : Primitive (vertexGrid d R) :=
  (selections_primitive d).comp (fin_function (fun _ => coordinateGrid_primitive R))

theorem vector_zero_primitive (d : ℕ) :
    PrimitivePred (fun v : Fin d → ℚ => v=0) := by
  have h : PrimitivePred (fun v : Fin d → ℚ =>
      ∀ q ∈ List.ofFn v, q=0) :=
    PrimitivePred.forall_mem
      (PrimitivePred.eq snd (const 0)) (list_ofFn fun i => fin_app.comp (id.pair (const i)))
  apply h.of_eq
  intro v
  constructor
  · intro hv
    funext i
    exact hv (v i) (List.mem_ofFn.mpr ⟨i,rfl⟩)
  · rintro rfl q hq
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
    rfl

theorem candidates_primitive (d R : ℕ) : Primitive (candidates d R) := by
  apply list_filter (p := fun p : ℕ × List (Fin d → ℚ) => 0 ∈ p.2)
    ((vertexGrid_primitive d R).list_sublists)
  have h : PrimitivePred (fun p : ℕ × List (Fin d → ℚ) =>
      ¬∀ v ∈ p.2, ¬v=0) := (PrimitivePred.forall_mem
    ((vector_zero_primitive d).comp snd).not snd).not
  classical
  exact h.of_eq fun p => by simp

theorem candidateTuples_primitive (n d R : ℕ) : Primitive (candidateTuples n d R) :=
  (selections_primitive n).comp (fin_function fun _ => candidates_primitive d R)

theorem indexList_primitive (d : ℕ) :
    Primitive (fun p : ℕ × ℕ => indexList d p.1 p.2) :=
  (selections_primitive d).comp (fin_function fun _ =>
    list_range (nat_mul (nat_mul (const 2) (nat_add fst (const 1)))
      (nat_add snd (const 1))))

theorem value_primitive (d : ℕ) :
    Primitive (fun p : Inequality × (Fin d → ℚ) => value d p.1 p.2) := by
  unfold value
  apply finite_sum
  intro i
  exact (coefficient_primitive.comp (fst.pair (const i.val))).mul
    (fin_app.comp (snd.pair (const i)))

theorem corner_primitive (d : ℕ) (outer : Bool) :
    Primitive (fun p : Inequality × (ℕ × (ℕ × (Fin d → ℕ))) =>
      corner d outer p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have hR : Primitive (fun p : Inequality × (ℕ × (ℕ × (Fin d → ℕ))) => p.2.1) :=
    fst.comp snd
  have hk : Primitive (fun p : Inequality × (ℕ × (ℕ × (Fin d → ℕ))) => p.2.2.1) :=
    fst.comp (snd.comp snd)
  have hv : Primitive (fun p : Inequality × (ℕ × (ℕ × (Fin d → ℕ))) => p.2.2.2) :=
    snd.comp (snd.comp snd)
  apply fin_function
  intro i
  have hc : Primitive (fun p : Inequality × (ℕ × (ℕ × (Fin d → ℕ))) =>
      coefficient p.1 i) := coefficient_primitive.comp (fst.pair (const i.val))
  have hsign : PrimitivePred (fun p : Inequality × (ℕ × (ℕ × (Fin d → ℕ))) =>
      if outer then coefficient p.1 i ≤ 0 else 0 ≤ coefficient p.1 i) := by
    cases outer
    · exact PrimitivePred.le (const 0) hc
    · exact PrimitivePred.le hc (const 0)
  exact (((fin_app.comp (hv.pair (const i))).nat.sub
    ((nat_mul (nat_add hR (const 1)) (nat_add hk (const 1))).nat)).add
      (Primitive.ite hsign (const 1) (const 0))).div (hk.nat.add (const 1))

theorem test_primitive (d : ℕ) (outer : Bool) :
    PrimitivePred (fun p : (List Inequality × (ℕ × ℕ)) × (Fin d → ℕ) =>
      Test d outer p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  apply PrimitivePred.forall_mem
    (p := fun p : ((List Inequality × (ℕ × ℕ)) × (Fin d → ℕ)) × Inequality =>
      value d p.2 (corner d outer p.2 p.1.1.2.1 p.1.1.2.2 p.1.2) ≤ p.2.2)
    (f := fun p => p.1.1)
  · apply PrimitivePred.le _ (snd.comp snd)
    apply (value_primitive d).comp
      (g := fun p : ((List Inequality × (ℕ × ℕ)) × (Fin d → ℕ)) × Inequality =>
        (p.2,corner d outer p.2 p.1.1.2.1 p.1.1.2.2 p.1.2))
    apply pair snd
    apply (corner_primitive d outer).comp
      (g := fun p : ((List Inequality × (ℕ × ℕ)) × (Fin d → ℕ)) × Inequality =>
        (p.2,(p.1.1.2.1,(p.1.1.2.2,p.1.2))))
    exact snd.pair
      ((fst.comp (snd.comp (fst.comp fst))).pair
        ((snd.comp (snd.comp (fst.comp fst))).pair (snd.comp fst)))
  · exact fst.comp fst

theorem boxVolume_primitive (d : ℕ) (outer : Bool) :
    Primitive (fun p : List Inequality × (ℕ × ℕ) => boxVolume d outer p.1 p.2.1 p.2.2) := by
  apply div
  · apply nat
    apply list_length
    apply list_filter
      (p := fun p : (List Inequality × (ℕ × ℕ)) × (Fin d → ℕ) =>
        Test d outer p.1.1 p.1.2.1 p.1.2.2 p.2)
      ((indexList_primitive d).comp snd)
    exact test_primitive d outer
  · exact ((snd.comp snd).nat.add (const 1)).pow d

end MixedVolume.EffectiveGrids

end

end EffectiveGrids

section GridCorrectness

@[expose] public section
open scoped BigOperators

namespace MixedVolume.GridCorrectness
open VolumePolynomials EliminationCorrectness

theorem selections_eq {α : Type} {n : ℕ} (L : Fin n → List α) :
    EffectiveGrids.selections L = RationalHulls.selections L := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [EffectiveGrids.selections,RationalHulls.selections,ih]

theorem nodup_selections {α : Type} {n : ℕ} (L : Fin n → List α)
    (hL : ∀ i, (L i).Nodup) : (EffectiveGrids.selections L).Nodup := by
  induction n with
  | zero => simp [EffectiveGrids.selections]
  | succ n ih =>
    apply List.nodup_flatMap.mpr
    constructor
    · intro a ha
      apply (ih (Fin.tail L) (fun i => hL i.succ)).map
      intro f g hfg
      funext i
      exact congrFun hfg i.succ
    · apply (hL 0).imp
      intro a b hab x hx hy
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hx
      obtain ⟨g,hg,hfg⟩ := List.mem_map.mp hy
      exact hab (congrFun hfg 0).symm

theorem coordinateGrid_eq (R k : ℕ) :
    EffectiveGrids.coordinateGrid R k = RationalHulls.coordinateGrid R k := by
  rw [EffectiveGrids.coordinateGrid,range_map]
  simp only [RationalHulls.coordinateGrid]

theorem candidateTuples_eq (n d R k : ℕ) :
    EffectiveGrids.candidateTuples n d R k = RationalHulls.candidateTuples n d R k := by
  simp only [EffectiveGrids.candidateTuples,EffectiveGrids.candidates,
    EffectiveGrids.vertexGrid,selections_eq,coordinateGrid_eq,
    RationalHulls.candidateTuples,RationalHulls.candidates,RationalHulls.vertexGrid]

/-- Translate a box index to integer coordinates relative to the grid origin. -/
def integerIndex {d : ℕ} (R k : ℕ) (v : Fin d → ℕ) : Fin d → ℤ :=
  fun i => (v i : ℤ)-((R+1)*(k+1) : ℕ)

theorem integerIndex_injective (d R k : ℕ) :
    Function.Injective (integerIndex (d := d) R k) := by
  intro a b h
  funext i
  have hi := congrFun h i
  dsimp [integerIndex] at hi
  have he : (a i : ℤ) = (b i : ℤ) := sub_left_inj.mp hi
  exact_mod_cast he

theorem integerIndex_cast {d : ℕ} (R k : ℕ) (v : Fin d → ℕ) (i : Fin d) :
    (integerIndex R k v i : ℚ) = (v i : ℚ)-((R+1)*(k+1) : ℕ) := by
  simp [integerIndex]

theorem indexList_nodup (d R k : ℕ) : (EffectiveGrids.indexList d R k).Nodup :=
  nodup_selections _ (fun _ => List.nodup_range)

theorem mem_indexList_iff {d R k : ℕ} (v : Fin d → ℕ) :
    v ∈ EffectiveGrids.indexList d R k ↔ ∀ i, v i<2*(R+1)*(k+1) := by
  rw [EffectiveGrids.indexList,selections_eq,RationalHulls.mem_selections]
  simp

theorem integerIndex_grid {d R k : ℕ} (v : Fin d → ℕ)
    (hv : v ∈ EffectiveGrids.indexList d R k) :
    integerIndex R k v ∈ RationalElimination.gridIndices d R k := by
  rw [RationalElimination.gridIndices,Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Ico]
  have hi := (mem_indexList_iff v).mp hv i
  have hi' : (v i : ℤ)<2*((R : ℤ)+1)*((k : ℤ)+1) := by exact_mod_cast hi
  have hn : (0 : ℤ)≤v i := Int.natCast_nonneg _
  simp only [integerIndex,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  constructor <;> nlinarith

theorem exists_integerIndex {d R k : ℕ} (ν : Fin d → ℤ)
    (hν : ν ∈ RationalElimination.gridIndices d R k) :
    ∃ v ∈ EffectiveGrids.indexList d R k, integerIndex R k v=ν := by
  rw [RationalElimination.gridIndices,Fintype.mem_piFinset] at hν
  let v : Fin d → ℕ := fun i => (ν i + ((R+1)*(k+1) : ℕ)).toNat
  have hn (i : Fin d) : (0 : ℤ)≤ν i+((R+1)*(k+1) : ℕ) := by
    have hi := (Finset.mem_Ico.mp (hν i)).1
    push_cast
    nlinarith
  have he (i : Fin d) : (v i : ℤ)=ν i+((R+1)*(k+1) : ℕ) := Int.toNat_of_nonneg (hn i)
  refine ⟨v,(mem_indexList_iff v).mpr ?_,?_⟩
  · intro i
    have hi := (Finset.mem_Ico.mp (hν i)).2
    have h : (v i : ℤ)<(2*(R+1)*(k+1) : ℕ) := by
      rw [he]
      push_cast
      nlinarith
    exact_mod_cast h
  · funext i
    simp only [integerIndex,he,add_sub_cancel_right]

theorem value_pack {d : ℕ} (p : RationalElimination.Inequality d) (x : Fin d → ℚ) :
    EffectiveGrids.value d (pack p) x=p.rationalValue x := by
  simp only [EffectiveGrids.value,coefficient_pack,RationalElimination.Inequality.rationalValue]

theorem corner_pack {d : ℕ} (outer : Bool) (p : RationalElimination.Inequality d)
    (R k : ℕ) (v : Fin d → ℕ) :
    EffectiveGrids.corner d outer (pack p) R k v =
      if outer then p.lowerCorner k (integerIndex R k v)
      else p.upperCorner k (integerIndex R k v) := by
  cases outer <;> funext i
  · simp only [EffectiveGrids.corner,Bool.false_eq_true,ite_false,coefficient_pack,
      RationalElimination.Inequality.upperCorner,integerIndex_cast]
    split_ifs <;> simp
  · simp only [EffectiveGrids.corner,ite_true,coefficient_pack,
      RationalElimination.Inequality.lowerCorner,RationalElimination.Inequality.upperCorner,
      RationalElimination.negative,neg_nonneg,integerIndex_cast]
    split_ifs <;> simp

theorem test_pack {d : ℕ} (outer : Bool) (S : List (RationalElimination.Inequality d))
    (R k : ℕ) (v : Fin d → ℕ) :
    EffectiveGrids.Test d outer (S.map pack) R k v ↔
      if outer then RationalElimination.outerTest S k (integerIndex R k v)
      else RationalElimination.innerTest S k (integerIndex R k v) := by
  have hbound (p : RationalElimination.Inequality d) : (pack p).2 = p.bound := rfl
  cases outer <;>
    simp only [EffectiveGrids.Test,List.mem_map,forall_exists_index,and_imp,
      forall_apply_eq_imp_iff₂,corner_pack,Bool.false_eq_true,ite_false,ite_true,value_pack,
      hbound,RationalElimination.innerTest,RationalElimination.outerTest]

theorem boxVolume_pack {d : ℕ} (outer : Bool) (S : List (RationalElimination.Inequality d))
    (R k : ℕ) :
    EffectiveGrids.boxVolume d outer (S.map pack) R k =
      if outer then RationalElimination.upperVolume S R k
      else RationalElimination.lowerVolume S R k := by
  let P : (Fin d → ℕ) → Prop := fun v => EffectiveGrids.Test d outer (S.map pack) R k v
  let Q : (Fin d → ℤ) → Prop := fun ν =>
    if outer then RationalElimination.outerTest S k ν else RationalElimination.innerTest S k ν
  have hP (v) : P v ↔ Q (integerIndex R k v) := test_pack outer S R k v
  let A := (EffectiveGrids.indexList d R k).filter P
  let B := (RationalElimination.gridIndices d R k).filter Q
  have hcard : A.toFinset.card = B.card := by
    apply Finset.card_bij (fun v _ => integerIndex R k v)
    · intro v hv
      have hv' : v∈EffectiveGrids.indexList d R k ∧ P v := by simpa [A] using hv
      exact Finset.mem_filter.mpr ⟨integerIndex_grid v hv'.1,(hP v).mp hv'.2⟩
    · intro a ha b hb h
      exact integerIndex_injective d R k h
    · intro ν hν
      obtain ⟨hνg,hνq⟩ := Finset.mem_filter.mp hν
      obtain ⟨v,hv,he⟩ := exists_integerIndex ν hνg
      refine ⟨v,?_,he⟩
      have hp : P v := (hP v).mpr (by rwa [he])
      simpa [A] using And.intro hv hp
  have hnodup : A.Nodup := (indexList_nodup d R k).filter _
  rw [List.toFinset_card_of_nodup hnodup] at hcard
  cases outer <;>
    simp only [EffectiveGrids.boxVolume,RationalElimination.upperVolume,
      RationalElimination.lowerVolume,RationalElimination.innerIndices,
      RationalElimination.outerIndices,ite_true,Bool.false_eq_true,ite_false] <;>
    exact congrArg (fun a : ℕ => (a : ℚ)/((k : ℚ)+1)^d) hcard

end MixedVolume.GridCorrectness

end

end GridCorrectness

end Papers.HeineShephard
