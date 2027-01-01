/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/
module

/- Source paper attribution (adapted work):
Samuil Petkov, Five Squarings for an Extremal Odd Polynomial (30 December 2026).
Manuscript at paper/main.pdf and original Lean proofs in lean/ at
https://github.com/SamPetkov/five-squarings/tree/b007e0d46c197516ddde971f2c13095fcb154434
Manuscript licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
Proofs adapted from the author's Apache-2.0 companion. Changes include
imports, module boundaries, namespace, helper visibility and numerical formatting.
-/

public import Papers.other_five_squarings.Paper46Witness

namespace Papers.other_five_squarings

@[expose] public section

/-!
# Shared origin data for the two simplices

The first column of each table is the optimizer. Columns 1 through 17
are the normalized Lagrange polynomials. The scale is 2^64. The numerical
recipes for both sets of vertex endpoints are verified here.
-/

namespace Paper46Origins

open Polynomial Finset Paper46Simplex Paper46Weights Paper46Bounds Paper46Quintic
open Paper46Rows Paper46Closure Paper46Composition Paper46Factor Paper46Limits Paper46Witness

/-- Lower bounds at scale 2^64 for the optimizer and the seventeen rays. -/
def baseLower : Fin 6 → Fin 18 → ℕ :=
  ![![40593134991862546532365282100, 159210068120865221495847157,
      1039371724543368231909735698, 2741704027512519937421354382,
      5214339341345328381571594202, 8369463755675901286638042970,
      12093453717228880550607294667, 16251859532600148754619340353,
      20694447415359069229136035768, 25260680801798194171392516629,
      29785540332719597352256913512, 34105495191419082554101966898,
      38064416712299818074959674339, 41519222828319112747063233039,
      44345050239313152983911224427, 46439767741606831871636806416,
      47727667767285187470274443212, 48162202794276913081848181683],
    ![335390978913553101312991885612, 1394395203406073539247836037,
      9084041321722005753104031493, 23865407248846468216505527780,
      45120979017008224277165128998, 71874770820416480400265277328,
      102920336829826164447120183460, 136906892350220576497886256190,
      172422686759243371868808601820, 208072830286526531618338961112,
      242545841929645866340238444772, 274664426514746418323801574935,
      303418229962900900219599547290, 327978816408556707219421718739,
      347699421463982646923869900015, 362103819806205314129000589938,
      370869655291357819415509151859, 373811691197147058818996023677],
    ![1259835678118048972184770104745, 5573362701121150703763208156,
      36218658440092776975701226173, 94697843980512784391727433638,
      177800854486643367890126560132, 280736502574733583142405604901,
      397854617876366223586008724177, 523190861441139034799658537847,
      650949148115924303260732152822, 775882981541795909587689079042,
      893544685376619397216142855701, 1000395812904356601357280665339,
      1093795235529074244928762587120, 1171897418612800052454925293373,
      1233499953341031912902765927590, 1277877271810889254894191208178,
      1304629508220610669822904097996, 1313565430008732255185443354041],
    ![2847106841931522100586538222501, 13460161499818241897560020279,
      87210680704853142101720656270, 226719456154677976247911097509,
      422191591859670308245543023119, 659766061698088469707080221841,
      923920563975105759748839148774, 1199322654663916248475800185178,
      1472272509188463181903047602091, 1731602919788385501963173591876,
      1969012073331408922950366964238, 2178922971216830962204729994477,
      2358032407215772558500575030467, 2504722761070296935217759742748,
      2618475795307847893068454299585, 2699373924438430534535355222108,
      2747723975580480069758467246750, 2763804618978748919181299484687],
    ![4317066612722978994515366166361, 21919055556148203273824541433,
      141502673792909541946470944954, 365320722094707101131380643499,
      673626122926215783579228103935, 1039943063793551306775704456049,
      1436336583198652868513420334175, 1837297724848393456585924747484,
      2222257391341371662712155418290, 2576582191661601960012086642921,
      2891292717628470336989229247228, 3161986308537738983771245894470,
      3387468581642717868281905074151, 3568464866034465581931951219558,
      3706599683863612264371679873697, 3803682575497426684516677514211,
      3861255132048176265829806937766, 3880329162689449987245621398288],
    ![4637458413458427017822151435595, 25431633094043427995331691119,
      163444739636207395366938344150, 418401114982222259145604241452,
      762361609581280335833962725594, 1159998734053903989565188193747,
      1576605971655385788146799077444, 1983430913459999423209270336438,
      2360208727849439861615502793437, 2695148735153053442342498353896,
      2983291247836981061768942132158, 3224285327104409900875040887504,
      3420348976153245362610187901195, 3574755417151850447411273849367,
      3690868997909914088739193913131, 3771602879133379331282443566681,
      3819146482201184353608156178015, 3834843748741671984248041200105]]

/-- Upper bounds at scale 2^64 for the optimizer and the seventeen rays. -/
def baseUpper : Fin 6 → Fin 18 → ℕ :=
  ![![40593134991862546532365282134, 159210068120865221495847158,
      1039371724543368231909735699, 2741704027512519937421354384,
      5214339341345328381571594204, 8369463755675901286638042972,
      12093453717228880550607294670, 16251859532600148754619340357,
      20694447415359069229136035772, 25260680801798194171392516634,
      29785540332719597352256913517, 34105495191419082554101966904,
      38064416712299818074959674346, 41519222828319112747063233047,
      44345050239313152983911224435, 46439767741606831871636806424,
      47727667767285187470274443220, 48162202794276913081848181692],
    ![335390978913553101312991885892, 1394395203406073539247836038,
      9084041321722005753104031496, 23865407248846468216505527785,
      45120979017008224277165129005, 71874770820416480400265277339,
      102920336829826164447120183477, 136906892350220576497886256211,
      172422686759243371868808601847, 208072830286526531618338961145,
      242545841929645866340238444810, 274664426514746418323801574978,
      303418229962900900219599547337, 327978816408556707219421718790,
      347699421463982646923869900069, 362103819806205314129000589995,
      370869655291357819415509151916, 373811691197147058818996023737],
    ![1259835678118048972184770105799, 5573362701121150703763208158,
      36218658440092776975701226179, 94697843980512784391727433653,
      177800854486643367890126560160, 280736502574733583142405604944,
      397854617876366223586008724239, 523190861441139034799658537929,
      650949148115924303260732152924, 775882981541795909587689079164,
      893544685376619397216142855841, 1000395812904356601357280665495,
      1093795235529074244928762587291, 1171897418612800052454925293557,
      1233499953341031912902765927784, 1277877271810889254894191208378,
      1304629508220610669822904098201, 1313565430008732255185443354253],
    ![2847106841931522100586538224892, 13460161499818241897560020282,
      87210680704853142101720656284, 226719456154677976247911097544,
      422191591859670308245543023185, 659766061698088469707080221945,
      923920563975105759748839148920, 1199322654663916248475800185368,
      1472272509188463181903047602325, 1731602919788385501963173592152,
      1969012073331408922950366964552, 2178922971216830962204729994825,
      2358032407215772558500575030845, 2504722761070296935217759743150,
      2618475795307847893068454300005, 2699373924438430534535355222542,
      2747723975580480069758467247191, 2763804618978748919181299485143],
    ![4317066612722978994515366170006, 21919055556148203273824541436,
      141502673792909541946470944976, 365320722094707101131380643556,
      673626122926215783579228104042, 1039943063793551306775704456216,
      1436336583198652868513420334406, 1837297724848393456585924747782,
      2222257391341371662712155418651, 2576582191661601960012086643342,
      2891292717628470336989229247701, 3161986308537738983771245894988,
      3387468581642717868281905074707, 3568464866034465581931951220144,
      3706599683863612264371679874306, 3803682575497426684516677514837,
      3861255132048176265829806938402, 3880329162689449987245621398945],
    ![4637458413458427017822151439531, 25431633094043427995331691123,
      163444739636207395366938344175, 418401114982222259145604241519,
      762361609581280335833962725717, 1159998734053903989565188193937,
      1576605971655385788146799077704, 1983430913459999423209270336767,
      2360208727849439861615502793831, 2695148735153053442342498354347,
      2983291247836981061768942132659, 3224285327104409900875040888046,
      3420348976153245362610187901771, 3574755417151850447411273849970,
      3690868997909914088739193913753, 3771602879133379331282443567318,
      3819146482201184353608156178660, 3834843748741671984248041200771]]

private def accumulate (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => accumulate f n + f n

private theorem accumulate_eq (f : ℕ → ℤ) (n : ℕ) :
    accumulate f n = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => rw [accumulate, Fin.sum_univ_zero]
  | succ n ih =>
    rw [accumulate, ih]
    exact (Fin.sum_univ_castSucc (fun j : Fin (n + 1) => f j.val)).symm

private def slopeCenter (A : Fin 6 → Fin 18 → ℕ) (k : Fin 6) : ℤ :=
  200 * intRows A k 0

private def uniformCenter (A : Fin 6 → Fin 18 → ℕ) (k : Fin 6) : ℤ :=
  80000 * intRows A k 0 +
    accumulate (fun n => (q (Fin.ofNat 17 n) : ℤ) * intRows A k (Fin.ofNat 17 n).succ) 17

private theorem uniformCenter_eq (A : Fin 6 → Fin 18 → ℕ) (k : Fin 6) :
    uniformCenter A k = 80000 * intRows A k 0 + ∑ i, (q i : ℤ) * intRows A k i.succ := by
  rw [uniformCenter, accumulate_eq]
  simp only [Fin.ofNat_val_eq_self]

private def recipe (c : Fin 6 → ℤ) (e : Fin 17 → ℤ)
    (B : Fin 6 → Fin 18 → ℕ) (k : Fin 6) : Fin 18 → ℤ :=
  Fin.cons (c k) (fun i => c k - e i * intRows B k i.succ)

private def edgeUnits (i : Fin 17) : ℤ := 800 * (lengths i : ℤ)

private theorem slope_lower_eq (k : Fin 6) (j : Fin 18) :
    intRows slopeLower k j = recipe (slopeCenter baseLower) (fun _ => 9) baseUpper k j := by
  fin_cases k <;> fin_cases j <;> decide +kernel

private theorem slope_upper_eq (k : Fin 6) (j : Fin 18) :
    intRows slopeUpper k j = recipe (slopeCenter baseUpper) (fun _ => 9) baseLower k j := by
  fin_cases k <;> fin_cases j <;> decide +kernel

private theorem uniform_lower_eq (k : Fin 6) (j : Fin 18) :
    intRows uniformLower k j = recipe (uniformCenter baseLower) edgeUnits baseUpper k j := by
  fin_cases k <;> fin_cases j <;> decide +kernel

private theorem uniform_upper_eq (k : Fin 6) (j : Fin 18) :
    intRows uniformUpper k j = recipe (uniformCenter baseUpper) edgeUnits baseLower k j := by
  fin_cases k <;> fin_cases j <;> decide +kernel

noncomputable section

/-- The optimizer followed by the seventeen normalized Lagrange polynomials. -/
def base (x : Fin 17 → ℝ) (h : ℝ[X]) : Fin 18 → ℝ[X] := Fin.cons h (ray x)

/-- Each scaled coordinate of the base family lies between its two table entries. -/
def BaseBounds (x : Fin 17 → ℝ) (h : ℝ[X]) : Prop :=
  ∀ k j, (intRows baseLower k j : ℝ) ≤ 2 ^ 64 * coord (base x h j) k ∧
    2 ^ 64 * coord (base x h j) k ≤ (intRows baseUpper k j : ℝ)

private theorem target_mem {x : Fin 17 → ℝ} {h : ℝ[X]} (hb : BaseBounds x h) (k : Fin 6) :
    (intRows baseLower k 0 : ℝ) ≤ 2 ^ 64 * coord h k ∧
    2 ^ 64 * coord h k ≤ (intRows baseUpper k 0 : ℝ) := by
  simpa only [base, Fin.cons_zero] using hb k 0

private theorem ray_mem {x : Fin 17 → ℝ} {h : ℝ[X]} (hb : BaseBounds x h)
    (k : Fin 6) (i : Fin 17) :
    (intRows baseLower k i.succ : ℝ) ≤ 2 ^ 64 * coord (ray x i) k ∧
    2 ^ 64 * coord (ray x i) k ≤ (intRows baseUpper k i.succ : ℝ) := by
  simpa only [base, Fin.cons_succ] using hb k i.succ

private theorem coord_sub (p r : ℝ[X]) (k : Fin 6) (s d t : ℝ)
    (he : s * d = t * 2 ^ 64) :
    s * coord (p - C d * r) k = s * coord p k - t * (2 ^ 64 * coord r k) := by
  rw [coord, coeff_sub, coeff_C_mul, mul_sub, mul_sub, ← mul_assoc t,
    ← he, coord, coord]
  ring

private theorem vertex_bounds {x : Fin 17 → ℝ} {h : ℝ[X]} (hb : BaseBounds x h)
    (p : ℝ[X]) (d : Fin 17 → ℝ) (s : ℝ) (e : Fin 17 → ℤ)
    (he : ∀ i, s * d i = (e i : ℝ) * 2 ^ 64) (hp : ∀ i, 0 ≤ e i)
    {l u : Fin 6 → ℤ} (k : Fin 6)
    (hc : (l k : ℝ) ≤ s * coord p k ∧ s * coord p k ≤ (u k : ℝ)) (j : Fin 18) :
    (recipe l e baseUpper k j : ℝ) ≤ s * coord (vertices x p d j) k ∧
    s * coord (vertices x p d j) k ≤ (recipe u e baseLower k j : ℝ) := by
  cases j using Fin.cases with
  | zero => simpa only [recipe, vertices, Fin.cons_zero] using hc
  | succ i =>
    simp only [recipe, vertices, Fin.cons_succ, Int.cast_sub, Int.cast_mul,
      coord_sub p (ray x i) k s (d i) (e i) (he i)]
    have hi : (0 : ℝ) ≤ e i := by exact_mod_cast hp i
    exact ⟨sub_le_sub hc.1 (mul_le_mul_of_nonneg_left (ray_mem hb k i).2 hi),
      sub_le_sub hc.2 (mul_le_mul_of_nonneg_left (ray_mem hb k i).1 hi)⟩

theorem slope_bounds {x : Fin 17 → ℝ} {h : ℝ[X]} (hb : BaseBounds x h) (k : Fin 6)
    (j : Fin 18) :
    (intRows slopeLower k j : ℝ) ≤ slopeScale * coord (slopeVertices x h j) k ∧
    slopeScale * coord (slopeVertices x h j) k ≤ (intRows slopeUpper k j : ℝ) := by
  rw [slope_lower_eq, slope_upper_eq]
  refine vertex_bounds hb h (fun _ => 9 / 200) slopeScale (fun _ => 9)
    (fun _ => by norm_num [slopeScale]) (fun _ => by norm_num) k ?_ j
  simp only [slopeCenter, Int.cast_mul, Int.cast_ofNat, slopeScale, mul_assoc]
  have hi : (0 : ℝ) ≤ 200 := by norm_num
  exact ⟨mul_le_mul_of_nonneg_left (target_mem hb k).1 hi,
    mul_le_mul_of_nonneg_left (target_mem hb k).2 hi⟩

private theorem coord_center (x : Fin 17 → ℝ) (h : ℝ[X]) (k : Fin 6) :
    uniformScale * coord (h + offset x radius) k =
      80000 * (2 ^ 64 * coord h k) +
        ∑ i, (q i : ℝ) * (2 ^ 64 * coord (ray x i) k) := by
  simp only [coord, coeff_add, mul_add, offset, finsetSum_coeff, coeff_C_mul, Finset.mul_sum]
  refine congrArg₂ (fun a b : ℝ => a + b) ?_ ?_
  · rw [uniformScale, mul_assoc]
  · refine sum_congr rfl fun i _ => ?_
    rw [uniformScale, radius]
    ring

private theorem center_bounds {x : Fin 17 → ℝ} {h : ℝ[X]} (hb : BaseBounds x h)
    (k : Fin 6) :
    (uniformCenter baseLower k : ℝ) ≤ uniformScale * coord (h + offset x radius) k ∧
    uniformScale * coord (h + offset x radius) k ≤ (uniformCenter baseUpper k : ℝ) := by
  simp only [uniformCenter_eq, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_sum,
    Int.cast_natCast, coord_center]
  have hi : (0 : ℝ) ≤ 80000 := by norm_num
  exact ⟨add_le_add (mul_le_mul_of_nonneg_left (target_mem hb k).1 hi)
      (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ray_mem hb k i).1 (Nat.cast_nonneg _)),
    add_le_add (mul_le_mul_of_nonneg_left (target_mem hb k).2 hi)
      (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ray_mem hb k i).2 (Nat.cast_nonneg _))⟩

theorem uniform_bounds {x : Fin 17 → ℝ} {h : ℝ[X]} (hb : BaseBounds x h) (k : Fin 6)
    (j : Fin 18) :
    (intRows uniformLower k j : ℝ) ≤ uniformScale * coord (uniformVertices x h j) k ∧
    uniformScale * coord (uniformVertices x h j) k ≤ (intRows uniformUpper k j : ℝ) := by
  rw [uniform_lower_eq, uniform_upper_eq]
  refine vertex_bounds hb (h + offset x radius) edge uniformScale edgeUnits ?_ ?_ k
    (center_bounds hb k) j
  · intro i
    simp only [edge, uniformScale, edgeUnits, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
    ring
  · intro i
    unfold edgeUnits
    positivity

end
end Paper46Origins

end

end Papers.other_five_squarings
