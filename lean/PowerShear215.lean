import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.Ring

/-! A corrected power query, with independent floor and target matrices.
The floor matrix uses the carry between lifts, with no additive section. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.PowerShear
open Polynomial

variable {K R : Type} [CommRing K] [CommRing R]

def row (u η a : K) (i : ℕ) : K[X] := (C u * (C a + C η * X)) ^ i

theorem row_degree (u η a : K) (i : ℕ) : (row u η a i).natDegree ≤ i := by
  have h : (C u * (C a + C η * X)).natDegree ≤ 1 :=
    (natDegree_C_mul_le ..).trans (natDegree_add_le _ _ |>.trans
      (max_le (by simp) ((natDegree_C_mul_le ..).trans natDegree_X_le)))
  simpa only [row,mul_one] using natDegree_pow_le_of_le i h

abbrev scalar : K →+* K[X][X] := C.comp C

def basisImage (d : K) (k l : ℕ) : K[X][X] :=
  (C X) ^ k * (X - C X + C (C d)) ^ l

def floorEntry (d : K) (k l p q : ℕ) : K := ((basisImage d k l).coeff q).coeff p

theorem floor_map (φ : R →+* K) (d : R) (k l p q : ℕ) :
    floorEntry (φ d) k l p q = φ (floorEntry d k l p q) := by
  have h : (basisImage d k l).map (mapRingHom φ) = basisImage (φ d) k l := by
    simp only [basisImage, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add,
      Polynomial.map_sub, map_X, map_C, coe_mapRingHom]
  unfold floorEntry
  rw [← h, coeff_map, coe_mapRingHom, coeff_map]

def moved (u η a b d : K) (i j : ℕ) : K[X][X] :=
  (row u η a i).eval₂ scalar (C X) *
    (row u η b j).eval₂ scalar (X - C X + C (C d))

theorem floor_action (u η a b d : K) {i j N : ℕ} (hi : i < N) (hj : j < N) (p q : ℕ) :
    ((moved u η a b d i j).coeff q).coeff p =
      ∑ k : Fin N, ∑ l : Fin N, (row u η a i).coeff k * (row u η b j).coeff l *
        floorEntry d k l p q := by
  rw [moved, eval₂_eq_sum_range' scalar ((row_degree u η a i).trans_lt hi),
    eval₂_eq_sum_range' scalar ((row_degree u η b j).trans_lt hj),
    ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range, Finset.sum_mul]
  simp only [Finset.mul_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [mul_mul_mul_comm, ← map_mul]
  simp only [scalar, RingHom.comp_apply, coeff_C_mul, floorEntry, basisImage]

/-- The target expansion does not inspect the lifts or the carry. -/
theorem target_action (u η a b c d : K) (hc : c = a + b + η * d) (i j : ℕ) :
    C (row u η a i) * (row u η c j).map C =
    ∑ t : Fin (j+1), C (C (j.choose t : K)) * moved u η a b d (i + t) (j - t) := by
  let A : K[X][X] := C (C u) * (C (C a) + C (C η) * C X)
  let B : K[X][X] := C (C u) * (C (C b) + C (C η) * (X - C X + C (C d)))
  have left : C (row u η a i) = A ^ i := by
    simp only [row,A,map_pow,map_mul,map_add]
  have right : (row u η c j).map C = (A+B)^j := by
    simp only [row,hc,A,B,Polynomial.map_pow,Polynomial.map_mul,Polynomial.map_add,
      map_X, map_C, map_add, map_mul]
    congr 1
    ring
  have e (k l : ℕ) : moved u η a b d k l = A^k * B^l := by
    simp only [moved,row,eval₂_pow,eval₂_mul,eval₂_add,eval₂_C,eval₂_X,
      scalar,RingHom.comp_apply,A,B]
  rw [left,right,add_pow,← Fin.sum_univ_eq_sum_range,Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [e,pow_add,map_natCast,map_natCast]
  ring

theorem coeff_action (u η a b c d : K) (hc : c = a + b + η * d)
    {i j N : ℕ} (h : i+j < N) (p q : ℕ) :
    (row u η a i).coeff p * (row u η c j).coeff q =
      ∑ t : Fin (j+1), (j.choose t : K) *
        ∑ k : Fin N, ∑ l : Fin N, (row u η a (i+t)).coeff k *
          (row u η b (j-t)).coeff l * floorEntry d k l p q := by
  have e := congrArg (fun F : K[X][X] => (F.coeff q).coeff p) (target_action u η a b c d hc i j)
  simp only [finsetSum_coeff, coeff_C_mul, coeff_map, coeff_mul_C] at e
  rw [e]
  refine Finset.sum_congr rfl fun t _ => congrArg _ ?_
  exact floor_action u η a b d (i := i + t) (j := j - t) (by omega) (by omega) p q

end FLT215.PowerShear

#print axioms FLT215.PowerShear.row_degree
#print axioms FLT215.PowerShear.floor_map
#print axioms FLT215.PowerShear.floor_action
#print axioms FLT215.PowerShear.target_action
#print axioms FLT215.PowerShear.coeff_action
