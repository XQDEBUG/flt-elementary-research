import QueryRetained215
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sum
import Mathlib.Algebra.Field.GeomSum

/-! Geometric bounds independent of the row cutoff. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.PowerShear
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical

def geometric (d x : ℝ) : ℝ := d * Real.log ((1 - Real.exp (d⁻¹ * Real.log x))⁻¹)

theorem geometric_bound {d x : ℝ} (hd : 0 ≤ d) (hx : 0 < x) (h : x < 1) (m : ℕ) :
    soft d (fun i : Idx m => logBot (x ^ i.val)) ≤ ↑(geometric d x) := by
  rcases hd.eq_or_lt with hz | hp
  · subst d
    rw [soft_zero, geometric, zero_mul, WithBot.coe_zero]
    refine Finset.sup_le fun i _ => ?_
    rw [logBot_of_ne_zero (pow_pos hx _).ne', ← WithBot.coe_zero, WithBot.coe_le_coe]
    exact Real.log_nonpos (pow_pos hx _).le (pow_le_one₀ hx.le h.le)
  let r := Real.exp (d⁻¹ * Real.log x)
  have hr : r < 1 := Real.exp_lt_one_iff.mpr
    (mul_neg_of_pos_of_neg (inv_pos.mpr hp) (Real.log_neg hx h))
  rw [← scaleBot_le_scaleBot (inv_pos.mpr hp), ← expBot_le_expBot, expBot_soft hp.ne',
    geometric, scaleBot_coe, inv_mul_cancel_left₀ hp.ne', expBot_coe,
    Real.exp_log (inv_pos.mpr (sub_pos.mpr hr))]
  have term (i : Idx m) : expBot (scaleBot d⁻¹ (logBot (x ^ i.val))) = r ^ i.val := by
    rw [logBot_of_ne_zero (pow_pos hx _).ne', scaleBot_coe, expBot_coe, Real.log_pow]
    unfold r
    rw [← Real.exp_nat_mul, mul_left_comm]
  simp_rw [term]
  rw [Fin.sum_univ_eq_sum_range, ← one_div, le_div_iff₀ (sub_pos.mpr hr), geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg (Real.exp_pos _).le _)

variable {K R S E : Type} [Field K] [CommRing R] {v : AbsoluteValue K ℝ}
  {W : Finset S → ℝ} [Finite E]

open Polynomial in
theorem row_map (φ : R →+* K) (u : K) (η l : R) (i j : ℕ) :
    (row u (φ η) (φ l) i).coeff j = u ^ i * φ ((row 1 η l i).coeff j) := by
  rw [← Polynomial.coeff_map, row, mul_pow, ← map_pow, coeff_C_mul]
  simp only [row, map_one, one_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_mul,
    map_C, map_X]

/-- Separate the row index at b from the floor polynomial at a before
applying the sum law. The floor dimension can increase with m. -/
theorem query_bound (P : Price W v) (a b : S) (φ : R →+* K) (hφ : ∀ r, v (φ r) ≤ 1)
    {u : K} (hu : 0 < v u) (hs : v u < 1) (η : R) (l : E → R) (e : E) (m : ℕ) :
    P.val (layout a b E m) (query u (φ η) (φ ∘ l) m e) ≤ ↑(geometric (W {a,b}) (v u)) := by
  let N := layout a b E m
  have ht : ({a,b} : Finset S).Nonempty := by simp
  have hn : N.supp ⊆ ({a,b} : Finset S) :=
    (Layout.supp_prod _ _).trans (Set.union_subset
      ((Layout.supp_atom _ _).trans (by simp)) ((Layout.supp_atom _ _).trans (by simp)))
  let T (i : Idx m) (x : Slot E m) : K := if x.1 = i then 1 else 0
  let A (i : Idx m) (x : Slot E m) : K :=
    if x.2.1 = e then φ ((row 1 η (l e) i.val).coeff x.2.2) else 0
  let U (i : Idx m) := u ^ i.val • (T i * A i)
  have sum : query u (φ η) (φ ∘ l) m e = ∑ i, U i := by
    funext x
    rw [Finset.sum_apply, Fintype.sum_eq_single x.1]
    · by_cases he : x.2.1 = e <;> simp [query, U, T, A, he, row_map]
    · intro i hi
      simp [U, T, Ne.symm hi]
  rw [sum]
  refine (P.val_sum_le_soft ht hn U).trans ((soft_mono (P.width_nonneg _ ht) ?_).trans
    (geometric_bound (P.width_nonneg _ ht) hu hs m))
  intro i
  have hp : N.Pure (T i * A i) := by
    apply Layout.Pure.mul
    · apply Layout.At.pure (s := b)
      intro x y hxy
      unfold T
      rw [hxy.1 rfl]
    · apply Layout.At.pure (s := a)
      intro x y hxy
      unfold A
      rw [hxy.2 rfl]
  have hi : ∀ x, v ((T i * A i) x) ≤ 1 := by
    intro x
    by_cases hx : x.1 = i <;> by_cases he : x.2.1 = e <;> simp [T,A,hx,he,hφ]
  unfold U
  rw [P.val_smul, map_pow]
  exact (add_le_add le_rfl (P.val_pure_le_zero hp hi)).trans_eq (add_zero _)

end FLT215.PowerShear

#print axioms FLT215.PowerShear.geometric_bound
#print axioms FLT215.PowerShear.row_map
#print axioms FLT215.PowerShear.query_bound
