import GaussScalar215
import WindowFamily215

/-! Clear a negative upper weight in the field. Formal units of valuation
zero are excluded from the list of generators used for the labels. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.Tables.GridFinite
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith
open Entry MvPolynomial
open scoped Classical

variable {A : Type} [Field A] {r : ℕ} {v : AbsoluteValue A ℝ}
  {P : PlanePrice v} {w : Fin r → ℝ}

def symbol (A : Type) [Field A] {r : ℕ} (j : Fin r) : RatField A r :=
  algebraMap (Poly A r) (RatField A r) (X j)

theorem symbol_ne (j : Fin r) : symbol A j ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (X_ne_zero j)

namespace Window
variable (B : Window r) (formal : Bool)

def guard (A : Type) [Field A] (w : Fin r → ℝ) : RatField A r :=
  if formal ∧ w B.e < 0 then (symbol A B.e)⁻¹ else 1

def rowFactor (A : Type) [Field A] (w : Fin r → ℝ) := symbol A B.u / B.guard formal A w
def baseFactor (A : Type) [Field A] (w : Fin r → ℝ) := B.guard formal A w * symbol A B.v
def topFactor (A : Type) [Field A] (w : Fin r → ℝ) :=
  B.guard formal A w * (if formal then symbol A B.e else 1)

def entry (w : Fin r → ℝ) (x D top base : A) : RatField A r :=
  B.guard formal A w * constants A r x + B.topFactor formal A w * constants A r D * constants A r top +
    B.baseFactor formal A w * constants A r base

theorem guard_ne : B.guard formal A w ≠ 0 := by
  unfold guard
  split
  · exact inv_ne_zero (symbol_ne _)
  · exact one_ne_zero

theorem corrected_row (w : Fin r → ℝ) (x D top base : A) (n : ℕ) :
    algebraMap (Poly A r) (RatField A r) (B.routed formal x D top base n) =
      (B.rowFactor formal A w * B.entry formal w x D top base)^n := by
  have hg := B.guard_ne (A := A) (w := w) formal
  have h (t : RatField A r) : B.rowFactor formal A w * (B.guard formal A w * t) =
      symbol A B.u * t := by rw [rowFactor,← mul_assoc,div_mul_cancel₀ _ hg]
  unfold entry topFactor baseFactor
  simp only [mul_assoc,← mul_add,h]
  cases formal <;> simp [routed,row,symbol,constants] <;> ring

structure Strict (w : Fin r → ℝ) : Prop where
  u : 0 < w B.u
  v : 0 < w B.v
  ue : formal → 0 < w B.u + w B.e
  e : formal → w B.e ≠ 0

namespace Strict
variable {B formal} (h : B.Strict formal w)

include h in
theorem positive : 0 < w B.u - (if formal then max (-w B.e) 0 else 0) := by
  split
  · rename_i hf
    exact sub_pos.mpr (max_lt (by linarith only [h.ue hf]) h.u)
  · simpa using h.u

end Strict

variable [IsAlgClosed A] (Q : RationalPrice P w) (hv : v.IsNontrivial)

include hv in
theorem guard_abs : Q.av (B.guard formal A w) =
    Real.exp (-(if formal then max (-w B.e) 0 else 0)) := by
  have he : Q.av (symbol A B.e) = Real.exp (-w B.e) := Q.variable_abs hv _
  unfold guard
  by_cases hf : formal = true
  · by_cases h : w B.e < 0
    · simp [hf,h,map_inv₀,he,Real.exp_neg,max_eq_left (neg_nonneg.mpr h.le)]
    · simp [hf,h,max_eq_right (neg_nonpos.mpr (le_of_not_gt h))]
  · simp [hf]

include hv in
theorem row_abs : Q.av (B.rowFactor formal A w) =
    Real.exp (-(w B.u - (if formal then max (-w B.e) 0 else 0))) := by
  have hu : Q.av (symbol A B.u) = Real.exp (-w B.u) := Q.variable_abs hv _
  rw [rowFactor,map_div₀,hu,B.guard_abs formal Q hv,← Real.exp_sub,neg_sub_neg,neg_sub]

def LabelFactor (Q : RationalPrice P w) (z : RatField A r) : Prop := Q.av z < 1 ∨ z = 1

include hv in
theorem factors (h : B.Strict formal w) :
    0 < Q.av (B.rowFactor formal A w) ∧ Q.av (B.rowFactor formal A w) < 1 ∧
    LabelFactor Q (B.guard formal A w) ∧ Q.av (B.baseFactor formal A w) < 1 ∧
    LabelFactor Q (B.topFactor formal A w) := by
  have hb : Q.av (symbol A B.v) < 1 := (Q.variable_abs hv B.v).trans_lt
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos h.v))
  have hg : LabelFactor Q (B.guard formal A w) := by
    unfold guard
    split
    · rename_i e
      apply Or.inl
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ ((Real.one_lt_exp_iff.mpr (neg_pos.mpr e.2)).trans_eq
        (Q.variable_abs hv B.e).symm)
    · exact Or.inr rfl
  have hg' : Q.av (B.guard formal A w) ≤ 1 := hg.elim (fun e => e.le) (fun e => by rw [e,map_one])
  rw [B.row_abs formal Q hv]
  refine ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (neg_neg_of_pos h.positive),hg,?_,?_⟩
  · rw [baseFactor,map_mul]
    exact (mul_le_of_le_one_left (Q.av.nonneg _) hg').trans_lt hb
  · unfold topFactor guard
    by_cases hf : formal = true
    · rcases (h.e hf).lt_or_gt with he | he
      · apply Or.inr
        simp only [hf,he,and_self,ite_true]
        exact inv_mul_cancel₀ (symbol_ne (A := A) B.e)
      · simp only [hf,not_lt.mpr he.le,and_false,ite_false,ite_true,one_mul]
        exact Or.inl ((Q.variable_abs hv B.e).trans_lt (Real.exp_lt_one_iff.mpr (neg_neg_of_pos he)))
    · exact Or.inr (by simp [hf])

include hv in
theorem entry_integral (h : B.Strict formal w) {x D top base : A}
    (hx : IsIntegral ℤ x) (hD : IsIntegral ℤ D) (ht : IsIntegral ℤ top) (hb : IsIntegral ℤ base) :
    Q.av (B.entry formal w x D top base) ≤ 1 := by
  obtain ⟨_,_,hg,hv',he⟩ := B.factors formal Q hv h
  let R := (integers Q.price.ultra).toSubring
  have hc (z : A) (hz : IsIntegral ℤ z) : constants A r z ∈ R := by
    change Q.av (constants A r z) ≤ 1
    rw [Q.old_av]
    exact abv_le_one_of_isIntegral P.ultra hz
  have hf (z : RatField A r) (hz : LabelFactor Q z) : z ∈ R :=
    hz.elim (fun e => e.le) (fun e => e.symm ▸ R.one_mem)
  have hbase : B.baseFactor formal A w ∈ R := hv'.le
  exact R.add_mem (R.add_mem (R.mul_mem (hf _ hg) (hc _ hx))
    (R.mul_mem (R.mul_mem (hf _ he) (hc _ hD)) (hc _ ht))) (R.mul_mem hbase (hc _ hb))

end Window
end FLT215.Tables.GridFinite

#print axioms FLT215.Tables.GridFinite.Window.corrected_row
#print axioms FLT215.Tables.GridFinite.Window.Strict.positive
#print axioms FLT215.Tables.GridFinite.Window.guard_abs
#print axioms FLT215.Tables.GridFinite.Window.row_abs
#print axioms FLT215.Tables.GridFinite.Window.factors
#print axioms FLT215.Tables.GridFinite.Window.entry_integral
