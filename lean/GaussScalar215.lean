import RationalPrice215
import WindowRow215

/-! At a scalar site the power-one error is exactly zero. Thus the
valuation on the common field is determined by the prescribed weights. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.Tables.GridFinite.RationalPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open Entry
open scoped Classical

variable {A : Type} [Field A] {v : AbsoluteValue A ℝ} {r : ℕ}
  {P : PlanePrice v} {w : Fin r → ℝ} (Q : RationalPrice P w)

theorem scalar_log {p : Poly A r} (hp : p ≠ 0) {D : ℕ} (hd : ∀ i, p.degreeOf i ≤ D) :
    Real.log (Q.av (algebraMap _ (RatField A r) p)) =
      polynomialPrice P.toFlexPrice (Layout.atom 0 Unit) (fun _ => p) D w := by
  let i := algebraMap (Poly A r) (RatField A r)
  have hn : i p ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hp
  rw [← Q.polynomial (F := fun _ => p) _ (fun h => hp (congrFun h ())) (fun _ => hd)]
  change _ = (Q.price.val (Layout.atom 0 Unit) (fun _ => i p)).unbotD 0
  rw [Q.price.val_const,logBot_of_ne_zero (Q.av.ne_zero_iff.mpr hn)]
  rfl

variable [IsAlgClosed A] (hv : v.IsNontrivial)

include hv in
theorem scalar_max {p : Poly A r} (hp : p ≠ 0) :
    let i := algebraMap (Poly A r) (RatField A r)
    IsGreatest {a | ∃ m : Exp r, p.coeff m ≠ 0 ∧ a = Real.log (v (p.coeff m)) - cost w m}
      (Real.log (Q.av (i p))) := by
  intro i
  let D := Finset.univ.sup (fun j => p.degreeOf j)
  have hd (j) : p.degreeOf j ≤ D := Finset.le_sup (f := fun j => p.degreeOf j) (Finset.mem_univ j)
  let L := Layout.atom (0 : Plane) Unit
  let F := fun _ : Unit => p
  have hn : F ≠ 0 := fun h => hp (congrFun h ())
  have hF : Degree F D := fun _ => hd
  have hL : L.supp ⊆ (↑({0} : Finset Plane) : Set Plane) := by
    simpa only [Finset.coe_singleton] using Layout.supp_atom (0 : Plane) Unit
  have hg := ((polynomial_spec P hv (Finset.singleton_nonempty (0 : Plane))
    hL hn hF).2.2.1 w).bound 1 one_pos
  simp only [gridError,P.width_singleton,zero_mul,zero_div,abs_nonpos_iff,sub_eq_zero] at hg
  rw [Q.scalar_log hp hd,← hg,score,Nat.cast_one,div_one,one_mul]
  let T := power F 1
  have hc (e : Box r (D+1)) : col T e = fun _ => p.coeff (exponent e) := by
    funext x
    simp [T,col,power,F]
  let f (e : Active T D) := P.real (L.pow 1) (col T e.val) - charge w e.val
  have ht (e : Active T D) : p.coeff (exponent e.val) ≠ 0 := fun h =>
    e.property (by rw [hc,h]; rfl)
  have eq (e : Active T D) : f e = Real.log (v (p.coeff (exponent e.val))) - cost w (exponent e.val) := by
    unfold f FlexPrice.real
    rw [hc,P.val_const,logBot_of_ne_zero (v.ne_zero_iff.mpr (ht e))]
    rfl
  change IsGreatest _ (⨆ e, f e)
  have hD : Degree T D := by simpa only [one_mul] using power_degree hF 1
  let _ := active_nonempty (power_ne hn 1) hD
  obtain ⟨e,he⟩ := Finite.ciSup_mem f
  refine ⟨⟨_,ht e,he.symm.trans (eq e)⟩,?_⟩
  rintro _ ⟨m,hm,rfl⟩
  obtain ⟨a,rfl⟩ := support_box hd (MvPolynomial.mem_support_iff.mpr hm)
  have ha : col T a ≠ 0 := by
    rw [hc]
    exact fun h => hm (congrFun h (fun _ => ()))
  exact (eq ⟨a,ha⟩).symm.trans_le (le_ciSup (Set.finite_range f).bddAbove _)

include hv in
theorem variable_abs (j : Fin r) :
    Q.av (algebraMap (Poly A r) (RatField A r) (MvPolynomial.X j)) = Real.exp (-w j) := by
  have hn : (MvPolynomial.X j : Poly A r) ≠ 0 := MvPolynomial.X_ne_zero _
  have he := (Q.scalar_max hv hn).1
  obtain ⟨m,hm,h⟩ := he
  have hem : m = Finsupp.single j 1 := by
    simp [MvPolynomial.coeff_X] at hm
    exact hm.symm
  subst m
  rw [MvPolynomial.coeff_X_same,map_one,Real.log_one,zero_sub,cost_single] at h
  rw [← h,Real.exp_log (Q.av.pos ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hn))]

end FLT215.Tables.GridFinite.RationalPrice

#print axioms FLT215.Tables.GridFinite.RationalPrice.scalar_log
#print axioms FLT215.Tables.GridFinite.RationalPrice.scalar_max
#print axioms FLT215.Tables.GridFinite.RationalPrice.variable_abs
