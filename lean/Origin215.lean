import LabelTable215

/-! At the collapsed placement a row is a polynomial multiplier local
at the origin. Its variables need not individually have positive weights.
Only the total charge of each occurring monomial is used. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.Tables.GridFinite
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith
open Filter Topology
open scoped Classical

variable {A X Y : Type} [Field A] {r D k : ℕ} {w : Fin r → ℝ}

def cost (w : Fin r → ℝ) (m : Exp r) : ℝ := ∑ i, w i * m i

structure IntegralRow (w : Fin r → ℝ) (G : Poly A r) : Prop where
  integral : ∀ m, IsIntegral ℤ (G.coeff m)
  charge : ∀ m, G.coeff m ≠ 0 → 0 ≤ cost w m

namespace IntegralRow
variable {G H : Poly A r}

theorem one : IntegralRow w (1 : Poly A r) := by
  refine ⟨fun m => ?_,fun m hm => ?_⟩
  · rw [MvPolynomial.coeff_one]
    split
    · exact isIntegral_one
    · exact isIntegral_zero
  · by_cases h : m = 0
    · simp [h,cost]
    · simp [MvPolynomial.coeff_one,Ne.symm h] at hm

theorem mul (g : IntegralRow w G) (h : IntegralRow w H) : IntegralRow w (G*H) := by
  constructor
  · intro m
    rw [MvPolynomial.coeff_mul]
    exact IsIntegral.sum _ fun d _ => (g.integral d.1).mul (h.integral d.2)
  · intro m hm
    rw [MvPolynomial.coeff_mul] at hm
    obtain ⟨⟨a,b⟩,hab,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    have he : a + b = m := Finset.mem_antidiagonal.mp hab
    have hc : cost w (a+b) = cost w a + cost w b := by
      simp only [cost,Finsupp.add_apply,Nat.cast_add,mul_add,Finset.sum_add_distrib]
    rw [← he,hc]
    exact add_nonneg (g.charge a (left_ne_zero_of_mul hn)) (h.charge b (right_ne_zero_of_mul hn))

theorem add (g : IntegralRow w G) (h : IntegralRow w H) : IntegralRow w (G+H) := by
  constructor
  · intro m
    simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
    exact (g.integral m).add (h.integral m)
  · intro m hm
    by_cases he : G.coeff m = 0
    · exact h.charge m (by simpa [he] using hm)
    · exact g.charge m he

theorem prod {I : Type} (f : I → Poly A r) (s : Finset I)
    (h : ∀ i, IntegralRow w (f i)) : IntegralRow w (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact one
  | insert i s hi ih => rw [Finset.prod_insert hi]; exact (h i).mul ih

theorem pow (g : IntegralRow w G) (n : ℕ) : IntegralRow w (G^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul g

end IntegralRow

structure Origin (L : Layout Plane X) (N : Layout Plane Y) (F : X → Poly A r) (U : Y → A) where
  src : X → Y
  sectionMap : Y → X
  forward : L.Local N src
  backward : N.Local L sectionMap
  row : X → Poly A r
  at_zero : L.At 0 row
  factor : ∀ x, F x = MvPolynomial.C (U (src x)) * row x
  recover : ∀ y, F (sectionMap y) = MvPolynomial.C (U y)

namespace Origin
variable {L : Layout Plane X} {N : Layout Plane Y} {F : X → Poly A r} {U : Y → A}
  (B : Origin L N F U) {v : AbsoluteValue A ℝ} (P : PlanePrice v)

theorem factor_col (d : Box r (k*D+1)) (x : Fin k → X) :
    col (power F k) d x = tpow U k (B.src ∘ x) * col (power B.row k) d x := by
  simp only [power,col,B.factor,Finset.prod_mul_distrib,← map_prod,MvPolynomial.coeff_C_mul,
    tpow_apply,Function.comp_apply]

theorem lower (k D : ℕ) (y : Fin k → Y) :
    col (power F k) (0 : Box r (k*D+1)) (B.sectionMap ∘ y) = tpow U k y := by
  have he : exponent (0 : Box r (k*D+1)) = 0 := Finsupp.ext fun _ => rfl
  simp only [col,power,Function.comp_apply,B.recover,← map_prod,he,MvPolynomial.coeff_C,
    ite_true,tpow_apply]

variable [Finite X] [Finite Y] (hu : U ≠ 0) (hr : ∀ x, IntegralRow w (B.row x))

include hu hr in
theorem upper (e : Active (power F k) (k*D)) :
    P.real (L.pow k) (col (power F k) e.val) - charge w e.val ≤ P.real (N.pow k) (tpow U k) := by
  let g := col (power B.row k) e.val
  have hg (x : Fin k → X) := IntegralRow.prod (fun i => B.row (x i)) Finset.univ
    (fun i => hr (x i))
  have hp : (L.pow k).At 0 g := by
    intro x y hxy
    exact congrArg (fun f : Fin k → Poly A r => (∏ i, f i).coeff (exponent e.val))
      (funext fun i => B.at_zero (x i) (y i) (hxy i))
  have hi (x) : v (g x) ≤ 1 := abv_le_one_of_isIntegral P.ultra ((hg x).integral _)
  have h := P.val_le_of_pull_mul (L := N.pow k) (M := L.pow k) (f := fun x => B.src ∘ x)
    (T := tpow U k) (U := col (power F k) e.val)
    (fun a _ _ hxy i => B.forward a (hxy i)) hp.pure hi (B.factor_col (D := D) e.val)
  rw [P.val_eq_real _ e.property,P.val_eq_real _ (tpow_ne_zero hu k),WithBot.coe_le_coe] at h
  obtain ⟨x,hx⟩ := Function.ne_iff.mp e.property
  rw [B.factor_col (D := D),Pi.zero_apply] at hx
  have hw : 0 ≤ charge w e.val := (hg x).charge (exponent e.val) (right_ne_zero_of_mul hx)
  exact (sub_le_self _ hw).trans h

include hu hr in
theorem score_eq (D : ℕ) (hk : 0 < k) : score P.toFlexPrice L F D k w = P.real N U := by
  let d : Box r (k*D+1) := 0
  have hn : col (power F k) d ≠ 0 := by
    intro h
    apply tpow_ne_zero hu k
    funext y
    rw [← B.lower k D y]
    exact congrFun h _
  let e : Active (power F k) (k*D) := ⟨d,hn⟩
  let _ : Nonempty (Active (power F k) (k*D)) := ⟨e⟩
  have h := P.val_le_of_pull (L := L.pow k) (M := N.pow k) (f := fun y => B.sectionMap ∘ y)
    (T := col (power F k) d) (U := tpow U k)
    (fun a _ _ hxy i => B.backward a (hxy i)) (fun y => (B.lower k D y).symm)
  rw [P.val_eq_real _ hn,P.val_eq_real _ (tpow_ne_zero hu k),WithBot.coe_le_coe] at h
  have he : peak P.toFlexPrice (L.pow k) (power F k) (k*D) w = P.real (N.pow k) (tpow U k) := by
    refine le_antisymm (ciSup_le (fun j => B.upper P hu hr (D := D) j)) ?_
    have hz : charge w d = 0 := by simp [charge,d]
    let f (j : Active (power F k) (k*D)) := P.real (L.pow k) (col (power F k) j.val) - charge w j.val
    refine le_trans (b := f e) ?_ (le_ciSup (Set.finite_range f).bddAbove e)
    simpa only [f,e,hz,sub_zero] using h
  have ht := P.val_tpow N U k
  rw [P.val_eq_real _ (tpow_ne_zero hu k),P.val_eq_real _ hu,← WithBot.coe_nsmul,
    WithBot.coe_eq_coe,nsmul_eq_mul] at ht
  rw [score,he,ht,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hk.ne')]

include hu hr in
theorem price_eq (D : ℕ) : polynomialPrice P.toFlexPrice L F D w = P.real N U := by
  have h : Tendsto (fun k => score P.toFlexPrice L F D k w) atTop (𝓝 (P.real N U)) :=
    tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℕ)).mono
      fun k hk => (B.score_eq P hu hr D hk).symm)
  exact h.limUnder_eq
end Origin
end FLT215.Tables.GridFinite

#print axioms FLT215.Tables.GridFinite.IntegralRow.mul
#print axioms FLT215.Tables.GridFinite.IntegralRow.add
#print axioms FLT215.Tables.GridFinite.IntegralRow.prod
#print axioms FLT215.Tables.GridFinite.Origin.factor_col
#print axioms FLT215.Tables.GridFinite.Origin.upper
#print axioms FLT215.Tables.GridFinite.Origin.score_eq
#print axioms FLT215.Tables.GridFinite.Origin.price_eq
