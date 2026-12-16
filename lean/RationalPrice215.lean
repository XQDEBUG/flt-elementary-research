import FractionModel215
import OAI.NumberTheory.Beal.Gauss.Limit

/-! Extend one sampled price to a genuine price on the rational function
field. Its values on all polynomial tables agree with the power formula. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.Tables.GridFinite
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open Entry Filter Topology
open scoped Classical

variable {A : Type} [Field A] {v : AbsoluteValue A ℝ} {r : ℕ}

def constants (A : Type) [Field A] (r : ℕ) : A →+* RatField A r :=
  (algebraMap (Poly A r) (RatField A r)).comp MvPolynomial.C

structure RationalPrice (P : PlanePrice v) (w : Fin r → ℝ) where
  av : AbsoluteValue (RatField A r) ℝ
  price : PlanePrice av
  old_av : ∀ a, av (constants A r a) = v a
  old {X : Type} [Finite X] (L : Layout Plane X) (T : X → A) :
    price.real L (constants A r ∘ T) = P.real L T
  agrees (B : Entry A r) :
    price.real B.L (algebraMap (Poly A r) (RatField A r) ∘ B.F) = B.price P w

theorem rational_price [IsAlgClosed A] (P : PlanePrice v) (hv : v.IsNontrivial) (w : Fin r → ℝ) :
    Nonempty (RationalPrice P w) := by
  obtain ⟨u,h⟩ := Entry.joint_evaluation P hv w
  obtain ⟨φ,m,ev,bd⟩ := Entry.Evaluates.fractions (P := P) (w := w) (u := u) h
  obtain ⟨a,Q,ha,hQ⟩ := OAI.NumberTheory.Beal.Gauss.price_limit m bd (fun _ => P)
  have hc (x : A) : ∀ᶠ z in u, φ z (constants A r x) = x :=
    (ev (MvPolynomial.C x)).mono fun z hz => hz.trans (MvPolynomial.eval_C ..)
  refine ⟨⟨a,Q,fun x => ?_,?_,fun B => ?_⟩⟩
  · exact tendsto_nhds_unique_of_eventuallyEq (ha _) tendsto_const_nhds
      ((hc x).mono fun _ hx => congrArg v hx)
  · intro X _ L T
    refine tendsto_nhds_unique_of_eventuallyEq (hQ.real m L _) tendsto_const_nhds ?_
    filter_upwards [eventually_all.mpr fun x => hc (T x)] with z hz
    exact congrArg (P.real L) (funext hz)
  · refine tendsto_nhds_unique_of_eventuallyEq (hQ.real m B.L _) (h B).2 ?_
    filter_upwards [eventually_all.mpr fun x => ev (B.F x)] with z hz
    exact congrArg (P.real B.L) (funext hz)

namespace RationalPrice
variable {P : PlanePrice v} {w : Fin r → ℝ} (Q : RationalPrice P w)

theorem old_val {X : Type} [Finite X] (L : Layout Plane X) (T : X → A) :
    Q.price.val L (constants A r ∘ T) = P.val L T := by
  rcases eq_or_ne T 0 with rfl | hn
  · simp
  have hn' : constants A r ∘ T ≠ 0 := by
    obtain ⟨x,hx⟩ := Function.ne_iff.mp hn
    exact Function.ne_iff.mpr ⟨x,(map_ne_zero_iff _ (constants A r).injective).mpr hx⟩
  rw [Q.price.val_eq_real _ hn',P.val_eq_real _ hn,Q.old]

theorem polynomial {X : Type} [Finite X] (L : Layout Plane X) {F : X → Poly A r}
    (hf : F ≠ 0) {D : ℕ} (hd : Degree F D) :
    Q.price.real L (algebraMap (Poly A r) (RatField A r) ∘ F) =
      polynomialPrice P.toFlexPrice L F D w :=
  Q.agrees { X := X, L := L, F := F, D := D, nonzero := hf, degree := hd }

theorem quotient {X : Type} [Finite X] (L : Layout Plane X) {F : X → Poly A r}
    (hf : F ≠ 0) {D : ℕ} (hd : Degree F D) {q : Poly A r} (hq : q ≠ 0) :
    let i := algebraMap (Poly A r) (RatField A r)
    Q.price.real L (fun x => i (F x) / i q) =
      polynomialPrice P.toFlexPrice L F D w - Real.log (Q.av (i q)) := by
  intro i
  have hinj : Function.Injective i := IsFractionRing.injective _ _
  have hq' := (map_ne_zero_iff _ hinj).mpr hq
  have hn : i ∘ F ≠ 0 := by
    obtain ⟨x,hx⟩ := Function.ne_iff.mp hf
    exact Function.ne_iff.mpr ⟨x,(map_ne_zero_iff _ hinj).mpr hx⟩
  have he := Q.price.val_smul L (i q)⁻¹ (i ∘ F)
  rw [Q.price.val_eq_real _ (smul_ne_zero (inv_ne_zero hq') hn),Q.price.val_eq_real _ hn,
    logBot_of_ne_zero (Q.av.ne_zero_iff.mpr (inv_ne_zero hq')),← WithBot.coe_add,
    WithBot.coe_eq_coe,map_inv₀,Real.log_inv] at he
  rw [show (fun x => i (F x) / i q) = (i q)⁻¹ • (i ∘ F) from funext fun _ => div_eq_inv_mul ..,
    he,← Q.polynomial L hf hd,sub_eq_neg_add]

end RationalPrice
end FLT215.Tables.GridFinite

#print axioms FLT215.Tables.GridFinite.rational_price
#print axioms FLT215.Tables.GridFinite.RationalPrice.old_val
#print axioms FLT215.Tables.GridFinite.RationalPrice.polynomial
#print axioms FLT215.Tables.GridFinite.RationalPrice.quotient
