import EvaluationNet215
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Limit
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Order.Filter.FilterProduct

/-! Recover a common rational-function model from polynomial evaluations.
Each nonzero denominator has a positive limiting absolute value. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.Tables.GridFinite
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open Filter Topology
open scoped Classical

variable {A : Type} [Field A] {v : AbsoluteValue A ℝ} {r : ℕ}

namespace Entry

def scalar (p : Poly A r) (hp : p ≠ 0) : Entry A r where
  X := Unit
  L := Layout.atom 0 Unit
  F := fun _ => p
  D := Finset.univ.sup (fun j => p.degreeOf j)
  nonzero := fun he => hp (congrFun he ())
  degree := fun _ j => Finset.le_sup (f := fun i => p.degreeOf i) (Finset.mem_univ j)

variable (P : PlanePrice v) (w : Fin r → ℝ) (u : Ultrafilter (Fin r → A))

def Evaluates : Prop := ∀ B : Entry A r, (∀ᶠ x in u, MvPolynomial.eval x ∘ B.F ≠ 0) ∧
  Tendsto (B.atPoint P) u (𝓝 (B.price P w))

variable {P w u} (h : Evaluates P w u)

include h in
theorem Evaluates.nonzero (p : Poly A r) (hp : p ≠ 0) :
    ∀ᶠ x in u, MvPolynomial.eval x p ≠ 0 := by
  filter_upwards [(h (scalar p hp)).1] with x hx
  exact fun he => hx (funext fun _ => he)

include h in
theorem Evaluates.abs (p : Poly A r) (hp : p ≠ 0) :
    Tendsto (fun x => v (MvPolynomial.eval x p)) u (𝓝 (Real.exp ((scalar p hp).price P w))) := by
  refine (h (scalar p hp)).2.rexp.congr' ?_
  filter_upwards [h.nonzero p hp] with x hx
  let t : Unit → A := fun _ => MvPolynomial.eval x p
  have ht : t ≠ 0 := fun he => hx (congrFun he ())
  have he := P.val_atom 0 t () (fun _ => le_rfl)
  rw [P.val_eq_real _ ht,logBot_of_ne_zero (v.ne_zero_iff.mpr hx),WithBot.coe_eq_coe] at he
  change Real.exp (P.real (Layout.atom 0 Unit) t) = _
  rw [he,Real.exp_log (v.pos hx)]

abbrev RatField (A : Type) [Field A] (r : ℕ) := FractionRing (Poly A r)

include h in
theorem Evaluates.fractions :
    ∃ φ : (Fin r → A) → RatField A r → A, Price.Model u φ ∧
      (∀ p : Poly A r, ∀ᶠ x in u, φ x (algebraMap _ (RatField A r) p) = MvPolynomial.eval x p) ∧
      ∀ y, ∃ b, ∀ᶠ x in u, v (φ x y) ≤ b := by
  let R := Poly A r
  let B := RatField A r
  let G := Germ (u : Filter (Fin r → A)) A
  let e : R →+* G := {
    toFun p := ↑(fun x : Fin r → A => MvPolynomial.eval x p)
    map_zero' := Germ.coe_eq.mpr (.of_forall fun _ => map_zero _)
    map_one' := Germ.coe_eq.mpr (.of_forall fun _ => map_one _)
    map_add' := fun p q => Germ.coe_eq.mpr (.of_forall fun _ => map_add _ _ _)
    map_mul' := fun p q => Germ.coe_eq.mpr (.of_forall fun _ => map_mul _ _ _) }
  have inj : Function.Injective e := by
    rw [injective_iff_map_eq_zero]
    intro p he
    by_contra hp
    have hz : ∀ᶠ x in u, MvPolynomial.eval x p = 0 := Germ.coe_eq.mp he
    obtain ⟨x,hx,hx'⟩ := (hz.and (h.nonzero p hp)).exists
    exact hx' hx
  let k : B →+* G := IsFractionRing.lift inj
  have rep (b : B) : ∃ f : (Fin r → A) → A, (↑f : G) = k b :=
    Germ.inductionOn (k b) (fun f => ⟨f,rfl⟩)
  choose f hf using rep
  let φ (x : Fin r → A) (b : B) := f b x
  have m : Price.Model u φ := by
    refine ⟨Germ.coe_eq.mp ((hf _).trans (map_zero _)),Germ.coe_eq.mp ((hf _).trans (map_one _)),?_,?_⟩
    · intro a b
      exact Germ.coe_eq.mp (show (↑(f (a+b)) : G) = ↑(f a + f b) by rw [Germ.coe_add,hf,hf,hf,map_add])
    · intro a b
      exact Germ.coe_eq.mp (show (↑(f (a*b)) : G) = ↑(f a * f b) by rw [Germ.coe_mul,hf,hf,hf,map_mul])
  have ev (p : R) : ∀ᶠ x in u, φ x (algebraMap R B p) = MvPolynomial.eval x p :=
    Germ.coe_eq.mp ((hf _).trans (IsFractionRing.lift_algebraMap inj p))
  refine ⟨φ,m,ev,fun y => ?_⟩
  obtain ⟨p,q,hq,he⟩ := IsFractionRing.div_surjective R y
  have qne : q ≠ 0 := nonZeroDivisors.ne_zero hq
  have pe : y * algebraMap R B q = algebraMap R B p := by
    rw [← he,div_mul_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective R B)).mpr qne)]
  have conv : ∃ a, Tendsto (fun x => v (MvPolynomial.eval x p)) u (𝓝 a) := by
    by_cases hp : p = 0
    · subst p
      exact ⟨0,by simp [tendsto_const_nhds]⟩
    exact ⟨_,h.abs p hp⟩
  obtain ⟨a,ha⟩ := conv
  have div := ha.div (h.abs q qne) (Real.exp_pos _).ne'
  let b := a / Real.exp ((scalar q qne).price P w)
  refine ⟨b+1,?_⟩
  filter_upwards [m.mul y (algebraMap R B q), ev p, ev q,h.nonzero q qne,
    div.eventually_lt_const (lt_add_one b)] with x hx hp hq hn hb
  rw [pe,hp,hq] at hx
  change v (MvPolynomial.eval x p) / v (MvPolynomial.eval x q) < b + 1 at hb
  rw [hx,map_mul,mul_div_cancel_right₀ _ (v.ne_zero_iff.mpr hn)] at hb
  exact hb.le

end Entry
end FLT215.Tables.GridFinite

#print axioms FLT215.Tables.GridFinite.Entry.Evaluates.nonzero
#print axioms FLT215.Tables.GridFinite.Entry.Evaluates.abs
#print axioms FLT215.Tables.GridFinite.Entry.Evaluates.fractions
