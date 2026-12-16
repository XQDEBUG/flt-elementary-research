import ExtraVariables215
import GaussScalar215

/-! Clear a denominator in the old field, before introducing new
variables. This gives equality on overlaps for arbitrary retained tables. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.Tables.GridFinite
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open MvPolynomial Entry
open scoped Classical

variable {A X : Type} [Field A] [Finite X] {r s : ℕ} (ι : Fin r ↪ Fin s)

def inclusion (A : Type) [Field A] : RatField A r →+* RatField A s :=
  IsFractionRing.lift (show Function.Injective
    ((algebraMap (Poly A s) (RatField A s)).comp (rename ι).toRingHom) from
      (IsFractionRing.injective _ _).comp (rename_injective ι ι.injective))

theorem inclusion_apply (f : Poly A r) :
    inclusion ι A (algebraMap (Poly A r) (RatField A r) f) =
      algebraMap (Poly A s) (RatField A s) (rename ι f) := by
  unfold inclusion
  rw [IsFractionRing.lift_algebraMap]
  rfl

theorem common_fraction (T : X → RatField A r) :
    ∃ (q : Poly A r) (F : X → Poly A r), q ≠ 0 ∧
      ∀ x, T x = algebraMap _ (RatField A r) (F x) / algebraMap _ (RatField A r) q := by
  obtain ⟨q,h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (Poly A r)) T
  have hn := nonZeroDivisors.ne_zero q.property
  have hh (x : X) : ∃ y : Poly A r, algebraMap _ (RatField A r) y = q.val • T x := h x
  choose F hF using hh
  refine ⟨q.val,F,hn,fun x => ?_⟩
  rw [hF,Algebra.smul_def,mul_div_cancel_left₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hn)]

theorem finite_degree (F : X → Poly A r) : ∃ D, Degree F D := by
  let _ := Fintype.ofFinite X
  let d (y : X × Fin r) := (F y.1).degreeOf y.2
  exact ⟨Finset.univ.sup d,fun x i => Finset.le_sup (f := d) (Finset.mem_univ (x,i))⟩

namespace RationalPrice
variable {v : AbsoluteValue A ℝ} {P : PlanePrice v} {w : Fin s → ℝ}
  (Q : RationalPrice P w) (B : RationalPrice P (w ∘ ι))

theorem common_log {q : Poly A r} (hq : q ≠ 0) :
    Real.log (Q.av (algebraMap _ (RatField A s) (rename ι q))) =
      Real.log (B.av (algebraMap _ (RatField A r) q)) := by
  let F := fun _ : Unit => q
  obtain ⟨D,hd⟩ := finite_degree F
  have hn : rename ι q ≠ 0 := (map_ne_zero_iff _ (rename_injective ι ι.injective)).mpr hq
  rw [Q.scalar_log hn (degree_embed ι hd ()),B.scalar_log hq (hd ())]
  exact price_embed ι w P.toFlexPrice (Layout.atom 0 Unit) hd

theorem overlap (L : Layout Plane X) (T : X → RatField A r) :
    Q.price.real L (inclusion ι A ∘ T) = B.price.real L T := by
  obtain ⟨q,F,hq,h⟩ := common_fraction T
  rw [funext h]
  by_cases hf : F = 0
  · simp only [hf,Pi.zero_apply,map_zero,zero_div,Function.comp_def]
    change Q.price.real L 0 = B.price.real L 0
    simp [FlexPrice.real]
  obtain ⟨D,hd⟩ := finite_degree F
  have hn : rename ι ∘ F ≠ 0 := by
    obtain ⟨x,hx⟩ := Function.ne_iff.mp hf
    exact Function.ne_iff.mpr ⟨x,(map_ne_zero_iff _ (rename_injective ι ι.injective)).mpr hx⟩
  have hq' : rename ι q ≠ 0 := (map_ne_zero_iff _ (rename_injective ι ι.injective)).mpr hq
  simp only [Function.comp_def,map_div₀,inclusion_apply]
  exact (Q.quotient L hn (degree_embed ι hd) hq').trans
    ((congrArg₂ (· - ·) (price_embed ι w P.toFlexPrice L hd) (common_log ι Q B hq)).trans
      (B.quotient L hf hd hq).symm)

end RationalPrice
end FLT215.Tables.GridFinite

#print axioms FLT215.Tables.GridFinite.inclusion_apply
#print axioms FLT215.Tables.GridFinite.common_fraction
#print axioms FLT215.Tables.GridFinite.finite_degree
#print axioms FLT215.Tables.GridFinite.RationalPrice.common_log
#print axioms FLT215.Tables.GridFinite.RationalPrice.overlap
