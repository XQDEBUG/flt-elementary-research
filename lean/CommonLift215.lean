import AlgebraicResidue215
import DrawRing215
import PairNet215

/-! One finite ring, with one zero-preserving choice of lifts, for a
mixed list of algebraic and strictly small entries. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.Tables.GridFinite.Precision
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith
open scoped Classical

variable {A : Type} [Field A] {v : AbsoluteValue A ℝ} {hv : IsNonarchimedean v}
  (η : integers hv)

structure SectionData where
  B : Subring (Residues η)
  [finite : Finite B]
  lift : B → integers hv
  zero : lift 0 = 0
  right : ∀ b, reduce η (lift b) = b.val

attribute [instance] SectionData.finite

namespace SectionData
variable {η} (D : SectionData η)

theorem discrepancy {x : integers hv} {b : D.B} (h : reduce η x = b.val) :
    ∃ d : integers hv, D.lift b = x + η * d := by
  have he : η ∣ D.lift b - x := by
    rw [← Ideal.mem_span_singleton,← Ideal.Quotient.eq]
    exact (D.right b).trans h.symm
  obtain ⟨d,hd⟩ := he
  exact ⟨d,(sub_eq_iff_eq_add.mp hd).trans (add_comm ..)⟩

theorem carry_add (a b : D.B) :
    ∃ d : integers hv, D.lift (a+b) = D.lift a + D.lift b + η * d :=
  D.discrepancy (by rw [map_add,D.right,D.right]; rfl)

theorem carry_mul (a b : D.B) :
    ∃ d : integers hv, D.lift (a*b) = D.lift a * D.lift b + η * d :=
  D.discrepancy (by rw [map_mul,D.right,D.right]; rfl)

theorem shear {S V Y Z : Type} [Finite V] [AddCommGroup Y] [AddCommGroup Z]
    [Finite Y] [Finite Z] {W : Finset S → ℝ} (P : Price W v) (L : Layout S V)
    (B : Layout S Y) (a b : S) (old : V → A) (u : A) (hu : 0 < v u) (hs : v u < 1)
    (port : Z × Y →+ D.B) (f : V → Z) (h : V → Y) (ho : old ≠ 0)
    (add : ∀ s i j k r, B.rel s i j → B.rel s k r → B.rel s (i+k) (j+r))
    (hh : L.Local B h) (g : V → Z) (k : ℕ) (base zeroCost : ℝ) :
    let _ := Fintype.ofFinite D.B
    let c := PowerShear.pairReading P L B a b old u (integers hv).subtype η D.lift port f h
    |(c (f+g) k - base - zeroCost) - (c g k - base - zeroCost)| ≤
      2 * PowerShear.geometric (W {a,b}) (v u ^ (k+1)) := by
  let _ := Fintype.ofFinite D.B
  exact PowerShear.finite_shear P L B a b old u (integers hv).subtype (fun x => x.property)
    hu hs η D.lift port f h ho D.B.subtype.toAddMonoidHom D.right add hh g k base zeroCost

end SectionData

variable [CharZero A]

def Admissible (v : AbsoluteValue A ℝ) (x : A) : Prop := v x < 1 ∨ IsAlgebraic ℤ x

theorem mixed_list (hη : 0 < v η.val) {p : ℕ} (hp : Nat.Prime p) (hs : v p < 1)
    {I : Type} [Finite I] (x : I → integers hv) (hx : ∀ i, Admissible v (x i).val) :
    ∃ D : SectionData η, ∀ i, reduce η (x i) ∈ D.B := by
  have hi (i : I) : IsIntegral ℤ (reduce η (x i)) := by
    rcases hx i with h | h
    · exact residual_integral η hη (Or.inl h)
    have inj : Function.Injective (algebraMap (integers hv) A) := Subtype.val_injective
    exact algebraic_integral η hη hp hs (x i) ((isAlgebraic_algebraMap_iff inj).mp h)
  obtain ⟨B,hb,inc⟩ := finite_subring (positive_char η hη hp.pos hs)
    (Set.finite_range (fun i => reduce η (x i))) (by rintro _ ⟨i,rfl⟩; exact hi i)
  choose l hl using fun b : B => Ideal.Quotient.mk_surjective b.val
  let _ : Finite B := hb
  refine ⟨⟨B,fun b => if b = 0 then 0 else l b,by simp,?_⟩,fun i => inc (Set.mem_range_self i)⟩
  intro b
  by_cases h : b = 0
  · subst b
    simp
  · simp only [h,ite_false]
    exact hl b

end FLT215.Tables.GridFinite.Precision

#print axioms FLT215.Tables.GridFinite.Precision.SectionData.discrepancy
#print axioms FLT215.Tables.GridFinite.Precision.SectionData.carry_add
#print axioms FLT215.Tables.GridFinite.Precision.SectionData.carry_mul
#print axioms FLT215.Tables.GridFinite.Precision.SectionData.shear
#print axioms FLT215.Tables.GridFinite.Precision.mixed_list
