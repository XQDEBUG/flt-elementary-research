import Origin215
import Dilation215

/-! Each independent assignment has its own nonempty set of complete
copies, with possible repetitions of positions. No assumption on the
directions of the points is needed. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.Tables
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open GridFinite
open scoped Classical

structure RearWord where
  blocks : Type
  [blocksFin : Fintype blocks]
  copies : blocks → Type
  [copiesFin : ∀ b, Fintype (copies b)]
  [copiesNe : ∀ b, Nonempty (copies b)]
  labels : blocks → Type
  [labelsFin : ∀ b, Finite (labels b)]
  [labelsNe : ∀ b, Nonempty (labels b)]
  position : ∀ b, copies b → Plane

attribute [instance] RearWord.blocksFin RearWord.copiesFin RearWord.copiesNe
  RearWord.labelsFin RearWord.labelsNe

namespace RearWord
variable (W : RearWord) {A X : Type} [Field A] {v : AbsoluteValue A ℝ}

abbrev Space := ∀ b, W.copies b → W.labels b

def layout (R : ℝ) : Layout Plane W.Space :=
  Layout.pi fun b => Layout.shared (fun i => R • W.position b i) (W.labels b)

def table (A : Type) [Field A] : W.Space → A :=
  tpi fun b => shared (W.copies b) (W.labels b) A

def rate : ℝ := ∑ b, Flat.width (Finset.univ.image (W.position b)) * Real.log (Nat.card (W.labels b))

theorem nonzero (A : Type) [Field A] : W.table A ≠ 0 := by
  refine tpi_ne_zero fun b => ?_
  intro h
  let x : W.copies b → W.labels b := fun _ => Classical.arbitrary _
  have he := congrFun h x
  simp [shared,x] at he

theorem price (P : PlanePrice v) {R : ℝ} (hR : 0 < R) :
    P.real (W.layout R) (W.table A) = R * W.rate := by
  apply WithBot.coe_eq_coe.mp
  rw [← P.val_eq_real _ (W.nonzero A),layout,table,P.val_tpi,rate,Finset.mul_sum,WithBot.coe_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [P.val_shared]
  have hd := Extension.Dilation.width_dilate hR (Finset.univ_nonempty.image (W.position b))
  rw [Finset.image_image] at hd
  rw [← mul_assoc,← hd]
  rfl

variable [Finite X] {r : ℕ}

theorem collapsed (P : PlanePrice v) {R : ℝ} (hR : 0 < R)
    {L : Layout Plane X} {F : X → Poly A r} (B : Origin L (W.layout R) F (W.table A))
    {w : Fin r → ℝ} (hr : ∀ x, IntegralRow w (B.row x)) (D : ℕ) :
    polynomialPrice P.toFlexPrice L F D w = R * W.rate :=
  (B.price_eq P (W.nonzero A) hr D).trans (W.price P hR)

end RearWord
end FLT215.Tables

#print axioms FLT215.Tables.RearWord.nonzero
#print axioms FLT215.Tables.RearWord.price
#print axioms FLT215.Tables.RearWord.collapsed
