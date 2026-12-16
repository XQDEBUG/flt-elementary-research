import Retained215
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic

/-! Fresh witnesses and pullbacks in the retained-record comparison. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.Witness
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor

variable {S U V W Y K : Type} [AddCommGroup Y]

/-- The fresh coordinate is translated separately on every old fibre. -/
def shift (h : U → Y) : U × Y ≃ U × Y where
  toFun z := (z.1,h z.1 + z.2)
  invFun z := (z.1,-h z.1 + z.2)
  left_inv _ := Prod.ext rfl (neg_add_cancel_left ..)
  right_inv _ := Prod.ext rfl (add_neg_cancel_left ..)

theorem old_fixed (h : U → Y) (old : U → W) (z : U × Y) :
    old ((shift h z).1) = old z.1 := rfl

theorem pullback (h : U → Y) (q : V → U) (z : V × Y) :
    Prod.map q id (shift (h ∘ q) z) = shift h (Prod.map q id z) := rfl

theorem shift_local {A : Layout S U} {B : Layout S Y}
    (add : ∀ s a b c d, B.rel s a b → B.rel s c d → B.rel s (a+c) (b+d))
    {h : U → Y} (hh : A.Local B h) : (A.prod B).Local (A.prod B) (shift h) :=
  fun s _ _ e => ⟨e.1,add s _ _ _ _ (hh s e.1) e.2⟩

/-- Retain an arbitrary old factor after any local map of old assignments.
Only the new Y coordinate is changed. This is the reindexing step after
the shear of the two bodies, before any zero-input subtraction. -/
theorem shift_price [Finite V] [Finite Y] [Field K] {v : AbsoluteValue K ℝ}
    (P : FlexPrice S v) {A : Layout S U} {D : Layout S V} {B : Layout S Y}
    (add : ∀ s a b c d, B.rel s a b → B.rel s c d → B.rel s (a+c) (b+d))
    {q : V → U} (hq : D.Local A q) {h : U → Y} (hh : A.Local B h)
    (old : V → K) (F : V → Y → K) :
    P.val (D.prod B) (fun z => old z.1 * F z.1 (h (q z.1) + z.2)) =
      P.val (D.prod B) (fun z => old z.1 * F z.1 z.2) :=
  P.val_equiv (shift (h ∘ q)) (shift_local add (hh.comp hq)) (fun _ => rfl)

/-- The sum of a new tuple can be reindexed even when the witness depends
on all the retained variables of the extension. -/
theorem sum_reindex [Fintype V] [Fintype Y] [Semiring K]
    (q : V → U) (h : U → Y) (old : V → K) (F : V → Y → K) :
    (∑ z : V × Y, old z.1 * F z.1 (h (q z.1) + z.2)) =
      ∑ z : V × Y, old z.1 * F z.1 z.2 :=
  (shift (h ∘ q)).sum_comp (fun z : V × Y => old z.1 * F z.1 z.2)

/-- A conclusion about old data descends precisely when it is constant
on the fibres of the map forgetting the extra coordinates. -/
theorem descends (q : V → U) (hq : Function.Surjective q) (F : V → W) :
    (∃ f : U → W, F = f ∘ q) ↔ ∀ a b, q a = q b → F a = F b := by
  constructor
  · rintro ⟨f,rfl⟩ a b h
    exact congrArg f h
  · intro h
    obtain ⟨r,hr⟩ := hq.hasRightInverse
    exact ⟨F ∘ r,funext (fun x => h x (r (q x)) (hr (q x)).symm)⟩

/-- The two lifts in the short-row calculation are independent. Their
sum may be read on the base exactly when changing either lift is harmless. -/
theorem pair_descends {X Z A : Type} [Nonempty X] [Nonempty Z]
    (F : U × X × Z → A)
    (left : ∀ u x x' z, F (u,x,z) = F (u,x',z))
    (right : ∀ u x z z', F (u,x,z) = F (u,x,z')) :
    ∃ f : U → A, F = f ∘ Prod.fst := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨z⟩ := ‹Nonempty Z›
  refine ⟨fun u => F (u,x,z), ?_⟩
  funext a
  exact (left a.1 a.2.1 x a.2.2).trans (right a.1 x a.2.2 z)

end FLT215.Witness

namespace FLT215.Readings
variable {B R : Type} (P : Readings B R)

/-- The old comparison changes by at most one witness fee. The two
increments on the right are in the same interval of length e. -/
theorem erase_after_shear (b : B) (f g₀ g₁ : R) {e : ℝ}
    (h : P.Bound b f e) (shear : P.inc (P.attach b f) g₁ = P.inc (P.attach b f) g₀) :
    |P.inc b g₁ - P.inc b g₀| ≤ e := by
  have eq : P.inc b g₁ - P.inc b g₀ =
      P.inc (P.attach b g₀) f - P.inc (P.attach b g₁) f := by
    linarith only [P.exchange b f g₀, P.exchange b f g₁, shear]
  rw [eq, abs_le]
  have h₀ : P.inc (P.attach b g₀) f ≤ e := h [g₀]
  have h₁ : P.inc (P.attach b g₁) f ≤ e := h [g₁]
  exact ⟨by linarith only [P.inc_nonneg (P.attach b g₀) f, h₁],
    by linarith only [P.inc_nonneg (P.attach b g₁) f, h₀]⟩

end FLT215.Readings

#print axioms FLT215.Witness.shift_price
#print axioms FLT215.Witness.sum_reindex
#print axioms FLT215.Witness.descends
#print axioms FLT215.Witness.pair_descends
#print axioms FLT215.Readings.erase_after_shear
