import TwoDigit215
import Retained215

/-! One-sided removal in a short-row upper bound. No interchange of
different backgrounds, no independence of witness values and no common
zero cost for different records are required by the calculation. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.Readings

variable {B R W : Type} (P : Readings B R)

theorem peel_one (b : B) (f g : R) :
    P.inc b g ≤ P.inc b f + P.inc (P.attach b f) g :=
  P.directed b f g le_rfl

theorem peel_pair (b : B) (u v g : R) {a d e : ℝ}
    (hu : P.inc b u ≤ a) (hv : P.inc (P.attach b u) v ≤ d)
    (hg : P.inc (P.attach (P.attach b u) v) g ≤ e) :
    P.inc b g ≤ a + (d + e) :=
  (P.peel_one b u g).trans (add_le_add hu
    ((P.peel_one (P.attach b u) v g).trans (add_le_add hv hg)))

/-- A raw comparison after keeping the first request. The zero-input
deductions belong to the two requests on their respective sides. -/
def shearBound (b : B) (f total rest : R) (δ : ℝ) : Prop :=
  P.gross (P.attach (P.attach b f) total) + P.zeroCost rest ≤
    P.gross (P.attach (P.attach b f) rest) + P.zeroCost total + δ

theorem peel_sum (b : B) (f total rest : R) {a δ d : ℝ}
    (hf : P.inc b f ≤ a) (hs : P.shearBound b f total rest δ)
    (hr : P.inc (P.attach b f) rest ≤ d) :
    P.inc b total ≤ a + (d + δ) := by
  refine (P.peel_one b f total).trans (add_le_add hf ?_)
  unfold shearBound at hs
  unfold inc at hr ⊢
  linarith only [hs,hr]

variable [AddCommGroup W]

theorem three_terms (b : B) (r : W → R) (x y z : W) {a d e δ η : ℝ}
    (hx : P.inc b (r x) ≤ a)
    (hy : P.inc (P.attach b (r x)) (r y) ≤ d)
    (hz : P.inc (P.attach (P.attach b (r x)) (r y)) (r z) ≤ e)
    (hs : P.shearBound b (r x) (r (x + (y + z))) (r (y + z)) δ)
    (ht : P.shearBound (P.attach b (r x)) (r y) (r (y + z)) (r z) η) :
    P.inc b (r (x + y + z)) ≤ a + ((d + (e + η)) + δ) := by
  rw [add_assoc x y z]
  exact P.peel_sum _ _ _ _ hx hs (P.peel_sum _ _ _ _ hy ht hz)

end FLT215.Readings

namespace FLT215.TwoDigit

variable {p : ℕ} [Fact p.Prime] {D : Type} [CommRing D] [CharP D p]
  {U V B R K : Type} [CommRing K]

/-- Local energy arithmetic for each split when either marked input
has at least one third of the total frequency. -/
theorem one_mark {v h α β l r : ℝ} (hv : 0 ≤ v) (hh : 0 ≤ h)
    (hl : 0 ≤ l) (hr : 0 ≤ r)
    (mark : (1/3 ≤ α ∧ α * (v*h) ≤ l) ∨ (1/3 ≤ β ∧ β * (v*h) ≤ r)) :
    v * (h/3) ≤ l + r := by
  have hp := mul_nonneg hv hh
  rcases mark with ⟨ha,he⟩ | ⟨ha,he⟩
  · linarith only [mul_le_mul_of_nonneg_right ha hp,he,hr]
  · linarith only [mul_le_mul_of_nonneg_right ha hp,he,hl]

/-- The `terms` premise is for three individual terms and two single
shears in their stated contexts. No input estimate for the desired sum
or for its descent is used. -/
theorem old_product (P : Readings B R) (b : B) (u w : R)
    (ι : K →+* TruncatedWittVector p 2 D) (q : V → U) (x y : U → K)
    (z t : V → TruncatedWittVector p 2 D)
    (hz : ∀ v, first (z v) = first (ι (x (q v))))
    (ht : ∀ v, first (t v) = first (ι (y (q v))))
    (r : (V → TruncatedWittVector p 2 D) → R)
    {c₁ c₂ a d e δ η : ℝ}
    (hu : P.inc b u ≤ c₁) (hw : P.inc (P.attach b u) w ≤ c₂)
    (terms : let b' := P.attach (P.attach b u) w
             let f := fun v => z v * t v
             let g := fun v => (ι (x (q v)) - z v) * t v
             let h := fun v => z v * (ι (y (q v)) - t v)
             P.inc b' (r f) ≤ a ∧
             P.inc (P.attach b' (r f)) (r g) ≤ d ∧
             P.inc (P.attach (P.attach b' (r f)) (r g)) (r h) ≤ e ∧
             P.shearBound b' (r f) (r (f + (g + h))) (r (g + h)) δ ∧
             P.shearBound (P.attach b' (r f)) (r g) (r (g + h)) (r h) η) :
    P.inc b (r ((fun i => ι (x i * y i)) ∘ q)) ≤ c₁ + (c₂ + (a + ((d + (e + η)) + δ))) := by
  refine P.peel_pair _ _ _ _ hu hw ?_
  rw [← pullback_sum ι q x y z t hz ht]
  obtain ⟨hf,hg,hh,hs,hr⟩ := terms
  exact P.three_terms _ r _ _ _ hf hg hh hs hr

end FLT215.TwoDigit

#print axioms FLT215.Readings.peel_pair
#print axioms FLT215.Readings.three_terms
#print axioms FLT215.TwoDigit.one_mark
#print axioms FLT215.TwoDigit.old_product
