import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The price algebra used in Sections 10 and 21.5. A request is already pulled
back to the common input. We only erase a temporary attachment when the
remaining request is defined on that old input. Costs below include the
zero-input deduction. No bound on a free port occurs in this argument.
-/

set_option autoImplicit false
namespace FLT215

structure Readings (B R : Type) where
  gross : B → ℝ
  attach : B → R → B
  zeroCost : R → ℝ
  commute : ∀ b f g, gross (attach (attach b f) g) = gross (attach (attach b g) f)
  nonneg : ∀ b f, gross b + zeroCost f ≤ gross (attach b f)

namespace Readings
variable {B R : Type} (P : Readings B R)

def inc (b : B) (f : R) : ℝ := P.gross (P.attach b f) - P.gross b - P.zeroCost f

theorem inc_nonneg (b : B) (f : R) : 0 ≤ P.inc b f := by
  unfold inc
  linarith [P.nonneg b f]

theorem exchange (b : B) (f g : R) :
    P.inc (P.attach b f) g - P.inc b g = P.inc (P.attach b g) f - P.inc b f := by
  unfold inc
  rw [P.commute b f g]
  ring

/-- A uniform bound after any finite sequence of retained old requests.
More general extensions may first be restricted to this subfamily. -/
def Bound (b : B) (f : R) (e : ℝ) : Prop :=
  ∀ xs : List R, P.inc (xs.foldl P.attach b) f ≤ e

theorem remove (b : B) (f g : R) {e : ℝ} (h : P.Bound b f e) :
    |P.inc (P.attach b f) g - P.inc b g| ≤ e := by
  rw [P.exchange]
  have h0 : P.inc b f ≤ e := h []
  have h1 : P.inc (P.attach b g) f ≤ e := h [g]
  have h2 := P.inc_nonneg b f
  have h3 := P.inc_nonneg (P.attach b g) f
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Ordered replacement. The defect is paid in the direction g given f. -/
theorem directed (b : B) (f g : R) {e : ℝ} (h : P.inc (P.attach b f) g ≤ e) :
    P.inc b g ≤ P.inc b f + e := by
  linarith [P.exchange b f g, P.inc_nonneg (P.attach b g) f]

/-- A substitution via a common representative uses two different orders
of attachment. All four bounds use the same retained background. -/
theorem via_common (b : B) (x y z : R) {e d : ℝ}
    (hxy : P.inc (P.attach b x) y ≤ e) (hyx : P.inc (P.attach b y) x ≤ e)
    (hzy : P.inc (P.attach b z) y ≤ d) (hyz : P.inc (P.attach b y) z ≤ d) :
    |P.inc b x - P.inc b z| ≤ e + d := by
  have a := P.directed b x y hxy
  have c := P.directed b y x hyx
  have t := P.directed b z y hzy
  have u := P.directed b y z hyz
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Costs may be arbitrarily large before the individual deductions. -/
theorem same_net (b b' : B) (x y : R)
    (h : P.gross (P.attach b x) + P.gross b' + P.zeroCost y =
      P.gross (P.attach b' y) + P.gross b + P.zeroCost x) :
    P.inc b x = P.inc b' y := by
  unfold inc
  linarith

theorem remove_many (b : B) (g : R) (xs : List R) (fee : R → ℝ)
    (h : ∀ f ∈ xs, P.Bound b f (fee f)) :
    |P.inc (xs.foldl P.attach b) g - P.inc b g| ≤ (xs.map fee).sum := by
  induction xs generalizing b with
  | nil => simp
  | cons f xs ih =>
    have hf := P.remove b f g (h f (by simp))
    have hs := ih (P.attach b f) (by
      intro r hr ys
      exact h r (List.mem_cons_of_mem f hr) (f :: ys))
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [add_comm]
    exact le_trans (abs_sub_le _ (P.inc (P.attach b f) g) _) (add_le_add hs hf)

end Readings

/- The two requests can agree as functions even when the intermediate row
indices have different types. Separate row algebra from metadata. -/
theorem normalization (p k d : ℝ) (hk : k ≠ 0) : p / d = k * (p / (k * d)) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
  calc
    _ = (k * k⁻¹) * (p * d⁻¹) := by rw [mul_inv_cancel₀ hk, one_mul]
    _ = _ := by ring

end FLT215

#print axioms FLT215.Readings.remove_many
#print axioms FLT215.Readings.via_common
#print axioms FLT215.normalization
