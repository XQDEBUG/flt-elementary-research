module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.ArchOnly
public import Mathlib.Order.Filter.AtTopBot.Basic

/-! The single-place archimedean gap of Hypothesis 7.2, in nats.
`K` can be any number field with a chosen archimedean place. For the
Gaussian field take the place of the usual complex embedding. The
approximant Z is not required to be integral. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace FLT215
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open Filter NumberField

variable {K : Type} [Field K] [NumberField K]

def PowerGap (H : ColdPrice K) (w : InfinitePlace K) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout Plane X) {T : X → K},
    T ≠ 0 → (∀ x, IsIntegral ℤ (T x)) →
    ∀ a b : ℝ, 0 < a → 0 < b → ∀ᶠ n : ℕ in atTop, ∀ Z,
      Price.archEu w (tpow T n - Z) ≤ Real.exp (-a * n) →
      (↑((n : ℝ) * H.real L T - b * n) : WithBot ℝ) < H.val (L.pow n) Z

theorem PowerGap.archOnly {H : ColdPrice K} {w : InfinitePlace K}
    (gap : PowerGap H w) : Price.Height.ArchOnly H := by
  intro X _ L T hT hi approx
  obtain ⟨n, hn⟩ := (gap L hT hi 1 1 one_pos one_pos).exists
  obtain ⟨E, Z, he, hE, hz⟩ := approx n
  have hle : Price.archEu w (tpow T n - Z) ≤ Real.exp (-(1 : ℝ) * n) := by
    rw [he, add_sub_cancel_right, neg_one_mul]
    exact hE w
  have hlt := hn Z hle
  rw [one_mul] at hlt
  rw [mul_sub, mul_one] at hz
  exact hlt.not_ge hz

end FLT215

#print axioms FLT215.PowerGap.archOnly
