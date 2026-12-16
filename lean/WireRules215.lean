import Wires215
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sum
import OAI.NumberTheory.Transcendence.Tensor.Flat.Geometry

/-! Finite wire and sum rules for cold prices, with costs converted from bits to nats. -/

set_option autoImplicit false
noncomputable section
namespace FLT215
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open scoped Classical

variable {K : Subfield ℂ}

/-- A wire network attains its stated cost before restriction. -/
theorem val_wires (H : ColdPrice K) (W : Wires Plane) :
    H.val W.layout (W.tensor K) = ↑(W.cost * Real.log 2) := by
  have hbits (X : Type) : bits X * Real.log 2 = Real.log (Nat.card X) := by
    have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [bits, Real.logb, div_mul_cancel₀ _ h₂.ne']
  rw [Wires.layout, Wires.tensor, H.val_tpi, Wires.cost, Finset.sum_mul, WithBot.coe_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [H.val_wire, Flat.Cap.width_pair, mul_assoc, hbits]

/-- Adding the origin gives a nonempty set covering every power, even for empty support. -/
theorem wireBounds (H : ColdPrice K) : WireBounds H where
  wires W := (val_wires H W).le
  fold := by
    intro Y _ L
    let s := insert (0 : Plane) L.finite_supp.toFinset
    have hs : s.Nonempty := Finset.insert_nonempty ..
    have hL : L.supp ⊆ s := fun _ hx =>
      Finset.mem_insert_of_mem (L.finite_supp.mem_toFinset.mpr hx)
    refine ⟨Flat.width s, H.width_nonneg s hs, ?_⟩
    intro n I _ A b hA
    rw [WithBot.coe_add]
    exact H.val_sum_le hs ((L.supp_pow n).trans hL) (T := A) (b := ↑b) hA

theorem PowerGap.tpUpper [NumberField K] (hi : Complex.I ∈ K) {H : ColdPrice K}
    (gap : PowerGap H (.mk K.subtype)) : H.tpUpper :=
  gap_tpUpper hi (wireBounds H) gap

end FLT215

#print axioms FLT215.val_wires
#print axioms FLT215.wireBounds
#print axioms FLT215.PowerGap.tpUpper
