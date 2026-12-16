import ColdGrid215
import Torus215

/-! One maximizing column in every local maximum and in the shifted
reference maximum. Keep the original place weights on each subset. -/

set_option autoImplicit false
noncomputable section
namespace FLT215
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith
open Tables Tables.GridFinite Filter Topology
open scoped Classical

namespace Mixture
variable {Ω : Type*} {m : ℕ} (P : Mixture Ω m)

theorem affine_transfer (f g : Ω → ℝ) (a b c d : ℝ)
    (hp : ∀ p, a * f p + b ≤ g p + c) (hg : P.mean g ≤ d) :
    a * P.mean f + b ≤ d + c := by
  have h : P.mean (fun p => a * f p + b) ≤ P.mean (fun p => g p + c) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hp _) (P.pos i).le
  simp only [mean,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,P.total,one_mul,
    mul_left_comm (P.weight _) a,← Finset.mul_sum] at h
  exact h.trans (add_le_add hg le_rfl)
end Mixture

namespace LabelTable
variable {K A X : Type} [Field K] [NumberField K] [Field A] [Algebra K A]
  {ζ : A} {M : ℕ} [NeZero M] {r D k : ℕ} [Finite X] (F : LabelTable K ζ M X r)

theorem shift_loss {v : AbsoluteValue A ℝ} (B : FlexPrice Plane v) (z y : Fin r → ℝ)
    (t : ℝ) (e : F.Index D k) (he : F.term B z e = peak B (F.layout.pow k) (power F.poly k) (k*D) z)
    (hk : 0 < k) :
    k * (score B F.layout F.poly D k z - score B F.layout F.poly D k (z + t • y)) ≤
      t * charge y e.val := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  unfold score
  rw [← sub_div,mul_div_cancel₀ _ hk'.ne',← he]
  refine (sub_le_sub_left (F.term_le B (z + t • y) e) _).trans_eq ?_
  have hc : charge (z + t • y) e.val = charge z e.val + t * charge y e.val := by
    simp only [charge,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,
      Finset.sum_add_distrib,Finset.mul_sum]
  unfold term
  rw [hc]
  ring
end LabelTable

namespace FixedPlaces
variable {K : Subfield ℂ} [NumberField K] {H : ColdPrice K}
  {A : Type} [Field A] [Algebra K A] (C : FixedPlaces H A)
  {M : ℕ} [NeZero M] {ζ : A} {X : Type} [Finite X] {r D k : ℕ}
  {s : Finset (FinPlace K)} (F : LabelTable K ζ M X r) {t : ℝ}

def scoreLoss (D k : ℕ) (z : Fin r → ℝ) (ht : 0 < t) (p : C.Draw s) (a : s) : ℝ :=
  score C.cold.toFlexPrice F.layout F.poly D k z -
    score (Temperature.price (p a).2.price ht).toFlexPrice F.layout F.poly D k z

def polyLoss (D : ℕ) (z : Fin r → ℝ) (ht : 0 < t) (p : C.Draw s) (a : s) : ℝ :=
  polynomialPrice C.cold.toFlexPrice F.layout F.poly D z -
    polynomialPrice (Temperature.price (p a).2.price ht).toFlexPrice F.layout F.poly D z

theorem sum_at_max (hζ : IsPrimitiveRoot ζ M) (z : Fin r → ℝ) (ht : 0 < t)
    (e : F.Index D k) (he : F.term C.cold.toFlexPrice z e =
      peak C.cold.toFlexPrice (F.layout.pow k) (power F.poly k) (k*D) z)
    (hk : 0 < k) (p : C.Draw s) (keep : Finset s) :
    k * (∑ a ∈ keep, a.val.place.weight * C.scoreLoss F D k z ht p a) ≤
      ∑ a ∈ keep, a.val.place.weight * C.loss (F.orbit hζ e) ht p a := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ a.val.place.weight_pos.le
  unfold loss
  rw [F.orbit_one,mul_comm]
  exact (le_div_iff₀ (Nat.cast_pos.mpr hk : (0 : ℝ) < k)).mp (F.max_loss C.cold.toFlexPrice
    (Temperature.price (p a).2.price ht).toFlexPrice z e he)

theorem transfer_at_max [IsAlgClosed A] (ρ : A →+* ℂ) (hζ : IsPrimitiveRoot ζ M)
    (hd : Degree F.poly D) (z y : Fin r → ℝ) (ht : 0 < t) {L : ℝ} (hb : TorusBound ρ F.poly y L)
    (e : F.Index D k) (he : F.term C.cold.toFlexPrice z e =
      peak C.cold.toFlexPrice (F.layout.pow k) (power F.poly k) (k*D) z)
    (hk : 0 < k) {m : ℕ} (P : Mixture (C.Draw s) m) (keep : Finset s)
    (hP : P.mean (fun p => ∑ a ∈ keep, a.val.place.weight * C.loss (F.orbit hζ e) ht p a) ≤
      t * Real.log ((F.orbit hζ e).magnitude ρ)) :
    P.mean (fun p => ∑ a ∈ keep, a.val.place.weight * C.scoreLoss F D k z ht p a) +
      (score C.cold.toFlexPrice F.layout F.poly D k z -
        score C.cold.toFlexPrice F.layout F.poly D k (z + t • y)) ≤ t * L := by
  apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hk : (0 : ℝ) < k)).mp
  rw [mul_add]
  refine (P.affine_transfer _ _ _ _ _ _ (fun p => add_le_add (C.sum_at_max F hζ z ht e he hk p keep)
    (F.shift_loss C.cold.toFlexPrice z y t e he hk)) hP).trans ?_
  rw [← mul_add,mul_left_comm (k : ℝ)]
  exact mul_le_mul_of_nonneg_left (F.coefficient_bound ρ hζ hd hb e) ht.le

end FixedPlaces
end FLT215

#print axioms FLT215.Mixture.affine_transfer
#print axioms FLT215.LabelTable.shift_loss
#print axioms FLT215.FixedPlaces.sum_at_max
#print axioms FLT215.FixedPlaces.transfer_at_max
