import Dilation215
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.ProductFormula

/-! Change the temperature of a fixed draw, including the underlying
absolute value. No new choice of a price is made at a new scale. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.Temperature
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith
open Extension.Dilation
open scoped Classical

variable {A K X : Type} [Field A] [Field K] [Finite X]
  {v : AbsoluteValue A ℝ} {t : ℝ} (P : PlanePrice v) (ht : 0 < t)

include P ht in
theorem ultra_pow : IsNonarchimedean (fun x => v x ^ t) := by
  intro x y
  rcases le_max_iff.mp (P.ultra x y) with h | h
  · exact le_max_of_le_left (Real.rpow_le_rpow (v.nonneg _) h ht.le)
  · exact le_max_of_le_right (Real.rpow_le_rpow (v.nonneg _) h ht.le)

def av : AbsoluteValue A ℝ where
  toFun x := v x ^ t
  map_mul' x y := by rw [map_mul, Real.mul_rpow (v.nonneg _) (v.nonneg _)]
  nonneg' x := Real.rpow_nonneg (v.nonneg _) _
  eq_zero' x := by simp [Real.rpow_eq_zero_iff_of_nonneg (v.nonneg _), ht.ne']
  add_le' _ _ := (ultra_pow P ht).add_le (fun _ => Real.rpow_nonneg (v.nonneg _) _)

theorem integral (x : A) : av P ht x ≤ 1 ↔ v x ≤ 1 := by
  change v x ^ t ≤ 1 ↔ v x ≤ 1
  simpa only [Real.one_rpow] using Real.rpow_le_rpow_iff (v.nonneg x) zero_le_one ht

theorem scalar (x : A) : logBot (av P ht x) = scaleBot t (logBot (v x)) := by
  rcases eq_or_ne x 0 with h | h
  · rw [h, map_zero, map_zero, logBot_zero, scaleBot_bot]
  rw [logBot_of_ne_zero ((av P ht).pos h).ne', logBot_of_ne_zero (v.pos h).ne', scaleBot_coe]
  exact congrArg (fun r : ℝ => (r : WithBot ℝ)) (Real.log_rpow (v.pos h) t)

def price : PlanePrice (av P ht) where
  val L T := scaleBot t (P.val (L.map (t⁻¹ • ·)) T)
  ultra := ultra_pow P ht
  val_eq_bot := by intros; rw [scaleBot_eq_bot, P.val_eq_bot]
  val_tmul L M T U := by rw [Layout.map_prod, P.val_tmul, scaleBot_add]
  val_smul L c T := by rw [P.val_smul, scaleBot_add, scalar]
  mono_kernel hf hi h := scaleBot_mono ht.le
    (P.mono_kernel (by rw [← Layout.map_prod]; exact hf.map _)
      (fun i => (integral P ht _).mp (hi i)) h)
  width_nonneg := P.width_nonneg
  width_singleton := P.width_singleton
  direct := by
    intro Y I _ _ s L T hs hL hT
    have hm : (L.map (t⁻¹ • ·)).supp ⊆ s.image (t⁻¹ • ·) := by
      rw [Layout.supp_map, Finset.coe_image]
      exact Set.image_mono hL
    have hb : IsBlock (s.image (t⁻¹ • ·)) (L.map (t⁻¹ • ·)) T := by
      intro a ha i j x y h
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
      exact hT b hb i j x y (h b rfl)
    rw [P.direct (hs.image _) hm hb, soft_dilate ht, width_dilate (inv_pos.mpr ht) hs,
      mul_inv_cancel_left₀ ht.ne']

theorem real_price (L : Layout Plane X) (T : X → A) :
    (price P ht).real L T = t * P.real (L.map (t⁻¹ • ·)) T := by
  change (scaleBot t (P.val (L.map (t⁻¹ • ·)) T)).unbotD 0 = _
  unfold FlexPrice.real
  cases P.val (L.map (t⁻¹ • ·)) T <;> simp [scaleBot]

include ht in
theorem cold_real (H : ColdPrice A) (L : Layout Plane X) (T : X → A) :
    H.real L T = t * H.real (L.map (t⁻¹ • ·)) T := by
  unfold FlexPrice.real
  rw [H.hom _ _ (inv_pos.mpr ht)]
  cases H.val L T <;> simp [scaleBot, mul_inv_cancel_left₀ ht.ne']

variable [NumberField K] {H : ColdPrice A} {ι : K →+* A} {p : FinPlace K}

def sample (D : H.Sample ι 1 p) : H.Sample ι t p where
  av := av D.price ht
  price := price D.price ht
  av_map x := by
    change D.av (ι x) ^ t = _
    rw [D.av_map, Real.rpow_one]
  upper := by
    intro Y _ L T h
    have hi := D.upper (L.map (t⁻¹ • ·)) (T := T) (fun x => (integral D.price ht _).mp (h x))
    refine (scaleBot_mono ht.le hi).trans_eq ?_
    rw [H.hom _ _ (inv_pos.mpr ht), scaleBot_scaleBot, mul_inv_cancel₀ ht.ne', scaleBot_one]

theorem loss (D : H.Sample ι 1 p) (L : Layout Plane X) (T : X → A) :
    H.real L T - (sample ht D).price.real L T =
      t * (H.real (L.map (t⁻¹ • ·)) T - D.price.real (L.map (t⁻¹ • ·)) T) := by
  rw [cold_real ht H L T, mul_sub, ← real_price D.price ht L T]
  rfl

end FLT215.Temperature

#print axioms FLT215.Temperature.price
#print axioms FLT215.Temperature.sample
#print axioms FLT215.Temperature.loss
