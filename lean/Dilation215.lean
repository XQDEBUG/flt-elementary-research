import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Limit
import OAI.NumberTheory.Transcendence.Tensor.Flat.Geometry

/-! Scale positions and prices at the trivial place. The zero width
case uses the finite supremum rule, including an empty index set. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.Extension.Dilation
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical RealInnerProductSpace

variable {A K : Type} [Field A] [Field K] {r : ℝ}

theorem soft_dilate {I : Type} [Fintype I] (hr : 0 < r) (w : ℝ) (c : I → WithBot ℝ) :
    scaleBot r (soft w c) = soft (r * w) (fun i => scaleBot r (c i)) := by
  by_cases hw : w = 0
  · rw [hw, mul_zero, soft_zero, soft_zero]
    generalize (Finset.univ : Finset I) = s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s _ ih => rw [Finset.sup_insert, Finset.sup_insert, (scaleBot_mono hr.le).map_sup, ih]
  simp only [soft, ite_eq_right hw, ite_eq_right (mul_ne_zero hr.ne' hw), scaleBot_scaleBot,
    mul_inv_rev, inv_mul_cancel_right₀ hr.ne']

theorem width_dilate (hr : 0 < r) {s : Finset Plane} (hs : s.Nonempty) :
    Flat.width (s.image (r • ·)) = r * Flat.width s := by
  rw [Flat.width, dite_eq_left (hs.image _), Flat.width, dite_eq_left hs, mul_left_comm r,
    ← MeasureTheory.integral_const_mul r]
  simp only [Finset.sup'_image, Function.comp_def, real_inner_smul_right, Finset.mul₀_sup' hr.le]

def atScale (P : PlanePrice (trivAV A)) (hr : 0 < r) : PlanePrice (trivAV A) where
  val L T := scaleBot r⁻¹ (P.val (L.map (r • ·)) T)
  ultra := P.ultra
  val_eq_bot := by intros; rw [scaleBot_eq_bot, P.val_eq_bot]
  val_tmul L M T U := by rw [Layout.map_prod, P.val_tmul, scaleBot_add]
  val_smul L c T := by
    rw [P.val_smul, scaleBot_add]
    rcases eq_or_ne c 0 with h | h
    · rw [h, map_zero, logBot_zero, scaleBot_bot]
    rw [trivAV_eq_one h, logBot_one, scaleBot_zero]
  mono_kernel hf hi h := scaleBot_mono (inv_pos.mpr hr).le
    (P.mono_kernel (by rw [← Layout.map_prod]; exact hf.map _) hi h)
  width_nonneg := P.width_nonneg
  width_singleton := P.width_singleton
  direct := by
    intro X I _ _ s L T hs hL hT
    have hm : (L.map (r • ·)).supp ⊆ s.image (r • ·) := by
      rw [Layout.supp_map, Finset.coe_image]
      exact Set.image_mono hL
    have hb : IsBlock (s.image (r • ·)) (L.map (r • ·)) T := by
      intro a ha i j x y h
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
      exact hT b hb i j x y (h b rfl)
    rw [P.direct (hs.image _) hm hb, soft_dilate (inv_pos.mpr hr), width_dilate hr hs,
      inv_mul_cancel_left₀ hr.ne']

theorem fixed_old [Algebra K A] (H : ColdPrice K) (P : PlanePrice (trivAV A))
    (he : ∀ {X : Type} [Finite X] (L : Layout Plane X) (T : X → K),
      P.val L (algebraMap K A ∘ T) = H.val L T) (hr : 0 < r)
    {X : Type} [Finite X] (L : Layout Plane X) (T : X → K) :
    (atScale P hr).val L (algebraMap K A ∘ T) = H.val L T := by
  change scaleBot r⁻¹ (P.val (L.map (r • ·)) _) = _
  rw [he, H.hom _ _ hr, scaleBot_scaleBot, inv_mul_cancel₀ hr.ne', scaleBot_one]

end FLT215.Extension.Dilation

#print axioms FLT215.Extension.Dilation.soft_dilate
#print axioms FLT215.Extension.Dilation.width_dilate
#print axioms FLT215.Extension.Dilation.atScale
#print axioms FLT215.Extension.Dilation.fixed_old
