import RearChange215
import Audit215

/-! Shrinkage of a single draw before the mask and noise deductions.
The same local price is used on the entire positive ray. -/

set_option autoImplicit false
noncomputable section
namespace FLT215
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith
open Tables.GridFinite Filter Topology Set
open scoped Classical

variable {K A X : Type} [Field K] [NumberField K] [Field A] [Algebra K A]
  {M : ℕ} [NeZero M] {ζ : A} {r D k : ℕ} {g : ℝ}

namespace LabelTable
variable [Finite X] (F : LabelTable K ζ M X r) (H : ColdPrice A)
  (hf : F.poly ≠ 0) (hd : Degree F.poly D)

theorem term_dilate (hg : 0 < g) (f : Plane → Plane) (w : Fin r → ℝ) (e : F.Index D k) :
    (F.place (g • f)).term H.toFlexPrice (g • w) e = g * (F.place f).term H.toFlexPrice w e := by
  have hw : charge (g • w) e.val = g * charge w e.val := by
    simp only [charge,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
  let T := col (power F.poly k) e.val
  change H.real ((F.layout.map (g • f)).pow k) T - charge _ e.val =
    g * (H.real ((F.layout.map f).pow k) T - charge w e.val)
  rw [hw,mul_sub,F.position_power,F.position_power,show g • f = (g • ·) ∘ f from rfl,Layout.map_comp]
  have he := H.hom ((F.layout.pow k).map f) T hg
  rw [H.val_eq_real _ e.property,H.val_eq_real _ e.property,scaleBot_coe,WithBot.coe_eq_coe] at he
  rw [he]

include hf hd in
theorem power_dilate (hg : 0 < g) (f : Plane → Plane) (w : Fin r → ℝ) (k : ℕ) :
    F.atPower H.toPrice D k (g • f) (g • w) = g * F.atPower H.toPrice D k f w := by
  obtain ⟨e,he⟩ := (F.place (g • f)).maximizing H.toFlexPrice (g • w) hf hd k
  obtain ⟨d,hj⟩ := (F.place f).maximizing H.toFlexPrice w hf hd k
  unfold atPower score
  rw [← mul_div_assoc]
  congr 1
  refine le_antisymm (he.symm.trans_le ?_) ?_
  · exact (F.term_dilate H (D := D) (k := k) hg f w e).trans_le
      (mul_le_mul_of_nonneg_left ((F.place f).term_le H.toFlexPrice w (D := D) (k := k) e) hg.le)
  · exact (congrArg (g * ·) hj.symm).trans_le ((F.term_dilate H (D := D) (k := k) hg f w d).symm.trans_le
      ((F.place (g • f)).term_le H.toFlexPrice (g • w) (D := D) (k := k) d))

include hf hd in
theorem placed_dilate (hg : 0 < g) (f : Plane → Plane) (w : Fin r → ℝ)
    (hl : F.HasLimit H.toPrice D f w) :
    F.placed H.toPrice D (g • f) (g • w) = g * F.placed H.toPrice D f w := by
  unfold HasLimit at hl
  exact ((hl.const_mul g).congr' (.of_forall (fun k => (F.power_dilate H hf hd hg f w k).symm))).limUnder_eq

include hf hd in
theorem shrink_power {v : AbsoluteValue A ℝ} (P : PlanePrice v) (f : Plane → Plane) (w : Fin r → ℝ)
    (k : ℕ) (hg : 0 < g) (hg' : g ≤ 1)
    (dom : ∀ b : ℝ, 0 < b → F.atPower P D k (b • f) (b • w) ≤ F.atPower H.toPrice D k (b • f) (b • w)) :
    g * F.atPower H.toPrice D k f w - F.atPower P D k (g • f) (g • w) ≤
      F.atPower H.toPrice D k f w - F.atPower P D k f w := by
  let u (b : ℝ) := F.atPower P D k (b • f) (b • w)
  have hc : ConvexOn ℝ (Ioi 0) u := by
    refine ⟨convex_Ioi _,?_⟩
    intro x _ y _ a b ha hb hab
    have h := F.power_between P hf hd (x • f) (y • f) (x • w) (y • w) ha hb hab k
    simpa only [u,smul_eq_mul,smul_smul,← add_smul] using h
  have hu : ∀ b : ℝ, 0 < b → u b ≤ b * F.atPower H.toPrice D k f w := fun b hb =>
    (dom b hb).trans_eq (F.power_dilate H hf hd hb f w k)
  simpa only [u,one_smul] using Noise.shrink u _ _ hg hg' hc hu

end LabelTable

namespace RearPath
variable {F : LabelTable K ζ M X r} (B : RearPath F)

def dilate (g : ℝ) : RearPath F := { B with fixed := g • B.fixed }

theorem dilate_point (g R : ℝ) : (B.dilate g).point (g*R) = g • B.point R := by
  simp only [dilate,point,smul_add,smul_smul]

theorem dilate_valid {w : Fin r → ℝ} (hw : B.Valid w) (hg : 0 < g) :
    (B.dilate g).Valid (g • w) := by
  intro x
  refine ⟨(hw x).integral,fun m hm => ?_⟩
  have e : cost (g • w) m = g * cost w m := by
    simp only [cost,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]
  rw [e]
  exact mul_nonneg hg.le ((hw x).charge m hm)

variable [Finite X]

theorem cold_dilate (H : ColdPrice A) (hf : F.poly ≠ 0) (hd : Degree F.poly D)
    {w : Fin r → ℝ} (hw : B.Valid w) (hg : 0 < g) (hl : ∀ f, F.HasLimit H.toPrice D f w)
    (hl' : ∀ f, F.HasLimit H.toPrice D f (g • w)) :
    (B.dilate g).value H.toPrice D (g • w) = g * B.value H.toPrice D w := by
  have hR : Tendsto (fun R : ℝ => g * R) atTop atTop := tendsto_id.const_mul_atTop hg
  have h₁ := ((B.dilate g).tends H.toPrice hf hd (B.dilate_valid hw hg) hl').comp hR
  have h₂ := (B.tends H.toPrice hf hd hw hl).const_mul g
  refine tendsto_nhds_unique_of_eventuallyEq h₁ h₂ (.of_forall fun R => ?_)
  change (B.dilate g).net H.toPrice D (g • w) (g * R) = g * B.net H.toPrice D w R
  rw [net,net,B.dilate_point,F.placed_dilate H hf hd hg _ _ (hl _),mul_sub,mul_assoc]
  rfl

end RearPath

namespace FixedPlaces
variable {K : Subfield ℂ} [NumberField K] {H : ColdPrice K}
  [Algebra K A] [IsGalois K A] [IsAlgClosed A] [Subsingleton (NumberField.InfinitePlace K)]
  (C : FixedPlaces H A) (hi : Complex.I ∈ K) (gap : PowerGap H (.mk K.subtype))
  (ρ : A →+* ℂ) (hζ : IsPrimitiveRoot ζ M) (v : FinPlace K)
  [Finite X] {F : LabelTable K ζ M X r} (B : RearPath F)
  (hf : F.poly ≠ 0) (hd : Degree F.poly D) {w : Fin r → ℝ} (hw : B.Valid w)
  {s : Finset (FinPlace K)} (p : C.Draw s) (a : s) {t : ℝ} (ht : 0 < t)

include hi gap ρ hζ v hf hd hw in
theorem rear_hom (hg : 0 < g) :
    (B.dilate g).value C.cold.toPrice D (g • w) = g * B.value C.cold.toPrice D w :=
  B.cold_dilate C.cold hf hd hw hg (C.cold_limits hi gap ρ hζ v F hf hd w)
    (C.cold_limits hi gap ρ hζ v F hf hd (g • w))

include hi gap ρ hζ v hf hd hw in
theorem rear_shrink (hg : 0 < g) (hl : g ≤ 1) :
    g * B.value C.cold.toPrice D w - (B.dilate g).value (Temperature.price (p a).2.price ht) D (g • w) ≤
      C.rearLoss B D w ht p a := by
  let P := Temperature.price (p a).2.price ht
  have hR : Tendsto (fun R : ℝ => g * R) atTop atTop := tendsto_id.const_mul_atTop hg
  have h₀ := B.tends C.cold.toPrice hf hd hw (C.cold_limits hi gap ρ hζ v F hf hd w)
  have h₁ := B.tends P hf hd hw (C.warm_limits F hf hd p a ht w)
  have h₂ := ((B.dilate g).tends P hf hd (B.dilate_valid hw hg)
    (C.warm_limits F hf hd p a ht (g • w))).comp hR
  refine le_of_tendsto_of_tendsto' ((h₀.const_mul g).sub h₂) (h₀.sub h₁) (fun R => ?_)
  let f := B.point R
  have hc := C.cold_limits hi gap ρ hζ v F hf hd w f
  have hp := C.warm_limits F hf hd p a ht w f
  have hdil := C.warm_limits F hf hd p a ht (g • w) (g • f)
  unfold LabelTable.HasLimit at hc hp hdil
  have h : g * F.placed C.cold.toPrice D f w - F.placed P D (g • f) (g • w) ≤
      F.placed C.cold.toPrice D f w - F.placed P D f w := by
    refine le_of_tendsto_of_tendsto' ((hc.const_mul g).sub hdil) (hc.sub hp) (fun k => ?_)
    exact F.shrink_power C.cold hf hd P f w k hg hl (fun b _ =>
      (F.place (b • f)).price_upper hζ C.fixed (p a).2 ht (z := b • w) hf hd k)
  change g * B.net C.cold.toPrice D w R - (B.dilate g).net P D (g • w) (g*R) ≤
    B.net C.cold.toPrice D w R - B.net P D w R
  simp only [RearPath.net,B.dilate_point,mul_sub,mul_assoc,
    show (B.dilate g).word = B.word from rfl,sub_sub_sub_cancel_right]
  exact h

include hi gap ρ hζ v hf hd hw in
theorem rear_mean_shrink {m : ℕ} (Q : Mixture (C.Draw s) m) (hg : 0 < g) (hl : g ≤ 1) :
    g * B.value C.cold.toPrice D w -
      Q.mean (fun q => (B.dilate g).value (Temperature.price (q a).2.price ht) D (g • w)) ≤
      B.value C.cold.toPrice D w - Q.mean (fun q => B.value (Temperature.price (q a).2.price ht) D w) := by
  have he := Finset.sum_le_sum (s := Finset.univ) fun j _ => mul_le_mul_of_nonneg_left
    (C.rear_shrink hi gap ρ hζ v B hf hd hw (Q.point j) a ht hg hl) (Q.pos j).le
  simpa only [rearLoss,Mixture.mean,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,Q.total,one_mul] using he

end FixedPlaces
end FLT215

#print axioms FLT215.LabelTable.term_dilate
#print axioms FLT215.LabelTable.power_dilate
#print axioms FLT215.LabelTable.placed_dilate
#print axioms FLT215.LabelTable.shrink_power
#print axioms FLT215.RearPath.dilate_valid
#print axioms FLT215.RearPath.cold_dilate
#print axioms FLT215.FixedPlaces.rear_hom
#print axioms FLT215.FixedPlaces.rear_shrink
#print axioms FLT215.FixedPlaces.rear_mean_shrink
