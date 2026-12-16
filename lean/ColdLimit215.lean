import Dilation215
import Prescribed215
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Convex
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Movement

/-! Obtain a homogeneous extension at the trivial place by dilation.
Convexity makes any cofinal limit dominate each individual dilation.
Applying this bound after a fixed change of scale proves homogeneity. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.Extension.Dilation
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor Filter Topology
open scoped Classical

variable {A K X : Type} [Field A] [Field K] [Finite X]
  (P : PlanePrice (trivAV A)) (L : Layout Plane X) (T : X → A)

theorem collapsed : P.real (L.map (fun _ => 0)) T = 0 := by
  rcases eq_or_ne T 0 with h | h
  · simp [h]
  obtain ⟨x,hx⟩ : ∃ x, T x ≠ 0 := Function.ne_iff.mp h
  have hm (y : X) : trivAV A (T y) ≤ trivAV A (T x) := by
    rw [trivAV_eq_one hx]
    exact trivAV_le_one _
  rw [Layout.map_const, FlexPrice.real, P.val_atom 0 T x hm, trivAV_eq_one hx, logBot_one]
  rfl

theorem dilation_mono {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (hrt : r ≤ t) :
    (atScale P hr).val L T ≤ (atScale P ht).val L T := by
  rcases eq_or_ne T 0 with h | h
  · simp [h]
  have hc := (P.convexOn_real L T).2 (Set.mem_univ (fun _ => 0))
    (Set.mem_univ (fun x => t • x))
    (sub_nonneg.mpr ((div_le_one ht).mpr hrt)) (div_pos hr ht).le (sub_add_cancel ..)
  have e : (1 - r/t) • (fun _ : Plane => (0 : Plane)) +
      (r/t) • (fun x : Plane => t • x) = (fun x => r • x) := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_zero, zero_add, smul_smul, div_mul_cancel₀ _ ht.ne']
  dsimp only at hc
  rw [e, collapsed, smul_zero, zero_add, smul_eq_mul] at hc
  change scaleBot r⁻¹ (P.val (L.map (r • ·)) T) ≤ scaleBot t⁻¹ (P.val (L.map (t • ·)) T)
  rw [P.val_eq_real _ h, P.val_eq_real _ h, scaleBot_coe, scaleBot_coe, WithBot.coe_le_coe]
  refine (mul_le_mul_of_nonneg_left hc (inv_pos.mpr hr).le).trans_eq ?_
  rw [div_eq_mul_inv, mul_assoc r, inv_mul_cancel_left₀ hr.ne']

theorem of_dominates (Q : PlanePrice (trivAV A))
    (dom : ∀ {r : ℝ} (hr : 0 < r), (atScale P hr).val L T ≤ Q.val L T)
    {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    (atScale P ht).val (L.map (a • ·)) T ≤ scaleBot a (Q.val L T) := by
  refine le_trans ?_ (scaleBot_mono ha.le (dom (mul_pos ht ha)))
  change scaleBot t⁻¹ (P.val ((L.map (a • ·)).map (t • ·)) T) ≤
    scaleBot a (scaleBot (t*a)⁻¹ (P.val (L.map ((t*a) • ·)) T))
  rw [← Layout.map_comp, show (t • ·) ∘ (a • ·) = (fun x : Plane => (t*a) • x) by
    funext x; exact (smul_smul t a x), scaleBot_scaleBot, mul_inv_rev, mul_inv_cancel_left₀ ha.ne']

theorem homogeneous_limit [Algebra K A] (H : ColdPrice K)
    (he : ∀ {Z : Type} [Finite Z] (M : Layout Plane Z) (U : Z → K),
      P.val M (algebraMap K A ∘ U) = H.val M U) :
    ∃ Q : ColdPrice A, ∀ {Z : Type} [Finite Z] (M : Layout Plane Z) (U : Z → K),
      Q.val M (algebraMap K A ∘ U) = H.val M U := by
  let u := Ultrafilter.of (atTop : Filter ℝ)
  have model : Price.Model (F := fun _ : ℝ => A) (u : Filter ℝ) (fun _ => @id A) :=
    ⟨.of_forall fun _ => rfl, .of_forall fun _ => rfl,
      fun _ _ => .of_forall fun _ => rfl, fun _ _ => .of_forall fun _ => rfl⟩
  have pos (r : ℝ) : 0 < max 1 r := zero_lt_one.trans_le (le_max_left _ _)
  let family (r : ℝ) := atScale P (pos r)
  obtain ⟨Q,hQ⟩ := model.price_limit model.tracks_triv family
  have conv {Z : Type} [Finite Z] (M : Layout Plane Z) (U : Z → A) :
      Tendsto (fun r => (family r).val M U) u (𝓝 (Q.val M U)) := hQ M U
  have dom {Z : Type} [Finite Z] (M : Layout Plane Z) (U : Z → A) {r : ℝ} (hr : 0 < r) :
      (atScale P hr).val M U ≤ Q.val M U := by
    refine ge_of_tendsto (conv M U) ?_
    filter_upwards [(eventually_ge_atTop r).filter_mono (Ultrafilter.of_le atTop)] with t ht
    exact dilation_mono P M U hr (pos t) (ht.trans (le_max_right _ _))
  have upper {Z : Type} [Finite Z] (M : Layout Plane Z) (U : Z → A) {a : ℝ} (ha : 0 < a) :
      Q.val (M.map (a • ·)) U ≤ scaleBot a (Q.val M U) := by
    exact le_of_tendsto (conv _ _) (.of_forall fun t => of_dominates P M U Q (dom M U) ha (pos t))
  refine ⟨⟨Q, ?_⟩, ?_⟩
  · intro Z _ M U a ha
    refine le_antisymm (upper M U ha) ?_
    have h := upper (M.map (a • ·)) U (inv_pos.mpr ha)
    rw [← Layout.map_comp, show (a⁻¹ • ·) ∘ (a • ·) = @id Plane by
      funext x; exact inv_smul_smul₀ ha.ne' x, Layout.map_id] at h
    exact (scaleBot_mono ha.le h).trans_eq (by rw [scaleBot_scaleBot, mul_inv_cancel₀ ha.ne', scaleBot_one])
  · intro Z _ M U
    exact tendsto_nhds_unique_of_eventuallyEq (conv M (algebraMap K A ∘ U))
      tendsto_const_nhds (.of_forall fun t => fixed_old H P he (pos t) M U)

theorem cold_prescribed (K A : Type) [Field K] [Field A] [Algebra K A] [IsGalois K A]
    (H : ColdPrice K) : ∃ Q : ColdPrice A,
      ∀ {Z : Type} [Finite Z] (M : Layout Plane Z) (U : Z → K),
        Q.val M (algebraMap K A ∘ U) = H.val M U := by
  have base (x : K) : trivAV A (algebraMap K A x) = trivAV K x := by
    simp only [trivAV_apply, map_eq_zero]
  obtain ⟨P,hP⟩ := galois_prescribed H.toPrice (trivAV A) (trivAV_ultra A) base
  exact homogeneous_limit P H hP

end FLT215.Extension.Dilation

#print axioms FLT215.Extension.Dilation.dilation_mono
#print axioms FLT215.Extension.Dilation.homogeneous_limit
#print axioms FLT215.Extension.Dilation.cold_prescribed
