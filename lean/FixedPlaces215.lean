import SharedDraws215
import PlaceLimit215

/-! Fix the cold extension and every prolongation before the finite
lists. Draws at a given place may subsequently vary, its modulus cannot. -/

set_option autoImplicit false
noncomputable section
namespace FLT215
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith
open scoped Classical

variable {K : Subfield ℂ} [NumberField K] {H : ColdPrice K}
  {A : Type} [Field A] [Algebra K A] [IsGalois K A]

structure FixedPlaces (H : ColdPrice K) (A : Type) [Field A] [Algebra K A] where
  cold : ColdPrice A
  fixed : ExtendsCold H cold
  av : FinPlace K → AbsoluteValue A ℝ
  ultra : ∀ v, IsNonarchimedean (av v)
  above : ∀ v (x : K), av v (algebraMap K A x) = v.abv x

theorem PowerGap.fixed_places (hi : Complex.I ∈ K) (gap : PowerGap H (.mk K.subtype))
    (A : Type) [Field A] [Algebra K A] [IsGalois K A] : Nonempty (FixedPlaces H A) := by
  obtain ⟨Q,hQ⟩ := Extension.Dilation.cold_prescribed K A H
  have lift (v : FinPlace K) : ∃ w : AbsoluteValue A ℝ, IsNonarchimedean w ∧
      ∀ x : K, w (algebraMap K A x) = v.abv x := by
    obtain ⟨D,_⟩ := gap.localFormula hi (Layout.subsingle Plane Unit)
      (T := (1 : Unit → K)) one_ne_zero (fun _ => isIntegral_one) {v} one_pos
    let p : H.Sample (RingHom.id K) 1 v := D ⟨v, Finset.mem_singleton_self _⟩
    have e : p.av = v.abv := by
      apply AbsoluteValue.ext
      intro x
      simpa only [RingHom.id_apply, Real.rpow_one] using p.av_map x
    have R : PlanePrice v.abv := e ▸ p.price
    exact Extension.Exhaust.above A R v.isNontrivial
  choose w hw he using lift
  exact ⟨⟨Q,hQ,w,hw,he⟩⟩

namespace FixedPlaces
variable (C : FixedPlaces H A)

abbrev Draw (s : Finset (FinPlace K)) := ExtendedDraw H (fun v : s => C.av v)

theorem nontrivial (v : FinPlace K) : (C.av v).IsNontrivial := by
  obtain ⟨x,hx⟩ := v.isNontrivial.exists_abv_gt_one
  have h : 1 < C.av v (algebraMap K A x) := by rw [C.above]; exact hx
  refine ⟨algebraMap K A x, ?_, h.ne'⟩
  intro hz
  rw [hz, map_zero] at h
  exact (not_lt_of_ge zero_le_one) h

theorem simultaneous (hi : Complex.I ∈ K) (gap : PowerGap H (.mk K.subtype))
    (s : Finset (FinPlace K)) {I : Type} [Fintype I] [Nonempty I]
    (t : I → ℝ) (ht : ∀ i, 0 < t i) {X : I → Type} [∀ i, Finite (X i)]
    (L : ∀ i, Layout Plane (X i)) (T : ∀ i, X i → K) (hn : ∀ i, T i ≠ 0)
    (hint : ∀ i x, IsIntegral ℤ (T i x)) :
    ∃ P : Mixture (C.Draw s) (Fintype.card I), ∀ i,
      P.mean (fun p => ∑ v : s, v.val.place.weight *
        (C.cold.real (L i) (algebraMap K A ∘ T i) -
          (Temperature.price (p v).2.price (ht i)).real (L i) (algebraMap K A ∘ T i))) ≤
        t i * Price.arch (T i) :=
  gap.common_lifts hi C.fixed s (fun v => C.av v) (fun v => C.ultra v)
    (fun v => C.above v) t ht L T hn hint

end FixedPlaces
end FLT215

#print axioms FLT215.PowerGap.fixed_places
#print axioms FLT215.FixedPlaces.nontrivial
#print axioms FLT215.FixedPlaces.simultaneous
