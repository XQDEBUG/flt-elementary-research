import FourierPrices215
import ColdLimit215
import Temperature215
import OAI.NumberTheory.Transcendence.Arith.Place.Value

/-! The same extensions at all powers, labels and positive temperatures.
Domination on the extension is proved only for the specified label orbits. -/

set_option autoImplicit false
noncomputable section
namespace FLT215
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith
open scoped Classical NumberField

variable {K A X : Type} [Field K] [Field A] [Algebra K A] [NumberField K]
  {H : ColdPrice K} {Q : ColdPrice A} {v : FinPlace K} {w : AbsoluteValue A ℝ}

def ExtendsCold (H : ColdPrice K) (Q : ColdPrice A) : Prop :=
  ∀ {Y : Type} [Finite Y] (L : Layout Plane Y) (U : Y → K),
    Q.val L (algebraMap K A ∘ U) = H.val L U

structure Lifted (D : H.Sample (RingHom.id K) 1 v) (w : AbsoluteValue A ℝ) where
  price : PlanePrice w
  fixed {Y : Type} [Finite Y] (L : Layout Plane Y) (U : Y → K) :
    price.val L (algebraMap K A ∘ U) = D.price.val L U

namespace Lifted

theorem exists_lift [IsGalois K A] (D : H.Sample (RingHom.id K) 1 v)
    (hw : IsNonarchimedean w) (he : ∀ x : K, w (algebraMap K A x) = v.abv x) :
    Nonempty (Lifted D w) := by
  have h (x : K) : w (algebraMap K A x) = D.av x := by
    have e := D.av_map x
    rw [Real.rpow_one] at e
    exact (he x).trans e.symm
  obtain ⟨P,hP⟩ := Extension.galois_prescribed D.price w hw h
  exact ⟨⟨P,hP⟩⟩

variable {D : H.Sample (RingHom.id K) 1 v} (P : Lifted D w)
  (hq : ExtendsCold H Q) {t : ℝ} (ht : 0 < t) [Finite X]

include hq in
theorem fixed_loss (L : Layout Plane X) (U : X → K) :
    Q.real L (algebraMap K A ∘ U) - (Temperature.price P.price ht).real L (algebraMap K A ∘ U) =
      H.real L U - (Temperature.sample ht D).price.real L U := by
  rw [Temperature.real_price, Temperature.loss, Temperature.cold_real ht Q L]
  unfold FlexPrice.real
  rw [hq, P.fixed, mul_sub]

def coeffMap (K A : Type) [Field K] [Field A] [Algebra K A] [NumberField K] : 𝓞 K →+* A :=
  (algebraMap K A).comp (algebraMap (𝓞 K) K)

omit [Finite X] in
theorem descend {U : X → A} (hu : ∀ x, U x ∈ (coeffMap K A).range) :
    ∃ T : X → K, (∀ x, IsIntegral ℤ (T x)) ∧ algebraMap K A ∘ T = U := by
  choose B hB using fun x => RingHom.mem_range.mp (hu x)
  exact ⟨fun x => algebraMap (𝓞 K) K (B x), fun x => (B x).isIntegral_coe, funext hB⟩

include hq in
theorem integral_upper (L : Layout Plane X) (U : X → A)
    (hu : ∀ x, U x ∈ (coeffMap K A).range) :
    (Temperature.price P.price ht).val L U ≤ Q.val L U := by
  obtain ⟨T,hT,rfl⟩ := descend hu
  change scaleBot t (P.price.val (L.map (t⁻¹ • ·)) _) ≤ _
  rw [P.fixed, hq]
  have hi := D.upper (L.map (t⁻¹ • ·)) (T := T)
    (fun x => abv_le_one_of_isIntegral D.price.ultra (hT x))
  refine (scaleBot_mono ht.le hi).trans_eq ?_
  rw [H.hom _ _ (inv_pos.mpr ht), scaleBot_scaleBot, mul_inv_cancel₀ ht.ne', scaleBot_one]

open Fourier
variable {M : ℕ} [NeZero M] {ζ : A} {σ : Type}

include hq in
theorem coefficient_upper (hζ : IsPrimitiveRoot ζ M) (L : Layout Plane X)
    (F : X → MvPolynomial σ (Polynomial (𝓞 K))) (e : (ZMod M)ˣ → Equiv.Perm X)
    (loc : ∀ h, L.Local L (e h))
    (he : ∀ h x, MvPolynomial.map (Polynomial.eval₂RingHom (coeffMap K A) (phase ζ h)) (F x) =
      MvPolynomial.map (Polynomial.eval₂RingHom (coeffMap K A) ζ) (F (e h x)))
    (d : σ →₀ ℕ) (k : ℕ) :
    let U := substitutedCoeff (M := M) (coeffMap K A) ζ F d k 1
    (Temperature.price P.price ht).real (L.pow k) U ≤ Q.real (L.pow k) U := by
  intro U
  by_cases hn : U = 0
  · simp [hn]
  let s := insert (0 : Plane) L.finite_supp.toFinset
  have hs : s.Nonempty := Finset.insert_nonempty ..
  have hl : (L.pow k).supp ⊆ s := (L.supp_pow k).trans (fun _ hx =>
    Finset.mem_insert_of_mem (L.finite_supp.mem_toFinset.mpr hx))
  refine projected_dominance hζ (substitutedCoeff (M := M) (coeffMap K A) ζ F d k)
    (L.pow k) (Temperature.price P.price ht) hs hl Q.toPrice hn ?_ ?_
  · intro h
    refine ⟨(Equiv.refl (Fin k)).arrowCongr (e h), ?_,
      substitutedCoeff_perm hζ _ F e he d k h⟩
    exact fun a x y hxy i => loc h a (hxy i)
  · intro N j
    exact integral_upper P hq ht _ _ (coeff_projection_mem hζ _ F d k N j)

end Lifted
end FLT215

#print axioms FLT215.Lifted.exists_lift
#print axioms FLT215.Lifted.fixed_loss
#print axioms FLT215.Lifted.integral_upper
#print axioms FLT215.Lifted.coefficient_upper
