import Align215
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic

/-! Transport an entire price, including the direct sum rule, along one
algebra automorphism. The automorphism is fixed before querying any table. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.Align
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor

variable {K A S X : Type} [Field K] [Field A] [Algebra K A]
  {W : Finset S → ℝ} {p q : AbsoluteValue A ℝ}

theorem pure_comp (σ : A ≃ₐ[K] A) {L : Layout S X} {f : X → A} (hf : L.Pure f) :
    L.Pure (σ ∘ f) := by
  obtain ⟨s,c,g,hl,he⟩ := hf
  refine ⟨s,σ c,fun i => σ ∘ g i,fun i x y h => congrArg σ (hl i x y h),?_⟩
  intro x
  simp only [Function.comp_apply,he,map_mul,map_prod]

def transport (P : Price W q) (σ : A ≃ₐ[K] A) (hσ : ∀ x, q (σ x) = p x) :
    Price W p where
  val L T := P.val L (σ ∘ T)
  ultra x y := by rw [← hσ,← hσ,← hσ,map_add]; exact P.ultra _ _
  val_eq_bot := by
    intro Z _ L T
    rw [P.val_eq_bot]
    simp only [funext_iff,Function.comp_apply,Pi.zero_apply,map_eq_zero_iff _ σ.injective]
  val_tmul L M T U := by
    have e : σ ∘ tmul T U = tmul (σ ∘ T) (σ ∘ U) := funext fun z => map_mul σ _ _
    rw [e,P.val_tmul]
  val_smul L c T := by
    have e : σ ∘ (c • T) = σ c • (σ ∘ T) := funext fun z => map_mul σ _ _
    rw [e,P.val_smul,hσ]
  mono_kernel := by
    intro Z Y _ _ L M T U f hf hi he
    refine P.mono_kernel (pure_comp σ hf) (fun i => (hσ _).le.trans (hi i)) ?_
    intro y
    simp only [Function.comp_apply,he,map_sum,map_mul]
  width_nonneg := P.width_nonneg
  width_singleton := P.width_singleton
  direct := by
    intro Z I _ _ s L T hs hL hb
    have e : σ ∘ (∑ i, T i) = ∑ i, σ ∘ T i := by
      funext z
      simp only [Function.comp_apply,Finset.sum_apply,map_sum]
    rw [e]
    apply P.direct hs hL
    intro a ha i j x y h hx hy
    exact hb a ha i j x y h (fun hz => hx ((congrArg σ hz).trans (map_zero σ)))
      (fun hz => hy ((congrArg σ hz).trans (map_zero σ)))

theorem transport_old (P : Price W q) (σ : A ≃ₐ[K] A) (hσ : ∀ x, q (σ x) = p x)
    [Finite X] (L : Layout S X) (T : X → K) :
    (transport P σ hσ).val L (algebraMap K A ∘ T) = P.val L (algebraMap K A ∘ T) := by
  change P.val L (σ ∘ (algebraMap K A ∘ T)) = _
  exact congrArg (P.val L) (funext fun x => σ.commutes (T x))

theorem prescribed [FiniteDimensional K A] [IsGalois K A]
    {v : AbsoluteValue K ℝ} (R : Price W v) (hv : v.IsNontrivial)
    (hp : IsNonarchimedean p) (ep : ∀ a, p (algebraMap K A a) = v a)
    (P : Price W q) (eq : ∀ a, q (algebraMap K A a) = v a)
    (old : ∀ {Z : Type} [Finite Z] (L : Layout S Z) (T : Z → K),
      P.val L (algebraMap K A ∘ T) = R.val L T) :
    ∃ Q : Price W p, ∀ {Z : Type} [Finite Z] (L : Layout S Z) (T : Z → K),
      Q.val L (algebraMap K A ∘ T) = R.val L T := by
  obtain ⟨σ,hσ⟩ := conjugate v hv p q hp P.ultra ep eq
  refine ⟨transport P σ hσ,?_⟩
  intro Z _ L T
  exact (transport_old P σ hσ L T).trans (old L T)

end FLT215.Align

#print axioms FLT215.Align.transport_old
#print axioms FLT215.Align.prescribed
