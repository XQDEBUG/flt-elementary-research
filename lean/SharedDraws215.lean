import Scores215
import Lifted215

/-! A single finite mixture of temperature-one draws on the original
field, with a prescribed prolongation at each place. The positions and
temperatures may vary across the finite list, including repetitions. -/

set_option autoImplicit false
noncomputable section
namespace FLT215
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith
open scoped Classical

variable {K : Subfield ℂ} [NumberField K] {H : ColdPrice K}
  {I : Type} [Fintype I] [Nonempty I]

theorem PowerGap.common_temperatures (hi : Complex.I ∈ K)
    (gap : PowerGap H (.mk K.subtype)) (s : Finset (FinPlace K))
    (t : I → ℝ) (ht : ∀ i, 0 < t i)
    {X : I → Type} [∀ i, Finite (X i)] (L : ∀ i, Layout Plane (X i))
    (T : ∀ i, X i → K) (hn : ∀ i, T i ≠ 0) (hint : ∀ i x, IsIntegral ℤ (T i x)) :
    ∃ P : Mixture ((v : s) → H.Sample (RingHom.id K) 1 v) (Fintype.card I),
      ∀ i, P.mean (fun p => ∑ v : s, v.val.place.weight *
        (H.real (L i) (T i) - (Temperature.sample (ht i) (p v)).price.real (L i) (T i))) ≤
        t i * Price.arch (T i) := by
  let L' (i : I) := (L i).map ((t i)⁻¹ • ·)
  obtain ⟨P,hP⟩ := gap.common_samples hi s one_pos L' T hn hint
  refine ⟨P,fun i => ?_⟩
  have h := hP i
  rw [one_mul] at h
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (ht i).le)
  unfold Mixture.mean
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [mul_left_comm (t i)]
  refine congrArg (fun z => P.weight d * z) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Temperature.loss, mul_left_comm (t i)]

variable {A : Type} [Field A] [Algebra K A] [IsGalois K A]

abbrev ExtendedDraw (H : ColdPrice K) {s : Finset (FinPlace K)}
    (w : s → AbsoluteValue A ℝ) :=
  (v : s) → Σ D : H.Sample (RingHom.id K) 1 v, Lifted D (w v)

theorem PowerGap.common_lifts (hi : Complex.I ∈ K)
    (gap : PowerGap H (.mk K.subtype)) {Q : ColdPrice A} (hq : ExtendsCold H Q)
    (s : Finset (FinPlace K)) (w : s → AbsoluteValue A ℝ)
    (hw : ∀ v, IsNonarchimedean (w v)) (he : ∀ v (x : K), w v (algebraMap K A x) = v.val.abv x)
    (t : I → ℝ) (ht : ∀ i, 0 < t i)
    {X : I → Type} [∀ i, Finite (X i)] (L : ∀ i, Layout Plane (X i))
    (T : ∀ i, X i → K) (hn : ∀ i, T i ≠ 0) (hint : ∀ i x, IsIntegral ℤ (T i x)) :
    ∃ P : Mixture (ExtendedDraw H w) (Fintype.card I),
      ∀ i, P.mean (fun p => ∑ v : s, v.val.place.weight *
        (Q.real (L i) (algebraMap K A ∘ T i) -
          (Temperature.price (p v).2.price (ht i)).real (L i) (algebraMap K A ∘ T i))) ≤
        t i * Price.arch (T i) := by
  obtain ⟨P,hP⟩ := gap.common_temperatures hi s t ht L T hn hint
  let ext (d : Fin P.n) (v : s) := Classical.choice (Lifted.exists_lift (P.point d v) (hw v) (he v))
  let point : Fin P.n → ExtendedDraw H w := fun d v => ⟨P.point d v,ext d v⟩
  refine ⟨⟨P.n,P.size,P.weight,P.pos,P.total,point⟩,fun i => ?_⟩
  refine le_trans (le_of_eq ?_) (hP i)
  unfold Mixture.mean
  refine Finset.sum_congr rfl fun d _ => congrArg (fun z => P.weight d * z) ?_
  refine Finset.sum_congr rfl fun v _ => congrArg (fun z => v.val.place.weight * z) ?_
  exact (ext d v).fixed_loss hq (ht i) (L i) (T i)

end FLT215

#print axioms FLT215.PowerGap.common_temperatures
#print axioms FLT215.PowerGap.common_lifts
