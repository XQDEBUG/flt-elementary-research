import FixedPlaces215
import ProjectedTest215

/-! One Fourier projection per occurrence, then one mixture for the
whole list. Each occurrence can use its own temperature and place set. -/

set_option autoImplicit false
noncomputable section
namespace FLT215
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith
open scoped Classical

namespace Mixture
variable {Ω : Type*} {m : ℕ} (P : Mixture Ω m) {V : Type} [Fintype V]

theorem weighted_transfer (mass : V → ℝ) (hm : ∀ v, 0 ≤ mass v)
    (f g : Ω → V → ℝ) (n a b : ℝ) (h : ∀ p v, n * f p v ≤ g p v + a)
    (hg : P.mean (fun p => ∑ v, mass v * g p v) ≤ b) :
    n * P.mean (fun p => ∑ v, mass v * f p v) ≤ b + (∑ v, mass v) * a := by
  have point (p : Ω) : n * (∑ v, mass v * f p v) ≤
      (∑ v, mass v * g p v) + (∑ v, mass v) * a := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [mul_left_comm n, ← mul_add]
    exact mul_le_mul_of_nonneg_left (h p v) (hm v)
  unfold mean at hg ⊢
  rw [Finset.mul_sum]
  refine le_trans (b := ∑ d, P.weight d * ((∑ v, mass v * g (P.point d) v) +
      (∑ v, mass v) * a)) ?_ ?_
  · refine Finset.sum_le_sum fun d _ => ?_
    rw [mul_left_comm n]
    exact mul_le_mul_of_nonneg_left (point _) (P.pos d).le
  · simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, P.total, one_mul]
    exact add_le_add hg le_rfl

theorem restrict_mean (mass : V → ℝ) (hm : ∀ v, 0 ≤ mass v)
    (f : Ω → V → ℝ) (hf : ∀ p v, 0 ≤ f p v) (s : Finset V) :
    P.mean (fun p => ∑ v ∈ s, mass v * f p v) ≤ P.mean (fun p => ∑ v, mass v * f p v) := by
  refine Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left ?_ (P.pos d).le
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
    (fun v _ _ => mul_nonneg (hm v) (hf _ v))

end Mixture

namespace FixedPlaces
variable {K : Subfield ℂ} [NumberField K] {H : ColdPrice K}
  {A : Type} [Field A] [Algebra K A] [IsGalois K A] (C : FixedPlaces H A)
  {M : ℕ} [NeZero M] {ζ : A} {s : Finset (FinPlace K)}

def loss {X : Type} [Finite X] (U : Fourier.Orbit K ζ M X) {t : ℝ} (ht : 0 < t)
    (p : C.Draw s) (v : s) : ℝ := C.cold.real U.layout (U.table 1) -
      (Temperature.price (p v).2.price ht).real U.layout (U.table 1)

theorem projected [Subsingleton (NumberField.InfinitePlace K)]
    (hi : Complex.I ∈ K) (gap : PowerGap H (.mk K.subtype))
    (ρ : A →+* ℂ) (hζ : IsPrimitiveRoot ζ M) (s : Finset (FinPlace K))
    {I : Type} [Fintype I] [Nonempty I] {X : I → Type} [∀ i, Finite (X i)]
    (U : ∀ i, Fourier.Orbit K ζ M (X i)) (t : I → ℝ) (ht : ∀ i, 0 < t i)
    (N : ℕ) (hn : 0 < N) :
    ∃ P : Mixture (C.Draw s) (Fintype.card I), ∀ i, ∀ keep : Finset s,
      P.mean (fun p => ∑ v ∈ keep, v.val.place.weight * C.loss (U i) (ht i) p v) ≤
        t i * Real.log ((U i).magnitude ρ) +
          (t i + 2 * Flat.width (U i).sites * (∑ v : s, v.val.place.weight)) * Real.log M / N := by
  choose T hnz hint hproj hgap using fun i => (U i).select hζ C.cold N
  obtain ⟨P,hP⟩ := C.simultaneous hi gap s t ht (fun i => (U i).layout.pow N) T hnz hint
  refine ⟨P,fun i keep => ?_⟩
  let mass (v : s) := v.val.place.weight
  have hm (v : s) : 0 ≤ mass v := v.val.place.weight_pos.le
  let f : C.Draw s → s → ℝ := C.loss (U i) (ht i)
  let g (p : C.Draw s) (v : s) := C.cold.real ((U i).layout.pow N) (algebraMap K A ∘ T i) -
    (Temperature.price (p v).2.price (ht i)).real ((U i).layout.pow N) (algebraMap K A ∘ T i)
  have hf (p : C.Draw s) (v : s) : 0 ≤ f p v :=
    sub_nonneg.mpr ((U i).upper hζ C.fixed (p v).2 (ht i))
  refine (P.restrict_mean mass hm f hf keep).trans ?_
  have h := P.weighted_transfer mass hm f g N (2 * (U i).fee) (t i * Price.arch (T i))
    (fun p v => hgap i (Temperature.price (p v).2.price (ht i))) (hP i)
  have ha := mul_le_mul_of_nonneg_left ((U i).arch_bound hζ ρ (hnz i) (hproj i)) (ht i).le
  have hn' : 0 < (N : ℝ) := Nat.cast_pos.mpr hn
  apply (mul_le_mul_iff_right₀ hn').mp
  refine h.trans ((add_le_add ha le_rfl).trans_eq ?_)
  rw [mul_add (N : ℝ), mul_div_cancel₀ _ hn'.ne']
  unfold Fourier.Orbit.fee mass
  ring

end FixedPlaces
end FLT215

#print axioms FLT215.Mixture.weighted_transfer
#print axioms FLT215.Mixture.restrict_mean
#print axioms FLT215.FixedPlaces.projected
