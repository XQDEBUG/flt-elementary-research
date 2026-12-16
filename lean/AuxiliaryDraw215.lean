import ProjectedLimit215

/-! Select a single low-temperature draw on a whole finite list, with
a prescribed upper bound for its temperature and its total loss. -/

set_option autoImplicit false
noncomputable section
namespace FLT215
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith
open scoped Classical

namespace Mixture
variable {Ω : Type*} {m : ℕ} {I : Type} [Fintype I]

theorem select_total (P : Mixture Ω m) (f : I → Ω → ℝ) (b : I → ℝ) (a ε : ℝ)
    (ha : 0 < a) (hf : ∀ i, P.mean (fun p => a * f i p) ≤ b i)
    (hb : ∑ i, b i < a * ε) : ∃ p : Ω, ∑ i, f i p < ε := by
  by_contra! h
  apply hb.not_ge
  calc
    _ = ∑ d, P.weight d * (a * ε) := by rw [← Finset.sum_mul,P.total,one_mul]
    _ ≤ ∑ d, P.weight d * (a * ∑ i, f i (P.point d)) :=
      Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (h _) ha.le) (P.pos d).le
    _ = ∑ i, P.mean (fun p => a * f i p) := by
      simp only [mean,Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ ∑ i, b i := Finset.sum_le_sum fun i _ => hf i

theorem small_temperature {a ε τ : ℝ} (ha : 0 < a) (hε : 0 < ε) (hτ : 0 < τ) (B : I → ℝ) :
    ∃ t : ℝ, 0 < t ∧ t < τ ∧ ∑ i, t * B i < a * ε := by
  let b := |∑ i, B i| + 1
  have hp : 0 < b := by unfold b; positivity
  obtain ⟨t,ht,h⟩ := exists_between (lt_min hτ (div_pos (mul_pos ha hε) hp))
  refine ⟨t,ht,(lt_min_iff.mp h).1,?_⟩
  rw [← Finset.mul_sum]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) ht.le)
    ((lt_div_iff₀ hp).mp (lt_min_iff.mp h).2)
end Mixture

namespace FixedPlaces
variable {K : Subfield ℂ} [NumberField K] {H : ColdPrice K}
  {A : Type} [Field A] [Algebra K A] [IsGalois K A] [Subsingleton (NumberField.InfinitePlace K)]
  (C : FixedPlaces H A) {M : ℕ} [NeZero M] {ζ : A}
  {I : Type} [Fintype I] [Nonempty I] {X : I → Type} [∀ i, Finite (X i)]

abbrev single (v : FinPlace K) : ({v} : Finset (FinPlace K)) := ⟨v,Finset.mem_singleton_self _⟩

theorem auxiliary (hi : Complex.I ∈ K) (gap : PowerGap H (.mk K.subtype))
    (ρ : A →+* ℂ) (hζ : IsPrimitiveRoot ζ M) (v : FinPlace K)
    (U : ∀ i, Fourier.Orbit K ζ M (X i)) {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ) :
    ∃ (t : ℝ) (ht : 0 < t) (p : C.Draw {v}), t < τ ∧
      (∑ i, C.loss (U i) ht p (single v)) < ε ∧
      ∀ i, 0 ≤ C.loss (U i) ht p (single v) ∧ C.loss (U i) ht p (single v) < ε := by
  obtain ⟨t,ht,ht',hb⟩ := Mixture.small_temperature v.place.weight_pos hε hτ
    (fun i => Real.log ((U i).magnitude ρ))
  obtain ⟨P,hP⟩ := C.projected_exact hi gap ρ hζ {v} U (fun _ => t) (fun _ => ht)
  let f (i : I) (p : C.Draw {v}) := C.loss (U i) ht p (single v)
  have hf (i) : P.mean (fun p => v.place.weight * f i p) ≤ t * Real.log ((U i).magnitude ρ) := by
    simpa only [Finset.sum_singleton] using hP i {single v}
  obtain ⟨p,hp⟩ := P.select_total f _ _ ε v.place.weight_pos hf hb
  have hn (i) : 0 ≤ f i p :=
    sub_nonneg.mpr ((U i).upper hζ C.fixed (p (single v)).2 ht)
  exact ⟨t,ht,p,ht',hp,fun i => ⟨hn i,(Finset.single_le_sum (f := fun j => f j p)
    (fun j _ => hn j) (Finset.mem_univ i)).trans_lt hp⟩⟩

end FixedPlaces
end FLT215

#print axioms FLT215.Mixture.select_total
#print axioms FLT215.Mixture.small_temperature
#print axioms FLT215.FixedPlaces.auxiliary
