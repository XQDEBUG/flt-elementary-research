import RearChange215

/-! One reference approximation for both states, with a temperature
chosen after the entire finite list, including the altered records. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.FixedPlaces
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith
open Tables Tables.GridFinite
open scoped Classical

variable {K : Subfield ℂ} [NumberField K] {H : ColdPrice K}
  {A : Type} [Field A] [Algebra K A] [IsGalois K A] [IsAlgClosed A]
  [Subsingleton (NumberField.InfinitePlace K)] (C : FixedPlaces H A)
  {M : ℕ} [NeZero M] {ζ : A}
  {I : Type} [Fintype I] [Nonempty I] {X : I → Type} [∀ i, Finite (X i)]
  {r D : I → ℕ}

theorem rear_auxiliary (hi : Complex.I ∈ K) (gap : PowerGap H (.mk K.subtype))
    (ρ : A →+* ℂ) (hζ : IsPrimitiveRoot ζ M) (v : FinPlace K)
    (F : ∀ i, LabelTable K ζ M (X i) (r i)) (B : ∀ i, RearPath (F i))
    (hf : ∀ i, (F i).poly ≠ 0) (hd : ∀ i, Degree (F i).poly (D i))
    (z : ∀ i, Fin (r i) → ℝ) (L : I → ℝ)
    (hb : ∀ i, TorusBound ρ (F i).poly 0 (L i)) (hz : ∀ i, (B i).Valid (z i))
    {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ) :
    ∃ (t : ℝ) (ht : 0 < t) (p : C.Draw {v}), t < τ ∧
      (∑ i, C.rearLoss (B i) (D i) (z i) ht p (single v)) < ε ∧
      (∀ i, 0 ≤ C.rearLoss (B i) (D i) (z i) ht p (single v)) ∧
      ∀ (c : I → ℝ) (b : ℝ), 0 ≤ b → (∀ i, |c i| ≤ b) →
        |∑ i, c i * C.rearLoss (B i) (D i) (z i) ht p (single v)| ≤ b * ε := by
  obtain ⟨t,ht,ht',hL⟩ := Mixture.small_temperature v.place.weight_pos hε hτ L
  obtain ⟨P,hP⟩ := C.rear_change hi gap ρ hζ v F B hf hd z (fun _ => 0) (fun _ => t)
    (fun _ => ht) L hb hz (fun i => by simpa only [smul_zero,add_zero] using hz i) {v}
  let f (i : I) (p : C.Draw {v}) := C.rearLoss (B i) (D i) (z i) ht p (single v)
  have hf' (i : I) : P.mean (fun p => v.place.weight * f i p) ≤ t * L i := by
    simpa only [Finset.sum_singleton,smul_zero,add_zero,sub_self] using hP i {single v}
  obtain ⟨p,hp⟩ := P.select_total f _ _ ε v.place.weight_pos hf' hL
  have hn (i) : 0 ≤ f i p := C.rearLoss_nonneg hi gap ρ hζ v (B i) (hf i) (hd i) (hz i) p (single v) ht
  exact ⟨t,ht,p,ht',hp,hn,fun c b hb hc => reference_error p f c b ε hb hc hn hp.le⟩

end FLT215.FixedPlaces

#print axioms FLT215.FixedPlaces.rear_auxiliary
