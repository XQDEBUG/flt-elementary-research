import WeightStep215

/-! One change of weights on an arbitrary nonempty finite family of
labelled tables. The temperature and all polynomial parameters may vary
with an occurrence. The mixture is independent of the retained subsets. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.FixedPlaces
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith
open Tables Tables.GridFinite Filter Topology
open scoped Classical

variable {K : Subfield ℂ} [NumberField K] {H : ColdPrice K}
  {A : Type} [Field A] [Algebra K A] [IsGalois K A] [IsAlgClosed A]
  (C : FixedPlaces H A) {M : ℕ} [NeZero M] {ζ : A} {s : Finset (FinPlace K)}

theorem Converges.scores {C : FixedPlaces H A} {u : Ultrafilter ℕ}
    {p : ℕ → C.Draw s} {q : C.Draw s} (h : C.Converges u p q)
    (hu : (u : Filter ℕ) ≤ atTop) {X : Type} [Finite X] {r D : ℕ}
    (F : LabelTable K ζ M X r) (hf : F.poly ≠ 0) (hd : Degree F.poly D)
    (a : s) {t : ℝ} (ht : 0 < t) (z : Fin r → ℝ) :
    Tendsto (fun n => score (Temperature.price (p n a).2.price ht).toFlexPrice
        F.layout F.poly D (n+1) z) u
      (𝓝 (polynomialPrice (Temperature.price (q a).2.price ht).toFlexPrice F.layout F.poly D z)) := by
  have he := ((gridError_tendsto (Flat.width F.sites) r D).comp
    (tendsto_add_atTop_nat 1)).mono_left hu
  have hl := h.polynomial a ht F.layout hf hd (tendsto_const_nhds (x := z))
  have lo := hl.sub he
  have hi := hl.add he
  rw [sub_zero] at lo
  rw [add_zero] at hi
  have hb (n : ℕ) := abs_le.mp (((polynomial_spec (Temperature.price (p n a).2.price ht)
    (C.thermal_nontrivial (p n) a ht) F.sites_nonempty F.cover hf hd).2.2.1 z).bound
      (n+1) (Nat.succ_pos n))
  apply lo.squeeze hi
  · intro n
    simp only [Function.comp_apply]
    linarith only [(hb n).1]
  · intro n
    simp only [Function.comp_apply]
    linarith only [(hb n).2]

variable [Subsingleton (NumberField.InfinitePlace K)]
  (hi : Complex.I ∈ K) (gap : PowerGap H (.mk K.subtype))
  (ρ : A →+* ℂ) (hζ : IsPrimitiveRoot ζ M) (v : FinPlace K)
  {I : Type} [Fintype I] [Nonempty I] {X : I → Type} [∀ i, Finite (X i)]
  {r D : I → ℕ} (F : ∀ i, LabelTable K ζ M (X i) (r i))
  (hf : ∀ i, (F i).poly ≠ 0) (hd : ∀ i, Degree (F i).poly (D i))
  (z y : ∀ i, Fin (r i) → ℝ) (t : I → ℝ) (ht : ∀ i, 0 < t i)
  (L : I → ℝ) (hb : ∀ i, TorusBound ρ (F i).poly (y i) (L i))

include hi gap hζ hf hd hb in
theorem at_power (s : Finset (FinPlace K)) (k : ℕ) (hk : 0 < k) :
    ∃ P : Mixture (C.Draw s) (Fintype.card I), ∀ i, ∀ keep : Finset s,
      P.mean (fun p => ∑ a ∈ keep, a.val.place.weight * C.scoreLoss (F i) (D i) k (z i) (ht i) p a) +
      (score C.cold.toFlexPrice (F i).layout (F i).poly (D i) k (z i) -
        score C.cold.toFlexPrice (F i).layout (F i).poly (D i) k (z i + t i • y i)) ≤ t i * L i := by
  choose e he using fun i => (F i).maximizing C.cold.toFlexPrice (z i) (hf i) (hd i) k
  obtain ⟨P,hP⟩ := C.projected_exact hi gap ρ hζ s (fun i => (F i).orbit hζ (e i)) t ht
  exact ⟨P,fun i keep => C.transfer_at_max (F i) ρ hζ (hd i) (z i) (y i) (ht i) (hb i)
    (e i) (he i) hk P keep (hP i keep)⟩

include hi gap hζ v hf hd hb in
theorem change_weights (s : Finset (FinPlace K)) :
    ∃ Q : Mixture (C.Draw s) (Fintype.card I), ∀ i, ∀ keep : Finset s,
      Q.mean (fun p => ∑ a ∈ keep, a.val.place.weight * C.polyLoss (F i) (D i) (z i) (ht i) p a) +
      (polynomialPrice C.cold.toFlexPrice (F i).layout (F i).poly (D i) (z i) -
        polynomialPrice C.cold.toFlexPrice (F i).layout (F i).poly (D i) (z i + t i • y i)) ≤
        t i * L i := by
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have hu : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  choose P hP using fun n : ℕ => C.at_power hi gap ρ hζ F hf hd z y t ht L hb s (n+1) (Nat.succ_pos n)
  obtain ⟨Q,hQ⟩ := C.compact u P
  refine ⟨Q,fun i keep => ?_⟩
  have cold (w : Fin (r i) → ℝ) := ((C.cold_grid hi gap ρ hζ v (F i) (hf i) (hd i) w).tendsto.comp
    (tendsto_add_atTop_nat 1)).mono_left hu
  have hm := hQ (fun n p => ∑ a ∈ keep, a.val.place.weight *
      C.scoreLoss (F i) (D i) (n+1) (z i) (ht i) p a)
    (fun p => ∑ a ∈ keep, a.val.place.weight * C.polyLoss (F i) (D i) (z i) (ht i) p a)
    (fun p q h => tendsto_finsetSum keep fun a _ => ((cold (z i)).sub
      (h.scores hu (F i) (hf i) (hd i) a (ht i) (z i))).const_mul a.val.place.weight)
  exact le_of_tendsto (hm.add ((cold (z i)).sub (cold (z i + t i • y i))))
    (.of_forall fun n => hP n i keep)

end FLT215.FixedPlaces

#print axioms FLT215.FixedPlaces.Converges.scores
#print axioms FLT215.FixedPlaces.at_power
#print axioms FLT215.FixedPlaces.change_weights
