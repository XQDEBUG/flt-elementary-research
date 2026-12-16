import RearPath215
import RearMixture215
import WeightChange215

/-! The rear-subtracted change of weights. The same limiting mixture
works for the whole family and all subsets of its places. -/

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
  {X : Type} [Finite X] {r D : ℕ} {F : LabelTable K ζ M X r}

def rearLoss (B : RearPath F) (D : ℕ) (z : Fin r → ℝ) {t : ℝ} (ht : 0 < t)
    (p : C.Draw s) (a : s) : ℝ := B.value C.cold.toPrice D z -
      B.value (Temperature.price (p a).2.price ht) D z

theorem warm_limits (F : LabelTable K ζ M X r) (hf : F.poly ≠ 0) (hd : Degree F.poly D)
    (p : C.Draw s) (a : s) {t : ℝ} (ht : 0 < t) (z : Fin r → ℝ) (f : Plane → Plane) :
    F.HasLimit (Temperature.price (p a).2.price ht) D f z :=
  ((polynomial_spec (Temperature.price (p a).2.price ht) (C.thermal_nontrivial p a ht)
    (F.place f).sites_nonempty (F.place f).cover hf hd).2.2.1 z).tendsto

variable [Subsingleton (NumberField.InfinitePlace K)]
  (hi : Complex.I ∈ K) (gap : PowerGap H (.mk K.subtype))
  (ρ : A →+* ℂ) (hζ : IsPrimitiveRoot ζ M) (v : FinPlace K)

include hi gap ρ hζ v in
theorem cold_limits (F : LabelTable K ζ M X r) (hf : F.poly ≠ 0) (hd : Degree F.poly D)
    (z : Fin r → ℝ) (f : Plane → Plane) : F.HasLimit C.cold.toPrice D f z :=
  (C.cold_grid hi gap ρ hζ v (F.place f) hf hd z).tendsto

include hi gap ρ hζ v in
theorem rearLoss_nonneg (B : RearPath F) (hf : F.poly ≠ 0) (hd : Degree F.poly D)
    {z : Fin r → ℝ} (hz : B.Valid z) (p : C.Draw s) (a : s) {t : ℝ} (ht : 0 < t) :
    0 ≤ C.rearLoss B D z ht p a := by
  refine sub_nonneg.mpr (le_of_tendsto_of_tendsto'
    (B.tends _ hf hd hz (C.warm_limits F hf hd p a ht z))
    (B.tends _ hf hd hz (C.cold_limits hi gap ρ hζ v F hf hd z)) (fun R => ?_))
  exact sub_le_sub (C.polynomial_dominance hi gap ρ hζ v (F.place (B.point R)) hf hd p a ht z) le_rfl

variable {I : Type} [Fintype I] [Nonempty I] {Y : I → Type} [∀ i, Finite (Y i)]
  {m N : I → ℕ} (T : ∀ i, LabelTable K ζ M (Y i) (m i)) (B : ∀ i, RearPath (T i))
  (hf : ∀ i, (T i).poly ≠ 0) (hd : ∀ i, Degree (T i).poly (N i))
  (z y : ∀ i, Fin (m i) → ℝ) (t : I → ℝ) (ht : ∀ i, 0 < t i)
  (L : I → ℝ) (hb : ∀ i, TorusBound ρ (T i).poly (y i) (L i))
  (hz : ∀ i, (B i).Valid (z i)) (hy : ∀ i, (B i).Valid (z i + t i • y i))

include hi gap hζ v hf hd hb hz hy in
theorem rear_change (s : Finset (FinPlace K)) :
    ∃ Q : Mixture (C.Draw s) (Fintype.card I), ∀ i, ∀ keep : Finset s,
      Q.mean (fun p => ∑ a ∈ keep, a.val.place.weight * C.rearLoss (B i) (N i) (z i) (ht i) p a) +
      ((B i).value C.cold.toPrice (N i) (z i) -
        (B i).value C.cold.toPrice (N i) (z i + t i • y i)) ≤ t i * L i := by
  let u := Ultrafilter.of (atTop : Filter ℝ)
  choose P hP using fun R : ℝ => C.change_weights hi gap ρ hζ v
    (fun i => (T i).place ((B i).point R)) hf hd z y t ht L hb s
  obtain ⟨Q,hQ⟩ := C.compact u P
  refine ⟨Q,fun i keep => ?_⟩
  have cold (w) (hw : (B i).Valid w) := (B i).tends C.cold.toPrice (hf i) (hd i) hw
    (C.cold_limits hi gap ρ hζ v (T i) (hf i) (hd i) w)
  let U (p : C.Draw s) (a : s) := Temperature.price (p a).2.price (ht i)
  have warm (p : C.Draw s) (a : s) := C.warm_limits (T i) (hf i) (hd i) p a (ht i) (z i)
  refine Mixture.rear_passage P Q (C.Converges u) (u := u) (Ultrafilter.of_le atTop) hQ keep
    (fun a => a.val.place.weight) (fun a => a.val.place.weight_pos.le)
    (fun p a => (B i).net (U p a) (N i) (z i)) (fun p a => (B i).value (U p a) (N i) (z i))
    _ _ _ _ _ (cold _ (hz i)) (cold _ (hy i))
    (fun p a => (B i).decreasing _ (hf i) (hd i) (hz i) (warm p a)) ?_
    (fun p a => (B i).tends _ (hf i) (hd i) (hz i) (warm p a)) ?_
  · intro p q h a R _
    exact (h.polynomial a (ht i) ((T i).layout.map ((B i).point R)) (hf i) (hd i)
      (tendsto_const_nhds (x := z i))).sub_const (R * (B i).word.rate)
  · intro R _
    simp only [RearPath.net,sub_sub_sub_cancel_right]
    exact hP R i keep

end FLT215.FixedPlaces

#print axioms FLT215.FixedPlaces.warm_limits
#print axioms FLT215.FixedPlaces.cold_limits
#print axioms FLT215.FixedPlaces.rearLoss_nonneg
#print axioms FLT215.FixedPlaces.rear_change
