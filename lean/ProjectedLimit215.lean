import ProjectedDraws215
import DrawLimit215
import MixtureLimit215

/-! Remove the projection error with one limiting distribution for all
temperatures, tables and retained subsets of places. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.FixedPlaces
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith
open Filter Topology
open scoped Classical

variable {K : Subfield ℂ} [NumberField K] {H : ColdPrice K}
  {A : Type} [Field A] [Algebra K A] (C : FixedPlaces H A)
  {M : ℕ} [NeZero M] {ζ : A} {s : Finset (FinPlace K)}

theorem compact {J : Type*} (u : Ultrafilter J) {m : ℕ} (P : J → Mixture (C.Draw s) m) :
    ∃ Q : Mixture (C.Draw s) m, ∀ (f : J → C.Draw s → ℝ) (g : C.Draw s → ℝ),
      (∀ p q, C.Converges u p q → Tendsto (fun i => f i (p i)) u (𝓝 (g q))) →
      Tendsto (fun i => (P i).mean (f i)) u (𝓝 (Q.mean g)) :=
  Mixture.compact u (C.Converges u) (C.limit u) P

variable [IsGalois K A] [Subsingleton (NumberField.InfinitePlace K)]
  (hi : Complex.I ∈ K) (gap : PowerGap H (.mk K.subtype))
  (ρ : A →+* ℂ) (hζ : IsPrimitiveRoot ζ M)
  {I : Type} [Fintype I] [Nonempty I] {X : I → Type} [∀ i, Finite (X i)]

include hi gap hζ in
theorem projected_exact (s : Finset (FinPlace K)) (U : ∀ i, Fourier.Orbit K ζ M (X i))
    (t : I → ℝ) (ht : ∀ i, 0 < t i) :
    ∃ Q : Mixture (C.Draw s) (Fintype.card I), ∀ i, ∀ keep : Finset s,
      Q.mean (fun p => ∑ v ∈ keep, v.val.place.weight * C.loss (U i) (ht i) p v) ≤
        t i * Real.log ((U i).magnitude ρ) := by
  let u := Ultrafilter.of (atTop : Filter ℕ)
  choose P hP using fun n : ℕ => C.projected hi gap ρ hζ s U t ht (n+1) (Nat.succ_pos n)
  obtain ⟨Q,hQ⟩ := C.compact u P
  refine ⟨Q,fun i keep => ?_⟩
  let f (p : C.Draw s) := ∑ v ∈ keep, v.val.place.weight * C.loss (U i) (ht i) p v
  have hf := hQ (fun _ => f) f (fun p q h => tendsto_finsetSum keep fun v _ =>
    ((h.thermal v (ht i) (U i).layout ((U i).table 1)).const_sub
      (C.cold.real (U i).layout ((U i).table 1))).const_mul v.val.place.weight)
  have hn : Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ)) u atTop :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).mono_left (Ultrafilter.of_le atTop)
  let a := (t i + 2 * Flat.width (U i).sites * (∑ v : s, v.val.place.weight)) * Real.log M
  have he := ((tendsto_const_nhds (x := a)).div_atTop hn).const_add
    (t i * Real.log ((U i).magnitude ρ))
  rw [add_zero] at he
  exact le_of_tendsto_of_tendsto' hf he (fun n => hP n i keep)

end FLT215.FixedPlaces

#print axioms FLT215.FixedPlaces.compact
#print axioms FLT215.FixedPlaces.projected_exact
