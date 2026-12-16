import WindowWitness215

/-! The sample bounds and the witness operations refer to the same
draws, stages, temperatures and old coefficient tensors. -/

set_option autoImplicit false
noncomputable section
namespace FLT215
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.Beal
open Tables Tables.RearWord Tables.GridFinite Tables.GridFinite.Window Tables.GridFinite.Entry
open Tables.GridFinite.Precision Tables.GridFinite.Union PowerShear Filter Topology
open scoped Classical NumberField

variable {K : Subfield ℂ} [NumberField K] {A : Type} [Field A] [Algebra K A]
  [IsGalois K A] [IsAlgClosed A] {H : ColdPrice K}

namespace FixedPlaces
variable [CharZero A] [CharZero (Ambient A)]
  {ζ : A} {M : ℕ} [NeZero M] {E : Letters ζ M} {ρ : A →+* ℂ} {d : ℕ}
  {J Key : Type} [Fintype J] {R : J → Occurrence K E ρ d}
  (C : FixedPlaces H A) (L : WindowLedger R Key) {s : Finset (FinPlace K)}
  (p : C.Draw s) (a : s) {t : ℝ} (ht : 0 < t)

def witnessAt (ε : ℝ) (k : LocalModel.ι (Ambient A)) : Prop :=
  C.retainedAt L p a ht ε k.1 ∧ C.labAt L p a ht ε k ∧ C.frameAt L p a ht k ∧
  ∀ j : J × Bool, (R j.1).D.witnesses (L.slot j) (C.arena p a ht L.w)
    (C.arena p a ht (L.w ∘ L.slot j)) (C.thermal_nontrivial p a ht) (L.strict_at j)
    (R j.1).sites ((-L.S) • L.e) L.b (C.lab p a ht) k (embed A (names L.w)) (C.lab_abs p a ht L.w)

theorem witnessAt_of_lab {ε : ℝ} {k : LocalModel.ι (Ambient A)}
    (h : C.labAt L p a ht ε k) (hr : C.retainedAt L p a ht ε k.1) :
    C.witnessAt L p a ht ε k := by
  refine ⟨hr,h,C.frameAt_of_lab L p a ht h,fun j => ?_⟩
  exact (R j.1).D.witnesses_of_limit _ _ _ _ _ _ _ _ _ _ _ _ ((h j).2.1 [])

variable [Nonempty J] [Subsingleton (NumberField.InfinitePlace K)]

def witnessDraws (s : Finset (FinPlace K)) (v : FinPlace K) (ε τ : ℝ) : Prop :=
  ∃ (Q : Mixture (C.Draw s) (Fintype.card J)) (u : ℝ) (hu : 0 < u) (q : C.Draw {v}),
    u < τ ∧
    (∀ i, ∀ keep : Finset s,
      Q.mean (fun z => ∑ b ∈ keep, b.val.place.weight *
        C.lossAt z b (R i).ht (R i).test ((R i).state false)) +
      ((R i).test.path.value C.cold.toPrice d (R i).w -
        (R i).test.path.value C.cold.toPrice d ((R i).state true)) ≤ (R i).t * (R i).test.chargeBound) ∧
    (∑ j : J × Bool, C.lossAt q (single v) hu (R j.1).test ((R j.1).state j.2)) < ε ∧
    (∀ i b, 0 ≤ C.lossAt q (single v) hu (R i).test ((R i).state b)) ∧
    (∀ (c : J × Bool → ℝ) (b : ℝ), 0 ≤ b → (∀ j, |c j| ≤ b) →
      |∑ j, c j * C.lossAt q (single v) hu (R j.1).test ((R j.1).state j.2)| ≤ b * ε) ∧
    ∀ δ : ℝ, 0 < δ → ∀ᶠ k in LocalModel.U (Ambient A),
      C.witnessAt L q (single v) hu δ k ∧
        ∀ i a, ∀ t : temperatures R, C.witnessAt L (Q.point i) a (temp_pos t) δ k

theorem witness_draws (s : Finset (FinPlace K)) (v : FinPlace K) {ε τ : ℝ}
    (h : C.labDraws L s v ε τ) : C.witnessDraws L s v ε τ := by
  obtain ⟨Q,u,hu,q,hu',hQ,hs,hp,he,hk⟩ := h
  refine ⟨Q,u,hu,q,hu',hQ,hs,hp,he,fun δ hδ => (hk δ hδ).mono fun k h => ?_⟩
  exact ⟨C.witnessAt_of_lab L q (single v) hu h.1 h.2.1,fun i a t =>
    C.witnessAt_of_lab L _ _ _ (h.2.2 i a t).1 (h.2.2 i a t).2⟩

end FixedPlaces

theorem PowerGap.witness_lists [Subsingleton (NumberField.InfinitePlace K)]
    (hi : Complex.I ∈ K) (gap : PowerGap H (.mk K.subtype)) :
    letI : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
    letI : CharZero (Ambient A) := charZero_of_injective_ringHom (base A).injective
    ∃ C : FixedPlaces H A, ∀ {ζ : A} {M : ℕ} [NeZero M] {E : Letters ζ M} {ρ : A →+* ℂ}
      {d : ℕ} {J Key : Type} [Fintype J] [Nonempty J] {R : J → Occurrence K E ρ d}
      (L : WindowLedger R Key) (s : Finset (FinPlace K)) (v : FinPlace K) {ε τ : ℝ},
      0 < ε → 0 < τ → C.witnessDraws L s v ε τ := by
  letI : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  letI : CharZero (Ambient A) := charZero_of_injective_ringHom (base A).injective
  obtain ⟨C,hC⟩ := PowerGap.lab_lists (A := A) hi gap
  refine ⟨C,?_⟩
  intro ζ M _ E ρ d J Key _ _ R L s v ε τ hε hτ
  exact C.witness_draws L s v (hC L s v hε hτ)

end FLT215

#print axioms FLT215.FixedPlaces.witnessAt_of_lab
#print axioms FLT215.FixedPlaces.witness_draws
#print axioms FLT215.PowerGap.witness_lists
