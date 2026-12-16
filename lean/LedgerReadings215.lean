import WindowReadings215

/-! Every occurrence and both states use the same section in each draw.
An arbitrary list of requests may be specified after choosing the section. -/

set_option autoImplicit false
noncomputable section
namespace FLT215
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith
open Tables Tables.RearWord Tables.GridFinite Tables.GridFinite.Window Tables.GridFinite.Entry
open Tables.GridFinite.Precision PowerShear Filter Topology
open scoped Classical NumberField

variable {K : Subfield ℂ} [NumberField K] {A : Type} [Field A] [Algebra K A]
  [IsGalois K A] [IsAlgClosed A] {H : ColdPrice K}

namespace FixedPlaces
variable {ζ : A} {M : ℕ} [NeZero M] {E : Letters ζ M} {ρ : A →+* ℂ} {d : ℕ}
  {J Key : Type} [Fintype J] {R : J → Occurrence K E ρ d}
  (C : FixedPlaces H A) (L : WindowLedger R Key) {s : Finset (FinPlace K)}
  (p : C.Draw s) (a : s) {t : ℝ} (ht : 0 < t)

def retainedAt (ε : ℝ) (n : ℕ) : Prop :=
  let Q := C.arena p a ht L.w
  let B := fun j => C.arena p a ht (L.w ∘ L.slot j)
  let hv := C.thermal_nontrivial p a ht
  let floor := (-L.S) • L.e
  ∀ extra : Batch Q.av, ∃ F : SectionData (C.precision p a ht L.w n), extra.Covered F ∧
    ∀ j : J × Bool, ∃ h : ((R j.1).D.batch (L.slot j) Q (B j) hv (L.strict_at j)).Covered F,
      let D := (R j.1).D
      let S := (R j.1).sites
      let net := D.batchNet (L.slot j) Q (B j) hv (L.strict_at j) h S floor L.b
      let val := D.rear (L.slot j) Q (B j) hv (L.strict_at j) h S floor L.b
      let src := D.sources (L.slot j) Q (B j) hv (L.strict_at j) h
      let Δ := C.fieldValue p a ht ((R j.1).state j.2) (R j.1).test.path
      let emit := D.emit (L.slot j) Q (B j) hv (L.strict_at j) h
      (∀ xs, Tendsto (net xs) atTop (𝓝 (val xs))) ∧
      (∀ ops, Δ - ε ≤ val (List.map emit ops) ∧
        val (List.map emit ops) ≤ Δ + (R j.1).tail j.2 floor L.b) ∧
      (∀ xs ys zs, (∀ q ∈ ys, (src.extend xs).Supplies (C.precision p a ht L.w n) q) →
        val (zs ++ ys) ≤ val (zs ++ xs)) ∧
      ∃ U : Readings (List (Jet.Request Q.price.ultra D.all.Inputs))
          (Jet.Request Q.price.ultra D.all.Inputs),
        (∀ xs, U.gross xs = val xs + Jet.Queries.charge (C.precision p a ht L.w n) Q.price floor L.b xs) ∧
        (∀ xs q, U.attach xs q = q :: xs) ∧
        (∀ q, U.zeroCost q = Jet.Queries.deduction q Q.price floor L.b (C.precision p a ht L.w n)) ∧
        (∀ op xs, U.Bound xs (emit op) 0)

theorem retain {ε : ℝ} {n : ℕ} (h : C.correctedAt L p a ht ε n) :
    C.retainedAt L p a ht ε n := by
  unfold retainedAt
  intro Q B hv floor extra
  obtain ⟨F,hF,hj⟩ := h extra
  refine ⟨F,hF,fun j => ?_⟩
  obtain ⟨c,hc,lo,hi⟩ := hj j
  refine ⟨c,?_⟩
  intro D S net val src Δ emit
  refine ⟨D.tends_batch _ _ _ _ _ c S floor L.b hc,fun ops => ?_,
    D.rear_directed _ _ _ _ _ c S floor L.b hc,
    D.rearReadings _ _ _ _ _ c S floor L.b hc,fun _ => rfl,fun _ _ => rfl,fun _ => rfl,
    D.rear_bound _ _ _ _ _ c S floor L.b hc⟩
  unfold val Windows.rear emit
  rw [D.outputs_exact]
  exact ⟨lo,hi⟩

variable [Nonempty J] [Subsingleton (NumberField.InfinitePlace K)]

def retainedDraws (s : Finset (FinPlace K)) (v : FinPlace K) (ε τ : ℝ) : Prop :=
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
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, C.retainedAt L q (single v) hu δ n ∧
      ∀ i a, ∀ t : temperatures R, C.retainedAt L (Q.point i) a (temp_pos t) δ n

theorem retained_draws (hi : Complex.I ∈ K) (gap : PowerGap H (.mk K.subtype))
    (s : Finset (FinPlace K)) (v : FinPlace K) {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ) :
    C.retainedDraws L s v ε τ := by
  obtain ⟨Q,u,hu,q,ht',hQ,hs,hp,he,h⟩ := C.ledger_draws L hi gap s v hε hτ
  refine ⟨Q,u,hu,q,ht',hQ,hs,hp,he,fun δ hδ => ?_⟩
  filter_upwards [h δ hδ] with n hn
  exact ⟨C.retain L _ _ _ hn.1,fun i b t => C.retain L _ _ _ (hn.2 i b t)⟩

end FixedPlaces

theorem PowerGap.retained_lists [Subsingleton (NumberField.InfinitePlace K)]
    (hi : Complex.I ∈ K) (gap : PowerGap H (.mk K.subtype)) :
    ∃ C : FixedPlaces H A, ∀ {ζ : A} {M : ℕ} [NeZero M] {E : Letters ζ M} {ρ : A →+* ℂ}
      {d : ℕ} {J Key : Type} [Fintype J] [Nonempty J] {R : J → Occurrence K E ρ d}
      (L : WindowLedger R Key) (s : Finset (FinPlace K)) (v : FinPlace K) {ε τ : ℝ},
      0 < ε → 0 < τ → C.retainedDraws L s v ε τ := by
  obtain ⟨C⟩ := gap.fixed_places hi A
  refine ⟨C,?_⟩
  intro ζ M _ E ρ d J Key _ _ R L s v ε τ hε hτ
  exact C.retained_draws L hi gap s v hε hτ

end FLT215

#print axioms FLT215.FixedPlaces.retain
#print axioms FLT215.FixedPlaces.retained_draws
#print axioms FLT215.PowerGap.retained_lists
