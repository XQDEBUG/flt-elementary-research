import DrawLab215
import WindowLab215
import LedgerReadings215

/-! Joint lab realization of a window ledger at its fixed pair of sites.
The lab is chosen before the list. Within a draw all tests use the same
stage and the actual lab ring; arbitrary lab columns may be appended. -/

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

def labAt (ε : ℝ) (k : LocalModel.ι (Ambient A)) : Prop :=
  let N := C.lab p a ht
  let φ := embed A (names L.w)
  let iso := C.lab_abs p a ht L.w
  let Q := C.arena p a ht L.w
  let B := fun j => C.arena p a ht (L.w ∘ L.slot j)
  let hv := C.thermal_nontrivial p a ht
  let floor := (-L.S) • L.e
  ∀ j : J × Bool,
    let D := (R j.1).D
    let S := (R j.1).sites
    let net := D.labNet (L.slot j) Q (B j) hv (L.strict_at j) S floor L.b N k φ iso
    let val := fun xs => limUnder atTop (net xs)
    let src := D.labSources (L.slot j) Q (B j) hv (L.strict_at j) N k φ iso
    let Δ := C.fieldValue p a ht ((R j.1).state j.2) (R j.1).test.path
    D.contained (L.slot j) Q (B j) hv (L.strict_at j) N k φ ∧
    (∀ xs, Tendsto (net xs) atTop (𝓝 (val xs))) ∧
    Δ - ε ≤ val [] ∧ val [] ≤ Δ + (R j.1).tail j.2 floor L.b ∧
    ∀ xs ys zs, (∀ q ∈ ys, (src.extend xs).Supplies (Lab.level N k) q) →
      val (zs ++ ys) ≤ val (zs ++ xs)

theorem lab_stages {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in LocalModel.U (Ambient A), C.labAt L p a ht ε k := by
  let N := C.lab p a ht
  let φ := embed A (names L.w)
  let iso := C.lab_abs p a ht L.w
  let Q := C.arena p a ht L.w
  let B := fun j => C.arena p a ht (L.w ∘ L.slot j)
  let hv := C.thermal_nontrivial p a ht
  let floor := (-L.S) • L.e
  let batch := fun j => (R j.1).D.batch (L.slot j) Q (B j) hv (L.strict_at j)
  have all := eventually_all.mpr fun j => C.lab_cover p a ht L.w (batch j)
  filter_upwards [stage_index.eventually (C.both_states L p a ht hε),all] with k hk hc
  obtain ⟨F,_,hF⟩ := hk (Batch.join batch)
  intro j D S net val src Δ
  obtain ⟨h,hg,hlo,hhi⟩ := hF j
  have cover : D.contained (L.slot j) Q (B j) hv (L.strict_at j) N k φ := hc j
  have eq : net [] = D.allNet (L.slot j) Q (B j) hv (L.strict_at j) h S floor L.b := by
    exact (D.labNet_eq (L.slot j) Q (B j) hv (L.strict_at j) h S floor L.b N k φ iso
      (C.lab_price p a ht L.w) (C.lab_level p a ht L.w k) cover []).trans
      (D.batch_empty _ _ _ _ _ _ _ _ _)
  have hz : Tendsto (net []) atTop (𝓝 (limUnder atTop (net []))) := by rw [eq]; exact hg
  refine ⟨cover,D.lab_paths _ _ _ _ _ _ _ _ _ _ _ _ hz,?_,?_,
    D.lab_directed _ _ _ _ _ _ _ _ _ _ _ _ hz⟩
  · change Δ - ε ≤ limUnder atTop (net [])
    rw [eq]
    exact hlo
  · change limUnder atTop (net []) ≤ _
    rw [eq]
    exact hhi

variable [Nonempty J] [Subsingleton (NumberField.InfinitePlace K)]

def labDraws (s : Finset (FinPlace K)) (v : FinPlace K) (ε τ : ℝ) : Prop :=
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
      C.labAt L q (single v) hu δ k ∧ C.retainedAt L q (single v) hu δ k.1 ∧
      ∀ i a, ∀ t : temperatures R, C.labAt L (Q.point i) a (temp_pos t) δ k ∧
        C.retainedAt L (Q.point i) a (temp_pos t) δ k.1

theorem lab_draws (hi : Complex.I ∈ K) (gap : PowerGap H (.mk K.subtype))
    (s : Finset (FinPlace K)) (v : FinPlace K) {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ) :
    C.labDraws L s v ε τ := by
  obtain ⟨Q,u,hu,q,hu',hQ,hs,hp,he,h⟩ := C.retained_draws L hi gap s v hε hτ
  refine ⟨Q,u,hu,q,hu',hQ,hs,hp,he,fun δ hδ => ?_⟩
  have joint := eventually_all.mpr fun i => eventually_all.mpr fun b =>
    eventually_all.mpr fun t : temperatures R => C.lab_stages L (Q.point i) b (temp_pos t) hδ
  filter_upwards [stage_index.eventually (h δ hδ),C.lab_stages L q (single v) hu hδ,joint]
    with k hk hq hj
  exact ⟨hq,hk.1,fun i b t => ⟨hj i b t,hk.2 i b t⟩⟩

end FixedPlaces

theorem PowerGap.lab_lists [Subsingleton (NumberField.InfinitePlace K)]
    (hi : Complex.I ∈ K) (gap : PowerGap H (.mk K.subtype)) :
    letI : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
    letI : CharZero (Ambient A) := charZero_of_injective_ringHom (base A).injective
    ∃ C : FixedPlaces H A, ∀ {ζ : A} {M : ℕ} [NeZero M] {E : Letters ζ M} {ρ : A →+* ℂ}
      {d : ℕ} {J Key : Type} [Fintype J] [Nonempty J] {R : J → Occurrence K E ρ d}
      (L : WindowLedger R Key) (s : Finset (FinPlace K)) (v : FinPlace K) {ε τ : ℝ},
      0 < ε → 0 < τ → C.labDraws L s v ε τ := by
  letI : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  letI : CharZero (Ambient A) := charZero_of_injective_ringHom (base A).injective
  obtain ⟨C⟩ := gap.fixed_places hi A
  refine ⟨C,?_⟩
  intro ζ M _ E ρ d J Key _ _ R L s v ε τ hε hτ
  exact C.lab_draws L hi gap s v hε hτ

end FLT215

#print axioms FLT215.FixedPlaces.lab_stages
#print axioms FLT215.FixedPlaces.lab_draws
#print axioms FLT215.PowerGap.lab_lists
