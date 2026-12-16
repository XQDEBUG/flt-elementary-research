import CommonWindows215

/-! One registry for original and altered tests, chosen before any draws.
The same parameter can be reused across different tables. Distinct names
stay distinct even if their valuations coincide. -/

set_option autoImplicit false
noncomputable section
namespace FLT215
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith
open Tables Tables.RearWord Tables.GridFinite Tables.GridFinite.Window Tables.GridFinite.Entry
open Tables.GridFinite.Precision PowerShear Filter Topology
open scoped Classical NumberField

namespace Registry
variable {J Key : Type} [Fintype J] {m : J → ℕ}
  (tag : ∀ j, Fin (m j) ↪ Key) (z : ∀ j, Fin (m j) → ℝ)

def address (x : Σ j, Fin (m j)) : Key × ℝ := (tag x.1 x.2, z x.1 x.2)

def number : Set.range (address tag z) ≃ Fin (Nat.card (Set.range (address tag z))) := by
  let _ := Fintype.ofFinite (Set.range (address tag z))
  exact Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm

def index (j : J) : Fin (m j) ↪ Fin (Nat.card (Set.range (address tag z))) where
  toFun i := number tag z ⟨address tag z ⟨j,i⟩,⟨⟨j,i⟩,rfl⟩⟩
  inj' := by
    intro i l h
    exact (tag j).injective (congrArg (fun x => x.val.1) ((number tag z).injective h))

def weight (i : Fin (Nat.card (Set.range (address tag z)))) : ℝ := ((number tag z).symm i).val.2

theorem weights (j : J) : weight tag z ∘ index tag z j = z j := by
  funext i
  let a : Set.range (address tag z) := ⟨address tag z ⟨j,i⟩,⟨⟨j,i⟩,rfl⟩⟩
  exact congrArg (fun x => x.val.2) ((number tag z).symm_apply_apply a)

theorem shared {j k : J} {i : Fin (m j)} {l : Fin (m k)} :
    index tag z j i = index tag z k l ↔ tag j i = tag k l ∧ z j i = z k l := by
  simp only [index,Function.Embedding.coeFn_mk,Equiv.apply_eq_iff_eq,
    Subtype.mk.injEq,address,Prod.mk.injEq]

end Registry

variable {K : Subfield ℂ} [NumberField K] {A : Type} [Field A] [Algebra K A]
  {M : ℕ} [NeZero M] {ζ : A} {E : Letters ζ M} {ρ : A →+* ℂ} {d : ℕ}
  {J Key : Type} [Fintype J] (R : J → Occurrence K E ρ d)

structure WindowLedger (Key : Type) where
  tag : ∀ j : J × Bool, Fin (width (R j.1).I) ↪ Key
  strict : ∀ j q i, (privateVars i).Strict ((R j).D.formal i) ((R j).state q)
  e : Plane
  S : ℝ
  c : ℝ
  hc : 0 < c
  b : Plane
  front : ∀ j k, ∃ z : ℝ, -S ≤ z ∧
    (R j).sites.anchor k (((R j).D.action d).origin k) = z • e
  back : ∀ j k, (-c) • e ∈ convexHull ℝ ((R j).D.rearVertices (R j).sites k)
  rows : ∀ j, (R j).sites.rows.map (R j).sites.rowsAt = Layout.atom b (Windows.Row (R j).I d)

namespace WindowLedger
variable {R} (L : WindowLedger R Key)

abbrev states (R : J → Occurrence K E ρ d) (j : J × Bool) : Fin (width (R j.1).I) → ℝ :=
  (R j.1).state j.2

abbrev w := Registry.weight L.tag (states R)
abbrev slot := Registry.index L.tag (states R)

theorem weights (j : J × Bool) : L.w ∘ L.slot j = (R j.1).state j.2 :=
  Registry.weights _ _ j

theorem strict_at (j : J × Bool) (i : (R j.1).I) :
    (privateVars i).Strict ((R j.1).D.formal i) (L.w ∘ L.slot j) := by
  rw [L.weights]
  exact L.strict _ _ _

end WindowLedger

namespace FixedPlaces
variable {H : ColdPrice K} [IsGalois K A] [IsAlgClosed A]
  (C : FixedPlaces H A) {R} (L : WindowLedger R Key) {s : Finset (FinPlace K)}
  (p : C.Draw s) (a : s) {t : ℝ} (ht : 0 < t)

def correctedAt (ε : ℝ) (n : ℕ) : Prop :=
  let Q := C.arena p a ht L.w
  let B := fun j => C.arena p a ht (L.w ∘ L.slot j)
  let hv := C.thermal_nontrivial p a ht
  let floor := (-L.S) • L.e
  ∀ extra : Batch Q.av, ∃ F : SectionData (C.precision p a ht L.w n), extra.Covered F ∧
    ∀ j : J × Bool, ∃ h : ((R j.1).D.batch (L.slot j) Q (B j) hv (L.strict_at j)).Covered F,
      let g := (R j.1).D.allNet (L.slot j) Q (B j) hv (L.strict_at j) h (R j.1).sites floor L.b
      let Δ := C.fieldValue p a ht ((R j.1).state j.2) (R j.1).test.path
      Tendsto g atTop (𝓝 (limUnder atTop g)) ∧ Δ - ε ≤ limUnder atTop g ∧
        limUnder atTop g ≤ Δ + (R j.1).tail j.2 floor L.b

theorem both_states {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, C.correctedAt L p a ht ε n :=
  C.common_windows p a ht L.w (fun j : J × Bool => R j.1) L.slot Prod.snd L.weights
    L.strict_at L.e L.S L.c L.hc L.b (fun j => L.front j.1) (fun j => L.back j.1)
    (fun j => L.rows j.1) hε

abbrev temperatures (R : J → Occurrence K E ρ d) := Set.range fun j => (R j).t

theorem temp_pos (t : temperatures R) : 0 < t.val := by
  obtain ⟨j,hj⟩ := t.property
  exact (R j).ht.trans_eq hj

theorem common_precision {m : ℕ} (Q : Mixture (C.Draw s) m) (v : FinPlace K)
    (q : C.Draw {v}) {u ε : ℝ} (hu : 0 < u) (hε : 0 < ε) :
    ∀ᶠ n in atTop, C.correctedAt L q (single v) hu ε n ∧
      ∀ i a, ∀ t : temperatures R, C.correctedAt L (Q.point i) a (temp_pos t) ε n := by
  exact (C.both_states L q (single v) hu hε).and (eventually_all.mpr fun i =>
    eventually_all.mpr fun b => eventually_all.mpr fun z =>
      C.both_states L (Q.point i) b (temp_pos z) hε)

variable [Nonempty J] [Subsingleton (NumberField.InfinitePlace K)]

theorem ledger_draws (hi : Complex.I ∈ K) (gap : PowerGap H (.mk K.subtype))
    (s : Finset (FinPlace K)) (v : FinPlace K) {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ) :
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
      ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, C.correctedAt L q (single v) hu δ n ∧
        ∀ i a, ∀ t : temperatures R, C.correctedAt L (Q.point i) a (temp_pos t) δ n := by
  obtain ⟨Q,u,hu,q,hτ',hQ,hs,hp,he⟩ := C.field_draws hi gap v R s hε hτ
  exact ⟨Q,u,hu,q,hτ',hQ,hs,hp,he,fun _ h => C.common_precision L Q v q hu h⟩

end FixedPlaces
end FLT215

#print axioms FLT215.Registry.weights
#print axioms FLT215.Registry.shared
#print axioms FLT215.WindowLedger.strict_at
#print axioms FLT215.FixedPlaces.both_states
#print axioms FLT215.FixedPlaces.common_precision
#print axioms FLT215.FixedPlaces.ledger_draws
