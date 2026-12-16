import PrimeFresh215

/-! On the actual window, include any retained block and continuation
before comparing the two readings. The bound is a net increment. -/

set_option autoImplicit false
noncomputable section
namespace FLT215
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.Beal
open Tables Tables.RearWord Tables.GridFinite Tables.GridFinite.Window Tables.GridFinite.Entry
open Tables.GridFinite.Precision Tables.GridFinite.Union PowerShear Jet PrimeLetters Filter Topology
open scoped Classical NumberField

namespace Windows
variable {A : Type} [Field A] [CharZero A] [IsAlgClosed A] {n : ℕ} {primes : Finset Nat.Primes}
  {K : Type} [Field K] [NumberField K] [Algebra K A]
  {I T : Type} [Fintype I] [Finite T] {W : RearWord} {U : I → Type} [∀ i, Fintype (U i)]
  (D : Windows K (alphabet primes n A) W T U) {v : AbsoluteValue A ℝ} {P : PlanePrice v}
  {r : ℕ} (ι : Fin (width I) ↪ Fin r) {w : Fin r → ℝ}
  (Q : RationalPrice P w) (B : RationalPrice P (w ∘ ι)) (hv : v.IsNontrivial)
  (hw : ∀ i : I, (privateVars i).Strict (D.formal i) (w ∘ ι))
  {d : ℕ} {O J : Type} [Fintype O] [Fintype J]
  (S : LabelAction.Sites (D.action d) O J) (a b : Plane)
  {H : Type} [Field H] [CharZero H] {p : Nat.Primes}
  (N : LocalModel H p) (k : LocalModel.ι H) (φ : RatField A r →+* H)
  (iso : ∀ z, N.av (φ z) = Q.av z) (α : A →+* H)

def slotComparison : Prop :=
  let src := D.labSources ι Q B hv hw N k φ iso
  let path := (D.test d S.positions).path
  let L := ((D.action d).labelled S.positions).layout
  let seed := fun z y => φ (D.seed ι (w := w) d z y)
  ∀ (hp : p ∈ primes) (j : Σ i, Option (U i)) {F : Type} [Fintype F] {E : F → Type}
    [∀ i, Finite (E i)] (C : Rectangle.Block N.ultra Plane E) (f : D.all.Inputs → ∀ i, E i)
    (xs : List (Request N.ultra D.all.Inputs)) (u : H) (hu : 0 < N.av u) (hs : N.av u < 1),
    let read := src.reading C N.price a b L seed f (Lab.level N k) path.fixed path.drift D.all.rate
    let z := D.symbol hp j
    let mark := Queries.indicator N k n u hu hs z
    let old := Queries.duplicate N k α n u hu hs z
    let new := Queries.distinct N k α n u hu hs z
    read (old :: mark :: xs) = read (new :: mark :: xs) ∧
    |read (old :: xs) - read (new :: xs)| ≤
      max (read (mark :: old :: xs) - read (old :: xs)) (read (mark :: new :: xs) - read (new :: xs))

theorem compare_slot (hk : ReadySlot N k α primes n) {c : ℝ}
    (ht : Tendsto (D.labNet ι Q B hv hw S a b N k φ iso []) atTop (𝓝 c)) :
    D.slotComparison ι Q B hv hw S a b N k φ iso α := by
  unfold slotComparison
  intro src path L seed hp j F _ E _ C f xs u hu hs read z mark old new
  let fee := (src.asBlock a b (Lab.level N k)).deduction N.price
  have hn : seed ≠ 0 := Jet.Transfer.image_ne φ _ (D.seed_ne ι)
  have hpath : Tendsto (src.path N.price a b L seed (Lab.level N k) path.fixed path.drift
      D.all.rate) atTop (𝓝 (c + fee)) := by
    refine (ht.add_const fee).congr' (.of_forall fun R => ?_)
    have hh : S.actual R = L.map (path.fixed + R • path.drift) :=
      (S.exact_layout 0 (D.zero_row d) R).symm
    unfold labNet Queries.net Queries.charge Queries.path
    rw [hh,List.map_nil,List.sum_nil,sub_zero]
    change src.value N.price a b _ seed _ - fee - R * D.all.rate + fee = _
    ring
  exact ⟨Queries.slot_change a b L f path.fixed path.drift D.all.rate N k α n u hu hs z
    hk.2.1 src C seed hn xs,Queries.one_flag_cost a b L f path.fixed path.drift D.all.rate
    N k α n u hu hs z hk.2.1 src C seed hn xs src hpath⟩

end Windows

namespace FixedPlaces
variable {K : Subfield ℂ} [NumberField K] {A : Type} [Field A] [Algebra K A]
  [IsGalois K A] [IsAlgClosed A] {H : ColdPrice K} [CharZero A] [CharZero (Ambient A)]
  {primes : Finset Nat.Primes} {n d : ℕ} {ρ : A →+* ℂ} {J Key : Type} [Fintype J]
  {R : J → Occurrence K (alphabet primes n A) ρ d} (C : FixedPlaces H A) (L : WindowLedger R Key)
  {s : Finset (FinPlace K)} (p : C.Draw s) (a : s) {t : ℝ} (ht : 0 < t)

theorem compare_at {ε : ℝ} {k : LocalModel.ι (Ambient A)}
    (h : C.witnessAt L p a ht ε k ∧ ReadySlot (C.lab p a ht) k (base A) primes n)
    (j : J × Bool) :
    (R j.1).D.slotComparison (L.slot j) (C.arena p a ht L.w)
      (C.arena p a ht (L.w ∘ L.slot j)) (C.thermal_nontrivial p a ht) (L.strict_at j)
      (R j.1).sites ((-L.S) • L.e) L.b (C.lab p a ht) k (embed A (names L.w))
      (C.lab_abs p a ht L.w) (base A) :=
  (R j.1).D.compare_slot _ _ _ _ _ _ _ _ _ _ _ _ _ h.2 ((h.1.2.1 j).2.1 [])

end FixedPlaces
end FLT215

#print axioms FLT215.Windows.compare_slot
#print axioms FLT215.FixedPlaces.compare_at
