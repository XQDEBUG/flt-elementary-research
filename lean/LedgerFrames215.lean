import LedgerLab215
import MixedReadings215
import LabPolynomial215

/-! Keep an arbitrary finite collection of records at other positions on
each actual lab window. Neither the sample nor the stage depends on these
additional records. A polynomial output is computed in that very ring. -/

set_option autoImplicit false
noncomputable section
namespace FLT215
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.Beal
open Tables Tables.RearWord Tables.GridFinite Tables.GridFinite.Window Tables.GridFinite.Entry
open Tables.GridFinite.Precision Tables.GridFinite.Union PowerShear Filter Topology
open scoped Classical NumberField

namespace PowerShear.Jet.Queries
variable {B V Z : Type} [Field B] [CharZero B] {p : Nat.Primes} (N : LocalModel B p)
  (k : LocalModel.ι B) (src : Queries N.ultra Z) [Finite V] [Finite Z]
  (a b : Plane) (L : Layout Plane V) (T : V → Z → B) (x y : Plane → Plane) (rate : ℝ)

def Framed : Prop :=
  ∀ {I : Type} [Fintype I] {E : I → Type} [∀ i, Finite (E i)] (A : Rectangle.Block N.ultra Plane E)
    (f : Z → ∀ i, E i),
    let η := Lab.level N k
    let net := src.withRecords A N.price a b L T f η x y rate
    let val := src.reading A N.price a b L T f η x y rate
    (∀ xs, Tendsto (net xs) atTop (𝓝 (val xs))) ∧
    (∀ xs ys zs, (∀ q ∈ ys, (src.extend xs).Supplies η q) → val (zs ++ ys) ≤ val (zs ++ xs)) ∧
    (∀ xs ys zs, xs.Perm ys → val (zs ++ xs) = val (zs ++ ys)) ∧
    ∃ M : Readings (List (Request N.ultra Z)) (Request N.ultra Z),
      (∀ xs, M.gross xs = val xs + charge η N.price a b xs) ∧
      (∀ xs q, M.attach xs q = q :: xs) ∧
      (∀ q, M.zeroCost q = deduction q N.price a b η) ∧
      ∀ u (hu : 0 < N.av u) (hs : N.av u < 1) (g : MvPolynomial src.I (N.R k)),
        src.energyFits N k u g → ∀ xs, M.Bound xs (src.labOutput N k u hu hs g) 0

private theorem along_id (r : Request N.ultra Z) : src.along id = src ∧ r.along id = r :=
  ⟨rfl,rfl⟩

theorem frame (hT : T ≠ 0) (inside : ∀ z j, (src.signal z j).val ∈ N.S k)
    {c : ℝ} (ht : Tendsto (src.path N.price a b L T (Lab.level N k) x y rate) atTop (𝓝 c)) :
    src.Framed N k a b L T x y rate := by
  intro I _ E _ A f η net val
  refine ⟨fun xs => src.reading_tends A N.price a b L T f η x y rate xs hT src ht,
    fun xs => src.reading_directed A N.price a b L T f η x y rate xs hT src ht,
    fun xs ys zs he => src.reading_perm A N.price a b L T f η x y rate
      (List.Perm.append_left zs he) hT,
    src.measured A N.price a b L T f η x y rate hT src ht,
    fun _ => rfl,fun _ _ => rfl,fun _ => rfl,?_⟩
  intro u hu hs g hg xs
  have sup := src.supply_labOutput N k u hu hs inside g hg
  have h := measured_free A N.price a b L T f η x y rate xs hT src ht src id _ sup
  obtain ⟨e₁,e₂⟩ := along_id N src (src.labOutput N k u hu hs g)
  rw [e₁,e₂] at h
  exact h

end PowerShear.Jet.Queries

namespace Windows
variable {A : Type} [Field A] {ζ : A} {M : ℕ} [NeZero M] {E : Letters ζ M}
  {K : Type} [Field K] [NumberField K] [Algebra K A]
  {I T : Type} [Fintype I] [Finite T] {W : RearWord} {U : I → Type} [∀ i, Fintype (U i)]
  (D : Windows K E W T U) {v : AbsoluteValue A ℝ} {P : PlanePrice v} [IsAlgClosed A]
  {r : ℕ} (ι : Fin (width I) ↪ Fin r) {w : Fin r → ℝ}
  (Q : RationalPrice P w) (B : RationalPrice P (w ∘ ι)) (hv : v.IsNontrivial)
  (hw : ∀ i : I, (privateVars i).Strict (D.formal i) (w ∘ ι))
  {d : ℕ} {O J : Type} [Fintype O] [Fintype J]
  (S : LabelAction.Sites (D.action d) O J) (a b : Plane)
  {H : Type} [Field H] [CharZero H] {p : Nat.Primes}
  (N : LocalModel H p) (k : LocalModel.ι H) (φ : RatField A r →+* H)
  (iso : ∀ z, N.av (φ z) = Q.av z)

def framed : Prop :=
  let src := D.labSources ι Q B hv hw N k φ iso
  let path := (D.test d S.positions).path
  src.Framed N k a b ((D.action d).labelled S.positions).layout
    (fun z y => φ (D.seed ι (w := w) d z y)) path.fixed path.drift D.all.rate

theorem frame_of_limit {c : ℝ}
    (ht : Tendsto (D.labNet ι Q B hv hw S a b N k φ iso []) atTop (𝓝 c)) :
    D.framed ι Q B hv hw S a b N k φ iso := by
  let src := D.labSources ι Q B hv hw N k φ iso
  let path := (D.test d S.positions).path
  let L := ((D.action d).labelled S.positions).layout
  let seed := fun z y => φ (D.seed ι (w := w) d z y)
  let fee := (src.asBlock a b (Lab.level N k)).deduction N.price
  have hn : seed ≠ 0 := Jet.Transfer.image_ne φ _ (D.seed_ne ι)
  have inside (z : D.all.Inputs) (j : src.I) : (src.signal z j).val ∈ N.S k := N.lift_mem _
  apply src.frame N k a b L seed path.fixed path.drift D.all.rate hn inside (c := c + fee)
  refine (ht.add_const fee).congr' (.of_forall fun R => ?_)
  have hh : S.actual R = L.map (path.fixed + R • path.drift) :=
    (S.exact_layout 0 (D.zero_row d) R).symm
  unfold labNet Jet.Queries.net Jet.Queries.charge Jet.Queries.path
  rw [hh,List.map_nil,List.sum_nil,sub_zero]
  change src.value N.price a b _ seed _ - fee - R * D.all.rate + fee = _
  ring

end Windows

namespace FixedPlaces
variable {K : Subfield ℂ} [NumberField K] {A : Type} [Field A] [Algebra K A]
  [IsGalois K A] [IsAlgClosed A] {H : ColdPrice K} [CharZero A] [CharZero (Ambient A)]
  {ζ : A} {M : ℕ} [NeZero M] {E : Letters ζ M} {ρ : A →+* ℂ} {d : ℕ}
  {J Key : Type} [Fintype J] {R : J → Occurrence K E ρ d}
  (C : FixedPlaces H A) (L : WindowLedger R Key) {s : Finset (FinPlace K)}
  (p : C.Draw s) (a : s) {t : ℝ} (ht : 0 < t)

def frameAt (k : LocalModel.ι (Ambient A)) : Prop :=
  ∀ j : J × Bool, (R j.1).D.framed (L.slot j) (C.arena p a ht L.w)
    (C.arena p a ht (L.w ∘ L.slot j)) (C.thermal_nontrivial p a ht) (L.strict_at j)
    (R j.1).sites ((-L.S) • L.e) L.b (C.lab p a ht) k (embed A (names L.w)) (C.lab_abs p a ht L.w)

theorem frameAt_of_lab {ε : ℝ} {k : LocalModel.ι (Ambient A)} (h : C.labAt L p a ht ε k) :
    C.frameAt L p a ht k := by
  intro j
  exact (R j.1).D.frame_of_limit _ _ _ _ _ _ _ _ _ _ _ _ ((h j).2.1 [])

theorem joint_frames {m : ℕ} (Q : Mixture (C.Draw s) m) (v : FinPlace K) (q : C.Draw {v})
    {u ε : ℝ} (hu : 0 < u) (hε : 0 < ε) :
    ∀ᶠ k in LocalModel.U (Ambient A),
      (C.labAt L q (single v) hu ε k ∧ C.frameAt L q (single v) hu k) ∧
      ∀ i a, ∀ t : temperatures R, C.labAt L (Q.point i) a (temp_pos t) ε k ∧
        C.frameAt L (Q.point i) a (temp_pos t) k := by
  refine Filter.Eventually.and ?_ (eventually_all.mpr fun i => eventually_all.mpr fun b =>
    eventually_all.mpr fun t => ?_)
  · exact (C.lab_stages L q (single v) hu hε).mono fun _ h => ⟨h,C.frameAt_of_lab L _ _ _ h⟩
  · exact (C.lab_stages L (Q.point i) b (temp_pos t) hε).mono fun _ h => ⟨h,C.frameAt_of_lab L _ _ _ h⟩

end FixedPlaces
end FLT215

#print axioms FLT215.PowerShear.Jet.Queries.frame
#print axioms FLT215.Windows.frame_of_limit
#print axioms FLT215.FixedPlaces.frameAt_of_lab
#print axioms FLT215.FixedPlaces.joint_frames
