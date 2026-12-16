import WitnessLimit215
import LedgerFrames215

/-! An actual polynomial row over the finite lab ring may be read with a
correlated old witness. Its fresh copy uses the displaced additive row.
All rows in the list use the same displacement of the fresh variable. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.PowerShear.Jet.Queries
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.Beal
open Tables Tables.GridFinite Tables.GridFinite.Precision Rectangle Filter Topology
open scoped Classical

variable {V Z Y K I J H : Type} [Field K] [CharZero K] {p : Nat.Primes}
  (N : LocalModel K p) (k : LocalModel.ι K) (D : Queries N.ultra Z)

structure LabRow (Y : Type) [AddCommGroup Y] where
  u : K
  pos : 0 < N.av u
  small : N.av u < 1
  op : MvPolynomial D.I (N.R k)
  energy : D.energyFits N k u op
  aux : Y →+ N.R k

namespace LabRow
variable {N k D} [AddCommGroup Y] (r : LabRow N k D Y)

def port := D.labOutput N k r.u r.pos r.small r.op

def atZero (y : Y) := Lab.rep N k (r.aux y)

def actual (h : Z → Y) (z : Z × Y) := Lab.rep N k
  (MvPolynomial.eval (D.inRing N k z.1) r.op - r.aux (h z.1) + r.aux z.2)

theorem translate (h : Z → Y) (z : Z) (y : Y) :
    Lab.level N k ∣ r.actual h (z,h z + y) - (r.atZero y + r.port.signal z) := by
  rw [← Ideal.mem_span_singleton,← Ideal.Quotient.eq]
  change reduce (Lab.level N k) (r.actual h (z,h z + y)) =
    reduce (Lab.level N k) (r.atZero y + r.port.signal z)
  rw [map_add]
  change Lab.encode N k (MvPolynomial.eval (D.inRing N k z) r.op - r.aux (h z) + r.aux (h z + y)) =
    Lab.encode N k (r.aux y) + Lab.encode N k (MvPolynomial.eval (D.inRing N k z) r.op)
  rw [← map_add (Lab.encode N k),map_add r.aux]
  exact congrArg (Lab.encode N k) (by abel)

end LabRow

variable [Finite Z] [Finite V] (a b : Plane) (L : Layout Plane V) (T : V → Z → K)
  (x y : Plane → Plane) (rate : ℝ)

def Witnessed {I J : Type} [Fintype I] [Fintype J] {E : J → Type} [∀ j, Finite (E j)]
    (w : I → Plane) (g : Z → ∀ j, E j) : Prop :=
  ∀ {Y : Type} [Finite Y] [AddCommGroup Y] (h : (∀ j, E j) → Y)
    {H : Type} [Fintype H] {B : H → Type} [∀ i, Finite (B i)]
    (A : Block N.ultra Plane B) (f : Z → ∀ i, B i) (xs : List (Request N.ultra Z))
    (rs : List (LabRow N k D Y)),
    let η := Lab.level N k
    let before := D.reading A N.price a b L T f η x y rate xs
    let after := D.enlarged η N.price a b L T x y rate A f xs w LabRow.port
      (fun r => r.actual (h ∘ g)) rs
    let fee := witnessNet N.price a b w η (rs.map fun r => ask r.port r.atZero)
    Tendsto after atTop (𝓝 (limUnder atTop after)) ∧
    Tendsto fee atTop (𝓝 (limUnder atTop fee)) ∧
    limUnder atTop after - before - limUnder atTop fee = 0

theorem realize_witness {I J : Type} [Fintype I] [Fintype J] {E : J → Type} [∀ j, Finite (E j)]
    (w : I → Plane) (g : Z → ∀ j, E j) (hT : T ≠ 0)
    (inside : ∀ z j, (D.signal z j).val ∈ N.S k)
    (ha : ∀ᶠ R : ℝ in atTop, accessible a (L.map (x + R • y)) T (fun i => R • w i) g)
    {c : ℝ} (ht : Tendsto (D.path N.price a b L T (Lab.level N k) x y rate) atTop (𝓝 c)) :
    D.Witnessed N k a b L T x y rate w g := by
  intro Y _ _ h H _ B _ A f xs rs
  let shift (z : ∀ j, E j) : Equiv.Perm Y := Equiv.addLeft (h z)
  refine D.witness_limit (Lab.level N k) N.price a b L T x y rate A f xs w g shift
    LabRow.port LabRow.atZero (fun r => r.actual (h ∘ g)) rs hT ha ?_ ?_ D ht
  · intro r _
    exact D.supplies_extend _ _ (D.supply_labOutput N k r.u r.pos r.small inside r.op r.energy) xs
  · intro r _ z u
    exact r.translate (h ∘ g) z u

end FLT215.PowerShear.Jet.Queries

#print axioms FLT215.PowerShear.Jet.Queries.LabRow.translate
#print axioms FLT215.PowerShear.Jet.Queries.realize_witness
