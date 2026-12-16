import ArenaLab215
import WindowLedger215
import PrecisionBridge215

/-! Fix the model at a draw, place and temperature, before specifying any
table, weight vector, labels or accuracy. Work along its own stages. -/

set_option autoImplicit false
noncomputable section
namespace FLT215
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.Beal
open Tables Tables.GridFinite Tables.GridFinite.Entry Tables.GridFinite.Precision
open Tables.GridFinite.Union Filter Topology
open scoped Classical

namespace FixedPlaces
variable {K : Subfield ℂ} [NumberField K] {H : ColdPrice K}
  {A : Type} [Field A] [Algebra K A] [IsGalois K A] [IsAlgClosed A]
  (C : FixedPlaces H A) {s : Finset (FinPlace K)} (p : C.Draw s) (a : s)
  {t : ℝ} (ht : 0 < t) {r : ℕ} (w : Fin r → ℝ)

def universePrice : Extension (Temperature.price (p a).2.price ht) (Prod.fst : Address → ℝ) :=
  Classical.choice (exists_extension _ (C.thermal_nontrivial p a ht))

theorem hot_prime : Temperature.av (p a).2.price ht (a.val.resPrime.val : A) < 1 := by
  let Q := C.arena p a ht (fun _ : Fin 0 => (0 : ℝ))
  rw [← Q.old_av,map_natCast]
  exact C.arena_prime p a ht _

variable [CharZero A] [CharZero (Ambient A)]

def lab : LocalModel (Ambient A) a.val.resPrime :=
  (C.universePrice p a ht).lab (C.thermal_nontrivial p a ht) a.val.resPrime (C.hot_prime p a ht) ∅

theorem lab_price {X : Type} [Finite X] (N : Layout Plane X) (f : X → RatField A r) :
    (C.lab p a ht).price.real N (embed A (names w) ∘ f) = (C.arena p a ht w).price.real N f :=
  (C.universePrice p a ht).table (names w) (C.arena p a ht w) N f

theorem lab_abs (x : RatField A r) :
    (C.lab p a ht).av (embed A (names w) x) = (C.arena p a ht w).av x :=
  (C.universePrice p a ht).scalar (names w) (C.arena p a ht w) x

theorem lab_level (i : LocalModel.ι (Ambient A)) :
    embed A (names w) (C.precision p a ht w i.1).val = (Lab.level (C.lab p a ht) i).val := by
  change embed A (names w) ((a.val.resPrime.val : RatField A r) ^ (i.1 + 1)) =
    (a.val.resPrime.val : Ambient A) ^ (i.1 + 1)
  rw [map_pow,map_natCast]

private theorem alg_map {F B : Type} [Field F] [Field B] [CharZero B]
    (f : F →+* B) {x : F} (h : IsAlgebraic ℤ x) : IsAlgebraic ℚ (f x) :=
  h.ringHom_of_comp_eq (algebraMap ℤ ℚ) f (algebraMap ℤ ℚ).injective_int
    (Subsingleton.elim _ _)

theorem lab_integer (B : Batch (C.arena p a ht w).av) (j : B.Id) :
    embed A (names w) (B.value j) ∈ (C.lab p a ht).O := by
  rcases B.valid j with h|h
  · exact (C.lab p a ht).mem_O_of_lt ((C.lab_abs p a ht w _).trans_lt h)
  exact (C.lab p a ht).mem_O_of_alg ((C.lab_abs p a ht w _).trans_le (B.bound j))
    (alg_map (embed A (names w)) h)

theorem lab_cover (B : Batch (C.arena p a ht w).av) :
    ∀ᶠ i in LocalModel.U (Ambient A), ∀ j, embed A (names w) (B.value j) ∈ (C.lab p a ht).S i :=
  eventually_all.mpr fun j => (C.lab p a ht).eventually_mem_S (C.lab_integer p a ht w B j)

theorem moving_cover {J : Type} [Finite J] (B : ℕ → Batch (C.arena p a ht w).av)
    (q : ∀ n, J → (B n).Id) :
    ∀ᶠ i in LocalModel.U (Ambient A), ∀ j,
      embed A (names w) ((B i.1).value (q i.1 j)) ∈ (C.lab p a ht).S i := by
  refine eventually_all.mpr fun j => ?_
  exact (C.lab p a ht).eventually_mem_S_seq
    (fun n => embed A (names w) ((B (n-1)).value (q (n-1) j)))
    (fun n => C.lab_integer p a ht w _ _)

end FixedPlaces

theorem stage_index {B : Type} : Tendsto (fun i : LocalModel.ι B => i.1)
    (LocalModel.U B).toFilter atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [LocalModel.eventually_ge_mem (B := B) (n+1) ∅] with i hi
  exact Nat.le_of_succ_le_succ hi.1

end FLT215

#print axioms FLT215.FixedPlaces.universePrice
#print axioms FLT215.FixedPlaces.lab_price
#print axioms FLT215.FixedPlaces.lab_abs
#print axioms FLT215.FixedPlaces.lab_level
#print axioms FLT215.FixedPlaces.lab_cover
#print axioms FLT215.FixedPlaces.moving_cover
#print axioms FLT215.stage_index
