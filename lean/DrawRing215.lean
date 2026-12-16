import PrecisionRing215
import WindowArena215

/-! The rational prime below a sampled place works in the full field of
row variables at each positive temperature, including an auxiliary one. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.FixedPlaces
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith
open Tables.GridFinite Tables.GridFinite.Entry Tables.GridFinite.Precision
open scoped Classical

variable {K : Subfield ℂ} [NumberField K] {H : ColdPrice K}
  {A : Type} [Field A] [Algebra K A] [IsGalois K A] [IsAlgClosed A]
  (C : FixedPlaces H A) {s : Finset (FinPlace K)} (p : C.Draw s) (a : s)
  {t : ℝ} (ht : 0 < t) {r : ℕ} (w : Fin r → ℝ)

theorem arena_prime : (C.arena p a ht w).av a.val.resPrime.val < 1 := by
  let q := a.val.resPrime.val
  have h : C.av a.val (q : A) < 1 := by
    rw [← map_natCast (algebraMap K A),C.above]
    exact a.val.abv_resPrime_lt_one
  rw [← map_natCast (constants A r), (C.arena p a ht w).old_av]
  exact Real.rpow_lt_one (C.av a.val |>.nonneg (q : A)) h ht

theorem arena_ring (η : integers (C.arena p a ht w).price.ultra)
    (hη : 0 < (C.arena p a ht w).av η.val) {I : Type} [Finite I]
    (x : I → integers (C.arena p a ht w).price.ultra)
    (hx : ∀ i, Generator (C.arena p a ht w).av (x i).val) :
    ∃ B : Subring (Residues η), Finite B ∧ (∀ i, reduce η (x i) ∈ B) ∧
      ∃ lift : B → integers (C.arena p a ht w).price.ultra,
        lift 0 = 0 ∧ ∀ b, reduce η (lift b) = b.val :=
  common_ring η hη a.val.resPrime.property.pos (C.arena_prime p a ht w) x hx

end FLT215.FixedPlaces

#print axioms FLT215.FixedPlaces.arena_prime
#print axioms FLT215.FixedPlaces.arena_ring
