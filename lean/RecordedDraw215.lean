import RecordedOrbit215
import RearAuxiliary215

/-! Draws for actual recorded tables. The auxiliary estimate uses the
coefficient sum at radius one, with no assumption on the signal size. -/

set_option autoImplicit false
noncomputable section
namespace FLT215
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith
open Tables Tables.GridFinite Tables.RearWord
open scoped Classical

variable {A : Type} [Field A] {M : ℕ} [NeZero M] {ζ : A}

theorem unit_bound {X : Type} [Finite X] {r : ℕ} (ρ : A →+* ℂ) (F : X → Poly A r) :
    ∃ L, TorusBound ρ F 0 L := by
  let _ := Fintype.ofFinite X
  let a (x : X) := ∑ d ∈ (F x).support, ‖ρ ((F x).coeff d)‖
  let b := Real.sqrt (∑ x, (a x)^2)
  refine ⟨b,fun z hz => ?_⟩
  have hn (i) : ‖z i‖ = 1 := by simpa using hz i
  rw [finsum_eq_sum_of_fintype]
  refine le_trans (b := b) (Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ => ?_))
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp b))
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [MvPolynomial.coe_eval₂Hom,MvPolynomial.eval₂_eq']
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  simp [norm_prod,hn]

structure RecordedTest (K : Type) [Field K] [NumberField K] [Algebra K A]
    (ζ : A) (M : ℕ) [NeZero M] where
  W : RearWord
  T : Type
  J : Type
  [finiteT : Finite T]
  [finiteJ : Finite J]
  r : ℕ
  D : ℕ
  B : LabelAction W K ζ M T J r
  S : B.Positions
  unit : J
  unit_eq : ∀ y, B.row ζ y unit = 1
  degree : ∀ y, Degree (B.row ζ y) D

attribute [instance] RecordedTest.finiteT RecordedTest.finiteJ

namespace RecordedTest
variable {K : Type} [Field K] [NumberField K] [Algebra K A] (R : RecordedTest K ζ M)

abbrev table := R.B.labelled R.S
abbrev path := R.B.path R.S R.unit R.unit_eq
def chargeBound := Real.log (Nat.card (R.W.Inputs × R.J)) / 2
def admissible (w : Fin R.r → ℝ) := ∀ y j, IntegralRow w (R.B.row ζ y j)
def bounded (ρ : A →+* ℂ) (w : Fin R.r → ℝ) :=
  ∀ z : Fin R.r → ℂ, (∀ i, ‖z i‖ = Real.exp (w i)) →
    ∀ y j, ‖MvPolynomial.eval₂Hom ρ z (R.B.row ζ y j)‖ ≤ 1

theorem nz : R.table.poly ≠ 0 := R.B.nonzero R.S R.unit R.unit_eq
theorem deg : Degree R.table.poly R.D := R.B.degree R.S R.degree
theorem valid {w : Fin R.r → ℝ} (hw : R.admissible w) : R.path.Valid w :=
  R.B.valid R.S R.unit R.unit_eq hw
theorem torus {ρ : A →+* ℂ} {w : Fin R.r → ℝ} (hb : R.bounded ρ w) :
    TorusBound ρ R.table.poly w R.chargeBound := by
  let _ : Nonempty R.J := ⟨R.unit⟩
  exact R.B.torus R.S ρ w hb
end RecordedTest

namespace FixedPlaces
variable {K : Subfield ℂ} [NumberField K] {H : ColdPrice K}
  [Algebra K A] [IsGalois K A] [IsAlgClosed A] [Subsingleton (NumberField.InfinitePlace K)]
  (C : FixedPlaces H A) (hi : Complex.I ∈ K) (gap : PowerGap H (.mk K.subtype))
  (ρ : A →+* ℂ) (hζ : IsPrimitiveRoot ζ M) (v : FinPlace K)
  {I : Type} [Fintype I] [Nonempty I] (R : I → RecordedTest K ζ M)
  (z : ∀ i, Fin (R i).r → ℝ) (hz : ∀ i, (R i).admissible (z i))

include hi gap ρ hζ v hz in
theorem recorded_change (y : ∀ i, Fin (R i).r → ℝ) (t : I → ℝ) (ht : ∀ i, 0 < t i)
    (hy : ∀ i, (R i).admissible (z i + t i • y i)) (hb : ∀ i, (R i).bounded ρ (y i))
    (s : Finset (FinPlace K)) :
    ∃ Q : Mixture (C.Draw s) (Fintype.card I), ∀ i, ∀ keep : Finset s,
      Q.mean (fun p => ∑ a ∈ keep, a.val.place.weight *
        C.rearLoss (R i).path (R i).D (z i) (ht i) p a) +
      ((R i).path.value C.cold.toPrice (R i).D (z i) -
        (R i).path.value C.cold.toPrice (R i).D (z i + t i • y i)) ≤ t i * (R i).chargeBound :=
  C.rear_change hi gap ρ hζ v (fun i => (R i).table) (fun i => (R i).path)
    (fun i => (R i).nz) (fun i => (R i).deg) z y t ht (fun i => (R i).chargeBound)
    (fun i => (R i).torus (hb i)) (fun i => (R i).valid (hz i)) (fun i => (R i).valid (hy i)) s

include hi gap ρ hζ v hz in
theorem recorded_auxiliary {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ) :
    ∃ (t : ℝ) (ht : 0 < t) (p : C.Draw {v}), t < τ ∧
      (∑ i, C.rearLoss (R i).path (R i).D (z i) ht p (single v)) < ε ∧
      (∀ i, 0 ≤ C.rearLoss (R i).path (R i).D (z i) ht p (single v)) ∧
      ∀ (c : I → ℝ) (b : ℝ), 0 ≤ b → (∀ i, |c i| ≤ b) →
        |∑ i, c i * C.rearLoss (R i).path (R i).D (z i) ht p (single v)| ≤ b * ε := by
  choose L hb using fun i => unit_bound ρ (R i).table.poly
  exact C.rear_auxiliary hi gap ρ hζ v (fun i => (R i).table) (fun i => (R i).path)
    (fun i => (R i).nz) (fun i => (R i).deg) z L hb (fun i => (R i).valid (hz i)) hε hτ

end FixedPlaces
end FLT215

#print axioms FLT215.unit_bound
#print axioms FLT215.RecordedTest.valid
#print axioms FLT215.RecordedTest.torus
#print axioms FLT215.FixedPlaces.recorded_change
#print axioms FLT215.FixedPlaces.recorded_auxiliary
