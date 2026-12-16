import WindowBound215
import RecordSites215

/-! A finite list of polynomial windows, with all weights and positions
specified before drawing. Original and changed states use one auxiliary
sample. No upper bound on the auxiliary unit-torus norm is an input. -/

set_option autoImplicit false
noncomputable section
namespace FLT215
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith
open Tables Tables.RearWord Tables.GridFinite Tables.GridFinite.Window
open scoped Classical NumberField

variable {K : Subfield ℂ} [NumberField K] {A : Type} [Field A] [Algebra K A]
  {ζ : A} {M : ℕ} [NeZero M] {E : Letters ζ M} {ρ : A →+* ℂ}

structure Occurrence (K : Subfield ℂ) [NumberField K] [Algebra K A] (E : Letters ζ M)
    (ρ : A →+* ℂ) (d : ℕ) where
  W : RearWord
  T : Type
  [finiteT : Finite T]
  I : Type
  [finiteI : Fintype I]
  U : I → Type
  [finiteU : ∀ i, Fintype (U i)]
  D : Windows K E W T U
  O : Type
  P : Type
  [finiteO : Fintype O]
  [finiteP : Fintype P]
  sites : LabelAction.Sites (D.action d) O P
  t : ℝ
  ht : 0 < t
  w : Fin (width I) → ℝ
  y : Fin (width I) → ℝ
  s : I → ℝ
  z : I → ℝ
  hx : ∀ x i, ‖ρ (Lifted.coeffMap K A (D.signal x i))‖ ≤ s i
  hL : ∀ i, 0 < D.ceiling ρ s y i
  hz : ∀ i, 0 < z i
  hz' : ∀ i, z i < 1
  hu : ∀ i, y (privateVars i).u = Real.log ((1-z i)/D.ceiling ρ s y i)
  hv : ∀ i, y (privateVars i).v = Real.log (z i * D.ceiling ρ s y i / (1-z i))
  hw : ∀ i : I, (privateVars i).Allowed w
  hy : ∀ i : I, (privateVars i).Allowed (w + t • y)

attribute [instance] Occurrence.finiteT Occurrence.finiteI Occurrence.finiteU
  Occurrence.finiteO Occurrence.finiteP

variable {d : ℕ}
namespace Occurrence
variable (R : Occurrence K E ρ d)

abbrev test := R.D.test d R.sites.positions

def state (b : Bool) : Fin R.test.r → ℝ := if b then R.w + R.t • R.y else R.w

theorem valid (b : Bool) : R.test.admissible (R.state b) := by
  cases b
  · exact R.D.admissible d R.sites.positions R.hw
  · exact R.D.admissible d R.sites.positions R.hy

theorem bounded : R.test.bounded ρ R.y :=
  R.D.bounded ρ d R.sites.positions R.s R.z R.y R.hx R.hL R.hz R.hz' R.hu R.hv

theorem cost {n : ℕ} (hn : d+1 = n^2) : R.test.chargeBound =
    Real.log (Nat.card R.D.all.Inputs) / 2 + (Nat.card R.I : ℝ) * Real.log n :=
  R.D.square_count d R.sites.positions hn

end Occurrence

namespace FixedPlaces
variable {H : ColdPrice K} [IsGalois K A] [IsAlgClosed A]
  [Subsingleton (NumberField.InfinitePlace K)] (C : FixedPlaces H A)
  {J : Type} [Fintype J] [Nonempty J]

def WindowDraws (R : J → Occurrence K E ρ d) (s : Finset (FinPlace K)) (v : FinPlace K)
    (ε τ : ℝ) : Prop :=
  ∃ (Q : Mixture (C.Draw s) (Fintype.card J)) (u : ℝ) (hu : 0 < u) (p : C.Draw {v}),
    u < τ ∧
    (∀ i, ∀ keep : Finset s,
      Q.mean (fun q => ∑ a ∈ keep, a.val.place.weight *
        C.rearLoss (R i).test.path d (R i).w (R i).ht q a) +
      ((R i).test.path.value C.cold.toPrice d (R i).w -
        (R i).test.path.value C.cold.toPrice d ((R i).state true)) ≤ (R i).t * (R i).test.chargeBound) ∧
    (∑ j : J × Bool, C.rearLoss (R j.1).test.path d ((R j.1).state j.2) hu p (single v)) < ε ∧
    (∀ i b, 0 ≤ C.rearLoss (R i).test.path d ((R i).state b) hu p (single v)) ∧
    ∀ (c : J × Bool → ℝ) (b : ℝ), 0 ≤ b → (∀ j, |c j| ≤ b) →
      |∑ j, c j * C.rearLoss (R j.1).test.path d ((R j.1).state j.2) hu p (single v)| ≤ b * ε

theorem window_draws (hi : Complex.I ∈ K) (gap : PowerGap H (.mk K.subtype))
    (R : J → Occurrence K E ρ d) (s : Finset (FinPlace K)) (v : FinPlace K)
    {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ) : C.WindowDraws R s v ε τ := by
  obtain ⟨Q,hQ⟩ := C.recorded_change hi gap ρ E.root v (fun i => (R i).test)
    (fun i => (R i).state false) (fun i => (R i).valid false) (fun i => (R i).y)
    (fun i => (R i).t) (fun i => (R i).ht) (fun i => (R i).valid true) (fun i => (R i).bounded) s
  obtain ⟨u,hu,p,ht,hs,hp,he⟩ := C.recorded_auxiliary hi gap ρ E.root v
    (fun j : J × Bool => (R j.1).test) (fun j => (R j.1).state j.2)
    (fun j => (R j.1).valid j.2) hε hτ
  exact ⟨Q,u,hu,p,ht,hQ,hs,fun i b => hp (i,b),he⟩

end FixedPlaces

theorem PowerGap.all_window_lists {H : ColdPrice K} [IsGalois K A] [IsAlgClosed A]
    [Subsingleton (NumberField.InfinitePlace K)] (hi : Complex.I ∈ K) (gap : PowerGap H (.mk K.subtype)) :
    ∃ C : FixedPlaces H A, ∀ {ζ : A} {M : ℕ} [NeZero M] {E : Letters ζ M} {ρ : A →+* ℂ}
      {d : ℕ} {J : Type} [Fintype J] [Nonempty J] (R : J → Occurrence K E ρ d)
      (s : Finset (FinPlace K)) (v : FinPlace K) {ε τ : ℝ}, 0 < ε → 0 < τ → C.WindowDraws R s v ε τ := by
  obtain ⟨C⟩ := gap.fixed_places hi A
  refine ⟨C,?_⟩
  intro ζ M _ E ρ d J _ _ R s v ε τ hε hτ
  exact C.window_draws hi gap R s v hε hτ

end FLT215

#print axioms FLT215.Occurrence.valid
#print axioms FLT215.Occurrence.bounded
#print axioms FLT215.Occurrence.cost
#print axioms FLT215.FixedPlaces.window_draws
#print axioms FLT215.PowerGap.all_window_lists
