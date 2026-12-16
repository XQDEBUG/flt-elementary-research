import WindowList215
import RearDilation215
import GaussScalar215

/-! Choose an extension once per draw, place, temperature and vector of
weights. The table, its degree and its moving rear do not enter the choice. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.FixedPlaces
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith
open Tables Tables.GridFinite Tables.GridFinite.Entry Tables.RearWord Filter Topology
open scoped Classical

variable {K : Subfield ℂ} [NumberField K] {H : ColdPrice K}
  {A : Type} [Field A] [Algebra K A] [IsGalois K A] [IsAlgClosed A]
  (C : FixedPlaces H A) {s : Finset (FinPlace K)} (p : C.Draw s) (a : s)
  {t : ℝ} (ht : 0 < t) {r : ℕ} (w : Fin r → ℝ)

def arena : RationalPrice (Temperature.price (p a).2.price ht) w :=
  Classical.choice (rational_price _ (C.thermal_nontrivial p a ht) w)

theorem arena_abs (j : Fin r) :
    (C.arena p a ht w).av (algebraMap (Poly A r) (RatField A r) (MvPolynomial.X j)) = Real.exp (-w j) :=
  (C.arena p a ht w).variable_abs (C.thermal_nontrivial p a ht) j

variable {M : ℕ} [NeZero M] {ζ : A} {X : Type} [Finite X]
  {F : LabelTable K ζ M X r} (B : RearPath F) {D : ℕ}

def fieldNet (R : ℝ) : ℝ :=
  (C.arena p a ht w).price.real (F.layout.map (B.point R))
    (algebraMap (Poly A r) (RatField A r) ∘ F.poly) - R * B.word.rate

def fieldValue : ℝ := limUnder atTop (C.fieldNet p a ht w B)

theorem arena_net (hf : F.poly ≠ 0) (hd : Degree F.poly D) :
    C.fieldNet p a ht w B = B.net (Temperature.price (p a).2.price ht) D w := by
  funext R
  exact congrArg (· - R * B.word.rate) ((C.arena p a ht w).polynomial _ hf hd)

theorem arena_value (hf : F.poly ≠ 0) (hd : Degree F.poly D) :
    C.fieldValue p a ht w B = B.value (Temperature.price (p a).2.price ht) D w := by
  rw [fieldValue,C.arena_net p a ht w B hf hd]
  rfl

theorem arena_tends (hf : F.poly ≠ 0) (hd : Degree F.poly D) (hw : B.Valid w) :
    Tendsto (C.fieldNet p a ht w B) atTop (𝓝 (C.fieldValue p a ht w B)) := by
  rw [C.arena_net p a ht w B hf hd,C.arena_value p a ht w B hf hd]
  exact B.tends _ hf hd hw (C.warm_limits F hf hd p a ht w)

variable [Subsingleton (NumberField.InfinitePlace K)] (hi : Complex.I ∈ K)
  (gap : PowerGap H (.mk K.subtype)) {E : Letters ζ M} {ρ : A →+* ℂ}
  (v : FinPlace K) {d : ℕ} {J : Type} [Fintype J] [Nonempty J]

def lossAt (T : RecordedTest K ζ M) (z : Fin T.r → ℝ) : ℝ :=
  T.path.value C.cold.toPrice T.D z - C.fieldValue p a ht z T.path

theorem lossAt_eq (T : RecordedTest K ζ M) (z : Fin T.r → ℝ) :
    C.lossAt p a ht T z = C.rearLoss T.path T.D z ht p a := by
  rw [lossAt,C.arena_value p a ht z T.path T.nz T.deg]
  rfl

include hi gap in
theorem field_draws (R : J → Occurrence K E ρ d) (s : Finset (FinPlace K))
    {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ) :
    ∃ (Q : Mixture (C.Draw s) (Fintype.card J)) (u : ℝ) (hu : 0 < u) (q : C.Draw {v}),
      u < τ ∧
      (∀ i, ∀ keep : Finset s,
        Q.mean (fun z => ∑ b ∈ keep, b.val.place.weight *
          C.lossAt z b (R i).ht (R i).test ((R i).state false)) +
        ((R i).test.path.value C.cold.toPrice d (R i).w -
          (R i).test.path.value C.cold.toPrice d ((R i).state true)) ≤ (R i).t * (R i).test.chargeBound) ∧
      (∑ j : J × Bool, C.lossAt q (single v) hu (R j.1).test ((R j.1).state j.2)) < ε ∧
      (∀ i b, 0 ≤ C.lossAt q (single v) hu (R i).test ((R i).state b)) ∧
      ∀ (c : J × Bool → ℝ) (b : ℝ), 0 ≤ b → (∀ j, |c j| ≤ b) →
        |∑ j, c j * C.lossAt q (single v) hu (R j.1).test ((R j.1).state j.2)| ≤ b * ε := by
  simp only [C.lossAt_eq]
  exact C.window_draws hi gap R s v hε hτ

include hi gap v in
theorem cancel_at_place (R : Occurrence K E ρ d) {m : ℕ} (Q : Mixture (C.Draw s) m)
    (g k Ω c c' σ Δ δ e₁ e₂ : ℝ) (hg : 0 < g) (hl : g ≤ 1) (hΩ : 0 ≤ Ω)
    (h₀ : k + Ω * (c + σ) - e₁ ≤ R.test.path.value C.cold.toPrice d (R.state false))
    (h₁ : Q.mean (fun z => C.fieldValue z a R.ht (g • R.state false) (R.test.path.dilate g)) ≤
      g * k + Ω * g * (c' + σ) + Δ + e₂) (hd : c' - c ≤ δ) :
    -(Ω * g * δ) - g * e₁ - e₂ ≤ R.test.path.value C.cold.toPrice d (R.state false) -
      Q.mean (fun z => C.fieldValue z a R.ht (R.state false) R.test.path) + Δ := by
  have h := C.rear_mean_shrink hi gap ρ E.root v R.test.path R.test.nz R.test.deg
    (R.test.valid (R.valid false)) a R.ht Q hg hl
  have he (z : C.Draw s) (x : Fin R.test.r → ℝ) (B : RearPath R.test.table) :=
    C.arena_value z a R.ht x B R.test.nz R.test.deg
  simp only [he] at h₁ ⊢
  exact Noise.cancel _ _ _ _ _ _ _ _ _ _ _ _ _ hg.le hΩ h h₀ h₁ hd

end FLT215.FixedPlaces

#print axioms FLT215.FixedPlaces.arena_abs
#print axioms FLT215.FixedPlaces.arena_net
#print axioms FLT215.FixedPlaces.arena_value
#print axioms FLT215.FixedPlaces.arena_tends
#print axioms FLT215.FixedPlaces.lossAt_eq
#print axioms FLT215.FixedPlaces.field_draws
#print axioms FLT215.FixedPlaces.cancel_at_place
