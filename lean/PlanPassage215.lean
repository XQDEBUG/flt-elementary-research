import PlanLedger215
import LedgerWitness215
import SquareTail215

/-! The same outer choices work for every power and every permitted
alphabet. Sum the actual squared-truncation errors over both occurrences
of every request. No convergence of individual noise prices is used. -/

set_option autoImplicit false
noncomputable section
namespace FLT215
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.Beal
open Tables Tables.RearWord Tables.GridFinite Tables.GridFinite.Window Tables.GridFinite.Union
open Filter Topology
open scoped Classical NumberField

variable {K : Subfield ℂ} [NumberField K] {A : Type} [Field A] [Algebra K A]

namespace WindowPlan

def degree (n : ℕ) := (n+1)^2 - 1

theorem degree_eq (n : ℕ) : degree n + 1 = (n+1)^2 := by
  exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by positivity))

theorem power_pos (n : ℕ) : 0 < ((n+1 : ℕ) : ℝ) := by positivity

variable {J : Type} [Fintype J] (P : J → WindowPlan K) (ρ : A →+* ℂ) (e : Plane) (S δ : ℝ)
  (h : AllReady ρ S δ P) {M : ℕ → ℕ} [∀ n, NeZero (M n)] {ζ : ℕ → A}
  (E : ∀ n, Letters (ζ n) (M n))

def series (n : ℕ) := tests (E n) ρ e S δ P (n+1) (degree n) (power_pos n) h

theorem tail_vanish (j : J) (q : Bool) (a b : Plane) :
    Tendsto (fun n => (series P ρ e S δ h E n j).tail q a b) atTop (𝓝 0) := by
  let B := P j
  let w := B.band.num B.formal δ S (B.logRadii ρ) q
  let c := fun i => (privateVars i).effective (B.formal i) w
  have hc (i) : 0 < c i := ((h.2 j).1 i q).1.positive
  refine Occurrence.tails_vanish (fun n => series P ρ e S δ h E n j) q a b degree_eq
    (fun _ => Equiv.refl B.I) c hc ?_
  intro n i
  have eq := B.band.effective_scale B.formal δ S (n+1 : ℕ) (B.logRadii ρ) i q (power_pos n)
  cases q <;> exact eq

def totalTail (n : ℕ) :=
  ∑ j : J × Bool, (series P ρ e S δ h E n j.1).tail j.2 ((-S) • e) (S^2 • e)

theorem totalTail_vanish : Tendsto (totalTail P ρ e S δ h E) atTop (𝓝 0) := by
  unfold totalTail
  simpa only [Finset.sum_const_zero] using
    tendsto_finsetSum (Finset.univ : Finset (J × Bool)) (fun j _ =>
      tail_vanish P ρ e S δ h E j.1 j.2 ((-S) • e) (S^2 • e))

end WindowPlan

open WindowPlan
variable [IsGalois K A] [IsAlgClosed A] {H : ColdPrice K}

theorem PowerGap.planned_lists [Subsingleton (NumberField.InfinitePlace K)]
    (hi : Complex.I ∈ K) (gap : PowerGap H (.mk K.subtype)) :
    letI : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
    letI : CharZero (Ambient A) := charZero_of_injective_ringHom (base A).injective
    ∃ C : FixedPlaces H A, ∀ {J : Type} [Fintype J] [Nonempty J] (P : J → WindowPlan K)
      (ρ : A →+* ℂ) (e : Plane) (c : ℝ) (hc : 0 < c) (back : ∀ j, (P j).Covers ((-c) • e)),
      ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ S : ℝ in atTop, ∃ h : AllReady ρ S δ P,
        ∀ {M : ℕ → ℕ} [∀ n, NeZero (M n)] {ζ : ℕ → A} (E : ∀ n, Letters (ζ n) (M n)),
          Tendsto (totalTail P ρ e S δ h E) atTop (𝓝 0) ∧
          ∀ {Key : Type} (key : ∀ j, Fin (width (P j).I) ↪ Key) (n : ℕ)
            (s : Finset (FinPlace K)) (v : FinPlace K) {ε τ : ℝ}, 0 < ε → 0 < τ →
              C.witnessDraws (ledger (E n) ρ e c S δ P hc back key (n+1) (degree n) (power_pos n) h)
                s v ε τ := by
  letI : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  letI : CharZero (Ambient A) := charZero_of_injective_ringHom (base A).injective
  obtain ⟨C,hC⟩ := PowerGap.witness_lists (A := A) hi gap
  refine ⟨C,?_⟩
  intro J _ _ P ρ e c hc back
  refine (WindowPlan.simultaneous ρ P).mono fun δ hδ => hδ.mono fun S h => ⟨h,?_⟩
  intro M _ ζ E
  refine ⟨totalTail_vanish P ρ e S δ h E,?_⟩
  intro Key key n s v ε τ hε hτ
  exact hC (ledger (E n) ρ e c S δ P hc back key (n+1) (degree n) (power_pos n) h) s v hε hτ

end FLT215

#print axioms FLT215.WindowPlan.degree_eq
#print axioms FLT215.WindowPlan.tail_vanish
#print axioms FLT215.WindowPlan.totalTail_vanish
#print axioms FLT215.PowerGap.planned_lists
