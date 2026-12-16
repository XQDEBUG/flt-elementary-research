import PrimeDraw215
import PrimeChange215

/-! The selected slot and the rest of a word are read in the same
stage ring as the retained ledger, also at the auxiliary place. -/

set_option autoImplicit false
noncomputable section
namespace FLT215
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.Beal
open Tables Tables.RearWord Tables.GridFinite Tables.GridFinite.Window Tables.GridFinite.Union
open PrimeLetters WindowPlan Filter Topology
open scoped Classical NumberField

namespace PrimeLetters
variable {A : Type} [Field A] [CharZero A] [IsAlgClosed A] {P : Finset Nat.Primes}
  {p : Nat.Primes} {n : ℕ} (hp : p ∈ P) (w : (alphabet P n A).Word)

def slot : Symbol A p n := w ⟨p,hp⟩

def other (hp : p ∈ P) (w : (alphabet P n A).Word) : (alphabet P n A).Word :=
  Function.update (β := fun j : P => Symbol A j.val n) w ⟨p,hp⟩ none

theorem split_word : (alphabet P n A).value w =
    Fourier.slotValue (slot hp w) * (alphabet P n A).value (other hp w) := by
  let i : P := ⟨p,hp⟩
  let f (z : ∀ j : P, Symbol A j.val n) (j : P) := Fourier.slotValue (z j)
  change (∏ j : P, f w j) = f w i * ∏ j : P, f (other hp w) j
  have h : f (other hp w) i = 1 :=
    congrArg (fun z : Symbol A i.val n => Fourier.slotValue z)
      (Function.update_self (β := fun j : P => Symbol A j.val n) i none w)
  rw [← Finset.mul_prod_erase _ (f w) (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (f (other hp w)) (Finset.mem_univ i),h,one_mul]
  refine congrArg (f w i * ·) (Finset.prod_congr rfl fun j hj => ?_)
  exact congrArg (fun z : Symbol A j.val n => Fourier.slotValue z)
    (Function.update_of_ne (β := fun j : P => Symbol A j.val n)
      (Finset.mem_erase.mp hj).1 none w).symm

variable {B : Type} [Field B] [CharZero B] (N : LocalModel B p) (k : LocalModel.ι B)
  (ι : A →+* B)

theorem word_unit (hw : ι ((alphabet P n A).value w) ∈ N.S k) :
    IsUnit (N.red k (ι ((alphabet P n A).value w))) := by
  let E := alphabet P n A
  have eq : E.value w ^ modulus P n = 1 := by
    rw [← E.power,pow_right_comm,E.root.pow_eq_one,one_pow]
  have h : N.red k (ι (E.value w)) ^ modulus P n = 1 := by
    rw [← N.red_pow hw,← map_pow,eq,map_one,N.red_one]
  apply (isUnit_pow_iff (NeZero.ne (modulus P n))).mp
  rw [h]
  exact isUnit_one

def ReadySlot (P : Finset Nat.Primes) (n : ℕ) : Prop :=
  p ∈ P ∧ StageSlot N k ι n ∧ ∀ z : (alphabet P n A).Word, ι ((alphabet P n A).value z) ∈ N.S k

include hp in
theorem ready_slot : ∀ᶠ l in LocalModel.U B, ReadySlot N l ι P n := by
  filter_upwards [stage_slot N ι n,all_word_mem N ι (alphabet P n A)] with l hs hw
  exact ⟨hp,hs,hw⟩

theorem divide_slot (hr : ReadySlot N k ι P n) :
    ∃ u : (N.R k)ˣ, N.red k (ι ((alphabet P n A).value w)) =
      (inStage N k ι n (slot hr.1 w) + if slot hr.1 w = none then 1 else 0) * u.val := by
  obtain ⟨u,hu⟩ := word_unit (other hr.1 w) N k ι (hr.2.2 _)
  refine ⟨u,?_⟩
  rw [hu,← hr.2.1.2.2.2.1,split_word hr.1 w,map_mul,N.red_mul (hr.2.1.1 _).2 (hr.2.2 _)]

end PrimeLetters

variable {K : Subfield ℂ} [NumberField K] {A : Type} [Field A] [Algebra K A]
  [IsGalois K A] [IsAlgClosed A] {H : ColdPrice K}

namespace FixedPlaces
variable [CharZero A] [CharZero (Ambient A)]
  {s : Finset (FinPlace K)} {v : FinPlace K} {n d : ℕ} {ρ : A →+* ℂ}
  {J Key : Type} [Fintype J] {R : J → Occurrence K (alphabet (below s v) n A) ρ d}
  (C : FixedPlaces H A) (L : WindowLedger R Key)

theorem joint_slots {m : ℕ} (Q : Mixture (C.Draw s) m) (q : C.Draw {v}) {u : ℝ} (hu : 0 < u) :
    ∀ᶠ k in LocalModel.U (Ambient A),
      ReadySlot (C.lab q (single v) hu) k (base A) (below s v) n ∧
      ∀ i a, ∀ t : temperatures R,
        ReadySlot (C.lab (Q.point i) a (temp_pos t)) k (base A) (below s v) n := by
  refine Filter.Eventually.and (ready_slot (below_mem s v).1 _ _) ?_
  exact eventually_all.mpr fun i => eventually_all.mpr fun a => eventually_all.mpr fun t =>
    ready_slot ((below_mem s v).2 _ a.property) _ _

variable [Nonempty J] [Subsingleton (NumberField.InfinitePlace K)]

def jointDraws (ε τ : ℝ) : Prop :=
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
    ∀ δ : ℝ, 0 < δ → ∀ᶠ k in LocalModel.U (Ambient A),
      (C.witnessAt L q (single v) hu δ k ∧
        ReadySlot (C.lab q (single v) hu) k (base A) (below s v) n) ∧
      ∀ i a, ∀ t : temperatures R, C.witnessAt L (Q.point i) a (temp_pos t) δ k ∧
        ReadySlot (C.lab (Q.point i) a (temp_pos t)) k (base A) (below s v) n

theorem joint_draws {ε τ : ℝ} (h : C.witnessDraws L s v ε τ) : C.jointDraws L ε τ := by
  obtain ⟨Q,u,hu,q,hu',hQ,hs,hp,he,hk⟩ := h
  refine ⟨Q,u,hu,q,hu',hQ,hs,hp,he,fun δ hδ => ?_⟩
  filter_upwards [hk δ hδ,C.joint_slots (R := R) Q q hu] with k h₁ h₂
  exact ⟨⟨h₁.1,h₂.1⟩,fun i a t => ⟨h₁.2 i a t,h₂.2 i a t⟩⟩

end FixedPlaces

theorem PowerGap.joint_lists [Subsingleton (NumberField.InfinitePlace K)]
    (hi : Complex.I ∈ K) (gap : PowerGap H (.mk K.subtype)) :
    letI : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
    letI : CharZero (Ambient A) := charZero_of_injective_ringHom (base A).injective
    ∃ C : FixedPlaces H A, ∀ {J : Type} [Fintype J] [Nonempty J] (P : J → WindowPlan K)
      (ρ : A →+* ℂ) (e : Plane) (c : ℝ) (hc : 0 < c) (back : ∀ j, (P j).Covers ((-c) • e)),
      ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ S : ℝ in atTop, ∃ h : AllReady ρ S δ P,
        ∀ (s : Finset (FinPlace K)) (v : FinPlace K),
          Tendsto (budget P ρ e S δ h (below s v)) atTop (𝓝 0) ∧
          ∀ {Key : Type} (key : ∀ j, Fin (width (P j).I) ↪ Key) (n : ℕ),
            C.jointDraws (ledger (alphabet (below s v) n A) ρ e c S δ P hc back key
              (n+1) (degree n) (power_pos n) h) (tolerance n) (tolerance n ^ 2) := by
  letI : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  letI : CharZero (Ambient A) := charZero_of_injective_ringHom (base A).injective
  obtain ⟨C,hC⟩ := PowerGap.prime_lists (A := A) hi gap
  refine ⟨C,?_⟩
  intro J _ _ P ρ e c hc back
  refine (hC P ρ e c hc back).mono fun δ hδ => hδ.mono fun S hS => ?_
  obtain ⟨h,hE⟩ := hS
  refine ⟨h,fun s v => ⟨(hE s v).1,?_⟩⟩
  intro Key key n
  exact C.joint_draws _ ((hE s v).2 key n)

end FLT215

#print axioms FLT215.PrimeLetters.split_word
#print axioms FLT215.PrimeLetters.word_unit
#print axioms FLT215.PrimeLetters.ready_slot
#print axioms FLT215.PrimeLetters.divide_slot
#print axioms FLT215.FixedPlaces.joint_slots
#print axioms FLT215.FixedPlaces.joint_draws
#print axioms FLT215.PowerGap.joint_lists
