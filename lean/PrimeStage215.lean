import PrimeFixed215

/-! Projection from a stage ring to the first precision quotient. The
   section of the modified letters is taken in this very stage. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.PrimeLetters
open OAI.NumberTheory.Beal
open Tables.GridFinite Tables.GridFinite.Precision Filter
open scoped Classical

variable {A B : Type} [Field A] [Field B] [CharZero B] {p : Nat.Primes}
  (L : LocalModel B p) (k : LocalModel.ι B)

theorem stage_le : Ideal.span ({Lab.level L k} : Set (integers L.ultra)) ≤
    Ideal.span ({atPrime L} : Set (integers L.ultra)) := by
  rw [Ideal.span_singleton_le_iff_mem,Ideal.mem_span_singleton]
  change atPrime L ∣ (Lab.level L k)
  have e : Lab.level L k = atPrime L ^ LocalModel.prec k := Subtype.ext rfl
  rw [e]
  exact dvd_pow_self _ (LocalModel.prec_pos k).ne'

def toPrime : L.R k →+* ModP L :=
  (Ideal.Quotient.factor (stage_le L k)).comp (Lab.encode L k)

theorem toPrime_red {x : B} (hx : x ∈ L.S k) :
    toPrime L k (L.red k x) = reduce (atPrime L) (Lab.integral L k ⟨x,hx⟩) := by
  change Ideal.Quotient.factor (stage_le L k) (Lab.code L k (L.red k x)) = _
  rw [Lab.code_red L k hx]
  rfl

theorem toPrime_lift (x : L.R k) :
    toPrime L k x = reduce (atPrime L) (Lab.rep L k x) := rfl

variable (ι : A →+* B) (n : ℕ)

def inStage (z : Symbol A p n) := L.red k (ι (modified z))

theorem lift_agrees (z : Symbol A p n) (hz : ι (modified z) ∈ L.S k) :
    toPrime L k (inStage L k ι n z) = (intoSmall L ι n z).val :=
  toPrime_red L k hz

theorem original_mem (z : Symbol A p n) : ι (Fourier.slotValue z) ∈ L.O := by
  rw [modified_eq,map_add]
  apply L.O.add_mem (modified_mem L ι n z)
  split <;> simp

theorem all_word_mem {M : ℕ} [NeZero M] {ζ : A} (E : Letters ζ M) :
    ∀ᶠ k in LocalModel.U B, ∀ z : E.Word, ι (E.value z) ∈ L.S k := by
  exact eventually_all.mpr fun z => L.eventually_mem_S
    (L.mem_O_of_isIntegral ((E.integral z).map (ι.toIntAlgHom)))

variable [CharZero A] [IsAlgClosed A]

def StageSlot : Prop :=
  (∀ z : Symbol A p n, ι (modified z) ∈ L.S k ∧ ι (Fourier.slotValue z) ∈ L.S k) ∧
  Function.Injective (inStage L k ι n) ∧
  (∀ z, toPrime L k (inStage L k ι n z) = (smallEquiv L ι n z).val) ∧
  (∀ z, L.red k (ι (Fourier.slotValue z)) = inStage L k ι n z + if z = none then 1 else 0) ∧
  (∀ x : smallRing L n, ∃! z, toPrime L k (inStage L k ι n z) = x.val)

theorem stage_slot : ∀ᶠ k in LocalModel.U B, StageSlot L k ι n := by
  have ho : ∀ᶠ k in LocalModel.U B, ∀ z : Symbol A p n, ι (Fourier.slotValue z) ∈ L.S k :=
    eventually_all.mpr fun z => L.eventually_mem_S (original_mem L ι n z)
  filter_upwards [stage_injective L ι n,ho] with k hk hold
  have he (z) : toPrime L k (inStage L k ι n z) = (smallEquiv L ι n z).val :=
    lift_agrees L k ι n z (hk.1 z)
  refine ⟨fun z => ⟨hk.1 z,hold z⟩,hk.2,he,?_,?_⟩
  · intro z
    rw [modified_eq,map_add,L.red_add (hk.1 z) (by split <;> simp)]
    unfold inStage
    split <;> simp
  · intro x
    refine ⟨(smallEquiv L ι n).symm x,by dsimp only; rw [he,Equiv.apply_symm_apply],?_⟩
    intro z hz
    rw [he] at hz
    exact (Equiv.eq_symm_apply _).mpr (Subtype.ext hz)

end FLT215.PrimeLetters

#print axioms FLT215.PrimeLetters.toPrime
#print axioms FLT215.PrimeLetters.lift_agrees
#print axioms FLT215.PrimeLetters.all_word_mem
#print axioms FLT215.PrimeLetters.stage_slot
