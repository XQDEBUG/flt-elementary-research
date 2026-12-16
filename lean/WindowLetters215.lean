import RecordedOrigin215
import LabelTable215

/-! Ordinary and extra letters retain their full word. The root exponent
is fixed before the unit acting on the expansion is chosen. -/

set_option autoImplicit false
noncomputable section
namespace FLT215
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open Tables Fourier
open scoped Classical NumberField

variable {A : Type} [Field A] {ζ : A} {M : ℕ} [NeZero M]

structure Letters (ζ : A) (M : ℕ) [NeZero M] where
  root : IsPrimitiveRoot ζ M
  P : Type
  [finite : Fintype P]
  order : P → ℕ
  divides : ∀ i, order i ∣ M

attribute [instance] Letters.finite

namespace Letters
variable (E : Letters ζ M)

abbrev Word := ∀ i, Slot A (E.order i)
abbrev perm (h : (ZMod M)ˣ) : Equiv.Perm E.Word := wordPerm E.divides h
def value (w : E.Word) := wordValue w
def exponent (w : E.Word) := (word_expansion E.root E.divides w).choose

theorem power (w : E.Word) : ζ ^ E.exponent w = E.value w :=
  (word_expansion E.root E.divides w).choose_spec.2.1

theorem integral (w : E.Word) : IsIntegral ℤ (E.value w) := by
  rw [← E.power]
  have h : IsIntegral ℤ ζ := IsIntegral.of_pow (NeZero.pos M) (by
    rw [E.root.pow_eq_one]; exact isIntegral_one)
  exact h.pow _

theorem norm (ρ : A →+* ℂ) (w : E.Word) : ‖ρ (E.value w)‖ = 1 := by
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (NeZero.ne M)).mp
  rw [← norm_pow,← map_pow,← E.power,pow_right_comm,E.root.pow_eq_one,one_pow,map_one,norm_one,one_pow]

variable (K : Type) [Field K] [NumberField K] [Algebra K A]

def raw (w : E.Word) : Polynomial (𝓞 K) := Polynomial.X ^ E.exponent w

theorem eval (w : E.Word) :
    Polynomial.eval₂RingHom (Lifted.coeffMap K A) ζ (E.raw K w) = E.value w := by
  simp [raw,E.power]

theorem act (h : (ZMod M)ˣ) (w : E.Word) :
    Polynomial.eval₂RingHom (Lifted.coeffMap K A) (phase ζ h) (E.raw K w) = E.value (E.perm h w) := by
  have he := (word_expansion E.root E.divides w).choose_spec.2.2 h
  change E.value (E.perm h w) = phase ζ h ^ E.exponent w at he
  simp [raw,he]

end Letters

namespace Tables.RearWord
variable (W : RearWord) {U X : Type} [Fintype U] [Finite X] [Nonempty X]

structure Copies (U : Type) where
  rep : U → Type
  [finite : ∀ i, Fintype (rep i)]
  zero : ∀ i, rep i
  drift : ∀ i, rep i → Plane
  at_zero : ∀ i, drift i (zero i) = 0

attribute [instance] Copies.finite
instance (C : Copies U) (i : U) : Nonempty (C.rep i) := ⟨C.zero i⟩

def enlarge (X : Type) [Finite X] [Nonempty X] (C : Copies U) : RearWord where
  blocks := W.blocks ⊕ U
  copies := Sum.elim W.copies C.rep
  copiesFin := by rintro (i|i); exact W.copiesFin i; exact C.finite i
  copiesNe := by rintro (i|i); exact W.copiesNe i; exact ⟨C.zero i⟩
  labels := Sum.elim W.labels (fun _ => X)
  labelsFin := by rintro (i|i); exact W.labelsFin i; exact ‹Finite X›
  labelsNe := by rintro (i|i); exact W.labelsNe i; exact ‹Nonempty X›
  position := fun i => match i with
    | .inl b => W.position b
    | .inr j => C.drift j

variable (C : Copies U)

def input (y : (W.enlarge X C).Inputs) : W.Inputs := fun b => y (.inl b)
def fresh (y : (W.enlarge X C).Inputs) (i : U) : X := y (.inr i)

def separate : (W.enlarge X C).Inputs ≃ (W.Inputs × (U → X)) where
  toFun := fun y => (W.input C y,W.fresh C y)
  invFun := fun y i => match i with
    | .inl b => y.1 b
    | .inr j => y.2 j
  left_inv := fun y => funext fun i => by cases i <;> rfl
  right_inv := fun y => rfl

def onFresh (p : Equiv.Perm X) : ∀ b, Equiv.Perm ((W.enlarge X C).labels b) :=
  fun b => match b with
    | .inl i => Equiv.refl (W.labels i)
    | .inr _ => p

def together (o : ∀ b, W.copies b) : ∀ b, (W.enlarge X C).copies b :=
  fun b => match b with
    | .inl i => o i
    | .inr i => C.zero i

theorem together_zero {o : ∀ b, W.copies b} (ho : ∀ b, W.position b (o b) = 0) :
    ∀ b, (W.enlarge X C).position b (W.together C o b) = 0 := by
  rintro (b|i)
  · exact ho b
  · exact C.at_zero i

end Tables.RearWord
end FLT215

#print axioms FLT215.Letters.integral
#print axioms FLT215.Letters.norm
#print axioms FLT215.Letters.eval
#print axioms FLT215.Letters.act
#print axioms FLT215.Tables.RearWord.separate
#print axioms FLT215.Tables.RearWord.together_zero
