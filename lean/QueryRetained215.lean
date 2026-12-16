import QueryKernel215
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-! Corrected power queries for a finite additive subgroup of a principal quotient. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.PowerShear
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Witness
open scoped Classical

variable {S V Y Z E K R : Type} [AddCommGroup Y] [AddCommGroup Z] [AddCommGroup E]
  [Field K] [CommRing R] {v : AbsoluteValue K ℝ}

/-- Only the reductions of the chosen lifts have to respect addition. -/
theorem quotient_carry (φ : R →+* K) (η : R) (l : E → R)
    (ι : E →+ R ⧸ Ideal.span {η}) (hl : ∀ a, Ideal.Quotient.mk _ (l a) = ι a) :
    ∃ d : E → E → R, ∀ a b, φ (l (a+b)) = φ (l a) + φ (l b) + φ η * φ (d a b) := by
  have aux (a b : E) : η ∣ l (a+b) - (l a + l b) := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
    rw [map_add, hl, hl, hl, map_add]
  choose d hd using aux
  refine ⟨d,fun a b => ?_⟩
  rw [sub_eq_iff_eq_add.mp (hd a b), map_add, map_add, map_mul, add_comm]

def body (u η : K) (l : E → K) (port : Z × Y →+ E) (n : ℕ) (z : Z) (i : Y) :=
  query u η l n (port (z,i))

variable [Fintype E]

theorem implements (u η : K) (l : E → K) (port : Z × Y →+ E)
    (d : E → E → K) (hd : ∀ a b, l (a+b) = l a + l b + η * d a b) (m : ℕ) :
    Implements (body u η l port (m+m)) (body u η l port m) (kernel d) := by
  intro a b i j y
  unfold body
  rw [← Prod.mk_add_mk, map_add]
  exact action u η l d hd _ _ y

variable [Finite V] [Finite Y] [Finite Z]

def raw (P : FlexPrice S v) (L : Layout S V) (B : Layout S Y) (a b : S) (old : V → K)
    (u η : K) (l : E → K) (port : Z × Y →+ E) (f : V → Z) (h : V → Y)
    (g : V → Z) (m : ℕ) : WithBot ℝ :=
  let N := layout a b E m
  P.val ((L.prod B).prod (N.prod N)) (pairBody old (body u η l port m) f h g)

theorem retained_query (P : FlexPrice S v) (L : Layout S V) (B : Layout S Y) (a b : S)
    (old : V → K) (u : K) (φ : R →+* K) (hφ : ∀ r, v (φ r) ≤ 1) (η : R) (l : E → R)
    (ι : E →+ R ⧸ Ideal.span {η}) (hl : ∀ e, Ideal.Quotient.mk _ (l e) = ι e)
    (port : Z × Y →+ E) (f : V → Z) (h : V → Y)
    (add : ∀ s i j k r, B.rel s i j → B.rel s k r → B.rel s (i+k) (j+r)) (hh : L.Local B h)
    (c : (V → Z) → WithBot ℝ) (hc : ∀ g, IsLUB
      (Set.range (raw P L B a b old u (φ η) (φ ∘ l) port f h g)) (c g))
    (g : V → Z) : c (f+g) = c g := by
  obtain ⟨d,hd⟩ := quotient_carry φ η l ι hl
  refine retained_shear_lub P L B old f h (layout a b E)
    (body u (φ η) (φ ∘ l) port) add hh ?_ c hc g
  intro m
  let d' := fun x y => φ (d x y)
  exact ⟨m+m,kernel d',pure a b d' m,integral φ hφ d,implements u (φ η) (φ ∘ l) port d' hd m⟩

end FLT215.PowerShear

#print axioms FLT215.PowerShear.quotient_carry
#print axioms FLT215.PowerShear.implements
#print axioms FLT215.PowerShear.retained_query
