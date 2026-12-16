import PairTail215
import QuerySup215

/-! Quantitative finite shear from the common infinite reading. Both
finite prices are compared with the same supremum. The bound therefore
uses the two column tails once, even after the common deduction. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.PowerShear
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor Filter Topology Witness
open scoped Classical

variable {S V Y Z E K R : Type} [AddCommGroup Y] [AddCommGroup Z] [AddCommGroup E]
  [Field K] [CommRing R] {v : AbsoluteValue K ℝ} {W : Finset S → ℝ}
  [Finite V] [Finite Y] [Finite Z] [Fintype E]
  (P : Price W v) (L : Layout S V) (B : Layout S Y) (a b : S)
  (old : V → K) (u : K) (φ : R →+* K) (hφ : ∀ r, v (φ r) ≤ 1)
  (hu : 0 < v u) (hs : v u < 1) (η : R) (l : E → R)
  (port : Z × Y →+ E) (f : V → Z) (h : V → Y)

omit [Finite Z] in
theorem raw_pair (g : V → Z) (n : ℕ) :
    raw P.toFlexPrice L B a b old u (φ η) (φ ∘ l) port f h g n =
      pairCost P a b (L.prod B) (old ∘ Prod.fst)
        (fun z => port (f z.1,h z.1)) (fun z => port (g z.1,z.2)) u (φ η) (φ ∘ l) n n := rfl

omit [Finite Z] in
theorem raw_finite (ho : old ≠ 0) (g : V → Z) (n : ℕ) :
    raw P.toFlexPrice L B a b old u (φ η) (φ ∘ l) port f h g n ≠ ⊥ := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp ho
  apply P.val_eq_bot.not.mpr
  refine Function.ne_iff.mpr ⟨((x,0),(0,port (f x,h x),0),(0,port (g x,0),0)),?_⟩
  simpa [pairBody,body,query,row] using hx

def pairReading (g : V → Z) (n : ℕ) :=
  (raw P.toFlexPrice L B a b old u (φ η) (φ ∘ l) port f h g n).unbotD 0

omit [Finite Z] in
theorem raw_coe (ho : old ≠ 0) (g : V → Z) (n : ℕ) :
    raw P.toFlexPrice L B a b old u (φ η) (φ ∘ l) port f h g n =
      ↑(pairReading P L B a b old u φ η l port f h g n) := by
  unfold pairReading
  have hn := raw_finite P L B a b old u φ η l port f h ho g n
  generalize raw P.toFlexPrice L B a b old u (φ η) (φ ∘ l) port f h g n = x at hn ⊢
  cases x
  · exact (hn rfl).elim
  · rfl

include hφ hu hs in
theorem finite_shear (ho : old ≠ 0) (ι : E →+ R ⧸ Ideal.span {η})
    (hl : ∀ e, Ideal.Quotient.mk _ (l e) = ι e)
    (add : ∀ s i j k r, B.rel s i j → B.rel s k r → B.rel s (i+k) (j+r))
    (hh : L.Local B h) (g : V → Z) (k : ℕ) (base zeroCost : ℝ) :
    let c := pairReading P L B a b old u φ η l port f h
    |(c (f+g) k - base - zeroCost) - (c g k - base - zeroCost)| ≤
      2 * geometric (W {a,b}) (v u ^ (k+1)) := by
  intro c
  let F := raw P.toFlexPrice L B a b old u (φ η) (φ ∘ l) port f h
  let e := 2 * geometric (W {a,b}) (v u ^ (k+1))
  have he := query_sup_shear P L B a b old u φ hφ hu hs η l port f h ι hl add hh g
  have upper (w : V → Z) : (⨆ n, F w n) ≤ F w k + ↑e := by
    apply ciSup_le
    intro n
    exact pair_tail P a b (L.prod B) (old ∘ Prod.fst)
      (fun z => port (f z.1,h z.1)) (fun z => port (w z.1,z.2)) u φ hφ hu hs η l k n
  have lower (w : V → Z) : F w k ≤ ⨆ n, F w n :=
    le_ciSup (raw_bounded P L B a b old u φ hφ hu hs η l port f h w) k
  have co (w : V → Z) : F w k = ↑(c w k) := raw_coe P L B a b old u φ η l port f h ho w k
  have h₁ := ((lower (f+g)).trans_eq he).trans (upper g)
  have h₂ := ((lower g).trans_eq he.symm).trans (upper (f+g))
  rw [co, co, ← WithBot.coe_add, WithBot.coe_le_coe] at h₁ h₂
  change _ ≤ e
  exact abs_le.mpr ⟨by linarith only [h₂],by linarith only [h₁]⟩

end FLT215.PowerShear

#print axioms FLT215.PowerShear.raw_pair
#print axioms FLT215.PowerShear.raw_finite
#print axioms FLT215.PowerShear.finite_shear
