import QueryNet215

/-! A pair of corrected power queries. Restore one column at a time,
retaining the other column as part of the coefficient array. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.PowerShear
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {S V E R K : Type} [Finite V] [AddCommGroup E] [Finite E] [CommRing R] [Field K]
  {W : Finset S → ℝ} {v : AbsoluteValue K ℝ} (P : Price W v) (a b : S)
  (L : Layout S V) (old : V → K) (f g : V → E) (u η : K) (l : E → K)

def pairCost (m n : ℕ) : WithBot ℝ :=
  P.val (L.prod ((layout a b E m).prod (layout a b E n))) (fun z =>
    old z.1 * (query u η l m (f z.1) z.2.1 * query u η l n (g z.1) z.2.2))

theorem pair_swap (m n : ℕ) : pairCost P a b L old f g u η l m n =
    pairCost P a b L old g f u η l n m := by
  refine P.val_equiv ((Equiv.refl V).prodCongr (Equiv.prodComm _ _))
    (fun _ _ _ h => ⟨h.1,h.2.2,h.2.1⟩) (fun x => ?_)
  exact congrArg (old x.1 * ·) (mul_comm _ _)

def held (m : ℕ) (z : V × Slot E m) (e : E) : K :=
  if e = g z.1 then old z.1 * query u η l m (f z.1) z.2 else 0

theorem pair_column (m n : ℕ) : pairCost P a b L old f g u η l m n =
    P.val ((L.prod (layout a b E m)).prod (layout a b E n))
      (column (held old f g u η l m) u η l n) := by
  refine P.val_equiv (Equiv.prodAssoc V (Slot E m) (Slot E n)).symm
    (fun _ _ _ h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩) ?_
  rintro ⟨x,y,z⟩
  by_cases h : z.2.1 = g x <;> simp [held, column, query, h, mul_assoc]

variable (φ : R →+* K) (hφ : ∀ r, v (φ r) ≤ 1) (hu : 0 < v u) (hs : v u < 1)
  (d : R) (c : E → R)

include hφ hu hs in
theorem pair_last (m k n : ℕ) :
    pairCost P a b L old f g u (φ d) (φ ∘ c) m n ≤
    pairCost P a b L old f g u (φ d) (φ ∘ c) m k + ↑(geometric (W {a,b}) (v u ^ (k+1))) := by
  rw [pair_column, pair_column]
  exact retained_tail P a b φ hφ hu hs _ _ d c k n

include hφ hu hs in
theorem pair_tail (k n : ℕ) :
    pairCost P a b L old f g u (φ d) (φ ∘ c) n n ≤
    pairCost P a b L old f g u (φ d) (φ ∘ c) k k + ↑(2 * geometric (W {a,b}) (v u ^ (k+1))) := by
  refine (pair_last P a b L old f g u φ hφ hu hs d c n k n).trans ?_
  rw [two_mul, WithBot.coe_add, ← add_assoc, pair_swap, pair_swap P a b L old f g _ _ _ k k]
  exact add_le_add (pair_last P a b L old g f u φ hφ hu hs d c k k n) le_rfl

end FLT215.PowerShear

#print axioms FLT215.PowerShear.pair_swap
#print axioms FLT215.PowerShear.pair_column
#print axioms FLT215.PowerShear.pair_last
#print axioms FLT215.PowerShear.pair_tail
