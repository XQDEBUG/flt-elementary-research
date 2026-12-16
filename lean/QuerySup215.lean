import QueryBounds215

/-! Finite upper bounds for two corrected columns in an arbitrary fixed background. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.PowerShear
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Witness
open scoped Classical

variable {S V Y Z E K R : Type} [AddCommGroup Y] [AddCommGroup Z] [AddCommGroup E]
  [Field K] [CommRing R] {v : AbsoluteValue K ℝ} {W : Finset S → ℝ}
  [Finite V] [Finite Y] [Finite Z] [Fintype E]
  (P : Price W v) (L : Layout S V) (B : Layout S Y) (a b : S)
  (old : V → K) (u : K) (φ : R →+* K) (hφ : ∀ r, v (φ r) ≤ 1)
  (hu : 0 < v u) (hs : v u < 1) (η : R) (l : E → R)
  (port : Z × Y →+ E) (f : V → Z) (h : V → Y)

omit [Finite Z] in
include hφ hu hs in
/-- Split along assignments only to bound the price from above. The
cost of this expansion is independent of the truncation index. -/
theorem raw_bounded (g : V → Z) :
    BddAbove (Set.range (raw P.toFlexPrice L B a b old u (φ η) (φ ∘ l) port f h g)) := by
  let _ := Fintype.ofFinite (V × Y)
  let A := L.prod B
  let t := insert a (insert b A.finite_supp.toFinset)
  have ht : t.Nonempty := Finset.insert_nonempty ..
  have hl : A.supp ⊆ t := fun _ hx => Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (A.finite_supp.mem_toFinset.mpr hx))
  let c : WithBot ℝ := ↑(geometric (W {a,b}) (v u))
  let d : WithBot ℝ := ↑(P.real L old) + (c + c)
  refine ⟨d + ↑(W t * Real.log (Fintype.card (V × Y))), ?_⟩
  rintro _ ⟨m,rfl⟩
  let N := layout a b E m
  let F := body u (φ η) (φ ∘ l) port m
  let T (z : V × Y) := old z.1 • tmul (fun y : V × Y => if y = z then (1:K) else 0)
    (tmul (F (f z.1) (h z.1)) (F (g z.1) z.2))
  have htens : pairBody old F f h g = ∑ z, T z := by
    funext x
    simp [T,tmul_apply,pairBody,ite_mul]
  have hn : N.supp ⊆ t := (Layout.supp_prod _ _).trans (Set.union_subset
    ((Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr (by simp [t])))
    ((Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr (by simp [t]))))
  have hall : (A.prod (N.prod N)).supp ⊆ t := (Layout.supp_prod _ _).trans
    (Set.union_subset hl ((Layout.supp_prod _ _).trans (Set.union_subset hn hn)))
  change P.val (A.prod (N.prod N)) (pairBody old F f h g) ≤ _
  rw [htens]
  refine P.val_sum_le ht hall (T := T) (b := d) (fun z => ?_)
  unfold T
  rw [P.val_smul, P.val_tmul, P.val_delta, zero_add, P.val_tmul]
  have hF (x : Z) (y : Y) : P.val N (F x y) ≤ c :=
    query_bound P a b φ hφ hu hs η l (port (x,y)) m
  exact add_le_add ((P.entry_le_val L old z.1).trans (P.val_le_real L old))
    (add_le_add (hF _ _) (hF _ _))

include hφ hu hs in
theorem query_sup_shear (ι : E →+ R ⧸ Ideal.span {η})
    (hl : ∀ e, Ideal.Quotient.mk _ (l e) = ι e)
    (add : ∀ s i j k r, B.rel s i j → B.rel s k r → B.rel s (i+k) (j+r))
    (hh : L.Local B h) (g : V → Z) :
    let value := raw P.toFlexPrice L B a b old u (φ η) (φ ∘ l) port f h
    (⨆ m, value (f+g) m) = ⨆ m, value g m := by
  intro value
  exact retained_query P.toFlexPrice L B a b old u φ hφ η l ι hl port f h add hh
    (fun w => ⨆ m, value w m) (fun w => isLUB_ciSup
      (raw_bounded P L B a b old u φ hφ hu hs η l port f h w)) g

end FLT215.PowerShear

#print axioms FLT215.PowerShear.raw_bounded
#print axioms FLT215.PowerShear.query_sup_shear
