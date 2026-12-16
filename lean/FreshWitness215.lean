import PullbackSupply215

/-! An independent witness carries its own coefficient tensor, its own
rear positions and its own columns. Split the two degree words before
taking any limits. Both floor labels still occur in the full table. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.PowerShear.Jet.Queries
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open Tables.GridFinite Filter Topology
open scoped Classical

variable {V W Z Y S K : Type} [Field K] {v : AbsoluteValue K ℝ}
  {hv : IsNonarchimedean v} {width : Finset S → ℝ}
  (D : Queries hv Z) (F : Queries hv Y) (P : Price width v) (a b : S)
  (L : Layout S V) (M : Layout S W) (T : V → Z → K) (U : W → Y → K)
  (η : integers hv)

def fresh : Queries hv (Z × Y) where
  I := D.I ⊕ F.I
  col := Sum.elim (Request.along Prod.fst ∘ D.col) (Request.along Prod.snd ∘ F.col)

def cross (p : V × W) (z : Z × Y) := T p.1 z.1 * U p.2 z.2

theorem cross_ne (hT : T ≠ 0) (hU : U ≠ 0) : cross T U ≠ 0 := by
  obtain ⟨t,ht⟩ := Function.ne_iff.mp hT
  obtain ⟨z,hz⟩ := Function.ne_iff.mp ht
  obtain ⟨u,hu⟩ := Function.ne_iff.mp hU
  obtain ⟨y,hy⟩ := Function.ne_iff.mp hu
  exact Function.ne_iff.mpr ⟨(t,u),Function.ne_iff.mpr ⟨(z,y),mul_ne_zero hz hy⟩⟩

private def splitWords (I J : Type) (n : ℕ) :
    ((V × W) × Cube (I ⊕ J) n × (Z × Y) × Cube (I ⊕ J) n) ≃
    (V × Cube I n × Z × Cube I n) × (W × Cube J n × Y × Cube J n) where
  toFun p := ((p.1.1,p.2.1 ∘ Sum.inl,p.2.2.1.1,p.2.2.2 ∘ Sum.inl),
    p.1.2,p.2.1 ∘ Sum.inr,p.2.2.1.2,p.2.2.2 ∘ Sum.inr)
  invFun p := ((p.1.1,p.2.1),Sum.elim p.1.2.1 p.2.2.1,(p.1.2.2.1,p.2.2.2.1),
    Sum.elim p.1.2.2.2 p.2.2.2.2)
  left_inv p := by
    have h (r : Cube (I ⊕ J) n) : Sum.elim (r ∘ Sum.inl) (r ∘ Sum.inr) = r := by
      funext x; cases x <;> rfl
    simp only [h]
  right_inv _ := rfl

variable [Finite V] [Finite W] [Finite Z] [Finite Y]

theorem fresh_cost (n : ℕ) :
    cost P a b (L.prod M) (cross T U)
      (jets (integers hv).subtype η (D.fresh F).u (D.fresh F).signal) n =
    cost P a b L T (jets (integers hv).subtype η D.u D.signal) n +
    cost P a b M U (jets (integers hv).subtype η F.u F.signal) n := by
  unfold cost
  rw [← P.val_tmul]
  refine P.val_equiv (splitWords D.I F.I n) ?_ ?_
  · intro s x y h
    exact ⟨⟨h.1.1,fun e => congrArg (fun r => r ∘ Sum.inl) (h.2.1 e),
      fun e => congrArg (fun z : (Z × Y) × Cube (D.I ⊕ F.I) n =>
        (z.1.1,z.2 ∘ Sum.inl)) (h.2.2 e)⟩,
      h.1.2,fun e => congrArg (fun r => r ∘ Sum.inr) (h.2.1 e),
      fun e => congrArg (fun z : (Z × Y) × Cube (D.I ⊕ F.I) n =>
        (z.1.2,z.2 ∘ Sum.inr)) (h.2.2 e)⟩
  · rintro ⟨⟨t,u⟩,r,⟨z,y⟩,l⟩
    change array (I := D.I ⊕ F.I) (cross T U)
      (jets (integers hv).subtype η (D.fresh F).u (D.fresh F).signal) n ((t,u),r,(z,y),l) =
      array T (jets (integers hv).subtype η D.u D.signal) n (t,r ∘ Sum.inl,z,l ∘ Sum.inl) *
      array U (jets (integers hv).subtype η F.u F.signal) n (u,r ∘ Sum.inr,y,l ∘ Sum.inr)
    simp only [array,cross]
    erw [entry (I := D.I ⊕ F.I) (integers hv).subtype η (D.fresh F).u
      (D.fresh F).signal (z,y) r l,Fintype.prod_sum_type,entry,entry]
    exact mul_mul_mul_comm (T t z) (U u y) _ _

theorem fresh_value (hT : T ≠ 0) (hU : U ≠ 0) :
    (D.fresh F).value P a b (L.prod M) (cross T U) η =
      D.value P a b L T η + F.value P a b M U η := by
  have ht := (uniform_levels P a b L T D.u η D.signal hT (fun i => (D.col i).pos)
    (fun i => (D.col i).small)).1
  have hu := (uniform_levels P a b M U F.u η F.signal hU (fun i => (F.col i).pos)
    (fun i => (F.col i).small)).1
  have hc := cross_ne T U hT hU
  have hm := (uniform_levels P a b (L.prod M) _ (D.fresh F).u η (D.fresh F).signal hc
    (fun i => ((D.fresh F).col i).pos) (fun i => ((D.fresh F).col i).small)).1
  refine tendsto_nhds_unique (hm.congr' (.of_forall fun n => ?_)) (ht.add hu)
  have he := D.fresh_cost F P a b L M T U η n
  rw [level_eq _ _ _ _ _ _ _ _ hc,level_eq _ _ _ _ _ _ _ _ hT,
    level_eq _ _ _ _ _ _ _ _ hU,← WithBot.coe_add,WithBot.coe_eq_coe] at he
  exact he

end FLT215.PowerShear.Jet.Queries

#print axioms FLT215.PowerShear.Jet.Queries.cross_ne
#print axioms FLT215.PowerShear.Jet.Queries.fresh_cost
#print axioms FLT215.PowerShear.Jet.Queries.fresh_value
