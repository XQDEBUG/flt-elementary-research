import PullbackSupply215

/-! Other columns may have their own floors, targets, labels and precision
elements. The tensor couples every old index to the distinguished block.
Swap the blocks at finite cutoffs before taking any limits. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.PowerShear.Rectangle
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open Tables.GridFinite Tables.GridFinite.Precision Filter Topology
open scoped Classical

variable {I J S V K : Type} [Field K] {v : AbsoluteValue K ℝ} {hv : IsNonarchimedean v}
  {W : Finset S → ℝ} [Fintype I] [Fintype J] {E : I → Type} {F : J → Type}

structure Block (hv : IsNonarchimedean v) (S : Type) {I : Type} (E : I → Type) where
  floor : I → S
  target : I → S
  u : I → K
  pos : ∀ i, 0 < v (u i)
  small : ∀ i, v (u i) < 1
  t : I → integers hv
  x : ∀ i, E i → integers hv

namespace Block
variable (A : Block hv S E) (B : Block hv S F) (P : Price W v)
  (L : Layout S V) (T : V → (∀ i, E i) → (∀ j, F j) → K) (n : I → ℕ) (m : J → ℕ)

def atSites := sites A.floor A.target E n

def applyTo (T₀ : V → (∀ i, E i) → K) := table T₀ A.u (fun i => (A.t i).val)
  (fun i e => (A.x i e).val) n

section
variable {Z : Type} (T : V → (∀ i, E i) → Z → K) (n : I → ℕ)

def leftover (z : V × Rows E n) (f : Z) :=
  A.applyTo n (fun t e => T t e f) z

theorem leftover_ne (hT : T ≠ 0) : A.leftover T n ≠ 0 := by
  obtain ⟨t,ht⟩ := Function.ne_iff.mp hT
  obtain ⟨e,he⟩ := Function.ne_iff.mp ht
  obtain ⟨f,hf⟩ := Function.ne_iff.mp he
  intro h
  have hh := congrFun (congrFun h (t,fun i => (0,e i,0))) f
  exact hf (by simpa [leftover,applyTo,table,row] using hh)

end

variable [Finite V] [∀ i, Finite (E i)] [∀ j, Finite (F j)]

def price (T₀ : V → (∀ i, E i) → K) := P.real (L.prod (A.atSites n)) (A.applyTo n T₀)

def both := B.price P (L.prod (A.atSites n)) m (A.leftover T n)

theorem swap : A.both B P L T n m = B.both A P L (fun z f e => T z e f) m n := by
  let e : ((V × Rows E n) × Rows F m) ≃ ((V × Rows F m) × Rows E n) :=
    ⟨fun z => ((z.1.1,z.2),z.1.2),fun z => ((z.1.1,z.2),z.1.2),fun _ => rfl,fun _ => rfl⟩
  unfold both price FlexPrice.real
  apply congrArg (fun x : WithBot ℝ => x.unbotD 0)
  refine P.val_equiv e (fun _ _ _ h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩) ?_
  rintro ⟨⟨z,x⟩,y⟩
  simp only [applyTo,leftover,table,e,Equiv.coe_fn_mk]
  exact mul_right_comm _ _ _

def tail := fee W v A.floor A.target A.u n

theorem tends (T₀ : V → (∀ i, E i) → K) (h : T₀ ≠ 0) :
    let f := fun k => A.price P L k T₀
    Tendsto f atTop (𝓝 (⨆ k, f k)) ∧ ∀ k, 0 ≤ (⨆ j, f j) - f k ∧
      (⨆ j, f j) - f k ≤ A.tail (W := W) k :=
  amount_limit P A.floor A.target L T₀ A.u (integers hv).subtype A.t A.x
    (fun z => z.property) A.pos A.small h

theorem swap_ne (hT : T ≠ 0) : (fun z f e => T z e f) ≠ 0 := by
  intro h
  exact hT (funext fun z => funext fun e => funext fun f => congrFun (congrFun (congrFun h z) f) e)

theorem first_bound (hT : T ≠ 0) (k : I → ℕ) :
    A.both B P L T k m ≤ A.both B P L T n m + A.tail (W := W) n := by
  rw [swap,swap A B P L T n m]
  have he := (A.tends P (L.prod (B.atSites m)) _
    (B.leftover_ne _ m (swap_ne T hT))).2
  exact (sub_nonneg.mp (he k).1).trans (sub_le_iff_le_add'.mp (he n).2)

def joint := ⨆ n, ⨆ m, A.both B P L T n m

theorem joint_tail (hT : T ≠ 0) :
    0 ≤ A.joint B P L T - (⨆ m, A.both B P L T n m) ∧
    A.joint B P L T - (⨆ m, A.both B P L T n m) ≤ A.tail (W := W) n := by
  have bd (k : I → ℕ) : (⨆ m, A.both B P L T k m) ≤
      (⨆ m, A.both B P L T n m) + A.tail (W := W) n := by
    refine ciSup_le fun m => (A.first_bound B P L T n m hT k).trans ?_
    exact add_le_add (sub_nonneg.mp ((B.tends P _ _ (A.leftover_ne T n hT)).2 m).1) le_rfl
  have hb : BddAbove (Set.range (fun k => ⨆ m, A.both B P L T k m)) := by
    refine ⟨(⨆ m, A.both B P L T n m) + A.tail (W := W) n,?_⟩
    rintro _ ⟨k,rfl⟩
    exact bd k
  exact ⟨sub_nonneg.mpr (le_ciSup hb n),sub_le_iff_le_add'.mpr (ciSup_le bd)⟩

theorem joint_tends (hT : T ≠ 0) :
    Tendsto (fun n => ⨆ m, A.both B P L T n m) atTop (𝓝 (A.joint B P L T)) := by
  have h := fee_vanishes P A.floor A.target A.u A.pos A.small
  have lo := (tendsto_const_nhds (x := A.joint B P L T)).sub h
  rw [sub_zero] at lo
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le lo tendsto_const_nhds
    (fun n => sub_le_comm.mp (A.joint_tail B P L T n hT).2)
    (fun n => sub_nonneg.mp (A.joint_tail B P L T n hT).1)

theorem both_le_joint (hT : T ≠ 0) : A.both B P L T n m ≤ A.joint B P L T := by
  exact (sub_nonneg.mp ((B.tends P _ _ (A.leftover_ne T n hT)).2 m).1).trans
    (sub_nonneg.mp (A.joint_tail B P L T n hT).1)

theorem joint_swap (hT : T ≠ 0) :
    A.joint B P L T = B.joint A P L (fun z f e => T z e f) := by
  apply le_antisymm
  · refine ciSup_le fun k => ciSup_le fun l => ?_
    rw [swap]
    exact B.both_le_joint A P L _ _ _ (swap_ne T hT)
  · refine ciSup_le fun l => ciSup_le fun k => ?_
    rw [← swap A B P L T k l]
    exact A.both_le_joint B P L T k l hT

theorem joint_error (hT : T ≠ 0) :
    A.joint B P L T - A.both B P L T n m ≤ A.tail (W := W) n + B.tail (W := W) m := by
  have ho := (A.joint_tail B P L T n hT).2
  have hi : (⨆ k, A.both B P L T n k) - A.both B P L T n m ≤ B.tail (W := W) m :=
    ((B.tends P _ _ (A.leftover_ne T n hT)).2 m).2
  exact (sub_add_sub_cancel _ _ _).symm.le.trans (add_le_add ho hi)

end Block
end FLT215.PowerShear.Rectangle

#print axioms FLT215.PowerShear.Rectangle.Block.leftover_ne
#print axioms FLT215.PowerShear.Rectangle.Block.swap
#print axioms FLT215.PowerShear.Rectangle.Block.first_bound
#print axioms FLT215.PowerShear.Rectangle.Block.joint_tail
#print axioms FLT215.PowerShear.Rectangle.Block.joint_tends
#print axioms FLT215.PowerShear.Rectangle.Block.joint_swap
#print axioms FLT215.PowerShear.Rectangle.Block.joint_error
