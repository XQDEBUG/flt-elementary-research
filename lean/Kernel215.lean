import Witness215
import Mathlib.GroupTheory.OrderOfElement

/-! The finite retained shear in the definition of a reading. The kernel
acts on the two copies only. It has no access to any old coordinate. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.Witness
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor

variable {S V X O Y K Z : Type} [Finite V] [Fintype X] [Finite O] [Field K]
  {v : AbsoluteValue K ℝ} (P : FlexPrice S v)

theorem keep_kernel (L : Layout S V) (M : Layout S X) (N : Layout S O)
    (T : V × X → K) (U : V × O → K) (A : X × O → K) (hA : (M.prod N).Pure A)
    (ha : ∀ j, v (A j) ≤ 1) (he : ∀ u y, U (u,y) = ∑ x, T (u,x) * A (x,y)) :
    P.val (L.prod N) U ≤ P.val (L.prod M) T := by
  have h : ((L.prod N).prod M).Local (M.prod N)
      (fun z => (z.2,z.1.2)) := fun _ _ _ e => ⟨e.2,e.1.2⟩
  exact P.val_le_of_pull_contract M (fun z => (z.1.1,z.2)) (fun z => A (z.2,z.1.2))
    (fun _ _ _ e => ⟨e.1.1,e.2⟩) (hA.pull h) (fun _ => ha _) (fun z => he z.1 z.2)

variable [Finite Y] [AddCommGroup Y] [AddCommGroup Z]
  (L : Layout S V) (B : Layout S Y) (M : Layout S X)
  (old : V → K) (F : Z → Y → X → K) (f : V → Z) (h : V → Y)

def pairBody (g : V → Z) (z : (V × Y) × (X × X)) : K :=
  old z.1.1 * (F (f z.1.1) (h z.1.1) z.2.1 * F (g z.1.1) z.1.2 z.2.2)

def Implements (G : Z → Y → O → K) (A : (X × X) × (O × O) → K) : Prop :=
  ∀ a b i j (y : O × O), G a i y.1 * G (a+b) (i+j) y.2 =
    ∑ x : X × X, (F a i x.1 * F b j x.2) * A (x,y)

theorem shear_step (N : Layout S O) (G : Z → Y → O → K) (g : V → Z) (add : ∀ s a b c d,
    B.rel s a b → B.rel s c d → B.rel s (a+c) (b+d)) (hh : L.Local B h)
    (A : (X × X) × (O × O) → K) (hA : ((M.prod M).prod (N.prod N)).Pure A)
    (ha : ∀ j, v (A j) ≤ 1) (he : Implements F G A) :
    P.val ((L.prod B).prod (N.prod N)) (pairBody old G f h (f+g)) ≤
    P.val ((L.prod B).prod (M.prod M)) (pairBody old F f h g) := by
  let e := (shift h).prodCongr (Equiv.refl (O × O))
  have hl : ((L.prod B).prod (N.prod N)).Local ((L.prod B).prod (N.prod N)) e :=
    fun s _ _ r => ⟨shift_local add hh s r.1,r.2⟩
  have hval := P.val_equiv (T := pairBody old G f h (f+g) ∘ e)
    (U := pairBody old G f h (f+g)) e hl (fun _ => rfl)
  rw [← hval]
  refine keep_kernel P _ _ _ _ _ A hA ha ?_
  rintro ⟨u,j⟩ y
  change old u * (G (f u) (h u) y.1 * G (f u + g u) (h u + j) y.2) =
    ∑ x : X × X, old u * (F (f u) (h u) x.1 * F (g u) j x.2) * A (x,y)
  rw [he (f u) (g u) (h u) j y, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => (mul_assoc ..).symm

/-- A single direction for one fixed matrix suffices. Iteration goes
around the finite port group without choosing a new old assignment. -/
theorem cyclic_eq {G : Type} [AddCommGroup G] [Finite G] (c : G → WithBot ℝ)
    (u : G) (step : ∀ g, c (u + g) ≤ c g) (g : G) : c (u + g) = c g := by
  apply le_antisymm (step g)
  have h (n : ℕ) : c (n • u + (u + g)) ≤ c (u + g) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [succ_nsmul,add_comm (n • u) u,add_assoc]
      exact (step _).trans ih
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.card_pos (α := G)).ne'
  have z : Nat.card G • u = 0 := card_nsmul_eq_zero'
  rw [hn,succ_nsmul] at z
  simpa only [← add_assoc,z,zero_add] using h n

theorem retained_shear [Finite Z] (g : V → Z) (add : ∀ s a b c d,
    B.rel s a b → B.rel s c d → B.rel s (a+c) (b+d)) (hh : L.Local B h)
    (A : (X × X) × (X × X) → K) (hA : ((M.prod M).prod (M.prod M)).Pure A)
    (ha : ∀ j, v (A j) ≤ 1) (he : Implements F F A) :
    P.val ((L.prod B).prod (M.prod M)) (pairBody old F f h (f+g)) =
    P.val ((L.prod B).prod (M.prod M)) (pairBody old F f h g) :=
  cyclic_eq (fun w => P.val ((L.prod B).prod (M.prod M)) (pairBody old F f h w)) f
    (fun w => shear_step P L B M old F f h M F w add hh A hA ha he) g

/-- A finite output may use a different, larger input rectangle. All
cutoffs use the same assignment layout and the same old factor. -/
theorem retained_shear_lub [Finite Z] {D : Type} {R : D → Type} [∀ i, Fintype (R i)]
    (N : ∀ i, Layout S (R i)) (G : ∀ i, Z → Y → R i → K)
    (add : ∀ s a b c d, B.rel s a b → B.rel s c d → B.rel s (a+c) (b+d))
    (hh : L.Local B h) (maps : ∀ i, ∃ j, ∃ A : (R j × R j) × (R i × R i) → K,
      (((N j).prod (N j)).prod ((N i).prod (N i))).Pure A ∧
      (∀ z, v (A z) ≤ 1) ∧ Implements (G j) (G i) A)
    (c : (V → Z) → WithBot ℝ) (hc : ∀ g, IsLUB (Set.range (fun i =>
      P.val ((L.prod B).prod ((N i).prod (N i))) (pairBody old (G i) f h g))) (c g))
    (g : V → Z) : c (f+g) = c g := by
  refine cyclic_eq c f (fun w => (hc (f+w)).2 ?_) g
  rintro _ ⟨i,rfl⟩
  obtain ⟨j,A,hA,ha,he⟩ := maps i
  exact (shear_step P L B (N j) old (G j) f h (N i) (G i) w add hh A hA ha he).trans
    ((hc w).1 ⟨j,rfl⟩)

end FLT215.Witness

#print axioms FLT215.Witness.keep_kernel
#print axioms FLT215.Witness.shear_step
#print axioms FLT215.Witness.cyclic_eq
#print axioms FLT215.Witness.retained_shear
#print axioms FLT215.Witness.retained_shear_lub
