import QueryNet215

/-! Restore all columns at once. A single coefficient array contains
the other records, with no factorization across the floor labels. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.PowerShear.Rectangle
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter Topology
open scoped Classical

variable {I S V K R : Type} [Fintype I] [Field K] [CommRing R]
  {E : I → Type} {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}

abbrev Rows (E : I → Type) (n : I → ℕ) := ∀ i, Slot (E i) (n i)
abbrev Aux (k m : I → ℕ) := ∀ i, Idx (k i) × Idx (m i)

def sites (a b : I → S) (E : I → Type) (n : I → ℕ) : Layout S (Rows E n) :=
  Layout.pi fun i => layout (a i) (b i) (E i) (n i)

def table (T : V → (∀ i, E i) → K) (u η : I → K) (l : ∀ i, E i → K)
    (n : I → ℕ) (z : V × Rows E n) : K :=
  T z.1 (fun i => (z.2 i).2.1) * ∏ i, (row (u i) (η i) (l i (z.2 i).2.1)
    (z.2 i).1.val).coeff (z.2 i).2.2.val

theorem table_ne {T : V → (∀ i, E i) → K} (ht : T ≠ 0) (u η : I → K)
    (l : ∀ i, E i → K) (n : I → ℕ) : table T u η l n ≠ 0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp ht
  obtain ⟨e,he⟩ := Function.ne_iff.mp hx
  refine Function.ne_iff.mpr ⟨(x,fun i => (0,e i,0)),?_⟩
  simpa [table,row] using he

variable (φ : R →+* K) (u : I → K) (η : I → R) (l : ∀ i, E i → R)
  (k m : I → ℕ)

def fetch (x : (V × Rows E m) × Aux k m) : (V × Rows E k) × Rows (fun _ => Unit) m :=
  ((x.1.1,fun i => (remainder (k i) (x.1.2 i).1, (x.1.2 i).2.1,(x.2 i).1)),
    fun i => (quotient (k i) (x.1.2 i).1,(),(x.2 i).2))

def step (i : I) (x : (V × Rows E m) × Aux k m) : K :=
  matrix φ (η i) (l i) (((),x.1.2 i),x.2 i)

theorem restore_all (T : V → (∀ i, E i) → K) (y : V × Rows E m) :
    table T u (φ ∘ η) (fun i => φ ∘ l i) m y = ∑ z : Aux k m,
      tmul (table T u (φ ∘ η) (fun i => φ ∘ l i) k) (tpi (fun i => diagonal (u i) (k i) (m i)))
        (fetch k m (y,z)) * ∏ i, step φ η l k m i (y,z) := by
  let A (i : I) (z : Idx (k i) × Idx (m i)) := (((),y.2 i),z)
  let f (i : I) (z : Idx (k i) × Idx (m i)) :=
    tmul (column (fun (_ : Unit) (_ : E i) => (1:K)) (u i) (φ (η i)) (φ ∘ l i) (k i))
      (diagonal (u i) (k i) (m i)) (address (A i z)) * matrix φ (η i) (l i) (A i z)
  have h (i : I) : (row (u i) (φ (η i)) (φ (l i (y.2 i).2.1)) (y.2 i).1.val).coeff
      (y.2 i).2.2.val = ∑ z, f i z := by
    have e := restore (fun (_ : Unit) (_ : E i) => (1:K)) φ (u i) (η i) (l i) (k i) ((),y.2 i)
    exact (one_mul _).symm.trans e
  unfold table
  simp only [Function.comp_apply, h]
  rw [Fintype.prod_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [f,A,column,address,fetch,tmul_apply,tpi_apply,step,Function.comp_apply,
    one_mul,Finset.prod_mul_distrib,mul_assoc]

variable [Finite V] [∀ i, Finite (E i)] (P : Price W v) (a b : I → S) (L : Layout S V)
    (T : V → (∀ i, E i) → K) (hφ : ∀ r, v (φ r) ≤ 1)
    (hu : ∀ i, 0 < v (u i)) (hs : ∀ i, v (u i) < 1)

def fee (W : Finset S → ℝ) (v : AbsoluteValue K ℝ) (a b : I → S) (u : I → K)
    (k : I → ℕ) := ∑ i, geometric (W {a i,b i}) (v (u i) ^ (k i+1))

include hφ hu hs in
theorem retained_rectangle :
    P.val (L.prod (sites a b E m)) (table T u (φ ∘ η) (fun i => φ ∘ l i) m) ≤
      P.val (L.prod (sites a b E k)) (table T u (φ ∘ η) (fun i => φ ∘ l i) k) +
        ↑(fee W v a b u k) := by
  let N := fun i => layout (a i) (b i) Unit (m i)
  let D := fun i => diagonal (u i) (k i) (m i)
  have hd : P.val (Layout.pi N) (tpi D) ≤ ↑(fee W v a b u k) := by
    rw [P.val_tpi,fee,WithBot.coe_sum]
    exact Finset.sum_le_sum fun i _ => diagonal_price P (a i) (b i) φ hφ (hu i) (hs i) _ _
  refine le_trans ?_ (add_le_add (le_refl _) hd)
  rw [← P.val_tmul]
  let Z := Layout.pi fun i => Layout.atom (a i) (Idx (k i) × Idx (m i))
  refine P.val_le_of_pull_contract Z (fetch k m) (fun x => ∏ i, step φ η l k m i x)
    ?_ ?_ ?_ (restore_all φ u η l k m T)
  · intro s x y h
    refine ⟨⟨h.1.1,fun i => ⟨fun e => congrArg (remainder (k i)) ((h.1.2 i).1 e),
      fun e => ?_⟩⟩,fun i => ⟨fun e => congrArg (quotient (k i)) ((h.1.2 i).1 e),fun e => ?_⟩⟩
    · dsimp only [fetch]
      rw [(h.1.2 i).2 e,h.2 i e]
    · dsimp only [fetch]
      rw [h.2 i e]
  · refine Layout.pure_prod (T := step φ η l k m) fun i _ => ?_
    apply Layout.At.pure (s := a i)
    intro x y h
    dsimp only [step,matrix]
    rw [(h.1.2 i).2 rfl,h.2 i rfl]
  · intro x
    rw [map_prod]
    exact Finset.prod_le_one₀ (fun _ _ => v.nonneg _) (fun _ _ => hφ _)

end FLT215.PowerShear.Rectangle

#print axioms FLT215.PowerShear.Rectangle.table_ne
#print axioms FLT215.PowerShear.Rectangle.restore_all
#print axioms FLT215.PowerShear.Rectangle.retained_rectangle
