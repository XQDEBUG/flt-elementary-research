import RectangleStep215

/-! Compare the full corrected rectangle with the raw one using the same
coefficient array throughout. The zero-input charge is paid once per row. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.PowerShear.Rectangle
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter Topology
open scoped Classical

variable {I S V K : Type} [Fintype I] [Field K] [Finite V]
  {E : I → Type} [∀ i, Finite (E i)] {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}
  (P : Price W v) (a b : I → S) (L : Layout S V)
  (T : V → (∀ i, E i) → K) (u η : I → K) (l l' : ∀ i, E i → K)
  (c : ∀ i, E i → K) (hc : ∀ i e, v (c i e) ≤ 1)
  (he : ∀ i e, l' i e = l i e + η i * c i e)

def bill (n : I → ℕ) := ∑ i, zeroCost P (a i) (b i) (u i) (η i) (n i)

include hc he in
theorem finite_compare (hT : T ≠ 0) (n : I → ℕ) :
    amount P a b L T u 0 l n ≤ amount P a b L T u η l' n ∧
    amount P a b L T u η l' n ≤ amount P a b L T u 0 l n + bill P a b u η n := by
  let e (s : Finset I) (j : I) := if j ∈ s then η j else 0
  let f (s : Finset I) (j : I) := if j ∈ s then l' j else l j
  let A (s : Finset I) := amount P a b L T u (e s) (f s) n
  let cost (i : I) := zeroCost P (a i) (b i) (u i) (η i) (n i)
  have step (s : Finset I) (i : I) (hi : i ∉ s) :
      A s ≤ A (insert i s) ∧ A (insert i s) ≤ A s + cost i := by
    let H := other T u (e s) (f s) n i
    let M := L.prod (sites a b E n)
    have h₀ : A s = gross P (a i) (b i) M H (u i) 0 (l i) (n i) := by
      have h := amount_extract a b T u (e s) (f s) n i (η' := e s) (l' := f s)
        (fun _ _ => rfl) (fun _ _ => rfl) P L
      rw [show e s i = 0 by simp [e,hi],show f s i = l i by simp [f,hi]] at h
      exact h
    have h₁ : A (insert i s) = gross P (a i) (b i) M H (u i) (η i) (l i) (n i) := by
      have h := amount_extract a b T u (e s) (f s) n i (η' := e (insert i s)) (l' := f (insert i s))
        (fun j hj => by simp [e,hj]) (fun j hj => by simp [f,hj]) P L
      rw [show e (insert i s) i = η i by simp [e],show f (insert i s) i = l' i by simp [f]] at h
      exact h.trans (lift_eq P (a i) (b i) M H (u i) (η i) (l i) (l' i) (c i) (hc i) (he i) (n i))
    rw [h₀,h₁]
    have hn : H ≠ 0 := other_ne T u (e s) (f s) n i hT
    have hh := raw_comparison P (a i) (b i) M H hn (u i) (η i) (l i) (n i) 0
    dsimp only at hh
    simp only [sub_zero] at hh
    exact ⟨(sub_le_sub_iff_right _).mp hh.1,sub_le_iff_le_add.mp hh.2⟩
  have total (s : Finset I) : A ∅ ≤ A s ∧ A s ≤ A ∅ + ∑ i ∈ s, cost i := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      have hh := step s i hi
      rw [Finset.sum_insert hi]
      exact ⟨ih.1.trans hh.1,hh.2.trans ((add_le_add ih.2 le_rfl).trans_eq (by ring))⟩
  simpa only [A,e,f,Finset.mem_univ,Finset.notMem_empty,ite_false,ite_true,bill,cost,Pi.zero_def]
    using total Finset.univ

variable {R : Type} [CommRing R] (φ : R →+* K) (hφ : ∀ x, v (φ x) ≤ 1)
  (hu : ∀ i, 0 < v (u i)) (hs : ∀ i, v (u i) < 1)
  (t : I → R) (ht : ∀ i, 0 < v (φ (t i)))
  (x y : ∀ i, E i → R) (d : ∀ i, E i → R)
  (hy : ∀ i z, y i z = x i z + t i * d i z)

def liftFee (W : Finset S → ℝ) (v : AbsoluteValue K ℝ) (a b : I → S) (u η : I → K) :=
  ∑ i, geometric (W {a i,b i}) (v (u i * η i))

include hφ hu hs ht in
theorem bill_bound (n : I → ℕ) :
    bill P a b u (φ ∘ t) n ≤ liftFee W v a b u (φ ∘ t) := by
  refine Finset.sum_le_sum fun i _ => ?_
  have hp : 0 < v (u i * φ (t i)) := by rw [map_mul]; exact mul_pos (hu i) (ht i)
  have hl : v (u i * φ (t i)) < 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_right (hu i).le (hφ _)).trans_lt (hs i)
  have h := diagonal_price P (a i) (b i) φ hφ hp hl 0 (n i)
  rw [P.val_eq_real _ (diagonal_ne _ _),WithBot.coe_le_coe,zero_add,pow_one] at h
  exact h

include hφ hu hs ht hy in
theorem full_compare (hT : T ≠ 0) (k : I → ℕ) :
    let raw := amount P a b L T u 0 (fun i => φ ∘ x i)
    let cost := amount P a b L T u (φ ∘ t) (fun i => φ ∘ y i)
    let Z := ⨆ n, bill P a b u (φ ∘ t) n
    raw k - liftFee W v a b u (φ ∘ t) ≤ (⨆ n, cost n) - Z ∧
      (⨆ n, cost n) - Z ≤ raw k + fee W v a b u k := by
  intro raw cost Z
  have bound := bill_bound P a b u φ hφ hu hs t ht
  have hz : BddAbove (Set.range (bill P a b u (φ ∘ t))) := by
    refine ⟨liftFee W v a b u (φ ∘ t),?_⟩
    rintro _ ⟨n,rfl⟩
    exact bound n
  have hh (n : I → ℕ) : raw n ≤ cost n ∧ cost n ≤ raw n + bill P a b u (φ ∘ t) n :=
    finite_compare P a b L T u (φ ∘ t) (fun i => φ ∘ x i) (fun i => φ ∘ y i)
      (fun i => φ ∘ d i) (fun _ _ => hφ _) (fun i j => by simp [hy]) hT n
  have cr := amount_limit P a b L T u φ (fun _ => 0) x hφ hu hs hT
  rw [show φ ∘ (fun _ : I => 0) = 0 from funext fun _ => map_zero φ] at cr
  have cc := amount_limit P a b L T u φ t y hφ hu hs hT
  refine ⟨sub_le_sub ((hh k).1.trans (sub_nonneg.mp (cc.2 k).1)) (ciSup_le bound),?_⟩
  apply sub_le_iff_le_add.mpr
  apply ciSup_le
  intro n
  exact (hh n).2.trans (add_le_add ((sub_nonneg.mp (cr.2 n).1).trans
    (sub_le_iff_le_add'.mp (cr.2 k).2)) (le_ciSup hz n))

end FLT215.PowerShear.Rectangle

#print axioms FLT215.PowerShear.Rectangle.finite_compare
#print axioms FLT215.PowerShear.Rectangle.bill_bound
#print axioms FLT215.PowerShear.Rectangle.full_compare
