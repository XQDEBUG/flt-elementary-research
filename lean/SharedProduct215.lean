import PolynomialPrice215

/-! Product law for two tables using the very same indeterminates. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.Tables.GridFinite
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {S X Y K : Type} [Field K] {s D D' : ℕ} {v : AbsoluteValue K ℝ}
  {W : Finset S → ℝ} {F : X → Poly K s} {G : Y → Poly K s}

theorem value_product (F : X → Poly K s) (G : Y → Poly K s) (b u : Fin s → K) :
    value (tmul F G) b u = tmul (value F b u) (value G b u) := by
  funext z
  simp only [value,tmul_apply,map_mul]

theorem product_degree (hf : Degree F D) (hg : Degree G D') :
    Degree (tmul F G) (D+D') := fun z j =>
  (MvPolynomial.degreeOf_mul_le j (F z.1) (G z.2)).trans (Nat.add_le_add (hf _ _) (hg _ _))

theorem product_nonzero (hf : F ≠ 0) (hg : G ≠ 0) : tmul F G ≠ 0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hf
  obtain ⟨y,hy⟩ := Function.ne_iff.mp hg
  exact Function.ne_iff.mpr ⟨(x,y),mul_ne_zero hx hy⟩

private structure Task (S K : Type) [Field K] (s : ℕ) (t : Finset S) where
  X : Type
  finite : Finite X
  M : Layout S X
  covered : M.supp ⊆ t
  F : X → Poly K s
  D : ℕ
  nz : F ≠ 0
  degree : Degree F D

variable [Finite X] [Finite Y] (P : Price W v) {t : Finset S} (ht : t.Nonempty)
  {M : Layout S X} {N : Layout S Y} (hm : M.supp ⊆ t) (hn : N.supp ⊆ t)
  (hf : F ≠ 0) (hg : G ≠ 0) (hd : Degree F D) (hd' : Degree G D')

include ht hm hn hf hg hd hd' in
theorem center_product [Infinite (Residue P.ultra)] {b : Fin s → K} (hb : ∀ j, b j ≠ 0) :
    center P.toFlexPrice (M.prod N) (tmul F G) b =
      center P.toFlexPrice M F b + center P.toFlexPrice N G b := by
  have hl : (M.prod N).supp ⊆ t := (M.supp_prod N).trans (Set.union_subset hm hn)
  apply le_antisymm
  · refine csSup_le (readings_nonempty P (product_nonzero hf hg) (product_degree hd hd') hb) ?_
    rintro _ ⟨u,hu,hne,rfl⟩
    rw [value_product] at hne ⊢
    have h₁ : value F b u ≠ 0 := by
      intro h
      apply hne
      funext z
      simp [tmul_apply,h]
    have h₂ : value G b u ≠ 0 := by
      intro h
      apply hne
      funext z
      simp [tmul_apply,h]
    rw [P.real_tmul M N h₁ h₂]
    exact add_le_add (le_csSup (readings_bounded P ht hm hd hb) ⟨u,hu,h₁,rfl⟩)
      (le_csSup (readings_bounded P ht hn hd' hb) ⟨u,hu,h₂,rfl⟩)
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    let job : Bool → Task S K s t := fun i => if i then
      ⟨Y,inferInstance,N,hn,G,D',hg,hd'⟩ else ⟨X,inferInstance,M,hm,F,D,hf,hd⟩
    let _ : ∀ i, Finite (job i).X := fun i => (job i).finite
    obtain ⟨u,hu,good⟩ := simultaneous P (Y := fun i => (job i).X) (fun i => (job i).M)
      (fun _ => t) (fun i => (job i).F) (fun i => (job i).D) (fun _ => b)
      (fun _ => ht) (fun i => (job i).covered) (fun i => (job i).nz) (fun i => (job i).degree)
      (fun _ => hb) (show 0 < ε / 4 by positivity)
    have h₁ : value F b u ≠ 0 ∧ center P.toFlexPrice M F b - 2*(ε/4) ≤
        P.real M (value F b u) := good false
    have h₂ : value G b u ≠ 0 ∧ center P.toFlexPrice N G b - 2*(ε/4) ≤
        P.real N (value G b u) := good true
    have hprod : P.real (M.prod N) (value (tmul F G) b u) ≤
        center P.toFlexPrice (M.prod N) (tmul F G) b :=
      le_csSup (readings_bounded P ht hl (product_degree hd hd') hb)
        ⟨u,hu,by rw [value_product]; exact tmul_ne_zero h₁.1 h₂.1,rfl⟩
    rw [value_product,P.real_tmul M N h₁.1 h₂.1] at hprod
    linarith only [h₁.2,h₂.2,hprod]

include ht hm hn hf hg hd hd' in
theorem polynomial_product [IsAlgClosed K] (hv : v.IsNontrivial) (w : Fin s → ℝ) :
    polynomialPrice P.toFlexPrice (M.prod N) (tmul F G) (D+D') w =
      polynomialPrice P.toFlexPrice M F D w + polynomialPrice P.toFlexPrice N G D' w := by
  let _ := infinite_residue P.ultra
  have hl : (M.prod N).supp ⊆ t := (M.supp_prod N).trans (Set.union_subset hm hn)
  have h₁ := polynomial_spec P hv ht hm hf hd
  have h₂ := polynomial_spec P hv ht hn hg hd'
  have h₃ := polynomial_spec P hv ht hl (product_nonzero hf hg) (product_degree hd hd')
  refine (attainable_dense hv s).induction (P := fun z =>
    polynomialPrice P.toFlexPrice (M.prod N) (tmul F G) (D+D') z =
      polynomialPrice P.toFlexPrice M F D z + polynomialPrice P.toFlexPrice N G D' z)
    ?_ (isClosed_eq h₃.1 (h₁.1.add h₂.1)) w
  rintro _ ⟨b,hb,rfl⟩
  rw [h₃.2.2.2 b hb,h₁.2.2.2 b hb,h₂.2.2.2 b hb]
  exact center_product P ht hm hn hf hg hd hd' hb

end FLT215.Tables.GridFinite

#print axioms FLT215.Tables.GridFinite.value_product
#print axioms FLT215.Tables.GridFinite.product_degree
#print axioms FLT215.Tables.GridFinite.product_nonzero
#print axioms FLT215.Tables.GridFinite.center_product
#print axioms FLT215.Tables.GridFinite.polynomial_product
