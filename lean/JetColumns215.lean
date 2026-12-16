import JetOutput215

/-! Identify the multivariate coefficient tensor with the original
corrected columns. The sole shared label at the floor is the assignment. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.PowerShear.Jet
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open Tables.GridFinite Tables.GridFinite.Precision MvPolynomial
open scoped Classical

variable {I V Y S K R : Type} [Fintype I] [CommRing R] [Field K]

theorem entry (φ : R →+* K) (η : R) (u : I → K) (x : Y → I → R) (y : Y)
    {n : ℕ} (k l : Cube I n) :
    (powers (jets φ η u x y) (expOf k)).coeff (expOf l) =
      ∏ i, (row (u i) (φ η) (φ (x y i)) (k i).val).coeff (l i).val := by
  let g (i : I) := row (u i) (φ η) (φ (x y i)) (k i).val
  have hx (i : I) : (jets φ η u x y i)^(expOf k i) =
      ∑ j : Idx n, C ((g i).coeff j.val) * X i ^ j.val := by
    have hd : (g i).natDegree < n+1 := (row_degree _ _ _ _).trans_lt (k i).isLt
    have h := Polynomial.eval₂_eq_sum_range' (x := (X i : MvPolynomial I K)) C hd
    rw [← Fin.sum_univ_eq_sum_range] at h
    refine Eq.trans ?_ h
    simp only [g,row,Polynomial.eval₂_pow,Polynomial.eval₂_mul,Polynomial.eval₂_C,
      Polynomial.eval₂_add,Polynomial.eval₂_X,jets]
    rfl
  have eq (p : Cube I n) :
      (∏ i, C ((g i).coeff (p i).val) * (X i : MvPolynomial I K) ^ (p i).val) =
      monomial (expOf p) (∏ i, (g i).coeff (p i).val) := by
    rw [Finset.prod_mul_distrib,← map_prod,monomial_eq,Finsupp.prod_pow]
    rfl
  unfold powers
  simp only [hx,Fintype.prod_sum,eq,coeff_sum,coeff_monomial]
  rw [Fintype.sum_eq_single l]
  · simp [g]
  · intro p hp
    have h : expOf p ≠ expOf l := fun e => hp (funext fun i =>
      Fin.ext (congrArg (fun z : I →₀ ℕ => z i) e))
    simp [h,Ne.symm h]

variable {v : AbsoluteValue K ℝ} {hv : IsNonarchimedean v} {W : Finset S → ℝ}
  [Finite Y] [Finite V] (P : Price W v) (a b : S) (L : Layout S V) (T : V → Y → K)
  (u : I → K) (w : K) (η : integers hv) (x : Y → I → integers hv) (p : Y → integers hv)

def separate (n : ℕ) : (V × Cube (Option I) n × Y × Cube (Option I) n) ≃
    (V × Cube I n × Y × Cube I n) × Slot Unit n where
  toFun z := ((z.1,z.2.1 ∘ some,z.2.2.1,z.2.2.2 ∘ some),z.2.1 none,(),z.2.2.2 none)
  invFun z := (z.1.1,addSlot z.1.2.1 z.2.1,z.1.2.2.1,addSlot z.1.2.2.2 z.2.2.2)
  left_inv z := by
    have re (f : Cube (Option I) n) : addSlot (f ∘ some) (f none) = f := by
      funext i; cases i <;> rfl
    simp only [re]
  right_inv z := rfl

theorem separate_local (n : ℕ) :
    (L.prod (grid a b (Option I) Y n)).Local ((L.prod (grid a b I Y n)).prod (layout a b Unit n))
      (separate n) := by
  intro s z z' h
  exact ⟨⟨h.1,fun e => congrArg (fun f => f ∘ some) (h.2.1 e),
    fun e => congrArg (fun p : Y × Cube (Option I) n => (p.1,p.2 ∘ some)) (h.2.2 e)⟩,
    fun e => congrFun (h.2.1 e) none,
    fun e => congrArg (fun p : Y × Cube (Option I) n => ((),p.2 none)) (h.2.2 e)⟩

theorem zero_slot (n : ℕ) :
    cost P a b L T (bundle u w η x 0) n =
      cost P a b L T (jets (integers hv).subtype η u x) n +
      P.val (layout a b Unit n) (diagonal (w*η.val) 0 n) := by
  unfold cost
  rw [← P.val_tmul]
  refine P.val_equiv (separate n) (separate_local a b L n) ?_
  rintro ⟨t,k,y,l⟩
  change _ = array T (jets (integers hv).subtype η u x) n (t,k ∘ some,y,l ∘ some) *
    diagonal (w*η.val) 0 n (k none,(),l none)
  simp only [array,bundle,entry,Fintype.prod_option,
    Function.comp_apply,addSlot,Pi.zero_apply,map_zero,diagonal,zero_add,pow_one]
  have h (i j : Idx n) : (row w ((integers hv).subtype η) 0 i.val).coeff j.val =
      if j = i then (w*η.val)^i.val else 0 := by
    simp only [row,map_zero,zero_add,← mul_assoc,← map_mul,mul_pow,← map_pow,
      Polynomial.coeff_C_mul_X_pow,Fin.val_inj]
    rw [map_pow]
    rfl
  rw [h]
  exact (mul_left_comm _ _ _).trans (mul_comm _ _)

def repeatLabel (p : V × Y) (y : I → Y) := if ∀ i, y i = p.2 then T p.1 p.2 else 0

theorem repeat_ne (hT : T ≠ 0) : repeatLabel (I := I) T ≠ 0 := by
  intro he
  apply hT
  funext v y
  simpa [repeatLabel] using congrFun (congrFun he (v,y)) (fun _ => y)

def unpack (n : ℕ) (z : V × Cube I n × Y × Cube I n) :
    (V × Y) × Rectangle.Rows (fun _ : I => Y) (fun _ => n) :=
  ((z.1,z.2.2.1),fun i => (z.2.1 i,z.2.2.1,z.2.2.2 i))

def pack (n : ℕ) (z : (V × Y) × Rectangle.Rows (fun _ : I => Y) (fun _ => n)) :
    V × Cube I n × Y × Cube I n :=
  (z.1.1,fun i => (z.2 i).1,z.1.2,fun i => (z.2 i).2.2)

theorem cost_eq (n : ℕ) :
    cost P a b L T (jets (integers hv).subtype η u x) n =
      P.val ((L.prod (Layout.atom a Y)).prod (Rectangle.sites (fun _ => a) (fun _ => b)
        (fun _ : I => Y) (fun _ => n)))
        (Rectangle.table (repeatLabel T) u (fun _ => η.val) (fun i y => (x y i).val) (fun _ => n)) := by
  let N := (L.prod (Layout.atom a Y)).prod (Rectangle.sites (fun _ => a) (fun _ => b)
    (fun _ : I => Y) (fun _ => n))
  let M := L.prod (grid a b I Y n)
  have h₁ : M.Local N (unpack n) := by
    intro s p q h
    refine ⟨⟨h.1,fun e => congrArg Prod.fst (h.2.2 e)⟩,fun i =>
      ⟨fun e => congrFun (h.2.1 e) i,fun e => ?_⟩⟩
    exact congrArg (fun z : Y × Cube I n => (z.1,z.2 i)) (h.2.2 e)
  have h₂ : N.Local M (pack n) := by
    intro s p q h
    exact ⟨h.1.1,fun e => funext fun i => (h.2 i).1 e,fun e =>
      Prod.ext (h.1.2 e) (funext fun i => congrArg Prod.snd ((h.2 i).2 e))⟩
  apply le_antisymm
  · refine P.val_le_of_pull h₁ ?_
    rintro ⟨v,k,y,l⟩
    simp only [array,entry,unpack,Rectangle.table,repeatLabel,ite_true,implies_true]
    rfl
  · refine P.val_le_of_pull_mul h₂ (g := fun z => if ∀ i, (z.2 i).2.1 = z.1.2 then 1 else 0) ?_ ?_ ?_
    · apply Layout.At.pure (s := a)
      intro p q h
      have he (i) : (p.2 i).2.1 = (q.2 i).2.1 := congrArg Prod.fst ((h.2 i).2 rfl)
      simp only [he,h.1.2 rfl]
    · intro y; split <;> simp
    · intro z
      by_cases h : ∀ i, (z.2 i).2.1 = z.1.2
      · simp only [Rectangle.table,repeatLabel,h,ite_true,implies_true,mul_one,pack,array,entry]
        rfl
      · simp [Rectangle.table,repeatLabel,h]

end FLT215.PowerShear.Jet

#print axioms FLT215.PowerShear.Jet.entry
#print axioms FLT215.PowerShear.Jet.separate_local
#print axioms FLT215.PowerShear.Jet.zero_slot
#print axioms FLT215.PowerShear.Jet.repeat_ne
#print axioms FLT215.PowerShear.Jet.cost_eq
