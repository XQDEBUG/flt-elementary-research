import JetColumns215

/-! Exact net price of a polynomial output in the finite precision ring.
There is no precision limit, independence of the old records, or bound
on the size of the old coefficient tensor in this statement. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.PowerShear.Jet
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open Tables.GridFinite Tables.GridFinite.Precision MvPolynomial
open Filter Topology
open scoped Classical

variable {I V Y S K : Type} [Fintype I] [Field K] [Finite Y] [Finite V]
  {v : AbsoluteValue K ℝ} {hv : IsNonarchimedean v} {W : Finset S → ℝ}
  (P : Price W v) (a b : S) (L : Layout S V) (T : V → Y → K)
  (u : I → K) (η : integers hv) (x : Y → I → integers hv)

def levels (k : I → ℕ) := Rectangle.amount P (fun _ => a) (fun _ => b)
  (L.prod (Layout.atom a Y)) (repeatLabel T) u (fun _ => η.val) (fun i y => (x y i).val) k

def total := ⨆ k, levels P a b L T u η x k

variable (hT : T ≠ 0) (hu : ∀ i, 0 < v (u i)) (hs : ∀ i, v (u i) < 1)

include hT in
theorem level_eq (n : ℕ) :
    cost P a b L T (jets (integers hv).subtype η u x) n =
      ↑(levels P a b L T u η x (fun _ => n)) := by
  rw [cost_eq]
  exact P.val_eq_real _ (Rectangle.table_ne (repeat_ne T hT) _ _ _ _)

include hT hu hs in
theorem uniform_levels :
    let f := fun n => levels P a b L T u η x (fun _ => n)
    Tendsto f atTop (𝓝 (total P a b L T u η x)) ∧ ∀ n, f n ≤ total P a b L T u η x := by
  have he := Rectangle.amount_limit P (fun _ => a) (fun _ => b) (L.prod (Layout.atom a Y))
    (repeatLabel T) u (integers hv).subtype (fun _ => η) (fun i y => x y i)
    (fun z => z.property) hu hs (repeat_ne T hT)
  have htop : Tendsto (fun n : ℕ => fun _ : I => n) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop (Finset.univ.sup k)] with n hn i
    exact (Finset.le_sup (f := k) (Finset.mem_univ i)).trans hn
  exact ⟨he.1.comp htop,fun n => sub_nonneg.mp (he.2 (fun _ => n)).1⟩

variable (w : K) (hw : 0 < v w) (hw' : v w < 1)

def expanded (p : Y → integers hv) := total P a b L T (addSlot u w) η
  (fun y => addSlot (x y) (p y))

include hT hu hs hw hw' in
theorem extended_levels (p : Y → integers hv) :
    let f := fun n => levels P a b L T (addSlot u w) η
      (fun y => addSlot (x y) (p y)) (fun _ => n)
    Tendsto f atTop (𝓝 (expanded P a b L T u η x w p)) ∧
      ∀ n, f n ≤ expanded P a b L T u η x w p := by
  exact uniform_levels P a b L T _ η _ hT (by rintro (_|i); exact hw; exact hu i)
    (by rintro (_|i); exact hw'; exact hs i)

include hT hu hs hw hw' in
theorem retained_limit (p q : Y → integers hv) (f : MvPolynomial I (integers hv))
    (hf : Weighted hv u w f) (hq : ∀ y, η ∣ q y - (p y + eval (x y) f)) :
    expanded P a b L T u η x w q = expanded P a b L T u η x w p := by
  have hr := retained_both u w η x p q P a b L
    (fun i => v.ne_zero_iff.mp (hu i).ne') f hf hq
  have h₀ := extended_levels P a b L T u η x hT hu hs w hw hw' p
  have h₁ := extended_levels P a b L T u η x hT hu hs w hw hw' q
  apply le_antisymm
  · refine le_of_tendsto' h₁.1 fun m => ?_
    obtain ⟨n,n',h⟩ := hr m
    have z := (h T).1
    unfold bundle at z
    rw [level_eq _ _ _ _ _ _ _ _ hT,level_eq _ _ _ _ _ _ _ _ hT,WithBot.coe_le_coe] at z
    exact z.trans (h₀.2 n)
  · refine le_of_tendsto' h₀.1 fun m => ?_
    obtain ⟨n,n',h⟩ := hr m
    have z := (h T).2
    unfold bundle at z
    rw [level_eq _ _ _ _ _ _ _ _ hT,level_eq _ _ _ _ _ _ _ _ hT,WithBot.coe_le_coe] at z
    exact z.trans (h₁.2 n')

include hT hu hs hw hw' in
theorem zero_limit : expanded P a b L T u η x w 0 - total P a b L T u η x =
    ⨆ n, zeroCost P a b w η.val n := by
  have h₀ := uniform_levels P a b L T u η x hT hu hs
  have h₁ := extended_levels P a b L T u η x hT hu hs w hw hw' 0
  have he (n : ℕ) : levels P a b L T (addSlot u w) η
        (fun y => addSlot (x y) 0) (fun _ => n) - levels P a b L T u η x (fun _ => n) =
        zeroCost P a b w η.val n := by
    have h := zero_slot P a b L T u w η x n
    unfold bundle at h
    rw [level_eq _ _ _ _ _ _ _ _ hT,level_eq _ _ _ _ _ _ _ _ hT,
      P.val_eq_real _ (diagonal_ne _ _),← WithBot.coe_add,WithBot.coe_eq_coe] at h
    exact sub_eq_of_eq_add' h
  have ht : Tendsto (zeroCost P a b w η.val) atTop
      (𝓝 (expanded P a b L T u η x w 0 - total P a b L T u η x)) :=
    (h₁.1.sub h₀.1).congr' (Eventually.of_forall he)
  have hm : Monotone (zeroCost P a b w η.val) := by
    intro i j hij
    let e : Idx i → Idx j := Fin.castLE (Nat.succ_le_succ hij)
    let g : Slot Unit i → Slot Unit j := fun z => (e z.1,(),e z.2.2)
    have hg : (layout a b Unit i).Local (layout a b Unit j) g := by
      intro s x y h
      exact ⟨fun he => congrArg e (h.1 he),fun he =>
        congrArg (fun p : Unit × Idx i => ((),e p.2)) (h.2 he)⟩
    have h : P.val (layout a b Unit i) (diagonal (w*η.val) 0 i) ≤
        P.val (layout a b Unit j) (diagonal (w*η.val) 0 j) := by
      apply P.val_le_of_pull hg
      intro z
      simp [diagonal,g,e]
    rwa [P.val_eq_real _ (diagonal_ne _ _),P.val_eq_real _ (diagonal_ne _ _),
      WithBot.coe_le_coe] at h
  exact ((isLUB_of_tendsto_atTop hm ht).csSup_eq (Set.range_nonempty _)).symm

include hT hu hs hw hw' in
theorem polynomial_output (q : Y → integers hv) (f : MvPolynomial I (integers hv))
    (hf : Weighted hv u w f) (hq : ∀ y, η ∣ q y - eval (x y) f) :
    expanded P a b L T u η x w q - total P a b L T u η x -
      (⨆ n, zeroCost P a b w η.val n) = 0 := by
  rw [retained_limit P a b L T u η x hT hu hs w hw hw' 0 q f hf
    (fun y => by simpa using hq y),zero_limit P a b L T u η x hT hu hs w hw hw',sub_self]

include hT hu hs hw hw' in
theorem residue_output (D : SectionData η) (r : Y → I → D.B) (q : Y → D.B)
    (f : MvPolynomial I (integers hv)) (hf : Weighted hv u w f)
    (hq : ∀ y, eval₂Hom (reduce η) (fun i => (r y i).val) f = (q y).val) :
    let src := fun y i => D.lift (r y i)
    expanded P a b L T u η src w (D.lift ∘ q) - total P a b L T u η src -
      (⨆ n, zeroCost P a b w η.val n) = 0 := by
  intro src
  apply polynomial_output P a b L T u η src hT hu hs w hw hw' _ f hf
  intro y
  rw [← Ideal.mem_span_singleton,← Ideal.Quotient.eq]
  change reduce η (D.lift (q y)) = reduce η (eval (src y) f)
  rw [D.right,← hq y]
  clear hq hf
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp only [map_add,hf,hg]
  | mul_X f i hf => simp only [map_mul,hf,eval₂Hom_X',eval_X,src,D.right]

end FLT215.PowerShear.Jet

#print axioms FLT215.PowerShear.Jet.level_eq
#print axioms FLT215.PowerShear.Jet.uniform_levels
#print axioms FLT215.PowerShear.Jet.extended_levels
#print axioms FLT215.PowerShear.Jet.retained_limit
#print axioms FLT215.PowerShear.Jet.zero_limit
#print axioms FLT215.PowerShear.Jet.polynomial_output
#print axioms FLT215.PowerShear.Jet.residue_output
