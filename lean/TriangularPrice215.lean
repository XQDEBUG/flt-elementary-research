import GridFinite215
import RawColumn215

/-! Removing the strictly triangular part is free. In a tensor power,
projecting both local degrees to the same sum forces equality factor by
factor. The price of summing those projections is sublinear. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.PowerShear
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open Filter Topology
open scoped Classical

variable {X S K : Type} [Field K] {m : ℕ}

def degreeSum (r : X → Idx m) {k : ℕ} (x : Fin k → X) : Fin (k*m+1) :=
  ⟨∑ i, (r (x i)).val,Nat.lt_succ_of_le ((Finset.sum_le_sum fun i _ =>
    Nat.le_of_lt_succ (r (x i)).isLt).trans_eq (by simp))⟩

def slice (T : X → K) (r c : X → Idx m) (k : ℕ) (j : Fin (k*m+1)) (x : Fin k → X) :=
  tpow T k x * ((if degreeSum r x = j then 1 else 0) * (if degreeSum c x = j then 1 else 0))

theorem sliced (T U : X → K) (r c : X → Idx m)
    (ht : ∀ x, T x ≠ 0 → c x ≤ r x) (hu : ∀ x, U x = if c x = r x then T x else 0) (k : ℕ) :
    tpow U k = ∑ j, slice T r c k j := by
  funext x
  rw [Finset.sum_apply,Fintype.sum_eq_single (degreeSum r x)]
  · by_cases h : ∀ i, c (x i) = r (x i)
    · have he : degreeSum c x = degreeSum r x := by
        simp only [degreeSum,h]
      simp [slice,tpow_apply,hu,h,he]
    · obtain ⟨i,hi⟩ := not_forall.mp h
      have hz : tpow U k x = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hu,hi])
      by_cases hT : tpow T k x = 0
      · rw [hz,slice,hT,zero_mul]
      have le (j) : (c (x j)).val ≤ (r (x j)).val := ht _ (fun h =>
        hT (Finset.prod_eq_zero (Finset.mem_univ j) h))
      have hn : degreeSum c x ≠ degreeSum r x := by
        apply ne_of_lt
        exact Finset.sum_lt_sum (fun j _ => le j) ⟨i,Finset.mem_univ i,
          lt_of_le_of_ne (le i) (fun e => hi (Fin.ext e))⟩
      rw [hz,slice,if_neg hn,mul_zero,mul_zero]
  · intro j hj
    simp [slice,Ne.symm hj]

variable [Finite X] {v : AbsoluteValue K ℝ} {W : Finset S → ℝ} (P : Price W v)
  (a b : S) (L : Layout S X) (T U : X → K) (r c : X → Idx m)
  (hr : ∀ x y, L.rel b x y → r x = r y) (hc : ∀ x y, L.rel a x y → c x = c y)

include hr hc in
theorem slice_bound (k : ℕ) (j : Fin (k*m+1)) :
    P.val (L.pow k) (slice T r c k j) ≤ P.val (L.pow k) (tpow T k) := by
  refine P.val_le_of_pull_mul (L.pow k).local_id (g := fun x =>
    (if degreeSum r x = j then 1 else 0) * (if degreeSum c x = j then 1 else 0)) ?_ ?_ (fun _ => rfl)
  · apply Layout.Pure.mul
    · apply Layout.At.pure (s := b)
      intro x y h
      have he : degreeSum r x = degreeSum r y := by
        apply Fin.ext
        simp only [degreeSum]
        exact Finset.sum_congr rfl fun i _ => congrArg Fin.val (hr _ _ (h i))
      simp only [he]
    · apply Layout.At.pure (s := a)
      intro x y h
      have he : degreeSum c x = degreeSum c y := by
        apply Fin.ext
        simp only [degreeSum]
        exact Finset.sum_congr rfl fun i _ => congrArg Fin.val (hc _ _ (h i))
      simp only [he]
  · intro x; split_ifs <;> simp

include hr hc in
theorem triangular_price (ht : ∀ x, T x ≠ 0 → c x ≤ r x)
    (hu : ∀ x, U x = if c x = r x then T x else 0) : P.val L U ≤ P.val L T := by
  by_cases hz : U = 0
  · rw [hz,P.val_zero]; exact bot_le
  have hn : T ≠ 0 := by
    intro h
    exact hz (funext fun x => by simp [hu,h])
  let s := insert a L.finite_supp.toFinset
  have hs : s.Nonempty := Finset.insert_nonempty ..
  have hl : L.supp ⊆ s := fun _ h => Finset.mem_insert_of_mem (L.finite_supp.mem_toFinset.mpr h)
  rw [P.val_eq_real _ hz,P.val_eq_real _ hn,WithBot.coe_le_coe]
  suffices e : P.real L U - P.real L T ≤ 0 from sub_nonpos.mp e
  apply ge_of_tendsto (Tables.GridFinite.fee_tendsto (W s) 1 m)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  have h := P.val_sum_le hs ((L.supp_pow k).trans hl) (slice_bound P a b L T r c hr hc k)
  rw [← sliced T U r c ht hu k,P.val_tpow,P.val_tpow,P.val_eq_real _ hz,P.val_eq_real _ hn,
    ← WithBot.coe_nsmul,← WithBot.coe_nsmul,← WithBot.coe_add,WithBot.coe_le_coe,
    nsmul_eq_mul,nsmul_eq_mul,Fintype.card_fin,Nat.cast_add,Nat.cast_one,Nat.cast_mul] at h
  rw [Tables.GridFinite.fee,Nat.cast_one,mul_one,le_div_iff₀ (Nat.cast_pos.mpr hk)]
  linarith only [h]

variable {V E : Type} [Finite V] [Finite E]

theorem diagonal_lower (A : Layout S V) (B : V → E → K) (u η : K) (l : E → K) (n : ℕ) :
    P.val (A.prod (Layout.atom a E)) (Function.uncurry B) +
      P.val (layout a b Unit n) (diagonal (u*η) 0 n) ≤
      P.val (A.prod (layout a b E n)) (column B u η l n) := by
  let M := A.prod (layout a b E n)
  let f (z : V × Slot E n) := ((z.1,z.2.2.1),z.2.1,(),z.2.2.2)
  let g (z : (V × E) × Slot Unit n) := (z.1.1,z.2.1,z.1.2,z.2.2.2)
  let e : (V × Slot E n) ≃ ((V × E) × Slot Unit n) := ⟨f,g,fun _ => rfl,fun _ => rfl⟩
  let U := tmul (Function.uncurry B) (diagonal (u*η) 0 n)
  have hloc : M.Local ((A.prod (Layout.atom a E)).prod (layout a b Unit n)) e := by
    intro s x y h
    exact ⟨⟨h.1,fun h' => congrArg Prod.fst (h.2.2 h')⟩,h.2.1,fun h' =>
      congrArg (fun p : E × Idx n => ((),p.2)) (h.2.2 h')⟩
  rw [← P.val_tmul,← P.val_equiv (T := U ∘ e) e hloc (fun _ => rfl)]
  refine triangular_price P a b M _ _ (fun z => z.2.1) (fun z => z.2.2.2)
    (fun _ _ h => h.2.1 rfl) (fun _ _ h => congrArg Prod.snd (h.2.2 rfl)) ?_ ?_
  · rintro ⟨z,i,x,j⟩ h
    by_contra! he
    exact h (by simp [column,row_binomial,Nat.choose_eq_zero_of_lt (show i.val < j.val from he)])
  · rintro ⟨z,i,x,j⟩
    change B z x * diagonal (u*η) 0 n (i,(),j) = if j = i then column B u η l n (z,i,x,j) else 0
    by_cases he : j = i
    · subst j; simp [column,row_binomial,diagonal]
    · simp [diagonal,he]

end FLT215.PowerShear

#print axioms FLT215.PowerShear.sliced
#print axioms FLT215.PowerShear.slice_bound
#print axioms FLT215.PowerShear.triangular_price
#print axioms FLT215.PowerShear.diagonal_lower
