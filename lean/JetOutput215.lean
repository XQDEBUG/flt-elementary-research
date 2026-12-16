import JetTransfer215

/-! A triangular change of one column, keeping every source column and
the whole old coefficient tensor. The inverse uses the negative polynomial. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.PowerShear.Jet
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open Tables.GridFinite Tables.GridFinite.Precision MvPolynomial
open scoped Classical

variable {I J Y V S R K : Type} [Fintype I] [CommRing R] [Field K]

def addSlot {L : Type} (x : I → L) (y : L) : Option I → L
  | none => y
  | some i => x i

def jets (φ : R →+* K) (η : R) (u : I → K) (x : Y → I → R) (y : Y) (i : I) : MvPolynomial I K :=
  C (u i) * (C (φ (x y i)) + C (φ η) * X i)

theorem jets_linear (φ : R →+* K) (η : R) (u : I → K) (x : Y → I → R) :
    linear (jets φ η u x) := by
  intro y i j
  unfold jets
  apply (degreeOf_mul_le _ _ _).trans
  rw [degreeOf_C,zero_add]
  apply (degreeOf_add_le _ _ _).trans
  refine max_le (by simp) ((degreeOf_mul_le _ _ _).trans ?_)
  rw [degreeOf_C,zero_add,degreeOf_X]
  split_ifs <;> simp_all

theorem map_substitution (φ : R →+* K) (f : MvPolynomial I R) (z : I → MvPolynomial J R) :
    MvPolynomial.map φ (eval₂Hom C z f) = eval₂Hom (C.comp φ) (MvPolynomial.map φ ∘ z) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp only [map_add,hf,hg]
  | mul_X f i hf => simp only [map_mul,hf,eval₂Hom_X',Function.comp_apply]

theorem sub_jets (φ : R →+* K) (η : R) (u : I → K) (x : Y → I → R) (y : Y)
    (z : I → MvPolynomial J R) (i : I) :
    sub φ z (jets φ η u x y i) = C (u i) * MvPolynomial.map φ (perturb η (x y) z i) := by
  simp [sub,jets,perturb]

variable {v : AbsoluteValue K ℝ} {hv : IsNonarchimedean v} {W : Finset S → ℝ}
  (u : I → K) (w : K) (η : integers hv) (x : Y → I → integers hv) (p q : Y → integers hv)

def bundle (y : Y) := jets (integers hv).subtype η (addSlot u w) (fun y => addSlot (x y) (p y)) y

def targetMap (g : MvPolynomial I R) : Option I → MvPolynomial (Option I) R :=
  addSlot (fun i => X (some i)) (X none + rename some g)

def floorMap (d : MvPolynomial (Option I) R) : Option I → MvPolynomial (Option I) R :=
  addSlot (fun i => X (some i)) (X none + d)

set_option maxHeartbeats 600000 in
theorem triangular (hu : ∀ i, u i ≠ 0) (f : MvPolynomial I (integers hv))
    (hf : Weighted hv u w f) (hq : ∀ y, η ∣ q y - (p y + eval (x y) f)) :
    ∃ (g : MvPolynomial I (integers hv)) (d : Y → MvPolynomial (Option I) (integers hv)),
      (fun y => change (integers hv).subtype (targetMap g) (floorMap (d y)) (bundle u w η x p y)) =
        bundle u w η x q := by
  let φ := (integers hv).subtype
  let Z : I → MvPolynomial (Option I) (integers hv) := fun i => X (some i)
  have h (y : Y) : η ∣ q y - p y - eval (x y) f := by rw [sub_sub]; exact hq y
  choose d hd using fun y => floor_carry η (x y) (q y - p y) f (h y) Z
  obtain ⟨g,hg⟩ := target_polynomial u w f hu hf
  refine ⟨g,d,?_⟩
  funext y j
  let U := MvPolynomial.map φ ∘ perturb η (x y) Z
  let B := sub φ (floorMap (d y)) ∘ bundle u w η x p y
  have src (i : I) : B (some i) = C (u i) * U i := by
    unfold B bundle
    rw [Function.comp_apply,sub_jets]
    rfl
  change eval₂Hom (C.comp φ) B (targetMap g j) = _
  cases j with
  | some i =>
    rw [show targetMap g (some i) = X (some i) from rfl,eval₂Hom_X',src]
    simp [U,bundle,jets,perturb,addSlot,Z,φ]
  | none =>
    have hG : B ∘ some = fun i => C (u i) * U i := funext src
    have he := congrArg (MvPolynomial.map φ) (hd y)
    rw [map_add,map_mul,map_C,map_substitution,map_sub,map_sub,map_C] at he
    change C (φ (q y)) - C (φ (p y)) = eval₂Hom (C.comp φ) U f + C (φ η) * _ at he
    rw [show targetMap g none = X none + rename some g from rfl,map_add,eval₂Hom_X',
      eval₂Hom_rename,hG,hg U]
    have hB : B none = C w * (C (φ (p y)) + C (φ η) * (X none + MvPolynomial.map φ (d y))) := by
      simp [B,sub,bundle,jets,floorMap,addSlot,φ]
    rw [hB]
    change _ = C w * (C (φ (q y)) + C (φ η) * X none)
    rw [sub_eq_iff_eq_add.mp he]
    ring

variable [Finite Y] [Finite V] (P : Price W v) (a b : S) (L : Layout S V)

theorem retained (hu : ∀ i, u i ≠ 0) (f : MvPolynomial I (integers hv))
    (hf : Weighted hv u w f) (hq : ∀ y, η ∣ q y - (p y + eval (x y) f)) (m : ℕ) :
    ∃ n, ∀ T : V → Y → K,
      cost P a b L T (bundle u w η x q) m ≤ cost P a b L T (bundle u w η x p) n := by
  obtain ⟨g,d,hg⟩ := triangular u w η x p q hu f hf hq
  rw [← hg]
  exact transfer P a b L (integers hv).subtype (fun r => r.property) (targetMap g)
    (fun y => floorMap (d y)) _ (jets_linear _ _ _ _) m

theorem retained_both (hu : ∀ i, u i ≠ 0) (f : MvPolynomial I (integers hv))
    (hf : Weighted hv u w f) (hq : ∀ y, η ∣ q y - (p y + eval (x y) f)) (m : ℕ) :
    ∃ n n', ∀ T : V → Y → K,
      cost P a b L T (bundle u w η x q) m ≤ cost P a b L T (bundle u w η x p) n ∧
      cost P a b L T (bundle u w η x p) m ≤ cost P a b L T (bundle u w η x q) n' := by
  have hneg : Weighted hv u w (-f) := by
    intro k hk
    rw [coeff_neg]
    change v (w * -(f.coeff k).val) ≤ _
    rw [mul_neg,map_neg_eq_map]
    exact hf k (by simpa using hk)
  have hrev (y : Y) : η ∣ p y - (q y + eval (x y) (-f)) := by
    rw [map_neg,show p y - (q y + -eval (x y) f) = -(q y - (p y + eval (x y) f)) by ring]
    exact dvd_neg.mpr (hq y)
  obtain ⟨n,h⟩ := retained u w η x p q P a b L hu f hf hq m
  obtain ⟨n',h'⟩ := retained u w η x q p P a b L hu (-f) hneg hrev m
  exact ⟨n,n',fun T => ⟨h T,h' T⟩⟩

end FLT215.PowerShear.Jet

#print axioms FLT215.PowerShear.Jet.jets_linear
#print axioms FLT215.PowerShear.Jet.map_substitution
#print axioms FLT215.PowerShear.Jet.sub_jets
#print axioms FLT215.PowerShear.Jet.triangular
#print axioms FLT215.PowerShear.Jet.retained
#print axioms FLT215.PowerShear.Jet.retained_both
