import QueryRectangle215

/-! Increasing rectangular truncations, including the zero-input body. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.PowerShear.Rectangle
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter Topology
open scoped Classical

variable {I S V K R : Type} [Fintype I] [Field K] [CommRing R]
  {E : I → Type} [∀ i, Finite (E i)] [Finite V] {W : Finset S → ℝ}
  {v : AbsoluteValue K ℝ} (P : Price W v) (a b : I → S) (L : Layout S V)
  (T : V → (∀ i, E i) → K) (u : I → K)

def amount (η : I → K) (l : ∀ i, E i → K) (n : I → ℕ) : ℝ :=
  P.real (L.prod (sites a b E n)) (table T u η l n)

theorem amount_mono (η : I → K) (l : ∀ i, E i → K) (hT : T ≠ 0) :
    Monotone (amount P a b L T u η l) := by
  intro k m h
  let e (i : I) : Idx (k i) → Idx (m i) := Fin.castLE (Nat.succ_le_succ (h i))
  let f : V × Rows E k → V × Rows E m := fun z =>
    (z.1,fun i => (e i (z.2 i).1, (z.2 i).2.1, e i (z.2 i).2.2))
  have hf : (L.prod (sites a b E k)).Local (L.prod (sites a b E m)) f := by
    intro s x y hxy
    exact ⟨hxy.1,fun i => ⟨fun hs => congrArg (e i) ((hxy.2 i).1 hs),
      fun hs => congrArg (fun z : E i × Idx (k i) => (z.1,e i z.2)) ((hxy.2 i).2 hs)⟩⟩
  have hh : P.val (L.prod (sites a b E k)) (table T u η l k) ≤
      P.val (L.prod (sites a b E m)) (table T u η l m) := P.val_le_of_pull hf (fun _ => rfl)
  rwa [P.val_eq_real _ (table_ne hT u η l k),P.val_eq_real _ (table_ne hT u η l m),
    WithBot.coe_le_coe] at hh

variable (φ : R →+* K) (η : I → R) (l : ∀ i, E i → R) (hφ : ∀ r, v (φ r) ≤ 1)
  (hu : ∀ i, 0 < v (u i)) (hs : ∀ i, v (u i) < 1)

include hu hs P in
theorem fee_vanishes : Tendsto (fee W v a b u) atTop (𝓝 0) := by
  have ev (i : I) : Tendsto (fun n : I → ℕ => n i) atTop atTop := by
    exact tendsto_atTop.2 fun m => (eventually_ge_atTop (fun _ : I => m)).mono fun _ h => h i
  have part (i : I) := (geometric_zero (P.width_nonneg {a i,b i} (by simp))
    (hu i) (hs i)).comp (ev i)
  unfold fee
  simpa only [Function.comp_def, Finset.sum_const_zero] using
    tendsto_finsetSum Finset.univ (fun i _ => part i)

include hφ hu hs in
theorem amount_limit (hT : T ≠ 0) :
    let f := amount P a b L T u (φ ∘ η) (fun i => φ ∘ l i)
    Tendsto f atTop (𝓝 (⨆ n, f n)) ∧ ∀ k, 0 ≤ (⨆ n, f n) - f k ∧
      (⨆ n, f n) - f k ≤ fee W v a b u k := by
  intro f
  have upper (k m : I → ℕ) : f m ≤ f k + fee W v a b u k := by
    have h := retained_rectangle φ u η l k m P a b L T hφ hu hs
    rwa [P.val_eq_real _ (table_ne hT _ _ _ m), P.val_eq_real _ (table_ne hT _ _ _ k),
      ← WithBot.coe_add, WithBot.coe_le_coe] at h
  have hb : BddAbove (Set.range f) := by
    refine ⟨f 0 + fee W v a b u 0,?_⟩
    rintro _ ⟨n,rfl⟩
    exact upper 0 n
  exact ⟨tendsto_atTop_ciSup (amount_mono P a b L T u _ _ hT) hb,
    fun k => ⟨sub_nonneg.mpr (le_ciSup hb k),sub_le_iff_le_add'.mpr (ciSup_le (upper k))⟩⟩

include hφ hu hs in
theorem net_limit {U : Type} [Finite U] (L₀ : Layout S U) (T₀ : U → (∀ i, E i) → K)
    (hT : T ≠ 0) (h₀ : T₀ ≠ 0) (old : ℝ) :
    let f := amount P a b L T u (φ ∘ η) (fun i => φ ∘ l i)
    let g := amount P a b L₀ T₀ u (φ ∘ η) (fun i => φ ∘ l i)
    let net := (⨆ n, f n) - old - (⨆ n, g n)
    Tendsto (fun k => f k - old - g k) atTop (𝓝 net) ∧
      ∀ k, |net - (f k - old - g k)| ≤ fee W v a b u k := by
  intro f g net
  obtain ⟨hf,bf⟩ := amount_limit P a b L T u φ η l hφ hu hs hT
  obtain ⟨hg,bg⟩ := amount_limit P a b L₀ T₀ u φ η l hφ hu hs h₀
  refine ⟨(hf.sub_const old).sub hg,fun k => ?_⟩
  change |((⨆ n, f n) - old - (⨆ n, g n)) - (f k - old - g k)| ≤ _
  have h₁ : 0 ≤ (⨆ n, f n) - f k ∧ (⨆ n, f n) - f k ≤ _ := bf k
  have h₂ : 0 ≤ (⨆ n, g n) - g k ∧ (⨆ n, g n) - g k ≤ _ := bg k
  rw [abs_le]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

end FLT215.PowerShear.Rectangle

#print axioms FLT215.PowerShear.Rectangle.amount_mono
#print axioms FLT215.PowerShear.Rectangle.fee_vanishes
#print axioms FLT215.PowerShear.Rectangle.amount_limit
#print axioms FLT215.PowerShear.Rectangle.net_limit
