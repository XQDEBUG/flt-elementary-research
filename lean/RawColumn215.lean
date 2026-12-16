import QueryNet215

/-! The comparison of raw and corrected powers in a retained background.
The auxiliary summation index lives at the target, not at the floor. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.PowerShear
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Polynomial Filter Topology
open scoped Classical

variable {V E S K R : Type} [Field K] [CommRing R] {m : ℕ}

theorem row_binomial (u η a : K) (i j : ℕ) :
    (row u η a i).coeff j = (u*a)^(i-j) * (u*η)^j * (i.choose j : K) := by
  have he : C u * (C a + C η * X) = C (u*η) * X + C (u*a) := by
    simp only [map_mul]
    ring
  rw [row,he,add_pow,finsetSum_coeff]
  simp only [mul_pow,← C_pow,← C_eq_natCast,coeff_mul_C,coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · rw [if_pos rfl,mul_comm (u^j * η^j)]
  · intro k _ hk
    simp [Ne.symm hk]
  · intro h
    simp only [Finset.mem_range,not_lt] at h
    simp [Nat.choose_eq_zero_of_lt h]

theorem row_raw (u a : K) (i j : ℕ) :
    (row u 0 a i).coeff j = if j = 0 then (u*a)^i else 0 := by
  simp only [row,map_zero,zero_mul,add_zero,← map_mul,← map_pow,coeff_C]

def shift (i j : Idx m) : Idx m := ⟨i.val - j.val, (Nat.sub_le ..).trans_lt i.isLt⟩

def combine (z : (V × Slot E m) × Idx m) : (V × Slot E m) × Slot Unit m :=
  ((z.1.1,shift z.1.2.1 z.2,z.1.2.2.1,0),(z.2,(),z.1.2.2.2))

theorem combine_column (T : V → E → K) (u η : K) (l : E → K) (y : V × Slot E m) :
    column T u η l m y = ∑ t : Idx m,
      tmul (column T u 0 l m) (diagonal (u*η) 0 m) (combine (y,t)) *
        (y.2.1.val.choose t.val : K) := by
  rcases y with ⟨w,i,e,j⟩
  rw [Fintype.sum_eq_single j]
  · simp [combine,column,diagonal,shift,row_binomial]
    ring
  · intro t ht
    simp [combine,diagonal,Ne.symm ht]

variable {v : AbsoluteValue K ℝ} {W : Finset S → ℝ}
  (P : Price W v) (a b : S) [Finite V] [Finite E] (L : Layout S V) (T : V → E → K)

theorem project_raw (u η : K) (l : E → K) (m : ℕ) :
    P.val (L.prod (layout a b E m)) (column T u 0 l m) ≤
      P.val (L.prod (layout a b E m)) (column T u η l m) := by
  refine P.val_le_of_pull_mul (L.prod (layout a b E m)).local_id
    (g := fun z => if z.2.2.2 = 0 then 1 else 0) ?_ ?_ ?_
  · apply Layout.At.pure (s := a)
    intro x y h
    dsimp only
    rw [h.2.2 rfl]
  · intro y
    split <;> simp
  · rintro ⟨w,i,e,j⟩
    by_cases h : j = 0
    · subst j
      simp [column,row_binomial]
    · have hj : j.val ≠ 0 := fun e => h (Fin.ext e)
      simp only [id_eq,column,row_raw,hj,h,ite_false,mul_zero]

theorem corrected_le (u η : K) (l : E → K) (m : ℕ) :
    P.val (L.prod (layout a b E m)) (column T u η l m) ≤
      P.val (L.prod (layout a b E m)) (column T u 0 l m) +
        P.val (layout a b Unit m) (diagonal (u*η) 0 m) := by
  rw [← P.val_tmul]
  refine P.val_le_of_pull_contract (Layout.atom b (Idx m)) combine
    (fun z => (z.1.2.1.val.choose z.2.val : K)) ?_ ?_ ?_ (combine_column T u η l)
  · intro s x y h
    refine ⟨⟨h.1.1,fun e => ?_,fun e => ?_⟩,h.2,fun e => ?_⟩
    · dsimp only [combine]
      rw [h.1.2.1 e,h.2 e]
    · dsimp only [combine]
      rw [h.1.2.2 e]
    · dsimp only [combine]
      rw [h.1.2.2 e]
  · apply Layout.At.pure (s := b)
    intro x y h
    dsimp only
    rw [h.1.2.1 rfl,h.2 rfl]
  · intro z
    exact P.ultra.apply_natCast_le_one (by simp) (map_one v)

theorem diagonal_ne (u : K) (m : ℕ) : diagonal u 0 m ≠ 0 := by
  exact Function.ne_iff.mpr ⟨(0,(),0),by simp [diagonal]⟩

def zeroCost (u η : K) (m : ℕ) := P.real (layout a b Unit m) (diagonal (u*η) 0 m)

theorem raw_comparison (hT : T ≠ 0) (u η : K) (l : E → K) (m : ℕ) (old : ℝ) :
    let Δ := gross P a b L T u 0 l m - old
    let c := gross P a b L T u η l m - old - zeroCost P a b u η m
    Δ - zeroCost P a b u η m ≤ c ∧ c ≤ Δ := by
  have hl := project_raw P a b L T u η l m
  have hh := corrected_le P a b L T u η l m
  rw [P.val_eq_real _ (column_ne T hT _ _ _ m),P.val_eq_real _ (column_ne T hT _ _ _ m),
    WithBot.coe_le_coe] at hl
  rw [P.val_eq_real _ (column_ne T hT _ _ _ m),P.val_eq_real _ (column_ne T hT _ _ _ m),
    P.val_eq_real _ (diagonal_ne _ m),← WithBot.coe_add,WithBot.coe_le_coe] at hh
  dsimp only [gross,zeroCost]
  exact ⟨sub_le_sub (sub_le_sub hl le_rfl) le_rfl,by linarith only [hh]⟩

variable (φ : R →+* K) (hφ : ∀ x, v (φ x) ≤ 1) {u : K}
  (hu : 0 < v u) (hs : v u < 1) (η : R) (l : E → R)

include hφ hu hs in
theorem retained_comparison (hT : T ≠ 0) (hη : 0 < v (φ η)) (old : ℝ) :
    let f := gross P a b L T u 0 (φ ∘ l)
    let g := gross P a b L T u (φ η) (φ ∘ l)
    let Z := ⨆ n, zeroCost P a b u (φ η) n
    let Δ := (⨆ n, f n) - old
    let c := (⨆ n, g n) - old - Z
    Δ - geometric (W {a,b}) (v (u * φ η)) ≤ c ∧ c ≤ Δ := by
  intro f g Z Δ c
  have hpos : 0 < v (u * φ η) := by rw [map_mul]; exact mul_pos hu hη
  have hlt : v (u * φ η) < 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_right hu.le (hφ η)).trans_lt hs
  have hz (n : ℕ) : zeroCost P a b u (φ η) n ≤ geometric (W {a,b}) (v (u * φ η)) := by
    have h := diagonal_price P a b φ hφ hpos hlt 0 n
    rwa [P.val_eq_real _ (diagonal_ne _ _),WithBot.coe_le_coe,zero_add,pow_one] at h
  have hb : BddAbove (Set.range (zeroCost P a b u (φ η))) := by
    refine ⟨geometric (W {a,b}) (v (u * φ η)),?_⟩
    rintro _ ⟨n,rfl⟩
    exact hz n
  have hf : Tendsto f atTop (𝓝 (⨆ n, f n)) := by
    simpa only [map_zero] using (gross_limit P a b L T φ hφ hu hs 0 l hT).1
  have hg := (gross_limit P a b L T φ hφ hu hs η l hT).1
  have he : Z ≤ geometric (W {a,b}) (v (u * φ η)) := ciSup_le hz
  refine ⟨le_of_tendsto_of_tendsto' ((hf.sub_const old).sub_const _) ((hg.sub_const old).sub_const Z)
    (fun n => ?_),le_of_tendsto_of_tendsto' ((hg.sub_const old).sub_const Z) (hf.sub_const old) (fun n => ?_)⟩
  · exact (sub_le_sub le_rfl he).trans (sub_le_sub (sub_le_sub (by
      have h := project_raw P a b L T u (φ η) (φ ∘ l) n
      rwa [P.val_eq_real _ (column_ne T hT _ _ _ n),P.val_eq_real _ (column_ne T hT _ _ _ n),
        WithBot.coe_le_coe] at h) le_rfl) le_rfl)
  · exact (sub_le_sub le_rfl (le_ciSup hb n)).trans (raw_comparison P a b L T hT u (φ η) (φ ∘ l) n old).2

end FLT215.PowerShear

#print axioms FLT215.PowerShear.row_binomial
#print axioms FLT215.PowerShear.row_raw
#print axioms FLT215.PowerShear.combine_column
#print axioms FLT215.PowerShear.project_raw
#print axioms FLT215.PowerShear.corrected_le
#print axioms FLT215.PowerShear.raw_comparison
#print axioms FLT215.PowerShear.retained_comparison
