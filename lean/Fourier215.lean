import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! Finite algebra of Section 13, Lemma `en:samp-projection`.
The forward sum runs over the units, the inverse sum over all M indices.
Each slot of a tensor power uses the same substitution. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.Fourier
open scoped Classical

variable {K : Type*} [Field K] {M : ℕ} {ζ : K} {X : Type*}

private theorem root_sum {z : K} (hz : z ^ M = 1) :
    (∑ j ∈ Finset.range M, z ^ j) = if z = 1 then (M : K) else 0 := by
  by_cases h : z = 1
  · rw [if_pos h, h, one_geom_sum]
  · rw [if_neg h, geom_sum_eq h, hz, sub_self, zero_div]

def phase (ζ : K) (h : (ZMod M)ˣ) : K := ζ ^ (h : ZMod M).val

theorem phase_one (hζ : IsPrimitiveRoot ζ M) : phase ζ (1 : (ZMod M)ˣ) = ζ := by
  rw [phase, Units.val_one, ZMod.val_one_eq_one_mod, hζ.eq_orderOf, pow_mod_orderOf, pow_one]

theorem phase_pow (hζ : IsPrimitiveRoot ζ M) (h : (ZMod M)ˣ) : phase ζ h ^ M = 1 := by
  rw [phase, pow_right_comm, hζ.pow_eq_one, one_pow]

section Inversion
variable [NeZero M]

theorem phase_injective (hζ : IsPrimitiveRoot ζ M) :
    Function.Injective (phase (M := M) ζ) := by
  intro a b hab
  exact Units.ext (ZMod.val_injective M (hζ.pow_inj (ZMod.val_lt (a : ZMod M))
    (ZMod.val_lt (b : ZMod M)) hab))

theorem orthogonality (hζ : IsPrimitiveRoot ζ M) (a b : (ZMod M)ˣ) :
    (∑ j ∈ Finset.range M, (phase ζ a)⁻¹ ^ j * phase ζ b ^ j) =
      if a = b then (M : K) else 0 := by
  have ha : phase ζ a ≠ 0 := pow_ne_zero (a : ZMod M).val (hζ.ne_zero (NeZero.ne M))
  have hr : ((phase ζ a)⁻¹ * phase ζ b) ^ M = 1 := by
    rw [mul_pow, inv_pow, phase_pow hζ, phase_pow hζ, inv_one, one_mul]
  simp only [← mul_pow, root_sum hr, inv_mul_eq_one₀ ha, (phase_injective hζ).eq_iff]

/-- One scalar coordinate of the positive-sign Fourier projection. -/
def project (ζ : K) (f : (ZMod M)ˣ → K) (j : ℕ) : K :=
  ∑ h : (ZMod M)ˣ, phase ζ h ^ j * f h

theorem inverse_sum (hζ : IsPrimitiveRoot ζ M) (f : (ZMod M)ˣ → K) (a : (ZMod M)ˣ) :
    (∑ j ∈ Finset.range M, (phase ζ a)⁻¹ ^ j * project ζ f j) = (M : K) * f a := by
  simp only [project, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, orthogonality hζ, ite_mul, zero_mul, Fintype.sum_ite_eq]

theorem inverse (hζ : IsPrimitiveRoot ζ M) (f : (ZMod M)ˣ → K) (a : (ZMod M)ˣ) :
    f a = (M : K)⁻¹ * ∑ j ∈ Finset.range M, (phase ζ a)⁻¹ ^ j * project ζ f j := by
  haveI : NeZero (M : K) := hζ.neZero'
  rw [inverse_sum hζ, inv_mul_cancel_left₀ (NeZero.ne (M : K))]

/-- `A h` is the entire substituted table. The argument `x` retains all N labels. -/
def tensorProjection (ζ : K) (A : (ZMod M)ˣ → X → K) (N j : ℕ) (x : Fin N → X) : K :=
  project ζ (fun h => ∏ i, A h (x i)) j

theorem tensorProjection_eq (ζ : K) (A : (ZMod M)ˣ → X → K) (N j : ℕ) (x : Fin N → X) :
    tensorProjection ζ A N j x =
      ∑ h : (ZMod M)ˣ, ζ ^ ((h : ZMod M).val * j) * ∏ i, A h (x i) := by
  simp only [tensorProjection, project, phase, pow_mul]

theorem inverse_tensor (hζ : IsPrimitiveRoot ζ M) (A : (ZMod M)ˣ → X → K)
    (N : ℕ) (x : Fin N → X) :
    (∏ i, A 1 (x i)) = (M : K)⁻¹ *
      ∑ j ∈ Finset.range M, ζ⁻¹ ^ j * tensorProjection ζ A N j x := by
  simpa only [phase_one hζ, tensorProjection] using
    inverse hζ (fun h => ∏ i, A h (x i)) 1

/-- Whole-table forms for the finite sum rule. The product functions are `Tensor.tpow`
by definition, without requiring the price modules in this file. -/
theorem projection_table (ζ : K) (A : (ZMod M)ˣ → X → K) (N j : ℕ) :
    tensorProjection ζ A N j =
      ∑ h : (ZMod M)ˣ, ζ ^ ((h : ZMod M).val * j) • (fun x : Fin N → X => ∏ i, A h (x i)) := by
  funext x
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using tensorProjection_eq ζ A N j x

theorem inverse_table (hζ : IsPrimitiveRoot ζ M) (A : (ZMod M)ˣ → X → K) (N : ℕ) :
    (fun x : Fin N → X => ∏ i, A 1 (x i)) =
      (M : K)⁻¹ • ∑ j ∈ Finset.range M, ζ⁻¹ ^ j • tensorProjection ζ A N j := by
  funext x
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using inverse_tensor hζ A N x

theorem exists_nonzero_projection (hζ : IsPrimitiveRoot ζ M) (A : (ZMod M)ˣ → X → K)
    (hA : A 1 ≠ 0) (N : ℕ) : ∃ j ∈ Finset.range M, tensorProjection ζ A N j ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hA
  change A 1 x ≠ 0 at hx
  by_contra hn
  have hz (j : ℕ) (hj : j ∈ Finset.range M) : tensorProjection ζ A N j = 0 := by
    by_contra h
    exact hn ⟨j, hj, h⟩
  have h := inverse_tensor hζ A N (fun _ => x)
  have hs : (∑ j ∈ Finset.range M, ζ⁻¹ ^ j * tensorProjection ζ A N j (fun _ => x)) = 0 := by
    exact Finset.sum_eq_zero fun j hj => by rw [hz j hj, Pi.zero_apply, mul_zero]
  rw [hs, mul_zero] at h
  exact (pow_ne_zero N hx) (by simpa using h)

end Inversion

/-! Group the power sum over all roots by exact order. -/

theorem all_power_sum [NeZero M] (hζ : IsPrimitiveRoot ζ M) (k : ℕ) :
    (∑ z ∈ Polynomial.nthRootsFinset M (1 : K), z ^ k) =
      if M ∣ k then (M : K) else 0 := by
  have hp (i : ℕ) : (ζ ^ i) ^ M = 1 := by
    rw [pow_right_comm, hζ.pow_eq_one, one_pow]
  calc
    _ = ∑ i ∈ Finset.range M, (ζ ^ k) ^ i := by
      symm
      refine Finset.sum_bij (fun i _ => ζ ^ i) ?_ ?_ ?_ ?_
      · intro i _
        exact (Polynomial.mem_nthRootsFinset (NeZero.pos M) 1).mpr (hp i)
      · intro i hi j hj he
        exact hζ.pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) he
      · intro z hz
        obtain ⟨i, hi, he⟩ := hζ.eq_pow_of_pow_eq_one
          ((Polynomial.mem_nthRootsFinset (NeZero.pos M) 1).mp hz)
        exact ⟨i, Finset.mem_range.mpr hi, he⟩
      · intro i _
        exact pow_right_comm ζ k i
    _ = _ := by simp only [root_sum (hp k), hζ.pow_eq_one_iff_dvd]

/-- The empty primitive-root set is allowed, including at order zero. -/
theorem primitive_power_sum_mem (S : Subring K) (n k : ℕ) :
    (∑ z ∈ primitiveRoots n K, z ^ k) ∈ S := by
  induction n using Nat.strong_induction_on with | _ n ih
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [primitiveRoots_zero, Finset.sum_empty]
    exact S.zero_mem
  haveI : NeZero n := ⟨hn.ne'⟩
  rcases (primitiveRoots n K).eq_empty_or_nonempty with he | ⟨ξ, hξ⟩
  · rw [he, Finset.sum_empty]
    exact S.zero_mem
  have hall : (∑ z ∈ Polynomial.nthRootsFinset n (1 : K), z ^ k) ∈ S := by
    rw [all_power_sum ((mem_primitiveRoots hn).mp hξ)]
    split
    · exact natCast_mem S n
    · exact S.zero_mem
  have hd : (n.divisors : Set ℕ).PairwiseDisjoint (fun d => primitiveRoots d K) :=
    fun _ _ _ _ hne => IsPrimitiveRoot.disjoint hne
  rw [IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots, Finset.sum_biUnion hd,
    ← Nat.cons_self_properDivisors hn.ne', Finset.sum_cons] at hall
  have hsmall : (∑ d ∈ n.properDivisors, ∑ z ∈ primitiveRoots d K, z ^ k) ∈ S :=
    S.sum_mem fun d hd' => ih d (Nat.mem_properDivisors.mp hd').2
  simpa only [add_sub_cancel_right] using S.sub_mem hall hsmall

section Ramanujan
variable [NeZero M]

/-- Each primitive root occurs once, even for composite M. -/
theorem ramanujan_eq_primitive (hζ : IsPrimitiveRoot ζ M) (k : ℕ) :
    (∑ h : (ZMod M)ˣ, phase ζ h ^ k) = ∑ z ∈ primitiveRoots M K, z ^ k := by
  refine Finset.sum_bij (fun h _ => phase ζ h) ?_ ?_ ?_ ?_
  · intro h _
    exact (mem_primitiveRoots (NeZero.pos M)).mpr
      (hζ.pow_of_coprime _ (ZMod.val_coe_unit_coprime h))
  · intro a _ b _ he
    exact phase_injective hζ he
  · intro z hz
    obtain ⟨i, hi, hc, he⟩ := hζ.isPrimitiveRoot_iff.mp
      ((mem_primitiveRoots (NeZero.pos M)).mp hz)
    refine ⟨ZMod.unitOfCoprime i hc, Finset.mem_univ _, ?_⟩
    rw [phase, ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt hi, he]
  · intro h _
    rfl

theorem ramanujan_mem (hζ : IsPrimitiveRoot ζ M) (S : Subring K) (k : ℕ) :
    (∑ h : (ZMod M)ˣ, phase ζ h ^ k) ∈ S := by
  rw [ramanujan_eq_primitive hζ]
  exact primitive_power_sum_mem S M k

theorem ramanujan_int (hζ : IsPrimitiveRoot ζ M) (k : ℕ) :
    ∃ a : ℤ, (a : K) = ∑ h : (ZMod M)ˣ, ζ ^ ((h : ZMod M).val * k) := by
  simp only [pow_mul]
  exact Subring.mem_bot.mp (ramanujan_mem hζ ⊥ k)

end Ramanujan

section Alphabet
variable [NeZero M] {m : ℕ} {I : Type*}

/-- `none` is the extra letter. The ordinary root 1 is a separate letter. -/
abbrev Slot (K : Type*) [Field K] (m : ℕ) := Option ↥(Polynomial.nthRootsFinset m (1 : K))

def slotValue : Slot K m → K
  | none => 1
  | some z => z.val

private theorem root_at_multiple {z : K} (hm : m ∣ M) (hz : z ^ m = 1) : z ^ M = 1 := by
  obtain ⟨l, hl⟩ := hm
  rw [hl, pow_mul, hz, one_pow]

private def rootPower (hm : 0 < m) (a : ℕ) (z : ↥(Polynomial.nthRootsFinset m (1 : K))) :
    ↥(Polynomial.nthRootsFinset m (1 : K)) :=
  ⟨z.val ^ a, (Polynomial.mem_nthRootsFinset hm (1 : K)).mpr (by
    rw [pow_right_comm, (Polynomial.mem_nthRootsFinset hm (1 : K)).mp z.property, one_pow])⟩

private theorem rootPower_cancel (hm : m ∣ M) (hp : 0 < m) (h : (ZMod M)ˣ)
    (z : ↥(Polynomial.nthRootsFinset m (1 : K))) :
    rootPower hp h.inv.val (rootPower hp h.val.val z) = z := by
  have he : h.val.val * h.inv.val ≡ 1 [MOD M] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ M).mp
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, Nat.cast_one]
    exact h.val_inv
  have hz := root_at_multiple hm ((Polynomial.mem_nthRootsFinset hp (1 : K)).mp z.property)
  apply Subtype.ext
  change (z.val ^ h.val.val) ^ h.inv.val = z.val
  rw [← pow_mul, pow_eq_pow_of_modEq he hz, pow_one]

def slotPerm (hm : m ∣ M) (h : (ZMod M)ˣ) : Equiv.Perm (Slot K m) :=
  let hp := Nat.pos_of_dvd_of_pos hm (NeZero.pos M)
  Equiv.optionCongr {
    toFun := rootPower hp h.val.val
    invFun := rootPower hp h.inv.val
    left_inv := rootPower_cancel hm hp h
    right_inv := rootPower_cancel hm hp h⁻¹ }

theorem slotValue_perm (hm : m ∣ M) (h : (ZMod M)ˣ) (w : Slot K m) :
    slotValue (slotPerm hm h w) = slotValue w ^ (h : ZMod M).val := by
  cases w with
  | none => exact (one_pow _).symm
  | some z => rfl

variable {orders : I → ℕ}

def wordPerm (hm : ∀ i, orders i ∣ M) (h : (ZMod M)ˣ) :
    Equiv.Perm (∀ i, Slot K (orders i)) :=
  Equiv.piCongrRight fun i => slotPerm (K := K) (hm i) h

variable [Fintype I]

def wordValue (w : ∀ i, Slot K (orders i)) : K := ∏ i, slotValue (w i)

theorem wordValue_perm (hm : ∀ i, orders i ∣ M) (h : (ZMod M)ˣ)
    (w : ∀ i, Slot K (orders i)) :
    wordValue (wordPerm hm h w) = wordValue w ^ (h : ZMod M).val := by
  unfold wordValue
  rw [← Finset.prod_pow]
  exact Finset.prod_congr rfl fun i _ => slotValue_perm (hm i) h (w i)

/-- The exponent depends on the word, and is chosen before the unit h. -/
theorem word_expansion (hζ : IsPrimitiveRoot ζ M) (hm : ∀ i, orders i ∣ M)
    (w : ∀ i, Slot K (orders i)) :
    ∃ a < M, ζ ^ a = wordValue w ∧ ∀ h : (ZMod M)ˣ,
      wordValue (wordPerm hm h w) = phase ζ h ^ a := by
  have hw : wordValue w ^ M = 1 := by
    rw [wordValue, ← Finset.prod_pow]
    refine Finset.prod_eq_one fun i _ => root_at_multiple (hm i) ?_
    cases w i with
    | none => exact one_pow _
    | some z => exact (Polynomial.mem_nthRootsFinset
        (Nat.pos_of_dvd_of_pos (hm i) (NeZero.pos M)) (1 : K)).mp z.property
  obtain ⟨a, ha, he⟩ := hζ.eq_pow_of_pow_eq_one hw
  refine ⟨a, ha, he, fun h => ?_⟩
  rw [wordValue_perm, phase, pow_right_comm, he]

end Alphabet

section Expansion
variable [NeZero M] {R σ : Type*} [CommRing R]

/-- The single formal variable records the exponent of the chosen root.
The coefficient map `φ` stays fixed for every unit, including when 4 divides M. -/
theorem project_eval_eq (ζ : K) (φ : R →+* K) (P : Polynomial R) (j : ℕ) :
    project ζ (fun h : (ZMod M)ˣ => P.eval₂ φ (phase ζ h)) j =
      ∑ k ∈ P.support, φ (P.coeff k) * ∑ h : (ZMod M)ˣ, phase ζ h ^ (j + k) := by
  simp only [project, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun h _ => ?_
  rw [mul_left_comm, pow_add]

theorem project_eval_mem (hζ : IsPrimitiveRoot ζ M) (φ : R →+* K) (P : Polynomial R) (j : ℕ) :
    project ζ (fun h : (ZMod M)ˣ => P.eval₂ φ (phase ζ h)) j ∈ φ.range := by
  rw [project_eval_eq]
  exact φ.range.sum_mem fun k _ =>
    φ.range.mul_mem (φ.mem_range_self (P.coeff k)) (ramanujan_mem hζ φ.range (j + k))

/-- A common expansion in the root variable suffices for every tensor power. -/
theorem tensorProjection_mem (hζ : IsPrimitiveRoot ζ M) (φ : R →+* K)
    (A : (ZMod M)ˣ → X → K) (P : X → Polynomial R)
    (hP : ∀ h x, A h x = (P x).eval₂ φ (phase ζ h)) (N j : ℕ) (x : Fin N → X) :
    tensorProjection ζ A N j x ∈ φ.range := by
  simpa only [tensorProjection, hP, Polynomial.eval₂_finsetProd] using
    project_eval_mem hζ φ (∏ i, P (x i)) j

/-- First substitute into the root variable, then extract `[Z^d] F^{⊗ k}`.
The variables indexed by `σ` are independent of the root variable. -/
def substitutedCoeff (φ : R →+* K) (ζ : K) (F : X → MvPolynomial σ (Polynomial R))
    (d : σ →₀ ℕ) (k : ℕ) (h : (ZMod M)ˣ) (x : Fin k → X) : K :=
  (∏ i, MvPolynomial.map (Polynomial.eval₂RingHom φ (phase ζ h)) (F (x i))).coeff d

theorem substitutedCoeff_eq (φ : R →+* K) (ζ : K) (F : X → MvPolynomial σ (Polynomial R))
    (d : σ →₀ ℕ) (k : ℕ) (h : (ZMod M)ˣ) (x : Fin k → X) :
    substitutedCoeff φ ζ F d k h x = ((∏ i, F (x i)).coeff d).eval₂ φ (phase ζ h) := by
  simp only [substitutedCoeff, ← map_prod, MvPolynomial.coeff_map, Polynomial.coe_eval₂RingHom]

/-- A permutation of the original labels acts in every factor of every column. -/
theorem substitutedCoeff_perm (hζ : IsPrimitiveRoot ζ M) (φ : R →+* K)
    (F : X → MvPolynomial σ (Polynomial R)) (e : (ZMod M)ˣ → Equiv.Perm X)
    (he : ∀ h x, MvPolynomial.map (Polynomial.eval₂RingHom φ (phase ζ h)) (F x) =
      MvPolynomial.map (Polynomial.eval₂RingHom φ ζ) (F (e h x)))
    (d : σ →₀ ℕ) (k : ℕ) (h : (ZMod M)ˣ) (x : Fin k → X) :
    substitutedCoeff φ ζ F d k h x = substitutedCoeff (M := M) φ ζ F d k 1
      ((Equiv.refl (Fin k)).arrowCongr (e h) x) := by
  change _ = substitutedCoeff (M := M) φ ζ F d k 1 (fun i => e h (x i))
  simp only [substitutedCoeff, phase_one hζ, he h]

theorem coeff_projection_mem (hζ : IsPrimitiveRoot ζ M) (φ : R →+* K)
    (F : X → MvPolynomial σ (Polynomial R)) (d : σ →₀ ℕ) (k N j : ℕ)
    (x : Fin N → Fin k → X) :
    tensorProjection ζ (substitutedCoeff (M := M) φ ζ F d k) N j x ∈ φ.range := by
  exact tensorProjection_mem hζ φ _ (fun y : Fin k → X => (∏ i, F (y i)).coeff d)
    (substitutedCoeff_eq φ ζ F d k) N j x

/-- The projected entries are actual Gaussian integers in the given complex embedding. -/
theorem gaussian_projection {ξ : ℂ} (hξ : IsPrimitiveRoot ξ M)
    (F : X → MvPolynomial σ (Polynomial GaussianInt)) (d : σ →₀ ℕ) (k N j : ℕ)
    (x : Fin N → Fin k → X) :
    ∃ g : GaussianInt, GaussianInt.toComplex g = tensorProjection ξ
      (substitutedCoeff (M := M) GaussianInt.toComplex ξ F d k) N j x :=
  RingHom.mem_range.mp (coeff_projection_mem hξ GaussianInt.toComplex F d k N j x)

/-- The same Gaussian tables give the forward formula and recover the original power. -/
theorem gaussian_inverse {ξ : ℂ} (hξ : IsPrimitiveRoot ξ M)
    (F : X → MvPolynomial σ (Polynomial GaussianInt)) (d : σ →₀ ℕ) (k N : ℕ) :
    ∃ B : ℕ → (Fin N → Fin k → X) → GaussianInt,
      (∀ j x, GaussianInt.toComplex (B j x) = tensorProjection ξ
        (substitutedCoeff (M := M) GaussianInt.toComplex ξ F d k) N j x) ∧
      ∀ x : Fin N → Fin k → X,
        (∏ i, ((∏ l, F (x i l)).coeff d).eval₂ GaussianInt.toComplex ξ) =
          (M : ℂ)⁻¹ * ∑ j ∈ Finset.range M, ξ⁻¹ ^ j * GaussianInt.toComplex (B j x) := by
  let A := substitutedCoeff (M := M) GaussianInt.toComplex ξ F d k
  let B := fun j x => (gaussian_projection hξ F d k N j x).choose
  have hB (j : ℕ) (x : Fin N → Fin k → X) :
      GaussianInt.toComplex (B j x) = tensorProjection ξ A N j x :=
    (gaussian_projection hξ F d k N j x).choose_spec
  refine ⟨B, hB, ?_⟩
  intro x
  simp only [hB]
  simpa only [A, substitutedCoeff_eq, phase_one hξ] using inverse_tensor hξ A N x

end Expansion

section Magnitude
variable [NeZero M] {ξ : ℂ}

theorem project_norm_sq (hξ : IsPrimitiveRoot ξ M) (f : (ZMod M)ˣ → ℂ) (j : ℕ) :
    ‖project ξ f j‖ ^ 2 ≤ (Fintype.card (ZMod M)ˣ : ℝ) * ∑ h, ‖f h‖ ^ 2 := by
  have hn (h : (ZMod M)ˣ) : ‖phase ξ h‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg (phase ξ h)) zero_le_one (NeZero.ne M)).mp
    rw [← Complex.norm_pow, phase_pow hξ, one_pow]
    simpa only [Nat.cast_one] using Complex.norm_natCast 1
  have ht : ‖project ξ f j‖ ≤ ∑ h, ‖f h‖ := by
    simpa only [project, Complex.norm_mul, Complex.norm_pow, hn, one_pow, one_mul] using
      norm_sum_le Finset.univ (fun h : (ZMod M)ˣ => phase ξ h ^ j * f h)
  refine (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans ?_
  simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : (ZMod M)ˣ => (1 : ℝ)) (fun h => ‖f h‖)

variable [Fintype X]

theorem tensor_sq_sum (T : X → ℂ) (N : ℕ) :
    (∑ x : Fin N → X, ‖∏ i, T (x i)‖ ^ 2) = (∑ x, ‖T x‖ ^ 2) ^ N := by
  rw [Fintype.sum_pow (fun x => ‖T x‖ ^ 2) N]
  simp only [Complex.norm_prod, Finset.prod_pow]

/-- Euclidean norm on the whole table, with repeated values counted by their labels. -/
theorem tensorProjection_l2_le (hξ : IsPrimitiveRoot ξ M) (A : (ZMod M)ˣ → X → ℂ)
    (e : (ZMod M)ˣ → Equiv.Perm X) (he : ∀ h x, A h x = A 1 (e h x)) (N j : ℕ) :
    Real.sqrt (∑ x, ‖tensorProjection ξ A N j x‖ ^ 2) ≤
      (M : ℝ) * (Real.sqrt (∑ x, ‖A 1 x‖ ^ 2)) ^ N := by
  let c : ℝ := Fintype.card (ZMod M)ˣ
  let s : ℝ := ∑ x, ‖A 1 x‖ ^ 2
  have hs : 0 ≤ s := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hc : c ≤ (M : ℝ) := by
    dsimp only [c]
    rw [ZMod.card_units_eq_totient]
    exact Nat.cast_le.mpr (Nat.totient_le M)
  have hsum (h : (ZMod M)ˣ) : (∑ x : Fin N → X, ‖∏ i, A h (x i)‖ ^ 2) = s ^ N := by
    rw [tensor_sq_sum]
    have hh : (∑ x, ‖A h x‖ ^ 2) = s := by
      simp only [he h]
      exact Equiv.sum_comp (e h) (fun x => ‖A 1 x‖ ^ 2)
    rw [hh]
  apply (Real.sqrt_le_left (mul_nonneg (Nat.cast_nonneg M)
    (pow_nonneg (Real.sqrt_nonneg s) N))).mpr
  rw [mul_pow, pow_right_comm (Real.sqrt s) N 2, Real.sq_sqrt hs]
  calc
    _ ≤ ∑ x : Fin N → X, c * ∑ h : (ZMod M)ˣ, ‖∏ i, A h (x i)‖ ^ 2 :=
      Finset.sum_le_sum fun x _ => project_norm_sq hξ (fun h => ∏ i, A h (x i)) j
    _ = c ^ 2 * s ^ N := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp only [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change c * (c * s ^ N) = c ^ 2 * s ^ N
      rw [sq, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2)
      (pow_nonneg hs N)

end Magnitude

end FLT215.Fourier

#print axioms FLT215.Fourier.phase_one
#print axioms FLT215.Fourier.phase_pow
#print axioms FLT215.Fourier.phase_injective
#print axioms FLT215.Fourier.orthogonality
#print axioms FLT215.Fourier.inverse_sum
#print axioms FLT215.Fourier.inverse
#print axioms FLT215.Fourier.tensorProjection_eq
#print axioms FLT215.Fourier.inverse_tensor
#print axioms FLT215.Fourier.projection_table
#print axioms FLT215.Fourier.inverse_table
#print axioms FLT215.Fourier.exists_nonzero_projection
#print axioms FLT215.Fourier.all_power_sum
#print axioms FLT215.Fourier.primitive_power_sum_mem
#print axioms FLT215.Fourier.ramanujan_eq_primitive
#print axioms FLT215.Fourier.ramanujan_mem
#print axioms FLT215.Fourier.ramanujan_int
#print axioms FLT215.Fourier.slotValue_perm
#print axioms FLT215.Fourier.wordValue_perm
#print axioms FLT215.Fourier.word_expansion
#print axioms FLT215.Fourier.project_eval_eq
#print axioms FLT215.Fourier.project_eval_mem
#print axioms FLT215.Fourier.tensorProjection_mem
#print axioms FLT215.Fourier.substitutedCoeff_eq
#print axioms FLT215.Fourier.substitutedCoeff_perm
#print axioms FLT215.Fourier.coeff_projection_mem
#print axioms FLT215.Fourier.gaussian_projection
#print axioms FLT215.Fourier.gaussian_inverse
#print axioms FLT215.Fourier.project_norm_sq
#print axioms FLT215.Fourier.tensor_sq_sum
#print axioms FLT215.Fourier.tensorProjection_l2_le
