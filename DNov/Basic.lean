import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/-!
# §1.1 of `02.S&SS_δ-Novikov.tex`: algebras, superalgebras, `δ`-Novikov algebras

Conventions. The paper works over `ℂ`; statements are proved over an arbitrary field `K` where the
proof allows. An algebra is a `K`-vector space `V` with a bilinear `μ : Mult K V`.

* `L μ x`, `R μ x` — left and right multiplications;
* `IsIdeal`, `IsSimple`, `rpow` (right powers `𝔄^{<i>}`), `IsRightNil`;
* `Grading` — a `ℤ₂`-grading `V = V₀ ⊕ V₁` compatible with `μ`; `IsGradedIdeal`, `IsSimpleSuper`;
* `IsDNov δ μ` — identities (eq:dnov), (eq:rc); `IsDNovSuper δ μ G` — (eq:sdnov), (eq:src);
* `rem_apl_A`, `rem_apl_A'`, `rem_apl_B` — Remark `rem:apl`;
* `lem_op` — Lemma `lem:op`.
-/

set_option linter.unusedSectionVars false

namespace DNov

open Module

abbrev Mult (K V : Type*) [Field K] [AddCommGroup V] [Module K V] := V →ₗ[K] V →ₗ[K] V

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- right multiplication `R_x y = y x` -/
def R (μ : Mult K V) (x : V) : Module.End K V := μ.flip x
/-- left multiplication `L_x y = x y` -/
def L (μ : Mult K V) (x : V) : Module.End K V := μ x

@[simp] lemma R_apply (μ : Mult K V) (x y : V) : R μ x y = μ y x := rfl
@[simp] lemma L_apply (μ : Mult K V) (x y : V) : L μ x y = μ x y := rfl

/-- an ideal: a subspace invariant under all `L_x`, `R_x` -/
def IsIdeal (μ : Mult K V) (I : Submodule K V) : Prop :=
  ∀ x y, y ∈ I → μ x y ∈ I ∧ μ y x ∈ I

/-- simple: `𝔄² ≠ 0` and no ideals except `0`, `𝔄` -/
def IsSimple (μ : Mult K V) : Prop :=
  μ ≠ 0 ∧ ∀ I : Submodule K V, IsIdeal μ I → I = ⊥ ∨ I = ⊤

/-- right powers: `𝔄^{<1>} = 𝔄`, `𝔄^{<i+1>} = 𝔄^{<i>} 𝔄` (indexed from `0`) -/
def rpow (μ : Mult K V) : ℕ → Submodule K V
  | 0 => ⊤
  | n + 1 => Submodule.span K {z | ∃ u ∈ rpow μ n, ∃ x, z = μ u x}

/-- right nilpotent -/
def IsRightNil (μ : Mult K V) : Prop := ∃ k, rpow μ k = ⊥

/-! ## Superalgebras -/

/-- a `ℤ₂`-grading of `(V, μ)` -/
structure Grading (μ : Mult K V) where
  part : ZMod 2 → Submodule K V
  compl : IsCompl (part 0) (part 1)
  mul_mem : ∀ i j x y, x ∈ part i → y ∈ part j → μ x y ∈ part (i + j)

/-- the sign `(-1)^{|x||y|}` -/
def sgn (i j : ZMod 2) : K := if i = 1 ∧ j = 1 then -1 else 1

lemma sgn_zero_left (j : ZMod 2) : sgn (K := K) 0 j = 1 := by simp [sgn]
lemma sgn_zero_right (i : ZMod 2) : sgn (K := K) i 0 = 1 := by simp [sgn]
lemma sgn_comm (i j : ZMod 2) : sgn (K := K) i j = sgn j i := by unfold sgn; simp only [and_comm]

/-- the trivial grading `𝔄 = 𝔄₀` -/
def Grading.trivial (μ : Mult K V) : Grading μ where
  part i := if i = 0 then ⊤ else ⊥
  compl := by simp [isCompl_top_bot]
  mul_mem i j x y hx hy := by
    by_cases hi : i = 0
    · by_cases hj : j = 0
      · subst hi hj; simp
      · simp only [hj, if_false, Submodule.mem_bot] at hy; simp [hy]
    · simp only [hi, if_false, Submodule.mem_bot] at hx; simp [hx]

/-- a graded ideal -/
def IsGradedIdeal {μ : Mult K V} (G : Grading μ) (I : Submodule K V) : Prop :=
  IsIdeal μ I ∧ I = I ⊓ G.part 0 ⊔ I ⊓ G.part 1

/-- simple superalgebra -/
def IsSimpleSuper {μ : Mult K V} (G : Grading μ) : Prop :=
  μ ≠ 0 ∧ ∀ I : Submodule K V, IsGradedIdeal G I → I = ⊥ ∨ I = ⊤

/-! ## `δ`-Novikov algebras and superalgebras -/

/-- (eq:dnov) and (eq:rc) -/
def IsDNov (δ : K) (μ : Mult K V) : Prop :=
  (∀ x y z, δ • μ (μ x y) z - μ x (μ y z) = δ • μ (μ y x) z - μ y (μ x z)) ∧
  (∀ x y z, μ (μ x y) z = μ (μ x z) y)

/-- (eq:sdnov) and (eq:src) for homogeneous elements -/
def IsDNovSuper (δ : K) {μ : Mult K V} (G : Grading μ) : Prop :=
  (∀ i j k x y z, x ∈ G.part i → y ∈ G.part j → z ∈ G.part k →
    δ • μ (μ x y) z - μ x (μ y z) = sgn (K := K) i j • (δ • μ (μ y x) z - μ y (μ x z))) ∧
  (∀ i j k x y z, x ∈ G.part i → y ∈ G.part j → z ∈ G.part k →
    μ (μ x y) z = sgn (K := K) j k • μ (μ x z) y)

lemma isDNovSuper_trivial_iff (δ : K) (μ : Mult K V) :
    IsDNovSuper δ (Grading.trivial μ) ↔ IsDNov δ μ := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun x y z => ?_, fun x y z => ?_⟩
    · simpa [sgn_zero_left] using h1 0 0 0 x y z (by simp [Grading.trivial])
        (by simp [Grading.trivial]) (by simp [Grading.trivial])
    · simpa [sgn_zero_left] using h2 0 0 0 x y z (by simp [Grading.trivial])
        (by simp [Grading.trivial]) (by simp [Grading.trivial])
  · rintro ⟨h1, h2⟩
    refine ⟨fun i j k x y z hx hy hz => ?_, fun i j k x y z hx hy hz => ?_⟩
    · by_cases hi : i = 0
      · by_cases hj : j = 0
        · subst hi hj; simpa [sgn] using h1 x y z
        · simp only [Grading.trivial, hj, if_false, Submodule.mem_bot] at hy; simp [hy]
      · simp only [Grading.trivial, hi, if_false, Submodule.mem_bot] at hx; simp [hx]
    · by_cases hj : j = 0
      · by_cases hk : k = 0
        · subst hj hk; simpa [sgn] using h2 x y z
        · simp only [Grading.trivial, hk, if_false, Submodule.mem_bot] at hz; simp [hz]
      · simp only [Grading.trivial, hj, if_false, Submodule.mem_bot] at hy; simp [hy]

/-- the anti-Novikov identity (eq:anov) for `δ = −1` -/
lemma anov_iff (μ : Mult K V) :
    IsDNov (-1 : K) μ ↔ (∀ x y z, μ (μ x y) z + μ x (μ y z) = μ (μ y x) z + μ y (μ x z)) ∧
      (∀ x y z, μ (μ x y) z = μ (μ x z) y) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun x y z => ?_, h2⟩
    have := h1 x y z
    simp only [neg_smul, one_smul] at this
    linear_combination (norm := module) -this
  · rintro ⟨h1, h2⟩
    refine ⟨fun x y z => ?_, h2⟩
    have := h1 x y z
    simp only [neg_smul, one_smul]
    linear_combination (norm := module) -this

/-! ## Remark `rem:apl` -/

/-- every commutative associative algebra is `δ`-Novikov for every `δ` -/
theorem rem_apl_A (δ : K) {μ : Mult K V} (hc : ∀ x y, μ x y = μ y x)
    (ha : ∀ x y z, μ (μ x y) z = μ x (μ y z)) : IsDNov δ μ := by
  refine ⟨fun x y z => ?_, fun x y z => ?_⟩
  · have e : μ x (μ y z) = μ y (μ x z) := by rw [← ha, hc x y, ha]
    rw [hc x y, e]
  · rw [ha, hc y z, ← ha]

/-- every commutative `δ`-Novikov algebra is associative -/
theorem rem_apl_A' {δ : K} {μ : Mult K V} (h : IsDNov δ μ) (hc : ∀ x y, μ x y = μ y x) :
    ∀ x y z, μ (μ x y) z = μ x (μ y z) := by
  intro x y z
  rw [hc x (μ y z), h.2 y z x, hc y x]

/-- anti-pre-Lie identities -/
def IsAntiPreLie (μ : Mult K V) : Prop :=
  (∀ x y z, μ x (μ y z) - μ y (μ x z) = μ (μ y x - μ x y) z) ∧
  (∀ x y z, μ (μ x y - μ y x) z + μ (μ y z - μ z y) x + μ (μ z x - μ x z) y = 0)

/-- anti-Novikov algebras are exactly the right-commutative anti-pre-Lie algebras -/
theorem rem_apl_B (μ : Mult K V) :
    IsDNov (-1 : K) μ ↔ IsAntiPreLie μ ∧ ∀ x y z, μ (μ x y) z = μ (μ x z) y := by
  rw [anov_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun x y z => ?_, fun x y z => ?_⟩, h2⟩
    · simp only [map_sub, LinearMap.sub_apply]; linear_combination (norm := module) h1 x y z
    · simp only [map_sub, LinearMap.sub_apply]
      linear_combination (norm := module) h2 x y z + h2 y z x + h2 z x y
  · rintro ⟨⟨h1, -⟩, h2⟩
    refine ⟨fun x y z => ?_, h2⟩
    have := h1 x y z
    simp only [map_sub, LinearMap.sub_apply] at this
    linear_combination (norm := module) this

/-! ## Lemma `lem:op` -/

/-- Lemma `lem:op`: the operator form of the identities -/
theorem lem_op {δ : K} {μ : Mult K V} (h : IsDNov δ μ) (x y z : V) :
    R μ y * R μ z = R μ z * R μ y ∧
    L μ y * R μ z - δ • (R μ z * L μ y) = R μ (μ y z) - δ • (R μ z * R μ y) ∧
    L μ (μ x y) = R μ y * L μ x ∧
    L μ x * L μ y - L μ y * L μ x = δ • L μ (μ x y - μ y x) ∧
    δ • L μ (μ x y - μ y x) = δ • (R μ y * L μ x - R μ x * L μ y) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext t; simp [Module.End.mul_apply, h2]
  · ext t
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply, R_apply, L_apply]
    linear_combination (norm := module) h1 t y z
  · ext t; simp [Module.End.mul_apply, h2]
  · ext t
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply, L_apply, map_sub]
    linear_combination (norm := module) -(h1 x y t)
  · ext t; simp [Module.End.mul_apply, map_sub, h2]

end DNov

namespace DNov

variable {K : Type*} [Field K]

/-- an isomorphism of algebras `(V, μ) ≅ (W, ν)` -/
structure MIso {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (μ : Mult K V) (ν : Mult K W) where
  e : V ≃ₗ[K] W
  map_mul : ∀ x y, e (μ x y) = ν (e x) (e y)

/-- `(V, μ) ≅ (W, ν)` -/
def Isom {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (μ : Mult K V) (ν : Mult K W) : Prop := Nonempty (MIso μ ν)

/-- derivations -/
def IsDer {V : Type*} [AddCommGroup V] [Module K V] (μ : Mult K V) (D : Module.End K V) : Prop :=
  ∀ x y, D (μ x y) = μ (D x) y + μ x (D y)

end DNov
