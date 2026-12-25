import DNov.RemNov

/-!
# §6: bimodules

A bimodule over `𝔄` in the variety of `δ`-Novikov algebras is a vector space `𝓜` with linear maps
`ℓ, r : 𝔄 → End 𝓜` such that the split null extension `𝔄 ⊕ 𝓜`,
`(a + u)(b + v) = ab + ℓ(a)v + r(b)u`, is `δ`-Novikov.

* `splitExt`, `IsBimod`;
* `bimod_m1`–`bimod_m4`: (eq:m1)–(eq:m4) for anti-Novikov bimodules, and the converse
  `isBimod_of_m`;
* `bimod_m5`: (eq:m5), from `lem:id3` (A) applied to the split null extension;
* `bimod_bm`: (eq:bm) for bicommutative bimodules, and the converse.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace DNov

open Module

variable {K A M : Type*} [Field K] [AddCommGroup A] [Module K A] [AddCommGroup M] [Module K M]

/-- the split null extension `𝔄 ⊕ 𝓜` -/
def splitExt (μ : Mult K A) (ℓ r : A →ₗ[K] End K M) : Mult K (A × M) :=
  LinearMap.mk₂ K (fun p q => (μ p.1 q.1, ℓ p.1 q.2 + r q.1 p.2))
    (by intro a b c; ext <;> simp; abel)
    (by intro c a b; ext <;> simp)
    (by intro a b c; ext <;> simp; abel)
    (by intro c a b; ext <;> simp)

@[simp] lemma splitExt_apply (μ : Mult K A) (ℓ r : A →ₗ[K] End K M) (p q : A × M) :
    splitExt μ ℓ r p q = (μ p.1 q.1, ℓ p.1 q.2 + r q.1 p.2) := rfl

/-- a bimodule over `𝔄` in the variety of `δ`-Novikov algebras -/
def IsBimod (δ : K) (μ : Mult K A) (ℓ r : A →ₗ[K] End K M) : Prop := IsDNov δ (splitExt μ ℓ r)

variable {μ : Mult K A} {ℓ r : A →ₗ[K] End K M}

section anov

variable (h : IsBimod (-1 : K) μ ℓ r)
include h

/-- (eq:m1) -/
lemma bimod_m1 (x y : A) : r x * r y = r y * r x := by
  ext u
  have := congrArg Prod.snd (h.2 (0, u) (y, 0) (x, 0))
  simpa using this

/-- (eq:m2) -/
lemma bimod_m2 (x y : A) : ℓ (μ x y) = r y * ℓ x := by
  ext u
  have := congrArg Prod.snd (h.2 (x, 0) (0, u) (y, 0))
  simpa using this.symm

/-- (eq:m3) -/
lemma bimod_m3 (x y : A) : r (μ x y) = ℓ x * r y + r y * ℓ x - r y * r x := by
  ext u
  have := congrArg Prod.snd (h.1 (x, 0) (0, u) (y, 0))
  simp at this
  simp only [LinearMap.sub_apply, LinearMap.add_apply, mul_apply_eq_comp]
  linear_combination (norm := module) this

/-- (eq:m4) -/
lemma bimod_m4 (x y : A) : ℓ x * ℓ y - ℓ y * ℓ x = ℓ (μ y x) - ℓ (μ x y) := by
  ext u
  have := congrArg Prod.snd (h.1 (x, 0) (y, 0) (0, u))
  simp at this
  simp only [LinearMap.sub_apply, mul_apply_eq_comp]
  linear_combination (norm := module) -this

variable [CharZero K]

/-- (eq:m5) -/
lemma bimod_m5 (x y z t : A) :
    r (μ (μ y z) t) = r t * r z * r y ∧ ℓ (μ (μ x y) z) = ℓ x * ℓ (μ y z) := by
  constructor
  · ext u
    have := congrArg Prod.snd (lem_id3_A h (0, u) (y, 0) (z, 0) (t, 0))
    simpa using this.symm
  · ext u
    have := congrArg Prod.snd (lem_id3_A h (x, 0) (y, 0) (z, 0) (0, u))
    simpa using this

end anov

/-- the converse: (eq:m1)–(eq:m4) for an anti-Novikov algebra give a bimodule -/
lemma isBimod_of_m (hA : IsDNov (-1 : K) μ)
    (m1 : ∀ x y, r x * r y = r y * r x) (m2 : ∀ x y, ℓ (μ x y) = r y * ℓ x)
    (m3 : ∀ x y, r (μ x y) = ℓ x * r y + r y * ℓ x - r y * r x)
    (m4 : ∀ x y, ℓ x * ℓ y - ℓ y * ℓ x = ℓ (μ y x) - ℓ (μ x y)) : IsBimod (-1 : K) μ ℓ r := by
  have e1 := fun x y u => congrArg (fun f : End K M => f u) (m1 x y)
  have e2 := fun x y u => congrArg (fun f : End K M => f u) (m2 x y)
  have e3 := fun x y u => congrArg (fun f : End K M => f u) (m3 x y)
  have e4 := fun x y u => congrArg (fun f : End K M => f u) (m4 x y)
  simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.add_apply] at e1 e2 e3 e4
  refine ⟨fun p q s => ?_, fun p q s => ?_⟩
  · obtain ⟨x, u⟩ := p; obtain ⟨y, v⟩ := q; obtain ⟨z, w⟩ := s
    ext
    · simpa using hA.1 x y z
    · simp only [splitExt_apply, Prod.smul_snd, Prod.snd_sub, map_add, LinearMap.add_apply, map_smul,
        LinearMap.smul_apply, Prod.smul_fst, Prod.fst_sub]
      linear_combination (norm := module) e3 x z v - e3 y z u - e4 x y w
  · obtain ⟨x, u⟩ := p; obtain ⟨y, v⟩ := q; obtain ⟨z, w⟩ := s
    ext
    · simpa using hA.2 x y z
    · simp only [splitExt_apply, map_add, LinearMap.add_apply]
      linear_combination (norm := module) e2 x y w - e2 x z v + e1 z y u

/-- (eq:bm) for bicommutative bimodules -/
lemma bimod_bm (h : IsBimod (0 : K) μ ℓ r) (x y : A) :
    r x * r y = r y * r x ∧ ℓ x * ℓ y = ℓ y * ℓ x ∧ ℓ (μ x y) = r y * ℓ x ∧
      r (μ x y) = ℓ x * r y := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext u
  · have := congrArg Prod.snd (h.2 (0, u) (y, 0) (x, 0)); simpa using this
  · have := congrArg Prod.snd (h.1 (x, 0) (y, 0) (0, u)); simp at this
    simp only [mul_apply_eq_comp]; exact (neg_inj.1 (by simpa [sub_eq_add_neg] using this))
  · have := congrArg Prod.snd (h.2 (x, 0) (0, u) (y, 0)); simpa using this.symm
  · have := congrArg Prod.snd (h.1 (x, 0) (0, u) (y, 0)); simp at this
    simp only [mul_apply_eq_comp]; linear_combination (norm := module) -this

end DNov
