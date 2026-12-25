import DNov.ThmD

/-!
# Remark `rem:copies` (B): the three-dimensional algebras `𝐍₁₂`, `𝐍₁₃` of [akl25]
-/

set_option linter.unusedSectionVars false

namespace DNov

open Module

variable {K : Type*} [Field K]

/-- the direct product of two algebras -/
def prodMult {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (μ : Mult K V) (ν : Mult K W) : Mult K (V × W) :=
  LinearMap.mk₂ K (fun x y => (μ x.1 y.1, ν x.2 y.2))
    (by intros; ext <;> simp) (by intros; ext <;> simp) (by intros; ext <;> simp)
    (by intros; ext <;> simp)

/-- the one-dimensional algebra with zero multiplication -/
def zeroMult : Mult K K := 0

/-- `𝐍₁₂` of [akl25]: `e₁e₂ = 2e₂`, `e₂e₂ = e₁` -/
def N12a : Mult K (K × K × K) :=
  LinearMap.mk₂ K (fun a b => (a.2.1 * b.2.1, 2 * a.1 * b.2.1, 0))
    (by intros; ext <;> simp <;> ring) (by intros; ext <;> simp <;> ring)
    (by intros; ext <;> simp <;> ring) (by intros; ext <;> simp <;> ring)

/-- `𝐍₁₃` of [akl25]: moreover `e₃e₃ = e₃` -/
def N13a : Mult K (K × K × K) :=
  LinearMap.mk₂ K (fun a b => (a.2.1 * b.2.1, 2 * a.1 * b.2.1, a.2.2 * b.2.2))
    (by intros; ext <;> simp <;> ring) (by intros; ext <;> simp <;> ring)
    (by intros; ext <;> simp <;> ring) (by intros; ext <;> simp <;> ring)

variable {s : K} (hs : s ^ 2 = 2) (hs0 : s ≠ 0) (h2 : (2 : K) ≠ 0)

include hs0 h2 in
/-- `(α,β,c) ↦ α f₁ + β f₂ + c e₃` with `f₁ = e₁/2`, `f₂ = e₂/√2` -/
def copiesMap : ((K × K) × K) ≃ₗ[K] (K × K × K) :=
  LinearEquiv.ofLinearMap
    { toFun := fun x => (x.1.1 / 2, x.1.2 / s, x.2)
      map_add' := by intros; ext <;> simp <;> ring
      map_smul' := by intros; ext <;> simp <;> ring }
    { toFun := fun a => ((2 * a.1, s * a.2.1), a.2.2)
      map_add' := by intros; ext <;> simp <;> ring
      map_smul' := by intros; ext <;> simp <;> ring }
    (by ext <;> simp [hs0, h2] <;> try field_simp) (by ext <;> simp [hs0, h2] <;> try field_simp)

include hs hs0 h2 in
/-- `rem:copies` (B): `𝐍₁₂ ≅ 𝐍(K,1) ⊕ (zero algebra) ≅ 𝐒₂ ⊕ K₀` -/
theorem rem_copies_B12 : Isom (N12a (K := K)) (prodMult (NF (K := K) K 1) (zeroMult (K := K))) :=
  ⟨⟨(copiesMap hs0 h2).symm, fun x y => by
    apply (copiesMap hs0 h2).injective
    rw [LinearEquiv.apply_symm_apply]
    obtain ⟨a1, a2, a3⟩ := x; obtain ⟨b1, b2, b3⟩ := y
    simp only [copiesMap, LinearMap.coe_mk, AddHom.coe_mk, prodMult, LinearMap.mk₂_apply, NF_apply, zeroMult,
      LinearMap.zero_apply, N12a]
    ext <;> simp <;> field_simp <;> linear_combination (-(a2 * b2)) * hs⟩⟩

include hs hs0 h2 in
/-- `rem:copies` (B): `𝐍₁₃ ≅ 𝐍(K,1) ⊕ K ≅ 𝐒₂ ⊕ ℂ` -/
theorem rem_copies_B13 : Isom (N13a (K := K)) (prodMult (NF (K := K) K 1) (mulK K)) :=
  ⟨⟨(copiesMap hs0 h2).symm, fun x y => by
    apply (copiesMap hs0 h2).injective
    rw [LinearEquiv.apply_symm_apply]
    obtain ⟨a1, a2, a3⟩ := x; obtain ⟨b1, b2, b3⟩ := y
    simp only [copiesMap, LinearMap.coe_mk, AddHom.coe_mk, prodMult, LinearMap.mk₂_apply, NF_apply, mulK_apply, N13a]
    ext <;> simp <;> field_simp <;> linear_combination (-(a2 * b2)) * hs⟩⟩

end DNov
