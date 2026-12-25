import DNov.PIcod5

/-!
# §7: the codimensions of `𝐍(𝓕, d)` — **`prop:piNF` (C)**, dimension statement

`c_n(𝐍(𝓕,d)) = 2^n − 2` for `n < 2ν` (and for non-nilpotent `d`),
`c_n(𝐍(𝓕,d)) = ∑_{i=0}^{2ν−1} C(n,i) − 1` for `n ≥ 2ν`.
-/

set_option linter.unusedSectionVars false

namespace DNov

open Tr Classical Module

universe u

variable {K : Type u} [Field K] {n : ℕ}

lemma finrank_range_proj {M N A : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N]
    [Module K N] [AddCommGroup A] [Module K A] (p : M →ₗ[K] N) (q : M →ₗ[K] A)
    (hq : LinearMap.ker q = LinearMap.ker p) (π : N →ₗ[K] A) (hπ : π.comp p = q) :
    finrank K (LinearMap.range p) = finrank K (LinearMap.range q) := by
  let r : LinearMap.range p →ₗ[K] LinearMap.range q :=
    π.restrict (fun y hy => by obtain ⟨x, rfl⟩ := hy; exact ⟨x, by rw [← hπ]; rfl⟩)
  refine (LinearEquiv.ofBijective r ⟨fun a b hab => ?_, fun ⟨y, hy⟩ => ?_⟩).finrank_eq
  · obtain ⟨_, x, rfl⟩ := a
    obtain ⟨_, x', rfl⟩ := b
    have e : q (x - x') = 0 := by
      have := congrArg Subtype.val hab
      simp only [r, LinearMap.restrict_apply, ← LinearMap.comp_apply, hπ] at this
      rw [map_sub, this, sub_self]
    have : x - x' ∈ LinearMap.ker p := hq ▸ e
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at this
    exact Subtype.ext this
  · obtain ⟨x, rfl⟩ := hy
    exact ⟨⟨p x, x, rfl⟩, Subtype.ext (by simp [r, ← LinearMap.comp_apply, hπ])⟩

/-- maps with equal kernels have ranges of equal dimension (no quotients needed) -/
lemma finrank_range_eq_of_ker_eq {M N₁ N₂ : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N₁]
    [Module K N₁] [AddCommGroup N₂] [Module K N₂] (f : M →ₗ[K] N₁) (g : M →ₗ[K] N₂)
    (h : LinearMap.ker f = LinearMap.ker g) :
    finrank K (LinearMap.range f) = finrank K (LinearMap.range g) := by
  have hp : LinearMap.ker (f.prod g) = LinearMap.ker f := by
    rw [LinearMap.ker_prod, ← h, inf_idem]
  rw [← finrank_range_proj (f.prod g) f hp.symm (LinearMap.fst K N₁ N₂) (LinearMap.fst_prod _ _),
    ← finrank_range_proj (f.prod g) g (hp.trans h).symm (LinearMap.snd K N₁ N₂) (LinearMap.snd_prod _ _)]

/-- images of a submodule under maps with the same kernel on it have equal dimension -/
lemma finrank_map_proj {M N A : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N]
    [Module K N] [AddCommGroup A] [Module K A] (P : Submodule K M) (p : M →ₗ[K] N) (q : M →ₗ[K] A)
    (hq : ∀ x ∈ P, q x = 0 → p x = 0) (π : N →ₗ[K] A) (hπ : π.comp p = q) :
    finrank K (Submodule.map p P) = finrank K (Submodule.map q P) := by
  let r : Submodule.map p P →ₗ[K] Submodule.map q P :=
    π.restrict (fun y hy => by obtain ⟨x, hx, rfl⟩ := hy; exact ⟨x, hx, by rw [← hπ]; rfl⟩)
  refine (LinearEquiv.ofBijective r ⟨fun a b hab => ?_, fun ⟨y, hy⟩ => ?_⟩).finrank_eq
  · obtain ⟨_, x, hx, rfl⟩ := a
    obtain ⟨_, x', hx', rfl⟩ := b
    have e : q (x - x') = 0 := by
      have := congrArg Subtype.val hab
      simp only [r, LinearMap.restrict_apply, ← LinearMap.comp_apply, hπ] at this
      rw [map_sub, this, sub_self]
    have := hq _ (P.sub_mem hx hx') e
    rw [map_sub, sub_eq_zero] at this
    exact Subtype.ext this
  · obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨⟨p x, x, hx, rfl⟩, Subtype.ext (by simp [r, ← LinearMap.comp_apply, hπ])⟩

lemma finrank_map_eq_of_ker {M N₁ N₂ : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N₁]
    [Module K N₁] [AddCommGroup N₂] [Module K N₂] (P : Submodule K M) (f : M →ₗ[K] N₁)
    (g : M →ₗ[K] N₂) (h : ∀ x ∈ P, f x = 0 ↔ g x = 0) :
    finrank K (Submodule.map f P) = finrank K (Submodule.map g P) := by
  rw [← finrank_map_proj P (f.prod g) f (fun x hx h1 => by simp [h1, (h x hx).1 h1])
      (LinearMap.fst K N₁ N₂) (LinearMap.fst_prod _ _),
    ← finrank_map_proj P (f.prod g) g (fun x hx h1 => by simp [h1, (h x hx).2 h1])
      (LinearMap.snd K N₁ N₂) (LinearMap.snd_prod _ _)]

end DNov
