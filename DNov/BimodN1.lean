import DNov.Bimod

/-!
# §6.1: bimodules over `𝐍(𝓕, d)`: Steps 1 and 2 of Proposition `prop:UN`

Notation: `u_α = (α,0)`, `v_β = (0,β)`, `ℓ_α = ℓ(u_α)`, `m_β = ℓ(v_β)`, `r_γ = r(v_γ)`,
`n_γ = r(u_γ)`, `p_ε = m_ε r_1`.
-/

set_option linter.unusedSectionVars false

namespace DNov

open Module

variable {K F M : Type*} [Field K] [CharZero K] [Field F] [Algebra K F] [AddCommGroup M] [Module K M]
  {d : F} {ℓ r : (F × F) →ₗ[K] End K M}

omit [CharZero K] in
lemma pt {S T : End K M} (e : S = T) (u : M) : S u = T u := by rw [e]

section

variable (h : IsBimod (-1 : K) (NF (K := K) F d) ℓ r)
include h

lemma uu (α γ : F) : NF (K := K) F d (α, 0) (γ, 0) = 0 := by simp
lemma uv (α ε : F) : NF (K := K) F d (α, 0) (0, ε) = (0, α * ε) := by simp
lemma vu (β γ : F) : NF (K := K) F d (0, β) (γ, 0) = 0 := by simp
lemma vv (β ε : F) : NF (K := K) F d (0, β) (0, ε) = (d * β * ε, 0) := by simp

/-- `n_γ ℓ(x) = 0` -/
lemma nl (γ : F) (x : F × F) : r (γ, 0) * ℓ x = 0 := by
  have := bimod_m2 h x (γ, 0)
  rw [show NF (K := K) F d x (γ, 0) = 0 by simp, map_zero] at this
  exact this.symm

/-- `ℓ(x) n_γ = n_γ r(x)` -/
lemma ln (γ : F) (x : F × F) : ℓ x * r (γ, 0) = r (γ, 0) * r x := by
  have := bimod_m3 h x (γ, 0)
  rw [show NF (K := K) F d x (γ, 0) = 0 by simp, map_zero, nl h, add_zero] at this
  exact (sub_eq_zero.1 this.symm)

/-- (eq:rae) -/
lemma rae (α ε : F) : r (0, α * ε) = ℓ (α, 0) * r (0, ε) + r (0, ε) * ℓ (α, 0) - r (0, ε) * r (α, 0) := by
  rw [← bimod_m3 h (α, 0) (0, ε)]; congr 1; simp

/-- **Step 1**: `n_γ = 0` -/
theorem n_zero (hd : d ≠ 0) (γ : F) : r (γ, 0) = 0 := by
  have P1 := fun x y u => pt (bimod_m1 h x y) u
  have Pnl := fun γ x u => pt (nl h γ x) u
  have Pln := fun γ x u => pt (ln h γ x) u
  have Prae := fun α ε u => pt (rae h α ε) u
  simp only [mul_apply_eq_comp, LinearMap.zero_apply, LinearMap.sub_apply, LinearMap.add_apply]
    at P1 Pnl Pln Prae
  have e1 : ∀ α ε γ, r (γ, 0) * r (0, α * ε) = -(r (γ, 0) * r (α, 0) * r (0, ε)) := by
    intro α ε γ; ext u
    simp only [mul_apply_eq_comp, LinearMap.neg_apply]
    have a1 := congrArg (r (γ, 0)) (Prae α ε u)
    simp only [map_add, map_sub] at a1
    have a2 := Pnl γ (α, 0) (r (0, ε) u)
    have a3 : r (γ, 0) (r (0, ε) (ℓ (α, 0) u)) = 0 := by rw [P1, Pnl, map_zero]
    have a4 := congrArg (r (γ, 0)) (P1 (0, ε) (α, 0) u)
    linear_combination (norm := module) a1 + a2 + a3 - a4
  have e2 : ∀ α ε γ, r (0, α * ε) * r (γ, 0) = r (γ, 0) * r (α, 0) * r (0, ε) := by
    intro α ε γ; ext u
    simp only [mul_apply_eq_comp]
    have b1 := Prae α ε (r (γ, 0) u)
    have b2 := congrArg (ℓ (α, 0)) (P1 (0, ε) (γ, 0) u)
    have b3 := Pln γ (α, 0) (r (0, ε) u)
    have b4 := congrArg (r (0, ε)) (Pln γ (α, 0) u)
    have b5 := congrArg (r (0, ε)) (P1 (α, 0) (γ, 0) u)
    linear_combination (norm := module) b1 + b2 + b3 + b4 - b5
  have e3 : ∀ α ε γ, r (γ, 0) * r (α, 0) * r (0, ε) = 0 := by
    intro α ε γ
    have := e1 α ε γ
    rw [bimod_m1 h (γ, 0) (0, α * ε), e2] at this
    have h2 : (2 : K) • (r (γ, 0) * r (α, 0) * r (0, ε)) = 0 := by
      rw [two_smul]; nth_rewrite 1 [this]; exact neg_add_cancel _
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  have e4 : ∀ ε γ, r (0, ε) * r (γ, 0) = 0 := by
    intro ε γ; have := e2 1 ε γ; rw [one_mul, e3] at this; exact this
  have e5 := (bimod_m5 h (0, 0) (1, 0) (0, γ * d⁻¹) (0, 1)).1
  have hp : NF (K := K) F d (NF (K := K) F d (1, 0) (0, γ * d⁻¹)) (0, 1) = (γ, 0) :=
    Prod.ext (by simp; field_simp) (by simp)
  rw [hp, mul_assoc, e4, mul_zero] at e5
  exact e5

end

end DNov
