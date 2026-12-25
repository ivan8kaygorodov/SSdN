import DNov.BimodN1

/-!
# §6.1: Step 2 of Proposition `prop:UN`: the multiplication table, and the idempotent
`η = ℓ_1 + p_{d⁻¹}` acting as the identity on all generators
-/

set_option linter.unusedSectionVars false

namespace DNov

open Module

variable {K F M : Type*} [Field K] [CharZero K] [Field F] [Algebra K F] [AddCommGroup M] [Module K M]
  {d : F} {ℓ r : (F × F) →ₗ[K] End K M}

/-- `η = ℓ_1 + m_{d⁻¹} r_1` -/
def eta (ℓ r : (F × F) →ₗ[K] End K M) (d : F) : End K M := ℓ (1, 0) + ℓ (0, d⁻¹) * r (0, 1)

omit [CharZero K] [Field F] in
lemma split_ab {F : Type*} [Field F] (a b : F) : ((a, b) : F × F) = (a, 0) + (0, b) := by simp

section

variable (h : IsBimod (-1 : K) (NF (K := K) F d) ℓ r) (hd : d ≠ 0)
include h hd

lemma B1 (α ε : F) : ℓ (0, α * ε) = r (0, ε) * ℓ (α, 0) := by
  have := bimod_m2 h (α, 0) (0, ε); rwa [show NF (K := K) F d (α, 0) (0, ε) = (0, α * ε) by simp] at this
lemma B2 (β ε : F) : ℓ (d * β * ε, 0) = r (0, ε) * ℓ (0, β) := by
  have := bimod_m2 h (0, β) (0, ε)
  rwa [show NF (K := K) F d (0, β) (0, ε) = (d * β * ε, 0) by simp] at this
lemma B3 (α ε : F) : r (0, α * ε) = ℓ (α, 0) * r (0, ε) + r (0, ε) * ℓ (α, 0) := by
  rw [rae h, n_zero h hd, mul_zero, sub_zero]
lemma B4 (β ε : F) : r (0, ε) * r (0, β) = ℓ (0, β) * r (0, ε) + r (0, ε) * ℓ (0, β) := by
  have := bimod_m3 h (0, β) (0, ε)
  rw [show NF (K := K) F d (0, β) (0, ε) = (d * β * ε, 0) by simp, n_zero h hd] at this
  exact (sub_eq_zero.1 this.symm).symm
lemma B5 (α ε : F) : ℓ (d * α * ε, 0) = ℓ (α, 0) * ℓ (d * ε, 0) := by
  have := (bimod_m5 h (α, 0) (0, 1) (0, ε) 0).2
  rwa [show NF (K := K) F d (NF (K := K) F d (α, 0) (0, 1)) (0, ε) = (d * α * ε, 0) by simp,
    show NF (K := K) F d (0, 1) (0, ε) = (d * ε, 0) by simp] at this
lemma B6 (α ε : F) : ℓ (α, 0) * ℓ (0, ε) = 0 := by
  have := (bimod_m5 h (α, 0) (1, 0) (0, ε) 0).2
  rw [show NF (K := K) F d (NF (K := K) F d (α, 0) (1, 0)) (0, ε) = 0 by simp,
    show NF (K := K) F d (1, 0) (0, ε) = (0, ε) by simp, map_zero] at this
  exact this.symm
lemma B7 (β ε : F) : ℓ (0, β) * ℓ (0, ε) = 0 := by
  have := (bimod_m5 h (0, β) (1, 0) (0, ε) 0).2
  rw [show NF (K := K) F d (NF (K := K) F d (0, β) (1, 0)) (0, ε) = 0 by simp,
    show NF (K := K) F d (1, 0) (0, ε) = (0, ε) by simp, map_zero] at this
  exact this.symm
lemma B8 (β ε : F) : ℓ (0, d * β * ε) = ℓ (0, β) * ℓ (d * ε, 0) := by
  have := (bimod_m5 h (0, β) (0, 1) (0, ε) 0).2
  rwa [show NF (K := K) F d (NF (K := K) F d (0, β) (0, 1)) (0, ε) = (0, d * β * ε) by simp,
    show NF (K := K) F d (0, 1) (0, ε) = (d * ε, 0) by simp] at this

/-- `ℓ_α ℓ_a = ℓ_{αa}` -/
lemma T1 (α a : F) : ℓ (α, 0) * ℓ (a, 0) = ℓ (α * a, 0) := by
  have := B5 h hd α (a * d⁻¹)
  rw [show d * α * (a * d⁻¹) = α * a by field_simp, show d * (a * d⁻¹) = a by field_simp] at this
  exact this.symm
/-- `m_β ℓ_a = m_{aβ}` -/
lemma T5 (β a : F) : ℓ (0, β) * ℓ (a, 0) = ℓ (0, a * β) := by
  have := B8 h hd β (a * d⁻¹)
  rw [show d * β * (a * d⁻¹) = a * β by field_simp, show d * (a * d⁻¹) = a by field_simp] at this
  exact this.symm
/-- `ℓ_α r_c = r_{αc} − m_{αc}` -/
lemma T3 (α c : F) : ℓ (α, 0) * r (0, c) = r (0, α * c) - ℓ (0, α * c) := by
  rw [B3 h hd, B1 h hd]; abel
/-- `m_β r_c = m_{βc} r_1` -/
lemma T7 (β c : F) : ℓ (0, β) * r (0, c) = ℓ (0, β * c) * r (0, 1) := by
  have h1 : ℓ (0, β) = ℓ (0, 1) * ℓ (β, 0) := by rw [T5 h hd, mul_one]
  have h2 : ℓ (0, β * c) = ℓ (0, 1) * ℓ (β * c, 0) := by rw [T5 h hd, mul_one]
  rw [h1, h2, mul_assoc, mul_assoc, T3 h hd, T3 h hd, mul_one]

/-- `ℓ(x)η = ℓ(x)` -/
lemma l_eta (x : F × F) : ℓ x * eta ℓ r d = ℓ x := by
  obtain ⟨a, b⟩ := x
  have f1 : ℓ (a, 0) * ℓ (1, 0) = ℓ (a, 0) := by rw [T1 h hd, mul_one]
  have f2 : ℓ (a, 0) * (ℓ (0, d⁻¹) * r (0, 1)) = 0 := by rw [← mul_assoc, B6 h hd, zero_mul]
  have f3 : ℓ (0, b) * ℓ (1, 0) = ℓ (0, b) := by rw [T5 h hd, one_mul]
  have f4 : ℓ (0, b) * (ℓ (0, d⁻¹) * r (0, 1)) = 0 := by rw [← mul_assoc, B7 h hd, zero_mul]
  rw [split_ab, map_add, eta, add_mul, mul_add, mul_add, f1, f2, f3, f4]; abel

/-- `r(x)η = r(x)` -/
lemma r_eta (x : F × F) : r x * eta ℓ r d = r x := by
  obtain ⟨a, b⟩ := x
  have g1 : r (0, b) * ℓ (1, 0) = ℓ (0, b) := by rw [← B1 h hd, one_mul]
  have g2 : r (0, b) * (ℓ (0, d⁻¹) * r (0, 1)) = r (0, b) - ℓ (0, b) := by
    rw [← mul_assoc, ← B2 h hd, show d * d⁻¹ * b = b by field_simp, T3 h hd, mul_one]
  rw [split_ab, map_add, n_zero h hd, zero_add, eta, mul_add, g1, g2]; abel

/-- `ηℓ(x) = ℓ(x)` -/
lemma eta_l (x : F × F) : eta ℓ r d * ℓ x = ℓ x := by
  obtain ⟨a, b⟩ := x
  have f1 : ℓ (1, 0) * ℓ (a, 0) = ℓ (a, 0) := by rw [T1 h hd, one_mul]
  have f2 : ℓ (1, 0) * ℓ (0, b) = 0 := B6 h hd 1 b
  have f3 : ℓ (0, d⁻¹) * r (0, 1) * ℓ (a, 0) = 0 := by
    rw [mul_assoc, ← B1 h hd, B7 h hd]
  have f4 : ℓ (0, d⁻¹) * r (0, 1) * ℓ (0, b) = ℓ (0, b) := by
    rw [mul_assoc, ← B2 h hd, T5 h hd, show d * b * 1 * d⁻¹ = b by field_simp]
  rw [split_ab, map_add, eta, add_mul, mul_add, mul_add, f1, f2, f3, f4]; abel

/-- `ηr(x) = r(x)` -/
lemma eta_r (x : F × F) : eta ℓ r d * r x = r x := by
  obtain ⟨a, b⟩ := x
  have f1 : ℓ (1, 0) * r (0, b) = r (0, b) - ℓ (0, b) := by rw [T3 h hd, one_mul]
  have f2 : ℓ (0, d⁻¹) * r (0, 1) * r (0, b) = ℓ (0, b) := by
    rw [mul_assoc, B4 h hd, mul_add, ← mul_assoc, B7 h hd, zero_mul, zero_add, ← B2 h hd, T5 h hd,
      show d * b * 1 * d⁻¹ = b by field_simp]
  rw [split_ab, map_add, n_zero h hd, zero_add, eta, add_mul, f1, f2]; abel

end

end DNov
