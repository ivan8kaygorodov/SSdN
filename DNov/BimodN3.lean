import DNov.BimodN2

/-!
# §6.1: copies of the regular bimodule inside a bimodule over `𝐍(𝓕, d)`

For `w = ℓ_1 w`, `Φ_w(α, β) = m_{α/d} w + ℓ_β w` is a homomorphism from the regular bimodule
`𝐍(𝓕,d)` (`ℓ(x) = L_x`, `r(x) = R_x`), injective if `w ≠ 0`.
-/

set_option linter.unusedSectionVars false

namespace DNov

open Module

variable {K F M : Type*} [Field K] [CharZero K] [Field F] [Algebra K F] [AddCommGroup M] [Module K M]
  {d : F} {ℓ r : (F × F) →ₗ[K] End K M}

/-- a sub-bimodule -/
def IsSubBimod (ℓ r : (F × F) →ₗ[K] End K M) (N : Submodule K M) : Prop :=
  ∀ x, ∀ u ∈ N, ℓ x u ∈ N ∧ r x u ∈ N

/-- an irreducible sub-bimodule -/
def IsIrredSub (ℓ r : (F × F) →ₗ[K] End K M) (N : Submodule K M) : Prop :=
  N ≠ ⊥ ∧ IsSubBimod ℓ r N ∧ ∀ N' ≤ N, IsSubBimod ℓ r N' → N' = ⊥ ∨ N' = N

/-- `Φ_w` -/
def PhiN (ℓ : (F × F) →ₗ[K] End K M) (d : F) (w : M) : (F × F) →ₗ[K] M where
  toFun a := ℓ (0, a.1 * d⁻¹) w + ℓ (a.2, 0) w
  map_add' a b := by
    simp only [Prod.fst_add, Prod.snd_add, add_mul]
    rw [show ((0 : F), a.1 * d⁻¹ + b.1 * d⁻¹) = (0, a.1 * d⁻¹) + (0, b.1 * d⁻¹) by simp,
      show ((a.2 + b.2 : F), (0 : F)) = (a.2, 0) + (b.2, 0) by simp]
    simp only [map_add, LinearMap.add_apply]; abel
  map_smul' c a := by
    simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_add]
    rw [show ((0 : F), c • a.1 * d⁻¹) = c • (0, a.1 * d⁻¹) by simp [smul_mul_assoc],
      show ((c • a.2 : F), (0 : F)) = c • (a.2, 0) by simp]
    simp only [map_smul, LinearMap.smul_apply]

lemma PhiN_apply (w : M) (α β : F) : PhiN ℓ d w (α, β) = ℓ (0, α * d⁻¹) w + ℓ (β, 0) w := rfl

section

variable (h : IsBimod (-1 : K) (NF (K := K) F d) ℓ r) (hd : d ≠ 0)
include h hd

lemma l1_idem : ℓ (1, 0) * ℓ (1, 0) = ℓ (1, 0) := by rw [T1 h hd, mul_one]

/-- `Φ_w` commutes with the left actions -/
lemma PhiN_l {w : M} (x a : F × F) :
    PhiN ℓ d w (NF (K := K) F d x a) = ℓ x (PhiN ℓ d w a) := by
  obtain ⟨c, e⟩ := x; obtain ⟨α, β⟩ := a
  have P := fun {S T : End K M} (e : S = T) => pt e w
  have f1 := P (B6 h hd c (α * d⁻¹))
  have f2 := P (T1 h hd c β)
  have f3 := P (B7 h hd e (α * d⁻¹))
  have f4 := P (T5 h hd e β)
  simp only [mul_apply_eq_comp, LinearMap.zero_apply] at f1 f2 f3 f4
  show ℓ (0, d * e * β * d⁻¹) w + ℓ (c * β, 0) w = ℓ (c, e) (ℓ (0, α * d⁻¹) w + ℓ (β, 0) w)
  conv_rhs => rw [split_ab c e]
  simp only [map_add, LinearMap.add_apply]
  rw [f1, f2, f3, f4, show d * e * β * d⁻¹ = β * e by field_simp]
  abel

/-- `Φ_w` commutes with the right actions -/
lemma PhiN_r {w : M} (x a : F × F) :
    PhiN ℓ d w (NF (K := K) F d a x) = r x (PhiN ℓ d w a) := by
  obtain ⟨c, e⟩ := x; obtain ⟨α, β⟩ := a
  have P := fun {S T : End K M} (e : S = T) => pt e w
  have f1 := P (B2 h hd (α * d⁻¹) e)
  have f2 := P (B1 h hd β e)
  simp only [mul_apply_eq_comp] at f1 f2
  show ℓ (0, d * β * e * d⁻¹) w + ℓ (α * e, 0) w = r (c, e) (ℓ (0, α * d⁻¹) w + ℓ (β, 0) w)
  conv_rhs => rw [split_ab c e]
  simp only [map_add, LinearMap.add_apply, n_zero h hd, LinearMap.zero_apply, zero_add]
  rw [← f1, ← f2, show d * (α * d⁻¹) * e = α * e by field_simp,
    show d * β * e * d⁻¹ = β * e by field_simp]
  abel

/-- `Φ_w` is injective for `0 ≠ w = ℓ_1 w` -/
lemma PhiN_inj {w : M} (hw : ℓ (1, 0) w = w) (hw0 : w ≠ 0) : Function.Injective (PhiN ℓ d w) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  rintro ⟨α, β⟩ hab
  rw [LinearMap.mem_ker, PhiN_apply] at hab
  rw [Submodule.mem_bot]
  have P := fun {S T : End K M} (e : S = T) (u : M) => pt e u
  -- apply `ℓ_1`: `ℓ_β w = 0`
  have h1 := congrArg (ℓ (1, 0)) hab
  have g1 := P (B6 h hd 1 (α * d⁻¹)) w
  have g2 := P (T1 h hd 1 β) w
  simp only [mul_apply_eq_comp, LinearMap.zero_apply, one_mul] at g1 g2
  rw [map_add, g1, g2, zero_add, map_zero] at h1
  have hβ : β = 0 := by
    by_contra hb
    apply hw0
    have := congrArg (ℓ (β⁻¹, 0)) h1
    have g3 := P (T1 h hd β⁻¹ β) w
    simp only [mul_apply_eq_comp] at g3
    rw [g3, inv_mul_cancel₀ hb, hw, map_zero] at this
    exact this
  subst hβ
  rw [show ((0 : F), (0 : F)) = 0 from rfl, map_zero, LinearMap.zero_apply, add_zero] at hab
  -- apply `r_1`: `ℓ_α w = 0`
  have h2 := congrArg (r (0, 1)) hab
  have g4 := P (B2 h hd (α * d⁻¹) 1) w
  simp only [mul_apply_eq_comp] at g4
  rw [← g4, show d * (α * d⁻¹) * 1 = α by field_simp, map_zero] at h2
  have hα : α = 0 := by
    by_contra ha
    apply hw0
    have := congrArg (ℓ (α⁻¹, 0)) h2
    have g3 := P (T1 h hd α⁻¹ α) w
    simp only [mul_apply_eq_comp] at g3
    rw [g3, inv_mul_cancel₀ ha, hw, map_zero] at this
    exact this
  subst hα; rfl

/-- the range of `Φ_w` is a sub-bimodule -/
lemma PhiN_sub (w : M) : IsSubBimod ℓ r (LinearMap.range (PhiN ℓ d w)) := by
  rintro x _ ⟨a, rfl⟩
  exact ⟨⟨_, PhiN_l h hd x a⟩, ⟨_, PhiN_r h hd x a⟩⟩

/-- the range of `Φ_w` is irreducible for `0 ≠ w = ℓ_1 w` -/
lemma PhiN_irred {w : M} (hw : ℓ (1, 0) w = w) (hw0 : w ≠ 0) :
    IsIrredSub ℓ r (LinearMap.range (PhiN ℓ d w)) := by
  have hinj := PhiN_inj h hd hw hw0
  refine ⟨?_, PhiN_sub h hd w, fun N' hle hN' => ?_⟩
  · intro h0
    have : PhiN ℓ d w (0, 1) ∈ LinearMap.range (PhiN ℓ d w) := ⟨_, rfl⟩
    rw [h0, Submodule.mem_bot] at this
    exact absurd (hinj (this.trans (map_zero _).symm)) (by simp)
  · -- the preimage is an ideal of `𝐍(𝓕,d)`
    let J := N'.comap (PhiN ℓ d w)
    have hJ : IsIdeal (NF (K := K) F d) J := by
      intro x a ha
      exact ⟨by show PhiN ℓ d w _ ∈ N'; rw [PhiN_l h hd]; exact (hN' x _ ha).1,
        by show PhiN ℓ d w _ ∈ N'; rw [PhiN_r h hd]; exact (hN' x _ ha).2⟩
    rcases (lem_NF_B (K := K) hd).1.2 J hJ with h0 | h0
    · left; rw [eq_bot_iff]; intro u hu
      obtain ⟨a, rfl⟩ := hle hu
      have : a ∈ J := hu
      rw [h0, Submodule.mem_bot] at this; rw [this, map_zero]; exact Submodule.zero_mem _
    · right; refine le_antisymm hle ?_
      rintro _ ⟨a, rfl⟩
      have : a ∈ J := h0 ▸ Submodule.mem_top
      exact this

end

end DNov
