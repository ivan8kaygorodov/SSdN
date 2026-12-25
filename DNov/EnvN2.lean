import DNov.EnvN

/-!
# §6.1: Proposition `prop:UN`, the structure of `U(𝐍(𝓕,d))`

The multiplication table holds in `U` (apply Steps 1–2 to the left regular `U`-module);
`U = K·1 + U₀` with `U₀ = {ℓ_a + m_b + r_c + p_e}`; the map `φ` is bijective.
-/

set_option linter.unusedSectionVars false

namespace DNov

open Module Matrix

variable {K F : Type*} [Field K] [CharZero K] [Field F] [Algebra K F] {d : F}

local notation "N" => NF (K := K) F d
local notation "U" => Env (NF (K := K) F d)

/-- the left regular `U`-module as a bimodule -/
lemma env_bimod : IsBimod (-1 : K) N ((LinearMap.mul K U) ∘ₗ lU N) ((LinearMap.mul K U) ∘ₗ rU N) := by
  refine isBimod_of_m (lem_NF_A d) (fun x y => ?_) (fun x y => ?_) (fun x y => ?_) (fun x y => ?_) <;>
    ext u <;> simp only [LinearMap.coe_comp, Function.comp_apply, mul_apply_eq_comp,
      LinearMap.mul_apply', LinearMap.sub_apply, LinearMap.add_apply, ← mul_assoc, ← sub_mul,
      ← add_mul]
  · rw [env_m1]
  · rw [env_m2]
  · rw [env_m3]
  · rw [env_m4]

lemma ev1 {S T : End K U} (e : S = T) : S 1 = T 1 := by rw [e]

section
variable (hd : d ≠ 0)
include hd

lemma nE (γ : F) : rU N (γ, 0) = 0 := by
  have := ev1 (n_zero (env_bimod (K := K) (d := d)) hd γ); simpa using this
lemma B1E (α ε : F) : lU N (0, α * ε) = rU N (0, ε) * lU N (α, 0) := by
  have := ev1 (B1 (env_bimod (K := K) (d := d)) hd α ε); simpa using this
lemma B2E (β ε : F) : lU N (d * β * ε, 0) = rU N (0, ε) * lU N (0, β) := by
  have := ev1 (B2 (env_bimod (K := K) (d := d)) hd β ε); simpa using this
lemma B4E (β ε : F) : rU N (0, ε) * rU N (0, β) = lU N (0, β) * rU N (0, ε) + rU N (0, ε) * lU N (0, β) := by
  have := ev1 (B4 (env_bimod (K := K) (d := d)) hd β ε); simpa using this
lemma B6E (α ε : F) : lU N (α, 0) * lU N (0, ε) = 0 := by
  have := ev1 (B6 (env_bimod (K := K) (d := d)) hd α ε); simpa using this
lemma B7E (β ε : F) : lU N (0, β) * lU N (0, ε) = 0 := by
  have := ev1 (B7 (env_bimod (K := K) (d := d)) hd β ε); simpa using this
lemma T1E (α a : F) : lU N (α, 0) * lU N (a, 0) = lU N (α * a, 0) := by
  have := ev1 (T1 (env_bimod (K := K) (d := d)) hd α a); simpa using this
lemma T3E (α c : F) : lU N (α, 0) * rU N (0, c) = rU N (0, α * c) - lU N (0, α * c) := by
  have := ev1 (T3 (env_bimod (K := K) (d := d)) hd α c); simpa using this
lemma T5E (β a : F) : lU N (0, β) * lU N (a, 0) = lU N (0, a * β) := by
  have := ev1 (T5 (env_bimod (K := K) (d := d)) hd β a); simpa using this
lemma T7E (β c : F) : lU N (0, β) * rU N (0, c) = lU N (0, β * c) * rU N (0, 1) := by
  have := ev1 (T7 (env_bimod (K := K) (d := d)) hd β c); simpa using this

end

/-- `ℓ_a + m_b + r_c + p_e` -/
def PU (d : F) (a b c e : F) : Env (NF (K := K) F d) :=
  lU _ (a, 0) + lU _ (0, b) + rU _ (0, c) + lU _ (0, e) * rU _ (0, 1)

lemma lU1 (a a' : F) : lU N (a + a', 0) = lU N (a, 0) + lU N (a', 0) := by
  rw [← map_add, Prod.mk_add_mk, add_zero]
lemma lU2 (b b' : F) : lU N (0, b + b') = lU N (0, b) + lU N (0, b') := by
  rw [← map_add, Prod.mk_add_mk, add_zero]
lemma rU2 (b b' : F) : rU N (0, b + b') = rU N (0, b) + rU N (0, b') := by
  rw [← map_add, Prod.mk_add_mk, add_zero]
lemma lU2n (b : F) : lU N (0, -b) = -lU N (0, b) := by
  rw [← map_neg, Prod.neg_mk, neg_zero]
lemma lU10 : lU N ((0 : F), (0 : F)) = 0 := by rw [Prod.mk_zero_zero, map_zero]
lemma rU10 : rU N ((0 : F), (0 : F)) = 0 := by rw [Prod.mk_zero_zero, map_zero]

lemma PU_add (a b c e a' b' c' e' : F) :
    PU (K := K) d a b c e + PU d a' b' c' e' = PU d (a + a') (b + b') (c + c') (e + e') := by
  simp only [PU, lU1, lU2, rU2, add_mul]; abel

lemma PU_smul (k : K) (a b c e : F) : k • PU (K := K) d a b c e = PU d (k • a) (k • b) (k • c) (k • e) := by
  simp only [PU, smul_add, ← smul_mul_assoc, ← map_smul, Prod.smul_mk, smul_zero]

lemma PU_zero : PU (K := K) d 0 0 0 0 = 0 := by simp [PU, Prod.mk_zero_zero]

section
variable (hd : d ≠ 0)
include hd

lemma lPU (α a b c e : F) :
    lU N (α, 0) * PU d a b c e = PU d (α * a) (-(α * c)) (α * c) 0 := by
  have h4 : lU N (α, 0) * (lU N (0, e) * rU N (0, 1)) = 0 := by rw [← mul_assoc, B6E hd, zero_mul]
  simp only [PU, mul_add, T1E hd, B6E hd, T3E hd, h4, lU2n, lU10, rU10, zero_mul]; abel

lemma mPU (β a b c e : F) :
    lU N (0, β) * PU d a b c e = PU d 0 (a * β) 0 (β * c) := by
  have h4 : lU N (0, β) * (lU N (0, e) * rU N (0, 1)) = 0 := by rw [← mul_assoc, B7E hd, zero_mul]
  rw [PU, mul_add, mul_add, mul_add, T5E hd, B7E hd, T7E hd, h4, PU, lU10, rU10]
  abel

lemma rPU (γ a b c e : F) :
    rU N (0, γ) * PU d a b c e =
      PU d (d * b * γ + d * c * γ) (a * γ - d * e * γ) (d * e * γ) (c * γ) := by
  have h1 : rU N (0, γ) * lU N (a, 0) = lU N (0, a * γ) := (B1E hd a γ).symm
  have h2 : rU N (0, γ) * lU N (0, b) = lU N (d * b * γ, 0) := (B2E hd b γ).symm
  have h3 : rU N (0, γ) * rU N (0, c) = lU N (0, c * γ) * rU N (0, 1) + lU N (d * c * γ, 0) := by
    rw [B4E hd, T7E hd, ← B2E hd]
  have h4 : rU N (0, γ) * (lU N (0, e) * rU N (0, 1)) = rU N (0, d * e * γ) - lU N (0, d * e * γ) := by
    rw [← mul_assoc, ← B2E hd, T3E hd, mul_one]
  simp only [PU, mul_add, h1, h2, h3, h4, lU1, sub_eq_add_neg, lU2, lU2n]; abel

/-- `U₀` is closed under multiplication from the left by `U₀` -/
lemma PU_mul (a b c e a' b' c' e' : F) :
    ∃ a'' b'' c'' e'' : F, PU (K := K) d a b c e * PU d a' b' c' e' = PU d a'' b'' c'' e'' := by
  have e : PU (K := K) d a b c e * PU d a' b' c' e' =
      lU N (a, 0) * PU d a' b' c' e' + lU N (0, b) * PU d a' b' c' e' +
        rU N (0, c) * PU d a' b' c' e' + lU N (0, e) * (rU N (0, 1) * PU d a' b' c' e') := by
    rw [PU, add_mul, add_mul, add_mul, mul_assoc]
  rw [e, lPU hd, mPU hd, rPU hd, rPU hd, mPU hd, PU_add, PU_add, PU_add]
  exact ⟨_, _, _, _, rfl⟩

/-- `U = K·1 + U₀` -/
theorem U_span (u : U) : ∃ (k : K) (a b c e : F), u = algebraMap K U k + PU d a b c e := by
  obtain ⟨t, rfl⟩ := RingQuot.mkAlgHom_surjective K (URel N) u
  induction t using TensorAlgebra.induction with
  | algebraMap k => exact ⟨k, 0, 0, 0, 0, by rw [PU_zero, add_zero, AlgHom.commutes]⟩
  | ι z =>
    obtain ⟨⟨x1, x2⟩, ⟨y1, y2⟩⟩ := z
    refine ⟨0, x1, x2, y2, 0, ?_⟩
    have : TensorAlgebra.ι K (((x1, x2), (y1, y2)) : (F × F) × (F × F)) =
        lT (x1, 0) + lT (0, x2) + rT (y1, 0) + rT (0, y2) := by
      simp only [lT, rT, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
    rw [this, map_add, map_add, map_add, ← lU_def, ← lU_def, ← rU_def, ← rU_def, nE (K := K) hd, map_zero,
      zero_add, PU, lU10, zero_mul, add_zero]
    simp
  | add s t hs ht =>
    obtain ⟨k, a, b, c, e, hs⟩ := hs; obtain ⟨k', a', b', c', e', ht⟩ := ht
    refine ⟨k + k', a + a', b + b', c + c', e + e', ?_⟩
    rw [map_add, hs, ht, map_add, ← PU_add]; abel
  | mul s t hs ht =>
    obtain ⟨k, a, b, c, e, hs⟩ := hs; obtain ⟨k', a', b', c', e', ht⟩ := ht
    obtain ⟨a'', b'', c'', e'', h⟩ := PU_mul (K := K) hd a b c e a' b' c' e'
    rw [map_mul, hs, ht]
    refine ⟨k * k', k • a' + k' • a + a'', k • b' + k' • b + b'', k • c' + k' • c + c'',
      k • e' + k' • e + e'', ?_⟩
    rw [add_mul, mul_add, mul_add, h, ← map_mul, Algebra.algebraMap_eq_smul_one k,
      Algebra.algebraMap_eq_smul_one k', smul_one_mul, mul_smul_one, PU_smul, PU_smul,
      ← PU_add, ← PU_add, Algebra.algebraMap_eq_smul_one]
    abel

end

end DNov
