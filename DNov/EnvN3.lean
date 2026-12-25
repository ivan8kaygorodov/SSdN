import DNov.EnvN2

/-!
# §6.1: **Proposition `prop:UN`**: `U(𝐍(𝓕,d)) ≅ K ⊕ M₂(𝓕)`
-/

set_option linter.unusedSectionVars false

namespace DNov

open Module Matrix

variable {K F : Type*} [Field K] [CharZero K] [Field F] [Algebra K F] {d : F}

/-- `φ = (trivial, regular)` -/
def phiU (d : F) : Env (NF (K := K) F d) →ₐ[K] K × Matrix (Fin 2) (Fin 2) F :=
  (phiTriv d).prod (phiReg d)

lemma phiU_PU (a b c e : F) :
    phiU (K := K) d (PU d a b c e) = (0, !![d * e, d * (b + c); c, a]) := by
  simp only [phiU, PU, AlgHom.prod_apply, map_add, map_mul, phiTriv_l, phiTriv_r, phiReg_l,
    phiReg_r]
  refine Prod.ext (by simp) ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> ring

lemma phiU_alg (k : K) : phiU (K := K) d (algebraMap K _ k) = (k, algebraMap K _ k) := by
  simp [phiU]

/-- **Proposition `prop:UN`**: the universal multiplication envelope of `𝐍(𝓕,d)` is isomorphic to
`K ⊕ M₂(𝓕)`; more precisely `φ = (trivial representation, regular representation)` is an
isomorphism, and `U = K·1 ⊕ U₀` with `U₀ = {ℓ_a + m_b + r_c + p_e} ≅ M₂(𝓕)` -/
theorem prop_UN (hd : d ≠ 0) : Function.Bijective (phiU (K := K) d) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro u hu
    obtain ⟨k, a, b, c, e, rfl⟩ := U_span (K := K) hd u
    rw [map_add, phiU_alg, phiU_PU, Prod.mk_add_mk, add_zero] at hu
    have hk : k = 0 := congrArg Prod.fst hu
    subst hk
    have hM := congrArg Prod.snd hu
    simp only [map_zero, zero_add] at hM
    have e00 := congrFun (congrFun hM 0) 0
    have e01 := congrFun (congrFun hM 0) 1
    have e10 := congrFun (congrFun hM 1) 0
    have e11 := congrFun (congrFun hM 1) 1
    simp at e00 e01 e10 e11
    have he : e = 0 := e00.resolve_left hd
    have hb : b + c = 0 := e01.resolve_left hd
    rw [e10, add_zero] at hb
    rw [map_zero, zero_add, he, hb, e10, e11, PU_zero]
  · rintro ⟨k, X⟩
    refine ⟨algebraMap K _ k + PU d (X 1 1 - algebraMap K F k) (X 0 1 / d - X 1 0) (X 1 0)
      ((X 0 0 - algebraMap K F k) / d), ?_⟩
    rw [map_add, phiU_alg, phiU_PU, Prod.mk_add_mk, add_zero]
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_matrix_apply] <;> field_simp <;>
      ring

/-- `prop:UN` as an algebra isomorphism -/
noncomputable def envIso (hd : d ≠ 0) :
    Env (NF (K := K) F d) ≃ₐ[K] K × Matrix (Fin 2) (Fin 2) F :=
  AlgEquiv.ofBijective (phiU d) (prop_UN hd)

end DNov
