import DNov.BridgeCochar

/-!
# Cocharacters from coordinates

`cochar_eq_card`: if `Ψ : P_n → (S → ℂ)` is a surjective `S_n`-equivariant linear map onto the
functions on an `S_n`-invariant set `S` of subsets of `{0,…,n−1}`, with kernel `P_n ∩ I`, then
`χ_n(I)(σ)` is the number of `T ∈ S` fixed by `σ`.
-/

set_option linter.unusedSectionVars false

namespace DNov

open S2Paper

variable {n : ℕ}

/-- the action of `σ` on functions on an invariant set `S` of subsets: `(σφ)(T) = φ(σ⁻¹T)` -/
def actS (S : Finset (PS n)) (hS : ∀ σ T, actPS σ T ∈ S ↔ T ∈ S) (σ : Equiv.Perm (Fin n)) :
    (S → ℂ) →ₗ[ℂ] (S → ℂ) where
  toFun φ T := φ ⟨actPS σ⁻¹ T.1, (hS σ⁻¹ T.1).2 T.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma trace_actS (S : Finset (PS n)) (hS : ∀ σ T, actPS σ T ∈ S ↔ T ∈ S) (σ : Equiv.Perm (Fin n)) :
    LinearMap.trace ℂ _ (actS S hS σ) = ((S.filter fun T => actPS σ T = T).card : ℂ) := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ S), Matrix.trace]
  simp only [Matrix.diag, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
  rw [Finset.card_filter, Nat.cast_sum, ← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun T _ => ?_
  change (Pi.single T (1 : ℂ) : S → ℂ) ⟨actPS σ⁻¹ T.1, _⟩ = _
  by_cases h : actPS σ T.1 = T.1
  · have h' : (⟨actPS σ⁻¹ T.1, (hS σ⁻¹ T.1).2 T.2⟩ : S) = T :=
      Subtype.ext ((actPS_inv_fixed σ T.1).2 h)
    rw [h']; simp [h]
  · have h' : (⟨actPS σ⁻¹ T.1, (hS σ⁻¹ T.1).2 T.2⟩ : S) ≠ T := fun e =>
      h ((actPS_inv_fixed σ T.1).1 (congrArg Subtype.val e))
    simp [Pi.single_apply, h', h]

/-- the cocharacter from coordinates -/
theorem cochar_eq_card (I : Submodule ℂ FA) (hI : IsTIdeal I) (S : Finset (PS n))
    (hS : ∀ σ T, actPS σ T ∈ S ↔ T ∈ S) (Ψ : Pmult n →ₗ[ℂ] (S → ℂ))
    (hsurj : Function.Surjective Ψ) (hker : ∀ f, Ψ f = 0 ↔ (f : FA) ∈ I)
    (heq : ∀ σ f, Ψ (permP σ f) = actS S hS σ (Ψ f)) (σ : Equiv.Perm (Fin n)) :
    cochar I hI n σ = ((S.filter fun T => actPS σ T = T).card : ℂ) := by
  have hk : LinearMap.ker Ψ = I.comap (Pmult n).subtype := by
    ext f; rw [LinearMap.mem_ker, hker]; rfl
  set E : S2Paper.Pn I n ≃ₗ[ℂ] (S → ℂ) :=
    (Submodule.quotEquivOfEq _ _ hk.symm).trans (Ψ.quotKerEquivOfSurjective hsurj)
  have hE : ∀ f, E (Submodule.Quotient.mk f) = Ψ f := fun f => rfl
  have hconj : E.conj (permQ I hI σ) = actS S hS σ := by
    apply LinearMap.ext; intro φ
    obtain ⟨x, rfl⟩ := E.surjective φ
    induction x using Submodule.Quotient.induction_on with
    | H f =>
      rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, hE]
      exact (hE (permP σ f)).trans (heq σ f)
  unfold cochar
  rw [← LinearMap.trace_conj' _ E, hconj, trace_actS]

end DNov
