import DNov.EnvN3

/-!
# §6.1: Theorem `thm:F` (A) for `𝐒₂ ≅ 𝐍(K,1)`, and the remark on `𝐒₂`

* `bimod_transport`: bimodules transport along algebra isomorphisms;
* `thm_F_A_S2`: every bimodule over `𝐒₂` is a direct sum of irreducible ones, and every
  irreducible one is trivial one-dimensional or isomorphic to the regular bimodule `𝐒₂`;
* `rem_S2_r`: `r(e₊ − e₋) = 0` in every bimodule over `𝐒₂`.
-/

set_option linter.unusedSectionVars false

namespace DNov

open Module

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- transport of bimodules along an isomorphism `μ ≅ ν` -/
lemma bimod_transport {A B : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    {μ : Mult K A} {ν : Mult K B} (Φ : MIso μ ν) {δ : K} {ℓ r : A →ₗ[K] End K M}
    (h : IsBimod δ μ ℓ r) :
    IsBimod δ ν (ℓ ∘ₗ Φ.e.symm.toLinearMap) (r ∘ₗ Φ.e.symm.toLinearMap) := by
  set ℓ' := ℓ ∘ₗ Φ.e.symm.toLinearMap
  set r' := r ∘ₗ Φ.e.symm.toLinearMap
  let f : A × M →ₗ[K] B × M := LinearMap.prodMap Φ.e.toLinearMap LinearMap.id
  have fsurj : Function.Surjective f := fun ⟨b, u⟩ => ⟨(Φ.e.symm b, u), by simp [f]⟩
  have fmul : ∀ p q, f (splitExt μ ℓ r p q) = splitExt ν ℓ' r' (f p) (f q) := by
    intro p q; ext <;> simp [f, ℓ', r', Φ.map_mul]
  refine ⟨fun x y z => ?_, fun x y z => ?_⟩
  · obtain ⟨x, rfl⟩ := fsurj x; obtain ⟨y, rfl⟩ := fsurj y; obtain ⟨z, rfl⟩ := fsurj z
    have := congrArg f (h.1 x y z); simpa only [map_sub, map_smul, fmul] using this
  · obtain ⟨x, rfl⟩ := fsurj x; obtain ⟨y, rfl⟩ := fsurj y; obtain ⟨z, rfl⟩ := fsurj z
    have := congrArg f (h.2 x y z); simpa only [fmul] using this

variable [CharZero K]

lemma S2toN_mul (x y : K × K) : S2toN (S2 (K := K) x y) = NF (K := K) K 1 (S2toN x) (S2toN y) := by
  ext <;> simp [S2toN] <;> ring

/-- the isomorphism `𝐒₂ ≅ 𝐍(K,1)` -/
def S2iso : MIso (S2 (K := K)) (NF (K := K) K 1) := ⟨S2toN, S2toN_mul⟩

section
variable {ℓ r : (K × K) →ₗ[K] End K M} (h : IsBimod (-1 : K) (S2 (K := K)) ℓ r)
include h

/-- **Theorem `thm:F` (A)** for `𝐒₂`: decomposition into irreducible bimodules -/
theorem thm_F_A_S2_sum :
    ∃ s : Set (Submodule K M), sSupIndep s ∧ sSup s = ⊤ ∧ ∀ N ∈ s, IsIrredInv ℓ r N := by
  have h' := bimod_transport S2iso h
  obtain ⟨s, hi, ht, hirr⟩ := prop_bimodN_sum h' one_ne_zero
  have hinv : ∀ N, IsSubBimod (ℓ ∘ₗ S2iso.e.symm.toLinearMap) (r ∘ₗ S2iso.e.symm.toLinearMap) N ↔
      IsInv ℓ r N := by
    intro N; constructor
    · intro hN x u hu; have := hN (S2iso.e x) u hu; simpa using this
    · intro hN x u hu; exact hN _ u hu
  refine ⟨s, hi, ht, fun N hN => ?_⟩
  obtain ⟨hne, hs, hm⟩ := hirr N hN
  exact ⟨hne, (hinv N).1 hs, fun N' hle hN' => hm N' hle ((hinv N').2 hN')⟩

/-- **Theorem `thm:F` (A)** for `𝐒₂`: irreducible bimodules -/
theorem thm_F_A_S2_irred (hM : IsIrredSub (ℓ ∘ₗ S2iso.e.symm.toLinearMap)
      (r ∘ₗ S2iso.e.symm.toLinearMap) ⊤) :
    (finrank K M = 1 ∧ ℓ = 0 ∧ r = 0) ∨
      ∃ e : (K × K) ≃ₗ[K] M, ∀ x a, e (S2 x a) = ℓ x (e a) ∧ e (S2 a x) = r x (e a) := by
  rcases prop_bimodN_irred (bimod_transport S2iso h) one_ne_zero hM with ⟨h1, hl, hr⟩ | ⟨e, he⟩
  · left; refine ⟨h1, ?_, ?_⟩
    · exact LinearMap.ext fun x => by have := LinearMap.congr_fun hl (S2iso.e x); simpa using this
    · exact LinearMap.ext fun x => by have := LinearMap.congr_fun hr (S2iso.e x); simpa using this
  · right
    refine ⟨S2iso.e.trans e, fun x a => ?_⟩
    simp only [LinearEquiv.trans_apply]
    rw [S2iso.map_mul, S2iso.map_mul, (he _ _).1, (he _ _).2]
    simp

/-- the remark after `prop:bimodN`: `r(e₊ − e₋) = 0` in every bimodule over `𝐒₂` -/
theorem rem_S2_r : r ((1 : K), (-1 : K)) = 0 := by
  have h' := bimod_transport S2iso h
  have := n_zero h' one_ne_zero 2
  have e : S2iso.e.symm ((2 : K), (0 : K)) = (1, -1) := by
    apply S2iso.e.injective; rw [LinearEquiv.apply_symm_apply]; ext <;> simp [S2iso, S2toN]; ring
  simpa [e] using this

end

end DNov
